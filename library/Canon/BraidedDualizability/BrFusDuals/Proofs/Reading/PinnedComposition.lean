/-
Composition of arrows is composition in the homotopy bicategory of pinned cells.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.MarkedIdentity
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedArrows
import Canon.PrTensor.Presentation.Proofs.BrFus.Reading.CompositionFunctor

/-!
# Composition of arrows in the homotopy bicategory

A composition witness is a pinned triangle whose sides are the 1-morphisms of its sides. So the
composition functor of a complete fold Segal space goes to the composition of the homotopy
bicategory of its 1- and 2-cells, naturally in arrows between arrows.

* `BraidedDualizability.Reading.triangleCompIso`: a functor to triangles compares its long sides
  with the composites of its short sides.
* `BraidedDualizability.Reading.witnessPoints`: witnesses as pinned triangles.
* `BraidedDualizability.Reading.markedCompIso`: the comparison of composition functors.
* `BraidedDualizability.Reading.markedCompIso_natural`: its naturality, with whiskerings.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace BraidedDualizability.Reading

section Bicat

universe w' w u'

/-- Composition of a bicategory as a functor of two variables. -/
def horCompFunctor {B : Type u'} [Bicategory.{w, w'} B] (a b c : B) :
    (a ⟶ b) × (b ⟶ c) ⥤ (a ⟶ c) where
  obj p := p.1 ≫ p.2
  map {p q} φ := φ.1 ▷ p.2 ≫ q.1 ◁ φ.2
  map_id p := by simp
  map_comp {p q r} φ ψ := by
    simp only [prod_comp, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Category.assoc]
    rw [← Bicategory.whisker_exchange_assoc]

end Bicat

section Functors

variable {U A B P Q R D : Type*} [Category U] [Category A] [Category B] [Category P] [Category Q]
  [Category R] [Category D]

/-- A comparison along an equivalence to pairs gives one after its inverse. -/
def compIsoOfWitness (E : U ≌ A × B) {F : U ⥤ A} {G : U ⥤ B}
    (hE : E.functor = Functor.prod' F G) (T : U ⥤ D) (L : D ⥤ R) (M : A ⥤ P) (N : B ⥤ Q)
    (K : P × Q ⥤ R) (i : T ⋙ L ≅ Functor.prod' (F ⋙ M) (G ⋙ N) ⋙ K) :
    (E.inverse ⋙ T) ⋙ L ≅ M.prod N ⋙ K :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E.inverse i ≪≫
    Functor.isoWhiskerLeft E.inverse (eqToIso (show Functor.prod' (F ⋙ M) (G ⋙ N) ⋙ K =
      E.functor ⋙ M.prod N ⋙ K by rw [hE]; rfl)) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫
        Functor.leftUnitor _

end Functors

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{v})} {S : Type v}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}

/-- A 1-morphism as a point of the edges. -/
def pointFunctor (a b : MarkedBicat h) : (a ⟶ b) ⥤ HoPoint (h.isPinned.segal 1) where
  obj f := MarkedArr.point f
  map φ := φ

instance (a b : MarkedBicat h) : (pointFunctor a b).Faithful :=
  ⟨fun e => e⟩

variable {C : Type*} [Category C] {a b c : MarkedBicat h} (T : C ⥤ HoPoint (h.isPinned.segal 2))
  {F₁ : C ⥤ (a ⟶ b)} {F₂ : C ⥤ (b ⟶ c)} {F₃ : C ⥤ (a ⟶ c)}

/-- The image of a cell, in terms of a functor through which it factors. -/
theorem face_map_eq {θ : ⦋1⦌ ⟶ ⦋2⦌} {F : C ⥤ HoPoint (h.isPinned.segal 1)}
    (hF : T ⋙ HoPoint.map (W.map θ.op) = F) {p q : C} (φ : p ⟶ q) {e e' : levelPoint W 1}
    (hx : levelMap θ (T.obj p).point = e) (hy : levelMap θ (T.obj q).point = e')
    (he : e = (F.obj p).point) (he' : e' = (F.obj q).point) :
    h.isPinned.face θ hx hy (T.map φ) =
      eqToHom (congrArg HoPoint.mk he) ≫ F.map φ ≫ eqToHom (congrArg HoPoint.mk he').symm := by
  subst hF he he'
  simp
  rfl

/-- An equality cell after a cell with renamed ends. -/
theorem conj_comp_eqToHom {D : Type*} [Category D] {a b c d : D} (e : a = b) (f : b ⟶ c)
    (e' : d = c) : (eqToHom e ≫ f ≫ eqToHom e'.symm) ≫ eqToHom e' = eqToHom e ≫ f := by
  subst e e'
  simp

/-- An equality cell before a cell with renamed ends. -/
theorem eqToHom_comp_conj {D : Type*} [Category D] {a b c d e : D} (p : a = b) (f : b ⟶ c)
    (g : c ⟶ d) (k : d ⟶ e) : eqToHom p.symm ≫ (eqToHom p ≫ f ≫ g) ≫ k = f ≫ g ≫ k := by
  subst p
  simp

variable
  (h₂ : T ⋙ HoPoint.map (W.map (SimplexCategory.δ (2 : Fin 3)).op) = F₁ ⋙ pointFunctor a b)
  (h₀ : T ⋙ HoPoint.map (W.map (SimplexCategory.δ (0 : Fin 3)).op) = F₂ ⋙ pointFunctor b c)
  (h₁ : T ⋙ HoPoint.map (W.map (SimplexCategory.δ (1 : Fin 3)).op) = F₃ ⋙ pointFunctor a c)

include h₂ in
/-- The first sides of the triangles. -/
theorem edgeOf_triangle_first (w : C) :
    edgeOf W (T.obj w).point 0 1 = MarkedArr.edge (F₁.obj w) :=
  (levelMap_δ_two_self _).symm.trans (congrArg HoPoint.point (Functor.congr_obj h₂ w))

include h₀ in
/-- The second sides of the triangles. -/
theorem edgeOf_triangle_second (w : C) :
    edgeOf W (T.obj w).point 1 2 = MarkedArr.edge (F₂.obj w) :=
  (levelMap_δ_zero_self _).symm.trans (congrArg HoPoint.point (Functor.congr_obj h₀ w))

include h₁ in
/-- The long sides of the triangles. -/
theorem edgeOf_triangle_long (w : C) :
    edgeOf W (T.obj w).point 0 2 = MarkedArr.edge (F₃.obj w) :=
  (levelMap_δ_one_self _).symm.trans (congrArg HoPoint.point (Functor.congr_obj h₁ w))

/-- The cell from the long side of a triangle to the composite of its short sides. -/
def triangleBracket (w : C) :
    (⟨edgeOf W (T.obj w).point 0 2⟩ : HoPoint (h.isPinned.segal 1)) ⟶
      (pointFunctor a c).obj ((Functor.prod' F₁ F₂ ⋙ horCompFunctor a b c).obj w) :=
  bracket (by decide) (by decide)
    (eqToHom (congrArg HoPoint.mk (edgeOf_triangle_first T h₂ w)))
    (eqToHom (congrArg HoPoint.mk (edgeOf_triangle_second T h₀ w)))

/-- It is invertible. -/
theorem isIso_triangleBracket (w : C) : IsIso (triangleBracket T h₂ h₀ w) :=
  isIso_bracket _ _

/-- The long side of a triangle is the composite of its short sides. -/
def triangleCompIsoApp (w : C) : F₃.obj w ≅ (Functor.prod' F₁ F₂ ⋙ horCompFunctor a b c).obj w :=
  isoOfCell (eqToIso (congrArg HoPoint.mk (edgeOf_triangle_long T h₁ w)).symm ≪≫
    @asIso _ _ _ _ (triangleBracket T h₂ h₀ w) (isIso_triangleBracket T h₂ h₀ w))

/-- The cell of the comparison at a triangle. -/
theorem pointFunctor_map_triangleCompIsoApp (w : C) :
    (pointFunctor a c).map (triangleCompIsoApp T h₂ h₀ h₁ w).hom =
      eqToHom (congrArg HoPoint.mk (edgeOf_triangle_long T h₁ w)).symm ≫
        triangleBracket T h₂ h₀ w :=
  rfl

/-- The brackets of a functor to triangles are natural. -/
theorem triangleBracket_natural {w w' : C} (φ : w ⟶ w') :
    triangleBracket T h₂ h₀ w ≫
        (pointFunctor a c).map ((Functor.prod' F₁ F₂ ⋙ horCompFunctor a b c).map φ) =
      (eqToHom (congrArg HoPoint.mk (edgeOf_triangle_long T h₁ w)) ≫
        (F₃ ⋙ pointFunctor a c).map φ ≫
          eqToHom (congrArg HoPoint.mk (edgeOf_triangle_long T h₁ w')).symm) ≫
        triangleBracket T h₂ h₀ w' := by
  have e := bracket_whisker_eq_face_two (h := h) (f := F₁.obj w) (f' := F₁.obj w')
    (g := F₂.obj w) (g' := F₂.obj w') (T.map φ)
    (α := eqToHom (congrArg HoPoint.mk (edgeOf_triangle_first T h₂ w)))
    (β := eqToHom (congrArg HoPoint.mk (edgeOf_triangle_second T h₀ w)))
    (α' := eqToHom (congrArg HoPoint.mk (edgeOf_triangle_first T h₂ w')))
    (β' := eqToHom (congrArg HoPoint.mk (edgeOf_triangle_second T h₀ w')))
    (φ := F₁.map φ) (ψ := F₂.map φ)
    ((congrArg (fun t => t ≫ eqToHom _) (face_map_eq (h := h) T h₂ φ _ _
      (edgeOf_triangle_first T h₂ w) (edgeOf_triangle_first T h₂ w'))).trans
        (conj_comp_eqToHom _ _ _))
    ((congrArg (fun t => t ≫ eqToHom _) (face_map_eq (h := h) T h₀ φ _ _
      (edgeOf_triangle_second T h₀ w) (edgeOf_triangle_second T h₀ w'))).trans
        (conj_comp_eqToHom _ _ _))
  rw [face_map_eq (h := h) T h₁ φ _ _ (edgeOf_triangle_long T h₁ w)
    (edgeOf_triangle_long T h₁ w')] at e
  exact e

/-- **A functor to triangles compares long sides with composites of short sides.** -/
def triangleCompIso : F₃ ≅ Functor.prod' F₁ F₂ ⋙ horCompFunctor a b c :=
  NatIso.ofComponents (triangleCompIsoApp T h₂ h₀ h₁) fun {w w'} φ => by
    apply (pointFunctor a c).map_injective
    rw [Functor.map_comp, Functor.map_comp, pointFunctor_map_triangleCompIsoApp,
      pointFunctor_map_triangleCompIsoApp]
    exact ((Category.assoc _ _ _).trans ((congrArg
      (fun t => eqToHom (congrArg HoPoint.mk (edgeOf_triangle_long T h₁ w)).symm ≫ t)
      (triangleBracket_natural T h₂ h₀ h₁ φ)).trans (eqToHom_comp_conj _ _ _ _))).symm

end Marked

/-- The composition witnesses over three objects of a complete space form a complete space. -/
theorem isCompleteNFoldSegal_compSpace {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)}
    (hX : IsCompleteNFoldSegal X) (x y z : X.Obj) :
    IsCompleteNFoldSegal (X.compSpace x y z) :=
  ⟨hX.1.compSpace x y z,
    fun K => kanComplex_compSpace_obj (fun M => hX.2.1 M.unop) x y z (op K), fun i =>
    have c : ∀ a : SimplexCategory, SatisfiesCSS (X.curry.obj (op a)) i :=
      fun a => (hX.2.2 i.succ).curry_obj a
    SatisfiesCSS.hoPullbackFunctor _ _ (c ⦋2⦌) ((c ⦋0⦌).tensor ((c ⦋0⦌).tensor (c ⦋0⦌)))
      (satisfiesCSS_const_point i)⟩

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsCompleteNFoldSegal X)
  (x y z : X.Obj)

/-- Witnesses and arrows between them, on the points of the pinned triangles. -/
def witnessPoints : hoCat (X.compSpace x y z) ⥤
    HoPoint ((isMarked_levelCells hX.1.1).isPinned.segal 2) :=
  toPoints (isCompleteNFoldSegal_compSpace hX x y z) ⋙ HoPoint.map (pinComp X x y z)

/-- The first sides of witnesses are their first arrows. -/
theorem witnessPoints_δ_two :
    witnessPoints hX x y z ⋙
        HoPoint.map ((pinned (X.cells 1)).map (SimplexCategory.δ (2 : Fin 3)).op) =
      (hoCat.map (X.compFirst x y z) ⋙ markedHom hX x y) ⋙
        pointFunctor (markedObj hX x) (markedObj hX y) := by
  rw [witnessPoints, Functor.assoc, ← HoPoint.map_comp, pinComp_δ_two, HoPoint.map_comp,
    ← Functor.assoc, ← toPoints_naturality, Functor.assoc]
  rfl

/-- The second sides of witnesses are their second arrows. -/
theorem witnessPoints_δ_zero :
    witnessPoints hX x y z ⋙
        HoPoint.map ((pinned (X.cells 1)).map (SimplexCategory.δ (0 : Fin 3)).op) =
      (hoCat.map (X.compSecond x y z) ⋙ markedHom hX y z) ⋙
        pointFunctor (markedObj hX y) (markedObj hX z) := by
  rw [witnessPoints, Functor.assoc, ← HoPoint.map_comp, pinComp_δ_zero, HoPoint.map_comp,
    ← Functor.assoc, ← toPoints_naturality, Functor.assoc]
  rfl

/-- The long sides of witnesses are their composites. -/
theorem witnessPoints_δ_one :
    witnessPoints hX x y z ⋙
        HoPoint.map ((pinned (X.cells 1)).map (SimplexCategory.δ (1 : Fin 3)).op) =
      (hoCat.map (X.compComposite x y z) ⋙ markedHom hX x z) ⋙
        pointFunctor (markedObj hX x) (markedObj hX z) := by
  rw [witnessPoints, Functor.assoc, ← HoPoint.map_comp, pinComp_δ_one, HoPoint.map_comp,
    ← Functor.assoc, ← toPoints_naturality, Functor.assoc]
  rfl

/-- **Composition of arrows is composition in the homotopy bicategory.** -/
def markedCompIso :
    compFunctor hX x y z ⋙ markedHom hX x z ≅
      (markedHom hX x y).prod (markedHom hX y z) ⋙
        horCompFunctor (markedObj hX x) (markedObj hX y) (markedObj hX z) :=
  compIsoOfWitness (sidesEquivalence hX x y z) (F := hoCat.map (X.compFirst x y z))
    (G := hoCat.map (X.compSecond x y z)) rfl (hoCat.map (X.compComposite x y z))
    (markedHom hX x z) (markedHom hX x y) (markedHom hX y z)
    (horCompFunctor (markedObj hX x) (markedObj hX y) (markedObj hX z))
    (triangleCompIso (witnessPoints hX x y z) (witnessPoints_δ_two hX x y z)
      (witnessPoints_δ_zero hX x y z) (witnessPoints_δ_one hX x y z))

variable {x y z}

/-- The comparison at two arrows. -/
abbrev markedCompIsoApp (p : hoCat (X.homSpace x y)) (q : hoCat (X.homSpace y z)) :
    (markedHom hX x z).obj ((compFunctor hX x y z).obj (p, q)) ≅
      (markedHom hX x y).obj p ≫ (markedHom hX y z).obj q :=
  (markedCompIso hX x y z).app (p, q)

/-- The comparison of composites is natural in arrows between arrows. -/
theorem markedCompIso_natural {p p' : hoCat (X.homSpace x y)} {q q' : hoCat (X.homSpace y z)}
    (φ : p ⟶ p') (ψ : q ⟶ q') :
    (markedHom hX x z).map ((compFunctor hX x y z).map (Prod.mkHom φ ψ)) ≫
        (markedCompIsoApp hX p' q').hom =
      (markedCompIsoApp hX p q).hom ≫
        (markedHom hX x y).map φ ▷ (markedHom hX y z).obj q ≫
          (markedHom hX x y).obj p' ◁ (markedHom hX y z).map ψ :=
  (markedCompIso hX x y z).hom.naturality (Prod.mkHom φ ψ)

end BraidedDualizability.Reading

end
