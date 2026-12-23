import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.BarTwoCells
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.DoubleNerveBicategory
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.OrderArrows
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.SimplexFaces
import Canon.Lemmas.HigherCat.MonoidNerveComplete
import Canon.Lemmas.HigherCat.PathArrow
import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags

/-!
# Tests of the bicategory of an n-fold Segal space

The 1-morphisms are the objects of the mapping objects and the 2-morphisms the path components of
their spaces of arrows. The short edges of a triangle compose to its long edge, the first edge
first, and the identity is the identity arrow, isomorphic to the degeneracy of every point over
the object. The choices of quasi-inverses and of points change composites and identities only by
unique compatible isomorphisms, and the associator is the only comparison of the two readings of a
3-simplex. The unitors read the degeneracies. The nerve of a category in the first direction
gives back the category, and along `0 < 1` the 1-morphisms have a direction; in
the double nerves of ordered monoids they compose by the product, the first factor on the left,
and the 2-morphisms follow the order; in a bar construction parallel 2-morphisms differ.
-/

namespace CobordismLurie.IsSegalDiagram

namespace SpaceTests

universe u

open CategoryTheory CategoryTheory.Prod Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace LabelledSimplex

section General

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X) {a b c d : X.Obj}

/-- The 1-morphisms from `a` to `b` are the objects of the mapping object, each once. -/
theorem bijective_arrow :
    Function.Bijective (fun f : @Quiver.Hom X.Obj (bicategory hX).toQuiver a b =>
      (show (X.homSpace a b).Obj from FirstHoCat.obj f)) :=
  ⟨fun _ _ e => congrArg FirstHoCat.mk e, fun x => ⟨⟨x⟩, rfl⟩⟩

/-- The 2-morphisms are the path components of the spaces of arrows of the mapping object. -/
theorem twoMorphisms_eq (f g : level (simplexDiagram hX).toFunctor (pair a b)) :
    ((bicategory hX).homCategory a b).Hom f g = SSet.π₀
      (((X.homSpace a b).homSpace (FirstHoCat.obj f) (FirstHoCat.obj g)).obj
        (op (zeroIndex n))) :=
  rfl

/-- The short edges of an object over three objects compose to its long edge, first edge first. -/
theorem nonempty_iso_comp_edges (T : level (simplexDiagram hX).toFunctor (triple a b c)) :
    Nonempty ((bicategory hX).comp ((pr (simplexDiagram hX).toFunctor (edge₀₁ a b c)).obj T)
        ((pr (simplexDiagram hX).toFunctor (edge₁₂ a b c)).obj T) ≅
      (pr (simplexDiagram hX).toFunctor (edge₀₂ a b c)).obj T) :=
  ⟨((isSegalDiagram_simplexDiagram hX).pairIso a b c).app T⟩

/-- In these terms a witness composes its first arrow and then its second to its composite. -/
theorem edges_witness (T : level (simplexDiagram hX).toFunctor (triple a b c)) :
    FirstHoCat.obj ((pr (simplexDiagram hX).toFunctor (edge₀₁ a b c)).obj T) =
        objMap (X.compFirst a b c) T.obj ∧
      FirstHoCat.obj ((pr (simplexDiagram hX).toFunctor (edge₁₂ a b c)).obj T) =
        objMap (X.compSecond a b c) T.obj ∧
      FirstHoCat.obj ((pr (simplexDiagram hX).toFunctor (edge₀₂ a b c)).obj T) =
        objMap (X.compComposite a b c) T.obj :=
  ⟨congrArg (fun φ => objMap φ T.obj) (simplexMap_edge₀₁ X a b c),
    congrArg (fun φ => objMap φ T.obj) (simplexMap_edge₁₂ X a b c),
    congrArg (fun φ => objMap φ T.obj) (simplexMap_edge₀₂ X a b c)⟩

/-- The composition is that of any quasi-inverse, by exactly one natural isomorphism compatible
with the triangles. -/
theorem existsUnique_comp_iso
    (H : level (simplexDiagram hX).toFunctor (pair a b) ×
      level (simplexDiagram hX).toFunctor (pair b c) ⥤
      level (simplexDiagram hX).toFunctor (pair a c))
    (e : pairFunctor (simplexDiagram hX).toFunctor a b c ⋙ H ≅
      pr (simplexDiagram hX).toFunctor (edge₀₂ a b c)) :
    (∀ f g, (bicategory hX).comp f g =
        ((isSegalDiagram_simplexDiagram hX).compFunctor a b c).obj (f, g)) ∧
      ∃! θ : (isSegalDiagram_simplexDiagram hX).compFunctor a b c ≅ H,
        Functor.isoWhiskerLeft (pairFunctor (simplexDiagram hX).toFunctor a b c) θ =
          (isSegalDiagram_simplexDiagram hX).pairIso a b c ≪≫ e.symm :=
  have := (isSegalDiagram_simplexDiagram hX).isEquivalence_pairFunctor a b c
  ⟨fun _ _ => rfl,
    let F := (Functor.whiskeringLeft _ _ (level (simplexDiagram hX).toFunctor (pair a c))).obj
      (pairFunctor (simplexDiagram hX).toFunctor a b c)
    let χ := (isSegalDiagram_simplexDiagram hX).pairIso a b c ≪≫ e.symm
    ⟨F.preimageIso χ, Iso.ext (F.map_preimage χ.hom), fun _ h =>
      Iso.ext (F.map_injective ((congrArg Iso.hom h).trans (F.map_preimage χ.hom).symm))⟩⟩

/-- The identity of an object is the identity arrow of its mapping object. -/
theorem obj_id : FirstHoCat.obj ((bicategory hX).id a) = X.idHom a :=
  HomotopyBicategory.arrow_id (X := X) (hX := hX) ⟨a⟩

/-- An identity is isomorphic to the degenerate edge of every object over every simplex through
the object. -/
theorem nonempty_iso_id_degenerate {t : LabelledSimplex X.Obj} (w : point a ⟶ t)
    (W : level (simplexDiagram hX).toFunctor t) :
    Nonempty ((bicategory hX).id a ≅ (pr (simplexDiagram hX).toFunctor (degen a ≫ w)).obj W) :=
  ⟨(isSegalDiagram_simplexDiagram hX).baseIso (HomotopyBicategory.basePoint hX) w W⟩

/-- With other points over the objects the identities change by exactly one family of
isomorphisms, one at each object, that carries the unitors of all 1-morphisms to each other. -/
theorem existsUnique_iso_id_change_point
    (base' : ∀ a : X.Obj, level (simplexDiagram hX).toFunctor (point a)) :
    ∃! u : ∀ a : X.Obj, (bicategory hX).id a ≅ unitObj base' a,
      ∀ (a b : X.Obj) (f : level (simplexDiagram hX).toFunctor (pair a b)),
        ((isSegalDiagram_simplexDiagram hX).compFunctor a a b).map ((u a).hom ×ₘ 𝟙 f) ≫
            ((isSegalDiagram_simplexDiagram hX).leftIso base' f).hom =
          ((bicategory hX).leftUnitor f).hom ∧
        ((isSegalDiagram_simplexDiagram hX).compFunctor a b b).map (𝟙 f ×ₘ (u b).hom) ≫
            ((isSegalDiagram_simplexDiagram hX).rightIso base' f).hom =
          ((bicategory hX).rightUnitor f).hom := by
  have hP := isSegalDiagram_simplexDiagram hX
  let base := HomotopyBicategory.basePoint hX
  refine existsUnique_of_exists_of_unique
    ⟨fun a => (pr (simplexDiagram hX).toFunctor (degen a)).mapIso (hP.zeroIso _ _),
      fun a b f => ⟨?_, ?_⟩⟩
    fun u u' h h' => funext fun a => Iso.ext ?_
  · change _ ≫ (hP.leftIso base' f).hom = (hP.leftIso base f).hom
    rw [← cancel_mono ((idIso).app f).hom, Category.assoc,
      hP.leftIso_fold (x := f) base' ((pair a b).vertex 0) rfl (TriangleOn.unitLeft _ _ rfl),
      hP.leftIso_fold (x := f) base ((pair a b).vertex 0) rfl (TriangleOn.unitLeft _ _ rfl),
      hP.map_comp_fold, Category.id_comp]
    refine congrArg (fun v => hP.fold _ v ((idIso).app f).hom) ?_
    simp only [baseIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← Functor.map_comp]
    exact congrArg (fun v => (pr (simplexDiagram hX).toFunctor (degen a)).map v ≫ _)
      (hP.zero_hom_ext _ _)
  · change _ ≫ (hP.rightIso base' f).hom = (hP.rightIso base f).hom
    rw [← cancel_mono ((idIso).app f).hom, Category.assoc,
      hP.rightIso_fold (x := f) base' ((pair a b).vertex 1) rfl (TriangleOn.unitRight _ _ rfl),
      hP.rightIso_fold (x := f) base ((pair a b).vertex 1) rfl (TriangleOn.unitRight _ _ rfl),
      hP.map_comp_fold, Category.id_comp]
    refine congrArg (fun v => hP.fold _ ((idIso).app f).hom v) ?_
    simp only [baseIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← Functor.map_comp]
    exact congrArg (fun v => (pr (simplexDiagram hX).toFunctor (degen b)).map v ≫ _)
      (hP.zero_hom_ext _ _)
  · have key := (cancel_mono _).1
      ((h a a (unitObj base a)).1.trans (h' a a (unitObj base a)).1.symm)
    rw [hP.map_unit_right, hP.map_unit_right] at key
    exact (cancel_mono _).1 ((cancel_epi _).1 key)

/-- The associator followed by the folding on the right is the folding on the left, over every
3-simplex. -/
theorem associator_fold {t : LabelledSimplex X.Obj} {ea : pair a b ⟶ t} {eb : pair b c ⟶ t}
    {ez : pair c d ⟶ t} {eab : pair a c ⟶ t} {ebc : pair b d ⟶ t} {eabc : pair a d ⟶ t}
    (s₁ : TriangleOn ea eb eab) (s₂ : TriangleOn eb ez ebc) (s₃ : TriangleOn eab ez eabc)
    (s₄ : TriangleOn ea ebc eabc) {W : level (simplexDiagram hX).toFunctor t}
    {x : level (simplexDiagram hX).toFunctor (pair a b)}
    {y : level (simplexDiagram hX).toFunctor (pair b c)}
    {z : level (simplexDiagram hX).toFunctor (pair c d)}
    (ix : x ⟶ (pr (simplexDiagram hX).toFunctor ea).obj W)
    (iy : y ⟶ (pr (simplexDiagram hX).toFunctor eb).obj W)
    (iz : z ⟶ (pr (simplexDiagram hX).toFunctor ez).obj W) :
    ((bicategory hX).associator x y z).hom ≫ (isSegalDiagram_simplexDiagram hX).fold s₄ ix
        ((isSegalDiagram_simplexDiagram hX).fold s₂ iy iz) =
      (isSegalDiagram_simplexDiagram hX).fold s₃
        ((isSegalDiagram_simplexDiagram hX).fold s₁ ix iy) iz :=
  (isSegalDiagram_simplexDiagram hX).assocIso_fold s₁ s₂ s₃ s₄ ix iy iz

/-- It is the only 2-morphism with that property at one 3-simplex with edges isomorphic to the
three 1-morphisms. -/
theorem associator_unique {t : LabelledSimplex X.Obj} {ea : pair a b ⟶ t} {eb : pair b c ⟶ t}
    {ez : pair c d ⟶ t} {eab : pair a c ⟶ t} {ebc : pair b d ⟶ t} {eabc : pair a d ⟶ t}
    (s₁ : TriangleOn ea eb eab) (s₂ : TriangleOn eb ez ebc) (s₃ : TriangleOn eab ez eabc)
    (s₄ : TriangleOn ea ebc eabc) {W : level (simplexDiagram hX).toFunctor t}
    {x : level (simplexDiagram hX).toFunctor (pair a b)}
    {y : level (simplexDiagram hX).toFunctor (pair b c)}
    {z : level (simplexDiagram hX).toFunctor (pair c d)}
    (ix : x ≅ (pr (simplexDiagram hX).toFunctor ea).obj W)
    (iy : y ≅ (pr (simplexDiagram hX).toFunctor eb).obj W)
    (iz : z ≅ (pr (simplexDiagram hX).toFunctor ez).obj W)
    (θ : (bicategory hX).comp ((bicategory hX).comp x y) z ⟶
      (bicategory hX).comp x ((bicategory hX).comp y z))
    (h : θ ≫ (isSegalDiagram_simplexDiagram hX).fold s₄ ix.hom
        ((isSegalDiagram_simplexDiagram hX).fold s₂ iy.hom iz.hom) =
      (isSegalDiagram_simplexDiagram hX).fold s₃
        ((isSegalDiagram_simplexDiagram hX).fold s₁ ix.hom iy.hom) iz.hom) :
    θ = ((bicategory hX).associator x y z).hom :=
  (cancel_mono ((isSegalDiagram_simplexDiagram hX).fold s₄ ix.hom
      ((isSegalDiagram_simplexDiagram hX).fold s₂ iy.hom iz.hom))).1
    (h.trans (associator_fold hX s₁ s₂ s₃ s₄ ix.hom iy.hom iz.hom).symm)

/-- The unitors read the degeneracies over every simplex. -/
theorem unitors_fold {t : LabelledSimplex X.Obj} {e : pair a b ⟶ t} (w : point a ⟶ t)
    (w' : point b ⟶ t) (hw : pos w 0 = pos e 0) (hw' : pos w' 0 = pos e 1)
    (s : TriangleOn (degen a ≫ w) e e) (s' : TriangleOn e (degen b ≫ w') e)
    {W : level (simplexDiagram hX).toFunctor t} {x : level (simplexDiagram hX).toFunctor (pair a b)}
    (ix : x ⟶ (pr (simplexDiagram hX).toFunctor e).obj W) :
    ((bicategory hX).leftUnitor x).hom ≫ ix = (isSegalDiagram_simplexDiagram hX).fold s
        ((isSegalDiagram_simplexDiagram hX).baseIso (HomotopyBicategory.basePoint hX) w W).hom
        ix ∧
      ((bicategory hX).rightUnitor x).hom ≫ ix = (isSegalDiagram_simplexDiagram hX).fold s' ix
        ((isSegalDiagram_simplexDiagram hX).baseIso (HomotopyBicategory.basePoint hX) w' W).hom :=
  ⟨(isSegalDiagram_simplexDiagram hX).leftIso_fold _ w hw s ix,
    (isSegalDiagram_simplexDiagram hX).rightIso_fold _ w' hw' s' ix⟩

/-- A 2-morphism whiskered on the right agrees on the long edge with the 2-morphism composed
before folding, and likewise on the left. -/
theorem whisker_fold {t : LabelledSimplex X.Obj} {ea : pair a b ⟶ t} {eb : pair b c ⟶ t}
    {ec : pair a c ⟶ t} (s : TriangleOn ea eb ec) {W : level (simplexDiagram hX).toFunctor t}
    {x x' : level (simplexDiagram hX).toFunctor (pair a b)}
    {y y' : level (simplexDiagram hX).toFunctor (pair b c)}
    (φ : x ⟶ x') (ψ : y ⟶ y') (ix : x' ⟶ (pr (simplexDiagram hX).toFunctor ea).obj W)
    (iy : y' ⟶ (pr (simplexDiagram hX).toFunctor eb).obj W) :
    (bicategory hX).whiskerRight φ y' ≫ (isSegalDiagram_simplexDiagram hX).fold s ix iy =
        (isSegalDiagram_simplexDiagram hX).fold s (φ ≫ ix) iy ∧
      (bicategory hX).whiskerLeft x' ψ ≫ (isSegalDiagram_simplexDiagram hX).fold s ix iy =
        (isSegalDiagram_simplexDiagram hX).fold s ix (ψ ≫ iy) :=
  ⟨((isSegalDiagram_simplexDiagram hX).map_comp_fold s φ (𝟙 y') ix iy).trans
      (congrArg _ (Category.id_comp iy)),
    ((isSegalDiagram_simplexDiagram hX).map_comp_fold s (𝟙 x') ψ ix iy).trans
      (congrArg (fun v => (isSegalDiagram_simplexDiagram hX).fold s v _) (Category.id_comp ix))⟩

/-- Two components of a space of arrows of a mapping object are two parallel 2-morphisms. -/
theorem exists_two_twoMorphisms_of_cells
    (h : ∃ W : (X.homSpace a b).Obj, ∃ u v : SSet.π₀
      (((X.homSpace a b).homSpace W W).obj (op (zeroIndex n))), u ≠ v) :
    ∃ (f : level (simplexDiagram hX).toFunctor (pair a b))
      (φ ψ : ((bicategory hX).homCategory a b).Hom f f), φ ≠ ψ := by
  obtain ⟨W, u, v, h⟩ := h
  exact ⟨⟨W⟩, u, v, h⟩

/-- The homotopy 2-category has this composition, these identities and whiskerings, this
associator and these unitors. -/
theorem homotopyBicategory_eq {a b c d : HomotopyBicategory X hX} (f f' : a ⟶ b) (g g' : b ⟶ c)
    (k : c ⟶ d) (φ : f ⟶ f') (ψ : g ⟶ g') :
    f ≫ g = (bicategory hX).comp f g ∧ 𝟙 a = (bicategory hX).id a.obj ∧
      (Bicategory.associator f g k).hom = ((bicategory hX).associator f g k).hom ∧
      (Bicategory.leftUnitor f).hom = ((bicategory hX).leftUnitor f).hom ∧
      (Bicategory.rightUnitor f).hom = ((bicategory hX).rightUnitor f).hom ∧
      Bicategory.whiskerLeft f ψ = (bicategory hX).whiskerLeft f ψ ∧
      Bicategory.whiskerRight φ g = (bicategory hX).whiskerRight φ g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end General

/-- An arrow of an arrow space has ends joined to its source and target. -/
theorem exists_ends {Y : NUpleSimplicialSpace.{u} (0 + 1)} {p q : Y.Obj}
    (e : (Y.homSpace p q).Obj) : ∃ c : (Y.zeroSlice _⦋1⦌) _⦋0⦌,
      Nonempty (SSet.Edge (edgeSource Y.zeroSlice c) (Y.objZero p)) ∧
        Nonempty (SSet.Edge (edgeTarget Y.zeroSlice c) (Y.objZero q)) :=
  mapSpace.exists_edges Y.zeroSlice e

/-- A map carries a cell to an arrow with ends joined to the images of its ends. -/
theorem exists_ends_map {Z Y : NUpleSimplicialSpace.{u} (0 + 1)} {h : IsSegalSpace Z.zeroSlice}
    (ψ : Z ⟶ Y) {p q : FirstHoCat Z h} (φ : p ⟶ q) : ∃ c : (Y.zeroSlice _⦋1⦌) _⦋0⦌,
      Nonempty (SSet.Edge (edgeSource Y.zeroSlice c) (Y.objZero (objMap ψ p.obj))) ∧
        Nonempty (SSet.Edge (edgeTarget Y.zeroSlice c) (Y.objZero (objMap ψ q.obj))) :=
  let ⟨e, _⟩ := SSet.π₀.mk_surjective φ
  exists_ends (objMap (homSpaceMap ψ p.obj q.obj) e)

section CategoryNerve

variable {C : Type u} [SmallCategory C]

/-- The nerve of a category in the first of two directions. -/
abbrev nerveTwo (C : Type u) [SmallCategory C] : NUpleSimplicialSpace.{u} (0 + 2) :=
  (discreteSpace.obj (nerve C)).extension

/-- It is a 2-fold Segal space. -/
theorem isNFoldSegal_nerveTwo (C : Type u) [SmallCategory C] : IsNFoldSegal (nerveTwo C) :=
  isNFoldSegal_extension (X := discreteSpace.obj (nerve C))
    (fun _ => discrete_kanComplex _) (discreteSpace.isNFoldSegal_nerve C)

variable {hX : IsNFoldSegal (nerveTwo C)}

/-- The simplex of the nerve under an object over a simplex. -/
noncomputable def nerveSimplex {t : LabelledSimplex (nerveTwo C).Obj}
    (w : level (simplexDiagram (n := 0) hX).toFunctor t) : (nerve C).obj (op ⦋t.len⦌) :=
  objMap (hoPullbackFunctor.fst _ _ : simplexSpace (nerveTwo C) t.vert ⟶ _) w.obj

/-- The functor of a map of simplices applies its simplicial operator. -/
theorem nerveSimplex_pr {s t : LabelledSimplex (nerveTwo C).Obj} (e : s ⟶ t)
    (w : level (simplexDiagram (n := 0) hX).toFunctor t) :
    nerveSimplex ((pr (simplexDiagram hX).toFunctor e).obj w) =
      (nerve C).map e.1.op (nerveSimplex w) := by
  have h : simplexMap (nerveTwo C) e ≫ hoPullbackFunctor.fst _ _ =
      hoPullbackFunctor.fst _ _ ≫ (nerveTwo C).curry.map e.1.op :=
    hoPullbackFunctor.map_fst _ _ _ _ _
  exact congrArg (fun ψ : simplexSpace (nerveTwo C) t.vert ⟶ _ => objMap ψ w.obj) h

/-- A 2-morphism joins objects with the same simplex. -/
theorem nerveSimplex_eq_of_hom {t : LabelledSimplex (nerveTwo C).Obj}
    {f g : level (simplexDiagram (n := 0) hX).toFunctor t} (φ : f ⟶ g) :
    nerveSimplex f = nerveSimplex g := by
  let ψ : simplexSpace (nerveTwo C) t.vert ⟶ _ := hoPullbackFunctor.fst _ _
  obtain ⟨c, ⟨p⟩, ⟨q⟩⟩ := exists_ends_map (Y := (nerveTwo C).curry _⦋t.len⦌) ψ φ
  exact (p.src_eq.symm.trans p.tgt_eq).symm.trans (q.src_eq.symm.trans q.tgt_eq)

variable {a b c : (nerveTwo C).Obj}

/-- The edge of a composite is the long face of a triangle on the edges of the factors. -/
theorem exists_triangle (f : level (simplexDiagram (n := 0) hX).toFunctor (pair a b))
    (g : level (simplexDiagram (n := 0) hX).toFunctor (pair b c)) :
    ∃ σ : (nerve C) _⦋2⦌, (nerve C).δ 2 σ = nerveSimplex f ∧ (nerve C).δ 0 σ = nerveSimplex g ∧
      (nerve C).δ 1 σ = nerveSimplex ((bicategory (n := 0) hX).comp f g) := by
  have := (isSegalDiagram_simplexDiagram hX).isEquivalence_pairFunctor a b c
  let E := (pairFunctor (simplexDiagram hX).toFunctor a b c).asEquivalence
  let t := E.inverse.obj (f, g)
  let e := E.counitIso.app (f, g)
  have hd : (edge₀₁ a b c).1 = SimplexCategory.δ 2 ∧ (edge₁₂ a b c).1 = SimplexCategory.δ 0 ∧
      (edge₀₂ a b c).1 = SimplexCategory.δ 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  obtain ⟨h₁, h₂, h₃⟩ := hd
  refine ⟨nerveSimplex t, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (nerveSimplex_eq_of_hom e.hom.1)
    rw [SimplicialObject.δ, ← h₁]
    exact (nerveSimplex_pr (edge₀₁ a b c) t).symm
  · refine Eq.trans ?_ (nerveSimplex_eq_of_hom e.hom.2)
    rw [SimplicialObject.δ, ← h₂]
    exact (nerveSimplex_pr (edge₁₂ a b c) t).symm
  · rw [SimplicialObject.δ, ← h₃]
    exact (nerveSimplex_pr (edge₀₂ a b c) t).symm

/-- The 1-morphisms of the nerve as its edges. -/
noncomputable def nerveEdgeEquiv :
    level (simplexDiagram (n := 0) hX).toFunctor (pair a b) ≃ (nerve C).Edge a b :=
  Equiv.trans ⟨FirstHoCat.obj, FirstHoCat.mk, fun _ => rfl, fun _ => rfl⟩
    (discreteSpace.homObjEquiv (nerve C) a b :)

/-- Its edge is the simplex under the 1-morphism. -/
theorem nerveEdgeEquiv_edge (f : level (simplexDiagram (n := 0) hX).toFunctor (pair a b)) :
    (nerveEdgeEquiv f).edge = nerveSimplex f :=
  rfl

/-- The morphism of a 1-morphism of the nerve. -/
noncomputable def nerveMorphism (f : level (simplexDiagram (n := 0) hX).toFunctor (pair a b)) :
    (nerveEquiv (C := C) a ⟶ nerveEquiv b) :=
  nerve.homEquiv (nerveEdgeEquiv f)

/-- The nerve gives back the category: the 1-morphisms are its morphisms, each once, composed in
the same order with the same identities, and a 2-morphism joins only equal ones. -/
theorem nerve_recovers_category (C : Type u) [SmallCategory C] :
    ∃ hX : IsNFoldSegal (nerveTwo C), ∀ a b c : (nerveTwo C).Obj,
    Function.Bijective (nerveMorphism (hX := hX) (a := a) (b := b)) ∧
      (∀ (f : level (simplexDiagram (n := 0) hX).toFunctor (pair a b))
        (g : level (simplexDiagram (n := 0) hX).toFunctor (pair b c)),
        nerveMorphism ((bicategory (n := 0) hX).comp f g) = nerveMorphism f ≫ nerveMorphism g) ∧
      nerveMorphism ((bicategory (n := 0) hX).id a) = 𝟙 (nerveEquiv (C := C) a) ∧
      ∀ (f g : level (simplexDiagram (n := 0) hX).toFunctor (pair a b)), (f ⟶ g) →
        nerveMorphism f = nerveMorphism g := by
  refine ⟨isNFoldSegal_nerveTwo C, fun a b c => ?_⟩
  let hX := isNFoldSegal_nerveTwo C
  refine ⟨nerve.homEquiv.bijective.comp nerveEdgeEquiv.bijective, fun f g => ?_, ?_,
    fun f g φ => congrArg nerve.homEquiv (SSet.Edge.ext ((nerveEdgeEquiv_edge f).trans
      ((nerveSimplex_eq_of_hom φ).trans (nerveEdgeEquiv_edge g).symm)))⟩
  · obtain ⟨σ, h₂, h₀, h₁⟩ := exists_triangle f g
    exact (nerve.homEquiv_comp (e₀₁ := nerveEdgeEquiv f) (e₁₂ := nerveEdgeEquiv g)
      (e₀₂ := nerveEdgeEquiv ((bicategory (n := 0) hX).comp f g))
      (SSet.Edge.CompStruct.mk σ (h₂.trans (nerveEdgeEquiv_edge _).symm)
        (h₀.trans (nerveEdgeEquiv_edge _).symm) (h₁.trans (nerveEdgeEquiv_edge _).symm))).symm
  · have h : FirstHoCat.obj ((bicategory (n := 0) hX).id a) =
        idHom (n := 0 + 1) (nerveTwo C) a :=
      HomotopyBicategory.arrow_id (X := nerveTwo C) (hX := hX) ⟨a⟩
    refine Eq.trans (congrArg nerve.homEquiv ?_) (nerve.homEquiv_id (C := C) a)
    exact (congrArg (fun u => discreteSpace.homObjEquiv (nerve C) a a u) h :).trans
      (discreteSpace.homObjEquiv_idHom (nerve C) a)

end CategoryNerve

/-- The hypotheses of the tests along the order and in double nerves hold. -/
theorem isNFoldSegal_examples :
    IsNFoldSegal orderTwo ∧ IsNFoldSegal (doubleNerveSpace (Multiplicative ℕ)) ∧
      IsNFoldSegal (doubleNerveSpace UnboundedEnd) :=
  ⟨isNFoldSegal_orderTwo,
    (isCompleteNFoldSegal_monoidNerveSet_comp_discrete (Multiplicative ℕ)
      (fun _ _ => le_antisymm) (fun _ ha => ha.eq_one)).1,
    (isCompleteNFoldSegal_monoidNerveSet_comp_discrete UnboundedEnd
      (fun _ _ => UnboundedEnd.eq_of_le_of_le) fun _ => UnboundedEnd.eq_one_of_isUnit).1⟩

/-- Along the order `0 < 1` there is a 1-morphism from `0` to `1` and none back. -/
theorem oneMorphisms_orderTwo :
    ∃ hY : IsNFoldSegal orderTwo,
      Nonempty (@Quiver.Hom (orderTwo).Obj (bicategory (n := 0) hY).toQuiver
          (nerveEquiv.symm (0 : Fin 2)) (nerveEquiv.symm (1 : Fin 2))) ∧
        IsEmpty (@Quiver.Hom (orderTwo).Obj (bicategory (n := 0) hY).toQuiver
          (nerveEquiv.symm (1 : Fin 2)) (nerveEquiv.symm (0 : Fin 2))) :=
  ⟨isNFoldSegal_orderTwo,
    nonempty_orderTwo_arrows.map fun x =>
      (⟨x⟩ : FirstHoCat _ (isSegalSpace_simplexSpace isNFoldSegal_orderTwo _)),
    ⟨fun p => isEmpty_orderTwo_arrows.false (FirstHoCat.obj p)⟩⟩

/-- In the double nerve of a partially ordered monoid composition is the product, the first
factor on the left, and the identities are the unit. -/
theorem nerveElement_comp_id (M : Type u) [Monoid M] [PartialOrder M]
    (hX : IsNFoldSegal (doubleNerveSpace M)) (a b c : (doubleNerveSpace M).Obj)
    (f : level (simplexDiagram hX).toFunctor (pair a b))
    (g : level (simplexDiagram hX).toFunctor (pair b c)) :
    nerveElement (M := M) (FirstHoCat.obj ((bicategory hX).comp f g)) =
        nerveElement (M := M) (FirstHoCat.obj f) * nerveElement (M := M) (FirstHoCat.obj g) ∧
      nerveElement (M := M) (FirstHoCat.obj ((bicategory hX).id a)) = 1 :=
  ⟨nerveElement_comp (a := (⟨a⟩ : HomotopyBicategory (doubleNerveSpace M) hX)) (b := ⟨b⟩)
      (c := ⟨c⟩) (fun _ _ => le_antisymm) f g,
    nerveElement_id (⟨a⟩ : HomotopyBicategory (doubleNerveSpace M) hX)⟩

/-- In the double nerve of the natural numbers under addition, in their order, there is a
2-morphism from `f` to `g` exactly when the number of `f` is at most that of `g`. -/
theorem nonempty_twoMorphism_iff :
    ∃ hX : IsNFoldSegal (doubleNerveSpace (Multiplicative ℕ)),
      ∀ (a b : (doubleNerveSpace (Multiplicative ℕ)).Obj)
      (f g : level (simplexDiagram hX).toFunctor (pair a b)),
      Nonempty (((bicategory hX).homCategory a b).Hom f g) ↔
        nerveElement (M := Multiplicative ℕ) (FirstHoCat.obj f) ≤
          nerveElement (M := Multiplicative ℕ) (FirstHoCat.obj g) :=
  ⟨isNFoldSegal_examples.2.1, fun a b _ _ =>
    ⟨fun ⟨φ⟩ => nerveElement_le_of_hom (a := (⟨a⟩ : HomotopyBicategory _ _)) (b := ⟨b⟩) φ,
      nonempty_hom_of_nerveElement_le (a := (⟨a⟩ : HomotopyBicategory _ _)) (b := ⟨b⟩)⟩⟩

/-- In the twofold bar construction of the natural numbers parallel 2-morphisms differ. -/
theorem exists_two_twoMorphisms :
    ∀ a : (bar (0 + 2) ℕ).Obj,
      ∃ (f : level (simplexDiagram (bar_isNFoldSegal ℕ)).toFunctor (pair a a))
      (φ ψ : ((bicategory (n := 0) (X := bar (0 + 2) ℕ) (bar_isNFoldSegal ℕ)).homCategory a a).Hom
        f f), φ ≠ ψ := fun a =>
  exists_two_twoMorphisms_of_cells (n := 0) (X := bar (0 + 2) ℕ) (bar_isNFoldSegal ℕ)
    (exists_two_cells_bar a)

/-- A monotone unbounded doubling does not commute with the successor. -/
theorem unboundedEnd_mul_ne : ∃ x y : UnboundedEnd, x * y ≠ y * x :=
  ⟨UnboundedEnd.succ, ⟨⟨fun a => 2 * a, fun _ _ h => Nat.mul_le_mul_left 2 h⟩,
      fun b => ⟨b, Nat.le_mul_of_pos_left b Nat.two_pos⟩⟩,
    fun h => absurd (congrArg (fun z => z.toOrderHom 0) h) (by decide)⟩

/-- In the double nerve of a monoid that is not commutative the composites are the products, and
some differ from the product in the other order. -/
theorem exists_comp_ne :
    ∃ hX : IsNFoldSegal (doubleNerveSpace UnboundedEnd),
      ∀ a : (doubleNerveSpace UnboundedEnd).Obj,
        (∀ f g : level (simplexDiagram hX).toFunctor (pair a a),
          nerveElement (M := UnboundedEnd) (FirstHoCat.obj ((bicategory hX).comp f g)) =
            nerveElement (M := UnboundedEnd) (FirstHoCat.obj f) *
              nerveElement (M := UnboundedEnd) (FirstHoCat.obj g)) ∧
        ∃ f g : level (simplexDiagram hX).toFunctor (pair a a),
          nerveElement (M := UnboundedEnd) (FirstHoCat.obj ((bicategory hX).comp f g)) ≠
            nerveElement (M := UnboundedEnd) (FirstHoCat.obj g) *
              nerveElement (M := UnboundedEnd) (FirstHoCat.obj f) := by
  refine ⟨isNFoldSegal_examples.2.2, fun a => ?_⟩
  have h := fun f g => nerveElement_comp
    (a := (⟨a⟩ : HomotopyBicategory (doubleNerveSpace UnboundedEnd) isNFoldSegal_examples.2.2))
    (b := ⟨a⟩) (c := ⟨a⟩) (fun _ _ => UnboundedEnd.eq_of_le_of_le) f g
  refine ⟨h, ?_⟩
  obtain ⟨x, y, hxy⟩ := unboundedEnd_mul_ne
  obtain ⟨f, rfl⟩ := exists_nerveElement_eq a a x
  obtain ⟨g, rfl⟩ := exists_nerveElement_eq a a y
  exact ⟨⟨f⟩, ⟨g⟩, fun e => hxy ((h ⟨f⟩ ⟨g⟩).symm.trans e)⟩

end SpaceTests

end CobordismLurie.IsSegalDiagram
