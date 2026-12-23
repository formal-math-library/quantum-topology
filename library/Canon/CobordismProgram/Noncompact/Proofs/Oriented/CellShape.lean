import Canon.CobordismLow.Structured.Proofs.Local.Setting
import Canon.CobordismProgram.CalabiYau
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CoherentUnions
import Canon.Lemmas.HigherCat.CoherentReindexEval

/-!
# The shape of a cell with unital sides and the faces of a 2-cell

Over the label one the shape of a 2-morphism with unital sides is the square of a 2-cell and its
faces.  Restriction along the map from the square is a weak equivalence from the coherent
transformations out of any union of faces of the 2-cell to the families on their part of the
square, as it is one on each face by the coherent Yoneda lemma.

## Main definitions

* `CobordismProgram.Oriented.cellMaps`, `shapePoint`: maps out of a 2-cell, and the shape.
* `CobordismProgram.Oriented.faceMaps b a`: the maps through a face.
* `CobordismProgram.Oriented.onShape`, `shapeRestrict`: their part of the shape and restriction.

## Main results

* `CobordismProgram.Oriented.isWeakEquivalence_shapeRestrict_faceMaps`: one face.
* `CobordismProgram.Oriented.isWeakEquivalence_shapeRestrict_sides`: the boundary of the square.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (Index)

noncomputable section

namespace CobordismProgram.Oriented

/-- The shape of a 2-morphism with unital sides. -/
abbrev Shape : Type := Ends × UnitalArrowShape

/-- Between two places of the shape there is at most one map. -/
instance subsingleton_shape_hom (w w' : Shape) : Subsingleton (w ⟶ w') :=
  ⟨fun f g ↦ Prod.ext (Subsingleton.elim f.1 g.1) (InducedCategory.hom_ext
    (Prod.ext (Subsingleton.elim f.2.hom.1 g.2.hom.1) (Subsingleton.elim f.2.hom.2 g.2.hom.2)))⟩

/-- The place at a height and an end over the label one. -/
abbrev place (b a : Ends) : Shape := (b, ⟨(1, a), Or.inl rfl⟩)

/-- The maps out of the index of a 2-cell. -/
abbrev cellMaps : Index 2 ⥤ Type := coyoneda.obj (op cellTop)

/-- One element over each place of the shape. -/
abbrev shapePoint : Shape ⥤ Type := (Functor.const Shape).obj PUnit

/-- The map from the top to a place over the label one keeps the label. -/
theorem topHom_place_comp {w w' : Shape} (h : w.2.obj.1 = 1) (h' : w'.2.obj.1 = 1) (f : w ⟶ w') :
    topHom w ≫ unitalCellIndex.map f = topHom w' := by
  obtain ⟨b, ⟨g, a⟩, hw⟩ := w
  obtain ⟨b', ⟨g', a'⟩, hw'⟩ := w'
  obtain rfl : g = 1 := h
  obtain rfl : g' = 1 := h'
  refine Prod.ext ?_ ((squareIndex.map_comp _ (Prod.mkHom f.1 f.2.hom.2)).symm.trans
    (congrArg squareIndex.map (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))))
  exact (congrArg _ (congrArg (ComposableArrows.mk₁ (SegalGamma.unitHom (1 : ℕ))).map
    (Subsingleton.elim f.2.hom.1 (𝟙 _)))).trans ((congrArg _
      (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))

/-- Maps go up in the label. -/
theorem label_eq_one {w w' : Shape} (h : w.2.obj.1 = 1) (f : w ⟶ w') : w'.2.obj.1 = 1 :=
  le_antisymm (Fin.le_last _) (h.symm.trans_le (leOfHom f.2.hom.1))

/-- The places over the label one whose faces are among given maps. -/
def onShape (A : Subfunctor cellMaps) : Subfunctor shapePoint where
  obj w := {_x | w.2.obj.1 = 1 ∧ topHom w ∈ A.obj (unitalCellIndex.obj w)}
  map {w w'} f _ h := by
    refine ⟨label_eq_one h.1 f, ?_⟩
    rw [← topHom_place_comp h.1 (label_eq_one h.1 f) f]
    exact A.map (unitalCellIndex.map f) h.2

/-- Unions go to unions. -/
theorem onShape_sup (A B : Subfunctor cellMaps) : onShape (A ⊔ B) = onShape A ⊔ onShape B :=
  Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦
    ⟨fun ⟨h, h'⟩ ↦ h'.imp (⟨h, ·⟩) (⟨h, ·⟩),
      fun h ↦ h.elim (fun ⟨h, h'⟩ ↦ ⟨h, Or.inl h'⟩) fun ⟨h, h'⟩ ↦ ⟨h, Or.inr h'⟩⟩)

/-- Intersections go to intersections. -/
theorem onShape_inf (A B : Subfunctor cellMaps) : onShape (A ⊓ B) = onShape A ⊓ onShape B :=
  Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦
    ⟨fun ⟨h, h'⟩ ↦ ⟨⟨h, h'.1⟩, ⟨h, h'.2⟩⟩, fun ⟨⟨h, h'⟩, _, h''⟩ ↦ ⟨h, h', h''⟩⟩)

/-- The faces of the places over the label one. -/
def shapeToCell (A : Subfunctor cellMaps) :
    (onShape A).toFunctor ⟶ unitalCellIndex ⋙ A.toFunctor where
  app w := ↾fun x ↦ ⟨topHom w, x.2.2⟩
  naturality w w' f := by
    ext x
    exact Subtype.ext (topHom_place_comp x.2.1 (label_eq_one x.2.1 f) f).symm

variable (G : Index 2 ⥤ SSet.{0})

/-- Restriction of transformations out of maps of the 2-cell to their part of the shape. -/
def shapeRestrict (A : Subfunctor cellMaps) :
    setsNat G A ⟶ setsNat (unitalCellIndex ⋙ G) (onShape A) :=
  coherentNat.reindex unitalCellIndex _ _ ≫
    coherentNat.precomp (Functor.whiskerRight (shapeToCell A) discrete) _

/-- Restriction to the shape is natural in the parts. -/
theorem shapeRestrict_natural (A B : Subfunctor cellMaps) (h : A ≤ B)
    (h' : onShape A ≤ onShape B) :
    setsRestrict G h ≫ shapeRestrict G A =
      shapeRestrict G B ≫ setsRestrict (unitalCellIndex ⋙ G) h' :=
  rfl

/-- The maps through the face at a height and an end: where one is fixed, all vertices are
there. -/
def faceMaps (b a : Ends) : Subfunctor cellMaps where
  obj _ := {f | (∀ v, b = some v → ∀ j, (f.2.unop 1).toOrderHom j = v) ∧
    ∀ v, a = some v → ∀ j, (f.2.unop 0).toOrderHom j = v}
  map _ _ h := ⟨fun v hv _ ↦ h.1 v hv _, fun v hv _ ↦ h.2 v hv _⟩

/-- A map to an end is over it. -/
theorem vertex_eq_of_hom {a a' : Ends} (f : a ⟶ a') {v : Fin 2} (h : a = some v) :
    a' = some v := by
  cases f
  · exact h
  · cases h

/-- The map from the top to a place is in its face. -/
theorem topHom_mem_faceMaps (b a : Ends) :
    topHom (place b a) ∈ (faceMaps b a).obj (unitalCellIndex.obj (place b a)) := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩ <;> subst hv
  · rcases a with _ | u <;> exact fun j ↦ rfl
  · rcases b with _ | u <;> exact fun j ↦ rfl

/-- Each place has a map back to the top over which maps through its face factor. -/
theorem exists_back (b a : Ends) : ∃ r : unitalCellIndex.obj (place b a) ⟶ cellTop,
    r ≫ topHom (place b a) = 𝟙 _ ∧ ∀ {d : Index 2} (f : cellTop ⟶ d),
      f ∈ (faceMaps b a).obj d → topHom (place b a) ≫ r ≫ f = f := by
  have hh : ∀ {d : Index 2} (g g' : cellTop ⟶ d), g.1 = g'.1 →
      (∀ i j, (g.2.unop i).toOrderHom j = (g'.2.unop i).toOrderHom j) → g = g' :=
    fun g g' h₁ h₂ ↦ Prod.ext h₁ (Quiver.Hom.unop_inj (funext fun i ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (h₂ i)))))
  rcases b with _ | v <;> rcases a with _ | u <;>
  · refine ⟨(𝟙 _, Quiver.Hom.op fun i ↦ match i with
      | 0 => ?_
      | 1 => ?_), ?_, fun f hf ↦ hh _ _ ?_ (Fin.forall_fin_two.2 ⟨fun j ↦ ?_, fun j ↦ ?_⟩)⟩
    · first
        | exact 𝟙 ⦋1⦌
        | exact SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
    · first
        | exact 𝟙 ⦋1⦌
        | exact SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
    · refine Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
      fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by
        fin_cases j <;> rfl))
    · exact (Category.id_comp _).trans (Category.id_comp _)
    · first
        | rfl
        | exact (hf.2 _ rfl j).symm
    · first
        | rfl
        | exact (hf.1 _ rfl j).symm

/-- The arrow classifying a map through the face. -/
def faceArrow (b a : Ends) {d : Index 2} (p : (faceMaps b a).toFunctor.obj d) :
    unitalCellIndex.obj (place b a) ⟶ d :=
  (exists_back b a).choose ≫ p.1

/-- The face has the map from the top as universal element. -/
def faceElement (b a : Ends) :
    UniversalElement (faceMaps b a).toFunctor (unitalCellIndex.obj (place b a)) where
  elt := ⟨topHom (place b a), topHom_mem_faceMaps b a⟩
  arrow := faceArrow b a
  map_arrow p := Subtype.ext ((exists_back b a).choose_spec.2 p.1 p.2)
  arrow_map f := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ f) (exists_back b a).choose_spec.1).trans (Category.id_comp f))

/-- A place over a face lies after it. -/
theorem nonempty_hom_place (b a : Ends) (w : Shape)
    (h : () ∈ (onShape (faceMaps b a)).obj w) : Nonempty (place b a ⟶ w) := by
  obtain ⟨b', ⟨g', a'⟩, hw'⟩ := w
  obtain ⟨rfl, h₁, h₂⟩ : g' = 1 ∧ _ := h
  have key : ∀ (c c' : Ends), (∀ v, c = some v → c' = some v) → Nonempty (c ⟶ c') := fun c c' h ↦ by
    rcases c with _ | v
    · exact ⟨fromCenter c'⟩
    · obtain rfl := h v rfl
      exact ⟨𝟙 _⟩
  obtain ⟨p⟩ := key b b' fun v hv ↦ by
    rcases b' with _ | v'
    · have e := (h₁ v hv 0).trans (h₁ v hv 1).symm
      rcases a' with _ | u' <;> exact absurd e (Fin.zero_ne_one (n := 0))
    · rcases a' with _ | u' <;> exact congrArg some (h₁ v hv 0)
  obtain ⟨q⟩ := key a a' fun v hv ↦ by
    rcases a' with _ | v'
    · have e := (h₂ v hv 0).trans (h₂ v hv 1).symm
      rcases b' with _ | u' <;> exact absurd e (Fin.zero_ne_one (n := 0))
    · rcases b' with _ | u' <;> exact congrArg some (h₂ v hv 0)
  exact ⟨(p, ObjectProperty.homMk ((homOfLE le_rfl, q)))⟩

/-- The place is universal on its part of the shape. -/
def placeElement (b a : Ends) :
    UniversalElement (onShape (faceMaps b a)).toFunctor (place b a) where
  elt := ⟨(), rfl, topHom_mem_faceMaps b a⟩
  arrow {w} p := (nonempty_hom_place b a w p.2).some
  map_arrow _ := Subtype.ext rfl
  arrow_map _ := Subsingleton.elim _ _

variable {G}

/-- **One face.** -/
theorem isWeakEquivalence_shapeRestrict_faceMaps (b a : Ends) :
    IsWeakEquivalence (shapeRestrict G (faceMaps b a)) := by
  refine ((placeElement b a).isWeakEquivalence_evalAt (unitalCellIndex ⋙ G)).of_comp_right ?_
  have e : shapeRestrict G (faceMaps b a) ≫ coherentNat.evalAt
      (F := (onShape (faceMaps b a)).toFunctor ⋙ discrete) (place b a) (placeElement b a).elt =
      coherentNat.evalAt (F := (faceMaps b a).toFunctor ⋙ discrete)
        (unitalCellIndex.obj (place b a)) (faceElement b a).elt := by
    rw [shapeRestrict, Category.assoc, coherentNat.precomp_evalAt]
    exact coherentNat.reindex_evalAt unitalCellIndex _ _ (place b a) _
  rw [e]
  exact (faceElement b a).isWeakEquivalence_evalAt G

/-- No element gives one transformation. -/
theorem isIso_of_empty {D D' : Type} [SmallCategory D] [SmallCategory D'] {P : D ⥤ Type}
    {P' : D' ⥤ Type} {H : D ⥤ SSet.{0}} {H' : D' ⥤ SSet.{0}} {A : Subfunctor P}
    {B : Subfunctor P'} (hA : ∀ d x, x ∉ A.obj d) (hB : ∀ d x, x ∉ B.obj d)
    (Φ : setsNat H A ⟶ setsNat H' B) : IsIso Φ := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun Δ ↦ (isIso_iff_bijective _).2
    ⟨fun φ ψ _ ↦ setsNat_ext fun _ _ _ x _ ↦ (hA _ x.1 x.2).elim,
      fun ψ ↦ ⟨⟨fun n σ ↦ discreteDesc fun x ↦ (hA _ x.1 x.2).elim, fun _ _ _ _ ↦
        NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _
          fun z ↦ (hA _ z.1.1 z.1.2).elim)⟩, setsNat_ext fun _ _ _ x _ ↦ (hB _ x.1 x.2).elim⟩⟩

/-- A disjoint union of two parts. -/
theorem isWeakEquivalence_shapeRestrict_sup (hG : ∀ d, SSet.KanComplex (G.obj d))
    (A B : Subfunctor cellMaps) (hA : IsWeakEquivalence (shapeRestrict G A))
    (hB : IsWeakEquivalence (shapeRestrict G B)) (h : ∀ d x, x ∈ A.obj d → x ∉ B.obj d) :
    IsWeakEquivalence (shapeRestrict G (A ⊔ B)) := by
  have := isIso_of_empty (A := A ⊓ B) (B := onShape (A ⊓ B)) (fun d x hx ↦ h d x hx.1 hx.2)
    (fun w _ hx ↦ h _ _ hx.2.1 hx.2.2) (shapeRestrict G (A ⊓ B))
  exact isWeakEquivalence_of_sup (G' := unitalCellIndex ⋙ G) hG (fun _ ↦ hG _) onShape onShape_sup
    onShape_inf (shapeRestrict G) (shapeRestrict_natural G) A B hA hB (isWeakEquivalence_of_isIso _)

/-- The maps through a side. -/
def sideMaps : Subfunctor cellMaps :=
  (faceMaps (some 0) none ⊔ faceMaps (some 1) none) ⊔
    (faceMaps none (some 0) ⊔ faceMaps none (some 1))

/-- **The boundary of the square.** -/
theorem isWeakEquivalence_shapeRestrict_sides (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    IsWeakEquivalence (shapeRestrict G sideMaps) := by
  have hb : ∀ (a a' : Ends) d x, x ∈ (faceMaps (some 0) a).obj d →
      x ∉ (faceMaps (some 1) a').obj d := fun _ _ d x hx hx' ↦
    Fin.zero_ne_one ((hx.1 0 rfl 0).symm.trans (hx'.1 1 rfl 0))
  have ha : ∀ (b b' : Ends) d x, x ∈ (faceMaps b (some 0)).obj d →
      x ∉ (faceMaps b' (some 1)).obj d := fun _ _ d x hx hx' ↦
    Fin.zero_ne_one ((hx.2 0 rfl 0).symm.trans (hx'.2 1 rfl 0))
  have hinf : ∀ u v, faceMaps (some u) none ⊓ faceMaps none (some v) =
      faceMaps (some u) (some v) := fun u v ↦
    Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦
      ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦ And.intro ⟨h.1, fun _ e ↦ (nomatch e)⟩
        ⟨fun _ e ↦ (nomatch e), h.2⟩⟩)
  have hcorners : (faceMaps (some 0) none ⊔ faceMaps (some 1) none) ⊓
      (faceMaps none (some 0) ⊔ faceMaps none (some 1)) =
      (faceMaps (some 0) (some 0) ⊔ faceMaps (some 0) (some 1)) ⊔
        (faceMaps (some 1) (some 0) ⊔ faceMaps (some 1) (some 1)) := by
    simp only [← hinf]
    refine Subfunctor.ext (funext fun d ↦ Set.ext fun x ↦ ?_)
    show (_ ∨ _) ∧ (_ ∨ _) ↔ (_ ∧ _ ∨ _ ∧ _) ∨ (_ ∧ _ ∨ _ ∧ _)
    tauto
  refine isWeakEquivalence_of_sup (G' := unitalCellIndex ⋙ G) hG (fun _ ↦ hG _) onShape
    onShape_sup onShape_inf
    (shapeRestrict G) (shapeRestrict_natural G) _ _
    (isWeakEquivalence_shapeRestrict_sup hG _ _ (isWeakEquivalence_shapeRestrict_faceMaps _ _)
      (isWeakEquivalence_shapeRestrict_faceMaps _ _) (hb _ _))
    (isWeakEquivalence_shapeRestrict_sup hG _ _ (isWeakEquivalence_shapeRestrict_faceMaps _ _)
      (isWeakEquivalence_shapeRestrict_faceMaps _ _) (ha _ _)) ?_
  rw [hcorners]
  refine isWeakEquivalence_shapeRestrict_sup hG _ _
    (isWeakEquivalence_shapeRestrict_sup hG _ _ (isWeakEquivalence_shapeRestrict_faceMaps _ _)
      (isWeakEquivalence_shapeRestrict_faceMaps _ _) (ha _ _))
    (isWeakEquivalence_shapeRestrict_sup hG _ _ (isWeakEquivalence_shapeRestrict_faceMaps _ _)
      (isWeakEquivalence_shapeRestrict_faceMaps _ _) (ha _ _)) fun d x hx hx' ↦ ?_
  rcases hx with h | h <;> rcases hx' with h' | h' <;> exact hb _ _ d x h h'

end CobordismProgram.Oriented
