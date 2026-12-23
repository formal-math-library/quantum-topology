/-
Tests for the category of defect bordisms.
-/
import Canon.AlgebraicTopology.TQFT.Defect.DefectCategory
import Canon.AlgebraicTopology.TQFT.Defect.LocalModels.Sanity
import Canon.AlgebraicTopology.TQFT.Defect.StratifiedCategory.Sanity
import Canon.Lemmas.OrientedStratified.Circle

/-!
# The category of defect bordisms

The oriented circle is an object in dimension one and its cylinder is a morphism, a point with the
wrong sign is no object, morphisms are morphisms of stratified bordisms composed as these, and in
dimension one the category has a non-trivial automorphism.
-/

noncomputable section

namespace OrientedStratified.DefectCategorySanity

open Set Filter Topology SignedModel CategoryTheory MonoidalCategory

/-- The circle as an object. -/
def circleObject : DefectObject 1 := ⟨Sanity.circle, Sanity.circle_isDefectObject⟩

theorem exists_object_and_morphism :
    ∃ M : DefectObject 1, Nonempty M.1.carrier ∧ Nonempty (M ⟶ M) :=
  ⟨circleObject, ⟨Circle.point 0⟩, ⟨𝟙 _⟩⟩

theorem wrong_sign_is_no_object : ∀ M : DefectObject 0, M.1 ≠ Sanity.wronglySigned :=
  fun M h => Sanity.not_isDefectObject_wronglySigned (h ▸ M.2)

/-- Some closed stratified manifold of dimension zero is no object. -/
theorem exists_no_object : ∃ M : Closed.{0} 0, ∀ X : DefectObject 0, X.1 ≠ M :=
  ⟨Sanity.wronglySigned, wrong_sign_is_no_object⟩

/-- In dimension one charts matter: the circle whose arc is oriented against it is no object. -/
theorem flipped_circle_is_no_object : ∀ M : DefectObject 1, M.1 ≠ Sanity.flippedCircle :=
  fun M h => Sanity.flippedStrat_not_topOriented
    (show IsDefectObject Sanity.flippedCircle from h ▸ M.2).isTopOriented

/-- In dimension two the sphere with a signed point is an object. -/
theorem exists_sphere_with_point : ∃ M : DefectObject 2, (M.1.strat.stratum 0).Nonempty :=
  let ⟨M, h, hM⟩ := Sanity.exists_sphere_object 1
  ⟨⟨M, hM⟩, h⟩

/-- In dimension one a circle with a marked point of either sign is an object. -/
theorem exists_marked_circle (ε : ℤˣ) :
    ∃ M : DefectObject 1, M.1 = Sanity.markedClosed ε :=
  ⟨⟨_, Sanity.markedClosed_isDefectObject ε⟩, rfl⟩

theorem morphisms_are_stratified {n : ℕ} {M N P : DefectObject n} (f : M ⟶ N) (g : N ⟶ P) :
    IsDefectMorphism f.1 ∧ (f ≫ g).1 = f.1 ≫ g.1 ∧ (𝟙 M : M ⟶ M).1 = 𝟙 M.1 :=
  ⟨f.2, rfl, rfl⟩

theorem faithful {n : ℕ} {M N : DefectObject n} {f g : M ⟶ N} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- Two positive points as an object. -/
def points : DefectObject 0 := ⟨Sanity.twoPoints, Sanity.twoPoints_isDefectObject⟩

theorem exchange_is_morphism : ∃ f : points ⟶ points, f ≠ 𝟙 points := by
  refine ⟨(defectHomeoIso (M := points) (N := points) GluingSanity.exchange
    GluingSanity.isIso_exchange).hom, fun h => CategorySanity.twisted_ne_id ?_⟩
  refine Eq.trans (Bord.Class.sound ⟨Homeomorph.refl _, fun x => Stratification.isIsoAt_id _ x,
    1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩) (congrArg Subtype.val h)

theorem tensor_is_union {n : ℕ} (M N : DefectObject n) : (M ⊗ N).1 = M.1.sum N.1 := rfl

theorem unit_is_empty {n : ℕ} : IsEmpty (𝟙_ (DefectObject n)).1.carrier :=
  inferInstanceAs (IsEmpty PEmpty)

theorem braiding_is_stratified {n : ℕ} (M N : DefectObject n) :
    (β_ M N).hom.1 = (β_ M.1 N.1).hom :=
  rfl

/-- Associativity, the unit isomorphisms, whiskering and the product of morphisms are those of
stratified bordisms, so forgetting the local models is strictly monoidal. -/
theorem coherence_is_stratified {n : ℕ} (M N P : DefectObject n) {Q : DefectObject n} (f : P ⟶ Q) :
    (α_ M N P).hom.1 = (α_ M.1 N.1 P.1).hom ∧ (λ_ M).hom.1 = (λ_ M.1).hom ∧
      (ρ_ M).hom.1 = (ρ_ M.1).hom ∧ (M ◁ f).1 = M.1 ◁ f.1 ∧ (f ▷ M).1 = f.1 ▷ M.1 ∧
      (f ⊗ₘ f).1 = f.1 ⊗ₘ f.1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Defect bordisms do not form a full subcategory of stratified bordisms: some stratified bordism
between two objects underlies no morphism of defect bordisms. -/
theorem not_full :
    ¬ (defectInclusion 0).Full := fun h => by
  obtain ⟨M, N, f, hM, hN, hf⟩ := Sanity.exists_class_not_morphism
  obtain ⟨g, hg⟩ := h.map_surjective (X := ⟨M, hM⟩) (Y := ⟨N, hN⟩) f
  exact hf (hg ▸ g.2)

/-- Different morphisms of defect bordisms are different classes of stratified bordisms. -/
theorem inclusion_faithful (n : ℕ) : (defectInclusion n).Faithful :=
  ⟨fun h => Subtype.ext h⟩

/-- The exchange of two pairs of points by the braiding is not the identity. -/
theorem braiding_nontrivial : (β_ points points).hom ≠ 𝟙 _ := fun h =>
  CategorySanity.braiding_nontrivial ((braiding_is_stratified points points).symm.trans
    (congrArg Subtype.val h))

/-- A closed manifold with local models at every point is a bordism of defects from nothing to
nothing. -/
theorem isDefect_closedBord {m : ℕ} {M : Closed.{0} (m + 2)} (hM : IsDefectObject M) :
    (Sanity.closedBord (n := m + 1) M).IsDefect := fun x _ => by
  obtain ⟨T, hT, f, hf, hx, hfi⟩ := hM x
  exact ⟨T.toHalf, ⟨T, hT, rfl⟩, f, hf, hx, fun y => (hfi y).toHalf⟩

/-- In dimension two the sphere with a signed point is a morphism from nothing to nothing that is
not the identity, nor that of any bordism without points. -/
theorem exists_sphere_morphism :
    ∃ f : (𝟙_ (DefectObject 1)) ⟶ 𝟙_ (DefectObject 1), f ≠ 𝟙 _ ∧
      ∃ W : Bord (Closed.empty.{0} 1) (Closed.empty.{0} 1),
        f.1 = Bord.Class.mk W ∧ (W.strat.stratum 0).Nonempty := by
  obtain ⟨M, hne, hM⟩ := Sanity.exists_sphere_object 1
  let W := Sanity.closedBord (n := 1) M
  refine ⟨⟨Bord.Class.mk W, isDefectMorphism_mk (isDefectObject_empty 1) (isDefectObject_empty 1)
    (isDefect_closedBord hM)⟩, fun h => ?_, W, rfl, hne⟩
  obtain ⟨x, -⟩ := (CategorySanity.stratum_nonempty_iff_of_eq (congrArg Subtype.val h) 0).1 hne
  exact PEmpty.elim x.1

end OrientedStratified.DefectCategorySanity

end
