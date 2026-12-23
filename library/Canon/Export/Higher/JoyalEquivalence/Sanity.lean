import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan.Sanity
import Canon.Export.Higher.JoyalEquivalence
import Canon.Lemmas.Export.Higher.InnerHornRestriction
import Canon.Lemmas.Export.Higher.IntervalCollapse
import Canon.Lemmas.Export.Higher.TrivialFibration
import Canon.Lemmas.Export.Higher.TwoPointFunctorComplex

/-!
# Tests for categorical equivalences

* Isomorphisms are categorical equivalences, and these compose.
* The map from the nerve of the free isomorphism to the point is one, without being injective.
* Neither the map collapsing two points, nor the inclusion of one of two points, nor the map
  from the interval to the point, which is a weak homotopy equivalence, is one.
* The link with `SSet.IsWeakCategoricalEquivalence`, defined by rigidification: isomorphisms and
  the inner horn in the triangle, which is no isomorphism, are equivalences in both senses; the
  collapse of the interval, the inclusion of either end and the empty map to the point are
  equivalences in neither.  That the two senses agree in general is not proved here.
-/

namespace Export.JoyalEquivalenceSanity

open CategoryTheory CartesianMonoidalCategory Simplicial

universe u

variable {X Y Z : SSet.{u}}

/-- Isomorphisms of simplicial sets are categorical equivalences. -/
theorem isJoyalEquivalence_of_isIso (f : X ⟶ Y) [IsIso f] : IsJoyalEquivalence f := fun Q _ ↦
  CategoryTheory.Functor.IsEquivalence.mk' (restriction (inv f) Q)
    (eqToIso (by rw [← restriction_comp, IsIso.inv_hom_id, restriction_id]))
    (eqToIso (by rw [← restriction_comp, IsIso.hom_inv_id, restriction_id]))

/-- Categorical equivalences compose. -/
theorem isJoyalEquivalence_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsJoyalEquivalence f)
    (hg : IsJoyalEquivalence g) : IsJoyalEquivalence (f ≫ g) := fun Q _ ↦ by
  have h1 : (restriction g Q).IsEquivalence := hg Q
  have h2 : (restriction f Q).IsEquivalence := hf Q
  show (restriction (f ≫ g) Q).IsEquivalence
  rw [restriction_comp]
  infer_instance

/-- The nerve of the free isomorphism is equivalent to the point. -/
theorem isJoyalEquivalence_coherentIso_toPoint :
    IsJoyalEquivalence (toUnit SSet.coherentIso.{0}) := fun Q _ ↦
  isEquivalence_hoFunctor_pre_of_trivialFibrations rlp_monomorphisms_coherentIso_toPoint Q

/-- Collapsing two points is no categorical equivalence. -/
theorem not_isJoyalEquivalence_fold : ¬ IsJoyalEquivalence twoPointsFold := fun h ↦
  not_essSurj_restriction_fold (h discreteTwo).essSurj

/-- Including one of two points is no categorical equivalence. -/
theorem not_isJoyalEquivalence_pointIncl : ¬ IsJoyalEquivalence (pointIncl false) := fun h ↦
  not_full_restriction_incl (h discreteTwo).full

/-- The interval is not equivalent to the point, though it is weakly contractible. -/
theorem not_isJoyalEquivalence_interval : ¬ IsJoyalEquivalence (toUnit (nerve (Fin 2))) := fun h ↦
  not_essSurj_restriction_interval (h (nerve (Fin 2))).essSurj

/-- If the composite of two maps and the first of them are categorical equivalences, so is the
second. -/
theorem isJoyalEquivalence_of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsJoyalEquivalence f)
    (hfg : IsJoyalEquivalence (f ≫ g)) : IsJoyalEquivalence g := fun Q _ ↦ by
  have h1 : (restriction f Q).IsEquivalence := hf Q
  have h2 : (restriction (f ≫ g) Q).IsEquivalence := hfg Q
  rw [restriction_comp] at h2
  exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (restriction f Q)

/-- If the composite of two maps and the second of them are categorical equivalences, so is the
first. -/
theorem isJoyalEquivalence_of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsJoyalEquivalence g)
    (hfg : IsJoyalEquivalence (f ≫ g)) : IsJoyalEquivalence f := fun Q _ ↦ by
  have h1 : (restriction g Q).IsEquivalence := hg Q
  have h2 : (restriction (f ≫ g) Q).IsEquivalence := hfg Q
  rw [restriction_comp] at h2
  exact CategoryTheory.Functor.isEquivalence_of_comp_left (restriction g Q) _

/-- Isomorphisms are equivalences in both senses. -/
theorem link_of_isIso {A B : SSet.{0}} (f : A ⟶ B) [IsIso f] :
    IsJoyalEquivalence f ∧ SSet.IsWeakCategoricalEquivalence f :=
  ⟨isJoyalEquivalence_of_isIso f, DwyerKanSanity.isWeakCategoricalEquivalence_of_isIso f⟩

/-- The inner horn in the triangle is an equivalence in both senses and no isomorphism. -/
theorem link_horn :
    IsJoyalEquivalence (SSet.horn.{0} 2 1).ι ∧
      SSet.IsWeakCategoricalEquivalence (SSet.horn.{0} 2 1).ι ∧
      ¬ IsIso (SSet.horn.{0} 2 1).ι :=
  ⟨fun Q _ ↦ isEquivalence_hoFunctor_pre_of_innerAnodyne
      (SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide)) Q,
    DwyerKanSanity.isWeakCategoricalEquivalence_horn_ι, DwyerKanSanity.not_isIso_horn_ι⟩

/-- The collapse of the interval is an equivalence in neither sense. -/
theorem link_collapse (p : (Δ[1] : SSet.{0}) ⟶ Δ[0]) :
    ¬ IsJoyalEquivalence p ∧ ¬ SSet.IsWeakCategoricalEquivalence p := by
  refine ⟨fun h ↦ not_isJoyalEquivalence_interval ?_,
    DwyerKanSanity.not_isWeakCategoricalEquivalence_stdSimplex_one_zero p⟩
  let c : Cat.of (Fin 2) ≅ Cat.of (ULift.{0} (Fin 2)) :=
    { hom := (ULift.orderIso.{0} (α := Fin 2)).symm.monotone.functor.toCatHom
      inv := (ULift.orderIso.{0} (α := Fin 2)).monotone.functor.toCatHom
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let e : nerve (Fin 2) ≅ (Δ[1] : SSet.{0}) :=
    nerveFunctor.mapIso c ≪≫ (SSet.stdSimplex.isoNerve 1).symm
  have h1 := isJoyalEquivalence_comp (isJoyalEquivalence_comp (isJoyalEquivalence_of_isIso e.hom) h)
    (isJoyalEquivalence_of_isIso (Limits.IsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
      SemiCartesianMonoidalCategory.isTerminalTensorUnit).hom)
  rwa [toUnit_unique (((e.hom ≫ p)) ≫ _) (toUnit (nerve (Fin 2)))] at h1

/-- The inclusion of either end of the interval is an equivalence in neither sense. -/
theorem link_end (v : (Δ[0] : SSet.{0}) ⟶ Δ[1]) :
    ¬ IsJoyalEquivalence v ∧ ¬ SSet.IsWeakCategoricalEquivalence v := by
  refine ⟨fun h ↦ ?_, DwyerKanSanity.not_isWeakCategoricalEquivalence_stdSimplex_zero_one v⟩
  let p : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have hid : v ≫ p = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  exact (link_collapse p).1 (isJoyalEquivalence_of_comp_left h
    (hid ▸ isJoyalEquivalence_of_isIso (𝟙 _)))

/-- The empty map to the point is an equivalence in neither sense. -/
theorem link_empty (f : DwyerKanSanity.emptySSet ⟶ Δ[0]) :
    ¬ IsJoyalEquivalence f ∧ ¬ SSet.IsWeakCategoricalEquivalence f := by
  refine ⟨fun h ↦ ?_, DwyerKanSanity.not_isWeakCategoricalEquivalence_empty f⟩
  let t := Limits.IsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
    (SemiCartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{0}))
  have hg := isJoyalEquivalence_comp h (isJoyalEquivalence_of_isIso t.hom) discreteTwo
  have heq : (restriction (f ≫ t.hom) discreteTwo).obj (pointObj false) =
      (restriction (f ≫ t.hom) discreteTwo).obj (pointObj true) := by
    rw [pointObj, pointObj, restriction_obj, restriction_obj, pre_nameVertex, pre_nameVertex]
    have hφ : (f ≫ t.hom) ≫ testPoint false = (f ≫ t.hom) ≫ testPoint true := by
      ext n x
      exact PEmpty.elim x
    rw [hφ]
  have := hg.full
  exact Bool.false_ne_true
    (eq_of_hom_pointObj ((restriction (f ≫ t.hom) discreteTwo).preimage (eqToHom heq)))

end Export.JoyalEquivalenceSanity
