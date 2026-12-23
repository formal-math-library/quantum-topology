import Canon.Lemmas.ClassicalLanglands.DModule.Inequality

/-!
# Holonomic D-modules on a scheme of pure dimension

On a smooth scheme of pure dimension `n` every component of the characteristic variety of a
coherent D-module has dimension at least `n`, the variety is not empty when the module is not
zero, and a coherent module is holonomic exactly when it is zero or the variety has dimension `n`,
in which case each of the components has dimension `n`.

## Main results

* `ClassicalLanglands.le_topologicalKrullDim_component_of_pureDimension`: Bernstein's inequality.
* `ClassicalLanglands.isHolonomicDModule_iff_of_pureDimension`: holonomic modules.
* `ClassicalLanglands.topologicalKrullDim_component_eq`: their components.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Topology

attribute [local instance] sectionsAlgebra operatorsRing

section

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A scheme smooth of relative dimension `n` is its part of dimension `n`. -/
theorem dimensionLocus_eq_top_of_smoothOfRelativeDimension (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] : dimensionLocus X n = ⊤ := by
  refine eq_top_iff.2 (le_sSup ?_)
  simpa using smoothOfRelativeDimension_comp (n := 0) (m := n) (⊤ : X.left.Opens).ι X.hom

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] [Smooth X.hom] in
/-- On a scheme of pure dimension `n` every affine open with coordinates has `n` of them, unless
it is empty. -/
theorem coordinateSystem_card_eq_of_pureDimension {n m : ℕ} (hn : dimensionLocus X n = ⊤)
    {U : X.left.Opens} (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin m))
    {x : X.left} (hx : x ∈ U) : m = n :=
  coordinateSystem_card_eq hU c hx (hn.ge (Opens.mem_top x))

/-- **Bernstein's inequality.** On a scheme of pure dimension `n` every component of the
characteristic variety of a coherent D-module has dimension at least `n`. -/
theorem le_topologicalKrullDim_component_of_pureDimension {n : ℕ} (hn : dimensionLocus X n = ⊤)
    (hM : IsCoherentDModule M) {C : Set (characteristicVariety M)}
    (hC : C ∈ irreducibleComponents (characteristicVariety M)) :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim C := by
  obtain ⟨x, hx⟩ := hC.1.nonempty
  exact le_topologicalKrullDim_component hM hC hx (hn.ge (Opens.mem_top _))

omit [CharZero k] [Smooth X.hom] in
/-- The characteristic variety over a part that is everything is the whole variety. -/
theorem characteristicVarietyOver_of_eq_top {W : X.left.Opens} (hW : W = ⊤) :
    characteristicVarietyOver M W = characteristicVariety M := by
  subst hW
  simp [characteristicVarietyOver]

/-- A coherent D-module that is not zero has a non-empty characteristic variety. -/
theorem characteristicVariety_nonempty (hM : IsCoherentDModule M) (h0 : ¬ IsZeroOn M ⊤) :
    (characteristicVariety M).Nonempty := by
  contrapose! h0
  refine isZeroOn_of_subsingleton fun U m c _ => ?_
  by_contra hne
  rw [not_subsingleton_iff_nontrivial] at hne
  have : Module.Finite (differentialOperatorsOn X U.1) (dSections M U.1) := hM.finite U.2
  obtain ⟨p, hp⟩ := characteristicLocus_nonempty (N := dSections M U.1) U.2 c
  exact (h0 ▸ mem_characteristicVariety.2 ⟨U, p, hp, rfl⟩ :
    cotangentChart X U p ∈ (∅ : Set (cotangentBundle X)))

omit [CharZero k] in
/-- On a scheme of pure dimension `n` a coherent D-module is holonomic if and only if it is zero
or its characteristic variety has dimension `n`. -/
theorem isHolonomicDModule_iff_of_pureDimension {n : ℕ} (hn : dimensionLocus X n = ⊤) :
    IsHolonomicDModule M ↔ IsCoherentDModule M ∧
      (IsZeroOn M ⊤ ∨ topologicalKrullDim (characteristicVariety M) = n) := by
  refine ⟨fun ⟨hM, h⟩ => ⟨hM, ?_⟩, fun ⟨hM, h⟩ => ⟨hM, fun m => ?_⟩⟩
  · have := h n
    rwa [hn, characteristicVarietyOver_of_eq_top rfl] at this
  · rcases eq_or_ne m n with rfl | hmn
    · rw [hn, characteristicVarietyOver_of_eq_top rfl]
      exact h
    · refine Or.inl (isZeroOn_of_subsingleton fun U j c hU => ?_)
      rcases h with h0 | -
      · exact h0 U.1 le_top
      have hemp : (U.1 : Set X.left) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun x hx => hmn ?_
        exact (coordinateSystem_card_eq U.2 c hx (hU hx)).symm.trans
          (coordinateSystem_card_eq_of_pureDimension hn U.2 c hx)
      refine ⟨fun s t => ?_⟩
      refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, ((forgetAction X).obj M).isSheaf⟩
        (fun i : PEmpty.{1} => i.elim) U.1 (fun i => i.elim) (fun x hx => ?_) s t fun i => i.elim
      exact absurd hx (Set.eq_empty_iff_forall_notMem.1 hemp x)

/-- On a scheme of pure dimension `n` the components of the characteristic variety of a holonomic
D-module all have dimension `n`. -/
theorem topologicalKrullDim_component_eq {n : ℕ} (hn : dimensionLocus X n = ⊤)
    (hM : IsHolonomicDModule M) {C : Set (characteristicVariety M)}
    (hC : C ∈ irreducibleComponents (characteristicVariety M)) :
    topologicalKrullDim C = n := by
  refine le_antisymm ?_ (le_topologicalKrullDim_component_of_pureDimension hn hM.1 hC)
  refine (topologicalKrullDim_subspace_le _ C).trans ?_
  rcases (isHolonomicDModule_iff_of_pureDimension hn).1 hM with ⟨-, h0 | hd⟩
  · obtain ⟨x, hx⟩ := hC.1.nonempty
    obtain ⟨U, p, hp, -⟩ := mem_characteristicVariety.1 x.2
    have : Subsingleton (dSections M U.1) := h0 U.1 le_top
    rw [characteristicLocus_eq_empty] at hp
    exact hp.elim
  · exact hd.le

end ClassicalLanglands
