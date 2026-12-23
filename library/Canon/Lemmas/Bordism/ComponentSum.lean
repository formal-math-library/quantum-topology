/-
The summands of the connected components in the cohomology of a disjoint union, and Lagrangian
subgroups of a disjoint union, component by component.
-/
import Canon.Lemmas.Bordism.ComponentLagrangian
import Canon.Lemmas.LinearAlgebra.LagrangianSubsummand
import Mathlib.Topology.LocalAtTarget

/-!
# Components of a disjoint union

The connected components of a disjoint union `X ⊕ Y` are the components of `X` and the
components of `Y`.  Accordingly the classes of `X ⊕ Y` which vanish off the component of a point
of `X` are the classes which restrict to such a class of `X` and to zero on `Y`.  No
connectedness is assumed of `X` or of `Y`.

## Main results

* `AlgebraicTopology.connectedComponent_inl_eq_image`,
  `AlgebraicTopology.connectedComponent_inr_eq_image`: the connected components of the points of
  a disjoint union.
* `AlgebraicTopology.singularCohomologyB.eq_zero_of_map_restrictPreimage_eq_zero`: a class of a
  subset of a disjoint union which vanishes on the parts of the subset in the two summands is
  zero.
* `AlgebraicTopology.singularCohomologyB.ker_map_val_compl_connectedComponent_inl_eq`,
  `AlgebraicTopology.singularCohomologyB.ker_map_val_compl_connectedComponent_inr_eq`: the classes
  which vanish off the component of a point of a summand.
* `AlgebraicTopology.singularCohomologyB.iSup_inf_ker_and_isLagrangianB_restrict_sum`: if `L₁`
  and `L₂` are sums of their parts in the summands of the components of `X` and of `Y`, with
  Lagrangian parts, then so is `L₁ ⊕ L₂` in `X ⊕ Y`, for the orthogonal sum of the two forms.
-/

open AlgebraicTopology Set

universe u v w

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The connected component of a point of the first summand of a disjoint union is the image of
its connected component in the summand. -/
theorem connectedComponent_inl_eq_image (x : X) :
    connectedComponent (Sum.inl x : X ⊕ Y) = Sum.inl '' connectedComponent x := by
  have hr : connectedComponent (Sum.inl x : X ⊕ Y) ⊆ range Sum.inl :=
    (isClopen_range_inl (X := X) (Y := Y)).connectedComponent_subset (mem_range_self x)
  refine Subset.antisymm (fun p hp => ?_) ?_
  · obtain ⟨u, rfl⟩ := hr hp
    have hpre : IsPreconnected (Sum.inl ⁻¹' connectedComponent (Sum.inl x : X ⊕ Y)) :=
      isPreconnected_connectedComponent.preimage_of_isOpenMap Sum.inl_injective isOpenMap_inl hr
    exact ⟨u, hpre.subset_connectedComponent (show x ∈ _ from mem_connectedComponent) hp, rfl⟩
  · exact (isConnected_connectedComponent.image _
      continuous_inl.continuousOn).subset_connectedComponent
        (mem_image_of_mem _ mem_connectedComponent)

/-- The connected component of a point of the second summand of a disjoint union is the image
of its connected component in the summand. -/
theorem connectedComponent_inr_eq_image (y : Y) :
    connectedComponent (Sum.inr y : X ⊕ Y) = Sum.inr '' connectedComponent y := by
  have hr : connectedComponent (Sum.inr y : X ⊕ Y) ⊆ range Sum.inr :=
    (isClopen_range_inr (X := X) (Y := Y)).connectedComponent_subset (mem_range_self y)
  refine Subset.antisymm (fun p hp => ?_) ?_
  · obtain ⟨u, rfl⟩ := hr hp
    have hpre : IsPreconnected (Sum.inr ⁻¹' connectedComponent (Sum.inr y : X ⊕ Y)) :=
      isPreconnected_connectedComponent.preimage_of_isOpenMap Sum.inr_injective isOpenMap_inr hr
    exact ⟨u, hpre.subset_connectedComponent (show y ∈ _ from mem_connectedComponent) hp, rfl⟩
  · exact (isConnected_connectedComponent.image _
      continuous_inr.continuousOn).subset_connectedComponent
        (mem_image_of_mem _ mem_connectedComponent)

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)

/-- The classes which vanish on a subset only depend on the subset. -/
theorem singularCohomologyB.ker_map_val_congr {U U' : Set X} (h : U = U') :
    LinearMap.ker (singularCohomologyB.map R A n
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X))) =
      LinearMap.ker (singularCohomologyB.map R A n
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U', X))) := by
  subst h
  rfl

/-- A subset of a disjoint union is the disjoint union of its parts in the two summands: a
cohomology class of the subset which vanishes on both parts is zero. -/
theorem singularCohomologyB.eq_zero_of_map_restrictPreimage_eq_zero (S : Set (X ⊕ Y))
    (b : singularCohomologyB R ↥S A n)
    (h1 : singularCohomologyB.map R A n (⟨S.restrictPreimage Sum.inl,
      continuous_inl.restrictPreimage⟩ : C(↥(Sum.inl ⁻¹' S : Set X), ↥S)) b = 0)
    (h2 : singularCohomologyB.map R A n (⟨S.restrictPreimage Sum.inr,
      continuous_inr.restrictPreimage⟩ : C(↥(Sum.inr ⁻¹' S : Set Y), ↥S)) b = 0) : b = 0 := by
  have hbij : Function.Bijective
      (Sum.elim (S.restrictPreimage Sum.inl) (S.restrictPreimage Sum.inr)) := by
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨c, hc⟩ | ⟨c, hc⟩) h
      · have h' := congrArg Subtype.val h
        exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective h'))
      · exact absurd (congrArg Subtype.val h) Sum.inl_ne_inr
      · exact absurd (congrArg Subtype.val h) Sum.inr_ne_inl
      · have h' := congrArg Subtype.val h
        exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective h'))
    · rintro ⟨a | a, ha⟩
      · exact ⟨Sum.inl ⟨a, ha⟩, rfl⟩
      · exact ⟨Sum.inr ⟨a, ha⟩, rfl⟩
  let e : (↥(Sum.inl ⁻¹' S : Set X) ⊕ ↥(Sum.inr ⁻¹' S : Set Y)) ≃ₜ ↥S :=
    (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen
      (Continuous.sumElim continuous_inl.restrictPreimage continuous_inr.restrictPreimage)
      (IsOpenMap.sumElim (IsOpenMap.restrictPreimage isOpenMap_inl S)
        (IsOpenMap.restrictPreimage isOpenMap_inr S))
  have hj : singularCohomologyB.map R A n (⟨e, e.continuous⟩ : C(_, ↥S)) b = 0 := by
    refine singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero R A n _ ?_ ?_
    · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      exact h1
    · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      exact h2
  have hid : (⟨e, e.continuous⟩ : C(_, ↥S)).comp ⟨e.symm, e.symm.continuous⟩ =
      ContinuousMap.id ↥S := ContinuousMap.ext fun p => e.apply_symm_apply p
  have h := congrArg (singularCohomologyB.map R A n (⟨e.symm, e.symm.continuous⟩ : C(↥S, _))) hj
  rwa [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hid, singularCohomologyB.map_id,
    LinearMap.id_apply, map_zero] at h

/-- The classes of a disjoint union which vanish on a subset are the classes whose restrictions
to the two summands vanish on the parts of the subset in the summands. -/
theorem singularCohomologyB.ker_map_val_eq_comap_inf_comap (S : Set (X ⊕ Y)) :
    LinearMap.ker (singularCohomologyB.map R A n
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, X ⊕ Y))) =
      (LinearMap.ker (singularCohomologyB.map R A n (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(Sum.inl ⁻¹' S : Set X), X)))).comap
          (singularCohomologyB.map R A n (ContinuousMap.sumInl : C(X, X ⊕ Y))) ⊓
        (LinearMap.ker (singularCohomologyB.map R A n (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(Sum.inr ⁻¹' S : Set Y), Y)))).comap
          (singularCohomologyB.map R A n (ContinuousMap.sumInr : C(Y, X ⊕ Y))) := by
  have hl : (ContinuousMap.sumInl : C(X, X ⊕ Y)).comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Sum.inl ⁻¹' S : Set X), X)) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, X ⊕ Y)).comp
        ⟨S.restrictPreimage Sum.inl, continuous_inl.restrictPreimage⟩ := rfl
  have hr : (ContinuousMap.sumInr : C(Y, X ⊕ Y)).comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Sum.inr ⁻¹' S : Set Y), Y)) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, X ⊕ Y)).comp
        ⟨S.restrictPreimage Sum.inr, continuous_inr.restrictPreimage⟩ := rfl
  refine le_antisymm ?_ ?_
  · intro a ha
    rw [LinearMap.mem_ker] at ha
    refine ⟨?_, ?_⟩
    · show singularCohomologyB.map R A n _ (singularCohomologyB.map R A n _ a) = 0
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hl,
        singularCohomologyB.map_comp, LinearMap.comp_apply, ha, map_zero]
    · show singularCohomologyB.map R A n _ (singularCohomologyB.map R A n _ a) = 0
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hr,
        singularCohomologyB.map_comp, LinearMap.comp_apply, ha, map_zero]
  · intro a ha
    have h1 : singularCohomologyB.map R A n _ (singularCohomologyB.map R A n _ a) = 0 := ha.1
    have h2 : singularCohomologyB.map R A n _ (singularCohomologyB.map R A n _ a) = 0 := ha.2
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hl,
      singularCohomologyB.map_comp, LinearMap.comp_apply] at h1
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hr,
      singularCohomologyB.map_comp, LinearMap.comp_apply] at h2
    exact singularCohomologyB.eq_zero_of_map_restrictPreimage_eq_zero R A n S _ h1 h2

/-- **Components of a disjoint union, first summand.**  The classes of `X ⊕ Y` which vanish off
the connected component of a point `x` of `X` are the classes whose restriction to `X` vanishes
off the connected component of `x` and whose restriction to `Y` vanishes. -/
theorem singularCohomologyB.ker_map_val_compl_connectedComponent_inl_eq (x : X) :
    LinearMap.ker (singularCohomologyB.map R A n (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(connectedComponent (Sum.inl x : X ⊕ Y))ᶜ, X ⊕ Y))) =
      (LinearMap.ker (singularCohomologyB.map R A n (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(connectedComponent x)ᶜ, X)))).comap
          (singularCohomologyB.map R A n (ContinuousMap.sumInl : C(X, X ⊕ Y))) ⊓
        LinearMap.ker (singularCohomologyB.map R A n (ContinuousMap.sumInr : C(Y, X ⊕ Y))) := by
  have h1 : (Sum.inl ⁻¹' (connectedComponent (Sum.inl x : X ⊕ Y))ᶜ : Set X) =
      (connectedComponent x)ᶜ := by
    rw [connectedComponent_inl_eq_image, preimage_compl,
      preimage_image_eq _ Sum.inl_injective]
  have h2 : (Sum.inr ⁻¹' (connectedComponent (Sum.inl x : X ⊕ Y))ᶜ : Set Y) = univ := by
    rw [connectedComponent_inl_eq_image]
    exact eq_univ_of_forall fun y ⟨u, _, hu⟩ => Sum.inl_ne_inr hu
  rw [singularCohomologyB.ker_map_val_eq_comap_inf_comap,
    singularCohomologyB.ker_map_val_congr R A n h1, singularCohomologyB.ker_map_val_eq_bot R A n h2]
  rfl

/-- **Components of a disjoint union, second summand.**  The classes of `X ⊕ Y` which vanish off
the connected component of a point `y` of `Y` are the classes whose restriction to `Y` vanishes
off the connected component of `y` and whose restriction to `X` vanishes. -/
theorem singularCohomologyB.ker_map_val_compl_connectedComponent_inr_eq (y : Y) :
    LinearMap.ker (singularCohomologyB.map R A n (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(connectedComponent (Sum.inr y : X ⊕ Y))ᶜ, X ⊕ Y))) =
      (LinearMap.ker (singularCohomologyB.map R A n (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(connectedComponent y)ᶜ, Y)))).comap
          (singularCohomologyB.map R A n (ContinuousMap.sumInr : C(Y, X ⊕ Y))) ⊓
        LinearMap.ker (singularCohomologyB.map R A n (ContinuousMap.sumInl : C(X, X ⊕ Y))) := by
  have h1 : (Sum.inr ⁻¹' (connectedComponent (Sum.inr y : X ⊕ Y))ᶜ : Set Y) =
      (connectedComponent y)ᶜ := by
    rw [connectedComponent_inr_eq_image, preimage_compl,
      preimage_image_eq _ Sum.inr_injective]
  have h2 : (Sum.inl ⁻¹' (connectedComponent (Sum.inr y : X ⊕ Y))ᶜ : Set X) = univ := by
    rw [connectedComponent_inr_eq_image]
    exact eq_univ_of_forall fun x ⟨u, _, hu⟩ => Sum.inr_ne_inl hu
  rw [singularCohomologyB.ker_map_val_eq_comap_inf_comap,
    singularCohomologyB.ker_map_val_congr R A n h1, singularCohomologyB.ker_map_val_eq_bot R A n h2,
    inf_comm]
  rfl

section Sum

open LinearMap.BilinForm

variable {R : Type w} [CommRing R]

/-- **Disjoint unions, in general.**  Let `L₁` and `L₂` be subgroups of the first cohomologies of
two spaces `X` and `Y`, each of them the sum of its parts in the summands of the components, with
every part Lagrangian for the restriction of a form.  Then the subgroup `L₁ ⊕ L₂` of the first
cohomology of `X ⊕ Y`, the classes whose restrictions to the two pieces lie in `L₁` and in `L₂`,
is the sum of its parts in the summands of the components of `X ⊕ Y`, with every part Lagrangian
for the restriction of the orthogonal sum of the two forms.  The spaces need not be connected,
and may be empty. -/
theorem singularCohomologyB.iSup_inf_ker_and_isLagrangianB_restrict_sum
    {β₁ : LinearMap.BilinForm R (singularCohomologyB R X R 1)}
    {β₂ : LinearMap.BilinForm R (singularCohomologyB R Y R 1)}
    {L₁ : Submodule R (singularCohomologyB R X R 1)}
    {L₂ : Submodule R (singularCohomologyB R Y R 1)}
    (h₁ : L₁ = ⨆ p : X, L₁ ⊓ LinearMap.ker (singularCohomologyB.map R R 1
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, X))))
    (h₁' : ∀ p : X, (β₁.restrict (LinearMap.ker (singularCohomologyB.map R R 1
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, X))))).IsLagrangianB
        (L₁.comap (LinearMap.ker (singularCohomologyB.map R R 1
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, X)))).subtype))
    (h₂ : L₂ = ⨆ p : Y, L₂ ⊓ LinearMap.ker (singularCohomologyB.map R R 1
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, Y))))
    (h₂' : ∀ p : Y, (β₂.restrict (LinearMap.ker (singularCohomologyB.map R R 1
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, Y))))).IsLagrangianB
        (L₂.comap (LinearMap.ker (singularCohomologyB.map R R 1
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, Y)))).subtype)) :
    (L₁.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInl : C(X, X ⊕ Y))) ⊓
          L₂.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInr : C(Y, X ⊕ Y))) =
        ⨆ p : X ⊕ Y,
          (L₁.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInl : C(X, X ⊕ Y))) ⊓
            L₂.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInr : C(Y, X ⊕ Y)))) ⊓
          LinearMap.ker (singularCohomologyB.map R R 1
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, X ⊕ Y)))) ∧
      ∀ p : X ⊕ Y, ((singularCohomologyB.sumForm β₁ β₂).restrict
        (LinearMap.ker (singularCohomologyB.map R R 1 (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(connectedComponent p)ᶜ, X ⊕ Y))))).IsLagrangianB
          ((L₁.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInl : C(X, X ⊕ Y))) ⊓
            L₂.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInr : C(Y, X ⊕ Y)))).comap
            (LinearMap.ker (singularCohomologyB.map R R 1 (⟨Subtype.val, continuous_subtype_val⟩ :
              C(↥(connectedComponent p)ᶜ, X ⊕ Y)))).subtype) := by
  have hinj := fun a h1 h2 =>
    singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero (X := X) (Y := Y) R R 1 a
      h1 h2
  have hsurj := fun a b =>
    singularCohomologyB.exists_map_inl_eq_and_map_inr_eq (X := X) (Y := Y) R R 1 a b
  have hl := fun x : X =>
    singularCohomologyB.ker_map_val_compl_connectedComponent_inl_eq (Y := Y) R R 1 x
  have hr := fun y : Y =>
    singularCohomologyB.ker_map_val_compl_connectedComponent_inr_eq (X := X) R R 1 y
  refine ⟨?_, fun p => ?_⟩
  · rw [iSup_sum]
    simp only [hl, hr]
    exact comap_inf_comap_eq_iSup_sup_iSup hinj hsurj _ _ h₁ h₂
  · rcases p with x | y
    · rw [isLagrangianB_restrict_comap_congr _ (hl x)]
      refine (isLagrangianB_restrict_comap_inf_ker_iff (fun a => hsurj a 0) (fun a b ha => ?_) _
        L₁ (L₁.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInl : C(X, X ⊕ Y))) ⊓
          L₂.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInr : C(Y, X ⊕ Y))))
        (fun z hz => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩)).2 (h₁' x)
      · rw [singularCohomologyB.sumForm_apply, ha, map_zero, LinearMap.zero_apply, add_zero]
      · show singularCohomologyB.map R R 1 _ z ∈ L₂
        rw [hz]
        exact L₂.zero_mem
    · rw [isLagrangianB_restrict_comap_congr _ (hr y)]
      refine (isLagrangianB_restrict_comap_inf_ker_iff
        (fun b => (hsurj 0 b).imp fun _ h => ⟨h.2, h.1⟩) (fun a b ha => ?_) _
        L₂ (L₁.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInl : C(X, X ⊕ Y))) ⊓
          L₂.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInr : C(Y, X ⊕ Y))))
        (fun z hz => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩)).2 (h₂' y)
      · rw [singularCohomologyB.sumForm_apply, ha, map_zero, LinearMap.zero_apply, zero_add]
      · show singularCohomologyB.map R R 1 _ z ∈ L₁
        rw [hz]
        exact L₁.zero_mem

end Sum

end AlgebraicTopology
