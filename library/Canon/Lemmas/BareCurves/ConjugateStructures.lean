/-
Almost complex structures moved by fields of endomorphisms.
-/
import Canon.Lemmas.BareCurves.Linear.EndoFields

/-!
# Conjugates of almost complex structures

Small combinations of fields of endomorphisms with compact support move an almost complex structure
by conjugation with the sum of the identity and the combination.

## Main definitions

* `BareCurves.conjugateStructure`: the conjugate of a complex structure of a vector space.

## Main results

* `BareCurves.isSmoothFamily_conjugateStructure`: the conjugates are a smooth family.
* `BareCurves.fderiv_conjugateStructure`: their derivative is a commutator.
-/

open Bundle Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : E →L[ℝ] E}

/-- **The conjugate** of the complex structure `A` by the map `1 + B`. -/
def conjugateStructure (A B : E →L[ℝ] E) : E →L[ℝ] E :=
  (1 + B) * A * Ring.inverse (1 + B)

/-- The conjugate by the identity. -/
theorem conjugateStructure_zero (A : E →L[ℝ] E) : conjugateStructure A 0 = A := by
  simp [conjugateStructure]

/-- The conjugates are complex structures. -/
theorem conjugateStructure_mul_self (h : IsUnit (1 + B)) (hA : A * A = -1) :
    conjugateStructure A B * conjugateStructure A B = -1 := by
  calc _ = (1 + B) * A * (Ring.inverse (1 + B) * (1 + B)) * A * Ring.inverse (1 + B) := by
        simp only [conjugateStructure, mul_assoc]
    _ = (1 + B) * (A * A) * Ring.inverse (1 + B) := by
        rw [Ring.inverse_mul_cancel _ h, mul_one, mul_assoc (1 + B)]
    _ = -1 := by rw [hA, mul_neg_one, neg_mul, Ring.mul_inverse_cancel _ h]

/-- Conjugates in other coordinates. -/
theorem conjugateStructure_conj (T : E ≃L[ℝ] E) (A B : E →L[ℝ] E) :
    conjugateStructure ((T : E →L[ℝ] E) ∘L A ∘L (T.symm : E →L[ℝ] E))
      ((T : E →L[ℝ] E) ∘L B ∘L (T.symm : E →L[ℝ] E)) =
    (T : E →L[ℝ] E) ∘L conjugateStructure A B ∘L (T.symm : E →L[ℝ] E) := by
  show conjugateStructure (T.conjContinuousAlgEquiv A) (T.conjContinuousAlgEquiv B) =
    T.conjContinuousAlgEquiv (conjugateStructure A B)
  simp only [conjugateStructure, map_add, map_mul, map_one, map_ringInverse]

variable [CompleteSpace E]

/-- The conjugates depend smoothly on the structure and the map. -/
theorem contDiffAt_conjugateStructure (h : IsUnit (1 + B)) :
    ContDiffAt ℝ ∞ (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => conjugateStructure p.1 p.2) (A, B) := by
  obtain ⟨u, hu⟩ := h
  have h1 : ContDiffAt ℝ ∞ Ring.inverse (1 + B) := hu ▸ contDiffAt_ringInverse ℝ u
  exact ContDiffAt.mul (by fun_prop) (ContDiffAt.comp (A, B)
    (f := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => 1 + p.2) h1 (by fun_prop))

/-- The derivative of the conjugates at the identity contains the commutator. -/
theorem hasFDerivAt_conjugateStructure (A : E →L[ℝ] E) :
    ∃ D : (E →L[ℝ] E) × (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E,
      HasFDerivAt (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => conjugateStructure p.1 p.2) D (A, 0) ∧
        ∀ C, D C = C.1 + (C.2 * A - A * C.2) := by
  have h0 : IsUnit (1 + 0 : E →L[ℝ] E) := by simp
  have h1 := ((contDiffAt_conjugateStructure (A := A) h0).differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, h1, fun C => ?_⟩
  have h2 : HasFDerivAt (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => 1 + p.2) (.snd ℝ _ _) (A, 0) :=
    hasFDerivAt_snd.const_add 1
  have h3 := (h1.clm_comp h2).unique ((h2.clm_comp hasFDerivAt_fst).congr_of_eventuallyEq (by
    have h4 : Tendsto (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => 1 + p.2) (𝓝 (A, 0)) (𝓝 (1 + 0)) :=
      h2.continuousAt
    filter_upwards [h4.eventually (Units.isOpen.mem_nhds h0)] with p hp
    show (1 + p.2) * p.1 * Ring.inverse (1 + p.2) * (1 + p.2) = (1 + p.2) * p.1
    rw [mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ hp, mul_one]))
  have h4 : conjugateStructure A 0 * C.2 + fderiv ℝ (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) =>
      conjugateStructure p.1 p.2) (A, 0) C * (1 + 0) = (1 + 0) * C.1 + C.2 * A :=
    congrArg (fun L : (E →L[ℝ] E) × (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E => L C) h3
  rw [conjugateStructure_zero, add_zero, mul_one, one_mul] at h4
  rw [eq_sub_of_add_eq' h4, add_sub_assoc]

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {J' : P → EndoField E X} {e₀ : P} {N : ℕ}
  {R : Fin N → EndoField E X}

section Parameters

variable {F H Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace Y] [ChartedSpace H Y] {c : Y → Fin N → ℝ}
  {q : Y × X} (hc : ContMDiffAt I 𝓘(ℝ, Fin N → ℝ) ∞ c q.1) (hR : ∀ j, IsSmoothEndoAt (R j) q.2)
include hc hR

omit [FiniteDimensional ℝ E] in
/-- Combinations of smooth fields depend smoothly on the coefficients. -/
theorem contMDiffAt_sum_smul :
    ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Y × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (∑ j, c q.1 j • R j q.2)) q := by
  have h (j) := ((contMDiffAt_hom_bundle _).1 (ContMDiffAt.comp (f := (Prod.snd : Y × X → X))
    (g := fun x => TotalSpace.mk' (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) x (R j x)) q (hR j) (contMDiffAt_snd (I := I)))).2
  have hc := contMDiffAt_pi_space.1 (hc.comp q (contMDiffAt_fst (J := 𝓘(ℝ, E))))
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_snd, (contMDiffAt_finsetSum
    (t := Finset.univ) fun j _ => (hc j).smul (h j)).congr_of_eventuallyEq (.of_forall fun q => ?_)⟩
  ext v
  simp [ContinuousLinearMap.inCoordinates]

/-- The conjugates of structures by combinations of smooth fields depend smoothly on the structure
and the coefficients. -/
theorem contMDiffAt_conjugateStructure {A : Y → EndoField E X}
    (hA : ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Y × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (A q.1 q.2)) q)
    (hu : IsUnit (1 + ∑ j, c q.1 j • structureAt (R j) q.2)) :
    ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Y × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (conjugateStructure (E := E) (A q.1 q.2) (∑ j, c q.1 j • R j q.2))) q := by
  have := FiniteDimensional.complete ℝ E
  refine StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := conjugateStructure)
    conjugateStructure_conj (fun T => contDiffAt_conjugateStructure ?_) hA
      (contMDiffAt_sum_smul hc hR)
  have h1 := (MulEquiv.isUnit_map T.conjContinuousAlgEquiv).2 hu
  rwa [map_add, map_one] at h1

end Parameters

/-- The sum of the identity and a combination of smooth fields stays invertible. -/
private theorem eventually_isUnit {c₀ : Fin N → ℝ} {x₀ : X} (hR : ∀ j, IsSmoothEndoAt (R j) x₀)
    (h0 : IsUnit (1 + ∑ j, c₀ j • structureAt (R j) x₀ : E →L[ℝ] E)) :
    ∀ᶠ q in 𝓝 (c₀, x₀), IsUnit (1 + ∑ j, q.1 j • structureAt (R j) q.2 : E →L[ℝ] E) := by
  have := FiniteDimensional.complete ℝ E
  let t := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let β (q : (Fin N → ℝ) × X) : E →L[ℝ] E :=
    ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) E (TangentSpace 𝓘(ℝ, E)) x₀ q.2 x₀
      q.2 (∑ j, q.1 j • R j q.2)
  have hβ {q : (Fin N → ℝ) × X} (hq : q.2 ∈ t.baseSet) :
      IsUnit (1 + β q) ↔ IsUnit (1 + ∑ j, q.1 j • structureAt (R j) q.2 : E →L[ℝ] E) := by
    let T : E ≃L[ℝ] E := t.continuousLinearEquivAt ℝ q.2 hq
    have h1 : 1 + β q = T.conjContinuousAlgEquiv (1 + ∑ j, q.1 j • structureAt (R j) q.2) := by
      rw [map_add, map_one]
      exact congrArg (1 + ·) (ContinuousLinearMap.inCoordinates_eq hq hq)
    rw [h1]
    exact MulEquiv.isUnit_map T.conjContinuousAlgEquiv
  have hbase : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have h1 : ContinuousAt β (c₀, x₀) := ((contMDiffAt_hom_bundle _).1
    (contMDiffAt_sum_smul (q := (c₀, x₀)) contMDiffAt_id hR)).2.continuousAt
  filter_upwards [continuousAt_snd.preimage_mem_nhds (t.open_baseSet.mem_nhds hbase),
    (continuousAt_const (y := (1 : E →L[ℝ] E)).add h1).eventually (Units.isOpen.mem_nhds
      ((hβ hbase).2 h0))] with q hq hq'
  exact (hβ hq).1 hq'

/-- The sums stay invertible at all points if the fields have compact support. -/
private theorem eventually_forall_isUnit (hR : ∀ j x, IsSmoothEndoAt (R j) x) {C : Set X}
    (hC : IsCompact C) (hRC : ∀ j, ∀ x ∉ C, R j x = 0) {c₀ : Fin N → ℝ}
    (h0 : ∀ x, IsUnit (1 + ∑ j, c₀ j • structureAt (R j) x : E →L[ℝ] E)) :
    ∀ᶠ c in 𝓝 c₀, ∀ x, IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E) := by
  filter_upwards [hC.eventually_forall_of_forall_eventually (x₀ := c₀)
    (P := fun c x => IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E))
    fun x _ => eventually_isUnit (fun j => hR j x) (h0 x)] with c hc x
  by_cases hx : x ∈ C
  · exact hc x hx
  · have h (j) : structureAt (R j) x = 0 := hRC j x hx
    simp [h]

/-- **The conjugates** by combinations of fields with compact support are a smooth family of almost
complex structures where the sums with the identity are invertible. -/
theorem isSmoothFamily_conjugateStructure_of_isUnit (hJ : IsSmoothFamily J' e₀)
    (hR : ∀ j x, IsSmoothEndoAt (R j) x) {C : Set X} (hC : IsCompact C)
    (hRC : ∀ j, ∀ x ∉ C, R j x = 0) {c₀ : Fin N → ℝ}
    (h0 : ∀ x, IsUnit (1 + ∑ j, c₀ j • structureAt (R j) x : E →L[ℝ] E)) :
    IsSmoothFamily (fun (e : P × (Fin N → ℝ)) x => conjugateStructure (E := E)
      (structureAt (J' e.1) x) (∑ j, e.2 j • structureAt (R j) x)) (e₀, c₀) := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨O₀, hO₀, hJ₀, hJs⟩ := hJ
  obtain ⟨O, hOO₀, hO, heO⟩ := _root_.mem_nhds_iff.1 hO₀
  obtain ⟨U, hU, hUo, h0U⟩ := _root_.mem_nhds_iff.1 (eventually_forall_isUnit hR hC hRC h0)
  have key (e : P × (Fin N → ℝ)) (he : e ∈ O ×ˢ U) (x : X) :
      ContMDiffAt (𝓘(ℝ, P × (Fin N → ℝ)).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun q : (P × (Fin N → ℝ)) × X => TotalSpace.mk'
          (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
          (conjugateStructure (E := E) (J' q.1.1 q.2) (∑ j, q.1.2 j • R j q.2))) (e, x) := by
    have h1 : ContMDiff (𝓘(ℝ, P × (Fin N → ℝ)).prod 𝓘(ℝ, E)) (𝓘(ℝ, P).prod 𝓘(ℝ, E)) ∞
        fun q : (P × (Fin N → ℝ)) × X => (q.1.1, q.2) :=
      ((ContinuousLinearMap.fst ℝ P (Fin N → ℝ)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact contMDiffAt_conjugateStructure (A := fun e => J' e.1)
      (ContinuousLinearMap.snd ℝ P (Fin N → ℝ)).contMDiff.contMDiffAt (fun j => hR j x)
      (ContMDiffAt.comp (e, x) (hJs.contMDiffAt (prod_mem_nhds
        (mem_of_superset (hO.mem_nhds he.1) hOO₀) univ_mem)) h1.contMDiffAt) (hU he.2 x)
  refine ⟨O ×ˢ U, prod_mem_nhds (hO.mem_nhds heO) (hUo.mem_nhds h0U), fun e he =>
    ⟨fun x => ?_, fun x => ?_⟩, fun q hq => (key q.1 hq.1 q.2).contMDiffWithinAt⟩
  · exact conjugateStructure_mul_self (E := E) (hU he.2 x) ((hJ₀ _ (hOO₀ he.1)).comp_self x)
  · exact (key e he x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)

/-- **The conjugates** by small combinations of fields with compact support are a smooth family of
almost complex structures. -/
theorem isSmoothFamily_conjugateStructure (hJ : IsSmoothFamily J' e₀)
    (hR : ∀ j x, IsSmoothEndoAt (R j) x) {C : Set X} (hC : IsCompact C)
    (hRC : ∀ j, ∀ x ∉ C, R j x = 0) :
    IsSmoothFamily (fun (e : P × (Fin N → ℝ)) x => conjugateStructure (E := E)
      (structureAt (J' e.1) x) (∑ j, e.2 j • structureAt (R j) x)) (e₀, 0) :=
  isSmoothFamily_conjugateStructure_of_isUnit hJ hR hC hRC fun x => by simp

omit [FiniteDimensional ℝ E] in
/-- The structures of a smooth family at one point. -/
private theorem contDiffAt_structureAt (hJ : IsSmoothFamily J' e₀) (x : X) :
    ContDiffAt ℝ ∞ (fun e => structureAt (J' e) x) e₀ := by
  obtain ⟨O, hO, -, hs⟩ := hJ
  have h1 := ((contMDiffAt_hom_bundle _).1 ((hs.contMDiffAt (x := (e₀, x))
    (prod_mem_nhds hO univ_mem)).comp e₀ (contMDiffAt_id.prodMk contMDiffAt_const))).2
  refine h1.contDiffAt.congr_of_eventuallyEq (.of_forall fun e =>
    ContinuousLinearMap.ext fun v => ?_)
  have h2 (v : E) : tangentCoordChange 𝓘(ℝ, E) x x x v = v :=
    tangentCoordChange_self (mem_extChartAt_source x)
  refine .symm ((congrArg (fun L : E →L[ℝ] E => L v) (inTangentCoordinates_eq (I := 𝓘(ℝ, E))
    (I' := 𝓘(ℝ, E)) (fun _ : P => x) (fun _ => x) (fun e => J' e x) (x₀ := e₀) (x := e)
      (mem_chart_source E x) (mem_chart_source E x))).trans ?_)
  exact (h2 _).trans (congrArg (structureAt (J' e) x) (h2 v))

/-- The derivative of the conjugates by small combinations of fields. -/
theorem fderiv_conjugateStructure (hJ : IsSmoothFamily J' e₀) (x : X) (c : Fin N → ℝ) (w : E) :
    fderiv ℝ (fun e : P × (Fin N → ℝ) => conjugateStructure (structureAt (J' e.1) x)
      (∑ j, e.2 j • structureAt (R j) x) w) (e₀, 0) (0, c) =
        (∑ j, c j • structureAt (R j) x) (structureAt (J' e₀) x w) -
          structureAt (J' e₀) x ((∑ j, c j • structureAt (R j) x) w) := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨D, hD, hD'⟩ := hasFDerivAt_conjugateStructure (structureAt (J' e₀) x)
  let B : P × (Fin N → ℝ) →L[ℝ] E →L[ℝ] E := ∑ j, ((ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.snd ℝ P (Fin N → ℝ))).smulRight (structureAt (R j) x)
  have hB (e : P × (Fin N → ℝ)) : B e = ∑ j, e.2 j • structureAt (R j) x := by simp [B]
  have h0 : B (e₀, 0) = 0 := by simp [hB]
  have h1 : HasFDerivAt (fun e : P × (Fin N → ℝ) => structureAt (J' e.1) x)
      ((fderiv ℝ (fun e => structureAt (J' e) x) e₀).comp (.fst ℝ P (Fin N → ℝ))) (e₀, 0) :=
    HasFDerivAt.comp (g := fun e => structureAt (J' e) x) (e₀, (0 : Fin N → ℝ))
      ((contDiffAt_structureAt hJ x).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst
  rw [← h0] at hD
  have h2 := (hD.comp (e₀, (0 : Fin N → ℝ)) (h1.prodMk B.hasFDerivAt)).clm_apply
    (hasFDerivAt_const w (e₀, (0 : Fin N → ℝ)))
  simp only [Function.comp_def, hB] at h2
  rw [h2.fderiv]
  simp [hD', hB]

end BareCurves
