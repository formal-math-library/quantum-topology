/-
Normed models of completions given by families of seminorms.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Normed models of completions

Let `j` map a space `C` to a product of Banach spaces and `j₀` to a Banach space `H`, with dense
range. If `j₀` dominates every component of `j` and is dominated by finitely many, then `H` is
the closure of the range of `j`, compatibly with `C`. So a completion in infinitely many
seminorms, a topological vector space, is handled in `H`, and Fredholm operators are carried
along the equivalence.

## Main results

* `EllipticFredholm.exists_model_equiv`: the equivalence.
* `EllipticFredholm.isFredholm_conj`: Fredholm operators, their index, kernel and range along
  equivalences.
-/

open Set Topology
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace EllipticFredholm

variable {𝕜 : Type*} [RCLike 𝕜]

section model

variable {C H I : Type*} [AddCommGroup C] [Module 𝕜 C] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  [CompleteSpace H] {L : I → Type*} [∀ i, NormedAddCommGroup (L i)] [∀ i, NormedSpace 𝕜 (L i)]
  [∀ i, CompleteSpace (L i)]

/-- A Banach space with a dense image of `C` whose norm is equivalent to the seminorms given by
`j` is equivalent to the closure of the range of `j`. -/
theorem exists_model_equiv (j₀ : C →ₗ[𝕜] H) (j : C →ₗ[𝕜] ∀ i, L i) (hd : DenseRange j₀)
    (hle : ∀ i, ∃ c : ℝ, ∀ x, ‖j x i‖ ≤ c * ‖j₀ x‖)
    (hge : ∃ s : Finset I, ∃ c : ℝ, ∀ x, ‖j₀ x‖ ≤ c * ∑ i ∈ s, ‖j x i‖) :
    ∃ e : H ≃L[𝕜] (LinearMap.range j).topologicalClosure, ∀ x, (e (j₀ x) : ∀ i, L i) = j x := by
  obtain ⟨s, c, hc⟩ := hge
  set T₀ : H →L[𝕜] ∀ i, L i :=
    ContinuousLinearMap.pi fun i => ((LinearMap.proj i).comp j).extendOfNorm j₀ with hT₀
  have hT : ∀ x, T₀ (j₀ x) = j x := fun x => funext fun i =>
    LinearMap.extendOfNorm_eq hd (hle i) x
  have hmem : ∀ h, T₀ h ∈ (LinearMap.range j).topologicalClosure := fun h =>
    hd.induction_on h ((Submodule.isClosed_topologicalClosure _).preimage T₀.continuous) fun x =>
      Submodule.le_topologicalClosure _ ⟨x, (hT x).symm⟩
  set T := T₀.codRestrict _ hmem
  set R : (∀ i, L i) →L[𝕜] ∀ i : s, L i :=
    ContinuousLinearMap.pi fun i : s => ContinuousLinearMap.proj (i : I)
  set P : H →L[𝕜] ∀ i : s, L i := R ∘L T₀ with hP
  have hbound : ∀ h, ‖h‖ ≤ |c| * s.card * ‖P h‖ := fun h => by
    refine hd.induction_on h (isClosed_le continuous_norm (by fun_prop)) fun x => ?_
    have h1 : ∀ i ∈ s, ‖j x i‖ ≤ ‖P (j₀ x)‖ := fun i hi => by
      refine le_of_eq_of_le ?_ (norm_le_pi_norm (P (j₀ x)) ⟨i, hi⟩)
      simp [hP, R, hT]
    refine ((hc x).trans (mul_le_mul_of_nonneg_right (le_abs_self c)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _ _ h1).trans_eq ?_) (abs_nonneg c)
    rw [nsmul_eq_mul]
  have hanti : AntilipschitzWith ⟨|c| * s.card, by positivity⟩ P :=
    P.antilipschitz_of_bound hbound
  have hclosed : IsClosed (range P) := hanti.isClosed_range P.uniformContinuous
  set eP := P.equivRange hanti.injective hclosed
  have hsub : ∀ u : (LinearMap.range j).topologicalClosure, R u ∈ P.range := by
    rintro ⟨u, hu⟩
    refine map_mem_closure (t := range P) R.continuous hu (fun _ hv => ?_) |>
      fun h => hclosed.closure_eq.le h
    obtain ⟨x, rfl⟩ := hv
    exact ⟨j₀ x, by simp [hP, hT]⟩
  set G : (LinearMap.range j).topologicalClosure →L[𝕜] H := (eP.symm : P.range →L[𝕜] H) ∘L
    (R ∘L (LinearMap.range j).topologicalClosure.subtypeL).codRestrict P.range hsub with hG
  have hGT : ∀ h, G (T h) = h := fun h => by
    rw [hG, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    exact eP.symm_apply_eq.2 (Subtype.ext rfl)
  have hdense : DenseRange fun x => T (j₀ x) := by
    intro u
    rw [closure_subtype, ← range_comp]
    have : (Subtype.val ∘ fun x => T (j₀ x)) = j := funext fun x => hT x
    rw [this]
    exact u.2
  have hTG : ∀ u, T (G u) = u := fun u =>
    hdense.induction_on u (isClosed_eq (by fun_prop) continuous_id) fun x => by rw [hGT]
  exact ⟨.equivOfInverse T G hGT hTG, hT⟩

end model

variable {X Y : Type*} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [T2Space X] [AddCommGroup Y] [Module 𝕜 Y]
  [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 Y] [T2Space Y]
  {X' Y' : Type*} [AddCommGroup X'] [Module 𝕜 X'] [TopologicalSpace X']
  [IsTopologicalAddGroup X'] [ContinuousSMul 𝕜 X'] [T2Space X']
  [AddCommGroup Y'] [Module 𝕜 Y'] [TopologicalSpace Y'] [IsTopologicalAddGroup Y']
  [ContinuousSMul 𝕜 Y'] [T2Space Y']

/-- A Fredholm operator gives one between equivalent spaces, with the same index, the kernel and
range being the images. -/
theorem isFredholm_conj {u : X →L[𝕜] Y} (hu : IsFredholm u) (e : X ≃L[𝕜] X') (f : Y ≃L[𝕜] Y') :
    let v : X' →L[𝕜] Y' := (f : Y →L[𝕜] Y') ∘L u ∘L (e.symm : X' →L[𝕜] X)
    IsFredholm v ∧ v.toLinearMap.index = u.toLinearMap.index ∧
      v.ker = u.ker.map (e.toLinearEquiv : X →ₗ[𝕜] X') ∧
      v.range = u.range.map (f.toLinearEquiv : Y →ₗ[𝕜] Y') := by
  intro v
  obtain ⟨w, hw⟩ := hu.exists_isQuasiInverse
  have hk : v.ker = u.ker.map (e.toLinearEquiv : X →ₗ[𝕜] X') := by
    ext x
    rw [Submodule.mem_map_equiv]
    show f (u (e.symm x)) = 0 ↔ u (e.symm x) = 0
    exact f.toLinearEquiv.map_eq_zero_iff
  have hr : v.range = u.range.map (f.toLinearEquiv : Y →ₗ[𝕜] Y') := by
    ext y
    rw [Submodule.mem_map_equiv]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, (f.symm_apply_apply _).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨e x, show f (u (e.symm (e x))) = y by
        rw [e.symm_apply_apply, show u x = f.symm y from hx, f.apply_symm_apply]⟩
  refine ⟨.of_isQuasiInverse (v := (e : X →L[𝕜] X') ∘L w ∘L (f.symm : Y' →L[𝕜] Y))
    (e.symm.isQuasiInverse.comp (hw.comp f.isQuasiInverse)), ?_, hk, hr⟩
  have hu' : u.range.map (f.toLinearEquiv : Y →ₗ[𝕜] Y') = v.range := hr.symm
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, hk,
    ← (Submodule.Quotient.equiv u.range v.range f.toLinearEquiv hu').finrank_eq,
    (e.toLinearEquiv.submoduleMap u.ker).finrank_eq]

end EllipticFredholm
