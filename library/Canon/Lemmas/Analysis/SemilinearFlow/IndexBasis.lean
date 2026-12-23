/-
The relative index of two ends as a number of solutions minus one of obstructions.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.RelativeIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndGrowth
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Primitive
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Onto

/-!
# Solutions and the relative index

Let the terms of an evolution equation on paths of vectors tend to limits without imaginary
eigenvalue.  Solutions which grow less than every exponential decay, if the right hand side does.
They form a space of finite dimension.  If finitely many independent right hand sides complete the
values of the operator, then the relative index of the limits is the dimension minus their number.

## Main results

* `SemilinearFlow.exists_solvesPath_of_isBigO`: slow solutions decay.
* `SemilinearFlow.exists_basis_relativeIndex_eq`: the relative index.
-/

open Asymptotics Filter Set Topology Module UniformSpace
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot (exists_toBounded mem_weightedPaths_of_eq_zero)
open SpectralFlow (RegularOperator SolvableOperator)
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace SemilinearFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {B₀ B₁ : Completion S →L[ℝ] Completion S}

/-- **Late**, solutions decay with the right hand side. -/
private theorem exists_isBigO_atTop (h : HasGap T 0 B₀) (hT : RegularOperator T) :
    ∃ γ > 0, ∀ ⦃B : ℝ → Completion S →L[ℝ] Completion S⦄ ⦃f v : ℝ → Completion S⦄,
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f v → Continuous B → Continuous f →
      Continuous v → Tendsto B atTop (𝓝 B₀) → (v =O[atTop] fun t => Real.exp (γ * t)) →
      ∀ δ ≤ γ, (f =O[atTop] fun t => Real.exp (-δ * t)) →
      ∀ δ' < δ, v =O[atTop] fun t => Real.exp (-δ' * t) := by
  obtain ⟨-, Q', -, hQ', h⟩ := h
  exact hT.exists_isBigO_atTop (fun x v => by
    rw [← hQ', ContinuousLinearMap.adjoint_inner_right]) fun ω x y => h 0 ω x y abs_zero.le

/-- **Early**, solutions decay with the right hand side. -/
private theorem exists_isBigO_atBot (h : HasGap T 0 B₀) (hT : RegularOperator T) :
    ∃ γ > 0, ∀ ⦃B : ℝ → Completion S →L[ℝ] Completion S⦄ ⦃f v : ℝ → Completion S⦄,
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f v → Continuous B → Continuous f →
      Continuous v → Tendsto B atBot (𝓝 B₀) → (v =O[atBot] fun t => Real.exp (-γ * t)) →
      ∀ δ ≤ γ, (f =O[atBot] fun t => Real.exp (δ * t)) →
      ∀ δ' < δ, v =O[atBot] fun t => Real.exp (δ' * t) := by
  obtain ⟨Q, Q', hQ, hQ', h⟩ := h
  obtain ⟨γ, hγ, h⟩ := exists_isBigO_atTop (T := -T) (B₀ := -B₀)
    ⟨-Q, -Q', fun v => by simp [hQ, Completion.coe_neg], fun v => by simp [hQ', Completion.coe_neg],
      fun m ω x y hm hxy => by
        obtain rfl := abs_nonpos_iff.1 hm
        refine h 0 (-ω) x y hm fun v => ?_
        have h2 := hxy v
        simp only [LinearMap.add_apply, LinearMap.neg_apply, Completion.coe_add,
          Completion.coe_neg, inner_add_right, inner_neg_right] at h2 ⊢
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩ hT.neg
  have key {g : ℝ → Completion S} {r : ℝ} (hg : g =O[atBot] fun t => Real.exp (r * t)) :
      (fun t => g (-t)) =O[atTop] fun t => Real.exp (-r * t) :=
    (hg.comp_tendsto tendsto_neg_atTop_atBot).congr_right fun t => by simp
  refine ⟨γ, hγ, fun B f v hw hB hf hv hl hv₀ δ hδ hf₀ δ' hδ' => ?_⟩
  have h2 : IsWeak toCompletion (-(toCompletion ∘ₗ (-T))) (fun t => -B (-t)) (fun t => -f (-t))
      fun t => v (-t) := fun φ t => by
    refine ((hw φ (-t)).comp t (hasDerivAt_neg t)).congr_deriv ?_
    simp only [LinearMap.neg_apply, LinearMap.comp_neg, _root_.neg_apply, inner_neg_left,
      inner_neg_right]
    ring
  refine ((h h2 (by fun_prop) (by fun_prop) (by fun_prop) (hl.comp tendsto_neg_atTop_atBot).neg
    (by simpa using key hv₀) δ hδ (key hf₀).neg_left δ' hδ').comp_tendsto
      tendsto_neg_atBot_atTop).congr (fun t => ?_) fun t => ?_ <;> simp

section Paths

variable {hT : SolvableOperator T} (hc : HasSmoothCore hT) {K : ℝ → End ℝ S}
  {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} (hK : IsOrderZero hT K B) (h₀ : HasGap T 0 B₀)
  (h₁ : HasGap T 0 B₁) (hB₀ : Tendsto B atBot (𝓝 B₀)) (hB₁ : Tendsto B atTop (𝓝 B₁))

include hc hK h₀ h₁ hB₀ hB₁

/-- **Slow solutions decay** if the right hand side does and no limit has an imaginary
eigenvalue. -/
theorem exists_solvesPath_of_isBigO : ∃ r > 0, ∀ ⦃f : ℝ → S⦄ ⦃x : ℝ → Completion S⦄,
    (∀ s, f ∈ weightedPaths hT (-s) s) → Continuous x →
    (∀ s > 0, (x =O[atBot] fun t => Real.exp (-s * t)) ∧ x =O[atTop] fun t => Real.exp (s * t)) →
    IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun t => (f t : Completion S)) x →
      ∃ p ∈ weightedPaths hT (-r) r, SolvesPath T K f p ∧ ∀ t, (p t : Completion S) = x t := by
  obtain ⟨r₀, hr₀, h₀⟩ := exists_isBigO_atBot h₀ hT.toRegularOperator
  obtain ⟨r₁, hr₁, h₁⟩ := exists_isBigO_atTop h₁ hT.toRegularOperator
  refine ⟨min r₀ r₁ / 2, half_pos (lt_min hr₀ hr₁), fun f x hf hx hxs hw => ?_⟩
  have h2 (s : ℝ) := mem_weightedBounded_weightExponent_iff.1 (coe_mem_weightedBounded (hf s))
  refine hK.exists_mem_weightedPaths hc (hf _) (mem_weightedBounded_of_isBigO hx ?_ ?_) hw
  · simp only [neg_neg]
    obtain ⟨C, hC⟩ := (h2 r₀).2.1
    refine h₀ hw B.continuous (h2 0).1 hx hB₀ (hxs r₀ hr₀).1 r₀ le_rfl (.of_bound C ?_) _
      (by linarith [min_le_left r₀ r₁])
    filter_upwards [eventually_le_atBot 0] with t ht
    simpa using hC t ht
  · obtain ⟨C, hC⟩ := (h2 r₁).2.2
    refine h₁ hw B.continuous (h2 0).1 hx hB₁ (hxs r₁ hr₁).2 r₁ le_rfl (.of_bound C ?_) _
      (by linarith [min_le_right r₀ r₁])
    filter_upwards [eventually_ge_atTop 0] with t ht
    simpa using hC t ht

/-- **The relative index counts solutions and right hand sides**: in a space `W` of slow paths with
all decaying ones, let the paths `ψ` complete the right hand sides of the equation.  The solutions
have a finite basis, and the index is their number minus that of the paths `ψ`. -/
theorem exists_basis_relativeIndex_eq {W : Submodule ℝ (ℝ → S)}
    (hW : ∀ r > 0, weightedPaths hT (-r) r ≤ W)
    (hW' : ∀ w ∈ W, Continuous (fun t => (w t : Completion S)) ∧ ∀ s > 0,
      ((fun t => (w t : Completion S)) =O[atBot] fun t => Real.exp (-s * t)) ∧
        (fun t => (w t : Completion S)) =O[atTop] fun t => Real.exp (s * t))
    {m : ℕ} {ψ : Fin m → ℝ → S} (hψ : ∀ j s, ψ j ∈ weightedPaths hT (-s) s)
    (hon : ∀ f : ℝ → S, (∀ s, f ∈ weightedPaths hT (-s) s) →
      ∃ w ∈ W, ∃ p : Fin m → ℝ, SolvesPath T K (f - ∑ j, p j • ψ j) w)
    (h0 : ∀ w ∈ W, ∀ p : Fin m → ℝ, SolvesPath T K (∑ j, p j • ψ j) w → p = 0) :
    ∃ (n : ℕ) (w : Fin n → ℝ → S), LinearIndependent ℝ w ∧
      (∀ j, w j ∈ W ∧ SolvesPath T K 0 (w j)) ∧
      (∀ v ∈ W, SolvesPath T K 0 v → v ∈ Submodule.span ℝ (range w)) ∧
        relativeIndex T B₀ B₁ = n - m := by
  obtain ⟨r, hr, hsol⟩ := exists_solvesPath_of_isBigO hc hK h₀ h₁ hB₀ hB₁
  obtain ⟨G₀, hG₀⟩ := exists_isEndOperator_of_hasGap h₀ hT.toRegularOperator
  obtain ⟨G₁, hG₁⟩ := exists_isEndOperator_of_hasGap h₁ hT.toRegularOperator
  obtain ⟨hfin, -, -⟩ := isClosed_rightHandSides hG₁ hG₀ hB₁ hB₀
  obtain ⟨j, hj⟩ := exists_toBounded (hT := hT) hr
  set R := rightHandSides toCompletion (-(toCompletion ∘ₗ T)) B
  -- bounded solutions are paths of vectors
  have hbd (x : ℝ →ᵇ Completion S) (s : ℝ) (hs : 0 < s) :
      (⇑x =O[atBot] fun t => Real.exp (-s * t)) ∧ ⇑x =O[atTop] fun t => Real.exp (s * t) := by
    constructor
    · refine .of_bound ‖x‖ ?_
      filter_upwards [eventually_le_atBot 0] with t ht
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact (x.norm_coe_le_norm t).trans (le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_exp (by nlinarith)))
    · refine .of_bound ‖x‖ ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact (x.norm_coe_le_norm t).trans (le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_exp (by positivity)))
  -- paths in `W` with decaying right hand sides are bounded
  have hW1 {f w : ℝ → S} (hw : w ∈ W) (hf : ∀ s, f ∈ weightedPaths hT (-s) s)
      (h : SolvesPath T K f w) : w ∈ weightedPaths hT (-r) r := by
    obtain ⟨p, hp, -, hpw⟩ := hsol hf (hW' w hw).1 (hW' w hw).2 (hK.isWeak h)
    rwa [← show p = w from funext fun t => Completion.coe_injective S (hpw t)]
  -- the cokernel
  let Ψ := Fintype.linearCombination ℝ fun k => j ⟨ψ k, hψ k r⟩
  have hΨ (p : Fin m → ℝ) (t : ℝ) : Ψ p t = ((∑ k, p k • ψ k) t : S) := by
    have h1 : Ψ p = j ⟨∑ k, p k • ψ k, sum_mem fun k _ => Submodule.smul_mem _ _ (hψ k r)⟩ := by
      rw [Fintype.linearCombination_apply]
      simp only [← map_smul, ← map_sum]
      refine congrArg j (Subtype.ext ?_)
      simp
    rw [h1, hj]
  have hψ' (p : Fin m → ℝ) (s : ℝ) : ∑ k, p k • ψ k ∈ weightedPaths hT (-s) s :=
    sum_mem fun k _ => Submodule.smul_mem _ _ (hψ k s)
  have hinj : Function.Injective (R.mkQ ∘ₗ Ψ) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    obtain ⟨x, hx⟩ : Ψ p ∈ R := (Submodule.Quotient.mk_eq_zero R).1 hp
    obtain ⟨q, hq, hq', -⟩ := hsol (hψ' p) x.continuous (hbd x) (funext (hΨ p) ▸ hx)
    exact h0 q (hW r hr hq) p hq'
  have hsurj : Function.Surjective (R.mkQ ∘ₗ Ψ) := by
    have h2 := sup_rightHandSides_eq_top hG₁ hG₀ hB₁ hB₀ (D := range ((↑) : S → Completion S))
      Completion.denseRange_coe (LinearMap.range Ψ ⊔ R) ?_
    · rw [sup_assoc, sup_idem] at h2
      refine LinearMap.range_eq_top.1 ?_
      rw [LinearMap.range_comp, Submodule.map_mkQ_eq_top, sup_comm, h2]
    rintro χ hχ hχc _ ⟨s, rfl⟩
    have hf (a : ℝ) : (fun t => χ t • s) ∈ weightedPaths hT (-a) a :=
      smul_mem_weightedPaths hχ hχc s _ _
    obtain ⟨w, hw, p, hp⟩ := hon _ hf
    have h3 := hW1 hw (fun a => sub_mem (hf a) (hψ' p a)) hp
    refine ⟨j ⟨_, hf r⟩, ?_, fun t => (hj _ t).trans (Completion.coe_smul _ _)⟩
    rw [← sub_add_cancel (j ⟨_, hf r⟩) (Ψ p), add_comm]
    refine Submodule.add_mem_sup ⟨p, rfl⟩ ⟨j ⟨w, h3⟩, ?_⟩
    have h4 := hK.isWeak hp
    rw [funext (hj ⟨w, h3⟩)]
    convert h4 using 2 with t
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hj, hΨ, ← Completion.coe_sub]
    rfl
  have hm : finrank ℝ ((ℝ →ᵇ Completion S) ⧸ R) = m := by
    rw [← (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq, finrank_fin_fun]
  -- the kernel
  have hker (x : solutions toCompletion (-(toCompletion ∘ₗ T)) B) :
      ∃ q ∈ weightedPaths hT (-r) r, SolvesPath T K 0 q ∧ ∀ t, (q t : Completion S) = x.1 t :=
    hsol (f := 0) (fun s => zero_mem _) x.1.continuous (hbd x) (by
      simp only [Pi.zero_apply, Completion.coe_zero]
      exact x.2)
  choose q hq hqs hqx using hker
  set β := finBasis ℝ (solutions toCompletion (-(toCompletion ∘ₗ T)) B)
  have hsum (a : Fin _ → ℝ) (t : ℝ) :
      (((∑ i, a i • q (β i)) t : S) : Completion S) = (∑ i, a i • β i).1 t := by
    rw [← toCompletion_apply]
    simp [hqx]
  refine ⟨_, fun i => q (β i), Fintype.linearIndependent_iff.2 fun a ha => ?_,
    fun i => ⟨hW r hr (hq _), hqs _⟩, fun v hv hvs => ?_, ?_⟩
  · refine Fintype.linearIndependent_iff.1 β.linearIndependent a (Subtype.ext
      (BoundedContinuousFunction.ext fun t => ?_))
    rw [← hsum, ha]
    exact Completion.coe_zero
  · have h1 := hW1 (f := 0) hv (fun s => zero_mem _) hvs
    have h2 : j ⟨v, h1⟩ ∈ solutions toCompletion (-(toCompletion ∘ₗ T)) B := by
      show IsWeak _ _ _ (fun _ => 0) (j ⟨v, h1⟩)
      rw [funext (hj ⟨v, h1⟩)]
      simpa only [Pi.zero_apply, Completion.coe_zero] using hK.isWeak hvs
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨β.equivFun ⟨_, h2⟩, funext fun t =>
      Completion.coe_injective S ?_⟩
    rw [hsum, β.sum_equivFun, hj]
  · rw [← index_eq_relativeIndex hT.toRegularOperator h₀ h₁ hB₀ hB₁, index, hm]

end Paths

end SemilinearFlow
