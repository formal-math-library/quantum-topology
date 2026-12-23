/-
Flow lines of a field which raises a function at unit speed off one point.
-/
import Canon.Lemmas.Bordism.FlowLine

/-!
# Flow lines of a slab with one critical point

An elementary piece of a bordism is a compact manifold `W`, with any boundary and corners, with a
real function `f` taking its values in `[a, b]` and a vector field `X` along which `f` increases
at unit speed off one point `p`.  This file fixes the vocabulary, independent of the model of the
manifold and of its dimension, and proves the calculus of the flow lines which avoid `p`.

## Main definitions

* `BordismPresentation.Handle.FlowLine I X p τ x x'`: the point `x'` is reached from `x` in
  time `τ ≥ 0` along an integral curve of `X` which avoids `p`.
* `BordismPresentation.Handle.IsSlab I f X p a b e₀ e₁`: the function and the field make `W` a
  slab between its bottom face, with collar `e₀`, and its top face, with collar `e₁`, the point
  `p` being its only critical point.

## Main results

* `BordismPresentation.Handle.FlowLine.apply_eq`: unit speed.
* `BordismPresentation.Handle.FlowLine.unique_right`,
  `BordismPresentation.Handle.FlowLine.unique_left`: a flow line is determined by its duration
  and one of its two ends.
* `BordismPresentation.Handle.FlowLine.trans`, `BordismPresentation.Handle.FlowLine.exists_split`:
  concatenation and splitting.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace BordismPresentation.Handle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] (J : ModelWithCorners ℝ EF HF)
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HF G]

/-- The point `x'` is reached from the point `x` in time `τ ≥ 0` along the field `X`: an integral
curve of `X` on `[0, τ]` goes from `x` to `x'` and avoids the point `p`. -/
def FlowLine (X : (x : W) → TangentSpace I x) (p : W) (τ : ℝ) (x x' : W) : Prop :=
  0 ≤ τ ∧ ∃ γ : ℝ → W, γ 0 = x ∧ γ τ = x' ∧ IsMIntegralCurveOn γ X (Icc 0 τ) ∧
    ∀ s ∈ Icc 0 τ, γ s ≠ p

variable [IsManifold I ∞ W] in
/-- The function `f` and the field `X` make the manifold `W` a slab from the face `F`, with
collar `e₀`, to the face `G`, with collar `e₁`, whose only critical point is `p`.  The field is
smooth and raises `f` at unit speed off `p`; near the two faces `f` is `a` plus, respectively `b`
minus, the collar coordinate, and the lines of the collars are flow lines; on a closed set of
values strictly between `a` and `b` which avoids `p` the field agrees with a complete smooth
flow.  The last clause is what a field tangent to the rest of the boundary provides. -/
structure IsSlab (f : W → ℝ) (X : (x : W) → TangentSpace I x) (p : W) (a b : ℝ)
    (e₀ : EuclideanHalfSpace 1 × F → W) (e₁ : EuclideanHalfSpace 1 × G → W) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ f
  /-- The values lie between `a` and `b`. -/
  mem_Icc : ∀ x, f x ∈ Icc a b
  /-- The critical value is above the bottom. -/
  lt_apply : a < f p
  /-- The critical value is below the top. -/
  apply_lt : f p < b
  /-- The field is smooth off the critical point. -/
  contMDiffAt : ∀ x, x ≠ p → ContMDiffAt I I.tangent ∞
    (fun x => (⟨x, X x⟩ : TangentBundle I W)) x
  /-- The function increases at unit speed along the field. -/
  mfderiv_apply : ∀ x, x ≠ p → mfderiv I 𝓘(ℝ, ℝ) f x (X x) = (1 : ℝ)
  /-- The bottom collar. -/
  bottom : ∃ ε : ℝ, 0 < ε ∧ InjOn e₀ {q | q.1.1 0 < ε} ∧
    (∀ q : EuclideanHalfSpace 1 × F, q.1.1 0 < ε →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) I ∞ e₀ q ∧ f (e₀ q) = a + q.1.1 0) ∧
    (∀ x, f x < a + ε → ∃ y : F, e₀ (Manifold.halfLineMk (f x - a), y) = x) ∧
    ∀ (s₁ s₂ : ℝ) (y : F), 0 ≤ s₁ → s₁ ≤ s₂ → s₂ < ε → FlowLine I X p (s₂ - s₁)
      (e₀ (Manifold.halfLineMk s₁, y)) (e₀ (Manifold.halfLineMk s₂, y))
  /-- The top collar. -/
  top : ∃ ε : ℝ, 0 < ε ∧ InjOn e₁ {q | q.1.1 0 < ε} ∧
    (∀ q : EuclideanHalfSpace 1 × G, q.1.1 0 < ε →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) I ∞ e₁ q ∧ f (e₁ q) = b - q.1.1 0) ∧
    (∀ x, b - ε < f x → ∃ y : G, e₁ (Manifold.halfLineMk (b - f x), y) = x) ∧
    ∀ (s₁ s₂ : ℝ) (y : G), 0 ≤ s₂ → s₂ ≤ s₁ → s₁ < ε → FlowLine I X p (s₁ - s₂)
      (e₁ (Manifold.halfLineMk s₁, y)) (e₁ (Manifold.halfLineMk s₂, y))
  /-- Complete flows away from the two faces and the critical point. -/
  cutoff : ∀ K : Set W, IsClosed K → (∀ x ∈ K, x ≠ p ∧ f x ∈ Ioo a b) →
    ∃ (Θ : ℝ → W → W) (V : Set W),
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × W => Θ q.1 q.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧ IsOpen V ∧ K ⊆ V ∧
      ∀ (x : W) (t₁ t₂ : ℝ), t₁ ≤ t₂ → (∀ r ∈ Icc t₁ t₂, Θ r x ∈ V) →
        FlowLine I X p (t₂ - t₁) (Θ t₁ x) (Θ t₂ x)

variable {I} {J} {X : (x : W) → TangentSpace I x} {p : W}

namespace FlowLine

variable {τ σ : ℝ} {x y z : W}

/-- The duration of a flow line is not negative. -/
theorem nonneg (h : FlowLine I X p τ x y) : 0 ≤ τ :=
  h.1

/-- A flow line does not start at the critical point. -/
theorem ne_left (h : FlowLine I X p τ x y) : x ≠ p := by
  obtain ⟨hτ, γ, h0, -, -, hc⟩ := h
  exact h0 ▸ hc 0 ⟨le_rfl, hτ⟩

/-- A flow line does not end at the critical point. -/
theorem ne_right (h : FlowLine I X p τ x y) : y ≠ p := by
  obtain ⟨hτ, γ, -, h1, -, hc⟩ := h
  exact h1 ▸ hc τ ⟨hτ, le_rfl⟩

/-- A flow line of a given duration is a flow line of any equal duration. -/
theorem congr_time (h : FlowLine I X p τ x y) (e : τ = σ) : FlowLine I X p σ x y :=
  e ▸ h

/-- A point other than the critical one flows to itself in time zero. -/
theorem refl (hx : x ≠ p) : FlowLine I X p 0 x x := by
  refine ⟨le_rfl, fun _ => x, rfl, rfl, ?_, fun _ _ => hx⟩
  rw [Icc_self]
  exact Manifold.isMIntegralCurveOn_singleton _ _ _

/-- Flow lines concatenate. -/
theorem trans (h₁ : FlowLine I X p τ x y) (h₂ : FlowLine I X p σ y z) :
    FlowLine I X p (τ + σ) x z := by
  obtain ⟨hτ, γ₁, rfl, rfl, hγ₁, hc₁⟩ := h₁
  obtain ⟨hσ, γ₂, h0, rfl, hγ₂, hc₂⟩ := h₂
  have hγ₂' : IsMIntegralCurveOn (γ₂ ∘ (· + -τ)) X (Icc τ (τ + σ)) := by
    refine (hγ₂.comp_add (-τ)).mono fun t ht => ?_
    simp only [mem_ofPred_eq, mem_Icc]
    constructor <;> linarith [ht.1, ht.2]
  have hcat := hγ₁.concat hτ (le_add_of_nonneg_right hσ) hγ₂'
    (by simp only [Function.comp_apply, add_neg_cancel]; exact h0.symm)
  refine ⟨add_nonneg hτ hσ, _, ?_, ?_, hcat, fun s hs => ?_⟩
  · simp only [hτ, if_true]
  · by_cases hσ0 : τ + σ ≤ τ
    · have : σ = 0 := le_antisymm (by linarith) hσ
      subst this
      simp only [add_zero, le_refl, if_true]
      exact h0.symm
    · simp only [hσ0, if_false, Function.comp_apply]
      congr 1
      ring
  · by_cases hs' : s ≤ τ
    · simp only [hs', if_true]
      exact hc₁ s ⟨hs.1, hs'⟩
    · simp only [hs', if_false, Function.comp_apply]
      exact hc₂ _ ⟨by linarith [not_le.1 hs'], by linarith [hs.2]⟩

/-- Flow lines split at intermediate times. -/
theorem exists_split (h : FlowLine I X p τ x z) (hσ : σ ∈ Icc 0 τ) :
    ∃ y, FlowLine I X p σ x y ∧ FlowLine I X p (τ - σ) y z := by
  obtain ⟨hτ, γ, rfl, rfl, hγ, hc⟩ := h
  refine ⟨γ σ, ⟨hσ.1, γ, rfl, rfl, hγ.mono (Icc_subset_Icc_right hσ.2),
    fun s hs => hc s ⟨hs.1, hs.2.trans hσ.2⟩⟩,
    ⟨sub_nonneg.2 hσ.2, γ ∘ (· + σ), by simp, by simp, ?_, fun s hs => ?_⟩⟩
  · refine (hγ.comp_add σ).mono fun t ht => ?_
    simp only [mem_ofPred_eq, mem_Icc]
    constructor <;> linarith [ht.1, ht.2, hσ.1]
  · exact hc _ ⟨by linarith [hs.1, hσ.1], by linarith [hs.2]⟩

variable [IsManifold I ∞ W] [T2Space W]

/-- The end point of a flow line is determined by its starting point and its duration, the field
being continuously differentiable off the critical point. -/
theorem unique_right_of_contMDiffAt {y' : W}
    (hX : ∀ x, x ≠ p → ContMDiffAt I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I W)) x)
    (h₁ : FlowLine I X p τ x y) (h₂ : FlowLine I X p τ x y') : y = y' := by
  obtain ⟨hτ, γ₁, h0, rfl, hγ₁, hc₁⟩ := h₁
  obtain ⟨-, γ₂, h0', rfl, hγ₂, -⟩ := h₂
  exact Manifold.eqOn_Icc_of_isMIntegralCurveOn hγ₁ hγ₂
    (fun t ht => hX _ (hc₁ t ⟨ht.1, ht.2.le⟩)) (h0.trans h0'.symm) ⟨hτ, le_rfl⟩

/-- The starting point of a flow line is determined by its end point and its duration, the field
being continuously differentiable off the critical point. -/
theorem unique_left_of_contMDiffAt {x' : W}
    (hX : ∀ x, x ≠ p → ContMDiffAt I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I W)) x)
    (h₁ : FlowLine I X p τ x y) (h₂ : FlowLine I X p τ x' y) : x = x' := by
  obtain ⟨hτ, γ₁, rfl, h1, hγ₁, hc₁⟩ := h₁
  obtain ⟨-, γ₂, rfl, h1', hγ₂, -⟩ := h₂
  have hsm : ∀ t ∈ Ico 0 τ, ContMDiffAt I I.tangent 1
      (fun x => (⟨x, ((-1 : ℝ) • X) x⟩ : TangentBundle I W)) (γ₁ (τ - t)) := by
    intro t ht
    exact ContMDiffAt.const_smul_section
      (hX _ (hc₁ (τ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩))
  have key := Manifold.eqOn_Icc_of_isMIntegralCurveOn hγ₁.reverse hγ₂.reverse hsm
    (by simp only [sub_zero]; exact h1.trans h1'.symm) ⟨hτ, le_rfl⟩
  simpa using key

end FlowLine

namespace IsSlab

variable [IsManifold I ∞ W] {f : W → ℝ} {a b : ℝ} {e₀ : EuclideanHalfSpace 1 × F → W}
  {e₁ : EuclideanHalfSpace 1 × G → W}

/-- The function of a slab is differentiable everywhere. -/
theorem mdifferentiableAt (h : IsSlab I J f X p a b e₀ e₁) (x : W) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) f x :=
  (h.contMDiff x).mdifferentiableAt (by simp)

/-- The field of a slab is continuously differentiable off the critical point. -/
theorem contMDiffAt_one (h : IsSlab I J f X p a b e₀ e₁) (x : W) (hx : x ≠ p) :
    ContMDiffAt I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I W)) x :=
  (h.contMDiffAt x hx).of_le (by norm_num)

set_option backward.isDefEq.respectTransparency false in
/-- Along an integral curve which avoids the critical point the function increases at unit
speed. -/
theorem apply_eq_add_of_isMIntegralCurveOn (h : IsSlab I J f X p a b e₀ e₁) {γ : ℝ → W}
    {t₁ t₂ : ℝ} (hγ : IsMIntegralCurveOn γ X (Icc t₁ t₂)) (hc : ∀ s ∈ Icc t₁ t₂, γ s ≠ p)
    {s : ℝ} (hs : s ∈ Icc t₁ t₂) : f (γ s) = f (γ t₁) + (s - t₁) := by
  have hd : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt (fun t => f (γ t) - t) 0 (Icc t₁ t₂) t := by
    intro t ht
    have h1 := HasMFDerivAt.comp_hasMFDerivWithinAt t (h.mdifferentiableAt _).hasMFDerivAt (hγ t ht)
    have h3 : HasDerivWithinAt (f ∘ γ) 1 (Icc t₁ t₂) t := by
      rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← hasMFDerivWithinAt_iff_hasFDerivWithinAt]
      refine h1.congr_mfderiv (ContinuousLinearMap.ext fun c => ?_)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul,
        h.mfderiv_apply (γ t) (hc t ht)]
      rfl
    have h4 := h3.sub (hasDerivWithinAt_id t (Icc t₁ t₂))
    rw [sub_self] at h4
    exact h4
  have hconst := constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))) s hs
  linarith

/-- The function increases at unit speed along a flow line. -/
theorem apply_eq (h : IsSlab I J f X p a b e₀ e₁) {τ : ℝ} {x y : W}
    (hf : FlowLine I X p τ x y) : f y = f x + τ := by
  obtain ⟨hτ, γ, rfl, rfl, hγ, hc⟩ := hf
  simpa using h.apply_eq_add_of_isMIntegralCurveOn hγ hc ⟨hτ, le_rfl⟩

variable [T2Space W]

/-- In a slab the end point of a flow line is determined by its starting point and its
duration. -/
theorem unique_right (h : IsSlab I J f X p a b e₀ e₁) {τ : ℝ} {x y y' : W}
    (h₁ : FlowLine I X p τ x y) (h₂ : FlowLine I X p τ x y') : y = y' :=
  h₁.unique_right_of_contMDiffAt h.contMDiffAt_one h₂

/-- In a slab the starting point of a flow line is determined by its end point and its
duration. -/
theorem unique_left (h : IsSlab I J f X p a b e₀ e₁) {τ : ℝ} {x x' y : W}
    (h₁ : FlowLine I X p τ x y) (h₂ : FlowLine I X p τ x' y) : x = x' :=
  h₁.unique_left_of_contMDiffAt h.contMDiffAt_one h₂

end IsSlab

end BordismPresentation.Handle
