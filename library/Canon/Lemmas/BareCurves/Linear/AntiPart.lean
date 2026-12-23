/-
Functions on a Riemann surface with boundary near a simple zero of a holomorphic function.
-/
import Canon.Lemmas.BareCurves.HolomorphicCoordinate
import Canon.Lemmas.BareCurves.HolomorphicFunctions
import Canon.Lemmas.BareCurves.Linear.BundleFunctions

/-!
# The antilinear part of the differential of a function

## Main definitions

* `BareCurves.antiPart`: twice the antilinear part of the differential of a complex function.
* `BareCurves.HasAntiPartAt f p v a`: its value on a vector, with the rules for sums and products.

## Main result

* `BareCurves.exists_forall_sub_eq_mul`: near a simple zero of a holomorphic function, the other
  holomorphic functions that vanish there are multiples of it.
-/

open Manifold Metric Set SkeinCount Topology
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {f g : S → ℂ}
  {p : S}

/-- Twice the antilinear part of the differential of a complex function. -/
def antiPart (f : S → ℂ) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mvfderiv (𝓡∂ 2) f p
  d + Complex.I • d.comp turn

theorem antiPart_apply (f : S → ℂ) (p : S) (v : EuclideanSpace ℝ (Fin 2)) : antiPart f p v =
    mvfderiv (𝓡∂ 2) f p v + Complex.I * mvfderiv (𝓡∂ 2) f p (turn v) := rfl

/-- The antilinear part in terms of the differential. -/
theorem antiPart_eq {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ}
    (h : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f p L) (v : EuclideanSpace ℝ (Fin 2)) :
    antiPart f p v = L v + Complex.I * L (turn v) :=
  congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => L v + Complex.I * L (turn v)) h.mfderiv

theorem antiPart_congr (h : f =ᶠ[𝓝 p] g) : antiPart f p = antiPart g p :=
  congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => L + Complex.I • L.comp turn) h.mfderiv_eq

theorem antiPart_const (c : ℂ) : antiPart (fun _ : S => c) p = 0 := by
  ext v
  rw [antiPart_eq (L := 0) (hasMFDerivAt_const c p)]
  simp

/-- The function `f` is differentiable at `p`, and `a` is the value of `antiPart f p` on `v`. -/
def HasAntiPartAt (f : S → ℂ) (p : S) (v : EuclideanSpace ℝ (Fin 2)) (a : ℂ) : Prop :=
  MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f p ∧ antiPart f p v = a

namespace HasAntiPartAt

variable {v : EuclideanSpace ℝ (Fin 2)} {a b : ℂ}

theorem of_contMDiffAt (hf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f p) :
    HasAntiPartAt f p v (antiPart f p v) := ⟨hf.mdifferentiableAt (by simp), rfl⟩

protected theorem const (c : ℂ) : HasAntiPartAt (fun _ => c) p v 0 :=
  ⟨mdifferentiableAt_const, by rw [antiPart_const, zero_apply]⟩

protected theorem add (hf : HasAntiPartAt f p v a) (hg : HasAntiPartAt g p v b) :
    HasAntiPartAt (fun q => f q + g q) p v (a + b) := by
  refine ⟨hf.1.add hg.1, (antiPart_eq (hf.1.hasMFDerivAt.add hg.1.hasMFDerivAt) v).trans ?_⟩
  rw [← hf.2, ← hg.2, antiPart_apply, antiPart_apply, add_add_add_comm, ← mul_add]
  rfl

/-- **The product rule.** -/
protected theorem mul (hf : HasAntiPartAt f p v a) (hg : HasAntiPartAt g p v b) :
    HasAntiPartAt (fun q => f q * g q) p v (f p * b + g p * a) := by
  have h (a b c d : ℂ) : f p * a + g p * b + Complex.I * (f p * c + g p * d) =
    f p * (a + Complex.I * c) + g p * (b + Complex.I * d) := by ring
  refine ⟨hf.1.mul hg.1, (antiPart_eq (hf.1.hasMFDerivAt.mul hg.1.hasMFDerivAt) v).trans ?_⟩
  rw [← hf.2, ← hg.2]
  exact h _ _ _ _

end HasAntiPartAt

/-- The operator on vectors of functions. -/
theorem dbar_apply {n : ℕ} {z : S → Fin n → ℂ}
    (hz : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z p) (v : EuclideanSpace ℝ (Fin 2)) (k : Fin n) :
    dbar z p v k = antiPart (fun q => z q k) p v := by
  exact (antiPart_eq ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ)
    k).hasMFDerivAt.comp p hz.hasMFDerivAt) v).symm

/-- The antilinear part is determined by its value on one vector. -/
theorem antiPart_eq_zero_iff : antiPart f p = 0 ↔
    partialDeriv f 0 p = Complex.I * partialDeriv f 1 p := by
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mvfderiv (𝓡∂ 2) f p
  have h0 : partialDeriv f 0 p = L (EuclideanSpace.single 0 1) := rfl
  have h1 : partialDeriv f 1 p = L (EuclideanSpace.single 1 1) := rfl
  have hv (v : EuclideanSpace ℝ (Fin 2)) :
      L v = v 0 * L (EuclideanSpace.single 0 1) + v 1 * L (EuclideanSpace.single 1 1) := by
    have h2 : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext k
      fin_cases k <;> simp
    conv_lhs => rw [h2, map_add, map_smul, map_smul]
    simp
  have h2 (v : EuclideanSpace ℝ (Fin 2)) : antiPart f p v = L v + Complex.I * L (turn v) := rfl
  rw [h0, h1]
  refine ⟨fun h => ?_, fun h => ContinuousLinearMap.ext fun v => ?_⟩
  · have h3 := h2 (EuclideanSpace.single 1 1)
    rw [h, hv (turn _)] at h3
    simp [turn] at h3
    linear_combination Complex.I * h3 + L (EuclideanSpace.single 0 1) * Complex.I_mul_I
  · rw [h2, hv v, hv (turn v), h]
    simp [turn]
    linear_combination (v 1 * L (EuclideanSpace.single 1 1)) * Complex.I_mul_I

theorem antiPart_turn (v : EuclideanSpace ℝ (Fin 2)) :
    antiPart f p (turn v) = -Complex.I * antiPart f p v := by
  have h (a b : ℂ) : a + Complex.I * -b = -Complex.I * (b + Complex.I * a) := by
    linear_combination a * Complex.I_mul_I
  have h1 : antiPart f p (turn v) = mvfderiv (𝓡∂ 2) f p (turn v) +
      Complex.I * -mvfderiv (𝓡∂ 2) f p v := by
    rw [antiPart_apply, turn_turn]
    exact congrArg (fun a : ℂ => _ + Complex.I * a)
      (map_neg (mvfderiv (𝓡∂ 2) f p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) v)
  exact h1.trans (h _ _)

variable [BorderedRiemannSurface S] {N : Set S}

theorem contMDiff_antiPart (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) : ContMDiff (𝓡∂ 2).tangent
    𝓘(ℝ, ℂ) ∞ fun v : TangentBundle (𝓡∂ 2) S => antiPart f v.1 v.2 := by
  have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞ fun q : S => fun _ : Fin 1 => f q :=
    contMDiff_pi_space.2 fun _ => hf
  exact (contMDiff_pi_space.1 (dbar_mem_antilinearForms h1).1 0).congr fun v =>
    (dbar_apply (h1.mdifferentiable (by simp) v.1) v.2 0).symm

/-- **Division of holomorphic functions.**  Near a simple zero of a holomorphic function, the other
holomorphic functions that vanish there are multiples of it. -/
theorem exists_forall_sub_eq_mul (hN : IsOpen N) (hg : IsHolomorphicFunctionOn g N) (hp : p ∈ N)
    (hpi : p ∈ (𝓡∂ 2).interior S) (hp0 : g p = 0) (hp1 : partialDeriv g 1 p ≠ 0) :
    ∃ O ⊆ N, IsOpen O ∧ p ∈ O ∧ O ⊆ (𝓡∂ 2).interior S ∧ (∀ q ∈ O, g q = 0 → q = p) ∧
      ∀ f, IsHolomorphicFunctionOn f O → ∃ k, IsHolomorphicFunctionOn k O ∧
        ∀ q ∈ O, f q - f p = g q * k q := by
  obtain ⟨r, hr, G, hG, hGs, hGi, hG0, hGg⟩ := exists_isOpenEmbedding_ball hN hg hp hpi hp0 hp1
  have hO : IsOpen (G '' ball 0 r) := by
    rw [image_eq_range]
    exact hG.isOpen_range
  have hsub : G '' ball 0 r ⊆ N := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hGg a ha).1
  have hg' : IsHolomorphicFunctionOn g (G '' ball 0 r) :=
    ⟨hg.1.mono hsub, fun q hq => hg.2 q (hsub hq)⟩
  refine ⟨_, hsub, hO, ⟨0, mem_ball_self hr, hG0⟩, ?_, ?_, fun f hf => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact hGi a ha
  · rintro _ ⟨a, ha, rfl⟩ h0
    rw [(hGg a ha).2] at h0
    rw [h0, hG0]
  have h1 : DifferentiableOn ℂ (fun a => f (G a)) (ball 0 r) := differentiableOn_comp_coordinate hO
    hg' hf isOpen_ball hGs fun a ha => ⟨mem_image_of_mem G ha, (hGg a ha).2⟩
  have h2 := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) hr)).2 h1
  have hmaps : MapsTo g (G '' ball 0 r) (ball 0 r) := by
    rintro _ ⟨a, ha, rfl⟩
    rwa [(hGg a ha).2]
  refine ⟨fun q => dslope (fun a => f (G a)) 0 (g q), ⟨?_, fun q hq => ?_⟩, ?_⟩
  · exact ((h2.contDiffOn isOpen_ball).restrict_scalars ℝ).contMDiffOn.comp hg'.1 hmaps
  · have h3 := h2.differentiableAt (isOpen_ball.mem_nhds (hmaps hq))
    have h4 := (hg'.1.contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp)
    rw [partialDeriv_comp_fderiv (h3.restrictScalars ℝ) h4,
      partialDeriv_comp_fderiv (h3.restrictScalars ℝ) h4, fderiv_apply_eq_deriv_mul h3,
      fderiv_apply_eq_deriv_mul h3, hg'.2 q hq]
    ring
  · rintro _ ⟨a, ha, rfl⟩
    have h3 := sub_smul_dslope (fun a => f (G a)) 0 a
    rw [sub_zero, smul_eq_mul, hG0] at h3
    beta_reduce
    rw [(hGg a ha).2, h3]

end

end BareCurves
