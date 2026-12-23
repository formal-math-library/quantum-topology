/-
The images in `S² × S¹` of the preimage loops of the keychain.
-/
import Canon.Lemmas.CGP.Keychain.Model
import Canon.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.CurveFigure
import Canon.Lemmas.RibbonGraph.MeridionalLoops

/-!
# The images of the meridional preimage loops

A map of space into `S² × S¹` which takes the preimage point of slope `ρ` and parameter `u` in a
half-plane to the point `(A ρ, e^{i (η u + c)})` takes the meridional loop of a slope, framed in
its half-plane normally to it, to the vertical circle over `A ρ`, framed by the velocity of
`A`.

## Main results

* `RibbonGraphB.image_curveFigure_periodic`: the image of the figure of a closed curve.
* `CGP.Keychain.image_slopeLoop`: the image of the figure of a meridional preimage loop.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonGraphB

universe v u

variable {C : Type u} [CategoryTheory.Category.{v} C] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M]

/-- If a map takes a closed framed curve, parametrised by `u`, onto the curve `c`, its velocities
to positive multiples of `ε` times those of `c`, and its framings to `V` up to positive factors
and the velocities of `c`, then it takes the figure of the ribbon to the ribbon along `c` framed
by `V`. -/
theorem image_curveFigure_periodic (ψ : ℝ × ℝ × ℝ → M) {γ ν : ℝ → ℝ × ℝ × ℝ}
    (hγ : Function.Periodic γ 1) (hν : Function.Periodic ν 1) (X : C) {u : ℝ → ℝ}
    (hu : Function.Surjective u) {ε : ℝ} (c : ℝ → M) (V : ∀ t, TangentSpace I (c t))
    (hpt : ∀ s, ψ (γ s) = c (u s))
    (hvel : ∀ s, ∃ k > 0, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (γ s) (deriv γ s) : E) =
      (k * ε) • (mfderiv 𝓘(ℝ, ℝ) I c (u s) 1 : E))
    (hframe : ∀ s, ∃ b > (0 : ℝ), ∃ e : ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (γ s) (ν s) : E) =
      b • (V (u s) : E) + e • (mfderiv 𝓘(ℝ, ℝ) I c (u s) 1 : E))
    (hε : ε ≠ 0) :
    (Figure.image I ψ (curveFigure γ ν 1 X)).1 =
      {z | ∃ t, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
        z = ⟨c t, (a * ε) • mfderiv 𝓘(ℝ, ℝ) I c t 1,
          b • V t + e • mfderiv 𝓘(ℝ, ℝ) I c t 1, X⟩} := by
  have hd : Function.Periodic (deriv γ) 1 := fun s => by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · s) (funext hγ)
  have heq : ∀ {x y : M} (_ : x = y) (p q : E × E × C), p = q →
      (⟨x, p⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) = ⟨y, q⟩ := by
    rintro x y rfl p q rfl
    rfl
  ext z
  constructor
  · rintro ⟨_, ⟨s, -, a, ha, b, hb, e, rfl⟩, rfl⟩
    obtain ⟨k, hk, h1⟩ := hvel s
    obtain ⟨b', hb', e', h2⟩ := hframe s
    have key : ∀ (L : ℝ × ℝ × ℝ →L[ℝ] E) (g n : ℝ × ℝ × ℝ) (T W : E), L g = (k * ε) • T →
        L n = b' • W + e' • T →
        (L ((a * 1) • g), L (b • n + e • g), X) =
          ((a * k * ε) • T, (b * b') • W + (b * e' + e * (k * ε)) • T, X) := by
      intro L g n T W hg hn
      simp only [map_add, map_smul, hg, hn, Prod.mk.injEq, and_true]
      constructor <;> module
    exact ⟨u s, a * k, mul_pos ha hk, b * b', mul_pos hb hb', b * e' + e * (k * ε),
      heq (hpt s) _ _ (key _ _ _ _ _ h1 h2)⟩
  · rintro ⟨t, a, ha, b, hb, e, rfl⟩
    obtain ⟨s, rfl⟩ := hu t
    obtain ⟨k, hk, h1⟩ := hvel s
    obtain ⟨b', hb', e', h2⟩ := hframe s
    have hs : ∀ {α : Type} (f : ℝ → α), Function.Periodic f 1 → f (Int.fract s) = f s :=
      fun f hf => by
        have h := hf.sub_int_mul_eq (x := s) ⌊s⌋
        rwa [mul_one] at h
    have key : ∀ (L : ℝ × ℝ × ℝ →L[ℝ] E) (g n : ℝ × ℝ × ℝ) (T W : E), L g = (k * ε) • T →
        L n = b' • W + e' • T →
        (L ((a / k * 1) • g), L ((b / b') • n + ((e - b / b' * e') / (k * ε)) • g), X) =
          ((a * ε) • T, b • W + e • T, X) := by
      intro L g n T W hg hn
      simp only [map_add, map_smul, hg, hn, Prod.mk.injEq, and_true, smul_add, smul_smul,
        div_mul_cancel₀ b hb'.ne', div_mul_cancel₀ _ (mul_ne_zero hk.ne' hε)]
      refine ⟨?_, ?_⟩
      · congr 1
        field_simp
      · module
    exact ⟨(γ s, (a / k * 1) • deriv γ s,
      (b / b') • ν s + ((e - b / b' * e') / (k * ε)) • deriv γ s, X),
      ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, a / k, div_pos ha hk, b / b',
        div_pos hb hb', (e - b / b' * e') / (k * ε), by rw [hs γ hγ, hs ν hν, hs (deriv γ) hd]⟩,
      heq (hpt s) _ _ (key _ _ _ _ _ h1 h2)⟩

/-- The preimage point of slope `ρ` and parameter `u` in the half-plane of parameter `θ`. -/
def slopePoint (θ ρ u : ℝ) : ℝ × ℝ × ℝ :=
  meridionalPoint θ (ρ / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin u)))
    (Real.cos u / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin u)))

/-- The derivative of the preimage point in the slope is a positive multiple of the normal to
the preimage loop in its half-plane. -/
theorem hasDerivAt_slopePoint {ρ : ℝ} (hρ : 0 < ρ) (θ u : ℝ) :
    ∃ m > (0 : ℝ), HasDerivAt (fun ρ' => slopePoint θ ρ' u)
      (m • ((1 - Real.sqrt (1 + ρ ^ 2) * Real.sin u) • roundRadial θ +
        (-(ρ * Real.cos u)) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))) ρ := by
  set R := Real.sqrt (1 + ρ ^ 2) with hRdef
  have hR : R ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt (by positivity)
  have hR1 : 1 < R := (Real.lt_sqrt zero_le_one).2 (by nlinarith)
  have hd : R - Real.sin u ≠ 0 := by linarith [Real.sin_le_one u]
  refine ⟨(1 : ℝ) / (4 * R * (R - Real.sin u) ^ 2),
    div_pos one_pos (mul_pos (by linarith) (by positivity)), ?_⟩
  have hq : HasDerivAt (fun ρ' : ℝ => 4 * (Real.sqrt (1 + ρ' ^ 2) - Real.sin u))
      (4 * (ρ / R)) ρ := by
    have h1 : HasDerivAt (fun ρ' : ℝ => 1 + ρ' ^ 2) (2 * ρ) ρ := by
      simpa using ((hasDerivAt_id ρ).pow 2).const_add 1
    refine (((h1.sqrt (by positivity)).sub_const _).const_mul 4).congr_deriv ?_
    rw [← hRdef]
    field_simp
  have hA := (hasDerivAt_id ρ).div hq (by rw [← hRdef]; exact mul_ne_zero four_ne_zero hd)
  have hB := (hasDerivAt_const ρ (Real.cos u)).div hq
    (by rw [← hRdef]; exact mul_ne_zero four_ne_zero hd)
  refine (((hA.mul_const (Real.cos (2 * Real.pi * θ))).const_add (1 / 2)).prodMk
    (((hA.mul_const (Real.sin (2 * Real.pi * θ))).const_add (1 / 2)).prodMk
      (hB.const_add (1 / 2)))).congr_deriv ?_
  simp only [id, ← hRdef, roundRadial, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero,
    add_zero, zero_add, mul_one, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · linear_combination Real.cos (2 * Real.pi * θ) * hR
  · linear_combination Real.sin (2 * Real.pi * θ) * hR
  · ring

theorem meridionalLoop_eq_slopePoint {ρ : ℝ} (hρ : 0 < ρ) (θ σ c s : ℝ) :
    meridionalLoop θ (Real.sqrt (1 + ρ ^ 2) / (4 * ρ)) (1 / (4 * ρ)) (1 / Real.sqrt (1 + ρ ^ 2))
        σ c s = slopePoint θ ρ (2 * Real.pi * (σ * s + c)) :=
  meridionalLoop_eq_div hρ θ σ c s

end RibbonGraphB

namespace CGP

namespace Keychain

open RibbonGraphB

/-- A map `ψ` of space into `S² × S¹` which takes the preimage points of the slopes near `ρ j`
in the half-plane of the loop `j` to `(A ρ', e^{i (η u + c')})` takes that loop, with its normal
framing, to the circle over `A (ρ j)`, in the direction `σ j η`, framed by the velocity of `A`
times the sign of `κ j`. -/
theorem image_slopeLoop {C : Type*} [CategoryTheory.Category C]
    {n : ℕ} {θ ρ σ c : Fin n → ℝ} {κ : Fin n → ℝ → ℝ}
    {hθ : ∀ i j, ∀ k : ℤ, θ i - θ j = k → i = j} {hρ : ∀ j, 4 / 3 < ρ j}
    {hσ : ∀ j, σ j = 1 ∨ σ j = -1} {hκ : ∀ j, ContDiff ℝ ∞ (κ j)}
    {hκ₁ : ∀ j, Function.Periodic (κ j) 1} {hκ₀ : ∀ j s, κ j s ≠ 0}
    (ψ : ℝ × ℝ × ℝ → Space) (j : Fin n) (X : C)
    {A : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {η c' : ℝ} (hη : η ≠ 0)
    (hA : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) A (ρ j))
    {v : TangentSpace (𝓡 2) (A (ρ j))} {l : ℝ}
    (hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) A (ρ j) 1 = l • v) (hl : ∀ s, 0 < κ j s * l)
    (hψ : ∀ u, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ψ (slopePoint (θ j) (ρ j) u))
    (hloc : ∀ u, ∀ᶠ ρ' in 𝓝 (ρ j),
      ψ (slopePoint (θ j) ρ' u) = ofProd (A ρ', Circle.exp (η * u + c'))) :
    (Figure.image (𝓡∂ 3) ψ (curveFigure
        ((MeridionalLoops.ofSlopes θ ρ σ c κ hθ hρ hσ hκ hκ₁ hκ₀).curve j.succ)
        ((MeridionalLoops.ofSlopes θ ρ σ c κ hθ hρ hσ hκ hκ₁ hκ₀).normal j.succ) 1 X)).1 =
      {z | ∃ t, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
        z = ⟨ofProd (A (ρ j), Circle.exp t),
          (a * (σ j * η)) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
            (fun t => ofProd (A (ρ j), Circle.exp t)) t 1,
          b • mfderiv (𝓡 2) (𝓡∂ 3) (fun x => ofProd (x, Circle.exp t)) (A (ρ j)) v +
            e • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t => ofProd (A (ρ j), Circle.exp t)) t 1, X⟩} := by
  have h0 : 0 < ρ j := by linarith [hρ j]
  have hσ0 : σ j ≠ 0 := by rcases hσ j with h | h <;> rw [h] <;> norm_num
  set D := MeridionalLoops.ofSlopes θ ρ σ c κ hθ hρ hσ hκ hκ₁ hκ₀
  have hcurve : D.curve j.succ =
      fun s => slopePoint (θ j) (ρ j) (2 * Real.pi * (σ j * s + c j)) :=
    funext fun s => meridionalLoop_eq_slopePoint h0 _ _ _ _
  have hper := D.isLoopSystem.periodic j.succ
  set u : ℝ → ℝ := fun s => η * (2 * Real.pi * (σ j * s + c j)) + c' with hu
  have hu' : ∀ s, HasDerivAt u (η * (2 * Real.pi * σ j)) s := fun s => by
    simpa [hu] using (((((hasDerivAt_id s).const_mul (σ j)).add_const (c j)).const_mul
      (2 * Real.pi)).const_mul η).add_const c'
  have hsurj : Function.Surjective u := fun t =>
    ⟨((t - c') / (η * (2 * Real.pi)) - c j) / σ j, by simp only [hu]; field_simp; ring⟩
  have hcirc : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun t => ofProd (A (ρ j), Circle.exp t)) t := fun t =>
    (ofProd.contMDiff.comp (contMDiff_const.prodMk contMDiff_circleExp)).mdifferentiableAt
      (by simp)
  have hfib : ∀ t, MDifferentiableAt (𝓡 2) (𝓡∂ 3)
      (fun x => ofProd (x, Circle.exp t)) (A (ρ j)) := fun t =>
    (ofProd.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hpt : ∀ s, ψ (D.curve j.succ s) = ofProd (A (ρ j), Circle.exp (u s)) := fun s => by
    rw [hcurve]
    exact (hloc _).self_of_nhds
  refine image_curveFigure_periodic ψ hper.1 hper.2 X hsurj
    (fun t => ofProd (A (ρ j), Circle.exp t))
    (fun t => mfderiv (𝓡 2) (𝓡∂ 3) (fun x => ofProd (x, Circle.exp t)) (A (ρ j)) v)
    hpt (fun s => ?_) (fun s => ?_) (mul_ne_zero hσ0 hη)
  · refine ⟨2 * Real.pi, by positivity, ?_⟩
    have hγ : HasDerivAt (D.curve j.succ) (deriv (D.curve j.succ) s) s :=
      ((D.isLoopSystem.strand_contDiff j.succ).differentiable (by simp) s).hasDerivAt
    have hψs : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ψ (D.curve j.succ s) := by
      rw [hcurve]
      exact hψ _
    have h1 := hψs.hasMFDerivAt.comp s (hasMFDerivAt_iff_hasFDerivAt.2 hγ.hasFDerivAt)
    have h2 := (hcirc (u s)).hasMFDerivAt.comp s
      (hasMFDerivAt_iff_hasFDerivAt.2 (hu' s).hasFDerivAt)
    rw [show ψ ∘ D.curve j.succ = (fun t => ofProd (A (ρ j), Circle.exp t)) ∘ u from
      funext hpt] at h1
    have h := congrArg (fun f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => f 1)
      (hasMFDerivAt_unique h1 h2)
    have key : ∀ (L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (N : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (g : ℝ × ℝ × ℝ) (k : ℝ),
        (L.comp (ContinuousLinearMap.toSpanSingleton ℝ g)) 1 =
            (N.comp (ContinuousLinearMap.toSpanSingleton ℝ k)) 1 →
          k = 2 * Real.pi * (σ j * η) → L g = (2 * Real.pi * (σ j * η)) • N 1 := by
      intro L N g k e hk
      rw [← hk, ← map_smul]
      simpa using e
    exact key _ _ _ _ h (by ring)
  · obtain ⟨m, hm, hd⟩ := hasDerivAt_slopePoint h0 (θ j) (2 * Real.pi * (σ j * s + c j))
    refine ⟨κ j s * l / m, div_pos (hl s) hm, 0, ?_⟩
    have hψs : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ψ
        ((fun ρ' => slopePoint (θ j) ρ' (2 * Real.pi * (σ j * s + c j))) (ρ j)) := hψ _
    have h1 := hψs.hasMFDerivAt.comp (ρ j) (hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt)
    have h2 := (hfib (u s)).hasMFDerivAt.comp (ρ j) hA.hasMFDerivAt
    have h3 := h1.congr_of_eventuallyEq (f₁ := (fun x => ofProd (x, Circle.exp (u s))) ∘ A)
      ((hloc _).mono fun ρ' h => h.symm)
    have h := congrArg (fun f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => f 1)
      (hasMFDerivAt_unique h3 h2)
    set P := (1 - Real.sqrt (1 + ρ j ^ 2) * Real.sin (2 * Real.pi * (σ j * s + c j))) •
        roundRadial (θ j) +
      (-(ρ j * Real.cos (2 * Real.pi * (σ j * s + c j)))) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))
    have key : ∀ (L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (N : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (K : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2))
        (T : EuclideanSpace ℝ (Fin 3)),
        (L.comp (ContinuousLinearMap.toSpanSingleton ℝ (m • P))) 1 = (N.comp K) 1 →
          K 1 = l • w → L (κ j s • P) = (κ j s * l / m) • N w + (0 : ℝ) • T := by
      intro L N K w T e hK
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, hK, map_smul] at e
      rw [show κ j s • P = (κ j s / m) • m • P by rw [smul_smul, div_mul_cancel₀ _ hm.ne'],
        map_smul, map_smul, e, zero_smul, add_zero, smul_smul]
      congr 1
      ring
    have hν : D.normal j.succ s = κ j s • P := by
      simp [D, P, MeridionalLoops.normal, MeridionalLoops.ofSlopes, smul_smul, smul_add]
    rw [hν, hcurve]
    exact key _ _ _ _ _ h hv

end Keychain

end CGP

end
