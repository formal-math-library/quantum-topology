/-
A fold surface that passes through an arc of cusps or of Morse points.
-/
import Canon.Geometry.Manifold.GenericMap.Singularity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Implicit

/-!
# A fold surface that passes through an arc

Near an arc of cusps or of Morse points the other fold surfaces lie on one side of the arc only. If a
single smooth graph passes through the arc, then every smooth graph that lies in the picture has the
tangent plane of this graph.
-/

open Set Filter
open scoped ContDiff Topology

namespace ComplementaryLemmas.CrossedArc

open GenericMap

/-- A component of a map that does not depend on the first coordinate has no derivative in its
direction. -/
theorem fderiv_single_zero {ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} {p : Fin 3 → ℝ}
    {A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ} (hA : HasFDerivAt ψ A p) {i : Fin 3}
    (h : ∀ y y' : Fin 3 → ℝ, y 1 = y' 1 → y 2 = y' 2 → ψ y i = ψ y' i) :
    A (Pi.single 0 1) i = 0 := by
  have hc : HasDerivAt (fun t : ℝ => p + t • (Pi.single 0 1 : Fin 3 → ℝ)) (Pi.single 0 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Fin 3 → ℝ) |>.const_add p
  have h1 := hasDerivAt_pi.1 ((show HasFDerivAt ψ A (p + (0 : ℝ) • (Pi.single 0 1 : Fin 3 → ℝ)) by
    simpa using hA).comp_hasDerivAt 0 hc) i
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (ψ p i)).congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun t => h _ _ (by simp) (by simp)

/-- The picture `S` is near `p`, in coordinates `ψ` compatible with the projections, contained in the
union of a set `G` on one side of the plane `y₁ = 0` and a graph `y₀ = γ(y₁, y₂)`. Then two smooth
graphs in `S` through `p` have the same derivative there. -/
theorem fderiv_eq {S G : Set (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {ψ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hψ : IsFlagChartAt ψ p) (h0 : ψ p = 0) {γ : ℝ × ℝ → ℝ} (hγ : DifferentiableAt ℝ γ 0) {σ : ℝ}
    (hσ : σ ≠ 0) (hG : ∀ y ∈ G, 0 ≤ σ * y 1)
    (hS : ∀ᶠ q in 𝓝 p, q ∈ S → ψ q ∈ G ∨ ψ q 0 = γ (ψ q 1, ψ q 2)) {g g' : ℝ × ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (p 1, p 2)) (hp : g (p 1, p 2) = p 0)
    (hgS : ∀ᶠ u in 𝓝 (p 1, p 2), ![g u, u.1, u.2] ∈ S)
    (hg' : DifferentiableAt ℝ g' (p 1, p 2)) (hp' : g' (p 1, p 2) = p 0)
    (hgS' : ∀ᶠ u in 𝓝 (p 1, p 2), ![g' u, u.1, u.2] ∈ S) :
    fderiv ℝ g (p 1, p 2) = fderiv ℝ g' (p 1, p 2) := by
  obtain ⟨A, he⟩ : ∃ A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ, HasFDerivAt ψ A p :=
    ⟨_, hψ.hasFDerivAt.choose_spec⟩
  have hpos (i : Fin 3) : 0 < A (Pi.single i 1) i := he.fderiv ▸ hψ.pos i
  have hA1 : A (Pi.single 0 1) 1 = 0 := fderiv_single_zero he hψ.comp_one
  have hA2 : A (Pi.single 0 1) 2 = 0 := fderiv_single_zero he fun y y' _ h => hψ.comp_two y y' h
  -- the derivative of `ψ` along a graph, in a direction that leaves `G`
  have key {g : ℝ × ℝ → ℝ} (hg : DifferentiableAt ℝ g (p 1, p 2)) (hp : g (p 1, p 2) = p 0)
      (hgS : ∀ᶠ u in 𝓝 (p 1, p 2), ![g u, u.1, u.2] ∈ S) (d : ℝ × ℝ)
      (hd : σ * A ![fderiv ℝ g (p 1, p 2) d, d.1, d.2] 1 < 0) :
      A ![fderiv ℝ g (p 1, p 2) d, d.1, d.2] 0 = fderiv ℝ γ 0
        (A ![fderiv ℝ g (p 1, p 2) d, d.1, d.2] 1, A ![fderiv ℝ g (p 1, p 2) d, d.1, d.2] 2) := by
    have hl : HasDerivAt (fun t : ℝ => (p 1, p 2) + t • d) d 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const d |>.const_add (p 1, p 2)
    let c : ℝ → Fin 3 → ℝ := fun t => ![g ((p 1, p 2) + t • d), ((p 1, p 2) + t • d).1,
      ((p 1, p 2) + t • d).2]
    have hc : HasDerivAt c ![fderiv ℝ g (p 1, p 2) d, d.1, d.2] 0 := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact (show HasFDerivAt g _ ((p 1, p 2) + (0 : ℝ) • d) by
          simpa using hg.hasFDerivAt).comp_hasDerivAt 0 hl
      · exact hl.fst
      · exact hl.snd
    have hc0 : c 0 = p := by
      ext i
      fin_cases i <;> simp [c, hp]
    have hψc : HasDerivAt (ψ ∘ c) (A ![fderiv ℝ g (p 1, p 2) d, d.1, d.2]) 0 :=
      (hc0.symm ▸ he : HasFDerivAt ψ A (c 0)).comp_hasDerivAt 0 hc
    have hi := hasDerivAt_pi.1 hψc
    have hz (i : Fin 3) : ψ (c 0) i = 0 := by rw [hc0, h0]; rfl
    have h2 : HasDerivAt (fun t => γ (ψ (c t) 1, ψ (c t) 2)) (fderiv ℝ γ 0
        (A ![fderiv ℝ g (p 1, p 2) d, d.1, d.2] 1, A ![fderiv ℝ g (p 1, p 2) d, d.1, d.2] 2)) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (f := fun t => (ψ (c t) 1, ψ (c t) 2)) 0 ?_
        ((hi 1).prodMk (hi 2))
      rw [hz, hz]
      exact hγ.hasFDerivAt
    have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), σ * ψ (c t) 1 < 0 := by
      have h3 := ((hi 1).const_mul σ).tendsto_slope_zero_right
      filter_upwards [h3.eventually (gt_mem_nhds hd), self_mem_nhdsWithin] with t h4 (h5 : 0 < t)
      have h4 : t⁻¹ * (σ * ψ (c (0 + t)) 1 - σ * ψ (c 0) 1) < 0 := h4
      rw [hz, mul_zero, sub_zero, zero_add] at h4
      exact neg_of_mul_neg_right h4 (inv_pos.2 h5).le
    have hlim : Tendsto (fun t : ℝ => (p 1, p 2) + t • d) (𝓝 0) (𝓝 (p 1, p 2)) := by
      simpa using hl.continuousAt.tendsto
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ (c t) 0 = γ (ψ (c t) 1, ψ (c t) 2) := by
      have h4 : Tendsto c (𝓝 0) (𝓝 p) := hc0 ▸ hc.continuousAt.tendsto
      filter_upwards [hneg, nhdsWithin_le_nhds (h4.eventually hS),
        nhdsWithin_le_nhds (hlim.eventually hgS)] with t h5 h6 h7
      exact (h6 h7).resolve_left fun h8 => (hG _ h8).not_gt h5
    have h00 : ψ (c 0) 0 = γ (ψ (c 0) 1, ψ (c 0) 2) :=
      tendsto_nhds_unique ((hi 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((h2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h => h.symm))
    exact (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ (hi 0).hasDerivWithinAt
      (h2.hasDerivWithinAt.congr_of_eventuallyEq hev h00)
  have hdiff (a b : ℝ) (d : ℝ × ℝ) :
      A ![a, d.1, d.2] = (a - b) • A (Pi.single 0 1) + A ![b, d.1, d.2] := by
    rw [← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  have heq (d : ℝ × ℝ) (hd : σ * A ![fderiv ℝ g (p 1, p 2) d, d.1, d.2] 1 < 0) :
      fderiv ℝ g (p 1, p 2) d = fderiv ℝ g' (p 1, p 2) d := by
    have e (i : Fin 3) := congrFun (hdiff (fderiv ℝ g (p 1, p 2) d) (fderiv ℝ g' (p 1, p 2) d) d) i
    have e1 := e 1
    have e2 := e 2
    have e0 := e 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA1, hA2, mul_zero, zero_add] at e0 e1 e2
    rw [key hg hp hgS d hd, key hg' hp' hgS' d (e1 ▸ hd), e1, e2] at e0
    have h := (mul_eq_zero.1 (left_eq_add.1 (e0.trans (add_comm _ _)))).resolve_right (hpos 0).ne'
    exact sub_eq_zero.1 h
  -- a direction that leaves `G`, and all directions near it
  have hA11 (a : ℝ) (d : ℝ × ℝ) : A ![a, d.1, d.2] 1 =
      d.1 * A (Pi.single 1 1) 1 + d.2 * A (Pi.single 2 1) 1 := by
    have h : (![a, d.1, d.2] : Fin 3 → ℝ) =
        a • Pi.single 0 1 + d.1 • Pi.single 1 1 + d.2 • Pi.single 2 1 := by
      ext i
      fin_cases i <;> simp
    rw [h]
    simp [hA1]
  have ha : 0 < σ ^ 2 * A (Pi.single 1 1) 1 := mul_pos (by positivity) (hpos 1)
  refine ContinuousLinearMap.ext fun d => ?_
  have h1 := heq (-σ, 0) (by rw [hA11]; linarith)
  set r := σ * (d.1 * A (Pi.single 1 1) 1 + d.2 * A (Pi.single 2 1) 1)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, r < s * (σ ^ 2 * A (Pi.single 1 1) 1) :=
    ⟨(r + 1) / (σ ^ 2 * A (Pi.single 1 1) 1), by rw [div_mul_cancel₀ _ ha.ne']; linarith⟩
  have h2 := heq (d + s • (-σ, 0)) (by
    rw [hA11]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linarith)
  rwa [map_add, map_add, map_smul, map_smul, h1, add_left_inj] at h2

/-- Over each point near `(p₁, p₂)` there is a point near `p` of a graph through `p` that is given in
coordinates compatible with the projections. -/
theorem eventually_exists_mem_graph {p : Fin 3 → ℝ} {ψ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hψ : IsFlagChartAt ψ p) (h0 : ψ p = 0) {γ : ℝ × ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hγ0 : γ 0 = 0)
    {U : Set (Fin 3 → ℝ)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ u in 𝓝 (p 1, p 2), ∃ y ∈ U, ψ y 0 = γ (ψ y 1, ψ y 2) ∧ y 1 = u.1 ∧ y 2 = u.2 := by
  obtain ⟨V, hV, hc⟩ := hψ.contDiffOn
  have hs : HasStrictFDerivAt ψ (fderiv ℝ ψ p) p := (hc.contDiffAt hV).hasStrictFDerivAt (by simp)
  set A := fderiv ℝ ψ p
  have hA1 : A (Pi.single 0 1) 1 = 0 := fderiv_single_zero hs.hasFDerivAt hψ.comp_one
  have hA2 : A (Pi.single 0 1) 2 = 0 :=
    fderiv_single_zero hs.hasFDerivAt fun y y' _ h => hψ.comp_two y y' h
  have hi := hasStrictFDerivAt_pi'.1 hs
  have hγ' : HasStrictFDerivAt γ (fderiv ℝ γ 0) (ψ p 1, ψ p 2) := by
    rw [h0]
    exact hγ.contDiffAt.hasStrictFDerivAt (by simp)
  have hΘ : HasStrictFDerivAt (fun y => (ψ y 0 - γ (ψ y 1, ψ y 2), (y 1, y 2))) _ p :=
    ((hi 0).sub (hγ'.comp p ((hi 1).prodMk (hi 2)))).prodMk
      ((hasStrictFDerivAt_apply 1 p).prodMk (hasStrictFDerivAt_apply 2 p))
  have hm := hΘ.map_nhds_eq_of_surj ?_
  · have h1 := hm ▸ image_mem_map hU
    have h2 : Tendsto (fun u : ℝ × ℝ => ((0 : ℝ), u)) (𝓝 (p 1, p 2))
        (𝓝 (ψ p 0 - γ (ψ p 1, ψ p 2), (p 1, p 2))) := by
      rw [h0, show ((0 : Fin 3 → ℝ) 0 - γ ((0 : Fin 3 → ℝ) 1, (0 : Fin 3 → ℝ) 2)) = 0 by
        rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, zero_sub, neg_eq_zero]; exact hγ0]
      exact Continuous.tendsto (by fun_prop) _
    filter_upwards [h2 h1] with u ⟨y, hy, he⟩
    simp only [Prod.mk.injEq] at he
    exact ⟨y, hy, sub_eq_zero.1 he.1, congrArg Prod.fst he.2, congrArg Prod.snd he.2⟩
  · rw [LinearMap.range_eq_top]
    rintro ⟨a, b, c⟩
    have hp0 : 0 < A (Pi.single 0 1) 0 := hψ.pos 0
    have h3 (s : ℝ) : A ![s, b, c] = s • A (Pi.single 0 1) + A ![0, b, c] := by
      rw [← map_smul, ← map_add]
      congr 1
      ext i
      fin_cases i <;> simp
    set r := (a + fderiv ℝ γ 0 (A ![0, b, c] 1, A ![0, b, c] 2) - A ![0, b, c] 0) /
      A (Pi.single 0 1) 0 with hr
    refine ⟨![r, b, c], ?_⟩
    have h4 : A ![r, b, c] 0 = r * A (Pi.single 0 1) 0 + A ![0, b, c] 0 := by
      rw [h3 r]; simp
    have h5 : A ![r, b, c] 1 = A ![0, b, c] 1 := by rw [h3 r]; simp [hA1]
    have h6 : A ![r, b, c] 2 = A ![0, b, c] 2 := by rw [h3 r]; simp [hA2]
    have h7 : A ![r, b, c] 0 - fderiv ℝ γ 0 (A ![r, b, c] 1, A ![r, b, c] 2) = a := by
      rw [h4, h5, h6, hr, div_mul_cancel₀ _ hp0.ne']
      ring
    exact Prod.ext h7 rfl

end ComplementaryLemmas.CrossedArc
