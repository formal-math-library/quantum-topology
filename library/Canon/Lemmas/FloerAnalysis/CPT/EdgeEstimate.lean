/-
Bounds on all derivatives near an edge of the strip, on the scale of the gradient.
-/
import Canon.Lemmas.FloerAnalysis.CPT.ChartReading
import Canon.Lemmas.FloerAnalysis.REG.Bootstrap
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Projection

/-!
# Derivative bounds near an edge

Near a point of a boundary set a solution whose gradient is at most `2 / l` on a half square of
size `δ l` at an edge is, rescaled by `l` and read in the straightening chart, a member of an edge
family with bounded gradient, so that all its derivatives are bounded by powers of `1 / l`.

## Main results

* `FloerAnalysis.norm_iteratedFDerivWithin_strip_le`: bounds for a rescaled map give bounds for
  the map, by powers of the scale.
* `FloerAnalysis.exists_edge_estimate`: the bounds near a point of one boundary set.
-/

open Set Metric
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Bounds on the derivatives of a rescaled map near a point give bounds by powers of the scale
for the map itself, within the strip. -/
theorem norm_iteratedFDerivWithin_strip_le {σ l : ℝ} {c : ℝ × ℝ} (hσ : |σ| = 1) (hl : 0 < l)
    {f : ℝ × ℝ → W} {R U : Set (ℝ × ℝ)} (hR : UniqueDiffOn ℝ R) (hU : IsOpen U)
    (hUR : ∀ ζ ∈ U, scaleMap σ l c ζ ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → ζ ∈ R) {k : ℕ} {C : ℝ}
    (hg : ContDiffOn ℝ ∞ (f ∘ scaleMap σ l c) R) {ζ : ℝ × ℝ} (hζ : ζ ∈ U)
    (hζS : scaleMap σ l c ζ ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hC : ∀ j ≤ k, ‖iteratedFDerivWithin ℝ j (f ∘ scaleMap σ l c) R ζ‖ ≤ C) :
    ‖iteratedFDerivWithin ℝ k f (Icc (0 : ℝ) 1 ×ˢ univ) (scaleMap σ l c ζ)‖ ≤
      k.factorial * C * l⁻¹ ^ k := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ, mul_one]
  set b : ℝ × ℝ := (-(σ * c.1) / l, -c.2 / l) with hb
  have hleft : ∀ ξ, b + scaleLin σ l⁻¹ (scaleMap σ l c ξ) = ξ := fun ξ =>
    scaleMap_inv_scaleMap hσ2 hl.ne'
  have hright : ∀ w, scaleMap σ l c (b + scaleLin σ l⁻¹ w) = w := fun w =>
    scaleMap_scaleMap_inv hσ2 hl.ne'
  set O : Set (ℝ × ℝ) := (fun w => b + scaleLin σ l⁻¹ w) ⁻¹' U with hOdef
  have hO : IsOpen O := hU.preimage (by fun_prop)
  have hwO : scaleMap σ l c ζ ∈ O := by rw [hOdef, mem_preimage, hleft]; exact hζ
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc one_pos) uniqueDiffOn_univ
  have hmaps : MapsTo (fun w => b + scaleLin σ l⁻¹ w)
      ((Icc (0 : ℝ) 1 ×ˢ univ) ∩ O) R :=
    fun w hw => hUR _ hw.2 (by rw [hright]; exact hw.1)
  have heq : EqOn f (fun w => (f ∘ scaleMap σ l c) (b + scaleLin σ l⁻¹ w))
      ((Icc (0 : ℝ) 1 ×ˢ univ) ∩ O) := fun w _ => by simp [hright]
  rw [← iteratedFDerivWithin_inter_open hO hwO,
    iteratedFDerivWithin_congr heq (mem_inter hζS hwO)]
  refine norm_iteratedFDerivWithin_comp_affine_le hg hR (hs.inter hO) _ b hmaps
    (norm_scaleLin_le hσ (inv_pos.2 hl).le) ⟨hζS, hwO⟩ fun j hj => ?_
  rw [hleft]
  exact hC j hj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [FiniteDimensional ℝ E] in
/-- Uniform injectivity of `v ↦ (P v, P (A v))` for a projection `P` along `L` follows from total
reality of `L` and is stable under a small change of `A`. -/
theorem norm_le_of_totallyReal {L : Submodule ℝ E} {P : E →L[ℝ] E}
    (hPker : ∀ v, v - P v ∈ L) {A₀ A : E →L[ℝ] E} {c N : ℝ}
    (hN : ‖A₀‖ ≤ N) (htr : ∀ v ∈ L, ∀ w ∈ L, ‖v‖ ≤ c * ‖A₀ v - w‖)
    (hclose : ‖A - A₀‖ * (|c| * ‖P‖) ≤ 1 / 2) (v : E) :
    ‖v‖ ≤ 2 * (1 + |c| + |c| * ‖P‖ * N) * (‖P v‖ + ‖P (A v)‖) := by
  have hl : ‖v - P v‖ ≤ |c| * ‖P (A₀ (v - P v))‖ := by
    have h := htr _ (hPker v) _ (hPker (A₀ (v - P v)))
    rw [sub_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _))
  have h1 : ‖P (A₀ (v - P v))‖ ≤ ‖P (A v)‖ + ‖P‖ * (‖A - A₀‖ * ‖v‖ + N * ‖P v‖) := by
    have : A₀ (v - P v) = A v - ((A - A₀) v + A₀ (P v)) := by
      simp only [sub_apply, map_sub]
      abel
    rw [this, map_sub]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    refine (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_add_le _ _).trans (add_le_add ((A - A₀).le_opNorm v) ?_)
    exact (A₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
  have h2 : ‖v‖ ≤ ‖v - P v‖ + ‖P v‖ := norm_le_norm_sub_add v (P v)
  have h3 : |c| * (‖P‖ * (‖A - A₀‖ * ‖v‖)) ≤ 1 / 2 * ‖v‖ := by
    rw [show |c| * (‖P‖ * (‖A - A₀‖ * ‖v‖)) = ‖A - A₀‖ * (|c| * ‖P‖) * ‖v‖ by ring]
    exact mul_le_mul_of_nonneg_right hclose (norm_nonneg v)
  have hc0 := abs_nonneg c
  have hP0 := norm_nonneg (P v)
  have hPA0 := norm_nonneg (P (A v))
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have hPn := norm_nonneg P
  have h4 := mul_le_mul_of_nonneg_left h1 hc0
  nlinarith [mul_nonneg hc0 hP0, mul_nonneg (mul_nonneg hc0 hPn) (mul_nonneg hN0 hPA0)]

variable {T₀ T₁ : Set X} {e : X → W} {ι : Type*}
  {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {D : ι → Set (ℝ × ℝ)} {v : ι → ℝ × ℝ → X}

/-- **The estimate near an edge.**  Near a point `x` of a boundary set `T`, straightened by the
chart `φ` to a subspace that is totally real on the line `s = a`: there are `ε`, `δ₁ > 0` such
that, for every `δ ≤ δ₁` and every order `k`, a solution that maps the rescaled half square of
size `δ` at a point of the line within `ε` of `x`, with gradient at most `2 / l` there, has
derivatives of order `k` at most `C / l ^ k` on the inner part of the middle segment. -/
theorem exists_edge_estimate (hT : IsStripTarget (E := E) T₀ T₁ e) (hJ : IsStructureFamily T₀ T₁ J)
    (hv : ∀ i, IsStripSolution T₀ T₁ (J i) (D i) (v i)) {a σ : ℝ}
    (haσ : a = 0 ∧ σ = 1 ∨ a = 1 ∧ σ = -1) {T : Set X}
    (hedge : ∀ i t, ((a, t) : ℝ × ℝ) ∈ D i → v i (a, t) ∈ T) {φ : OpenPartialHomeomorph X E}
    {L : Submodule ℝ E} {x : X} (hx : x ∈ φ.source) (hx0 : φ x = 0)
    (hstr : IsStraightened φ L T)
    (htr : ∀ K ⊆ φ.target, IsCompact K → ∃ c : ℝ, ∀ (i : ι) (t : ℝ), ∀ y ∈ K, y ∈ L →
      ∀ v ∈ L, ∀ w ∈ L, ‖v‖ ≤ c * ‖chartCoeff φ (J i) ((a, t), y) v - w‖) :
    ∃ ε > 0, ∃ δ₁ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₁, ∀ k : ℕ, ∃ C : ℝ, ∀ (i : ι) (l t : ℝ), 0 < l → l ≤ 1 →
      (∀ ζ ∈ closedRect δ δ, scaleMap σ l (a, t) ζ ∈ D i ∧
        dist (e (v i (scaleMap σ l (a, t) ζ))) (e x) < ε) →
      (∀ ζ ∈ openRect δ δ,
        ‖fderivWithin ℝ (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) (scaleMap σ l (a, t) ζ)‖ ≤ 2 / l) →
      ∀ s ∈ Ico 0 (δ / 4),
        ‖iteratedFDerivWithin ℝ k (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ)
          (scaleMap σ l (a, t) (s, 0))‖ ≤ C * l⁻¹ ^ k := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hσ : |σ| = 1 := by rcases haσ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ, mul_one]
  have hscale : ∀ l t ζ, 0 < l → l ≤ 1 → (0 ≤ ζ.1 ∧ ζ.1 ≤ 1) →
      scaleMap σ l (a, t) ζ ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    intro l t ζ hl hl1 hζ
    have : l * ζ.1 ≤ 1 := mul_le_one₀ hl1 hζ.1 hζ.2
    have : 0 ≤ l * ζ.1 := mul_nonneg hl.le hζ.1
    rcases haσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp only [scaleMap] <;> linarith
  have hscale' : ∀ l t ζ, 0 < l → l ≤ 1 → (0 < ζ.1 ∧ ζ.1 < 1) →
      scaleMap σ l (a, t) ζ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    intro l t ζ hl hl1 hζ
    have : l * ζ.1 < 1 :=
      (mul_le_of_le_one_left hζ.1.le hl1).trans_lt hζ.2
    have : 0 < l * ζ.1 := mul_pos hl hζ.1
    rcases haσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp only [scaleMap] <;> linarith
  have hφ := hstr.1
  -- a closed ball in the chart, with bounded coefficients
  obtain ⟨r₀, hr₀, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (hx0 ▸ φ.map_source hx))
  set K := closedBall (0 : E) r₀ with hK
  have hKc : IsCompact K := isCompact_closedBall 0 r₀
  have hKu : UniqueDiffOn ℝ K := uniqueDiffOn_convex (convex_closedBall 0 r₀)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self hr₀)⟩
  set S₁ : Set ((ℝ × ℝ) × E) := (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ K with hS₁
  have hSu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc one_pos) uniqueDiffOn_univ
  have hS₁u : UniqueDiffOn ℝ S₁ := UniqueDiffOn.prod hSu hKu
  have hbd := hJ.bounded φ hφ 0 r₀ hr₀ hball
  obtain ⟨N, hN0, hN⟩ := hbd.exists_norm_le
  obtain ⟨C₁, hC₁0, hC₁⟩ := hbd.exists_lipschitz hS₁u
    (((convex_Icc _ _).prod convex_univ).prod (convex_closedBall 0 r₀))
  obtain ⟨c, hc⟩ := htr K hball hKc
  obtain ⟨M, hM⟩ := Submodule.exists_isCompl L
  set P : E →L[ℝ] E := LinearMap.toContinuousLinearMap (M.projection L hM.symm) with hPdef
  have hPker : ∀ w, w - P w ∈ L := fun w => by
    simp only [hPdef, LinearMap.coe_toContinuousLinearMap']
    have h := Submodule.projection_add_projection_eq_self hM.symm w
    have : w - M.projection L hM.symm w = L.projection M hM w :=
      sub_eq_iff_eq_add'.2 h.symm
    rw [this]
    exact Submodule.projection_apply_mem hM w
  have hPL : ∀ w ∈ L, P w = 0 := fun w hw => by
    simp only [hPdef, LinearMap.coe_toContinuousLinearMap']
    exact Submodule.projection_apply_right hM.symm ⟨w, hw⟩
  -- the radius
  set r := min r₀ (1 / (4 * (C₁ * (|c| * ‖P‖)) + 1)) with hr
  have hrpos : 0 < r := lt_min hr₀ (by positivity)
  have hrK : ball (0 : E) r ⊆ K := ball_subset_closedBall.trans
    (closedBall_subset_closedBall (min_le_left _ _))
  obtain ⟨cE, hcE0, hcE⟩ := exists_norm_le_fderiv_embedding hφ hT.contMDiff hT.injective_mfderiv
    hKc hball
  obtain ⟨ε, hε, hεU⟩ := exists_dist_embedding_lt hT.isClosedEmbedding.isInducing hx hrpos
  rw [hx0] at hεU
  refine ⟨ε, hε, min r 1, lt_min hrpos one_pos, fun δ hδ k => ?_⟩
  obtain ⟨hδ0, hδle⟩ := hδ
  have hδr : δ ≤ r := hδle.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδle.trans (min_le_right _ _)
  -- the family of all rescaled solutions
  set good : ι × ℝ × ℝ → Prop := fun p => 0 < p.2.1 ∧ p.2.1 ≤ 1 ∧
    (∀ ζ ∈ closedRect δ δ, scaleMap σ p.2.1 (a, p.2.2) ζ ∈ D p.1 ∧
      dist (e (v p.1 (scaleMap σ p.2.1 (a, p.2.2) ζ))) (e x) < ε) ∧
    ∀ ζ ∈ openRect δ δ, ‖fderivWithin ℝ (e ∘ v p.1) (Icc (0 : ℝ) 1 ×ˢ univ)
      (scaleMap σ p.2.1 (a, p.2.2) ζ)‖ ≤ 2 / p.2.1
  set u : {p // good p} → ℝ × ℝ → E := fun p =>
    (φ ∘ v p.1.1) ∘ scaleMap σ p.1.2.1 (a, p.1.2.2) with hu
  set A : {p // good p} → (ℝ × ℝ) × E → E →L[ℝ] E := fun p q =>
    σ • chartCoeff φ (J p.1.1) (((a, p.1.2.2), (0 : E)) +
      ((scaleLin σ p.1.2.1).prodMap (ContinuousLinearMap.id ℝ E)) q) with hA
  have hinS : ∀ (p : {p // good p}) ζ, ζ ∈ closedRect δ δ →
      scaleMap σ p.1.2.1 (a, p.1.2.2) ζ ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun p ζ hζ =>
    hscale _ _ _ p.2.1 p.2.2.1 ⟨hζ.1.1, hζ.1.2.trans hδ1⟩
  have harg : ∀ (p : {p // good p}) (q : (ℝ × ℝ) × E),
      ((a, p.1.2.2), (0 : E)) + ((scaleLin σ p.1.2.1).prodMap (ContinuousLinearMap.id ℝ E)) q =
        (scaleMap σ p.1.2.1 (a, p.1.2.2) q.1, q.2) := fun p q => by
    ext <;> simp [scaleMap_eq]
  have hAeq : ∀ p q, A p q =
      σ • chartCoeff φ (J p.1.1) (scaleMap σ p.1.2.1 (a, p.1.2.2) q.1, q.2) := fun p q => by
    simp only [A, harg]
  have huval : ∀ (p : {p // good p}) ζ, ζ ∈ closedRect δ δ →
      v p.1.1 (scaleMap σ p.1.2.1 (a, p.1.2.2) ζ) ∈ φ.source ∧ u p ζ ∈ ball (0 : E) r :=
    fun p ζ hζ => hεU _ (p.2.2.2.1 ζ hζ).2
  have hsm : ∀ p : {p // good p}, ContDiffOn ℝ ∞ (u p) (closedRect δ δ) := fun p =>
    (hv p.1.1).scaled_contDiffOn hφ (fun ζ hζ => ⟨(p.2.2.2.1 ζ hζ).1, hinS p ζ hζ⟩)
      fun ζ hζ => (huval p ζ hζ).1
  have hclose : ∀ (p : {p // good p}), ∀ q ∈ closedRect δ δ ×ˢ ball (0 : E) r,
      ‖chartCoeff φ (J p.1.1) (scaleMap σ p.1.2.1 (a, p.1.2.2) q.1, q.2) -
        chartCoeff φ (J p.1.1) ((a, p.1.2.2), 0)‖ * (|c| * ‖P‖) ≤ 1 / 2 := by
    intro p q hq
    have h0S : ((a, p.1.2.2), (0 : E)) ∈ S₁ := by
      refine ⟨⟨?_, trivial⟩, mem_closedBall_self hr₀.le⟩
      rcases haσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
    have h1 := hC₁ p.1.1 (scaleMap σ p.1.2.1 (a, p.1.2.2) q.1, q.2) ⟨hinS p _ hq.1, hrK hq.2⟩ _ h0S
    have h2 : ‖(scaleMap σ p.1.2.1 (a, p.1.2.2) q.1, q.2) - ((a, p.1.2.2), (0 : E))‖ ≤ r := by
      rw [Prod.mk_sub_mk, sub_zero, Prod.norm_def, max_le_iff]
      refine ⟨?_, (mem_ball_zero_iff.1 hq.2).le⟩
      simp only [scaleMap_eq, add_sub_cancel_left]
      refine ((scaleLin σ p.1.2.1).le_opNorm _).trans ?_
      refine le_trans (mul_le_mul ((norm_scaleLin_le hσ p.2.1.le).trans p.2.2.1) le_rfl
        (norm_nonneg _) zero_le_one) ?_
      rw [one_mul, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hq.1.1.1, abs_le]
      exact ⟨hq.1.1.2.trans hδr, by linarith [hq.1.2.1], hq.1.2.2.trans hδr⟩
    refine (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hC₁0))
      (by positivity)).trans ?_
    have h3 : r ≤ 1 / (4 * (C₁ * (|c| * ‖P‖)) + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith
  have hfam : IsEdgeFamily P (ball (0 : E) r) δ δ A (fun _ _ => (0 : E)) u := by
    refine
      { pos_left := hδ0
        pos_right := hδ0
        isOpen_range := isOpen_ball
        convex_range := convex_ball 0 r
        isBounded_range := isBounded_ball
        coeff := ?_
        inhom := HasUniformDerivBounds.of_const (C := 0) fun _ => by simp
        sq_apply := ?_
        injective_bound := ⟨2 * (1 + |c| + |c| * ‖P‖ * N), ?_⟩
        continuousOn := fun p => (hsm p).continuousOn
        mapsTo := fun p ζ hζ => (huval p ζ hζ).2
        contDiffOn := fun p => (hsm p).mono openRect_subset_closedRect
        equation := ?_
        boundary := ?_ }
    · have hu' : UniqueDiffOn ℝ (closedRect δ δ ×ˢ ball (0 : E) r) :=
        uniqueDiffOn_closedRect_prod hδ0 hδ0 isOpen_ball
      refine ((hbd.comp_index fun p : {p // good p} => p.1.1).comp_affine hS₁u hu'
        (fun p => (scaleLin σ p.1.2.1).prodMap (ContinuousLinearMap.id ℝ E))
        (fun p => ((a, p.1.2.2), (0 : E))) (R := 1) (fun p => ?_) fun p q hq => ?_).clm_comp
          (σ • ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hu'
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
        simp only [ContinuousLinearMap.coe_prodMap', ContinuousLinearMap.coe_id', one_mul, Prod.norm_def q, Prod.norm_def (_, _)]
        refine max_le_max ?_ le_rfl
        exact ((scaleLin σ p.1.2.1).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) ((norm_scaleLin_le hσ p.2.1.le).trans p.2.2.1))
      · simp only [harg]
        exact ⟨hinS p _ hq.1, hrK hq.2⟩
    · intro p q hq w
      rw [hAeq]
      simp only [smul_apply, map_smul, smul_smul, hσ2, one_smul]
      exact chartCoeff_sq hφ (hball (hrK hq.2))
        (fun w' => hJ.sq_apply p.1.1 _ (hinS p _ hq.1) _ w') w
    · intro p q hq w
      rw [hAeq]
      simp only [smul_apply, map_smul, norm_smul, Real.norm_eq_abs, hσ, one_mul]
      exact norm_le_of_totallyReal hPker (hN p.1.1 _ ⟨⟨by
        rcases haσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp, trivial⟩, mem_closedBall_self hr₀.le⟩)
        (fun y hy z hz => hc p.1.1 p.1.2.2 0 (mem_closedBall_self hr₀.le) L.zero_mem y hy z hz)
        (hclose p q hq) w
    · intro p ζ hζ
      have hζc := openRect_subset_closedRect hζ
      show fderiv ℝ (u p) ζ (1, 0) + A p (ζ, u p ζ) (fderiv ℝ (u p) ζ (0, 1)) = 0
      rw [hAeq]
      exact (hv p.1.1).scaled_equation hφ ⟨(p.2.2.2.1 ζ hζc).1,
        hscale' _ _ _ p.2.1 p.2.2.1 ⟨hζ.1.1, hζ.1.2.trans_le hδ1⟩⟩ (huval p ζ hζc).1
    · intro p t ht
      have hmem : ((0 : ℝ), t) ∈ closedRect δ δ := ⟨⟨le_rfl, hδ0.le⟩, ht⟩
      refine hPL _ ((hstr.2 _ (huval p _ hmem).1).1 ?_)
      have h := hedge p.1.1 (p.1.2.2 + p.1.2.1 * t)
      simp only [scaleMap, mul_zero, add_zero] at *
      exact h (by simpa [scaleMap] using (p.2.2.2.1 _ hmem).1)
  have hgrad : ∀ p, ∀ ζ ∈ openRect δ δ, ‖fderiv ℝ (u p) ζ‖ ≤ cE * 2 := fun p ζ hζ =>
    (hv p.1.1).scaled_gradient_le hφ hT.contMDiff hcE0 hσ p.2.1
      ⟨(p.2.2.2.1 ζ (openRect_subset_closedRect hζ)).1,
        hscale' _ _ _ p.2.1 p.2.2.1 ⟨hζ.1.1, hζ.1.2.trans_le hδ1⟩⟩
      (huval p ζ (openRect_subset_closedRect hζ)).1
      (hcE _ (hrK (huval p ζ (openRect_subset_closedRect hζ)).2)) (p.2.2.2.2 ζ hζ)
  -- bootstrap and back
  have hub : HasUniformDerivBounds ⊤ u (closedRect (δ / 2) (δ / 2)) :=
    hfam.hasUniformDerivBounds hgrad (half_pos hδ0) (half_lt_self hδ0) (half_pos hδ0) (half_lt_self hδ0)
  have hsmall : closedRect (δ / 2) (δ / 2) ⊆ closedRect δ δ :=
    closedRect_mono (half_le_self hδ0.le) (half_le_self hδ0.le)
  have hfb : HasUniformDerivBounds ⊤
      (fun p : {p // good p} => (e ∘ v p.1.1) ∘ scaleMap σ p.1.2.1 (a, p.1.2.2))
      (closedRect (δ / 2) (δ / 2)) := by
    refine ((HasUniformDerivBounds.of_contDiffOn_isCompact (ι := {p // good p})
      (contDiffOn_comp_symm hφ hT.contMDiff) φ.open_target.uniqueDiffOn hKc hball subset_rfl
      hKu).comp hub hKu (uniqueDiffOn_closedRect (half_pos hδ0) (half_pos hδ0))
      fun p ξ hξ => hrK (huval p ξ (hsmall hξ)).2).congr fun p ξ hξ => ?_
    simp only [Function.comp_apply, u]
    exact (congrArg e (φ.left_inv (huval p ξ (hsmall hξ)).1)).symm
  obtain ⟨C, -, hC⟩ := hfb.exists_forall_le k le_top
  refine ⟨k.factorial * C, fun i l t hl hl1 hin hgr s hs => ?_⟩
  have hp : good (i, l, t) := ⟨hl, hl1, hin, hgr⟩
  refine norm_iteratedFDerivWithin_strip_le (U := Iio (δ / 2) ×ˢ Ioo (-(δ / 2)) (δ / 2)) hσ hl
    (uniqueDiffOn_closedRect (half_pos hδ0) (half_pos hδ0)) (isOpen_Iio.prod isOpen_Ioo)
    (fun ξ hξ hξS => ?_) (hfb.1 ⟨_, hp⟩) ⟨show s < δ / 2 by linarith [hs.2], neg_lt_zero.2 (half_pos hδ0), half_pos hδ0⟩
    (hscale l t _ hl hl1 ⟨hs.1, by linarith [hs.2]⟩)
    fun j hj => hC j hj ⟨_, hp⟩ (s, 0) ⟨⟨hs.1, show s ≤ δ / 2 by linarith [hs.2]⟩, neg_nonpos.2 (half_pos hδ0).le, (half_pos hδ0).le⟩
  refine ⟨⟨?_, hξ.1.le⟩, hξ.2.1.le, hξ.2.2.le⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := hξS
  simp only [scaleMap] at h1 h2
  rcases haσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ l * ξ.1) hl
  · exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ l * ξ.1) hl

end FloerAnalysis
