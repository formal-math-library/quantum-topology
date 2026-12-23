/-
A ball with one suture has a flow without zeros.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Bridge.Proofs.Sutured.SphereCurve
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.LevelShift
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Extension
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.GermExtension
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelCircles

/-!
# The isolated flow of a ball with one suture

A taut piece of the three-sphere whose edge is a sphere is the closed unit ball of a chart onto
space, and if its suture is connected the chart may be chosen so that the suture is the equator
and `R₊` the upper cap.  There the field `e₃ + (μ s - z) y`, at the point `y` of height `z`, makes
`z` increase, leaves the ball where `s` is positive and has no zeros, so the empty state is
isolated: a domain is constant on the open ball and zero next to the suture.

## Main results

* `Canon.Sutured.Piece.hasIsolatedFlow_of_ball`
-/

noncomputable section

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The upward vector. -/
private abbrev up : E3 := EuclideanSpace.single 2 1

private theorem inner_up (y : E3) : ⟪y, up⟫ = y 2 := by
  simp [up, EuclideanSpace.inner_single_right]

/-- The great circle through `u` with velocity `v`, for `v` orthogonal to `u`. -/
private def greatMove (u v : E3) (t : ℝ) : E3 := ‖u + t • v‖⁻¹ • (u + t • v)

section GreatMove

variable {u v : E3} (hu : ‖u‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu huv

private theorem one_le_norm_add_smul (t : ℝ) : 1 ≤ ‖u + t • v‖ := by
  have h := norm_add_sq_real u (t • v)
  rw [inner_smul_right, huv, hu] at h
  nlinarith [norm_nonneg (u + t • v), sq_nonneg ‖t • v‖]

private theorem norm_greatMove (t : ℝ) : ‖greatMove u v t‖ = 1 := by
  have h := one_le_norm_add_smul hu huv t
  rw [greatMove, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]

private theorem hasDerivAt_greatMove : HasDerivAt (greatMove u v) v 0 := by
  have hl : HasDerivAt (fun t : ℝ => u + t • v) v 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u).congr_deriv (one_smul ℝ v)
  have hn : HasDerivAt (fun t : ℝ => ‖u + t • v‖) 0 0 := by
    refine ((hl.norm_sq.sqrt (by simp [hu])).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t => (Real.sqrt_sq (norm_nonneg _)).symm)
    simp [huv]
  have h0 : ‖u + (0 : ℝ) • v‖ ≠ 0 := by simp [hu]
  refine ((hn.inv h0).smul hl).congr_deriv ?_
  simp [hu]

/-- A function with the value zero at `u` which is nonnegative ahead on the great circle has a
nonnegative derivative along `v`. -/
private theorem fderiv_tangent_nonneg {S : E3 → ℝ} (hS : DifferentiableAt ℝ S u) (h0 : S u = 0)
    (hpos : ∀ t : ℝ, 0 < t → 0 ≤ S (greatMove u v t)) : 0 ≤ fderiv ℝ S u v := by
  have hc : greatMove u v 0 = u := by simp [greatMove, hu]
  have hS' : HasFDerivAt S (fderiv ℝ S u) (greatMove u v 0) := by rw [hc]; exact hS.hasFDerivAt
  have hd := hS'.comp_hasDerivAt 0 (hasDerivAt_greatMove hu huv)
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [zero_add, comp_apply, comp_apply, hc, h0, sub_zero]
  exact smul_nonneg (inv_nonneg.2 (le_of_lt ht)) (hpos t ht)

/-- A function with the value zero at `u` and of one sign on the great circle through `u` has no
derivative along it. -/
private theorem fderiv_tangent_eq_zero {S : E3 → ℝ} (hS : DifferentiableAt ℝ S u) (h0 : S u = 0)
    (hpos : ∀ t : ℝ, 0 ≤ S (greatMove u v t)) : fderiv ℝ S u v = 0 := by
  have h1 := fderiv_tangent_nonneg hu huv hS h0 fun t _ => hpos t
  have h2 := fderiv_tangent_nonneg hu (by rw [inner_neg_right, huv, neg_zero] : ⟪u, -v⟫ = 0) hS h0
    fun t _ => by
      have h := hpos (-t)
      simp only [greatMove, neg_smul] at h
      simpa only [greatMove, smul_neg] using h
  rw [map_neg] at h2
  linarith

end GreatMove

/-- At the edge of a function whose side is the ball, the derivative is radial and points
inwards. -/
private theorem fderiv_radial {g : E3 → ℝ} (hg : Differentiable ℝ g)
    (hg1 : ∀ y, 0 ≤ g y ↔ ‖y‖ ≤ 1) (hg0 : ∀ y, g y = 0 ↔ ‖y‖ = 1)
    (hreg : ∀ y, g y = 0 → fderiv ℝ g y ≠ 0) {u : E3} (hu : ‖u‖ = 1) :
    (∀ v, fderiv ℝ g u v = ⟪u, v⟫ * fderiv ℝ g u u) ∧ fderiv ℝ g u u < 0 := by
  set D := fderiv ℝ g u
  have htan : ∀ v, ⟪u, v⟫ = 0 → D v = 0 := fun v hv =>
    fderiv_tangent_eq_zero hu hv (hg u) ((hg0 u).2 hu)
      fun t => ((hg0 _).2 (norm_greatMove hu hv t)).ge
  have hlin : ∀ v, D v = ⟪u, v⟫ * D u := fun v => by
    have h := htan (v - ⟪u, v⟫ • u) (by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
      ring)
    rwa [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h
  refine ⟨hlin, lt_of_le_of_ne ?_ fun h => hreg u ((hg0 u).2 hu)
    (ContinuousLinearMap.ext fun v => by rw [show fderiv ℝ g u v = D v from rfl, hlin, h]; simp)⟩
  have hd : HasDerivAt (fun t : ℝ => g (u + t • -u)) (D (-u)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => u + t • -u) (-u) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (-u)).const_add u).congr_deriv (one_smul ℝ _)
    have hD : HasFDerivAt g D (u + (0 : ℝ) • -u) := by
      rw [zero_smul, add_zero]
      exact (hg u).hasFDerivAt
    exact hD.comp_hasDerivAt 0 hl
  have h := ge_of_tendsto (b := (0 : ℝ)) hd.tendsto_slope_zero_right (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    simp only [zero_add, zero_smul, add_zero, (hg0 u).2 hu, sub_zero]
    refine smul_nonneg (inv_nonneg.2 ht.1.le) ((hg1 _).2 ?_)
    rw [show u + t • -u = (1 - t) • u by rw [sub_smul, one_smul, smul_neg, sub_eq_add_neg],
      norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith [ht.2])]
    linarith [ht.1])
  rw [map_neg] at h
  linarith

/-- Where the edge and the sign cross, some tangent vector of the sphere changes the sign. -/
private theorem exists_tangent_ne_zero {g S : E3 → ℝ} {u : E3} (hu : ‖u‖ = 1)
    (hD : ∀ v, fderiv ℝ g u v = ⟪u, v⟫ * fderiv ℝ g u u)
    (hsurj : Surjective fun v => (fderiv ℝ g u v, fderiv ℝ S u v)) :
    ∃ v, ⟪u, v⟫ = 0 ∧ fderiv ℝ S u v ≠ 0 := by
  by_contra! h
  have hlin : ∀ v, fderiv ℝ S u v = ⟪u, v⟫ * fderiv ℝ S u u := fun v => by
    have h' := h (v - ⟪u, v⟫ • u) (by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
      ring)
    rwa [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h'
  obtain ⟨a, ha⟩ := hsurj (1, 0)
  obtain ⟨b, hb⟩ := hsurj (0, 1)
  simp only [Prod.mk.injEq, hD a, hlin a, hD b, hlin b] at ha hb
  have : fderiv ℝ S u u = 0 := (mul_eq_zero.1 ha.2).resolve_left fun h0 => by simp [h0] at ha
  simp [this] at hb

/-- The caps of the sphere are connected. -/
private theorem isPreconnected_cap {σ : ℝ} :
    IsPreconnected {y : E3 | ‖y‖ = 1 ∧ 0 < σ * y 2} := by
  have hH : IsPreconnected {y : E3 | 0 < σ * y 2} :=
    ((convex_halfSpace_gt (𝕜 := ℝ) (f := fun y : E3 => σ * y 2)
      ⟨fun a b => by simp [mul_add], fun r a => by simp [mul_left_comm]⟩ 0)).isPreconnected
  convert hH.image (fun y => ‖y‖⁻¹ • y) (ContinuousOn.smul (continuous_norm.continuousOn.inv₀
    fun y hy => by
      refine norm_ne_zero_iff.2 fun h => ?_
      simp [h] at hy) continuousOn_id) using 1
  ext y
  refine ⟨fun hy => ⟨y, hy.2, by simp [hy.1]⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.2 fun h => by simp [h] at hw
  refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], ?_⟩
  have : σ * (‖w‖⁻¹ • w : E3) 2 = ‖w‖⁻¹ * (σ * w 2) := by simp; ring
  rw [this]
  exact mul_pos (inv_pos.2 hn) hw

/-- A smooth function on the sphere with regular zeros, all of them on the equator, is positive
on the upper cap or is so after the antipodal map. -/
private theorem exists_cap_sign {S : E3 → ℝ} (hS : Differentiable ℝ S)
    (hzero : ∀ y, ‖y‖ = 1 → S y = 0 → y 2 = 0)
    (htr : ∀ y, ‖y‖ = 1 → S y = 0 → ∃ v, ⟪y, v⟫ = 0 ∧ fderiv ℝ S y v ≠ 0)
    (hne : ∃ y, ‖y‖ = 1 ∧ S y = 0) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      ∀ y, ‖y‖ = 1 → (0 < S y ↔ 0 < τ * y 2) ∧ (S y = 0 ↔ y 2 = 0) := by
  have hcap : ∀ σ : ℝ, σ ≠ 0 → {y : E3 | ‖y‖ = 1 ∧ 0 < σ * y 2} ⊆ {y | 0 < S y} ∨
      {y : E3 | ‖y‖ = 1 ∧ 0 < σ * y 2} ⊆ {y | S y < 0} := fun σ hσ => by
    refine isPreconnected_cap.subset_or_subset (isOpen_lt continuous_const hS.continuous)
      (isOpen_lt hS.continuous continuous_const) (disjoint_left.2 fun y (h : 0 < S y) => h.not_gt)
      fun y hy => ?_
    rcases lt_trichotomy (S y) 0 with h | h | h
    · exact Or.inr h
    · simp [hzero y hy.1 h] at hy
    · exact Or.inl h
  -- a point of the equator is approached from both caps
  have hlim : ∀ {σ : ℝ}, σ * σ = 1 → ∀ {T : Set ℝ}, IsClosed T →
      (∀ y : E3, ‖y‖ = 1 → 0 < σ * y 2 → S y ∈ T) → ∀ {u : E3}, ‖u‖ = 1 → u 2 = 0 → S u ∈ T := by
    intro σ hσ T hT hST u hu hu2
    have huv : ⟪u, σ • up⟫ = 0 := by rw [inner_smul_right, inner_up, hu2, mul_zero]
    have hc : ContinuousAt (fun t => S (greatMove u (σ • up) t)) 0 :=
      hS.continuous.continuousAt.comp (hasDerivAt_greatMove hu huv).continuousAt
    have hc' : Tendsto (fun t => S (greatMove u (σ • up) t)) (𝓝[>] 0) (𝓝 (S u)) := by
      simpa [greatMove, hu] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hT.mem_of_tendsto hc' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine hST _ (norm_greatMove hu huv t) ?_
    have h := one_le_norm_add_smul hu huv t
    have : σ * greatMove u (σ • up) t 2 = ‖u + t • σ • up‖⁻¹ * t := by
      simp [greatMove, up, hu2]
      linear_combination (‖u + t • σ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖⁻¹ * t) * hσ
    rw [this]
    exact mul_pos (inv_pos.2 (by linarith)) ht
  -- both caps of one sign would make the zeros critical
  have hcrit : ∀ η : ℝ, η ≠ 0 →
      ¬ ∀ y : E3, ‖y‖ = 1 → y 2 ≠ 0 → 0 ≤ η * S y := by
    intro η hη hall
    obtain ⟨q, hq, hq0⟩ := hne
    obtain ⟨v, hv, hne'⟩ := htr q hq hq0
    have hall' : ∀ y : E3, ‖y‖ = 1 → 0 ≤ η * S y := fun y hy => by
      rcases eq_or_ne (y 2) 0 with h | h
      · exact hlim (one_mul 1) (isClosed_le continuous_const (continuous_const.mul continuous_id))
          (fun z hz hz2 => hall z hz (fun e => by simp [e] at hz2)) hy h
      · exact hall y hy h
    have h := fderiv_tangent_eq_zero (S := fun y => η * S y) hq hv
      ((hS q).const_mul η) (by simp [hq0]) fun t => hall' _ (norm_greatMove hq hv t)
    rw [fderiv_const_mul (hS q), smul_apply, smul_eq_mul] at h
    exact hne' ((mul_eq_zero.1 h).resolve_left hη)
  have hmain : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
      {y : E3 | ‖y‖ = 1 ∧ 0 < τ * y 2} ⊆ {y | 0 < S y} →
      {y : E3 | ‖y‖ = 1 ∧ 0 < -τ * y 2} ⊆ {y | S y < 0} →
      ∀ y, ‖y‖ = 1 → (0 < S y ↔ 0 < τ * y 2) ∧ (S y = 0 ↔ y 2 = 0) := by
    intro τ hτ hp hm y hy
    have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have heq : y 2 = 0 → S y = 0 := fun h2 => le_antisymm
      (hlim (σ := -τ) (by rw [neg_mul_neg, hτ2]) isClosed_Iic
        (fun z hz hz2 => (le_of_lt (show S z < 0 from hm ⟨hz, hz2⟩) : S z ≤ 0)) hy h2)
      (hlim hτ2 isClosed_Ici
        (fun z hz hz2 => (le_of_lt (show 0 < S z from hp ⟨hz, hz2⟩) : 0 ≤ S z)) hy h2)
    refine ⟨⟨fun h => ?_, fun h => hp ⟨hy, h⟩⟩, hzero y hy, heq⟩
    rcases lt_trichotomy (τ * y 2) 0 with h' | h' | h'
    · have hlt : S y < 0 := hm ⟨hy, by linarith⟩
      linarith
    · rw [heq ((mul_eq_zero.1 h').resolve_left fun h0 => by simp [h0] at hτ2)] at h
      exact absurd h (lt_irrefl 0)
    · exact h'
  rcases hcap 1 one_ne_zero with hp | hp <;> rcases hcap (-1) (by norm_num) with hm | hm
  · refine absurd (fun y hy hy2 => ?_) (hcrit 1 one_ne_zero)
    rcases hy2.lt_or_gt with h | h
    · have : 0 < S y := hm ⟨hy, by linarith⟩
      linarith
    · have : 0 < S y := hp ⟨hy, by linarith⟩
      linarith
  · exact ⟨1, Or.inl rfl, hmain 1 (Or.inl rfl) hp (by simpa using hm)⟩
  · exact ⟨-1, Or.inr rfl, hmain (-1) (Or.inr rfl) hm (by simpa using hp)⟩
  · refine absurd (fun y hy hy2 => ?_) (hcrit (-1) (by norm_num))
    rcases hy2.lt_or_gt with h | h
    · have : S y < 0 := hm ⟨hy, by linarith⟩
      linarith
    · have : S y < 0 := hp ⟨hy, by linarith⟩
      linarith

/-- With the sign in normal form, it grows upwards along the equator. -/
private theorem fderiv_up_pos {S : E3 → ℝ} (hS : Differentiable ℝ S)
    (hsign : ∀ y : E3, ‖y‖ = 1 → (0 < S y ↔ 0 < y 2) ∧ (S y = 0 ↔ y 2 = 0))
    {u : E3} (hu : ‖u‖ = 1) (hu2 : u 2 = 0)
    (htr : ∃ v, ⟪u, v⟫ = 0 ∧ fderiv ℝ S u v ≠ 0) : 0 < fderiv ℝ S u up := by
  have h0 : S u = 0 := (hsign u hu).2.2 hu2
  have huv : ⟪u, up⟫ = 0 := by rw [inner_up, hu2]
  refine lt_of_le_of_ne (fderiv_tangent_nonneg hu huv (hS u) h0 fun t ht => ?_) fun hz => ?_
  · refine ((hsign _ (norm_greatMove hu huv t)).1.2 ?_).le
    have h := one_le_norm_add_smul hu huv t
    simp only [greatMove, up, PiLp.smul_apply, PiLp.add_apply, hu2, PiLp.single_apply,
      smul_eq_mul, if_pos, mul_one, zero_add]
    exact mul_pos (inv_pos.2 (by simpa [up] using (show 0 < ‖u + t • up‖ by linarith))) ht
  · obtain ⟨v, hv, hne⟩ := htr
    refine hne ?_
    set w := v - v 2 • up with hw
    have hw2 : w 2 = 0 := by simp [hw, up]
    have huw : ⟪u, w⟫ = 0 := by rw [hw, inner_sub_right, inner_smul_right, hv, huv]; ring
    have hwz : fderiv ℝ S u w = 0 :=
      fderiv_tangent_eq_zero hu huw (hS u) h0 fun t =>
        ((hsign _ (norm_greatMove hu huw t)).2.2 (by simp [greatMove, hu2, hw2])).ge
    rw [show v = w + v 2 • up by simp [hw], map_add, map_smul, hwz, ← hz]
    simp

/-- The side of a taut piece with a sphere for its edge is the closed ball of a chart. -/
private theorem exists_chart_ball (P : Piece SphereThree) (ht : P.IsTaut)
    (he : Nonempty (P.edge ≃ₜ sphere (0 : E3) 1)) :
    ∃ φ : OpenPartialHomeomorph SphereThree E3,
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target ∧
        φ.target = univ ∧ P.side = φ.symm '' closedBall 0 1 ∧ P.edge = φ.symm '' sphere 0 1 := by
  have hh := P.isCompactSide
  have hc := hh.contMDiff.continuous
  obtain ⟨a, c, ha, hce, hct, hc0⟩ := hh.exists_slab
  obtain ⟨δ₁, hδ₁, hdiff⟩ := hh.exists_diffeomorph_sub
  obtain ⟨δ₂, hδ₂, hside⟩ := hh.exists_pos_sub hce.isOpen_range
    fun x hx => ⟨(⟨x, hx⟩, ⟨0, by simp⟩), hc0 _⟩
  obtain ⟨ε, hε, hε₁, hε₂, hεa⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ₁ ∧ ε ≤ δ₂ ∧ ε < a :=
    ⟨min (min δ₁ δ₂) (a / 2), lt_min (lt_min hδ₁ hδ₂) (half_pos ha),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans_lt (half_lt_self ha)⟩
  obtain ⟨hlev, hband⟩ := hside ε hε.le hε₂
  obtain ⟨Φ, hΦ⟩ := hdiff ε hε.le hε₁
  have hZeq : Φ.toHomeomorph '' {x | x ∈ univ ∧ P.height x - ε = 0} = P.edge := by
    ext y
    refine ⟨?_, fun hy => ⟨Φ.symm y, ⟨trivial, ?_⟩, Φ.apply_symm_apply y⟩⟩
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact (hΦ x).2.2 hx
    · exact (hΦ _).2.1 (by rw [Φ.apply_symm_apply]; exact hy)
  obtain ⟨C, hC, hC', hCt, hCS, hCB⟩ := ht.spheresBoundBalls univ (fun x => P.height x - ε)
    isOpen_univ hlev.contMDiff.contMDiffOn (fun x _ => hlev.regular x)
    (fun x hx => show 0 < P.height x by linarith [hx.2])
    ⟨(Φ.toHomeomorph.image _).trans ((Homeomorph.setCongr hZeq).trans he.some)⟩
  -- the two parts of the slab on either side of the moved edge
  obtain ⟨x₀, hx₀⟩ : P.edge.Nonempty := by
    obtain ⟨e⟩ := he
    exact ⟨_, (e.symm ⟨up, by simp [up]⟩).2⟩
  have : PreconnectedSpace {x | P.height x = 0} := by
    obtain ⟨e⟩ := he
    have : ConnectedSpace (sphere (0 : E3) 1) := Subtype.connectedSpace
      (isConnected_sphere (by simp [← finrank_eq_rank]) 0 zero_le_one)
    exact (e.symm.surjective.connectedSpace e.symm.continuous).toPreconnectedSpace
  set t₀ := ε / a
  have ht₀ : 0 < t₀ := div_pos hε ha
  have ht₁ : t₀ < 1 := (div_lt_one ha).2 hεa
  have hpre : ∀ {l r : ℝ}, Ioo l r ⊆ Ioo (-1 : ℝ) 1 →
      IsPreconnected (c '' (univ ×ˢ (Subtype.val ⁻¹' Ioo l r))) := fun hsub =>
    (isPreconnected_univ.prod (IsInducing.subtypeVal.isPreconnected_image.1 (by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
      exact isPreconnected_Ioo))).image _ hce.continuous.continuousOn
  set L := c '' (univ ×ˢ (Subtype.val ⁻¹' Ioo 0 t₀))
  set U := c '' (univ ×ˢ (Subtype.val ⁻¹' Ioo t₀ 1))
  have hL : ∀ y ∈ L, P.height y < ε := by
    rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    rw [hct, mul_comm]
    exact (lt_div_iff₀ ha).1 ht.2
  have hU : ∀ y ∈ U, ε < P.height y := by
    rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    rw [hct, mul_comm]
    exact (div_lt_iff₀ ha).1 ht.1
  have hlow : ∀ y, 0 < P.height y → P.height y < ε → y ∈ L := fun y h0 h1 => by
    obtain ⟨⟨z, t⟩, rfl⟩ := hband ⟨h0.le, h1.le⟩
    rw [hct] at h0 h1
    exact ⟨(z, t),
      ⟨trivial, pos_of_mul_pos_right h0 ha.le, (lt_div_iff₀ ha).2 (mul_comm a _ ▸ h1)⟩, rfl⟩
  set B := C.symm '' closedBall 0 1
  set Bo := C.symm '' ball 0 1
  have hS : C.symm '' sphere 0 1 = {x | P.height x = ε} := by
    rw [← hCS]
    ext x
    simp [sub_eq_zero]
  have hBc : IsCompact B :=
    (isCompact_closedBall _ _).image_of_continuousOn (C.continuousOn_symm.mono (by simp [hCt]))
  have hBoo : IsOpen Bo := C.symm.isOpen_image_of_subset_source isOpen_ball (by simp [hCt])
  have hBsplit : ∀ y ∈ B, y ∈ Bo ∨ P.height y = ε := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← ball_union_sphere] at hp
    exact hp.imp (mem_image_of_mem _) fun h => hS.subset (mem_image_of_mem _ h)
  have hoff : ∀ {Y : Set SphereThree}, (∀ y ∈ Y, P.height y ≠ ε) →
      Disjoint Y (C.symm '' sphere 0 1) := fun hY => by
    rw [hS]
    exact disjoint_left.2 hY
  -- some point of the open ball is in the slab
  obtain ⟨p, hpB, hpc⟩ : ∃ p ∈ Bo, p ∈ range c := by
    have hw : C.symm up ∈ C.symm '' sphere 0 1 := mem_image_of_mem _ (by simp [up])
    have h0 : P.height (C.symm up) = ε := hS.subset hw
    have hcl : C.symm up ∈ closure Bo := by
      refine (C.continuousAt_symm (hCt.symm ▸ mem_univ up)).continuousWithinAt.mem_closure_image ?_
      rw [closure_ball _ one_ne_zero]
      simp [up]
    obtain ⟨p, hp₁, hp₂⟩ := mem_closure_iff.1 hcl _ hce.isOpen_range
      (hband ⟨by linarith, h0.le⟩)
    exact ⟨p, hp₂, hp₁⟩
  have hpε : P.height p ≠ ε := fun h => by
    obtain ⟨v, hv, rfl⟩ := hpB
    obtain ⟨w, hw, hwv⟩ := hS.superset h
    rw [C.symm.injOn (by simp [hCt]) (by simp [hCt]) hwv] at hw
    exact (mem_ball_zero_iff.1 hv).ne (mem_sphere_zero_iff_norm.1 hw)
  have hLB : L ⊆ Bᶜ := by
    refine (subset_ball_or_compl_closedBall hCt (hpre (Ioo_subset_Ioo (by linarith) ht₁.le))
      (hoff fun y hy => (hL y hy).ne)).resolve_left fun hl => ?_
    obtain ⟨q, hq, hqmin⟩ := hBc.exists_isMinOn ⟨p, image_mono ball_subset_closedBall hpB⟩
      hc.continuousOn
    have hm : 0 < P.height q := hCB hq
    obtain ⟨s, hs0, hs⟩ := exists_between (lt_min ht₀ (div_pos hm ha))
    have hs₀ : s < t₀ := hs.trans_le (min_le_left _ _)
    have hmem := hl (mem_image_of_mem c (show
      ((⟨x₀, hx₀⟩ : {x | P.height x = 0}), (⟨s, by linarith, hs₀.trans ht₁⟩ : Ioo (-1 : ℝ) 1)) ∈
        univ ×ˢ (Subtype.val ⁻¹' Ioo 0 t₀) from ⟨trivial, hs0, hs₀⟩))
    have h1 : P.height q ≤ _ := hqmin (image_mono ball_subset_closedBall hmem)
    rw [hct] at h1
    have h2 := (lt_div_iff₀ ha).1 (hs.trans_le (min_le_right _ _))
    simp only at h1
    linarith
  have hUB : U ⊆ Bo := by
    refine (subset_ball_or_compl_closedBall hCt (hpre (Ioo_subset_Ioo (by linarith) le_rfl))
      (hoff fun y hy => (hU y hy).ne')).resolve_right fun h => ?_
    have hpB' := image_mono ball_subset_closedBall hpB
    rcases hpε.lt_or_gt with hlt | hgt
    · exact hLB (hlow p (hCB hpB') hlt) hpB'
    · obtain ⟨⟨z, t⟩, rfl⟩ := hpc
      rw [hct, mul_comm] at hgt
      exact h ⟨(z, t), ⟨trivial, (div_lt_iff₀ ha).2 hgt, t.2.2⟩, rfl⟩ hpB'
  -- the ball is the side moved to the small height
  set T := {x | 0 ≤ P.height x ∧ P.height x ≤ ε} ∪ B
  have hT : P.side ⊆ T := by
    have hcl : IsClosed T :=
      ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)).union hBc.isClosed
    have hopen : ∀ y, 0 ≤ P.height y → P.height y < ε ∨ y ∈ Bo ∨ y ∈ range c → y ∈ T := by
      rintro y hy (h | h | h)
      · exact Or.inl ⟨hy, h.le⟩
      · exact Or.inr (image_mono ball_subset_closedBall h)
      · rcases le_or_gt (P.height y) ε with h' | h'
        · exact Or.inl ⟨hy, h'⟩
        · obtain ⟨⟨z, t⟩, rfl⟩ := h
          rw [hct, mul_comm] at h'
          exact Or.inr (image_mono ball_subset_closedBall
            (hUB ⟨(z, t), ⟨trivial, (div_lt_iff₀ ha).2 h', t.2.2⟩, rfl⟩))
    rcases isPreconnected_iff_subset_of_disjoint.1 P.isConnected.isPreconnected
      ({x | P.height x < ε} ∪ (Bo ∪ range c)) Tᶜ
      ((isOpen_lt hc continuous_const).union (hBoo.union hce.isOpen_range)) hcl.isOpen_compl
      (fun y _ => or_iff_not_imp_right.2 fun hy => by
        rcases not_not.1 hy with hy' | hy'
        · exact hy'.2.lt_or_eq.elim Or.inl fun e => Or.inr (Or.inr (hband ⟨hy'.1, e.le⟩))
        · exact (hBsplit y hy').elim (fun h => Or.inr (Or.inl h))
            fun e => Or.inr (Or.inr (hband ⟨by rw [e]; exact hε.le, e.le⟩)))
      (eq_empty_of_forall_notMem fun y hy => hy.2.2 (hopen y hy.1 hy.2.1)) with h | h
    · exact fun y hy => hopen y hy (h hy)
    · exact absurd (Or.inl ⟨hx₀.ge, by rw [show P.height x₀ = 0 from hx₀]; exact hε.le⟩)
        (h (show 0 ≤ P.height x₀ from hx₀.ge))
  have hB : B = {x | ε ≤ P.height x} := by
    refine Subset.antisymm (fun y hy => ?_) fun y (hy : ε ≤ P.height y) => ?_
    · show ε ≤ P.height y
      by_contra hlt
      exact hLB (hlow y (hCB hy) (not_le.1 hlt)) hy
    · rcases hT (show 0 ≤ P.height y by linarith) with h | h
      · exact image_mono sphere_subset_closedBall (hS.superset (le_antisymm h.2 hy))
      · exact h
  refine ⟨Φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans C,
    (hC.comp Φ.symm.contMDiff.contMDiffOn fun x hx => hx.2).congr fun x _ => rfl,
    (Φ.contMDiff.comp_contMDiffOn (hC'.mono fun y hy => hy.1)).congr fun x _ => rfl,
    by ext x; simp [hCt], ?_, ?_⟩
  · show P.side = (Φ ∘ C.symm) '' closedBall 0 1
    rw [image_comp, show C.symm '' closedBall 0 1 = B from rfl, hB]
    ext x
    refine ⟨fun hx => ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := hΦ (Φ.symm x)
      rw [Φ.apply_symm_apply] at h1 h2
      rcases (show 0 ≤ P.height x from hx).lt_or_eq with h | h
      · show ε ≤ _
        linarith [h1.1 h]
      · show ε ≤ _
        linarith [h2.1 h.symm]
    · rintro ⟨w, hw, rfl⟩
      rcases (show ε ≤ P.height w from hw).lt_or_eq with h | h
      · exact ((hΦ w).1.2 (by linarith)).le
      · exact ((hΦ w).2.2 (by linarith)).ge
  · show P.edge = (Φ ∘ C.symm) '' sphere 0 1
    rw [image_comp, ← hCS, ← hZeq]
    rfl

/-- In a chart whose closed ball is the side, the height and the sign of a piece. -/
private theorem chart_data {P : Piece SphereThree} {φ : OpenPartialHomeomorph SphereThree E3}
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source)
    (hφ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target) (ht : φ.target = univ)
    (hside : P.side = φ.symm '' closedBall 0 1) (hedge : P.edge = φ.symm '' sphere 0 1) :
    ∃ g S : E3 → ℝ, (∀ y, g y = P.height (φ.symm y)) ∧ (∀ y, S y = P.sign (φ.symm y)) ∧
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ S ∧
      (∀ y, 0 ≤ g y ↔ ‖y‖ ≤ 1) ∧ (∀ y, g y = 0 ↔ ‖y‖ = 1) ∧
      (∀ y, ‖y‖ = 1 → (∀ v, fderiv ℝ g y v = ⟪y, v⟫ * fderiv ℝ g y y) ∧ fderiv ℝ g y y < 0) ∧
      ∀ y, ‖y‖ = 1 → S y = 0 → ∃ v, ⟪y, v⟫ = 0 ∧ fderiv ℝ S y v ≠ 0 := by
  set g := P.height ∘ φ.symm
  set S := P.sign ∘ φ.symm
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ φ.symm := contMDiffOn_univ.1 (ht ▸ hφ')
  have hgc : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1 (P.isCompactSide.contMDiff.comp hs)
  have hSc : ContDiff ℝ ∞ S := contMDiff_iff_contDiff.1 (P.contMDiff_sign.comp hs)
  have hinj : ∀ {s : Set E3} {y}, φ.symm y ∈ φ.symm '' s ↔ y ∈ s := fun {s y} => by
    refine ⟨?_, mem_image_of_mem _⟩
    rintro ⟨w, hw, he⟩
    rwa [φ.symm.injOn (by simp [ht]) (by simp [ht]) he] at hw
  have hg1 : ∀ y, 0 ≤ g y ↔ ‖y‖ ≤ 1 := fun y => by
    rw [← mem_closedBall_zero_iff, ← hinj (s := closedBall 0 1), ← hside]
    rfl
  have hg0 : ∀ y, g y = 0 ↔ ‖y‖ = 1 := fun y => by
    rw [← mem_sphere_zero_iff_norm, ← hinj (s := sphere 0 1), ← hedge]
    rfl
  have hbij : ∀ y, Surjective (mfderiv (𝓡 3) (𝓡 3) φ.symm y) := fun y =>
    (show φ.symm.MDifferentiable (𝓡 3) (𝓡 3) from
      ⟨hφ'.mdifferentiableOn (by simp), hφ.mdifferentiableOn (by simp)⟩).mfderiv_surjective
      (by simp [ht])
  have hreg : ∀ y, g y = 0 → fderiv ℝ g y ≠ 0 := fun y hy h => by
    refine P.isCompactSide.regular _ hy (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨v, rfl⟩ := hbij y w
    have h1 := mfderiv_comp y ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, show fderiv ℝ (P.height ∘ φ.symm) y = 0 from h] at h1
    exact (congrArg (fun L => L v) h1).symm
  refine ⟨g, S, fun _ => rfl, fun _ => rfl, hgc, hSc, hg1, hg0,
    fun y hy => fderiv_radial (hgc.differentiable (by simp)) hg1 hg0 hreg hy, fun y hy hy0 => ?_⟩
  refine exists_tangent_ne_zero hy
    (fderiv_radial (hgc.differentiable (by simp)) hg1 hg0 hreg hy).1 ?_
  have h1 := mfderiv_comp y (g := fun x => (P.height x, P.sign x))
    ((P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign _).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  have h2 := (P.transverse _ ((hg0 y).2 hy) (by
    rw [show P.sign (φ.symm y) = 0 from hy0]; simp)).comp (hbij y)
  intro w
  obtain ⟨v, hv⟩ := h2 w
  refine ⟨v, ?_⟩
  rw [comp_apply] at hv
  have h3 : fderiv ℝ (fun z => (g z, S z)) y v = w := by
    rw [← hv, ← mfderiv_eq_fderiv]
    exact congrArg (fun L => L v) h1
  rw [(hgc.differentiable (by simp) y).fderiv_prodMk (hSc.differentiable (by simp) y)] at h3
  exact h3

/-- A chart followed by a diffeomorphism of space that keeps the sphere. -/
private theorem chart_trans {P : Piece SphereThree} {φ : OpenPartialHomeomorph SphereThree E3}
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source)
    (hφ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target) (ht : φ.target = univ)
    (hside : P.side = φ.symm '' closedBall 0 1) (hedge : P.edge = φ.symm '' sphere 0 1)
    (H : E3 ≃ₘ[ℝ] E3) (hH : H '' sphere 0 1 = sphere 0 1) :
    ∃ ψ : OpenPartialHomeomorph SphereThree E3,
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ ψ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ.symm ψ.target ∧
        ψ.target = univ ∧ P.side = ψ.symm '' closedBall 0 1 ∧ P.edge = ψ.symm '' sphere 0 1 ∧
        ∀ y, ψ.symm (H y) = φ.symm y := by
  have hcb : H '' closedBall 0 1 = closedBall 0 1 := by
    rw [← ball_union_sphere, image_union, hH,
      show H '' ball 0 1 = ball 0 1 from
        image_ball_eq_of_image_sphere_eq H.toHomeomorph.isOpenEmbedding hH]
  refine ⟨φ.transHomeomorph H.toHomeomorph, H.contMDiff.comp_contMDiffOn hφ,
    hφ'.comp H.symm.contMDiff.contMDiffOn fun y hy => hy, ?_, ?_, ?_,
    fun y => congrArg φ.symm (H.symm_apply_apply y)⟩
  · show H.toHomeomorph.symm ⁻¹' φ.target = univ
    rw [ht, preimage_univ]
  · show P.side = (φ.symm ∘ H.symm) '' closedBall 0 1
    rw [image_comp, show H.symm '' closedBall 0 1 = closedBall 0 1 from
      (congrArg (H.symm '' ·) hcb).symm.trans (H.toEquiv.symm_image_image _)]
    exact hside
  · show P.edge = (φ.symm ∘ H.symm) '' sphere 0 1
    rw [image_comp, show H.symm '' sphere 0 1 = sphere 0 1 from
      (congrArg (H.symm '' ·) hH).symm.trans (H.toEquiv.symm_image_image _)]
    exact hedge

/-- The connected zero set of a regular function on the sphere is carried into the equator. -/
private theorem exists_zeros_equator {S : E3 → ℝ} (hS : ContDiff ℝ ∞ S)
    (htr : ∀ y, ‖y‖ = 1 → S y = 0 → ∃ v, ⟪y, v⟫ = 0 ∧ fderiv ℝ S y v ≠ 0)
    (hconn : IsConnected {y | ‖y‖ = 1 ∧ S y = 0}) :
    ∃ H : E3 ≃ₘ[ℝ] E3, H '' sphere 0 1 = sphere 0 1 ∧
      ∀ y, ‖y‖ = 1 → S y = 0 → H y 2 = 0 := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set f : sphere (0 : E3) 1 → ℝ := fun y => S y
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f := hS.contMDiff.comp contMDiff_coe_sphere
  obtain ⟨n, j, hj, hinj, hjc, hsurj, hor⟩ := TQFT.exists_levelCircles finrank_euclideanSpace_fin
    (ManifoldOrientation.sphere 2) hf (c := 0)
    ((isClosed_singleton.preimage hf.continuous).isCompact)
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx hcrit => by
      obtain ⟨v, hv, hne⟩ := htr x (norm_eq_of_mem_sphere x) hx
      obtain ⟨w, hw⟩ := Manifold.exists_mfderiv_coe_sphere_eq (n := 2) x hv
      refine hne ?_
      have h := congrArg (fun L => L w) (hcrit.2.symm.trans
        (Manifold.mfderiv_comp_coe_sphere (n := 2) S x (hS.differentiable (by simp) _)))
      exact (congrArg (fderiv ℝ S x) hw).symm.trans h.symm
  -- there is one circle
  obtain ⟨y₀, hy₀⟩ := hconn.nonempty
  obtain ⟨i, -, -⟩ := hsurj ⟨y₀, mem_sphere_zero_iff_norm.2 hy₀.1⟩ hy₀.2
  have hone : ∀ x : sphere (0 : E3) 1, f x = 0 → x ∈ range (j i) := by
    intro x hx
    set A := range fun z => (j i z : E3)
    set B := ⋃ k ∈ {k | k ≠ i}, range fun z => (j k z : E3)
    have hA : IsClosed A := (isCompact_range (by
      have := (hj i).continuous; fun_prop)).isClosed
    have hB : IsClosed B := (toFinite _).isClosed_biUnion fun k _ => (isCompact_range (by
      have := (hj k).continuous; fun_prop)).isClosed
    by_contra hxi
    obtain ⟨k, z, hkz⟩ := hsurj x hx
    obtain ⟨w, -, hwA, hwB⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected A B hA hB
      (fun y hy => by
        obtain ⟨l, z', hl⟩ := hsurj ⟨y, mem_sphere_zero_iff_norm.2 hy.1⟩ hy.2
        rcases eq_or_ne l i with rfl | hli
        · exact Or.inl ⟨z', congrArg Subtype.val hl⟩
        · exact Or.inr (mem_biUnion hli ⟨z', congrArg Subtype.val hl⟩))
      ⟨j i 1, ⟨norm_eq_of_mem_sphere _, hjc i 1⟩, 1, rfl⟩
      ⟨x, ⟨norm_eq_of_mem_sphere _, hx⟩, mem_biUnion
        (show k ≠ i from fun e => hxi ⟨z, e ▸ hkz⟩) ⟨z, congrArg Subtype.val hkz⟩⟩
    obtain ⟨z₁, hz₁⟩ := hwA
    obtain ⟨k', hk', z₂, hz₂⟩ := mem_iUnion₂.1 hwB
    exact hk' (congrArg Prod.fst (hinj (a₁ := (k', z₂)) (a₂ := (i, z₁))
      (Subtype.ext (hz₂.trans hz₁.symm))))
  have himm : ∀ z, Injective (mfderiv (𝓡 1) (𝓡 2) (j i) z) := fun z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨v, hv, hne⟩ := htr _ (norm_eq_of_mem_sphere (j i (Circle.exp θ))) (hjc i _)
    obtain ⟨u, hu⟩ : ∃ u, 0 < differential (𝓡 2) 𝓘(ℝ, ℝ) f (j i (Circle.exp θ)) u := by
      obtain ⟨w, hw⟩ := Manifold.exists_mfderiv_coe_sphere_eq (n := 2) (j i (Circle.exp θ)) hv
      have h : differential (𝓡 2) 𝓘(ℝ, ℝ) f (j i (Circle.exp θ)) w =
          fderiv ℝ S (j i (Circle.exp θ) : E3) v := by
        rw [← hw]
        exact congrArg (fun L => L w)
          (Manifold.mfderiv_comp_coe_sphere (n := 2) S _ (hS.differentiable (by simp) _))
      rcases hne.lt_or_gt with hlt | hgt
      · refine ⟨-w, (neg_pos.2 (h.trans_lt hlt)).trans_eq ?_⟩
        exact (map_neg (differential (𝓡 2) 𝓘(ℝ, ℝ) f (j i (Circle.exp θ))) w).symm
      · exact ⟨w, hgt.trans_eq h.symm⟩
    have hb := (hor i θ u hu).bijective.1
    have hne0 : differential 𝓘(ℝ, ℝ) (𝓡 2) (fun t => j i (Circle.exp t)) θ 1 ≠ 0 := fun h0 => by
      rw [h0] at hb
      have h10 := @hb (1, 0) 0 (by simp)
      simp at h10
    set Lz := mfderiv (𝓡 1) (𝓡 2) (j i) (Circle.exp θ)
    refine (injective_iff_map_eq_zero Lz).2 fun a ha => ?_
    obtain ⟨r, rfl⟩ := (SmoothCover.mfderiv_circleExp_bijective θ).2 a
    have hcomp : differential 𝓘(ℝ, ℝ) (𝓡 2) (fun t => j i (Circle.exp t)) θ r =
        Lz (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ r) :=
      congrArg (fun L => L r) (mfderiv_comp θ ((hj i).mdifferentiableAt (by simp))
        (SmoothCover.mdifferentiableAt_circleExp θ))
    set r' : ℝ := r
    have h1 : differential 𝓘(ℝ, ℝ) (𝓡 2) (fun t => j i (Circle.exp t)) θ r =
        r' • differential 𝓘(ℝ, ℝ) (𝓡 2) (fun t => j i (Circle.exp t)) θ 1 :=
      (congrArg (differential 𝓘(ℝ, ℝ) (𝓡 2) (fun t => j i (Circle.exp t)) θ)
        (mul_one r').symm).trans (ContinuousLinearMap.map_smul_of_tower _ r' (1 : ℝ))
    have h2 := h1.symm.trans (hcomp.trans ha)
    have h3 : r' = 0 :=
      ((smul_eq_zero (R := ℝ) (M := EuclideanSpace ℝ (Fin 2))).1 h2).resolve_right hne0
    rw [h3]
    exact map_zero _
  obtain ⟨Θ, hΘ⟩ := _root_.Sutured.exists_diffeomorph_curve_equator (hj i)
    (fun a b h => congrArg Prod.snd (hinj (a₁ := (i, a)) (a₂ := (i, b)) h)) himm
  obtain ⟨H, hH⟩ := exists_diffeomorph_extend_sphere Θ.toHomeomorph Θ.contMDiff Θ.symm.contMDiff
  refine ⟨H, Subset.antisymm (image_subset_iff.2 fun u hu => ?_) fun u hu =>
    ⟨Θ.symm ⟨u, hu⟩, (Θ.symm ⟨u, hu⟩).2, (hH _).trans
      (congrArg Subtype.val (Θ.apply_symm_apply ⟨u, hu⟩))⟩, fun y hy hy0 => ?_⟩
  · show H u ∈ sphere (0 : E3) 1
    rw [hH ⟨u, hu⟩]
    exact (Θ.toHomeomorph ⟨u, hu⟩).2
  · obtain ⟨z, hz⟩ := hone ⟨y, mem_sphere_zero_iff_norm.2 hy⟩ hy0
    rw [show H y = _ from hH ⟨y, mem_sphere_zero_iff_norm.2 hy⟩, ← hz]
    exact hΘ z

/-- The chart of a ball with one suture, with the suture on the equator and `R₊` above. -/
private theorem exists_chart_equator (P : Piece SphereThree) (ht : P.IsTaut)
    (he : Nonempty (P.edge ≃ₜ sphere (0 : E3) 1)) (hs : IsConnected P.sutures) :
    ∃ φ : OpenPartialHomeomorph SphereThree E3,
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target ∧
        φ.target = univ ∧ P.side = φ.symm '' closedBall 0 1 ∧ P.edge = φ.symm '' sphere 0 1 ∧
        ∀ y : E3, ‖y‖ = 1 →
          (0 < P.sign (φ.symm y) ↔ 0 < y 2) ∧ (P.sign (φ.symm y) = 0 ↔ y 2 = 0) := by
  obtain ⟨φ, hφ, hφ', htg, hside, hedge⟩ := exists_chart_ball P ht he
  obtain ⟨g, S, hg, hS, -, hSc, -, hg0, -, htr⟩ := chart_data hφ hφ' htg hside hedge
  have hsub : P.sutures ⊆ φ.symm '' sphere 0 1 := fun x hx => hedge ▸ hx.1
  have hsrc : P.sutures ⊆ φ.source := fun x hx => by
    obtain ⟨y, -, rfl⟩ := hsub hx
    exact φ.map_target (htg ▸ mem_univ y)
  have hset : {y | ‖y‖ = 1 ∧ S y = 0} = φ '' P.sutures := by
    ext y
    refine ⟨fun hy => ⟨φ.symm y, ⟨(hg y).symm.trans ((hg0 y).2 hy.1), (hS y).symm.trans hy.2⟩,
      φ.right_inv (htg ▸ mem_univ y)⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    refine ⟨(hg0 _).1 ?_, ?_⟩
    · rw [hg, φ.left_inv (hsrc hx)]; exact hx.1
    · rw [hS, φ.left_inv (hsrc hx)]; exact hx.2
  obtain ⟨H, hH, hH2⟩ := exists_zeros_equator hSc htr
    (hset ▸ hs.image φ (φ.continuousOn.mono hsrc))
  obtain ⟨ψ, hψ, hψ', htψ, hside', hedge', hψH⟩ := chart_trans hφ hφ' htg hside hedge H hH
  obtain ⟨g', S', hg', hS', -, hSc', -, hg0', -, htr'⟩ := chart_data hψ hψ' htψ hside' hedge'
  have hSH : ∀ y, S' (H y) = S y := fun y => by rw [hS', hψH, hS]
  have hzero : ∀ y, ‖y‖ = 1 → S' y = 0 → y 2 = 0 := fun y hy hy0 => by
    obtain ⟨w, hw, rfl⟩ : y ∈ H '' sphere 0 1 := hH.superset (mem_sphere_zero_iff_norm.2 hy)
    exact hH2 w (mem_sphere_zero_iff_norm.1 hw) ((hSH w).symm.trans hy0)
  have hne : ∃ y, ‖y‖ = 1 ∧ S' y = 0 := by
    obtain ⟨y, hy⟩ := (hs.image φ (φ.continuousOn.mono hsrc)).nonempty
    rw [← hset] at hy
    exact ⟨H y, mem_sphere_zero_iff_norm.1 (hH.subset (mem_image_of_mem _
      (mem_sphere_zero_iff_norm.2 hy.1))), (hSH y).trans hy.2⟩
  obtain ⟨τ, hτ, hsign⟩ := exists_cap_sign (hSc'.differentiable (by simp)) hzero htr' hne
  rcases hτ with rfl | rfl
  · simp only [one_mul] at hsign
    refine ⟨ψ, hψ, hψ', htψ, hside', hedge', fun y hy => ?_⟩
    simp only [← hS']
    exact hsign y hy
  · have hN : (ContinuousLinearEquiv.neg ℝ : E3 ≃L[ℝ] E3).toDiffeomorph '' sphere 0 1 =
        sphere 0 1 := by
      ext y
      exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hy => ⟨-y, by simpa using hy, by simp⟩⟩
    obtain ⟨χ, hχ, hχ', htχ, hside'', hedge'', hχN⟩ :=
      chart_trans hψ hψ' htψ hside' hedge' _ hN
    have hT : ∀ y, P.sign (χ.symm y) = S' (-y) := fun y => by
      rw [hS', ← hχN (-y)]
      simp
    refine ⟨χ, hχ, hχ', htχ, hside'', hedge'', fun y hy => ?_⟩
    simp only [hT]
    simpa using hsign (-y) (by simpa using hy)

/-- Some multiple of the sign, added to the downward radial correction, keeps the height
increasing on the closed ball. -/
private theorem exists_weight {S : E3 → ℝ} (hS : Continuous S)
    (hsign : ∀ y : E3, ‖y‖ = 1 → (0 < S y ↔ 0 < y 2) ∧ (S y = 0 ↔ y 2 = 0)) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ y : E3, ‖y‖ ≤ 1 → 0 < 1 + (μ * S y - y 2) * y 2 := by
  have hle : ∀ y : E3, ‖y‖ ≤ 1 → y 2 ^ 2 ≤ 1 := fun y hy =>
    (sq_le_one_iff_abs_le_one _).2 ((Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le y 2).trans hy))
  have hpos : ∀ y : E3, ‖y‖ ≤ 1 → S y * y 2 ≤ 0 → y 2 ^ 2 < 1 := fun y hy hy0 => by
    refine lt_of_le_of_ne (hle y hy) fun h => hy0.not_gt ?_
    have hn : ‖y‖ = 1 := le_antisymm hy (by
      rw [← Real.sqrt_one, ← h, Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le y 2)
    have hne : y 2 ≠ 0 := fun h0 => by simp [h0] at h
    rcases hne.lt_or_gt with h2 | h2
    · refine mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 fun h' => ?_) fun h' =>
        hne ((hsign y hn).2.1 h')) h2
      linarith [(hsign y hn).1.1 h']
    · exact mul_pos ((hsign y hn).1.2 h2) h2
  set K := closedBall (0 : E3) 1 ∩ {y | S y * y 2 ≤ 0}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le (by fun_prop) continuous_const)
  have hK0 : (0 : E3) ∈ K := ⟨by simp, by simp⟩
  obtain ⟨p, hp, hpmin⟩ := hK.exists_isMinOn ⟨0, hK0⟩
    (f := fun y : E3 => 1 - y 2 ^ 2) (by fun_prop)
  obtain ⟨q, hq, hqmax⟩ := hK.exists_isMaxOn ⟨0, hK0⟩
    (f := fun y : E3 => -(S y * y 2)) (by fun_prop)
  have hm : 0 < 1 - p 2 ^ 2 := by linarith [hpos p (mem_closedBall_zero_iff.1 hp.1) hp.2]
  have hM : 0 ≤ -(S q * q 2) := neg_nonneg.2 hq.2
  refine ⟨(1 - p 2 ^ 2) / (-(S q * q 2) + 1), by positivity, fun y hy => ?_⟩
  set μ := (1 - p 2 ^ 2) / (-(S q * q 2) + 1)
  have hμ : 0 < μ := by positivity
  rcases le_or_gt (S y * y 2) 0 with h | h
  · have hy' : y ∈ K := ⟨mem_closedBall_zero_iff.2 hy, h⟩
    have h1 : 1 - p 2 ^ 2 ≤ 1 - y 2 ^ 2 := hpmin hy'
    have h2 : -(S y * y 2) ≤ -(S q * q 2) := hqmax hy'
    have h3 : μ * (-(S q * q 2) + 1) = 1 - p 2 ^ 2 := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h2 hμ.le]
  · nlinarith [hle y hy, mul_pos hμ h]

variable {o : Manifold.Orientation (𝓡 3) SphereThree}

/-- **A ball with one suture.**  A taut piece of the three-sphere with a sphere for its edge and
connected sutures has a flow with an isolated state. -/
theorem Piece.hasIsolatedFlow_of_ball (P : Piece SphereThree) (ht : P.IsTaut)
    (he : Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hs : IsConnected P.sutures) : HasIsolatedFlow o P.height P.sign := by
  obtain ⟨φ, hφ, hφ', htg, hside, hedge, hsign⟩ := exists_chart_equator P ht he hs
  obtain ⟨g, S, hg, hS, hgc, hSc, hg1, hg0, hrad, htr⟩ := chart_data hφ hφ' htg hside hedge
  simp only [← hS] at hsign
  obtain ⟨μ, hμ, hup⟩ := exists_weight hSc.continuous hsign
  set v : E3 → E3 := fun y => up + (μ * S y - y 2) • y
  have hvc : ContDiff ℝ ∞ v := contDiff_const.add
    (((contDiff_const.mul hSc).sub (EuclideanSpace.proj (2 : Fin 3) :
      E3 →L[ℝ] ℝ).contDiff).smul contDiff_id)
  have hv2 : ∀ y, v y 2 = 1 + (μ * S y - y 2) * y 2 := fun y => by simp [v, up]
  obtain ⟨V, hV, hVd⟩ :=
    exists_chartField (φ.mem_maximalAtlas_of_contMDiffOn hφ hφ') hvc
  have hK : P.side ⊆ φ.source := by
    rw [hside]
    rintro _ ⟨y, -, rfl⟩
    exact φ.map_target (htg ▸ mem_univ y)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    φ.open_source.isClosed_compl (P.isCompactSide.isCompact.isClosed : IsClosed P.side)
    (disjoint_left.2 fun x hx hx' => hx (hK hx'))
  have hy : ∀ x, 0 ≤ P.height x → ‖φ x‖ ≤ 1 := fun x hx => (hg1 _).1 (by
    rw [hg, φ.left_inv (hK hx)]; exact hx)
  have hy1 : ∀ x, P.height x = 0 → ‖φ x‖ = 1 := fun x hx => (hg0 _).1 (by
    rw [hg, φ.left_inv (hK hx.ge)]; exact hx)
  set X : SphereThree → E3 := fun x => χ x • (V x : E3)
  set f : SphereThree → ℝ := fun x => χ x * φ x 2
  have hzero : ∀ {x}, x ∉ φ.source → ∀ᶠ y in 𝓝 x, χ y = 0 := fun hx =>
    hχ0.filter_mono (nhds_le_nhdsSet hx)
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) SphereThree) := fun x => by
    by_cases hx : x ∈ φ.source
    · exact χ.contMDiff.contMDiffAt.smul_section
        (hV.contMDiffAt (φ.open_source.mem_nhds hx))
    · refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3)) x).congr_of_eventuallyEq ?_
      filter_upwards [hzero hx] with y hy'
      simp [X, hy', Bundle.zeroSection]
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := fun x => by
    by_cases hx : x ∈ φ.source
    · exact χ.contMDiff.contMDiffAt.mul
        (((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contMDiff.comp_contMDiffOn hφ).contMDiffAt
          (φ.open_source.mem_nhds hx))
    · refine contMDiffAt_const.congr_of_eventuallyEq (?_ : f =ᶠ[𝓝 x] fun _ => 0)
      filter_upwards [hzero hx] with y hy'
      simp [f, hy']
  have hone : ∀ {x}, 0 ≤ P.height x → χ x = 1 := fun hx => hχ1.self_of_nhdsSet _ hx
  -- the derivatives along the field, in the chart
  have hrate : ∀ (u : SphereThree → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ x, 0 ≤ P.height x →
      rateAlong X u x = fderiv ℝ (u ∘ φ.symm) (φ x) (v (φ x)) := fun u hu x hx => by
    rw [← (hVd x (hK hx)).2 u (hu.mdifferentiableAt (by simp))]
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x (χ x • (V x : E3)) = _
    rw [hone hx, one_smul]
    rfl
  have hratef : ∀ x, 0 ≤ P.height x → rateAlong X f x = v (φ x) 2 := fun x hx => by
    rw [hrate f hf x hx]
    have hev : f ∘ φ.symm =ᶠ[𝓝 (φ x)] fun y => y 2 := by
      have h1 : ∀ᶠ y in 𝓝 (φ x), χ (φ.symm y) = 1 :=
        (φ.continuousAt_symm (htg ▸ mem_univ _)).tendsto.eventually
          (by rw [φ.left_inv (hK hx)]; exact hχ1.filter_mono (nhds_le_nhdsSet (s := P.side) hx))
      filter_upwards [h1] with y hy'
      simp [f, hy', φ.right_inv (htg ▸ mem_univ y)]
    rw [hev.fderiv_eq]
    exact congrArg (fun L : E3 →L[ℝ] ℝ => L (v (φ x)))
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).fderiv
  have hposf : ∀ x, 0 ≤ P.height x → 0 < rateAlong X f x := fun x hx => by
    rw [hratef x hx, hv2]
    exact hup _ (hy x hx)
  -- the coefficient at the edge
  have hc : Continuous fun x => χ x * (-μ * fderiv ℝ g (φ x) (φ x)) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ φ.source
    · exact χ.contMDiff.continuous.continuousAt.mul (continuousAt_const.mul
        ((((hgc.continuous_fderiv (by simp)).clm_apply continuous_id).continuousAt).comp
          (φ.continuousAt hx)))
    · refine continuousAt_const.congr (?_ : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] _)
      filter_upwards [hzero hx] with y hy'
      simp [hy']
  let F : SideFlow o P.height P.sign :=
    { field := X
      height := f
      size := 0
      low := Fin.elim0
      high := Fin.elim0
      contMDiff_field := hX
      contMDiff_height := hf
      injective := fun a => a.elim Fin.elim0 Fin.elim0
      low_zero := fun i => i.elim0
      high_zero := fun j => j.elim0
      zeros := fun x hx h0 => by
        have h := hposf x hx
        rw [rateAlong, h0] at h
        exact absurd (h.trans_eq (map_zero _)) (lt_irrefl 0)
      increases := fun x hx _ => hposf x hx
      rate_edge := ⟨_, hc, fun x hx => by
        obtain ⟨hlin, hneg⟩ := hrad _ (hy1 x hx)
        refine ⟨?_, ?_⟩
        · rw [hone hx.ge, one_mul]
          exact mul_pos_of_neg_of_neg (neg_neg_of_pos hμ) hneg
        rw [hrate _ P.isCompactSide.contMDiff x hx.ge,
          show P.height ∘ φ.symm = g from (funext hg).symm, hlin, hone hx.ge,
          show P.sign x = S (φ x) by rw [hS, φ.left_inv (hK hx.ge)]]
        have hi : ⟪φ x, v (φ x)⟫ = μ * S (φ x) := by
          simp only [v, inner_add_right, inner_smul_right, inner_up, real_inner_self_eq_norm_sq,
            hy1 x hx]
          ring
        rw [hi]
        ring⟩
      rate_sign := fun x hx hx0 => by
        have hn := hy1 x hx
        have hS0 : S (φ x) = 0 := by rw [hS, φ.left_inv (hK hx.ge)]; exact hx0
        have h2 := ((hsign _ hn).2).1 hS0
        rw [hrate _ P.contMDiff_sign x hx.ge, show P.sign ∘ φ.symm = S from (funext hS).symm,
          show v (φ x) = up by simp [v, hS0, h2]]
        exact fderiv_up_pos (hSc.differentiable (by simp)) hsign hn h2 (htr _ hn hS0)
      height_edge := fun x hx => by
        rw [show f x = φ x 2 by simp [f, hone hx.ge],
          show P.sign x = S (φ x) by rw [hS, φ.left_inv (hK hx.ge)]]
        exact ⟨(hsign _ (hy1 x hx)).1.symm, (hsign _ (hy1 x hx)).2.symm⟩
      no_low_low := fun i => i.elim0
      no_high_high := fun i => i.elim0
      transverse := fun i => i.elim0 }
  refine ⟨F, ∅, ⟨Equiv.refl _, Fin.elim0, fun i => i.elim0, ?_⟩, fun y D _ hD _ q hq => ?_⟩
  · exact (iUnion_of_empty _).symm
  obtain ⟨hloc, hedge0⟩ : (∀ q ∈ F.regular, ∀ᶠ r in 𝓝[F.regular] q, D r = D q) ∧
      ∀ q, P.height q = 0 → P.sign q = 0 → ∀ᶠ r in 𝓝[F.regular] q, D r = 0 :=
    hD.elim (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩
  -- the open ball
  have hreg : F.regular = φ.symm '' ball 0 1 := by
    have h0 : F.regular = {x | 0 < P.height x} := by
      simp only [SideFlow.regular]
      simp
    rw [h0]
    ext x
    constructor
    · intro (hx : 0 < P.height x)
      refine ⟨φ x, mem_ball_zero_iff.2 (lt_of_le_of_ne (hy x hx.le) fun h => ?_),
        φ.left_inv (hK hx.le)⟩
      have := (hg0 _).2 h
      rw [hg, φ.left_inv (hK hx.le)] at this
      exact hx.ne' this
    · rintro ⟨w, hw, rfl⟩
      show 0 < P.height (φ.symm w)
      rw [← hg]
      exact lt_of_le_of_ne ((hg1 w).2 (mem_ball_zero_iff.1 hw).le)
        fun h => (mem_ball_zero_iff.1 hw).ne ((hg0 w).1 h.symm)
  have hpc : IsPreconnected F.regular := by
    rw [hreg]
    exact (convex_ball (0 : E3) 1).isPreconnected.image _
      (φ.continuousOn_symm.mono (by simp [htg]))
  have hcont : ContinuousOn D F.regular := fun p hp =>
    tendsto_nhds_of_eventually_eq (hloc p hp)
  obtain ⟨q₀, hq₀⟩ := hs.nonempty
  have hcl : q₀ ∈ closure F.regular := by
    obtain ⟨w, hw, rfl⟩ := hedge.subset hq₀.1
    rw [hreg]
    refine (φ.continuousAt_symm (htg ▸ mem_univ w)).continuousWithinAt.mem_closure_image ?_
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall hw
  have : (𝓝[F.regular] q₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  obtain ⟨r, hr, hrm⟩ := ((hedge0 q₀ hq₀.1 hq₀.2).and self_mem_nhdsWithin).exists
  exact (hpc.constant hcont hq hrm).trans hr

end Canon.Sutured

end
