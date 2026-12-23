import Canon.Bridge.Proofs.Hyperbolic.VolumeContinuity.LimitGroup
import Canon.Lemmas.Hyperbolic.BallGeometry
import Canon.Lemmas.Hyperbolic.CentralCovolume
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Lemmas.Hyperbolic.GeodesicUnique
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Lemmas.Hyperbolic.OrbitDistance
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# No small elements in a limit

In the hyperboloid coordinates six points at equal distance from `(0, 1)`, opposite in pairs and
far from the other pairs, lie on three orthogonal axes, so every point that is as far from each of
them as `(0, 1)` is equals `(0, 1)` or keeps a definite distance from it. A sequence of free
discrete groups whose orbit limits keep away from a point has no small elements at that point,
and then at any point, as its limit has no torsion.

## Main results

* `Hyperbolic.exists_apply_eq_self_of_pow_eq_one`: isometries of finite order have fixed points.
* `Hyperbolic.eq_basePoint_or_le_cosh_dist`: the six points.
* `Hyperbolic.exists_forall_le_dist_of_forall_limit`: no small elements at a point.
* `Hyperbolic.exists_forall_le_dist_of_one`: no small elements at the other points.
-/

noncomputable section

open Filter Topology Metric Set
open scoped RealInnerProductSpace

namespace Hyperbolic

open UpperHalfSpace

/-- An isometry of hyperbolic space of finite order has a fixed point. -/
theorem exists_apply_eq_self_of_pow_eq_one {f : UpperHalfSpace ≃ᵢ UpperHalfSpace} {n : ℕ}
    (hn : 0 < n) (h : f ^ n = 1) : ∃ p, f p = p := by
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection f
    · subst hA
      exact exists_smul_eq_self_of_moebius_pow_eq_one A hn h
    · obtain ⟨B, hB⟩ : ∃ B, f * f = moebius B := by
        refine ⟨A * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A, ?_⟩
        rw [map_mul, ← reflection_mul_moebius_mul_reflection, hA]
        group
      obtain ⟨p, hp⟩ := exists_smul_eq_self_of_moebius_pow_eq_one B hn (by
        rw [← hB, ← sq, ← pow_mul, mul_comm, pow_mul, h, one_pow])
      by_cases hff : f * f = 1
      · exact exists_apply_eq_self_of_mul_self_eq_one hff
      · -- the midpoint of `p` and `f p` is fixed
        obtain ⟨γ, hγ, h0, h1⟩ := UpperHalfSpace.exists_isometry_geodesic p (f p)
        by_cases hne : p = f p
        · exact ⟨p, hne.symm⟩
        have hfp : f (f p) = p := by
          rw [← IsometryEquiv.mul_apply, hB]
          exact hp
        refine ⟨γ (dist p (f p) / 2), ?_⟩
        have hd : ∀ t, dist p (γ t) = |t| := fun t => by
          conv_lhs => rw [← h0]
          rw [hγ.dist_eq, Real.dist_eq, zero_sub, abs_neg]
        have hd' : ∀ t, dist (γ t) (f p) = |t - dist p (f p)| := fun t => by
          conv_lhs => rw [← h1]
          rw [hγ.dist_eq, Real.dist_eq]
        have h2 : (0 : ℝ) ≤ dist p (f p) / 2 := by positivity
        refine UpperHalfSpace.eq_of_dist_le_half hne ?_ ?_ ?_ ?_
        · have hswap : ∀ x, dist p (f x) = dist (f p) x := fun x => by
            rw [← f.dist_eq (f p) x, hfp]
          rw [hswap, dist_comm, hd', abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · rw [f.dist_eq, dist_comm, hd, abs_of_nonneg h2]
        · rw [hd, abs_of_nonneg h2]
        · rw [hd', abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith

/-- The three spatial coordinates of the point of the hyperboloid model that corresponds to a
point of the upper half-space, as a vector of Euclidean space. -/
def spatial (p : UpperHalfSpace) : EuclideanSpace ℝ (Fin 3) :=
  !₂[toHyperboloid p 1, toHyperboloid p 2, toHyperboloid p 3]

/-- The hyperbolic cosine of the distance, with the time coordinates split off. -/
theorem cosh_dist_eq_sub_inner (p q : UpperHalfSpace) :
    Real.cosh (dist p q) =
      toHyperboloid p 0 * toHyperboloid q 0 - ⟪spatial p, spatial q⟫ := by
  have h := lorentz_toHyperboloid p q
  rw [lorentz_apply] at h
  simp [spatial, PiLp.inner_apply, Fin.sum_univ_three]
  linarith

/-- The time coordinate is the hyperbolic cosine of the distance from the base point. -/
theorem toHyperboloid_zero_eq_cosh_dist (p : UpperHalfSpace) :
    toHyperboloid p 0 = Real.cosh (dist basePoint p) := by
  have h := lorentz_toHyperboloid basePoint p
  rw [lorentz_apply] at h
  have h0 : toHyperboloid basePoint = ![1, 0, 0, 0] := by simp [toHyperboloid, basePoint]
  simp [h0] at h
  linarith

/-- The length of the spatial part. -/
theorem norm_spatial_sq (p : UpperHalfSpace) : ‖spatial p‖ ^ 2 = toHyperboloid p 0 ^ 2 - 1 := by
  have h := cosh_dist_eq_sub_inner p p
  rw [dist_self, Real.cosh_zero, real_inner_self_eq_norm_sq] at h
  linarith

/-- **Six points.** If six points at distance `s` from the base point are at distance at least `2 s`
in pairs and have `cosh s ^ 2 ≤ cosh d` for the other distances, a point at distance at least `s`
from all of them is the base point or keeps a definite distance from it. -/
theorem eq_basePoint_or_le_cosh_dist {s : ℝ} (hs : 0 < s) (Q : Fin 3 → Bool → UpperHalfSpace)
    (hQ : ∀ i a, dist basePoint (Q i a) = s) (hop : ∀ i, 2 * s ≤ dist (Q i true) (Q i false))
    (hij : ∀ i j a b, i ≠ j → Real.cosh s ^ 2 ≤ Real.cosh (dist (Q i a) (Q j b)))
    {R : UpperHalfSpace} (hR : ∀ i a, s ≤ dist (Q i a) R) :
    R = basePoint ∨
      1 + 2 * Real.sinh s ^ 2 / (3 * Real.cosh s ^ 2) ≤ Real.cosh (dist basePoint R) := by
  have hsinh := Real.sinh_pos_iff.2 hs
  have hcosh := Real.cosh_pos s
  have hT : ∀ i a, toHyperboloid (Q i a) 0 = Real.cosh s := fun i a => by
    rw [toHyperboloid_zero_eq_cosh_dist, hQ]
  have hn : ∀ i a, ‖spatial (Q i a)‖ ^ 2 = Real.sinh s ^ 2 := fun i a => by
    rw [norm_spatial_sq, hT, Real.cosh_sq]
    ring
  set x : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => spatial (Q i true) with hx
  have hneg : ∀ i, spatial (Q i false) = -x i := fun i => by
    have h : Real.cosh (2 * s) ≤ Real.cosh (dist (Q i true) (Q i false)) := by
      rw [Real.cosh_le_cosh, abs_of_pos (by linarith), abs_of_nonneg dist_nonneg]
      exact hop i
    rw [cosh_dist_eq_sub_inner, hT, hT, Real.cosh_two_mul] at h
    have hsum : ‖x i + spatial (Q i false)‖ ^ 2 ≤ 0 := by
      rw [norm_add_sq_real, hx]
      simp only
      rw [hn, hn]
      nlinarith
    have := sq_eq_zero_iff.1 (le_antisymm hsum (sq_nonneg _))
    exact eq_neg_of_add_eq_zero_right (norm_eq_zero.1 this)
  have horth : ∀ i j, i ≠ j → ⟪x i, x j⟫ = 0 := fun i j hne => by
    have h₁ := hij i j true true hne
    have h₂ := hij i j true false hne
    rw [cosh_dist_eq_sub_inner, hT, hT] at h₁ h₂
    rw [hneg, inner_neg_right] at h₂
    have e₁ : ⟪x i, x j⟫ = ⟪spatial (Q i true), spatial (Q j true)⟫ := rfl
    have e₂ : ⟪spatial (Q i true), x j⟫ = ⟪x i, x j⟫ := rfl
    nlinarith
  have hon : Orthonormal ℝ fun i => (Real.sinh s)⁻¹ • x i := by
    refine ⟨fun i => ?_, fun i j hne => ?_⟩
    · have hxi : ‖x i‖ = Real.sinh s :=
        (pow_left_inj₀ (norm_nonneg _) hsinh.le two_ne_zero).1 (hn i true)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hsinh.le, hxi, inv_mul_cancel₀ hsinh.ne']
    · simp [inner_smul_left, inner_smul_right, horth i j hne]
  set y := spatial R
  set Y := toHyperboloid R 0 with hY
  have hY1 : 1 ≤ Y := by
    rw [hY, toHyperboloid_zero_eq_cosh_dist]
    exact Real.one_le_cosh _
  have hbound : ∀ i, ⟪x i, y⟫ ^ 2 ≤ (Real.cosh s * (Y - 1)) ^ 2 := fun i => by
    have h : ∀ a, Real.cosh s ≤ Real.cosh (dist (Q i a) R) := fun a => by
      rw [Real.cosh_le_cosh, abs_of_pos hs, abs_of_nonneg dist_nonneg]
      exact hR i a
    have h₁ := h true
    have h₂ := h false
    rw [cosh_dist_eq_sub_inner, hT] at h₁ h₂
    rw [hneg, inner_neg_left] at h₂
    apply sq_le_sq'
    · show -(Real.cosh s * (Y - 1)) ≤ ⟪x i, y⟫
      linarith
    · show ⟪spatial (Q i true), y⟫ ≤ Real.cosh s * (Y - 1)
      linarith
  let b := OrthonormalBasis.mk hon (by
    rw [← hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)])
  have hsum := b.sum_sq_norm_inner_right y
  simp only [b, OrthonormalBasis.coe_mk, inner_smul_left, conj_trivial, norm_mul, norm_inv,
    Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, ← Finset.mul_sum] at hsum
  rw [norm_spatial_sq, inv_mul_eq_iff_eq_mul₀ (by positivity)] at hsum
  have hle : Real.sinh s ^ 2 * (Y ^ 2 - 1) ≤ 3 * (Real.cosh s * (Y - 1)) ^ 2 := by
    rw [← hsum]
    refine (Finset.sum_le_sum fun i _ => hbound i).trans_eq ?_
    simp
  rcases eq_or_lt_of_le hY1 with hY0 | hY0
  · left
    rw [hY, toHyperboloid_zero_eq_cosh_dist] at hY0
    by_contra hne
    exact (Real.one_lt_cosh.2 (dist_pos.2 (Ne.symm hne)).ne').ne hY0
  · right
    rw [← toHyperboloid_zero_eq_cosh_dist, ← hY, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    have h3 : Real.sinh s ^ 2 * (Y + 1) ≤ 3 * Real.cosh s ^ 2 * (Y - 1) :=
      le_of_mul_le_mul_right (by linarith) (sub_pos.2 hY0)
    nlinarith

variable {𝒰 : Ultrafilter ℕ} {Γ : ℕ → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- In a free discrete group an element different from `1` has some power that moves a given
point further than a given distance. -/
theorem exists_lt_dist_pow_apply {Δ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ Δ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Δ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {δ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hδ : δ ∈ Δ) (h1 : δ ≠ 1) (o : UpperHalfSpace) (c : ℝ) :
    ∃ j : ℕ, c < dist ((δ ^ j) o) o := by
  by_contra! hall
  have hfin : IsOfFinOrder δ := by
    rw [← finite_powers]
    refine (hpd o c).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨pow_mem hδ k, (δ ^ k) o, ⟨o, mem_closedBall_self (dist_nonneg.trans (hall k)), rfl⟩,
      mem_closedBall.2 (hall k)⟩
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  obtain ⟨p, hp⟩ := exists_apply_eq_self_of_pow_eq_one hn hpow
  exact h1 (hfree δ hδ p hp)

/-- If the limits of orbit points of `o` are `o` or at distance at least `c` from it, then
eventually no element but `1` moves `o` by less than `c / 3`. -/
theorem exists_forall_le_dist_of_forall_limit
    (hfree : ∀ n, ∀ g ∈ Γ n, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ n (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ n ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {o : UpperHalfSpace} {c : ℝ} (hc : 0 < c)
    (hlim : ∀ (δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace) (R : UpperHalfSpace),
      (∀ᶠ n in 𝒰, δ n ∈ Γ n) → Tendsto (fun n => δ n o) 𝒰 (𝓝 R) → R = o ∨ c ≤ dist R o) :
    ∀ᶠ n in 𝒰, ∀ δ ∈ Γ n, δ ≠ 1 → c / 3 ≤ dist (δ o) o := by
  classical
  by_contra hno
  rw [← Ultrafilter.eventually_not] at hno
  push Not at hno
  have key : ∀ n, ∃ δ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      (∃ ε ∈ Γ n, ε ≠ 1 ∧ dist (ε o) o < c / 3) →
        δ ∈ Γ n ∧ c / 3 ≤ dist (δ o) o ∧ dist (δ o) o ≤ 2 * c / 3 := fun n => by
    by_cases h : ∃ ε ∈ Γ n, ε ≠ 1 ∧ dist (ε o) o < c / 3
    · obtain ⟨ε, hε, h1, hd⟩ := h
      have hex : ∃ j : ℕ, c / 3 < dist ((ε ^ j) o) o :=
        exists_lt_dist_pow_apply (hfree n) (hpd n) hε h1 o _
      refine ⟨ε ^ Nat.find hex, fun _ => ⟨pow_mem hε _, (Nat.find_spec hex).le, ?_⟩⟩
      obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
        refine ⟨Nat.find hex - 1, (Nat.succ_pred_eq_of_pos ?_).symm⟩
        refine Nat.pos_of_ne_zero fun h0 => ?_
        have hs := Nat.find_spec hex
        rw [h0] at hs
        simp at hs
        linarith
      have hmin : dist ((ε ^ j) o) o ≤ c / 3 :=
        not_lt.1 (Nat.find_min hex (by omega))
      rw [hj, pow_succ', IsometryEquiv.mul_apply]
      have h2 := dist_triangle (ε ((ε ^ j) o)) (ε o) o
      rw [ε.dist_eq] at h2
      linarith
    · exact ⟨1, fun h' => absurd h' h⟩
  choose δ hδ using key
  have hev : ∀ᶠ n in 𝒰, δ n ∈ Γ n ∧ c / 3 ≤ dist (δ n o) o ∧ dist (δ n o) o ≤ 2 * c / 3 :=
    hno.mono fun n hn => hδ n hn
  obtain ⟨g, hg⟩ := exists_tendsto_isometry (hev.mono fun n hn => hn.2.2)
  have hd : Tendsto (fun n => dist (δ n o) o) 𝒰 (𝓝 (dist (g o) o)) :=
    (hg o).dist tendsto_const_nhds
  have h₁ := ge_of_tendsto hd (hev.mono fun n hn => hn.2.1)
  have h₂ := le_of_tendsto hd (hev.mono fun n hn => hn.2.2)
  rcases hlim δ (g o) (hev.mono fun n hn => hn.1) (hg o) with h | h
  · rw [h, dist_self] at h₁
    linarith
  · linarith

/-- Free discrete groups without small elements at one point have none at any point. -/
theorem exists_forall_le_dist_of_one (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (hfree : ∀ n, ∀ g ∈ Γ n, ∀ p : UpperHalfSpace, g p = p → g = 1) {o : UpperHalfSpace} {c : ℝ}
    (hc : 0 < c) (ho : ∀ᶠ n in 𝒰, ∀ δ ∈ Γ n, δ ≠ 1 → c ≤ dist (δ o) o) (p : UpperHalfSpace) :
    ∃ c' > 0, ∀ᶠ n in 𝒰, ∀ δ ∈ Γ n, δ ≠ 1 → c' ≤ dist (δ p) p := by
  classical
  by_contra hno
  push Not at hno
  have hsmall : ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ δ ∈ Γ n, δ ≠ 1 ∧ dist (δ p) p < ε := fun ε hε =>
    hno ε hε
  have key : ∀ n, ∃ δ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      (∃ ε ∈ Γ n, ε ≠ 1) → δ ∈ Γ n ∧ δ ≠ 1 ∧
        ∀ ε ∈ Γ n, ε ≠ 1 → dist (δ p) p ≤ dist (ε p) p + 1 / (n + 1) := fun n => by
    by_cases h : ∃ ε ∈ Γ n, ε ≠ 1
    · have hne : ((fun ε : UpperHalfSpace ≃ᵢ UpperHalfSpace => dist (ε p) p) ''
          {ε | ε ∈ Γ n ∧ ε ≠ 1}).Nonempty := h.elim fun ε hε => ⟨_, ε, hε, rfl⟩
      obtain ⟨_, ⟨δ, hδ, rfl⟩, hlt⟩ :=
        Real.lt_sInf_add_pos hne (show (0 : ℝ) < 1 / (n + 1) by positivity)
      refine ⟨δ, fun _ => ⟨hδ.1, hδ.2, fun ε hε h1 => hlt.le.trans (add_le_add ?_ le_rfl)⟩⟩
      exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩ ⟨ε, ⟨hε, h1⟩, rfl⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose δ hδ using key
  have hev : ∀ᶠ n in 𝒰, δ n ∈ Γ n ∧ δ n ≠ 1 := (hsmall 1 one_pos).mono fun n hn =>
    have hn' := hδ n (hn.imp fun ε h => ⟨h.1, h.2.1⟩)
    ⟨hn'.1, hn'.2.1⟩
  -- the displacement of `p` tends to zero, so a limit fixes `p`
  have hto0 : Tendsto (fun n => dist (δ n p) p) 𝒰 (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun e he => Eventually.of_forall fun n => he.trans_le dist_nonneg, fun e he => ?_⟩
    filter_upwards [hsmall (e / 2) (half_pos he),
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left h𝒰
        (Iio_mem_nhds (half_pos he))] with n ⟨ε, hε, h1, hlt⟩ hn
    have hle := (hδ n ⟨ε, hε, h1⟩).2.2 ε hε h1
    have hn' : 1 / ((n : ℝ) + 1) < e / 2 := hn
    linarith
  obtain ⟨g, hg⟩ := exists_tendsto_isometry (δ := δ) (o := p)
    ((hto0.eventually_lt_const one_pos).mono fun n hn => hn.le)
  have hgp : g p = p :=
    dist_eq_zero.1 (tendsto_nhds_unique ((hg p).dist tendsto_const_nhds) hto0)
  have hpow : ∀ (j : ℕ) (q : UpperHalfSpace),
      Tendsto (fun n => (δ n ^ j) q) 𝒰 (𝓝 ((g ^ j) q)) := fun j => by
    induction j with
    | zero => exact fun q => by simp
    | succ j ih =>
      intro q
      simp only [pow_succ, IsometryEquiv.mul_apply]
      exact (tendsto_apply_of_tendsto ih (g q)).comp (tendsto_id.prodMk (hg q))
  -- two powers of the limit move `o` to nearby points
  have hball : ∀ j : ℕ, (g ^ j) o ∈ closedBall p (dist o p) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [mem_closedBall] at ih ⊢
      rw [pow_succ', IsometryEquiv.mul_apply]
      conv_lhs => rw [← hgp]
      rwa [g.dist_eq]
  obtain ⟨q, -, φ, hφ, hq⟩ :=
    (isCompact_closedBall p (dist o p)).tendsto_subseq (x := fun j : ℕ => (g ^ j) o) hball
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hq (c / 2) (half_pos hc)
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  obtain ⟨m, hm⟩ : ∃ m, φ (N + 1) = φ N + m := Nat.exists_eq_add_of_le hlt.le
  have hm0 : 0 < m := by omega
  have hmc : dist ((g ^ m) o) o < c := by
    rw [← (g ^ φ N).dist_eq, ← IsometryEquiv.mul_apply, ← pow_add, ← hm]
    have h₁ : dist ((g ^ φ (N + 1)) o) q < c / 2 := hN (N + 1) (Nat.le_succ N)
    have h₂ : dist ((g ^ φ N) o) q < c / 2 := hN N le_rfl
    linarith [dist_triangle_right ((g ^ φ (N + 1)) o) ((g ^ φ N) o) q]
  have hfalse : ∀ᶠ _ in (𝒰 : Filter ℕ), False := by
    filter_upwards [hev, ho, (hpow m o) (ball_mem_nhds _ (sub_pos.2 hmc))]
      with n ⟨hmem, hne⟩ hn hball'
    have hone : δ n ^ m = 1 := by
      by_contra h1
      have h₁ := hn _ (pow_mem hmem m) h1
      have h₂ : dist ((δ n ^ m) o) ((g ^ m) o) < c - dist ((g ^ m) o) o := hball'
      linarith [dist_triangle ((δ n ^ m) o) ((g ^ m) o) o]
    obtain ⟨r, hr⟩ := exists_apply_eq_self_of_pow_eq_one hm0 hone
    exact hne (hfree n _ hmem r hr)
  obtain ⟨n, hn⟩ := hfalse.exists
  exact hn

end Hyperbolic

end
