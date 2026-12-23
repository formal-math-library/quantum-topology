/-
The class of a lasso about a puncture does not depend on the lasso.
-/
import Canon.Lemmas.BraidGroup.PairLoop
import Canon.Lemmas.FundamentalGroup.ConjLoop

/-!
# The class of a lasso about a puncture does not depend on the lasso

Let the punctures `P` of the unit disc be real, `p` one of them inside the open disc, and `d₁`,
`d₂` two points of the punctured disc, `d₂` on the unit circle.  A lasso about `p` is a loop `ξ`
at `d₁` that avoids `d₂`, stays in the union of the open lower half plane and a disc about `p`
that holds no other puncture, and for which the loop of pairs `{ξ, d₂}` is sent to `q` by the
winding homomorphism.  In Bigelow's presentation of the fundamental group of the space of pairs
of points of the punctured disc the generator that belongs to `p` is the class of such a loop of
pairs; this file proves that the class does not depend on the lasso.

The region of the lassos about `p` (`BraidGroup.lassoRegion`), without `p` and `d₂`, is
star-shaped about `p`.  A lasso is pushed along the radii from `p` onto a small circle about
`p`, its base point moving along a radius that does not depend on the lasso; on the circle it is
a loop that turns once, by the value of the winding homomorphism, and any two such loops are
joined by interpolating their angles.

## Main results

* `Path.Homotopic.of_three_squares`: two loops are homotopic if they are freely homotopic, with
  the same track of the base point, to two loops that are homotopic.
* `BraidGroup.exists_lift_of_im_neg_or_norm_lt`: a lasso about `p` winds once about `p`.
* `BraidGroup.fromPath_pairPathPoint_eq_of_im_neg_or_norm_lt`: two lassos about the same puncture
  give the same class.
-/

open unitInterval

/-- Two loops `p`, `p'` at `a` are homotopic if there are three maps of the square: `F` and `F'`
start at `p` and `p'`, move the base point along one and the same path, and end at two loops that
`G` joins with the base point fixed. -/
theorem Path.Homotopic.of_three_squares {Z : Type*} [TopologicalSpace Z] {a : Z}
    (p p' : Path a a) (F F' G : C(I × I, Z)) (hF0 : ∀ s, F (0, s) = p s)
    (hF0' : ∀ s, F' (0, s) = p' s) (hFl : ∀ u, F' (u, 0) = F (u, 0))
    (hFr : ∀ u, F (u, 1) = F (u, 0)) (hFr' : ∀ u, F' (u, 1) = F' (u, 0))
    (hG0 : ∀ s, G (0, s) = F (1, s)) (hG1 : ∀ s, G (1, s) = F' (1, s))
    (hGl : ∀ u, G (u, 0) = F (1, 0)) (hGr : ∀ u, G (u, 1) = F (1, 0)) : p.Homotopic p' := by
  let γ : Path a (F (1, 0)) :=
    ⟨⟨fun u => F (u, 0), by fun_prop⟩, by simp only [hF0, p.source], rfl⟩
  let q : Path (F (1, 0)) (F (1, 0)) := ⟨⟨fun s => F (1, s), by fun_prop⟩, rfl, hFr 1⟩
  let q' : Path (F (1, 0)) (F (1, 0)) :=
    ⟨⟨fun s => F' (1, s), by fun_prop⟩, hFl 1, (hFr' 1).trans (hFl 1)⟩
  have hp : (γ.trans q).Homotopic (p.trans γ) :=
    Path.Homotopic.of_square F γ q p γ (fun _ => rfl) (fun _ => rfl) (fun s => (hF0 s).symm)
      fun u => (hFr u).symm
  have hp' : (γ.trans q').Homotopic (p'.trans γ) :=
    Path.Homotopic.of_square F' γ q' p' γ (fun u => (hFl u).symm) (fun _ => rfl)
      (fun s => (hF0' s).symm) fun u => ((hFr' u).trans (hFl u)).symm
  have hq : q.Homotopic q' :=
    ⟨{ toContinuousMap := G
       map_zero_left := hG0
       map_one_left := hG1
       prop' := fun u s hs => by
         rcases hs with rfl | rfl
         · exact hGl u
         · exact (hGr u).trans (hFr 1).symm }⟩
  have h1 : (p.trans γ).Homotopic (p'.trans γ) :=
    hp.symm.trans ((Path.Homotopic.hcomp (Path.Homotopic.refl γ) hq).trans hp')
  have key : ∀ r : Path a a, r.Homotopic ((r.trans γ).trans γ.symm) := fun r =>
    Path.Homotopic.trans ⟨(Path.Homotopy.transRefl r).symm⟩
      ((Path.Homotopic.hcomp (Path.Homotopic.refl r) ⟨Path.Homotopy.reflTransSymm γ⟩).trans
        ⟨(Path.Homotopy.transAssoc r γ γ.symm).symm⟩)
  exact (key p).trans ((Path.Homotopic.hcomp h1 (Path.Homotopic.refl _)).trans (key p').symm)

namespace BraidGroup

/-- The region of the lassos about the puncture `p`: the points of the closed unit disc, other
than `d₂` and `p`, that lie below the real axis or at distance less than `R` from `p`. -/
def lassoRegion (p d₂ : ℂ) (R : ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ z ≠ d₂ ∧ z ≠ p ∧ (z.im < 0 ∨ ‖z - p‖ < R)}

variable {P : Finset ℂ} {p d₂ : ℂ} {R : ℝ}

/-- If the punctures are real and the disc of radius `R` about `p` holds no other puncture, the
region of the lassos about `p` lies in the punctured disc. -/
theorem lassoRegion_subset (hP : ∀ p' ∈ P, p'.im = 0) (hR : ∀ p' ∈ P, p' ≠ p → R ≤ ‖p' - p‖) :
    lassoRegion p d₂ R ⊆ puncturedDisc P := by
  rintro z ⟨hz1, -, hzp, hz⟩
  refine ⟨by rwa [Metric.mem_closedBall, dist_zero_right], fun hzP => ?_⟩
  rcases hz with hz | hz
  · rw [hP z (Finset.mem_coe.1 hzP)] at hz
    exact lt_irrefl _ hz
  · exact absurd hz (not_lt.2 (hR z (Finset.mem_coe.1 hzP) hzp))

/-- For a real puncture `p` inside the open unit disc and `d₂` on the unit circle, the region of
the lassos about `p` is star-shaped about `p`: it contains the segment from any of its points
towards `p`, without `p`. -/
theorem add_mul_sub_mem_lassoRegion (hp : p.im = 0) (hp1 : ‖p‖ < 1) (hd₂ : ‖d₂‖ = 1) {z : ℂ}
    (hz : z ∈ lassoRegion p d₂ R) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    p + t * (z - p) ∈ lassoRegion p d₂ R := by
  obtain ⟨hz1, hzd, hzp, hz⟩ := hz
  have hform : p + t * (z - p) = ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * z := by
    push_cast
    ring
  have hnorm : ‖p + t * (z - p)‖ ≤ (1 - t) * ‖p‖ + t * ‖z‖ := by
    rw [hform]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real (1 - t), Complex.norm_real t,
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t), Real.norm_of_nonneg ht0.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [norm_nonneg p]
  · intro hd
    rcases eq_or_lt_of_le ht1 with h1 | h1
    · rw [h1] at hd
      exact hzd (by simpa using hd)
    · have h2 : ‖p + t * (z - p)‖ < 1 := by nlinarith
      rw [hd, hd₂] at h2
      exact lt_irrefl _ h2
  · intro h0
    have h3 : (t : ℂ) * (z - p) = 0 := by simpa using h0
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact ht0.ne' (by exact_mod_cast h4)
    · exact hzp (sub_eq_zero.1 h4)
  · rcases hz with hz | hz
    · left
      have : (p + t * (z - p)).im = t * z.im := by simp [hp]
      rw [this]
      exact mul_neg_of_pos_of_neg ht0 hz
    · right
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      nlinarith [norm_nonneg (z - p)]

/-- For `d₂` on the unit circle, the region of the lassos about `p` contains the small circles
about `p`. -/
theorem mem_lassoRegion_of_norm_sub (hd₂ : ‖d₂‖ = 1) {ε : ℝ} (h0 : 0 < ε) (hR : ε < R)
    (h1 : ε < 1 - ‖p‖) {w : ℂ} (hw : ‖w - p‖ = ε) : w ∈ lassoRegion p d₂ R := by
  have hw1 : ‖w‖ < 1 := by
    have h2 : ‖w‖ ≤ ‖w - p‖ + ‖p‖ := by simpa using norm_add_le (w - p) p
    rw [hw] at h2
    linarith
  refine ⟨hw1.le, fun hd => ?_, fun hj => ?_, Or.inr (by rw [hw]; exact hR)⟩
  · rw [hd, hd₂] at hw1
    exact lt_irrefl _ hw1
  · rw [hj, sub_self, norm_zero] at hw
    exact h0.ne hw

/-- Shrinking a loop of the region of the lassos towards `p`: a map of the square into the region
that moves every point of the loop along its radius from `p` to the circle of radius `ε` about
`p`, for `ε` at most the distance of the loop from `p`. -/
theorem exists_shrink_lassoRegion (hp : p.im = 0) (hp1 : ‖p‖ < 1) (hd₂ : ‖d₂‖ = 1) {ε : ℝ}
    (ζ : C(I, ℂ)) (hζ : ∀ s, ζ s ∈ lassoRegion p d₂ R) (hε0 : 0 < ε)
    (hε : ∀ s, ε ≤ ‖ζ s - p‖) :
    ∃ F : C(I × I, lassoRegion p d₂ R), ∀ u s, (F (u, s) : ℂ) =
      p + ((1 - (u : ℝ) + u * (ε / ‖ζ s - p‖) : ℝ) : ℂ) * (ζ s - p) := by
  have hpos : ∀ s, 0 < ‖ζ s - p‖ := fun s => lt_of_lt_of_le hε0 (hε s)
  have hmem : ∀ x : I × I,
      p + ((1 - (x.1 : ℝ) + x.1 * (ε / ‖ζ x.2 - p‖) : ℝ) : ℂ) * (ζ x.2 - p) ∈
        lassoRegion p d₂ R := by
    intro x
    have h1 : ε / ‖ζ x.2 - p‖ ≤ 1 := (div_le_one (hpos x.2)).2 (hε x.2)
    have h0 : 0 < ε / ‖ζ x.2 - p‖ := div_pos hε0 (hpos x.2)
    have hu0 := x.1.2.1
    have hu1 := x.1.2.2
    refine add_mul_sub_mem_lassoRegion hp hp1 hd₂ (hζ x.2) ?_ ?_
    · rcases eq_or_lt_of_le hu0 with e | e
      · rw [← e]
        norm_num
      · nlinarith
    · nlinarith
  refine ⟨⟨fun x => ⟨_, hmem x⟩, Continuous.subtype_mk ?_ _⟩, fun u s => rfl⟩
  have hc : Continuous fun x : I × I => ε / ‖ζ x.2 - p‖ :=
    continuous_const.div (by fun_prop) fun x => (hpos x.2).ne'
  fun_prop

/-- Turning one loop of a small circle about `p` into another: a map of the square into the
region of the lassos that interpolates between the angles `θ` and `θ'`. -/
theorem exists_turn_lassoRegion (hd₂ : ‖d₂‖ = 1) {ε : ℝ} (hε0 : 0 < ε) (hεR : ε < R)
    (hε1 : ε < 1 - ‖p‖) (θ θ' : C(I, ℝ)) :
    ∃ G : C(I × I, lassoRegion p d₂ R), ∀ u s, (G (u, s) : ℂ) =
      p + ε * Complex.exp (((1 - (u : ℝ)) * θ s + u * θ' s : ℝ) * Complex.I) := by
  refine ⟨⟨fun x => ⟨p + ε * Complex.exp
    (((1 - (x.1 : ℝ)) * θ x.2 + x.1 * θ' x.2 : ℝ) * Complex.I),
    mem_lassoRegion_of_norm_sub hd₂ hε0 hεR hε1 ?_⟩, Continuous.subtype_mk ?_ _⟩, fun u s => rfl⟩
  · rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hε0.le]
  · fun_prop

/-- A lasso about the real puncture `p` has a continuous logarithm of its difference with `p`
that starts at the principal logarithm and whose ends differ by `2πi`: the lasso winds once
counterclockwise about `p`. -/
theorem exists_lift_of_im_neg_or_norm_lt (P : Finset ℂ) (hP : ∀ p ∈ P, p.im = 0) (p : ℂ)
    (hp : p ∈ P) (d₁ d₂ : puncturedDisc P) (r : ℝ) (hgap : ∀ p' ∈ P, p' ≠ p → r ≤ ‖p' - p‖)
    (ξ : Path d₁ d₁) (h : ∀ s, ξ s ≠ d₂) (hreg : ∀ s, (ξ s : ℂ).im < 0 ∨ ‖(ξ s : ℂ) - p‖ < r)
    (c₀ : UnorderedConfigTwo (puncturedDisc P)) (γ : Path c₀ c₀)
    (hγ : ∀ s, γ s = pairPathPoint ξ.toContinuousMap d₂ h s)
    (hφ : windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      LKMonomial.q) :
    ∃ L : C(I, ℂ), (∀ s, Complex.exp (L s) = (ξ s : ℂ) - p) ∧
      L 0 = Complex.log (d₁ - p) ∧ L 1 = L 0 + 2 * Real.pi * Complex.I := by
  classical
  have hξc : Continuous fun s : I => (ξ s : ℂ) := continuous_subtype_val.comp ξ.continuous
  have hne : ∀ (z : puncturedDisc P), ∀ p' ∈ P, (z : ℂ) - p' ≠ 0 := fun z p' hp' h0 =>
    z.2.2 (by rw [sub_eq_zero.1 h0]; exact hp')
  -- a logarithm of the loop about `p`
  obtain ⟨L₀, hL₀⟩ := exists_lift_of_continuous
    ⟨fun s => ⟨(ξ s : ℂ) - p, hne (ξ s) _ hp⟩, (hξc.sub continuous_const).subtype_mk _⟩
  have hL₀' : ∀ s, Complex.exp (L₀ s) = (ξ s : ℂ) - p := hL₀
  obtain ⟨m, hm⟩ : ∃ m : ℤ, L₀ 1 = L₀ 0 + m * (2 * Real.pi * Complex.I) := by
    apply Complex.exp_eq_exp_iff_exists_int.1
    rw [hL₀' 1, hL₀' 0, ξ.source, ξ.target]
  -- closed logarithms about the other punctures
  have hother : ∀ p' ∈ P, p' ≠ p → ∃ L : C(I, ℂ),
      (∀ s, Complex.exp (L s) = ((ξ s : ℂ) - p') * ((d₂ : ℂ) - p')) ∧ L 1 = L 0 := by
    intro p' hp' hpp'
    have hd : p.re - p'.re ≠ 0 := fun e =>
      hpp' (Complex.ext (sub_eq_zero.1 e).symm ((hP p' hp').trans (hP p hp).symm))
    have hnorm : ‖p' - p‖ = |p'.re - p.re| := by
      have e : p' - p = ((p'.re - p.re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [hP p' hp', hP p hp])
      rw [e, Complex.norm_real, Real.norm_eq_abs]
    have hmem : ∀ s : I, ((p.re - p'.re : ℝ) : ℂ) * ((ξ s : ℂ) - p') ∈ Complex.slitPlane := by
      intro s
      rw [Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re,
        Complex.sub_im, hP p' hp', sub_zero]
      rcases hreg s with hs | hs
      · exact Or.inr (mul_ne_zero hd hs.ne)
      · left
        have h1 : |(ξ s : ℂ).re - p.re| < |p'.re - p.re| := by
          have h2 := Complex.abs_re_le_norm ((ξ s : ℂ) - p)
          rw [Complex.sub_re] at h2
          exact lt_of_le_of_lt h2 (lt_of_lt_of_le hs ((hgap p' hp' hpp').trans_eq hnorm))
        rw [abs_sub_comm p'.re p.re] at h1
        rcases lt_or_gt_of_ne hd with hneg | hpos
        · rw [abs_of_neg hneg] at h1
          have h3 := abs_lt.1 h1
          nlinarith
        · rw [abs_of_pos hpos] at h1
          have h3 := abs_lt.1 h1
          nlinarith
    refine ⟨⟨fun s => Complex.log (((p.re - p'.re : ℝ) : ℂ) * ((ξ s : ℂ) - p')) +
      Complex.log (((d₂ : ℂ) - p') / ((p.re - p'.re : ℝ) : ℂ)),
      (Continuous.clog (continuous_const.mul (hξc.sub continuous_const)) hmem).add
        continuous_const⟩, fun s => ?_, ?_⟩
    · have hc : ((p.re - p'.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
      rw [ContinuousMap.coe_mk, Complex.exp_add,
        Complex.exp_log (Complex.slitPlane_ne_zero (hmem s)),
        Complex.exp_log (div_ne_zero (hne d₂ _ hp') hc)]
      field_simp
    · simp only [ContinuousMap.coe_mk, ξ.source, ξ.target]
  -- the exponent of `q` is the number of turns about `p`
  obtain ⟨U, hU, hU1⟩ := exists_lift_prod P
    (fun p' s => ((ξ s : ℂ) - p') * ((d₂ : ℂ) - p')) (fun p' => if p' = p then m else 0) (by
      intro p' hp'
      by_cases hpp' : p' = p
      · subst hpp'
        refine ⟨⟨fun s => L₀ s + Complex.log ((d₂ : ℂ) - p'), by fun_prop⟩, fun s => ?_, ?_⟩
        · rw [ContinuousMap.coe_mk, Complex.exp_add, hL₀' s, Complex.exp_log (hne d₂ _ hp)]
        · simp only [ContinuousMap.coe_mk, hm, if_true]
          ring
      · obtain ⟨L, hL, hL1⟩ := hother p' hp' hpp'
        exact ⟨L, hL, by rw [hL1, if_neg hpp']; simp⟩)
  obtain ⟨V, hV⟩ := exists_lift_of_continuous
    ((discriminant P).comp (pairPathPoint ξ.toContinuousMap d₂ h))
  have hV' : ∀ s, Complex.exp (V s) = ((ξ s : ℂ) - (d₂ : ℂ)) ^ 2 := fun s => hV s
  obtain ⟨b, hb⟩ : ∃ b : ℤ, V 1 = V 0 + b * (2 * Real.pi * Complex.I) := by
    apply Complex.exp_eq_exp_iff_exists_int.1
    rw [hV' 1, hV' 0, ξ.source, ξ.target]
  have key := windingHom_eq_ofAdd_of_lifts P c₀ γ ξ.toContinuousMap (.const I d₂) h hγ U V
    (∑ p' ∈ P, if p' = p then m else 0) b hU hU1 hV' (by rw [hb]; ring)
  rw [Finset.sum_ite_eq' P p fun _ => m, if_pos hp] at key
  have hm1 : m = 1 := by
    have h2 := key.symm.trans hφ
    exact congrArg Prod.fst (Multiplicative.ofAdd.injective h2)
  subst hm1
  refine ⟨⟨fun s => L₀ s - L₀ 0 + Complex.log (d₁ - p), by fun_prop⟩, fun s => ?_, ?_, ?_⟩
  · have h0 : (d₁ : ℂ) - p ≠ 0 := hne d₁ _ hp
    rw [ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_sub, hL₀' s, hL₀' 0, ξ.source,
      Complex.exp_log h0]
    exact div_mul_cancel₀ _ h0
  · simp only [ContinuousMap.coe_mk, sub_self, zero_add]
  · simp only [ContinuousMap.coe_mk, hm, Int.cast_one, one_mul]
    ring

/-- Any two lassos about the same real puncture `p` give the same class: for loops `ξ`, `ξ'` at
`d₁` that avoid `d₂`, stay in the union of the open lower half plane and a disc about `p` holding
no other puncture, and whose loops of pairs `{ξ, d₂}`, `{ξ', d₂}` are sent to `q` by the winding
homomorphism, the two loops of pairs are homotopic. -/
theorem fromPath_pairPathPoint_eq_of_im_neg_or_norm_lt (P : Finset ℂ) (hP : ∀ p ∈ P, p.im = 0)
    (p : ℂ) (hp : p ∈ P) (hp1 : ‖p‖ < 1) (d₁ d₂ : puncturedDisc P) (hd₂ : ‖(d₂ : ℂ)‖ = 1)
    (r r' : ℝ) (hr : 0 < r)
    (hgap : ∀ p' ∈ P, p' ≠ p → r ≤ ‖p' - p‖) (hgap' : ∀ p' ∈ P, p' ≠ p → r' ≤ ‖p' - p‖)
    (ξ ξ' : Path d₁ d₁) (h : ∀ s, ξ s ≠ d₂) (h' : ∀ s, ξ' s ≠ d₂)
    (hreg : ∀ s, (ξ s : ℂ).im < 0 ∨ ‖(ξ s : ℂ) - p‖ < r)
    (hreg' : ∀ s, (ξ' s : ℂ).im < 0 ∨ ‖(ξ' s : ℂ) - p‖ < r')
    (c₀ : UnorderedConfigTwo (puncturedDisc P)) (γ γ' : Path c₀ c₀)
    (hγ : ∀ s, γ s = pairPathPoint ξ.toContinuousMap d₂ h s)
    (hγ' : ∀ s, γ' s = pairPathPoint ξ'.toContinuousMap d₂ h' s)
    (hφ : windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      LKMonomial.q)
    (hφ' : windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) =
      LKMonomial.q) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') := by
  obtain ⟨L, hL, hL0, hL1⟩ :=
    exists_lift_of_im_neg_or_norm_lt P hP p hp d₁ d₂ r hgap ξ h hreg c₀ γ hγ hφ
  obtain ⟨L', hL', hL0', hL1'⟩ :=
    exists_lift_of_im_neg_or_norm_lt P hP p hp d₁ d₂ r' hgap' ξ' h' hreg' c₀ γ' hγ' hφ'
  set R : ℝ := max r r' with hR
  have hRgap : ∀ p' ∈ P, p' ≠ p → R ≤ ‖p' - p‖ := fun p' hp' hpp' =>
    max_le (hgap p' hp' hpp') (hgap' p' hp' hpp')
  have hreg_of : ∀ (ζ : Path d₁ d₁) (ρ : ℝ), ρ ≤ R → (∀ s, ζ s ≠ d₂) →
      (∀ s, (ζ s : ℂ).im < 0 ∨ ‖(ζ s : ℂ) - p‖ < ρ) →
      ∀ s, (ζ s : ℂ) ∈ lassoRegion p d₂ R := by
    intro ζ ρ hρ hζ hζreg s
    refine ⟨?_, fun e => hζ s (Subtype.ext e), fun e => (ζ s).2.2 (by rw [e]; exact hp), ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using (ζ s).2.1
    · exact (hζreg s).imp id fun h1 => lt_of_lt_of_le h1 hρ
  have hmem := hreg_of ξ r (le_max_left _ _) h hreg
  have hmem' := hreg_of ξ' r' (le_max_right _ _) h' hreg'
  -- a radius below both loops
  have hpos : ∀ ζ : Path d₁ d₁, ∃ δ > 0, ∀ s, δ ≤ ‖(ζ s : ℂ) - p‖ := by
    intro ζ
    have hc : Continuous fun s : I => ‖(ζ s : ℂ) - p‖ :=
      ((continuous_subtype_val.comp ζ.continuous).sub continuous_const).norm
    obtain ⟨s₀, -, hs₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun e => (ζ s₀).2.2 (by rw [e]; exact hp)),
      fun s => hs₀ (Set.mem_univ s)⟩
  obtain ⟨δ, hδ0, hδ⟩ := hpos ξ
  obtain ⟨δ', hδ0', hδ'⟩ := hpos ξ'
  have hp0 : p.im = 0 := hP p hp
  have hpj : 0 < 1 - ‖p‖ := sub_pos.2 hp1
  have hR0 : 0 < R := lt_of_lt_of_le hr (le_max_left _ _)
  obtain ⟨ε, hε0, hεδ, hεδ', hεR, hε1⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ε ≤ δ' ∧ ε < R ∧ ε < 1 - ‖p‖ := by
    have hm := lt_min (lt_min hδ0 hδ0') (lt_min hR0 hpj)
    have h1 := min_le_left (min δ δ') (min R (1 - ‖p‖))
    have h2 := min_le_right (min δ δ') (min R (1 - ‖p‖))
    exact ⟨min (min δ δ') (min R (1 - ‖p‖)) / 2, half_pos hm,
      by linarith [min_le_left δ δ'], by linarith [min_le_right δ δ'],
      by linarith [min_le_left R (1 - ‖p‖)], by linarith [min_le_right R (1 - ‖p‖)]⟩
  -- the three squares
  obtain ⟨F, hF⟩ := exists_shrink_lassoRegion (R := R) hp0 hp1 hd₂
    ⟨fun s => (ξ s : ℂ), continuous_subtype_val.comp ξ.continuous⟩ hmem hε0
    fun s => hεδ.trans (hδ s)
  obtain ⟨F', hF'⟩ := exists_shrink_lassoRegion (R := R) hp0 hp1 hd₂
    ⟨fun s => (ξ' s : ℂ), continuous_subtype_val.comp ξ'.continuous⟩ hmem' hε0
    fun s => hεδ'.trans (hδ' s)
  obtain ⟨G, hG⟩ := exists_turn_lassoRegion (p := p) hd₂ hε0 hεR hε1
    ⟨fun s => (L s).im, by fun_prop⟩ ⟨fun s => (L' s).im, by fun_prop⟩
  simp only [ContinuousMap.coe_mk] at hF hF' hG
  -- polar form of the loops
  have hpolar : ∀ (ζ : Path d₁ d₁) (Λ : C(I, ℂ)),
      (∀ s, Complex.exp (Λ s) = (ζ s : ℂ) - p) → ∀ s,
      (ζ s : ℂ) - p = ‖(ζ s : ℂ) - p‖ * Complex.exp (((Λ s).im : ℝ) * Complex.I) := by
    intro ζ Λ hΛ s
    rw [← hΛ s, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  -- the loops in the region
  have ha : (d₁ : ℂ) ∈ lassoRegion p d₂ R := by
    have h0 := hmem 0
    rwa [ξ.source] at h0
  let a : lassoRegion p d₂ R := ⟨d₁, ha⟩
  let q : Path a a :=
    ⟨⟨fun s => ⟨ξ s, hmem s⟩, (continuous_subtype_val.comp ξ.continuous).subtype_mk _⟩,
      Subtype.ext (show (ξ 0 : ℂ) = d₁ from congrArg Subtype.val ξ.source),
      Subtype.ext (show (ξ 1 : ℂ) = d₁ from congrArg Subtype.val ξ.target)⟩
  let q' : Path a a :=
    ⟨⟨fun s => ⟨ξ' s, hmem' s⟩, (continuous_subtype_val.comp ξ'.continuous).subtype_mk _⟩,
      Subtype.ext (show (ξ' 0 : ℂ) = d₁ from congrArg Subtype.val ξ'.source),
      Subtype.ext (show (ξ' 1 : ℂ) = d₁ from congrArg Subtype.val ξ'.target)⟩
  have hG0 : ∀ s, G (0, s) = F (1, s) := by
    intro s
    refine Subtype.ext ?_
    rw [hG, hF]
    have e := hpolar ξ L hL s
    have hρ : ‖(ξ s : ℂ) - p‖ ≠ 0 := (lt_of_lt_of_le hδ0 (hδ s)).ne'
    generalize ‖(ξ s : ℂ) - p‖ = ρ at e hρ ⊢
    rw [e]
    have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, one_mul, zero_mul, add_zero,
      sub_self, zero_add]
    push_cast
    field_simp
  have hG1 : ∀ s, G (1, s) = F' (1, s) := by
    intro s
    refine Subtype.ext ?_
    rw [hG, hF']
    have e := hpolar ξ' L' hL' s
    have hρ : ‖(ξ' s : ℂ) - p‖ ≠ 0 := (lt_of_lt_of_le hδ0' (hδ' s)).ne'
    generalize ‖(ξ' s : ℂ) - p‖ = ρ at e hρ ⊢
    rw [e]
    have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ
    simp only [Set.Icc.coe_one, one_mul, zero_mul, sub_self, zero_add]
    push_cast
    field_simp
  have hL0eq : L' 0 = L 0 := hL0'.trans hL0.symm
  have hGl : ∀ u, G (u, 0) = F (1, 0) := by
    intro u
    rw [← hG0 0]
    refine Subtype.ext ?_
    have h2 : (1 - (u : ℝ)) * (L 0).im + u * (L 0).im = (L 0).im := by ring
    have h3 : (1 - ((0 : I) : ℝ)) * (L 0).im + ((0 : I) : ℝ) * (L 0).im = (L 0).im := by
      simp only [Set.Icc.coe_zero]
      ring
    rw [hG, hG, hL0eq, h2, h3]
  have hGr : ∀ u, G (u, 1) = F (1, 0) := by
    intro u
    rw [← hG0 0]
    refine Subtype.ext ?_
    have h1 : (L 1).im = (L 0).im + 2 * Real.pi := by
      rw [hL1]
      simp
    have h1' : (L' 1).im = (L 0).im + 2 * Real.pi := by
      rw [hL1', hL0eq]
      simp
    rw [hG, hG, h1, h1', hL0eq]
    have h2 : (1 - (u : ℝ)) * ((L 0).im + 2 * Real.pi) + u * ((L 0).im + 2 * Real.pi) =
        (L 0).im + 2 * Real.pi := by ring
    have h3 : (1 - ((0 : I) : ℝ)) * (L 0).im + ((0 : I) : ℝ) * (L 0).im = (L 0).im := by
      simp only [Set.Icc.coe_zero]
      ring
    rw [h2, h3]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hom : q.Homotopic q' := by
    refine Path.Homotopic.of_three_squares q q' F F' G (fun s => Subtype.ext ?_)
      (fun s => Subtype.ext ?_) (fun u => Subtype.ext ?_) (fun u => Subtype.ext ?_)
      (fun u => Subtype.ext ?_) hG0 hG1 hGl hGr
    · rw [hF]
      change _ = (ξ s : ℂ)
      simp
    · rw [hF']
      change _ = (ξ' s : ℂ)
      simp
    · rw [hF, hF', ξ.source, ξ'.source]
    · rw [hF, hF, ξ.source, ξ.target]
    · rw [hF', hF', ξ'.source, ξ'.target]
  -- the pair with the second base point
  let Φ : C(lassoRegion p d₂ R, UnorderedConfigTwo (puncturedDisc P)) :=
    ⟨fun z => .mk ⟨z, lassoRegion_subset hP hRgap z.2⟩ d₂ fun e =>
      z.2.2.1 (congrArg Subtype.val e),
      continuous_quot_mk.comp (((continuous_subtype_val.subtype_mk _).prodMk
        continuous_const).subtype_mk _)⟩
  have hc : c₀ = Φ a := by
    rw [← γ.source, hγ 0]
    exact congrArg (Quot.mk _) (Subtype.ext (Prod.ext ξ.source rfl))
  subst hc
  have e : γ = q.map Φ.continuous := Path.ext (funext fun s => hγ s)
  have e' : γ' = q'.map Φ.continuous := Path.ext (funext fun s => hγ' s)
  rw [e, e']
  exact congrArg FundamentalGroup.fromPath (Quotient.sound (hom.map Φ))

end BraidGroup
