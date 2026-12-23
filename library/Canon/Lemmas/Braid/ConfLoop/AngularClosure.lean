/-
The holonomy of a closed braid, and of the polygons inscribed in it.
-/
import Canon.Lemmas.Braid.Braided
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Braid.ConfLoop.AngularPath
import Canon.Lemmas.Reidemeister.IsotopySlides
import Canon.Lemmas.Reidemeister.PolyCurve

/-!
# The holonomy of a closed braid

The holonomy of the closed braid of a word `w` is the braid of `w`.

The polygons inscribed on a fine grid in a smooth link that is braided about the vertical axis
wind around the axis in the sense of `Braid.IsWinding`, and so do all the curves of the straight
deformation of the link into the polygon. Hence the holonomy of a fine polygon inscribed in a
braided link is conjugate to the holonomy of the link.

## Main results

* `Braid.IsClosedBraid.isHolonomyOf`: the holonomy of the closed braid of a word is the braid of
  the word.
* `Braid.IsBraided.exists_isWinding_interp`: the convex combinations of a braided link and of a
  fine inscribed polygon wind around the axis.
* `Braid.IsBraided.exists_forall_isConj_interp`,
  `Braid.IsBraided.exists_forall_isConj_inscribed`: fine polygons inscribed in a braided link
  are embedded, their edges turn counterclockwise around the axis, and their holonomy is
  conjugate to the holonomy of the link.
* `Braid.pos_of_isWinding_polyCurve`: the edges of closed polygons that wind around the axis
  turn counterclockwise around it.
-/

open Real Set
open scoped Manifold ContDiff

namespace Braid

variable {n m : ℕ}

/-! ### The slots of the cycles of a permutation -/

/-- Base slots `f c` that meet every cycle of a permutation `ρ` of the slots once number the
slots by the pairs of a cycle `c` and a number of steps `k` less than the length of the cycle:
the pair `(c, k)` stands for the slot reached from `f c` by `k` steps of `ρ`. -/
noncomputable def cycleSlotEquiv (ρ : Equiv.Perm (Fin n)) (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k) :
    (Σ c : Fin m, Fin (Function.minimalPeriod ρ (f c))) ≃ Fin n :=
  Equiv.ofBijective (fun a => (ρ ^ a.2.val) (f a.1)) (by
    constructor
    · rintro ⟨c, i⟩ ⟨c', j⟩ heq
      simp only at heq
      have hc : c = c' := by
        have h1 : ρ.SameCycle (f c) ((ρ ^ i.val) (f c)) := ⟨i.val, by simp⟩
        have h2 : ρ.SameCycle (f c') ((ρ ^ i.val) (f c)) := ⟨j.val, by rw [heq]; simp⟩
        exact (hf _).unique h1 h2
      subst hc
      have h3 : i.val = j.val := by
        apply Function.iterate_injOn_Iio_minimalPeriod (f := ρ) (x := f c) i.isLt j.isLt
        simp only [Equiv.Perm.iterate_eq_pow]
        exact heq
      rw [Fin.ext h3]
    · intro k
      obtain ⟨c, hc, -⟩ := hf k
      obtain ⟨i, hi⟩ := hc.exists_nat_pow_eq
      have hpos := ClosedBraid.minimalPeriod_pos ρ (f c)
      refine ⟨⟨c, ⟨i % Function.minimalPeriod ρ (f c), Nat.mod_lt _ hpos⟩⟩, ?_⟩
      have h1 := Function.iterate_mod_minimalPeriod_eq (f := ρ) (x := f c) (n := i)
      simp only [Equiv.Perm.iterate_eq_pow] at h1
      simp only
      rw [h1, hi])

/-- The slot numbered by the pair `(c, k)`. -/
theorem cycleSlotEquiv_apply (ρ : Equiv.Perm (Fin n)) (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (a : Σ c : Fin m, Fin (Function.minimalPeriod ρ (f c))) :
    cycleSlotEquiv ρ f hf a = (ρ ^ a.2.val) (f a.1) := rfl

/-! ### The holonomy of a closed braid -/

open ClosedBraid in
/-- **The strands of the closed braid of a word.** On the component `c` of the closed braid of
`w`, which starts in the slot `f c`, take the angle `t ↦ d c * t`, where `d c` is the length of
the cycle of `f c`. Then the strand numbered by the pair `(c, k)` is the strand of the closed
braid in the slot numbered by `(c, k)`, the slot reached from `f c` by `k` steps. -/
theorem IsClosedBraidFrom.isAngle_and_strands {w : List (Fin (n + 1 - 1) × Bool)}
    {f : Fin m → Fin (n + 1)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f L) :
    IsAngle (fun c => L c) (fun c => Function.minimalPeriod (strandPerm w) (f c))
        (fun c t => Function.minimalPeriod (strandPerm w) (f c) * t) ∧
      strandRadius (fun c => L c) (fun c => Function.minimalPeriod (strandPerm w) (f c))
          (fun c t => Function.minimalPeriod (strandPerm w) (f c) * t) =
        (fun a θ => (strandPos w (cycleSlotEquiv (strandPerm w) f h.1 a) θ).1) ∧
      strandHeight (fun c => L c) (fun c => Function.minimalPeriod (strandPerm w) (f c))
          (fun c t => Function.minimalPeriod (strandPerm w) (f c) * t) =
        fun a θ => (strandPos w (cycleSlotEquiv (strandPerm w) f h.1 a) θ).2 := by
  obtain ⟨hf, hL⟩ := h
  set d : Fin m → ℕ := fun c => Function.minimalPeriod (strandPerm w) (f c) with hd
  have hdpos : ∀ c, (0 : ℝ) < d c := fun c => by
    exact_mod_cast minimalPeriod_pos (strandPerm w) (f c)
  have hrpos : ∀ c t, 0 < (strandPos w (f c) (d c * t)).1 := fun c t =>
    lt_of_lt_of_le one_pos (one_le_strandPos_fst w (f c) _)
  have hdist : ∀ c t, axisDist (L c t) = (strandPos w (f c) (d c * t)).1 := fun c t => by
    rw [hL c t]
    exact axisDist_cyl (hrpos c t).le _
  have hΘ : IsAngle (fun c => L c) d fun c t => d c * t :=
    { continuous := fun c => continuous_const.mul continuous_id
      strictMono := fun c a b hab => mul_lt_mul_of_pos_left hab (hdpos c)
      add_two_pi := fun c t => by ring
      axisDist_pos := fun c t => by rw [hdist]; exact hrpos c t
      coord_zero := fun c t => by rw [hdist, hL c t]; rfl
      coord_one := fun c t => by rw [hdist, hL c t]; rfl }
  set e := cycleSlotEquiv (strandPerm w) f hf with he
  -- the strand `(c, k)` is the strand of the closed braid in the slot numbered by `(c, k)`
  have hpos : ∀ (c : Fin m) (k : Fin (d c)) (t : ℝ),
      strandPos w (e ⟨c, k⟩) (d c * t - 2 * π * k.val) = strandPos w (f c) (d c * t) := by
    intro c k t
    have h1 := apply_add_nat_mul_two_pi (strandPerm w) (strandPos w) (strandPos_add_two_pi w)
      k.val (f c) (d c * t - 2 * π * k.val)
    rw [he, cycleSlotEquiv_apply, ← h1]
    congr 1
    ring
  exact ⟨hΘ, hΘ.strandRadius_eq_of_forall fun c k t => by rw [hpos, hdist],
    hΘ.strandHeight_eq_of_forall fun c k t => by rw [hpos, hL c t]; rfl⟩

open ClosedBraid in
/-- **The holonomy of the closed braid of a word is the braid of the word.** -/
theorem IsClosedBraid.isHolonomyOf {w : List (Fin (n + 1 - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) :
    IsHolonomyOf (fun c => L c) (BraidGroup.mk (n + 1) (FreeGroup.mk w)) := by
  obtain ⟨f, h⟩ := h
  obtain ⟨hΘ, hR, hZ⟩ := h.isAngle_and_strands
  refine ⟨_, _, cycleSlotEquiv (strandPerm w) f h.1, hΘ, ?_⟩
  rw [hR, hZ]
  simp only [Equiv.apply_symm_apply]
  exact (readsOn_strandPos w).holonomy

/-! ### Polygons inscribed in a braided link -/

/-- The horizontal cross product of two vectors of `ℝ³` is bounded by the product of their
norms. -/
theorem abs_mul_sub_mul_le (p q : EuclideanSpace ℝ (Fin 3)) :
    |p 0 * q 1 - p 1 * q 0| ≤ ‖p‖ * ‖q‖ := by
  have hp : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  have hq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  apply abs_le_of_sq_le_sq _ (mul_nonneg (norm_nonneg p) (norm_nonneg q))
  rw [mul_pow, hp, hq]
  nlinarith [sq_nonneg (p 0 * q 0 + p 1 * q 1), sq_nonneg (p 2 * q 0), sq_nonneg (p 2 * q 1),
    sq_nonneg (p 2 * q 2), sq_nonneg (p 0 * q 2), sq_nonneg (p 1 * q 2)]

/-- A multiple, by a factor in the unit interval, of a number of absolute value at most `b` is
at least `-b`. -/
theorem neg_le_mul_of_abs_le {u X b : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hX : |X| ≤ b) :
    -b ≤ u * X := by
  have hb : 0 ≤ b := (abs_nonneg X).trans hX
  have h1 := (abs_le.1 hX).1
  nlinarith [mul_le_mul_of_nonneg_left h1 hu0, mul_nonneg (sub_nonneg.2 hu1) hb]

/-- **The straight deformation of a braided link into a fine inscribed polygon stays winding.**
For a smooth link that is braided about the vertical axis there is a number `M` such that for
every `N ≥ M` and every offset `a` all the convex combinations of the link and of the polygon
inscribed in it on the grid `a + (2π / N) ℤ` (`Reidemeister.interp`) wind around the axis. -/
theorem IsBraided.exists_isWinding_interp
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hB : IsBraided L) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ a : ℝ, ∀ u ∈ Icc (0 : ℝ) 1,
      IsWinding fun c t => (1 - u) • L c t + u • Reidemeister.interp (2 * π / N) a (L c) t := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hG := Reidemeister.isCurveFamily_of_link L
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨v, hv, hvle⟩ := hG.exists_speed_lower
  obtain ⟨V, hV, hVle⟩ := hG.exists_speed_upper
  obtain ⟨δ₁, hδ₁, hmod⟩ := hG.exists_deriv_modulus (ε := v / 4) (by positivity)
  obtain ⟨ε, hε, hsep⟩ := hG.exists_separation (δ := δ₁) hδ₁
  have hdiff : ∀ i, Differentiable ℝ (L i) := fun i => (L.contDiff i).differentiable (by simp)
  have hdc : ∀ i, Continuous (deriv (L i)) := fun i => (L.contDiff i).continuous_deriv (by simp)
  -- a lower bound of the angular velocity
  obtain ⟨c₀, hc₀, hc₀le⟩ : ∃ c₀, 0 < c₀ ∧ ∀ i t,
      c₀ ≤ L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0 := by
    have key : ∀ i, ∃ c, 0 < c ∧ ∀ t,
        c ≤ L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0 := by
      intro i
      have hcont : Continuous fun t => L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0 := by
        have h0 : Continuous fun t => L i t 0 :=
          (EuclideanSpace.proj (0 : Fin 3)).continuous.comp (L.contDiff i).continuous
        have h1 : Continuous fun t => L i t 1 :=
          (EuclideanSpace.proj (1 : Fin 3)).continuous.comp (L.contDiff i).continuous
        have h2 : Continuous fun t => deriv (L i) t 0 :=
          (EuclideanSpace.proj (0 : Fin 3)).continuous.comp (hdc i)
        have h3 : Continuous fun t => deriv (L i) t 1 :=
          (EuclideanSpace.proj (1 : Fin 3)).continuous.comp (hdc i)
        exact (h0.mul h3).sub (h1.mul h2)
      obtain ⟨c, hc, hle⟩ := Reidemeister.exists_pos_forall_le_of_continuousOn
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) hcont.continuousOn (fun t _ => hB i t)
      refine ⟨c, hc, fun t => ?_⟩
      obtain ⟨k, hk⟩ := Reidemeister.exists_sub_int_mul_mem_Ico t
      have h1 := hle _ (Ico_subset_Icc_self hk)
      have h2 : L i (t - k * (2 * π)) = L i t := hG.sub_int_mul i 0 t k
      have h3 : deriv (L i) (t - k * (2 * π)) = deriv (L i) t := hG.deriv_sub_int_mul i 0 t k
      simp only at h1
      rwa [h2, h3] at h1
    choose c hc hle using key
    obtain ⟨c₀, hc₀, hc₀le⟩ := Reidemeister.exists_pos_forall_le_of_finite c hc
    exact ⟨c₀, hc₀, fun i t => (hc₀le i).trans (hle i t)⟩
  -- a bound of the link
  obtain ⟨B, hB0, hBle⟩ : ∃ B, 0 < B ∧ ∀ i t, ‖L i t‖ ≤ B := by
    have key : ∀ i, ∃ b, 0 < b ∧ ∀ t, ‖L i t‖ ≤ b := by
      intro i
      obtain ⟨b, hb, hle⟩ := Reidemeister.exists_pos_forall_ge_of_continuousOn
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) (f := fun t => ‖L i t‖)
        (L.contDiff i).continuous.norm.continuousOn
      refine ⟨b, hb, fun t => ?_⟩
      obtain ⟨k, hk⟩ := Reidemeister.exists_sub_int_mul_mem_Ico t
      have h1 := hle _ (Ico_subset_Icc_self hk)
      have h2 : L i (t - k * (2 * π)) = L i t := hG.sub_int_mul i 0 t k
      rwa [h2] at h1
    choose b hb hle using key
    obtain ⟨B, hB0, hBle⟩ := Reidemeister.exists_pos_forall_ge_of_finite b
    exact ⟨B, hB0, fun i t => (hle i t).trans (hBle i)⟩
  -- the size of the error that is allowed
  set w : ℝ := min (min 1 (v / 2)) (c₀ / (2 * (V + B + 1))) with hwdef
  have hw0 : 0 < w := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hw1 : w ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hwv : w ≤ v / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hwc : w * (V + B + 1) ≤ c₀ / 2 := by
    have h1 : w ≤ c₀ / (2 * (V + B + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- the mesh
  have hmodw : ∀ i, ∃ d > 0, ∀ x y, |x - y| ≤ d → ‖deriv (L i) x - deriv (L i) y‖ ≤ w := fun i =>
    Reidemeister.exists_modulus ((L.contDiff i).of_le (by simp)) hpi (L.periodic i) hw0
  choose dw hdw hdwle using hmodw
  obtain ⟨d₀, hd₀, hd₀le⟩ := Reidemeister.exists_pos_forall_le_of_finite dw hdw
  set h₀ : ℝ := min d₀ (min 1 (ε / (4 * w))) with hh₀def
  have hh₀ : 0 < h₀ := lt_min hd₀ (lt_min one_pos (by positivity))
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * π / h₀)
  refine ⟨M, fun N hMN a u hu => ?_⟩
  have hN : (0 : ℝ) < N := lt_of_lt_of_le (lt_trans (by positivity) hM) (by exact_mod_cast hMN)
  have hNpos : 0 < N := by exact_mod_cast hN
  set h : ℝ := 2 * π / N with hhdef
  have hh : 0 < h := div_pos hpi hN
  have hNh : (N : ℝ) * h = 2 * π := by
    rw [hhdef]
    field_simp
  have hhlt : h < h₀ := by
    rw [hhdef, div_lt_iff₀ hN]
    have h1 : 2 * π / h₀ < N := lt_of_lt_of_le hM (by exact_mod_cast hMN)
    rw [div_lt_iff₀ hh₀] at h1
    linarith
  have hh1 : h ≤ 1 := hhlt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhε : 2 * (w * h) < ε := by
    have h1 : h < ε / (4 * w) :=
      lt_of_lt_of_le hhlt ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  have hwL : ∀ i x y, |x - y| ≤ h → ‖deriv (L i) x - deriv (L i) y‖ ≤ w := fun i x y hxy =>
    hdwle i x y (hxy.trans (hhlt.le.trans ((min_le_left _ _).trans (hd₀le i))))
  -- the three estimates for the inscribed polygons
  have hE1 : ∀ i t, ‖Reidemeister.interp h a (L i) t - L i t‖ ≤ w * h := fun i t =>
    Reidemeister.norm_interp_sub_le hh (hdiff i) (hwL i) t
  have hE2 : ∀ i s t, ‖(Reidemeister.interp h a (L i) s - L i s) -
      (Reidemeister.interp h a (L i) t - L i t)‖ ≤ w * |s - t| := fun i s t =>
    Reidemeister.lipschitz_interp_sub hh (hdiff i) (hwL i) s t
  have hE3 : ∀ i t, ‖h⁻¹ • (L i (a + (⌊(t - a) / h⌋ + 1) * h) - L i (a + ⌊(t - a) / h⌋ * h)) -
      deriv (L i) t‖ ≤ w := by
    intro i t
    refine Reidemeister.norm_slope_sub_deriv_le hh (hdiff i) (hwL i) ⌊(t - a) / h⌋ ?_ ?_
    · have := Int.floor_le ((t - a) / h)
      rw [le_div_iff₀ hh] at this
      exact le_sub_iff_add_le'.1 this
    · have := (Int.lt_floor_add_one ((t - a) / h)).le
      rw [div_le_iff₀ hh] at this
      exact sub_le_iff_le_add'.1 this
  -- the deformed curves
  set γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun c t => (1 - u) • L c t + u • Reidemeister.interp h a (L c) t with hγdef
  have hγeq : ∀ c t, γ c t = L c t + u • (Reidemeister.interp h a (L c) t - L c t) := by
    intro c t
    simp only [hγdef]
    module
  have hper : ∀ c, Function.Periodic (γ c) (2 * π) := by
    intro c t
    have h1 : Function.Periodic (Reidemeister.interp h a (L c)) (N * h) :=
      Reidemeister.interp_periodic hh N hNpos (by rw [hNh]; exact L.periodic c)
    rw [hNh] at h1
    simp only [hγdef]
    rw [L.periodic c t, h1 t]
  -- two parameters of one curve that are close and distinct give distinct points
  have hloc : ∀ c x y, x < y → y - x ≤ δ₁ → γ c x ≠ γ c y := by
    intro c x y hxy hyx heq
    have h1 : 3 / 4 * ‖deriv (L c) x‖ ^ 2 * (y - x) ≤
        inner ℝ (deriv (L c) x) (L c y - L c x) :=
      hG.mul_sub_le_inner (i := c) (u := 0) (hvle c 0 h01) (hmod c 0 h01) x
        (s := x) (t := y) (by simpa using hδ₁.le)
        (by rw [abs_of_pos (sub_pos.2 hxy)]; exact hyx) hxy.le
    have h2 : L c y - L c x = -(u • ((Reidemeister.interp h a (L c) y - L c y) -
        (Reidemeister.interp h a (L c) x - L c x))) := by
      have h3 := hγeq c x
      have h4 := hγeq c y
      rw [heq] at h3
      have h5 : L c y + u • (Reidemeister.interp h a (L c) y - L c y) =
          L c x + u • (Reidemeister.interp h a (L c) x - L c x) := h4.symm.trans h3
      have h6 : L c y - L c x = u • (Reidemeister.interp h a (L c) x - L c x) -
          u • (Reidemeister.interp h a (L c) y - L c y) := by
        rw [sub_eq_sub_iff_add_eq_add]
        exact h5.trans (add_comm _ _)
      rw [h6]
      module
    have h3 : ‖L c y - L c x‖ ≤ w * (y - x) := by
      rw [h2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
      have h4 := hE2 c y x
      rw [abs_of_pos (sub_pos.2 hxy)] at h4
      calc u * _ ≤ 1 * (w * (y - x)) :=
            mul_le_mul hu.2 h4 (norm_nonneg _) zero_le_one
        _ = w * (y - x) := one_mul _
    have h4 : inner ℝ (deriv (L c) x) (L c y - L c x) ≤ ‖deriv (L c) x‖ * (w * (y - x)) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
    have h5 : v ≤ ‖deriv (L c) x‖ := hvle c 0 h01 x
    have h6 : 0 < y - x := sub_pos.2 hxy
    nlinarith [mul_pos (lt_of_lt_of_le hv h5) h6, mul_pos hv h6]
  refine ⟨fun c => ?_, hper, fun c t => ?_, fun c c' s t heq => ?_⟩
  · show Continuous fun t => (1 - u) • L c t + u • Reidemeister.interp h a (L c) t
    exact ((continuous_const (y := 1 - u)).smul (L.contDiff c).continuous).add
      ((continuous_const (y := u)).smul
        (Reidemeister.interp_continuous hh (L.contDiff c).continuous))
  · -- the velocity to the right turns counterclockwise
    have hd : HasDerivWithinAt (γ c)
        ((1 - u) • deriv (L c) t + u • (h⁻¹ • (L c (a + (⌊(t - a) / h⌋ + 1) * h) -
          L c (a + ⌊(t - a) / h⌋ * h)))) (Ici t) t :=
      ((hdiff c t).hasDerivAt.hasDerivWithinAt.const_smul (1 - u)).add
        ((Reidemeister.hasDerivWithinAt_interp hh t).const_smul u)
    refine exists_chord_pos_of_hasDerivWithinAt_euclidean hd ?_
    set e : EuclideanSpace ℝ (Fin 3) := Reidemeister.interp h a (L c) t - L c t with he
    set δ : EuclideanSpace ℝ (Fin 3) :=
      h⁻¹ • (L c (a + (⌊(t - a) / h⌋ + 1) * h) - L c (a + ⌊(t - a) / h⌋ * h)) - deriv (L c) t
      with hδ
    have hγt : γ c t = L c t + u • e := hγeq c t
    have hvel : (1 - u) • deriv (L c) t + u • (h⁻¹ • (L c (a + (⌊(t - a) / h⌋ + 1) * h) -
        L c (a + ⌊(t - a) / h⌋ * h))) = deriv (L c) t + u • δ := by
      rw [hδ]
      module
    rw [hvel, hγt]
    have hexp : (L c t + u • e) 0 * (deriv (L c) t + u • δ) 1 -
        (L c t + u • e) 1 * (deriv (L c) t + u • δ) 0 =
        (L c t 0 * deriv (L c) t 1 - L c t 1 * deriv (L c) t 0) +
          u * (e 0 * deriv (L c) t 1 - e 1 * deriv (L c) t 0) +
          u * (L c t 0 * δ 1 - L c t 1 * δ 0) + u ^ 2 * (e 0 * δ 1 - e 1 * δ 0) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hexp]
    have he1 : ‖e‖ ≤ w := (hE1 c t).trans (mul_le_of_le_one_right hw0.le hh1)
    have hδ1 : ‖δ‖ ≤ w := hE3 c t
    have b1 : |e 0 * deriv (L c) t 1 - e 1 * deriv (L c) t 0| ≤ w * V :=
      (abs_mul_sub_mul_le _ _).trans
        (mul_le_mul he1 (hVle c 0 h01 t) (norm_nonneg _) hw0.le)
    have b2 : |L c t 0 * δ 1 - L c t 1 * δ 0| ≤ B * w :=
      (abs_mul_sub_mul_le _ _).trans (mul_le_mul (hBle c t) hδ1 (norm_nonneg _) hB0.le)
    have b3 : |e 0 * δ 1 - e 1 * δ 0| ≤ w :=
      (abs_mul_sub_mul_le _ _).trans
        ((mul_le_mul he1 hδ1 (norm_nonneg _) hw0.le).trans (mul_le_of_le_one_right hw0.le hw1))
    have b0 := hc₀le c t
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have s1 := neg_le_mul_of_abs_le hu.1 hu.2 b1
    have s2 := neg_le_mul_of_abs_le hu.1 hu.2 b2
    have s3 := neg_le_mul_of_abs_le (sq_nonneg u) hu2 b3
    linarith
  · -- the curves are simple and pairwise disjoint
    have hclose : ‖L c s - L c' t‖ < ε := by
      have h3 := hγeq c s
      have h4 := hγeq c' t
      have h5 : L c s + u • (Reidemeister.interp h a (L c) s - L c s) =
          L c' t + u • (Reidemeister.interp h a (L c') t - L c' t) :=
        h3.symm.trans (heq.trans h4)
      have h6 : L c s - L c' t = u • (Reidemeister.interp h a (L c') t - L c' t) -
          u • (Reidemeister.interp h a (L c) s - L c s) := by
        rw [sub_eq_sub_iff_add_eq_add]
        exact h5.trans (add_comm _ _)
      have h7 : ∀ (i : Fin m) (x : ℝ), ‖u • (Reidemeister.interp h a (L i) x - L i x)‖ ≤ w * h := by
        intro i x
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
        calc u * _ ≤ 1 * (w * h) := mul_le_mul hu.2 (hE1 i x) (norm_nonneg _) zero_le_one
          _ = w * h := one_mul _
      rw [h6]
      exact lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add (h7 c' t) (h7 c s)))
        ((two_mul _).symm.trans_lt hhε)
    obtain ⟨hcc, k, hk⟩ := hsep 0 h01 c c' s t hclose
    subst hcc
    refine ⟨rfl, k, ?_⟩
    by_contra hne
    have hper' : γ c (t + k * (2 * π)) = γ c t := (hper c).int_mul k t
    have hk' := abs_lt.1 hk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hloc c s (t + k * (2 * π)) (sub_lt_iff_lt_add'.1 hlt) (by linarith)
        (heq.trans hper'.symm)
    · exact hloc c (t + k * (2 * π)) s (lt_sub_iff_add_lt'.1 hgt) (by linarith)
        (hper'.trans heq.symm)

/-- **The holonomy of a fine polygon inscribed in a braided link.** For a smooth link that is
braided about the vertical axis, with holonomy `g`, there is a number `M` such that for every
`N ≥ M` and every offset `a` the piecewise linear interpolation of the link on the grid
`a + (2π / N) ℤ` winds around the axis, and its holonomy is conjugate to `g`. -/
theorem IsBraided.exists_forall_isConj_interp
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hB : IsBraided L) {g : BraidGroup (n + 1)} (hg : IsHolonomyOf (fun c => L c) g) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ a : ℝ,
      IsWinding (fun c => Reidemeister.interp (2 * π / N) a (L c)) ∧
        ∀ g' : BraidGroup (n + 1),
          IsHolonomyOf (fun c => Reidemeister.interp (2 * π / N) a (L c)) g' → IsConj g g' := by
  obtain ⟨M, hM⟩ := hB.exists_isWinding_interp
  refine ⟨M, fun N hN a => ?_⟩
  have hw := hM N hN a
  have h0 : (fun c t => (1 - (0 : ℝ)) • L c t +
      (0 : ℝ) • Reidemeister.interp (2 * π / N) a (L c) t) = fun c => L c := by
    funext c t
    simp
  have h1 : (fun c t => (1 - (1 : ℝ)) • L c t +
      (1 : ℝ) • Reidemeister.interp (2 * π / N) a (L c) t) =
      fun c => Reidemeister.interp (2 * π / N) a (L c) := by
    funext c t
    simp
  have hw1 := hw 1 ⟨zero_le_one, le_rfl⟩
  rw [h1] at hw1
  refine ⟨hw1, fun g' hg' => ?_⟩
  have hcont : ∀ c, Continuous fun p : ℝ × ℝ =>
      (1 - p.1) • L c p.2 + p.1 • Reidemeister.interp (2 * π / N) a (L c) p.2 := by
    intro c
    have hL : Continuous fun p : ℝ × ℝ => L c p.2 :=
      (L.contDiff c).continuous.comp continuous_snd
    have hP0 : Continuous (Reidemeister.interp (2 * π / N) a (L c)) :=
      (Reidemeister.continuous_polyPath _).comp
        ((continuous_id.sub continuous_const).div_const _)
    have hP : Continuous fun p : ℝ × ℝ => Reidemeister.interp (2 * π / N) a (L c) p.2 :=
      hP0.comp continuous_snd
    exact ((continuous_const.sub continuous_fst).smul hL).add (continuous_fst.smul hP)
  exact IsHolonomyOf.isConj_of_family
    (Γ := fun u c t => (1 - u) • L c t + u • Reidemeister.interp (2 * π / N) a (L c) t)
    hcont hw (by rw [h0]; exact hg) (by rw [h1]; exact hg')

/-! ### Closed polygons as winding systems -/

/-- If the closed polygons of a configuration with `N` vertices each, run through once in a
period `2π`, wind around the axis, then every edge turns counterclockwise around the axis. -/
theorem pos_of_isWinding_polyCurve {N : ℕ} [NeZero N]
    {v : Fin m × ZMod N → EuclideanSpace ℝ (Fin 3)}
    (h : IsWinding fun c t => Reidemeister.polyCurve v c (N / (2 * π) * t))
    (p : Fin m × ZMod N) :
    0 < v p 0 * v (Reidemeister.cyclicNext (Fin m) N p) 1 -
      v p 1 * v (Reidemeister.cyclicNext (Fin m) N p) 0 := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hq : (0 : ℝ) < 2 * π / N := div_pos hpi hN
  obtain ⟨ε, hε, hloc⟩ := h.chord_pos p.1 ((p.2.val : ℝ) * (2 * π / N))
  set σ : ℝ := min 1 (ε / (2 * (2 * π / N))) with hσ
  have hσ0 : 0 < σ := lt_min one_pos (by positivity)
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hσε : σ * (2 * π / N) < ε := by
    have h1 : σ ≤ ε / (2 * (2 * π / N)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have h1 := hloc ((p.2.val : ℝ) * (2 * π / N) + σ * (2 * π / N))
    (lt_add_of_pos_right _ (mul_pos hσ0 hq)) (add_lt_add_of_le_of_lt le_rfl hσε)
  have e0 : (N : ℝ) / (2 * π) * ((p.2.val : ℝ) * (2 * π / N)) = (p.2.val : ℝ) + 0 := by
    field_simp
    ring
  have e1 : (N : ℝ) / (2 * π) * ((p.2.val : ℝ) * (2 * π / N) + σ * (2 * π / N)) =
      (p.2.val : ℝ) + σ := by
    field_simp
  simp only at h1
  rw [e0, e1, Reidemeister.polyCurve_val_add v p ⟨le_rfl, zero_le_one⟩,
    Reidemeister.polyCurve_val_add v p ⟨hσ0.le, hσ1⟩, Reidemeister.edgePoint_zero] at h1
  simp only [Reidemeister.edgePoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
  have h2 : v p 0 * ((1 - σ) * v p 1 + σ * v (Reidemeister.cyclicNext (Fin m) N p) 1) -
      v p 1 * ((1 - σ) * v p 0 + σ * v (Reidemeister.cyclicNext (Fin m) N p) 0) =
      σ * (v p 0 * v (Reidemeister.cyclicNext (Fin m) N p) 1 -
        v p 1 * v (Reidemeister.cyclicNext (Fin m) N p) 0) := by ring
  rw [h2] at h1
  exact pos_of_mul_pos_right h1 hσ0.le

/-- **Fine polygons inscribed in a braided link.** For a smooth link that is braided about the
vertical axis, with holonomy `g`, there is a number `M` such that for every `N ≥ M` and every
offset `a` the polygons with `N` vertices on each component inscribed in the link
(`Reidemeister.inscribed`) are embedded, all their edges turn counterclockwise around the axis,
they wind around the axis when they are run through once in a period `2π`, and their holonomy
is conjugate to `g`. -/
theorem IsBraided.exists_forall_isConj_inscribed
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hB : IsBraided L) {g : BraidGroup (n + 1)} (hg : IsHolonomyOf (fun c => L c) g) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ a : ℝ,
      Reidemeister.IsEmbedded (Reidemeister.cyclicNext (Fin m) N) (Reidemeister.inscribed N a L) ∧
      (∀ p : Fin m × ZMod N,
        0 < Reidemeister.inscribed N a L p 0 *
            Reidemeister.inscribed N a L (Reidemeister.cyclicNext (Fin m) N p) 1 -
          Reidemeister.inscribed N a L p 1 *
            Reidemeister.inscribed N a L (Reidemeister.cyclicNext (Fin m) N p) 0) ∧
      IsWinding (fun c t =>
        Reidemeister.polyCurve (Reidemeister.inscribed N a L) c (N / (2 * π) * t)) ∧
      ∀ g' : BraidGroup (n + 1),
        IsHolonomyOf (fun c t =>
          Reidemeister.polyCurve (Reidemeister.inscribed N a L) c (N / (2 * π) * t)) g' →
        IsConj g g' := by
  obtain ⟨M₁, hM₁⟩ := hB.exists_forall_isConj_interp hg
  obtain ⟨M₂, hM₂⟩ := Reidemeister.exists_isEmbedded_inscribed L
  refine ⟨max M₁ (max M₂ 1), fun N hN a => ?_⟩
  have hN1 : M₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : M₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3 : 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have : NeZero N := ⟨by omega⟩
  have hpi : (2 * π) ≠ 0 := by positivity
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  obtain ⟨hw, hconj⟩ := hM₁ N hN1 a
  have hpath : (fun (c : Fin m) (t : ℝ) =>
      Reidemeister.polyCurve (Reidemeister.inscribed N a L) c (N / (2 * π) * t)) =
      fun c t => Reidemeister.interp (2 * π / N) a (L c) (t + a) := by
    funext c t
    rw [Reidemeister.polyCurve_inscribed (fun i => L.periodic i)]
    congr 1
    field_simp
    ring
  have hwind : IsWinding fun (c : Fin m) (t : ℝ) =>
      Reidemeister.polyCurve (Reidemeister.inscribed N a L) c (N / (2 * π) * t) := by
    rw [hpath]
    exact hw.comp_add_const fun _ => a
  refine ⟨hM₂ N hN2 a, fun p => pos_of_isWinding_polyCurve hwind p, hwind, fun g' hg' => ?_⟩
  rw [hpath] at hg'
  have h2 := hg'.comp_add_const fun _ => -a
  have h3 : (fun (c : Fin m) (t : ℝ) =>
      Reidemeister.interp (2 * π / N) a (L c) (t + -a + a)) =
      fun c => Reidemeister.interp (2 * π / N) a (L c) := by
    funext c t
    rw [neg_add_cancel_right]
  rw [h3] at h2
  exact hconj g' h2

end Braid
