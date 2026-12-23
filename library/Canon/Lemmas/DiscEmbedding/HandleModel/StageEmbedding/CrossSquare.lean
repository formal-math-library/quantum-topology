import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.CircleTwist
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.TubedFrame

/-!
# The square cut out of a torus by a cross

The bands of the two sockets of a torus leave an open square of it, centred at the origin.  The
boundary curve of the middle surface goes onto the boundary of this square, and a twist of an
annulus joins the parallel circle to it.

## Main results

* `DiscEmbedding.StageEmbedding.exists_squareTwist`: the twist.
* `DiscEmbedding.StageEmbedding.le_squareNorm_of_eq`: the cross misses the open square.
* `DiscEmbedding.StageEmbedding.exists_surface_eq`: the cross covers the rest of the square.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.StageEmbedding

open SaddleBlock StageHandle

/-- Half the side of the square left by the bands of width `η`. -/
def squareSide (η : ℝ) : ℝ := 1 / 2 - OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) η

theorem continuous_squareNorm : Continuous squareNorm := by unfold squareNorm; fun_prop

theorem squareNorm_smul {a : ℝ} (ha : 0 ≤ a) (z : ℂ) : squareNorm (a • z) = a * squareNorm z := by
  simp [squareNorm, abs_mul, abs_of_nonneg ha, mul_max_of_nonneg _ _ ha]

theorem squareNorm_le_norm (z : ℂ) : squareNorm z ≤ ‖z‖ :=
  max_le (abs_re_le_norm z) (abs_im_le_norm z)

theorem univBall_quarter_zero :
    OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) 0 = 0 :=
  OpenPartialHomeomorph.univBall_apply_zero _ _

theorem squareSide_mem {η : ℝ} (hη : 0 < η) : squareSide η ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
  have h1 := abs_lt.1 (abs_univBall_quarter_lt η)
  have h2 := (strictMono_univBall_real (r := 1 / 4) (by norm_num)) hη
  rw [univBall_quarter_zero] at h2
  unfold squareSide
  constructor <;> linarith

variable {η : ℝ}

theorem abs_univBall_quarter_le {x : ℝ} (hx : |x| ≤ η) :
    |OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) x| ≤ 1 / 2 - squareSide η := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have h3 := (strictMono_univBall_real (r := 1 / 4) (by norm_num)).monotone h1
  have h4 := (strictMono_univBall_real (r := 1 / 4) (by norm_num)).monotone h2
  rw [univBall_quarter_neg] at h3
  simp only [squareSide, sub_sub_cancel]
  exact abs_le.2 ⟨h3, h4⟩

/-- The bands lie off the open square. -/
theorem squareSide_le_squareNorm_socketBase (s : Bool) {z : ℂ} (hz : |z.im| ≤ η)
    {l : ℂ} (hl : l ∈ gaussLattice) : squareSide η ≤ squareNorm (socketBase s z - l) := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
  have hg := abs_univBall_quarter_le hz
  set g := OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) z.im
  have h2 : ∀ j : ℤ, 1 / 2 ≤ |(1 / 2 : ℝ) - j| := fun j => by
    rcases le_or_gt j 0 with h0 | h0
    · have : (j : ℝ) ≤ 0 := by exact_mod_cast h0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (1 : ℝ) ≤ j := by exact_mod_cast h0
      rw [abs_of_nonpos (by linarith)]; linarith
  cases s
  · refine le_max_of_le_left ?_
    rw [show (socketBase false z - l).re = ((1 : ℝ) / 2 - m) - g by
      simp [socketBase, hm, g]; ring]
    linarith [abs_sub_abs_le_abs_sub ((1 : ℝ) / 2 - m) g, h2 m]
  · refine le_max_of_le_right ?_
    rw [show (socketBase true z - l).im = ((1 : ℝ) / 2 - n) - -g by
      simp [socketBase, hn, g]; ring]
    have h3 := abs_sub_abs_le_abs_sub ((1 : ℝ) / 2 - n) (-g)
    rw [abs_neg] at h3
    linarith [h2 n]

theorem abs_eq_one_of_bandPoint_mem_edge {L : Bool → ℝ → ℝ} {ε : Bool} {t y : ℝ} (hy : |y| ≤ 1)
    (hp : bandPoint L ε t y ∈ edge) : |y| = 1 := by
  set r := rimPoint (circlePoint (L ε t)) y
  have hr : r ∈ edge := by
    cases ε
    · exact hp
    · have := swap_mem_edge hp
      rwa [bandPoint, show sheet true r = swap r from rfl, swap_swap] at this
  have hA := rimPoint_mem (norm_circlePoint (L ε t)) hy
  rcases hr with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · obtain ⟨-, -, he⟩ := eq_square_of_mem_stripA hA h.1
    have hz : r.2.2 = 0 := congrArg (fun p => p.2.2) he
    have h1 := h.2
    simp only [SaddleBlock.swap, hz, neg_zero, zero_add] at h1
    exact le_antisymm hy h1

theorem edgeMap_corner {x y : ℝ} (hx : |x| = 1) (hy : |y| = 1) :
    (x, y, 0) ∈ edge ∧ edgeMap (x, y, 0) = ‖(⟨x, y⟩ : ℂ)‖⁻¹ • (⟨x, y⟩ : ℂ) := by
  refine ⟨Or.inl ⟨⟨⟨hy.le, ?_⟩, by simp [hx]⟩, hy⟩, ?_⟩
  · simp [depth, tail_eq_zero hx.le]
  · have hm : move (-1) (x, y, 0) = (x, y, -1) := by
      simp [move, bend_of_abs_le _ hx.le, bend_of_abs_le _ hy.le]
    have hc : chart (x, y, -1) = ⟨x, y⟩ := by
      simp only [chart, unroll, hy]
      norm_num
    rw [edgeMap, bottomDisc, hm, hc, cone_of_eq_one]
    simp only [chartGauge, hx, hy]
    norm_num

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {R : ℂ × ℂ → M} {L : Bool → ℝ → ℝ} {β : ℝ × ℝ × ℝ → M}

/-- Two points of the square on one point of the torus are equal. -/
theorem eq_of_squareNorm_lt (hR : IsTube J gaussLattice R) {z z' : ℂ} (hz : squareNorm z < 1 / 2)
    (hz' : squareNorm z' < 1 / 2) (he : R (z, 0) = R (z', 0)) : z = z' := by
  obtain ⟨-, hl⟩ := (hR.eq_iff _ _).1 he
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hz
  obtain ⟨h3, h4⟩ := max_lt_iff.1 hz'
  have key : ∀ k : ℤ, ∀ a b : ℝ, |a| < 1 / 2 → |b| < 1 / 2 → b - a = k → b = a :=
    fun k a b ha hb hk => by
    have : |(k : ℝ)| < 1 := by rw [← hk]; linarith [abs_sub b a]
    rw [← Int.cast_abs] at this
    have h0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [h0, Int.cast_zero] at hk
    linarith
  exact (Complex.ext (key m _ _ h1 h3 (by simpa using hm))
    (key n _ _ h2 h4 (by simpa using hn))).symm

/-- A point of the square over the cross is on its boundary. -/
theorem le_squareNorm_of_eq (hR : IsTube J gaussLattice R) (hη : 0 < η)
    (hL : ∀ ε, IsTurn 0 (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)) η (L ε))
    (hβ : ∀ ε t y, |y| ≤ 1 →
      β (bandPoint L ε t y) = R (socketBase (!ε) ⟨t, holeLevel ε * (η * y)⟩, 0))
    {z : ℂ} {p : ℝ × ℝ × ℝ} (hp : p ∈ surface) (he : R (z, 0) = β p) :
    squareSide η ≤ squareNorm z := by
  obtain ⟨ε, t, y, -, hy, rfl⟩ := exists_bandPoint_eq hL hp
  rw [hβ ε t y hy] at he
  obtain ⟨-, hl⟩ := (hR.eq_iff _ _).1 he
  have := squareSide_le_squareNorm_socketBase (η := η) (!ε) (z := ⟨t, holeLevel ε * (η * y)⟩)
    (by cases ε <;> simp [holeLevel, abs_mul, abs_of_pos hη] <;> nlinarith [abs_nonneg y]) hl
  simpa using this

/-- Over a point of the boundary curve there is one of the square's. -/
theorem exists_squareNorm_eq (hR : IsTube J gaussLattice R) (hη : 0 < η)
    (hL : ∀ ε, IsTurn 0 (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)) η (L ε))
    (hβ : ∀ ε t y, |y| ≤ 1 →
      β (bandPoint L ε t y) = R (socketBase (!ε) ⟨t, holeLevel ε * (η * y)⟩, 0))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) :
    ∃ z, squareNorm z = squareSide η ∧ R (z, 0) = β p := by
  obtain ⟨ε, t, y, -, hy, rfl⟩ := exists_bandPoint_eq hL (edge_subset_surface hp)
  have hy1 := abs_eq_one_of_bandPoint_mem_edge hy hp
  set g := OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)
  set G := g η with hG
  obtain ⟨hb1, hb2⟩ := squareSide_mem hη
  rw [squareSide] at hb1 hb2
  set b := Int.fract t - 1 / 2 with hb
  have hbabs : |b| ≤ 1 / 2 := by
    rw [hb, abs_le]; constructor <;> linarith [Int.fract_nonneg t, Int.fract_lt_one t]
  -- along the band the point is not over the crossing
  have hbG : |b| ≤ 1 / 2 - G := by
    by_contra! hlt
    obtain ⟨m, hm⟩ : ∃ m : ℤ, |t - m| < G := by
      rcases le_or_gt 0 b with h | h
      · refine ⟨⌊t⌋ + 1, ?_⟩
        rw [abs_of_nonneg h] at hlt
        push_cast
        rw [abs_lt]
        constructor <;> linarith [Int.fract_add_floor t, Int.fract_lt_one t]
      · refine ⟨⌊t⌋, ?_⟩
        rw [abs_of_neg h] at hlt
        rw [abs_lt]
        constructor <;> linarith [Int.fract_add_floor t, Int.fract_nonneg t]
    obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := intermediate_value_Ioo' (f := fun x => -g (η * x)) (a := -1)
      (b := 1) (by norm_num)
      ((OpenPartialHomeomorph.continuous_univBall _ _).comp (continuous_const.mul
        continuous_id)).neg.continuousOn (show t - m ∈ Ioo (-g (η * 1)) (-g (η * -1)) by
          rw [mul_one, mul_neg_one, univBall_quarter_neg, neg_neg]
          exact abs_lt.1 hm)
    have hxa : |x| ≤ 1 := abs_le.2 ⟨hx1.le, hx2.le⟩
    have hLt : circlePoint (L ε t) = squareDir x := by
      rw [← circlePoint_squareTurn, ← (hL ε).crossing x hxa,
        show t = (0 - g (η * x)) + m by linarith, (hL ε).add_int]
      exact circlePoint_eq_circlePoint_iff.2 ⟨-m, by push_cast; ring⟩
    have hx' : |x| < 1 := abs_lt.2 ⟨hx1, hx2⟩
    rw [bandPoint, hLt, rimPoint_squareDir hxa] at hp
    have h' : (x, y, (0 : ℝ)) ∈ edge := by
      cases ε
      · exact hp
      · have := swap_mem_edge hp
        rwa [show sheet true (x, y, (0 : ℝ)) = swap (x, y, 0) from rfl, swap_swap] at this
    rcases h' with h | h
    · have h1 := h.1.2
      simp only [zero_add] at h1
      linarith
    · have h1 : |x| = 1 := h.2
      linarith
  set σ := if 0 ≤ g (holeLevel ε * (η * y)) then (1 : ℝ) else -1 with hσ
  have hgy : g (holeLevel ε * (η * y)) = σ * G ∧ |σ| = 1 := by
    have hpos : 0 < G := by
      have := (strictMono_univBall_real (r := 1 / 4) (by norm_num)) hη
      rwa [univBall_quarter_zero] at this
    have h : holeLevel ε * (η * y) = η ∨ holeLevel ε * (η * y) = -η := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hy1 with rfl | rfl <;> cases ε <;>
        simp [holeLevel]
    rcases h with h | h <;> rw [hσ, h]
    · simp [← hG, hpos.le]
    · rw [univBall_quarter_neg, ← hG, if_neg (by linarith)]
      simp
  obtain ⟨hgy, hσ1⟩ := hgy
  -- the representative in the square
  set c : ℝ := σ * (G - 1 / 2) with hc
  set z : ℂ := if !ε then ⟨b, c⟩ else ⟨-c, b⟩ with hzdef
  have habs : |c| = 1 / 2 - G := by
    rw [hc, abs_mul, hσ1, one_mul, abs_of_nonpos (by linarith)]
    ring
  refine ⟨z, ?_, ?_⟩
  · rw [squareSide, ← hG]
    cases ε <;> simp only [hzdef, squareNorm, Bool.not_false, Bool.not_true, if_true, if_false,
      Bool.false_eq_true, abs_neg, habs]
    · exact max_eq_right hbG
    · exact max_eq_left hbG
  · rw [hβ ε t y hy]
    have hn : ∃ n : ℤ, σ * (1 / 2) + 1 / 2 = n := by
      rw [hσ]; split_ifs
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    obtain ⟨n, hn⟩ := hn
    refine (hR.eq_iff _ _).2 ⟨rfl, mem_gaussLattice.2 ?_⟩
    have hf := Int.fract_add_floor t
    cases ε
    · refine ⟨⟨⌊t⌋ + 1, ?_⟩, ⟨n, ?_⟩⟩
      · simp [socketBase, hzdef, hb]
        linarith
      · simp [socketBase, hzdef, hc]
        linarith
    · refine ⟨⟨1 - n, ?_⟩, ⟨⌊t⌋ + 1, ?_⟩⟩
      · simp [socketBase, hzdef, hc]
        linarith
      · simp [socketBase, hzdef, hb]
        linarith

/-- The cross covers the square outside the open one left by its bands. -/
theorem exists_surface_eq (hR : IsTube J gaussLattice R) (hη : 0 < η)
    (hβ : ∀ ε t y, |y| ≤ 1 →
      β (bandPoint L ε t y) = R (socketBase (!ε) ⟨t, holeLevel ε * (η * y)⟩, 0))
    {z : ℂ} (hz : squareNorm z ≤ 1 / 2) (hb : squareSide η ≤ squareNorm z) :
    ∃ p ∈ surface, β p = R (z, 0) := by
  set g := OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)
  obtain ⟨hre, him⟩ := max_le_iff.1 hz
  -- a coordinate in the band, read across it
  have key : ∀ v : ℝ, |v| ≤ 1 / 2 → squareSide η ≤ |v| →
      ∃ x ∈ Icc (-η) η, ∃ n : ℤ, g x + 1 / 2 - v = n := fun v hv hbv => by
    rw [squareSide] at hbv
    have hiv : ∀ w ∈ Icc (g (-η)) (g η), ∃ x ∈ Icc (-η) η, g x = w := fun w hw =>
      intermediate_value_Icc (by linarith)
        (OpenPartialHomeomorph.continuous_univBall _ _).continuousOn hw
    rw [show g (-η) = -g η from univBall_quarter_neg η] at hiv
    rcases le_or_gt 0 v with h | h
    · rw [abs_of_nonneg h] at hv hbv
      obtain ⟨x, hx, he⟩ := hiv (v - 1 / 2) ⟨by linarith, by linarith⟩
      exact ⟨x, hx, 0, by rw [he]; push_cast; ring⟩
    · rw [abs_of_neg h] at hv hbv
      obtain ⟨x, hx, he⟩ := hiv (v + 1 / 2) ⟨by linarith, by linarith⟩
      exact ⟨x, hx, 1, by rw [he]; push_cast; ring⟩
  have hband : ∀ ε, ∀ x ∈ Icc (-η) η,
      ∃ y, |y| ≤ 1 ∧ holeLevel ε * (η * y) = x := fun ε x hx => by
    refine ⟨holeLevel ε * (x / η), ?_, ?_⟩
    · rw [abs_mul, abs_div, abs_of_pos hη]
      cases ε <;> simp [holeLevel, div_le_one hη, abs_le, hx.1, hx.2]
    · cases ε <;> simp [holeLevel] <;> field_simp
  rcases le_max_iff.1 hb with h | h
  · -- beside a vertical side
    obtain ⟨x, hx, n, hn⟩ := key (-z.re) (by rwa [abs_neg]) (by rwa [abs_neg])
    obtain ⟨y, hy, hyx⟩ := hband true x hx
    refine ⟨_, bandPoint_mem L true (z.im - 1 / 2) hy, ?_⟩
    rw [hβ true _ y hy, hyx]
    refine (hR.eq_iff _ _).2 ⟨rfl, mem_gaussLattice.2 ⟨⟨n - 1, ?_⟩, 0, ?_⟩⟩
    · simp [socketBase, -one_div]
      linarith
    · simp [socketBase]
  · -- beside a horizontal side
    obtain ⟨x, hx, n, hn⟩ := key z.im him h
    obtain ⟨y, hy, hyx⟩ := hband false x hx
    refine ⟨_, bandPoint_mem L false (z.re - 1 / 2) hy, ?_⟩
    rw [hβ false _ y hy, hyx]
    refine (hR.eq_iff _ _).2 ⟨rfl, mem_gaussLattice.2 ⟨⟨0, ?_⟩, -n, ?_⟩⟩
    · simp [socketBase]
    · simp [socketBase, -one_div]
      linarith

/-- **The twist from the parallel circle to the square.** -/
theorem exists_squareTwist [T2Space M] (hR : IsTube J gaussLattice R) (hη : 0 < η)
    (hL : ∀ ε, IsTurn 0 (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)) η (L ε))
    (hβc : ContinuousOn β surface) (hβi : InjOn β surface)
    (hβ : ∀ ε t y, |y| ≤ 1 →
      β (bandPoint L ε t y) = R (socketBase (!ε) ⟨t, holeLevel ε * (η * y)⟩, 0)) :
    ∃ G : ℂ → ℂ, ContinuousOn G {0}ᶜ ∧ InjOn G {0}ᶜ ∧ (∀ x, ‖G x‖ = ‖x‖) ∧
      (∀ x, 3 / 2 ≤ ‖x‖ → G x = x) ∧
      (∀ p ∈ edge, R ((squareSide η / squareNorm (G (edgeMap p))) • G (edgeMap p), 0) = β p) ∧
      Surjective G := by
  obtain ⟨hb1, hb2⟩ := squareSide_mem hη
  set b := squareSide η
  have hEc : ContinuousOn β edge := hβc.mono edge_subset_surface
  have hQ : IsCompact {z : ℂ | squareNorm z = b} :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (isClosed_eq continuous_squareNorm continuous_const) fun z hz => by
        rw [mem_closedBall_zero_iff]
        linarith [Complex.norm_le_abs_re_add_abs_im z, (max_le_iff.1 (le_of_eq hz)).1,
          (max_le_iff.1 (le_of_eq hz)).2]
  -- the graph of the map of circles
  set K : Set ((ℝ × ℝ × ℝ) × ℂ) := {w ∈ edge ×ˢ {z : ℂ | squareNorm z = b} | R (w.2, 0) = β w.1}
  have hK : IsCompact K := by
    have hP := isCompact_edge.prod hQ
    have hf : ContinuousOn (fun w : (ℝ × ℝ × ℝ) × ℂ => (R (w.2, 0), β w.1))
        (edge ×ˢ {z : ℂ | squareNorm z = b}) :=
      (hR.contMDiff.continuous.comp (by fun_prop)).continuousOn.prodMk
        (hEc.comp continuousOn_fst fun w hw => hw.1)
    exact hP.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hP.isClosed isClosed_diagonal)
      inter_subset_left
  set Γ : Set (ℂ × ℂ) := (fun w => (edgeMap w.1, ‖w.2‖⁻¹ • w.2)) '' K
  have hne : ∀ z : ℂ, squareNorm z = b → z ≠ 0 := fun z hz h => by
    simp [h, squareNorm] at hz
    linarith
  have hΓ : IsCompact Γ := by
    refine hK.image_of_continuousOn ((continuousOn_edgeMap.comp continuousOn_fst
      fun w hw => hw.1.1).prodMk ?_)
    exact (continuousOn_snd.norm.inv₀ fun w hw => norm_ne_zero_iff.2 (hne _ hw.1.2)).smul
      continuousOn_snd
  have hdir : ∀ z z' : ℂ, squareNorm z = b → squareNorm z' = b →
      ‖z‖⁻¹ • z = ‖z'‖⁻¹ • z' → z = z' := fun z z' hz hz' he => by
    have h : z = (‖z‖ * ‖z'‖⁻¹) • z' := by
      rw [mul_smul, ← he, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne z hz)), one_smul]
    have h1 := congrArg squareNorm h
    rw [squareNorm_smul (by positivity), hz, hz'] at h1
    have h2 : ‖z‖ * ‖z'‖⁻¹ = 1 := by
      have : (‖z‖ * ‖z'‖⁻¹ - 1) * b = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3 <;> linarith
    rw [h, h2, one_smul]
  have h1 : InjOn Prod.fst Γ := by
    rintro _ ⟨⟨p, z⟩, ⟨⟨hp, hz⟩, he⟩, rfl⟩ _ ⟨⟨p', z'⟩, ⟨⟨hp', hz'⟩, he'⟩, rfl⟩ h
    obtain rfl := bijOn_edgeMap.injOn hp hp' h
    obtain rfl := eq_of_squareNorm_lt hR (hz.trans_lt hb2) (hz'.trans_lt hb2) (he.trans he'.symm)
    rfl
  have h2 : InjOn Prod.snd Γ := by
    rintro _ ⟨⟨p, z⟩, ⟨⟨hp, hz⟩, he⟩, rfl⟩ _ ⟨⟨p', z'⟩, ⟨⟨hp', hz'⟩, he'⟩, rfl⟩ h
    obtain rfl := hdir z z' hz hz' h
    obtain rfl := hβi (edge_subset_surface hp) (edge_subset_surface hp') (he.symm.trans he')
    rfl
  obtain ⟨g, hgc, hgb, hgv⟩ := exists_bijOn_of_graph hΓ h1 h2
  have hfst : Prod.fst '' Γ = sphere (0 : ℂ) 1 := by
    refine Subset.antisymm ?_ fun c hc => ?_
    · rintro _ ⟨_, ⟨⟨p, z⟩, ⟨⟨hp, -⟩, -⟩, rfl⟩, rfl⟩
      exact bijOn_edgeMap.mapsTo hp
    · obtain ⟨p, hp, rfl⟩ := bijOn_edgeMap.surjOn hc
      obtain ⟨z, hz, he⟩ := exists_squareNorm_eq hR hη hL hβ hp
      exact ⟨_, ⟨(p, z), ⟨⟨hp, hz⟩, he⟩, rfl⟩, rfl⟩
  rw [hfst] at hgc hgb
  have hmaps : MapsTo g (sphere 0 1) (sphere 0 1) := fun c hc => by
    obtain ⟨_, ⟨⟨p, z⟩, ⟨⟨-, hz⟩, -⟩, rfl⟩, he⟩ := hgb.mapsTo hc
    rw [← he, mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (𝕜 := ℝ) (hne z hz)
  -- the corners stay
  have hcorner : ∀ x y : ℝ, |x| = 1 → |y| = 1 →
      g (‖(⟨x, y⟩ : ℂ)‖⁻¹ • (⟨x, y⟩ : ℂ)) = ‖(⟨x, y⟩ : ℂ)‖⁻¹ • (⟨x, y⟩ : ℂ) := by
    intro x y hx hy
    obtain ⟨hp, hpe⟩ := edgeMap_corner hx hy
    have hband : bandPoint L false (-OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) (η * x)) y =
        (x, y, 0) := by
      have := (hL false).crossing x hx.le
      rw [zero_sub] at this
      rw [bandPoint, this, circlePoint_squareTurn, rimPoint_squareDir hx.le]
      rfl
    have hz : squareNorm (b • (⟨x, y⟩ : ℂ)) = b := by
      rw [squareNorm_smul (by linarith), squareNorm, hx, hy, max_self, mul_one]
    have hβp : R (b • (⟨x, y⟩ : ℂ), 0) = β (x, y, 0) := by
      rw [← hband, hβ false _ y hy.le]
      refine (hR.eq_iff _ _).2 ⟨rfl, mem_gaussLattice.2 ?_⟩
      simp only [socketBase, holeLevel, b, squareSide]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hx with rfl | rfl <;>
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hy with rfl | rfl <;>
          [refine ⟨⟨0, ?_⟩, 0, ?_⟩; refine ⟨⟨0, ?_⟩, 1, ?_⟩; refine ⟨⟨1, ?_⟩, 0, ?_⟩;
            refine ⟨⟨1, ?_⟩, 1, ?_⟩] <;>
        simp [-one_div, univBall_quarter_neg] <;> ring
    have := hgv _ ⟨((x, y, 0), b • (⟨x, y⟩ : ℂ)), ⟨⟨hp, hz⟩, hβp⟩, rfl⟩
    simp only [hpe] at this
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith), smul_smul]
    congr 1
    field_simp
  have hcp : ∀ t x y : ℝ, |x| = 1 → |y| = 1 → Real.cos (2 * Real.pi * t) = x * (√2 / 2) →
      Real.sin (2 * Real.pi * t) = y * (√2 / 2) → g (circlePoint t) = circlePoint t := by
    intro t x y hx hy hcos hsin
    have hn : ‖(⟨x, y⟩ : ℂ)‖⁻¹ = √2 / 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only
      rw [← abs_mul_abs_self x, ← abs_mul_abs_self y, hx, hy, one_mul, one_add_one_eq_two,
        inv_eq_iff_eq_inv, inv_div, eq_div_iff (by positivity)]
      exact Real.mul_self_sqrt zero_le_two
    have hc : circlePoint t = ‖(⟨x, y⟩ : ℂ)‖⁻¹ • (⟨x, y⟩ : ℂ) := by
      rw [hn, circlePoint]
      refine Complex.ext ?_ ?_
      · rw [Complex.exp_ofReal_mul_I_re, hcos, Complex.smul_re, smul_eq_mul, mul_comm]
      · rw [Complex.exp_ofReal_mul_I_im, hsin, Complex.smul_im, smul_eq_mul, mul_comm]
    rw [hc, hcorner x y hx hy]
  have e1 : 2 * Real.pi * (-1 / 8) = -(Real.pi / 4) := by ring
  have e2 : 2 * Real.pi * (1 / 8) = Real.pi / 4 := by ring
  have e3 : 2 * Real.pi * (3 / 8) = Real.pi - Real.pi / 4 := by ring
  obtain ⟨G, hGc, hGi, hGn, hGfix, hGs, hGo⟩ := exists_circleTwist hgc hgb.injOn hmaps
    (t₀ := -1 / 8) (t₁ := 1 / 8) (t₂ := 3 / 8) (a₀ := -1 / 8) (a₁ := 1 / 8) (a₂ := 3 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hcp _ 1 (-1) (by norm_num) (by norm_num) (by rw [e1]; simp) (by rw [e1]; simp))
    (hcp _ 1 1 (by norm_num) (by norm_num) (by rw [e2]; simp) (by rw [e2]; simp))
    (hcp _ (-1) 1 (by norm_num) (by norm_num) (by rw [e3]; simp) (by rw [e3]; simp))
  refine ⟨G, hGc, hGi, hGn, hGfix, fun p hp => ?_, hGo⟩
  obtain ⟨z, hz, he⟩ := exists_squareNorm_eq hR hη hL hβ hp
  have hv : g (edgeMap p) = ‖z‖⁻¹ • z := hgv _ ⟨(p, z), ⟨⟨hp, hz⟩, he⟩, rfl⟩
  rw [hGs _ (bijOn_edgeMap.mapsTo hp), hv, squareNorm_smul (by positivity), hz, smul_smul]
  rw [show b / (‖z‖⁻¹ * b) * ‖z‖⁻¹ = 1 by
    have := norm_ne_zero_iff.2 (hne z hz); field_simp, one_smul, he]

end DiscEmbedding.StageEmbedding
