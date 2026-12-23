import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.SocketTurn

/-!
# The cross of two sockets

Two framed circles crossing once, in thin bands, are a copy of the middle surface of the saddle
block: the lower strip goes to the first band, the upper one to the second, and the square to the
crossing, so that the sockets leave on the sides of the two holes.

## Main definitions

* `DiscEmbedding.StageEmbedding.IsCrossing`: framed circles crossing once.
* `DiscEmbedding.StageEmbedding.bandPoint`: the point of the surface over a point of a band.

## Main results

* `DiscEmbedding.StageEmbedding.exists_crossBase`: the surface onto the cross.
-/

open Set Metric Complex
open Function hiding swap
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding.StageEmbedding

open SaddleBlock StageHandle

/-- The lower and upper strips meet in the crossing square. -/
theorem eq_square_of_mem_stripA {p : ℝ × ℝ × ℝ} (h : p ∈ stripA) (h' : swap p ∈ stripA) :
    |p.1| ≤ 1 ∧ |p.2.1| ≤ 1 ∧ p = (p.1, p.2.1, 0) := by
  have h1 := (z_mem_of_stripA h).2
  have h2 := (z_mem_of_stripA h').2
  simp only [swap] at h2
  have hz : p.2.2 = 0 := by linarith
  exact ⟨h'.1, h.1, Prod.ext rfl (Prod.ext rfl hz)⟩

/-- The point of the surface over the point at `t` along and `y` across the band of a socket. -/
def bandPoint (L : Bool → ℝ → ℝ) (ε : Bool) (t y : ℝ) : ℝ × ℝ × ℝ :=
  sheet ε (rimPoint (circlePoint (L ε t)) y)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- Two framed circles cross once, near `c` along each, in lines read in the parametrisations `φ`,
and meet nowhere else nearby. -/
structure IsCrossing (J : ModelWithCorners ℝ EM HM) (C : Bool → ℂ × ℂ → M) (c : Bool → ℝ)
    (φ : Bool → ℝ → ℝ) (κ : ℝ) : Prop where
  /-- They are framed circles. -/
  isTube : ∀ ε, IsTube J circlePeriods (C ε)
  /-- The parametrisations are continuous. -/
  continuous : ∀ ε, Continuous (φ ε)
  /-- The parametrisations increase. -/
  strictMono : ∀ ε, StrictMono (φ ε)
  /-- The neighbourhood is not empty. -/
  pos : 0 < κ
  /-- At the crossing each is the other with the fibre coordinate reversed. -/
  crossing : ∀ (t u : ℝ) (v : ℂ), |t| ≤ κ → |u| ≤ κ → ‖v‖ ≤ κ →
    C false (⟨c false - φ false t, -u⟩, v) = C true (⟨c true - φ true u, t⟩, -v)
  /-- They meet there only. -/
  meet : ∀ z z' : ℂ, |z.im| ≤ κ → |z'.im| ≤ κ → C false (z, 0) = C true (z', 0) →
    ∃ m m' : ℤ, z.re = c false - φ false z'.im + m ∧ z'.re = c true - φ true (-z.im) + m'

/-- Functions along a socket: continuous increasing bijections of the line commuting with whole
turns which read the crossing as the square. -/
structure IsTurn (c : ℝ) (φ : ℝ → ℝ) (η : ℝ) (L : ℝ → ℝ) : Prop where
  /-- It is continuous. -/
  continuous : Continuous L
  /-- It increases. -/
  strictMono : StrictMono L
  /-- It is onto. -/
  surjective : Surjective L
  /-- It commutes with a whole turn. -/
  add_one : ∀ t, L (t + 1) = L t + 1
  /-- It reads the crossing as the square. -/
  crossing : ∀ x, |x| ≤ 1 → L (c - φ (η * x)) = squareTurn x

theorem IsTurn.add_int {c η : ℝ} {φ L : ℝ → ℝ} (h : IsTurn c φ η L) (t : ℝ) (n : ℤ) :
    L (t + n) = L t + n := by
  have hper : Periodic (fun t => L t - t) 1 := fun t => by simp [h.add_one]
  have := hper.int_mul n t
  simp only [mul_one] at this
  linarith

theorem IsTurn.eq_add_int {c η : ℝ} {φ L : ℝ → ℝ} (h : IsTurn c φ η L) {a b : ℝ}
    (he : circlePoint (L a) = circlePoint (L b)) : ∃ n : ℤ, b = a + n := by
  obtain ⟨n, hn⟩ := circlePoint_eq_circlePoint_iff.1 he
  exact ⟨n, h.strictMono.injective (by rw [h.add_int]; linarith)⟩

variable {J : ModelWithCorners ℝ EM HM} {C : Bool → ℂ × ℂ → M} {c : Bool → ℝ}
  {φ : Bool → ℝ → ℝ} {κ η : ℝ} {L : Bool → ℝ → ℝ}

theorem bandPoint_mem (L : Bool → ℝ → ℝ) (ε : Bool) (t : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    bandPoint L ε t y ∈ surface := by
  have h := rimPoint_mem (norm_circlePoint (L ε t)) hy
  cases ε
  · exact Or.inl h
  · exact swap_mem_surface (Or.inl h)

theorem exists_bandPoint_eq (hL : ∀ ε, IsTurn (c ε) (φ ε) η (L ε)) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ surface) :
    ∃ ε t y, t ∈ Icc (0 : ℝ) 1 ∧ |y| ≤ 1 ∧ bandPoint L ε t y = p := by
  have key : ∀ ε, sheet ε p ∈ stripA →
      ∃ t y, t ∈ Icc (0 : ℝ) 1 ∧ |y| ≤ 1 ∧ bandPoint L ε t y = p := fun ε h => by
    obtain ⟨e, he, hep⟩ := exists_rimPoint_eq h
    obtain ⟨θ, rfl⟩ : ∃ θ, circlePoint θ = e :=
      ⟨arg e / (2 * Real.pi), by
        rw [circlePoint, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
        simpa [he] using norm_mul_exp_arg_mul_I e⟩
    obtain ⟨t, rfl⟩ := (hL ε).surjective θ
    refine ⟨Int.fract t, _, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, h.1, ?_⟩
    rw [bandPoint, Int.fract, sub_eq_add_neg, ← Int.cast_neg, (hL ε).add_int,
      show circlePoint (L ε t + (-⌊t⌋ : ℤ)) = circlePoint (L ε t) from
        circlePoint_eq_circlePoint_iff.2 ⟨⌊t⌋, by push_cast; ring⟩, hep, sheet_sheet]
  rcases hp with h | h
  · exact ⟨false, key false h⟩
  · exact ⟨true, key true h⟩

/-- **The surface onto the cross.** -/
theorem exists_crossBase [T2Space M] [IsManifold J ∞ M] (hC : IsCrossing J C c φ κ) (hη : 0 < η)
    (hηκ : η ≤ κ) (hL : ∀ ε, IsTurn (c ε) (φ ε) η (L ε)) :
    ∃ β : ℝ × ℝ × ℝ → M, ContinuousOn β surface ∧ InjOn β surface ∧
      ∀ ε t y, |y| ≤ 1 → β (bandPoint L ε t y) = C ε (⟨t, holeLevel ε * (η * y)⟩, 0) := by
  have : Nonempty M := ⟨C false 0⟩
  have hper : ∀ ε (t y : ℝ) (n : ℤ), C ε (⟨t + n, y⟩, 0) = C ε (⟨t, y⟩, 0) := fun ε t y n => by
    rw [show (⟨t + n, y⟩ : ℂ) = ⟨t, y⟩ + n from Complex.ext (by simp) (by simp)]
    exact (hC.isTube ε).apply_add (mem_circlePeriods.2 ⟨n, rfl⟩) _ _
  let f : Bool × ℝ × ℝ → (ℝ × ℝ × ℝ) × M := fun q =>
    (bandPoint L q.1 q.2.1 q.2.2, C q.1 (⟨q.2.1, holeLevel q.1 * (η * q.2.2)⟩, 0))
  set K : Set (Bool × ℝ × ℝ) := univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hf : Continuous f := by
    refine continuous_prod_of_discrete_left.2 fun ε => ?_
    have hc : Continuous fun q : ℝ × ℝ => circlePoint (L ε q.1) := by
      unfold circlePoint
      exact ((continuous_ofReal.comp (continuous_const.mul
        ((hL ε).continuous.comp continuous_fst))).mul continuous_const).cexp
    refine ((continuous_sheet ε).comp (continuous_rimPoint.comp (hc.prodMk continuous_snd))).prodMk
      ((hC.isTube ε).contMDiff.continuous.comp ?_)
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hG : IsCompact (f '' K) :=
    (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)).image hf
  -- one point of the surface has one image, and conversely
  have hcross : ∀ (t t' y y' : ℝ), |y| ≤ 1 → |y'| ≤ 1 →
      (bandPoint L false t y = bandPoint L true t' y' ↔
        C false (⟨t, holeLevel false * (η * y)⟩, 0) =
          C true (⟨t', holeLevel true * (η * y')⟩, 0)) := by
    intro t t' y y' hy hy'
    simp only [holeLevel, neg_mul, one_mul]
    constructor
    · intro he
      have h1 : rimPoint (circlePoint (L false t)) y =
          swap (rimPoint (circlePoint (L true t')) y') := he
      obtain ⟨hx, -, hp⟩ := eq_square_of_mem_stripA (rimPoint_mem (norm_circlePoint _) hy)
        (by rw [h1, swap_swap]; exact rimPoint_mem (norm_circlePoint _) hy')
      set x := (rimPoint (circlePoint (L false t)) y).1
      rw [show (rimPoint (circlePoint (L false t)) y).2.1 = y from rfl] at hp
      obtain ⟨e1, -⟩ := rimPoint_injective (hp.trans (rimPoint_squareDir hx y).symm)
      have hp' : rimPoint (circlePoint (L true t')) y' = (y, x, 0) := by
        rw [← swap_swap (rimPoint (circlePoint (L true t')) y'), ← h1, hp]
        simp [swap]
      have hyx : y' = x := congrArg (fun r => r.2.1) hp'
      rw [hyx] at hp' ⊢
      obtain ⟨e2, -⟩ := rimPoint_injective (hp'.trans (rimPoint_squareDir hy x).symm)
      rw [← circlePoint_squareTurn, ← (hL false).crossing _ hx] at e1
      rw [← circlePoint_squareTurn, ← (hL true).crossing _ hy] at e2
      obtain ⟨m, hm⟩ := (hL false).eq_add_int e1.symm
      obtain ⟨m', hm'⟩ := (hL true).eq_add_int e2.symm
      rw [hm, hm', hper, hper]
      simpa using hC.crossing (η * x) (η * y) 0
        (by rw [abs_mul, abs_of_pos hη]; nlinarith [abs_nonneg x])
        (by rw [abs_mul, abs_of_pos hη]; nlinarith [abs_nonneg y]) (by simpa using hC.pos.le)
    · intro he
      obtain ⟨m, m', hm, hm'⟩ := hC.meet _ _
        (by rw [abs_neg, abs_mul, abs_of_pos hη]; nlinarith [abs_nonneg y])
        (by rw [abs_mul, abs_of_pos hη]; nlinarith [abs_nonneg y']) he
      simp only [neg_neg] at hm hm'
      have e1 : circlePoint (L false t) = squareDir y' := by
        rw [hm, (hL false).add_int, (hL false).crossing _ hy', ← circlePoint_squareTurn]
        exact circlePoint_eq_circlePoint_iff.2 ⟨-m, by push_cast; ring⟩
      have e2 : circlePoint (L true t') = squareDir y := by
        rw [hm', (hL true).add_int, (hL true).crossing _ hy, ← circlePoint_squareTurn]
        exact circlePoint_eq_circlePoint_iff.2 ⟨-m', by push_cast; ring⟩
      simp only [bandPoint, e1, e2, rimPoint_squareDir hy', rimPoint_squareDir hy, sheet]
      simp [swap]
  have hsame : ∀ ε (t t' y y' : ℝ), |y| ≤ 1 → |y'| ≤ 1 →
      (bandPoint L ε t y = bandPoint L ε t' y' ↔
        C ε (⟨t, holeLevel ε * (η * y)⟩, 0) = C ε (⟨t', holeLevel ε * (η * y')⟩, 0)) := by
    intro ε t t' y y' hy hy'
    constructor
    · intro he
      obtain ⟨e1, rfl⟩ := rimPoint_injective ((Function.LeftInverse.injective (sheet_sheet ε)) he)
      obtain ⟨n, rfl⟩ := (hL ε).eq_add_int e1
      exact (hper ε t _ n).symm
    · intro he
      obtain ⟨-, h2⟩ := ((hC.isTube ε).eq_iff _ _).1 he
      obtain ⟨n, hn⟩ := mem_circlePeriods.1 h2
      have e1 : t' = t + n := by
        have := congrArg Complex.re hn
        simp at this
        linarith
      have e2 : y' = y := by
        have := congrArg Complex.im hn
        simp at this
        have hne : holeLevel ε ≠ 0 := by cases ε <;> simp [holeLevel]
        exact mul_left_cancel₀ hη.ne' (mul_left_cancel₀ hne (by linarith))
      rw [bandPoint, bandPoint, e1, e2, (hL ε).add_int,
        show circlePoint (L ε t + n) = circlePoint (L ε t) from
          circlePoint_eq_circlePoint_iff.2 ⟨-n, by push_cast; ring⟩]
  have hall : ∀ q ∈ K, ∀ q' ∈ K, (f q).1 = (f q').1 ↔ (f q).2 = (f q').2 := by
    rintro ⟨ε, t, y⟩ ⟨-, -, hy⟩ ⟨ε', t', y'⟩ ⟨-, -, hy'⟩
    have hy := abs_le.2 hy
    have hy' := abs_le.2 hy'
    cases ε <;> cases ε'
    · exact hsame false t t' y y' hy hy'
    · exact hcross t t' y y' hy hy'
    · exact ⟨fun h => ((hcross t' t y' y hy' hy).1 h.symm).symm,
        fun h => ((hcross t' t y' y hy' hy).2 h.symm).symm⟩
    · exact hsame true t t' y y' hy hy'
  obtain ⟨β, hβc, hβb, hβv⟩ := exists_bijOn_of_graph hG
    (by
      rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ he
      exact Prod.ext he ((hall q hq q' hq').1 he))
    (by
      rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ he
      exact Prod.ext ((hall q hq q' hq').2 he) he)
  have hfst : Prod.fst '' (f '' K) = surface := by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨_, ⟨⟨ε, t, y⟩, ⟨-, -, hy⟩, rfl⟩, rfl⟩
      exact bandPoint_mem L ε t (abs_le.2 hy)
    · obtain ⟨ε, t, y, ht, hy, rfl⟩ := exists_bandPoint_eq hL hp
      exact ⟨_, ⟨(ε, t, y), ⟨trivial, ht, abs_le.1 hy⟩, rfl⟩, rfl⟩
  rw [hfst] at hβc hβb
  refine ⟨β, hβc, hβb.injOn, fun ε t y hy => ?_⟩
  have h1 : bandPoint L ε (Int.fract t) y = bandPoint L ε t y := by
    rw [bandPoint, bandPoint, Int.fract, sub_eq_add_neg, ← Int.cast_neg, (hL ε).add_int,
      show circlePoint (L ε t + (-⌊t⌋ : ℤ)) = circlePoint (L ε t) from
        circlePoint_eq_circlePoint_iff.2 ⟨⌊t⌋, by push_cast; ring⟩]
  rw [← h1, hβv _ ⟨(ε, Int.fract t, y),
    ⟨trivial, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, abs_le.1 hy⟩, rfl⟩]
  show C ε _ = _
  rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, hper]

end DiscEmbedding.StageEmbedding
