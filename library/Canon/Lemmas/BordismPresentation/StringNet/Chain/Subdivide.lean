import Canon.Lemmas.BordismPresentation.StringNet.Chain.Polygon
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Rim

/-!
# Subdivided polygons and the marks on the rim of the square

Cutting every side of a polygon into equally long parts gives the same polygon. The marks at
equally spaced times on the rim of the square, their number a multiple of four, are the corners
of the square seen as a polygon.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet

variable {ι : Type*} {s : Set ι} {next : ι → ι} {pos : ι → ℂ} {q : ℕ}

/-- The next part of a side cut into `q` parts, or the first part of the next side. -/
def nextPart (next : ι → ι) (a : ι × Fin q) : ι × Fin q :=
  if h : a.2.1 + 1 < q then (a.1, ⟨a.2.1 + 1, h⟩) else (next a.1, ⟨0, a.2.pos⟩)

/-- The starts of the parts of the sides. -/
noncomputable def partPoint (next : ι → ι) (pos : ι → ℂ) (a : ι × Fin q) : ℂ :=
  sidePoint next pos a.1 ((a.2.1 : ℝ) / q)

theorem partPoint_nextPart (a : ι × Fin q) :
    partPoint next pos (nextPart next a) = sidePoint next pos a.1 (((a.2.1 : ℝ) + 1) / q) := by
  unfold nextPart
  split_ifs with h
  · simp [partPoint]
  · have hq : (a.2.1 : ℝ) + 1 = q := by
      have : a.2.1 + 1 = q := by omega
      exact_mod_cast this
    have : (q : ℝ) ≠ 0 := by exact_mod_cast a.2.pos.ne'
    simp [partPoint, hq, div_self this]

/-- A point of a part is a point of the side. -/
theorem sidePoint_nextPart (a : ι × Fin q) (u : ℝ) :
    sidePoint (nextPart next) (partPoint next pos) a u =
      sidePoint next pos a.1 (((a.2.1 : ℝ) + u) / q) := by
  rw [sidePoint, partPoint_nextPart, partPoint, sidePoint_eq, sidePoint_eq, sidePoint_eq,
    AffineMap.lineMap_apply_module]
  match_scalars <;> ring

theorem sideHeight_nextPart (a : ι × Fin q) (z : ℂ) :
    sideHeight (nextPart next) (partPoint next pos) a z = sideHeight next pos a.1 z / q := by
  rw [sideHeight, partPoint_nextPart, partPoint]
  simp only [sideHeight, sidePoint_eq, cross, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem part_start_mem (a : Fin q) : (a.1 : ℝ) / q ∈ Ico (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < q := by exact_mod_cast a.pos
  exact ⟨by positivity, (div_lt_one hn).2 (by exact_mod_cast a.2)⟩

namespace IsPolygon

variable (h : IsPolygon s next pos)
include h

theorem injOn_nextPart : InjOn (nextPart (q := q) next) (s ×ˢ univ) := by
  rintro ⟨i, r⟩ ⟨hi, -⟩ ⟨j, u⟩ ⟨hj, -⟩ e
  simp only [nextPart] at e
  have := r.2; have := u.2
  split_ifs at e with h1 h2 h3 <;> simp only [Prod.mk.injEq, Fin.ext_iff] at e
  · exact Prod.ext e.1 (Fin.ext (show r.1 = u.1 by omega))
  · omega
  · omega
  · exact Prod.ext (h.injOn_next hi hj e.1) (Fin.ext (show r.1 = u.1 by omega))

/-- Sides cut into parts make the same polygon. -/
theorem subdivide (hq : 0 < q) :
    IsPolygon (s ×ˢ (univ : Set (Fin q))) (nextPart next) (partPoint next pos) where
  finite := h.finite.prod finite_univ
  nonempty := h.nonempty.prod ⟨⟨0, hq⟩, trivial⟩
  mapsTo := fun a ha => by
    unfold nextPart
    split_ifs <;> exact ⟨by first | exact ha.1 | exact h.mapsTo ha.1, trivial⟩
  injOn_next := h.injOn_nextPart
  injOn := fun a ha b hb e => by
    obtain ⟨e1, e2⟩ := h.sidePoint_inj ha.1 hb.1 (part_start_mem _) (part_start_mem _) e
    refine Prod.ext e1 (Fin.ext ?_)
    have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    exact_mod_cast (div_left_inj' this).1 e2
  weak := fun a ha b hb => by
    rw [sideHeight_nextPart]
    exact div_nonneg (h.sidePoint_mem hb.1 (Ico_subset_Icc_self (part_start_mem _)) a.1 ha.1)
      (Nat.cast_nonneg q)
  strict := fun a ha => by
    obtain ⟨j, hj, hpos⟩ := h.strict a.1 ha.1
    refine ⟨(j, ⟨0, hq⟩), ⟨hj, trivial⟩, ?_⟩
    rw [sideHeight_nextPart]
    exact div_pos (by simpa [partPoint] using hpos) (by exact_mod_cast hq)

omit h in
theorem polygon_subdivide (hq : 0 < q) :
    polygon (s ×ˢ (univ : Set (Fin q))) (nextPart next) (partPoint next pos) =
      polygon s next pos := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  ext z
  refine ⟨fun hz i hi => ?_, fun hz a ha => ?_⟩
  · have := hz (i, ⟨0, hq⟩) ⟨hi, trivial⟩
    rwa [sideHeight_nextPart, le_div_iff₀ hq', zero_mul] at this
  · rw [sideHeight_nextPart]
    exact div_nonneg (hz _ ha.1) hq'.le

omit h in
theorem openPolygon_subdivide (hq : 0 < q) :
    openPolygon (s ×ˢ (univ : Set (Fin q))) (nextPart next) (partPoint next pos) =
      openPolygon s next pos := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  ext z
  refine ⟨fun hz i hi => ?_, fun hz a ha => ?_⟩
  · have := hz (i, ⟨0, hq⟩) ⟨hi, trivial⟩
    rwa [sideHeight_nextPart, lt_div_iff₀ hq', zero_mul] at this
  · rw [sideHeight_nextPart]
    exact div_pos (hz _ ha.1) hq'

end IsPolygon

/-- The indices `k` number the points of `s` from `0` to `N - 1` in the order of `next`. -/
structure IsNumbering (s : Set ι) (next : ι → ι) (k : ι → ℕ) (N : ℕ) : Prop where
  bijOn : BijOn k s (Iio N)
  mapsTo : MapsTo next s s
  step : ∀ i ∈ s, k (next i) = (k i + 1) % N

/-- A numbering numbers the parts. -/
theorem IsNumbering.subdivide {k : ι → ℕ} {N : ℕ} (h : IsNumbering s next k N) (hq : 0 < q) :
    IsNumbering (s ×ˢ (univ : Set (Fin q))) (nextPart next) (fun a => q * k a.1 + a.2.1)
      (q * N) where
  bijOn := by
    refine ⟨fun a ha => ?_, fun a ha b hb e => ?_, fun n hn => ?_⟩
    · have h1 : k a.1 + 1 ≤ N := h.bijOn.mapsTo ha.1
      show q * k a.1 + a.2.1 < q * N
      nlinarith [a.2.2, Nat.mul_le_mul_left q h1]
    · have e2 : a.2.1 = b.2.1 := by
        have := congrArg (· % q) e
        simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt a.2.2, Nat.mod_eq_of_lt b.2.2] using this
      refine Prod.ext (h.bijOn.injOn ha.1 hb.1 (Nat.eq_of_mul_eq_mul_left hq ?_)) (Fin.ext e2)
      simp only [e2] at e
      omega
    · obtain ⟨i, hi, hi'⟩ := h.bijOn.surjOn (show n / q ∈ Iio N from
        Nat.div_lt_of_lt_mul hn)
      exact ⟨(i, ⟨n % q, Nat.mod_lt _ hq⟩), ⟨hi, trivial⟩, by
        simp [hi', Nat.div_add_mod]⟩
  mapsTo := fun a ha => by
    unfold nextPart
    split_ifs <;> exact ⟨by first | exact ha.1 | exact h.mapsTo ha.1, trivial⟩
  step := fun a ha => by
    have h1 : k a.1 < N := h.bijOn.mapsTo ha.1
    simp only [nextPart]
    split_ifs with hr
    · rw [Nat.mod_eq_of_lt (by nlinarith [Nat.mul_le_mul_left q h1])]
      simp [add_assoc]
    · have hr' : a.2.1 + 1 = q := by have := a.2.2; omega
      simp only [h.step a.1 ha.1, add_zero]
      rw [add_assoc, hr', ← Nat.mul_succ, ← Nat.mul_mod_mul_left]

/-- The rim is straight between consecutive times of a grid with the corners among them. -/
theorem rim_eq_of_grid {M k : ℕ} (hk : k < 4 * M) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    rim (((k : ℝ) + u) / (4 * M : ℕ)) = AffineMap.lineMap (rim ((k : ℝ) / (4 * M : ℕ)))
      (rim (((k : ℝ) + 1) / (4 * M : ℕ))) u := by
  have hM : 0 < M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set N : ℝ := ((4 * M : ℕ) : ℝ) with hN
  have hN' : N = 4 * M := by simp [hN]
  have hx : ∀ v ∈ Icc (0 : ℝ) 1, ((k : ℝ) + v) / N ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) := by
    intro v hv
    constructor <;> gcongr <;> first | linarith [hv.1] | linarith [hv.2]
  have h0 := hx 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hx 1 ⟨zero_le_one, le_rfl⟩
  have hxu := hx u hu
  rw [add_zero] at h0
  -- the interval is inside a quarter
  have hq : ∀ m : ℕ, k < m * M → ((k : ℝ) + 1) / N ≤ m / 4 := fun m hm => by
    have : (k : ℝ) + 1 ≤ m * M := by exact_mod_cast hm
    rw [hN', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hq' : ∀ m : ℕ, m * M ≤ k → (m : ℝ) / 4 ≤ (k : ℝ) / N := fun m hm => by
    have : (m : ℝ) * M ≤ k := by exact_mod_cast hm
    rw [hN', div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have eval : ∀ (A B : ℂ), (∀ x ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N), rim x = A + x • B) →
      rim (((k : ℝ) + u) / N) =
        AffineMap.lineMap (rim ((k : ℝ) / N)) (rim (((k : ℝ) + 1) / N)) u := by
    intro A B h
    rw [h _ hxu, h _ h0, h _ h1, AffineMap.lineMap_apply_module]
    match_scalars <;> ring
  by_cases hk1 : k < 1 * M
  · refine eval 0 4 fun x hx => ?_
    have := hq 1 hk1; push_cast at this
    rw [rim, if_pos (by linarith [hx.2])]
    apply Complex.ext <;> simp; ring
  have hl1 := hq' 1 (by omega)
  push_cast at hl1
  by_cases hk2 : k < 2 * M
  · refine eval (1 - Complex.I) (4 * Complex.I) fun x hx => ?_
    have := hq 2 hk2; push_cast at this
    by_cases h4 : x ≤ 1 / 4
    · obtain rfl : x = 1 / 4 := le_antisymm h4 (hl1.trans hx.1)
      norm_num [rim, Complex.ext_iff]
    · rw [rim, if_neg h4, if_pos (by linarith [hx.2])]
      apply Complex.ext <;> simp; ring
  have hl2 := hq' 2 (by omega)
  push_cast at hl2
  by_cases hk3 : k < 3 * M
  · refine eval (3 + Complex.I) (-4) fun x hx => ?_
    have := hq 3 hk3; push_cast at this
    by_cases h4 : x ≤ 1 / 2
    · obtain rfl : x = 1 / 2 := by linarith [hx.1]
      norm_num [rim, Complex.ext_iff]
    · rw [rim, if_neg (by linarith [hx.1]), if_neg h4, if_pos (by linarith [hx.2])]
      apply Complex.ext <;> simp; ring
  have hl3 := hq' 3 (by omega)
  push_cast at hl3
  refine eval (4 * Complex.I) (-(4 * Complex.I)) fun x hx => ?_
  by_cases h4 : x ≤ 3 / 4
  · obtain rfl : x = 3 / 4 := by linarith [hx.1]
    norm_num [rim, Complex.ext_iff]
  · rw [rim, if_neg (by linarith [hx.1]), if_neg (by linarith [hx.1]), if_neg h4]
    apply Complex.ext <;> simp; ring

/-- The marks on the rim of the square at the times given by a numbering. -/
noncomputable def rimMark (k : ι → ℕ) (N : ℕ) (i : ι) : ℂ :=
  rim ((k i : ℝ) / N)

namespace IsNumbering

variable {k : ι → ℕ} {M : ℕ} (h : IsNumbering s next k (4 * M))
include h

theorem rimMark_next {i : ι} (hi : i ∈ s) :
    rimMark k (4 * M) (next i) = rim (((k i : ℝ) + 1) / (4 * M : ℕ)) := by
  have h1 : k i < 4 * M := h.bijOn.mapsTo hi
  rw [rimMark, h.step i hi]
  rcases Nat.lt_or_ge (k i + 1) (4 * M) with h2 | h2
  · rw [Nat.mod_eq_of_lt h2]; norm_num
  · have h3 : k i + 1 = 4 * M := le_antisymm h1 h2
    have h4 : ((k i : ℝ) + 1) = ((4 * M : ℕ) : ℝ) := by rw [← h3]; norm_num
    rw [h3, Nat.mod_self, h4, div_self (by exact_mod_cast (show 4 * M ≠ 0 by omega))]
    norm_num [rim]

/-- A side point is a point of the rim. -/
theorem sidePoint_rimMark {i : ι} (hi : i ∈ s) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    sidePoint next (rimMark k (4 * M)) i u = rim (((k i : ℝ) + u) / (4 * M : ℕ)) := by
  rw [sidePoint, h.rimMark_next hi, rimMark, ← rim_eq_of_grid (h.bijOn.mapsTo hi) hu]

/-- The heights over the sides are the distances from the lines of the sides of the square. -/
theorem sideHeight_rimMark {i : ι} (hi : i ∈ s) (z : ℂ) :
    sideHeight next (rimMark k (4 * M)) i z = (M : ℝ)⁻¹ *
      (if k i < M then z.im else if k i < 2 * M then 1 - z.re
        else if k i < 3 * M then 1 - z.im else z.re) := by
  have hlt : k i < 4 * M := h.bijOn.mapsTo hi
  have hM : 0 < M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM0 : (M : ℝ) ≠ 0 := hM'.ne'
  rw [sideHeight, h.rimMark_next hi, rimMark]
  have e : ((4 * M : ℕ) : ℝ) = 4 * M := by norm_num
  rw [e]
  set x := (k i : ℝ) / (4 * M) with hx
  have hy : ((k i : ℝ) + 1) / (4 * M) = x + 1 / (4 * M) := by rw [hx]; ring
  rw [hy]
  have b : ∀ m : ℕ, k i < m * M → x + 1 / (4 * M) ≤ m / 4 := fun m hm => by
    have : (k i : ℝ) + 1 ≤ m * M := by exact_mod_cast hm
    rw [← hy, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have b' : ∀ m : ℕ, m * M ≤ k i → (m : ℝ) / 4 ≤ x := fun m hm => by
    have : (m : ℝ) * M ≤ k i := by exact_mod_cast hm
    rw [hx, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hε : (0 : ℝ) < 1 / (4 * M) := by positivity
  split_ifs with h1 h2 h3
  · have := b 1 (by omega); push_cast at this
    rw [rim, if_pos (by linarith), rim, if_pos (by linarith)]
    simp [cross]; field_simp; left; ring
  · have := b 2 (by omega); have hl := b' 1 (by omega); push_cast at this hl
    rw [rim, if_neg (by linarith), if_pos (by linarith), rim]
    split_ifs with h4 h5
    · have : x = 1 / 4 := by linarith
      simp [cross, this]; field_simp; ring
    · simp [cross]; field_simp; ring
    · linarith
    · linarith
  · have := b 3 (by omega); have hl := b' 2 (by omega); push_cast at this hl
    rw [rim, if_neg (by linarith), if_neg (by linarith), if_pos (by linarith), rim]
    split_ifs with h4 h5 h6
    · linarith
    · have : x = 1 / 2 := by linarith
      simp [cross, this]; field_simp; ring
    · simp [cross]; field_simp; ring
    · linarith
  · have hl := b' 3 (by omega); push_cast at hl
    rw [rim, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), rim]
    split_ifs with h4 h5 h6
    · linarith
    · linarith
    · have : x = 3 / 4 := by linarith
      simp [cross, this]; field_simp; ring
    · simp [cross]; field_simp; ring

theorem exists_mark (m : ℕ) (hm : m < 4) (hM : 0 < M) :
    ∃ i ∈ s, k i = m * M ∧ rimMark k (4 * M) i = rim ((m : ℝ) / 4) := by
  obtain ⟨i, hi, e⟩ := h.bijOn.surjOn (show m * M ∈ Iio (4 * M) from
    Nat.mul_lt_mul_of_pos_right hm hM)
  refine ⟨i, hi, e, ?_⟩
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [rimMark, e]
  push_cast
  rw [mul_div_mul_right _ _ hM']

theorem rimMark_mem {i : ι} (hi : i ∈ s) : rimMark k (4 * M) i ∈ unitSquare := by
  have hlt : k i < 4 * M := h.bijOn.mapsTo hi
  have hN : (0 : ℝ) < (4 * M : ℕ) := by exact_mod_cast (Nat.zero_lt_of_lt hlt)
  exact (rim_mem ⟨by positivity, (div_le_one hN).2 (by exact_mod_cast hlt.le)⟩).1

/-- The marks are the corners of a polygon, the square. -/
theorem isPolygon (hs : s.Finite) (hM : 0 < M) : IsPolygon s next (rimMark k (4 * M)) where
  finite := hs
  nonempty := (h.exists_mark 0 (by norm_num) hM).imp fun _ hi => hi.1
  mapsTo := h.mapsTo
  injOn_next := fun i hi j hj e => by
    have hi' : k i < 4 * M := h.bijOn.mapsTo hi
    have hj' : k j < 4 * M := h.bijOn.mapsTo hj
    have e' := congrArg k e
    rw [h.step i hi, h.step j hj] at e'
    refine h.bijOn.injOn hi hj ?_
    rcases Nat.lt_or_ge (k i + 1) (4 * M) with a | a <;>
      rcases Nat.lt_or_ge (k j + 1) (4 * M) with b | b
    · rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at e'; omega
    · rw [Nat.mod_eq_of_lt a, show k j + 1 = 4 * M by omega, Nat.mod_self] at e'; omega
    · rw [Nat.mod_eq_of_lt b, show k i + 1 = 4 * M by omega, Nat.mod_self] at e'; omega
    · omega
  injOn := fun i hi j hj e => by
    have hi' : k i < 4 * M := h.bijOn.mapsTo hi
    have hj' : k j < 4 * M := h.bijOn.mapsTo hj
    have hN : (0 : ℝ) < (4 * M : ℕ) := by exact_mod_cast (Nat.zero_lt_of_lt hi')
    refine h.bijOn.injOn hi hj ?_
    exact_mod_cast (div_left_inj' hN.ne').1
      (rim_injOn ⟨by positivity, (div_lt_one hN).2 (by exact_mod_cast hi')⟩
        ⟨by positivity, (div_lt_one hN).2 (by exact_mod_cast hj')⟩ e)
  weak := fun i hi j hj => by
    rw [h.sideHeight_rimMark hi]
    obtain ⟨⟨a, b⟩, c, d⟩ := h.rimMark_mem hj
    have : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
    refine mul_nonneg this ?_
    split_ifs <;> linarith
  strict := fun i hi => by
    obtain ⟨a, ha, -, ea⟩ := h.exists_mark 0 (by norm_num) hM
    obtain ⟨c, hc, -, ec⟩ := h.exists_mark 2 (by norm_num) hM
    have : (0 : ℝ) < (M : ℝ)⁻¹ := by positivity
    by_cases h1 : k i < M
    · exact ⟨c, hc, by rw [h.sideHeight_rimMark hi, ec, if_pos h1]; norm_num [rim]; exact hM⟩
    by_cases h2 : k i < 2 * M
    · exact ⟨a, ha, by
        rw [h.sideHeight_rimMark hi, ea, if_neg h1, if_pos h2]; norm_num [rim]; exact hM⟩
    by_cases h3 : k i < 3 * M
    · exact ⟨a, ha, by
        rw [h.sideHeight_rimMark hi, ea, if_neg h1, if_neg h2, if_pos h3]; norm_num [rim]; exact hM⟩
    · exact ⟨c, hc, by
        rw [h.sideHeight_rimMark hi, ec, if_neg h1, if_neg h2, if_neg h3]; norm_num [rim]; exact hM⟩

theorem polygon_eq (hM : 0 < M) : polygon s next (rimMark k (4 * M)) = unitSquare ∧
    openPolygon s next (rimMark k (4 * M)) = openUnitSquare := by
  have hM' : (0 : ℝ) < (M : ℝ)⁻¹ := by positivity
  obtain ⟨a, ha, ka, -⟩ := h.exists_mark 0 (by norm_num) hM
  obtain ⟨b, hb, kb, -⟩ := h.exists_mark 1 (by norm_num) hM
  obtain ⟨c, hc, kc, -⟩ := h.exists_mark 2 (by norm_num) hM
  obtain ⟨d, hd, kd, -⟩ := h.exists_mark 3 (by norm_num) hM
  have e : ∀ z, sideHeight next (rimMark k (4 * M)) a z = (M : ℝ)⁻¹ * z.im ∧
      sideHeight next (rimMark k (4 * M)) b z = (M : ℝ)⁻¹ * (1 - z.re) ∧
      sideHeight next (rimMark k (4 * M)) c z = (M : ℝ)⁻¹ * (1 - z.im) ∧
      sideHeight next (rimMark k (4 * M)) d z = (M : ℝ)⁻¹ * z.re := by
    intro z
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h.sideHeight_rimMark ha, if_pos (by omega)]
    · rw [h.sideHeight_rimMark hb, if_neg (by omega), if_pos (by omega)]
    · rw [h.sideHeight_rimMark hc, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    · rw [h.sideHeight_rimMark hd, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  constructor <;> ext z <;> obtain ⟨e1, e2, e3, e4⟩ := e z
  · refine ⟨fun hz => ?_, fun hz i hi => ?_⟩
    · have := hz a ha; have := hz b hb; have := hz c hc; have := hz d hd
      rw [e1] at *; rw [e2] at *; rw [e3] at *; rw [e4] at *
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
    · obtain ⟨⟨p, q⟩, u, v⟩ := hz
      rw [h.sideHeight_rimMark hi]
      refine mul_nonneg hM'.le ?_
      split_ifs <;> linarith
  · refine ⟨fun hz => ?_, fun hz i hi => ?_⟩
    · have := hz a ha; have := hz b hb; have := hz c hc; have := hz d hd
      rw [e1] at *; rw [e2] at *; rw [e3] at *; rw [e4] at *
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
    · obtain ⟨⟨p, q⟩, u, v⟩ := hz
      rw [h.sideHeight_rimMark hi]
      refine mul_pos hM' ?_
      split_ifs <;> linarith

end IsNumbering

end BordismPresentation.StringNets
