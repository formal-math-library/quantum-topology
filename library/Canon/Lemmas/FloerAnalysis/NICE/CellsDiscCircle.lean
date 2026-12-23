/-
The glued rectangle as a closed disc with its corners at angles of the circle.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsDiscGrid
import Canon.Lemmas.FloerAnalysis.NICE.ModelPolygon

/-!
# The closed disc of a developed rectangle

Radial projection makes the rectangle a closed disc with four corners on the circle.  A folded
rectangle becomes a closed disc with two corners by squaring.  The four, or two, arcs go to single
circles of the two families.

## Main results

* `FloerAnalysis.Cells.CurvePair.IsGrid.exists_disc_square`: the disc with four corners.
* `FloerAnalysis.Cells.CurvePair.IsGrid.exists_disc_bigon`: the disc with two corners.
-/

noncomputable section

open Set Metric Topology Surface
open scoped Real

namespace FloerAnalysis.Cells

open NICE (circlePoint arc Corners norm_circlePoint circlePoint_add)

/-- Half a turn is minus one. -/
theorem circlePoint_add_pi (t : ℝ) : circlePoint (t + π) = -circlePoint t := by
  rw [circlePoint_add, show circlePoint π = -1 from Complex.exp_pi_mul_I, mul_neg_one]

/-- A point with positive real part points to the angle of its slope. -/
theorem smul_eq_circlePoint_arctan {a y : ℝ} (ha : 0 < a) :
    ‖(⟨a, y⟩ : ℂ)‖⁻¹ • (⟨a, y⟩ : ℂ) = circlePoint (Real.arctan (y / a)) := by
  have hn : ‖(⟨a, y⟩ : ℂ)‖ = a * Real.sqrt (1 + (y / a) ^ 2) := by
    rw [show Complex.mk a y = (a : ℂ) * ⟨1, y / a⟩ by
      apply Complex.ext <;> simp; field_simp, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
      Complex.norm_def, Complex.normSq_mk]
    congr 2
    ring
  apply Complex.ext
  · rw [Complex.smul_re, circlePoint, Complex.exp_ofReal_mul_I_re, Real.cos_arctan, hn, smul_eq_mul]
    field_simp
  · rw [Complex.smul_im, circlePoint, Complex.exp_ofReal_mul_I_im, Real.sin_arctan, hn, smul_eq_mul]
    field_simp

variable {a b : ℝ}

/-- The points of the right side of a rectangle are projected to the angles of their slopes. -/
theorem boxHomeomorph_right (ha : 0 < a) (hb : 0 < b) {y : ℝ} (hy : y ∈ Icc (-b) b) :
    boxHomeomorph a b ha hb ⟨a, y⟩ = circlePoint (Real.arctan (y / a)) := by
  rw [boxHomeomorph_of_mem_frontier, smul_eq_circlePoint_arctan ha]
  rw [frontier, isCompact_box.isClosed.closure_eq]
  exact ⟨mem_box.2 ⟨(abs_of_pos ha).le, abs_le.2 hy⟩, fun h =>
    absurd (mem_interior_box.1 h).1 (by simp [abs_of_pos ha])⟩

/-- The points of the bottom of a rectangle are projected to the angles of their slopes, less a
quarter turn. -/
theorem boxHomeomorph_bottom (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc (-a) a) :
    boxHomeomorph a b ha hb ⟨x, -b⟩ = circlePoint (-(π / 2) + Real.arctan (x / b)) := by
  rw [boxHomeomorph_of_mem_frontier, show Complex.mk x (-b) = -Complex.I * ⟨b, x⟩ by
      apply Complex.ext <;> simp, norm_mul, norm_neg, Complex.norm_I, one_mul, ← mul_smul_comm,
    smul_eq_circlePoint_arctan hb, circlePoint_add]
  · congr 1
    rw [circlePoint, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [frontier, isCompact_box.isClosed.closure_eq]
  exact ⟨mem_box.2 ⟨abs_le.2 hx, by simp [abs_of_pos hb]⟩, fun h =>
    absurd (mem_interior_box.1 h).2 (by simp [abs_of_pos hb])⟩

/-- The projection of the right side covers the arc between the two right corners. -/
theorem exists_right_eq (ha : 0 < a) (hb : 0 < b) {t : ℝ}
    (ht : t ∈ Icc (-Real.arctan (b / a)) (Real.arctan (b / a))) :
    ∃ y ∈ Icc (-b) b, boxHomeomorph a b ha hb ⟨a, y⟩ = circlePoint t := by
  obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc (f := fun y : ℝ => Real.arctan (y / a))
    (by linarith : -b ≤ b) (by fun_prop) (show t ∈ Icc _ _ from ⟨by
      simpa [neg_div, Real.arctan_neg] using ht.1, ht.2⟩)
  exact ⟨y, hy, boxHomeomorph_right ha hb hy⟩

/-- The projection of the bottom covers the arc between the two bottom corners. -/
theorem exists_bottom_eq (ha : 0 < a) (hb : 0 < b) {t : ℝ}
    (ht : t ∈ Icc (-(π / 2) - Real.arctan (a / b)) (-(π / 2) + Real.arctan (a / b))) :
    ∃ x ∈ Icc (-a) a, boxHomeomorph a b ha hb ⟨x, -b⟩ = circlePoint t := by
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc
    (f := fun x : ℝ => -(π / 2) + Real.arctan (x / b))
    (by linarith : -a ≤ a) (by fun_prop) (show t ∈ Icc _ _ from ⟨by
      simpa [neg_div, Real.arctan_neg, ← sub_eq_add_neg] using ht.1, ht.2⟩)
  exact ⟨x, hx, boxHomeomorph_bottom ha hb hx⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

namespace CurvePair

variable (P : CurvePair S d)

/-- The whole circle of the family along which a dart leaves. -/
def dartCircle (e : P.Dart) : Set S := range (P.curve (P.family e) (P.curveIndex e))

/-- An edge lies on the circle of its dart. -/
theorem edgePath_mem_dartCircle (e : P.Dart) (t : ℝ) : P.edgePath e t ∈ P.dartCircle e :=
  mem_range_self _

/-- A step east stays on the circle. -/
theorem dartCircle_east (e : P.Dart) : P.dartCircle (P.dartMap.east e) = P.dartCircle e := by
  obtain ⟨h1, -, h2, -⟩ := P.east_spec e
  rw [dartCircle, dartCircle, h1, h2]

/-- A step north stays on the circle of the dart that runs north. -/
theorem dartCircle_rot_north (e : P.Dart) :
    P.dartCircle (P.dartMap.rot (P.dartMap.north e)) = P.dartCircle (P.dartMap.rot e) :=
  P.dartCircle_east (P.dartMap.rot e)

variable {P} {a : ℕ → ℕ → P.Dart} {L n : ℕ} {turn : Prop} (hA : P.IsGrid a L n turn)

include hA

/-- The circle along a row of a grid. -/
theorem IsGrid.dartCircle_row : ∀ {j s : ℕ}, j ≤ L → s ≤ n →
    P.dartCircle (a j s) = P.dartCircle (a 0 s)
  | 0, _, _, _ => rfl
  | j + 1, s, hj, hs => by
    rw [← hA.east j hj s hs, P.dartCircle_east]
    exact IsGrid.dartCircle_row (Nat.le_of_succ_le hj) hs

/-- The circle along a column of a grid. -/
theorem IsGrid.dartCircle_column : ∀ {j s : ℕ}, j ≤ L → s ≤ n →
    P.dartCircle (P.dartMap.rot (a j s)) = P.dartCircle (P.dartMap.rot (a j 0))
  | _, 0, _, _ => rfl
  | j, s + 1, hj, hs => by
    rw [← hA.north j hj s hs, P.dartCircle_rot_north]
    exact IsGrid.dartCircle_column hj (Nat.le_of_succ_le hs)

/-- **The rectangle as a disc**: the map of the rectangle read on the closed disc, with its
corners and the circles of its four sides. -/
theorem IsGrid.exists_radial [CompactSpace S]
    (hdisc : ∀ j < L, ∀ s < n, Nonempty (P.cornerRegion (a j s) ≃ₜ ball (0 : ℂ) 1))
    (hQ : ∀ j < L, ∀ s < n, ∃ Q, P.IsCellMap (a j s) Q) :
    ∃ (g : ℂ → S) (β : ℝ), 0 < β ∧ β < π / 2 ∧ ContinuousOn g (closedBall 0 1) ∧
      g '' closedBall 0 1 = closure (⋃ j < L, ⋃ s < n, P.cornerRegion (a j s)) ∧
      (turn → ∀ z ∈ closedBall (0 : ℂ) 1, g (-z) = g z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, g z = g w →
        w = z ∨ (turn ∧ w = -z)) ∧
      g (circlePoint (-(π / 2) - β)) = ((a 0 0).1 : S) ∧
      g (circlePoint (-(π / 2) + β)) = ((a L 0).1 : S) ∧
      g (circlePoint (π / 2 - β)) = ((a L n).1 : S) ∧
      g (circlePoint (π / 2 + β)) = ((a 0 n).1 : S) ∧
      g '' arc (-(π / 2) - β) (-(π / 2) + β) ⊆ P.dartCircle (a 0 0) ∧
      g '' arc (-(π / 2) + β) (π / 2 - β) ⊆ P.dartCircle (P.dartMap.rot (a L 0)) ∧
      g '' arc (π / 2 - β) (π / 2 + β) ⊆ P.dartCircle (a 0 n) ∧
      g '' arc (π / 2 + β) (-(π / 2) - β + 2 * π) ⊆ P.dartCircle (P.dartMap.rot (a 0 0)) := by
  obtain ⟨G, hGc, hGimg, hGneg, hGfib, hhor, hver⟩ := hA.exists_gridMap hdisc hQ
  have hL : (0 : ℝ) < L := by exact_mod_cast hA.width_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast hA.height_pos
  set ρ := boxHomeomorph (L : ℝ) n hL hn
  set g : ℂ → S := fun z => G (ρ.symm z)
  have hback : ∀ z ∈ closedBall (0 : ℂ) 1, ρ.symm z ∈ box (L : ℝ) n := fun z hz => by
    rw [← image_boxHomeomorph (ha := hL) (hb := hn)] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    simpa [ρ] using hv
  have hg : ∀ v, g (ρ v) = G v := fun v => congrArg G (ρ.symm_apply_apply v)
  have hneg : ∀ z, ρ.symm (-z) = -ρ.symm z := fun z =>
    ρ.injective (by rw [ρ.apply_symm_apply, boxHomeomorph_neg, ρ.apply_symm_apply])
  -- the four sides
  have hseg : ∀ (M : ℕ) (x : ℝ), 0 < M → x ∈ Icc (-(M : ℝ)) M →
      ∃ j < M, ∃ y ∈ Icc (-1 : ℝ) 1, x = 2 * j + 1 - M + y := fun M x hM hx => by
    obtain ⟨j, hj, s, -, h⟩ := exists_cell (L := M) (n := M) hM hM
      (z := ⟨x, 0⟩) (mem_box.2 ⟨abs_le.2 hx, by simp⟩)
    refine ⟨j, hj, x - (2 * j + 1 - M), abs_le.1 ?_, by ring⟩
    simpa [cellCentre] using (mem_box.1 h).1
  have hfst : ∀ e : P.Dart, P.edgePath e 1 = ((P.dartMap.east e).1 : S) := fun e => by
    rw [edgePath_one_eq_next, P.edgePath_zero]; rfl
  have hrot : ∀ e : P.Dart, (P.dartMap.rot e).1 = e.1 := fun e => rfl
  have hbottom : ∀ s ≤ n, ∀ x ∈ Icc (-(L : ℝ)) L, G ⟨x, 2 * s - n⟩ ∈ P.dartCircle (a 0 s) := by
    intro s hs x hx
    obtain ⟨j, hj, y, hy, rfl⟩ := hseg L x hA.width_pos hx
    rw [hhor j hj s hs y hy, ← hA.dartCircle_row hj.le hs]
    exact P.edgePath_mem_dartCircle _ _
  have hright : ∀ j ≤ L, ∀ x ∈ Icc (-(n : ℝ)) n,
      G ⟨2 * j - L, x⟩ ∈ P.dartCircle (P.dartMap.rot (a j 0)) := by
    intro j hj x hx
    obtain ⟨s, hs, y, hy, rfl⟩ := hseg n x hA.height_pos hx
    rw [hver j hj s hs y hy, ← hA.dartCircle_column hj hs.le]
    exact P.edgePath_mem_dartCircle _ _
  have hvertex : ∀ j ≤ L, ∀ s ≤ n, G ⟨2 * j - L, 2 * s - n⟩ = ((a j s).1 : S) := by
    intro j hj s hs
    rcases Nat.lt_or_ge j L with hj' | hj'
    · have := hhor j hj' s hs (-1) (by norm_num)
      rw [sideTime_neg_one, P.edgePath_zero] at this
      rw [← this]
      congr 1
      exact Complex.ext (by simp; ring) rfl
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by have := hA.width_pos; omega⟩
      have := hhor m (by omega) s hs 1 (by norm_num)
      rw [sideTime_one, hfst, hA.east m (by omega) s hs] at this
      rw [← this]
      congr 1
      exact Complex.ext (by simp; ring) rfl
  set β := Real.arctan ((L : ℝ) / n)
  have hβ : π / 2 - β = Real.arctan ((n : ℝ) / L) := by
    rw [← inv_div (L : ℝ) (n : ℝ), Real.arctan_inv_of_pos (div_pos hL hn)]
  have hgneg : ∀ t, g (circlePoint (t + π)) = G (-ρ.symm (circlePoint t)) := fun t => by
    show G _ = _
    rw [circlePoint_add_pi, hneg]
  have hLn : ∀ x : ℕ, (-(x : ℝ) : ℝ) = 2 * ((0 : ℕ) : ℝ) - x := fun x => by push_cast; ring
  have hLn' : ∀ x : ℕ, (x : ℝ) = 2 * (x : ℝ) - x := fun x => by ring
  refine ⟨g, β, Real.arctan_pos.2 (div_pos hL hn), Real.arctan_lt_pi_div_two _,
    hGc.comp ρ.symm.continuous.continuousOn hback, ?_, fun ht z hz => ?_, fun z hz w hw h => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hGimg, ← image_boxHomeomorph (ha := hL) (hb := hn), ← image_comp]
    exact image_congr fun v _ => hg v
  · show G _ = G _
    rw [hneg, hGneg ht _ (hback z hz)]
  · rcases hGfib _ (hback z hz) _ (hback w hw) h with e | ⟨ht, e⟩
    · exact Or.inl (ρ.symm.injective e)
    · exact Or.inr ⟨ht, ρ.symm.injective (by rw [e, hneg])⟩
  · rw [show circlePoint (-(π / 2) - β) = ρ ⟨-(L : ℝ), -(n : ℝ)⟩ by
      rw [boxHomeomorph_bottom hL hn (by simp), neg_div, Real.arctan_neg, sub_eq_add_neg], hg,
      hLn, hLn]
    exact hvertex 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  · rw [show circlePoint (-(π / 2) + β) = ρ ⟨(L : ℝ), -(n : ℝ)⟩ by
      rw [boxHomeomorph_bottom hL hn (by simp)], hg, hLn, hLn' L]
    exact hvertex L le_rfl 0 (Nat.zero_le _)
  · rw [show circlePoint (π / 2 - β) = ρ ⟨(L : ℝ), (n : ℝ)⟩ by
      rw [boxHomeomorph_right hL hn (by simp), hβ], hg, hLn' L, hLn' n]
    exact hvertex L le_rfl n le_rfl
  · rw [show circlePoint (π / 2 + β) = ρ ⟨-(L : ℝ), (n : ℝ)⟩ by
      rw [show π / 2 + β = -(π / 2) + β + π by ring, circlePoint_add_pi,
        ← boxHomeomorph_bottom hL hn (x := (L : ℝ)) (by simp), ← boxHomeomorph_neg]
      congr 1
      exact Complex.ext rfl (by simp), hg, hLn L, hLn' n]
    exact hvertex 0 (Nat.zero_le _) n le_rfl
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨x, hx, e⟩ := exists_bottom_eq hL hn ht
    rw [← e, hg, hLn]
    exact hbottom 0 (Nat.zero_le _) x hx
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨x, hx, e⟩ := exists_right_eq hL hn (t := t) (by
      rw [← hβ]; exact ⟨by linarith [ht.1], ht.2⟩)
    rw [← e, hg, hLn' L]
    exact hright L le_rfl x hx
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨x, hx, e⟩ := exists_bottom_eq hL hn (t := t - π)
      (by constructor <;> linarith [ht.1, ht.2])
    rw [show t = t - π + π by ring, hgneg, ← e, ρ.symm_apply_apply,
      show -(⟨x, -(n : ℝ)⟩ : ℂ) = ⟨-x, n⟩ from Complex.ext rfl (by simp), hLn' n]
    exact hbottom n le_rfl (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨x, hx, e⟩ := exists_right_eq hL hn (t := t - π) (by
      rw [← hβ]; constructor <;> linarith [ht.1, ht.2])
    rw [show t = t - π + π by ring, hgneg, ← e, ρ.symm_apply_apply,
      show -(⟨(L : ℝ), x⟩ : ℂ) = ⟨-(L : ℝ), -x⟩ from Complex.ext rfl rfl, hLn L]
    exact hright 0 (Nat.zero_le _) (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- **The disc of an unfolded rectangle**: an embedded closed disc with its four corners and
sides. -/
theorem IsGrid.exists_disc_square [CompactSpace S] (ht : ¬ turn)
    (hdisc : ∀ j < L, ∀ s < n, Nonempty (P.cornerRegion (a j s) ≃ₜ ball (0 : ℂ) 1))
    (hQ : ∀ j < L, ∀ s < n, ∃ Q, P.IsCellMap (a j s) Q) :
    ∃ (e : ℂ → S) (K : Corners), ContinuousOn e (closedBall 0 1) ∧ InjOn e (closedBall 0 1) ∧
      e '' closedBall 0 1 = closure (⋃ j < L, ⋃ s < n, P.cornerRegion (a j s)) ∧
      e (circlePoint K.θ₀) = ((a 0 0).1 : S) ∧ e (circlePoint K.θ₁) = ((a L 0).1 : S) ∧
      e (circlePoint K.θ₂) = ((a L n).1 : S) ∧ e (circlePoint K.θ₃) = ((a 0 n).1 : S) ∧
      e '' arc K.θ₀ K.θ₁ ⊆ P.dartCircle (a 0 0) ∧
      e '' arc K.θ₁ K.θ₂ ⊆ P.dartCircle (P.dartMap.rot (a L 0)) ∧
      e '' arc K.θ₂ K.θ₃ ⊆ P.dartCircle (a 0 n) ∧
      e '' arc K.θ₃ (K.θ₀ + 2 * π) ⊆ P.dartCircle (P.dartMap.rot (a 0 0)) := by
  obtain ⟨g, β, hβ0, hβ1, hgc, hgi, -, hfib, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    hA.exists_radial hdisc hQ
  exact ⟨g, ⟨-(π / 2) - β, -(π / 2) + β, π / 2 - β, π / 2 + β, by linarith, by linarith,
      by linarith, by linarith⟩, hgc,
    fun z hz w hw h => ((hfib z hz w hw h).resolve_right fun h' => ht h'.1).symm, hgi,
    h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **The disc of a folded rectangle**: an embedded closed disc with two corners and sides. -/
theorem IsGrid.exists_disc_bigon [CompactSpace S] (ht : turn)
    (hdisc : ∀ j < L, ∀ s < n, Nonempty (P.cornerRegion (a j s) ≃ₜ ball (0 : ℂ) 1))
    (hQ : ∀ j < L, ∀ s < n, ∃ Q, P.IsCellMap (a j s) Q) :
    ∃ (e : ℂ → S) (φ₀ φ₁ : ℝ), φ₀ < φ₁ ∧ φ₁ < φ₀ + 2 * π ∧
      ContinuousOn e (closedBall 0 1) ∧ InjOn e (closedBall 0 1) ∧
      e '' closedBall 0 1 = closure (⋃ j < L, ⋃ s < n, P.cornerRegion (a j s)) ∧
      e (circlePoint φ₀) = ((a 0 0).1 : S) ∧ e (circlePoint φ₁) = ((a L 0).1 : S) ∧
      e '' arc φ₀ φ₁ ⊆ P.dartCircle (a 0 0) ∧
      e '' arc φ₁ (φ₀ + 2 * π) ⊆ P.dartCircle (P.dartMap.rot (a L 0)) := by
  obtain ⟨g, β, hβ0, hβ1, hgc, hgi, hsym, hfib, h1, h2, -, -, h5, h6, -, -⟩ :=
    hA.exists_radial hdisc hQ
  set e : ℂ → S := fun z => g (z ^ (((2 : ℕ) : ℂ)⁻¹))
  have hroot : ∀ z ∈ closedBall (0 : ℂ) 1, z ^ (((2 : ℕ) : ℂ)⁻¹) ∈ closedBall (0 : ℂ) 1 :=
    fun z hz => by
      rw [mem_closedBall_zero_iff] at hz ⊢
      have h := congrArg norm (Complex.cpow_nat_inv_pow z (two_ne_zero (α := ℕ)))
      rw [norm_pow] at h
      nlinarith [norm_nonneg (z ^ (((2 : ℕ) : ℂ)⁻¹))]
  have he : ∀ w ∈ closedBall (0 : ℂ) 1, e (w ^ 2) = g w := fun w hw => by
    have h := Complex.cpow_nat_inv_pow (w ^ 2) (two_ne_zero (α := ℕ))
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h' | h'
    · show g _ = _; rw [h']
    · show g _ = _; rw [h', hsym ht w hw]
  have hsq : ∀ {t : ℝ}, circlePoint (2 * t) = circlePoint t ^ 2 := fun {t} => by
    rw [two_mul, circlePoint_add, sq]
  have hmem : ∀ t : ℝ, circlePoint t ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff, norm_circlePoint]
  refine ⟨e, 2 * (-(π / 2) - β), 2 * (-(π / 2) + β), by linarith, by linarith, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · refine continuousOn_iff_isClosed.2 fun C hC =>
      ⟨(· ^ 2) '' (closedBall (0 : ℂ) 1 ∩ g ⁻¹' C), ?_, ?_⟩
    · exact (((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        (hgc.preimage_isClosed_of_isClosed isClosed_closedBall hC) inter_subset_left).image
          (continuous_pow 2)).isClosed
    · ext z
      constructor
      · rintro ⟨hz, hzb⟩
        exact ⟨⟨_, ⟨hroot z hzb, hz⟩, Complex.cpow_nat_inv_pow z (two_ne_zero (α := ℕ))⟩, hzb⟩
      · rintro ⟨⟨w, ⟨hw, hwC⟩, rfl⟩, hzb⟩
        exact ⟨by rw [mem_preimage, he w hw]; exact hwC, hzb⟩
  · intro z hz w hw h
    rw [← Complex.cpow_nat_inv_pow z (two_ne_zero (α := ℕ)),
      ← Complex.cpow_nat_inv_pow w (two_ne_zero (α := ℕ))]
    rcases hfib _ (hroot z hz) _ (hroot w hw) h with e' | ⟨-, e'⟩ <;> rw [e']
    rw [neg_sq]
  · rw [← hgi]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hroot z hz, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨w ^ 2, by
        rw [mem_closedBall_zero_iff, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hw), he w hw⟩
  · rw [hsq, he _ (hmem _), h1]
  · rw [hsq, he _ (hmem _), h2]
  · rintro _ ⟨_, ⟨t, ht', rfl⟩, rfl⟩
    rw [show t = 2 * (t / 2) by ring, hsq, he _ (hmem _)]
    exact h5 (mem_image_of_mem g ⟨t / 2, ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, rfl⟩)
  · rintro _ ⟨_, ⟨t, ht', rfl⟩, rfl⟩
    rw [show t = 2 * (t / 2) by ring, hsq, he _ (hmem _)]
    exact h6 (mem_image_of_mem g ⟨t / 2, ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, rfl⟩)

end CurvePair

end FloerAnalysis.Cells
