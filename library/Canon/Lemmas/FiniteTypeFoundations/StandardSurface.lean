/-
The standard surfaces are compact connected surfaces bounded by their rims.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary

/-!
# The topology of the standard surfaces

The standard surface `F_g` is compact and connected, and is a surface whose boundary is the rim of
its square.  Over the square away from the feet of the handles the two horizontal coordinates are
a chart, the open half of a tube unrolls to an open annulus, and so does a neighbourhood of a
foot, the tube going inside the circle of the foot and the square outside.

## Main results

* `FiniteTypeFoundations.isCompact_standardSurface`, `pathConnectedSpace_standardSurface`.
* `FiniteTypeFoundations.isTopologicalManifold_standardSurface`: it is a surface.
* `FiniteTypeFoundations.boundary_standardSurface`: its boundary is the rim.
-/

open Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations

variable {g : ℕ}

/-- The stretched coordinates determine the point. -/
theorem handlePoint_handleCoord (i : Fin g) (q : Space) :
    handlePoint i (handleCoord g i q) (q 1) (q 2) = q := by
  have : ((g : ℝ) + 1) ≠ 0 := by positivity
  ext k
  fin_cases k <;> simp [handlePoint, handleCoord]
  field_simp
  ring

/-- Centres of different handles are at least one apart. -/
theorem one_le_abs_index_sub {i j : Fin g} (h : i ≠ j) :
    (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
  rcases lt_or_gt_of_ne (fun e => h (Fin.ext e)) with h | h
  · have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)
  · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)

/-- The coordinates measured from two handles differ by at least one. -/
theorem one_le_abs_handleCoord_add {i j : Fin g} (h : i ≠ j) (q : Space) :
    1 ≤ |handleCoord g i q| + |handleCoord g j q| := by
  have e : handleCoord g j q - handleCoord g i q = ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) := by
    simp only [handleCoord]; ring
  have := abs_sub (handleCoord g j q) (handleCoord g i q)
  rw [e] at this
  linarith [one_le_abs_index_sub h]

/-- In a solid tube the distance from the centre of the handle is between `1/6` and `1/3`, and
the second coordinate is at most `1/12`. -/
theorem bounds_of_coreDistSq_le {i : Fin g} {q : Space} (h : coreDistSq g i q ≤ (1 / 12) ^ 2) :
    1 / 6 ≤ √(handleCoord g i q ^ 2 + q 2 ^ 2) ∧ √(handleCoord g i q ^ 2 + q 2 ^ 2) ≤ 1 / 3 ∧
      |q 1| ≤ 1 / 12 := by
  rw [coreDistSq] at h
  have h1 := abs_le_of_sq_le_sq' (a := q 1) (b := 1 / 12)
    (by nlinarith [sq_nonneg (√(handleCoord g i q ^ 2 + q 2 ^ 2) - 1 / 4)]) (by norm_num)
  have h2 := abs_le_of_sq_le_sq' (a := √(handleCoord g i q ^ 2 + q 2 ^ 2) - 1 / 4) (b := 1 / 12)
    (by nlinarith [sq_nonneg (q 1)]) (by norm_num)
  exact ⟨by linarith [h2.1], by linarith [h2.2], abs_le.2 h1⟩

/-- The stretched coordinate is at most `1/3` in a solid tube. -/
theorem abs_handleCoord_le_of_coreDistSq_le {i : Fin g} {q : Space}
    (h : coreDistSq g i q ≤ (1 / 12) ^ 2) : |handleCoord g i q| ≤ 1 / 3 :=
  (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans (bounds_of_coreDistSq_le h).2.1

/-- A point whose stretched coordinate is within one of a handle is within the square's range. -/
theorem abs_zero_lt_one {i : Fin g} {q : Space} (h : |handleCoord g i q| < 1) : |q 0| < 1 := by
  rw [abs_lt, handleCoord] at h
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_lt]
  constructor <;> nlinarith

/-- A point near one handle is outside the solid tubes of the others. -/
theorem lt_coreDistSq_of_ne {i j : Fin g} (hij : j ≠ i) {q : Space}
    (h : |handleCoord g i q| < 1 / 2) : (1 / 12) ^ 2 < coreDistSq g j q := by
  by_contra hc
  linarith [abs_handleCoord_le_of_coreDistSq_le (not_lt.1 hc), one_le_abs_handleCoord_add hij q]

theorem continuous_handleCoord (i : Fin g) : Continuous (handleCoord g i) := by
  unfold handleCoord; fun_prop

theorem continuous_coreDistSq (i : Fin g) : Continuous (coreDistSq g i) := by
  unfold coreDistSq handleCoord; fun_prop

/-- `F_g` is compact. -/
theorem isCompact_standardSurface (g : ℕ) : IsCompact (standardSurface g) := by
  have hcl : IsClosed (standardSurface g) := by
    have e : standardSurface g = {q : Space | |q 0| ≤ 1} ∩ {q | |q 1| ≤ 1} ∩ {q | 0 ≤ q 2} ∩
        (({q | q 2 = 0} ∩ ⋂ i, {q | (1 / 12) ^ 2 ≤ coreDistSq g i q}) ∪
          ⋃ i, {q | coreDistSq g i q = (1 / 12) ^ 2}) := by
      ext q
      simp only [standardSurface, mem_inter_iff, mem_union, mem_iInter, mem_iUnion, mem_ofPred_eq,
        and_assoc]
    rw [e]
    exact (((isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_le continuous_const (by fun_prop))).inter
      (((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun i => isClosed_le continuous_const (continuous_coreDistSq i))).union
        (isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_coreDistSq i) continuous_const))
  refine (isCompact_closedBall (0 : Space) 2).of_isClosed_subset hcl fun q hq => ?_
  obtain ⟨h0, h1, h2, h⟩ := hq
  have hz : q 2 ≤ 1 / 3 := by
    rcases h with ⟨h, -⟩ | ⟨i, hi⟩
    · linarith
    · exact (le_abs_self _).trans ((Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans
        (bounds_of_coreDistSq_le hi.le).2.1)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left zero_le_two,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs (q 0), sq_abs (q 1), abs_nonneg (q 0), abs_nonneg (q 1)]

instance compactSpace_standardSurface (g : ℕ) : CompactSpace (standardSurface g) :=
  isCompact_iff_compactSpace.1 (isCompact_standardSurface g)

/-! ### Charts -/

/-- A chart of a subspace in the plane, from maps of the ambient spaces inverse to each other
between an open piece of it and an open set. -/
theorem exists_planeChart {S : Set Space} (f : Space → EuclideanSpace ℝ (Fin 2))
    (k : EuclideanSpace ℝ (Fin 2) → Space) {U : Set Space} {V : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ∀ q ∈ S, q ∈ U → f q ∈ V ∧ k (f q) = q)
    (hk : ∀ w ∈ V, k w ∈ S ∧ k w ∈ U ∧ f (k w) = w)
    (hfc : ContinuousOn f (S ∩ U)) (hkc : ContinuousOn k V) (x : S) (hx : (x : Space) ∈ U) :
    ∃ Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ Φ.source := by
  let e : ↥(S ∩ U) ≃ₜ V :=
    { toFun := fun q => ⟨f q, (hf q q.2.1 q.2.2).1⟩
      invFun := fun w => ⟨k w, (hk w w.2).1, (hk w w.2).2.1⟩
      left_inv := fun q => Subtype.ext (hf q q.2.1 q.2.2).2
      right_inv := fun w => Subtype.ext (hk w w.2).2.2
      continuous_toFun := (hfc.domRestrict).subtype_mk _
      continuous_invFun := (hkc.domRestrict).subtype_mk _ }
  let W : Set S := Subtype.val ⁻¹' U
  let e' : W ≃ₜ ↥(S ∩ U) :=
    { toFun := fun q => ⟨q.1.1, q.1.2, q.2⟩
      invFun := fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hW : IsOpen W := hU.preimage continuous_subtype_val
  have : Nonempty S := ⟨x⟩
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  have h1 : IsOpenEmbedding (Subtype.val : W → S) := hW.isOpenEmbedding_subtypeVal
  have h2 : IsOpenEmbedding (fun q : W => ((e (e' q) : V) : EuclideanSpace ℝ (Fin 2))) :=
    hV.isOpenEmbedding_subtypeVal.comp ((e'.trans e).isOpenEmbedding)
  exact ⟨(h1.toOpenPartialHomeomorph _).symm.trans (h2.toOpenPartialHomeomorph _),
    by simp only [OpenPartialHomeomorph.trans_source]; exact ⟨⟨⟨x, hx⟩, trivial, rfl⟩, trivial⟩⟩

/-- The distance of a point of the plane from the origin. -/
def planeRadius (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √(w 0 ^ 2 + w 1 ^ 2)

theorem planeRadius_smul {c : ℝ} (hc : 0 ≤ c) (u v : ℝ) :
    planeRadius (!₂[c * u, c * v] : EuclideanSpace ℝ (Fin 2)) = c * √(u ^ 2 + v ^ 2) := by
  simp only [planeRadius, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (c * u) ^ 2 + (c * v) ^ 2 = c ^ 2 * (u ^ 2 + v ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem continuous_planeRadius : Continuous planeRadius := by
  unfold planeRadius; fun_prop

/-- A point of the open half of a tube has a chart. -/
theorem exists_chart_tube (i : Fin g) {x : standardSurface g} (hz : 0 < (x : Space) 2)
    (hX : |handleCoord g i x| < 1 / 2) :
    ∃ Φ : OpenPartialHomeomorph (standardSurface g) (EuclideanSpace ℝ (Fin 2)), x ∈ Φ.source := by
  let R : Space → ℝ := fun q => √(handleCoord g i q ^ 2 + q 2 ^ 2)
  let f : Space → EuclideanSpace ℝ (Fin 2) := fun q =>
    !₂[12 * (2 + handleCoord g i q / R q) * (R q - 1 / 4), 12 * (2 + handleCoord g i q / R q) * q 1]
  let k : EuclideanSpace ℝ (Fin 2) → Space := fun w =>
    handlePoint i ((planeRadius w - 2) * (1 / 4 + w 0 / (12 * planeRadius w)))
      (w 1 / (12 * planeRadius w))
      ((1 / 4 + w 0 / (12 * planeRadius w)) * √(1 - (planeRadius w - 2) ^ 2))
  refine exists_planeChart f k (U := {q | 0 < q 2 ∧ |handleCoord g i q| < 1 / 2})
    (V := {w | 1 < planeRadius w ∧ planeRadius w < 3}) ?_ ?_ ?_ ?_ ?_ ?_ x ⟨hz, hX⟩
  · exact (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).and
      (isOpen_lt (continuous_handleCoord i).abs continuous_const)
  · exact (isOpen_lt continuous_const continuous_planeRadius).and
      (isOpen_lt continuous_planeRadius continuous_const)
  · rintro q ⟨-, -, -, hq⟩ ⟨hq2, hqX⟩
    have ht : coreDistSq g i q = (1 / 12) ^ 2 := by
      rcases hq with ⟨h, -⟩ | ⟨j, hj⟩
      · exact absurd h hq2.ne'
      · rcases eq_or_ne j i with rfl | hji
        · exact hj
        · exact absurd hj (lt_coreDistSq_of_ne hji hqX).ne'
    have hR : 0 < R q := Real.sqrt_pos.2 (by positivity)
    have hR2 : R q ^ 2 = handleCoord g i q ^ 2 + q 2 ^ 2 := Real.sq_sqrt (by positivity)
    have hs : |handleCoord g i q / R q| < 1 := by
      rw [abs_div, abs_of_pos hR, div_lt_one hR]
      exact Real.lt_sqrt (abs_nonneg _) |>.2 (by rw [sq_abs]; nlinarith)
    rw [abs_lt] at hs
    have hρ : √((R q - 1 / 4) ^ 2 + q 1 ^ 2) = 1 / 12 := by
      rw [show (R q - 1 / 4) ^ 2 + q 1 ^ 2 = (1 / 12) ^ 2 from ht, Real.sqrt_sq (by norm_num)]
    have hn : planeRadius (f q) = 2 + handleCoord g i q / R q := by
      rw [planeRadius_smul (by linarith), hρ]; ring
    refine ⟨by rw [mem_ofPred_eq, hn]; constructor <;> linarith, ?_⟩
    conv_rhs => rw [← handlePoint_handleCoord i q]
    simp only [k, hn]
    have hd : 2 + handleCoord g i q / R q ≠ 0 := by linarith
    have e0 : 1 / 4 + f q 0 / (12 * (2 + handleCoord g i q / R q)) = R q := by
      simp only [f, Matrix.cons_val_zero]
      rw [mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hd)]; ring
    congr 1
    · rw [e0, show 2 + handleCoord g i q / R q - 2 = handleCoord g i q / R q by ring,
        div_mul_cancel₀ _ hR.ne']
    · simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hd)]
    · rw [e0, show 2 + handleCoord g i q / R q - 2 = handleCoord g i q / R q by ring,
        show 1 - (handleCoord g i q / R q) ^ 2 = (q 2 / R q) ^ 2 by
          rw [div_pow, div_pow, one_sub_div (by positivity), hR2]; ring,
        Real.sqrt_sq (by positivity), mul_div_cancel₀ _ hR.ne']
  · rintro w ⟨hw1, hw3⟩
    set n := planeRadius w with hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hn2 : n ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt (by positivity)
    set a := w 0 / (12 * n) with ha
    set b := w 1 / (12 * n) with hb
    have hab : a ^ 2 + b ^ 2 = (1 / 12) ^ 2 := by
      rw [ha, hb, div_pow, div_pow, ← add_div, ← hn2]; field_simp
    have hab' := abs_le_of_sq_le_sq' (a := a) (b := 1 / 12) (by nlinarith) (by norm_num)
    have hR : (0 : ℝ) < 1 / 4 + a := by linarith
    have ht : 0 < 1 - (n - 2) ^ 2 := by nlinarith
    set s := √(1 - (n - 2) ^ 2) with hs
    have hs2 : s ^ 2 = 1 - (n - 2) ^ 2 := Real.sq_sqrt ht.le
    have hk : k w = handlePoint i ((n - 2) * (1 / 4 + a)) b ((1 / 4 + a) * s) := rfl
    have hc : handleCoord g i (k w) = (n - 2) * (1 / 4 + a) := by
      rw [hk, handleCoord_handlePoint, sub_self, add_zero]
    have hz : k w 2 = (1 / 4 + a) * s := rfl
    have hy : k w 1 = b := rfl
    have hs0 : 0 < s := Real.sqrt_pos.2 ht
    have hRk : R (k w) = 1 / 4 + a := by
      simp only [R]
      rw [hc, hz, show ((n - 2) * (1 / 4 + a)) ^ 2 + ((1 / 4 + a) * s) ^ 2 = (1 / 4 + a) ^ 2 by
        rw [mul_pow, mul_pow, hs2]; ring, Real.sqrt_sq hR.le]
    have ht' : coreDistSq g i (k w) = (1 / 12) ^ 2 := by
      show (R (k w) - 1 / 4) ^ 2 + k w 1 ^ 2 = _
      rw [hRk, hy, ← hab]; ring
    have hXlt := abs_handleCoord_le_of_coreDistSq_le ht'.le
    refine ⟨⟨(abs_zero_lt_one (i := i) (by linarith)).le,
      (bounds_of_coreDistSq_le ht'.le).2.2.trans (by norm_num), hz ▸ (by positivity),
      Or.inr ⟨i, ht'⟩⟩, ⟨hz ▸ (by positivity), by linarith⟩, ?_⟩
    have e : 2 + handleCoord g i (k w) / R (k w) = n := by
      rw [hc, hRk, mul_div_cancel_right₀ _ hR.ne']; ring
    ext l
    fin_cases l
    · show 12 * (2 + handleCoord g i (k w) / R (k w)) * (R (k w) - 1 / 4) = w 0
      rw [e, hRk, ha]; field_simp; ring
    · show 12 * (2 + handleCoord g i (k w) / R (k w)) * k w 1 = w 1
      rw [e, hy, hb]; field_simp
  · have hne : ∀ q ∈ standardSurface g ∩ {q | 0 < q 2 ∧ |handleCoord g i q| < 1 / 2},
        R q ≠ 0 := fun q hq => (Real.sqrt_pos.2 (by have := hq.2.1; positivity)).ne'
    have hc : ContinuousOn (fun q => handleCoord g i q / R q)
        (standardSurface g ∩ {q | 0 < q 2 ∧ |handleCoord g i q| < 1 / 2}) :=
      (continuous_handleCoord i).continuousOn.div
        (by have := continuous_handleCoord i; fun_prop) hne
    have hfac : ContinuousOn (fun q => 12 * (2 + handleCoord g i q / R q))
        (standardSurface g ∩ {q | 0 < q 2 ∧ |handleCoord g i q| < 1 / 2}) :=
      continuousOn_const.mul (continuousOn_const.add hc)
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun l => ?_)
    fin_cases l
    · exact hfac.mul ((((continuous_handleCoord i).pow 2).add
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.pow 2)).sqrt.sub continuous_const).continuousOn
    · exact hfac.mul (EuclideanSpace.proj (1 : Fin 3)).continuous.continuousOn
  · have hne : ∀ w ∈ {w | 1 < planeRadius w ∧ planeRadius w < 3}, 12 * planeRadius w ≠ 0 :=
      fun w hw => mul_ne_zero (by norm_num) (ne_of_gt (zero_lt_one.trans hw.1))
    have h0 := ((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn
      (s := {w | 1 < planeRadius w ∧ planeRadius w < 3})).div
        (continuous_const.mul continuous_planeRadius).continuousOn hne
    have h1 := ((EuclideanSpace.proj (1 : Fin 2)).continuous.continuousOn
      (s := {w | 1 < planeRadius w ∧ planeRadius w < 3})).div
        (continuous_const.mul continuous_planeRadius).continuousOn hne
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun l => ?_)
    have := continuous_planeRadius
    fin_cases l <;> simp <;> fun_prop

/-- The unrolling of a neighbourhood of a foot of handle `i`. -/
def footMap (i : Fin g) (q : Space) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 - q 2 / √(coreDistSq g i q)) * (√(handleCoord g i q ^ 2 + q 2 ^ 2) - 1 / 4),
    (1 - q 2 / √(coreDistSq g i q)) * q 1]

/-- The height of the point of the foot chart over a point of the plane. -/
def footHeight (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max 0 (1 / 12 - planeRadius w)

/-- The factor by which the foot chart stretches. -/
def footFactor (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (planeRadius w) (1 / 12) / planeRadius w

/-- The point of the surface over a point of the plane near the foot of sign `σ`. -/
def footInverse (i : Fin g) (σ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : Space :=
  handlePoint i (σ * √((1 / 4 + footFactor w * w 0) ^ 2 - footHeight w ^ 2))
    (footFactor w * w 1) (footHeight w)

/-- The piece of space around the foot of sign `σ`. -/
def footRegion (i : Fin g) (σ : ℝ) : Set Space :=
  {q | 0 < σ * handleCoord g i q ∧ q 2 < 1 / 24 ∧
    coreDistSq g i q < (1 / 8) ^ 2 ∧ |handleCoord g i q| < 1 / 2}

/-- Near a foot the distance from the core is at least `1/12`, and equal to it off the square. -/
theorem foot_cases {i : Fin g} {σ : ℝ} {q : Space} (hq : q ∈ standardSurface g)
    (hU : q ∈ footRegion i σ) :
    (q 2 = 0 ∧ 1 / 12 ≤ √(coreDistSq g i q)) ∨ √(coreDistSq g i q) = 1 / 12 := by
  rcases hq.2.2.2 with ⟨h, hall⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨h, Real.le_sqrt_of_sq_le (hall i)⟩
  · rcases eq_or_ne j i with rfl | hji
    · exact Or.inr (by rw [hj, Real.sqrt_sq (by norm_num)])
    · exact absurd hj (lt_coreDistSq_of_ne hji hU.2.2.2).ne'

theorem footMap_spec {i : Fin g} {σ : ℝ} (hσ : σ ^ 2 = 1) {q : Space}
    (hq : q ∈ standardSurface g) (hU : q ∈ footRegion i σ) :
    (1 / 24 < planeRadius (footMap i q) ∧ planeRadius (footMap i q) < 1 / 8) ∧
      footInverse i σ (footMap i q) = q := by
  have hcase := foot_cases hq hU
  have hq2 := hq.2.2.1
  obtain ⟨hqσ, hqz, hqd, -⟩ := hU
  set ρ := √(coreDistSq g i q) with hρdef
  set R := √(handleCoord g i q ^ 2 + q 2 ^ 2) with hRdef
  have hρ0 : 0 < ρ := by rcases hcase with ⟨-, h⟩ | h <;> linarith
  have hρlt : ρ < 1 / 8 := (Real.sqrt_lt' (by norm_num)).2 hqd
  have hd : 0 < 1 - q 2 / ρ := by
    rw [sub_pos, div_lt_one hρ0]; rcases hcase with ⟨h, -⟩ | h <;> linarith
  have hn : planeRadius (footMap i q) = ρ - q 2 := by
    rw [footMap, planeRadius_smul hd.le, show √((R - 1 / 4) ^ 2 + q 1 ^ 2) = ρ from rfl, sub_mul,
      one_mul, div_mul_cancel₀ _ hρ0.ne']
  refine ⟨?_, ?_⟩
  · rw [hn]; rcases hcase with ⟨h, hb⟩ | h <;> constructor <;> linarith
  have hz' : footHeight (footMap i q) = q 2 := by
    rw [footHeight, hn]
    rcases hcase with ⟨h, hb⟩ | h
    · rw [max_eq_left (by linarith), h]
    · rw [h, max_eq_right (by linarith)]; ring
  have hm : max (ρ - q 2) (1 / 12) = ρ := by
    rcases hcase with ⟨h, hb⟩ | h
    · rw [h, sub_zero, max_eq_left hb]
    · rw [h, max_eq_right (by linarith)]
  have hne : ρ - q 2 ≠ 0 := by intro h; rcases hcase with ⟨h', hb⟩ | h' <;> linarith
  have hcq : footFactor (footMap i q) * (1 - q 2 / ρ) = 1 := by
    rw [footFactor, hn, hm, one_sub_div hρ0.ne', div_mul_div_cancel₀ hne, div_self hρ0.ne']
  have e0 : footFactor (footMap i q) * footMap i q 0 = R - 1 / 4 := by
    show footFactor (footMap i q) * ((1 - q 2 / ρ) * (R - 1 / 4)) = _
    rw [← mul_assoc, hcq, one_mul]
  have e1 : footFactor (footMap i q) * footMap i q 1 = q 1 := by
    show footFactor (footMap i q) * ((1 - q 2 / ρ) * q 1) = _
    rw [← mul_assoc, hcq, one_mul]
  have e2 : σ * √((1 / 4 + (R - 1 / 4)) ^ 2 - q 2 ^ 2) = handleCoord g i q := by
    rw [add_sub_cancel, hRdef, Real.sq_sqrt (by positivity), add_sub_cancel_right,
      Real.sqrt_sq_eq_abs]
    rcases (sq_eq_one_iff).1 hσ with rfl | rfl
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [neg_one_mul, abs_of_neg (by linarith), neg_neg]
  rw [footInverse, e0, e1, hz', e2, handlePoint_handleCoord]

theorem footInverse_spec (i : Fin g) {σ : ℝ} (hσ : σ ^ 2 = 1) {w : EuclideanSpace ℝ (Fin 2)}
    (hw1 : 1 / 24 < planeRadius w) (hw8 : planeRadius w < 1 / 8) :
    footInverse i σ w ∈ standardSurface g ∧ footInverse i σ w ∈ footRegion i σ ∧
      footMap i (footInverse i σ w) = w := by
  set n := planeRadius w with hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : n ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt (by positivity)
  set m := max n (1 / 12) with hm
  have hm12 : 1 / 12 ≤ m := le_max_right _ _
  have hm8 : m < 1 / 8 := max_lt hw8 (by norm_num)
  set z := footHeight w with hz
  have hzw : z = max 0 (1 / 12 - n) := rfl
  set a := footFactor w * w 0 with ha
  set b := footFactor w * w 1 with hb
  have hab : a ^ 2 + b ^ 2 = m ^ 2 := by
    rw [ha, hb, footFactor, mul_pow, mul_pow, ← mul_add, ← hn2, div_pow,
      div_mul_cancel₀ _ (by positivity)]
  have ha' := abs_le_of_sq_le_sq' (a := a) (b := m) (by nlinarith only [hab, sq_nonneg b])
    (by linarith)
  have hb' := abs_le_of_sq_le_sq' (a := b) (b := m) (by nlinarith only [hab, sq_nonneg a])
    (by linarith)
  have hz0 : 0 ≤ z := le_max_left _ _
  have hz24 : z < 1 / 24 := max_lt (by norm_num) (by linarith)
  have hrad : 0 < (1 / 4 + a) ^ 2 - z ^ 2 := by
    nlinarith only [hz0, hz24, ha'.1, hm8]
  set s := √((1 / 4 + a) ^ 2 - z ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hrad
  have hs2 : s ^ 2 = (1 / 4 + a) ^ 2 - z ^ 2 := Real.sq_sqrt hrad.le
  set p := footInverse i σ w with hp
  have hX : handleCoord g i p = σ * s := by
    rw [hp, footInverse, handleCoord_handlePoint, sub_self, add_zero]
  have hz2 : p 2 = z := rfl
  have hy : p 1 = b := rfl
  have hR : √(handleCoord g i p ^ 2 + p 2 ^ 2) = 1 / 4 + a := by
    rw [hX, hz2, mul_pow, hσ, one_mul, hs2, sub_add_cancel, Real.sqrt_sq (by linarith)]
  have hd : coreDistSq g i p = m ^ 2 := by
    rw [coreDistSq, hR, hy, ← hab]; ring
  have hρ : √(coreDistSq g i p) = m := by rw [hd, Real.sqrt_sq (by linarith)]
  have hXlt : |handleCoord g i p| < 1 / 2 := by
    refine lt_of_le_of_lt (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg (p 2)))) ?_
    rw [hR]; linarith
  have hbody : (p 2 = 0 ∧ ∀ j, (1 / 12) ^ 2 ≤ coreDistSq g j p) ∨
      ∃ j, coreDistSq g j p = (1 / 12) ^ 2 := by
    rcases le_total (1 / 12) n with h | h
    · refine Or.inl ⟨by rw [hz2, hzw, max_eq_left (by linarith)], fun j => ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · rw [hd]; exact pow_le_pow_left₀ (by norm_num) hm12 2
      · exact (lt_coreDistSq_of_ne hji hXlt).le
    · exact Or.inr ⟨i, by rw [hd, hm, max_eq_right h]⟩
  have hmem : p ∈ standardSurface g := ⟨(abs_zero_lt_one (i := i) (by linarith)).le,
    by rw [hy, abs_le]; constructor <;> linarith, by rw [hz2]; exact hz0, hbody⟩
  have hσs : 0 < σ * handleCoord g i p := by rw [hX, ← mul_assoc, ← sq, hσ, one_mul]; exact hs0
  have hd8 : coreDistSq g i p < (1 / 8) ^ 2 := by
    rw [hd]; exact pow_lt_pow_left₀ hm8 (by linarith) two_ne_zero
  refine ⟨hmem, ⟨hσs, by rw [hz2]; exact hz24, hd8, hXlt⟩, ?_⟩
  have e : (1 - p 2 / √(coreDistSq g i p)) * footFactor w = 1 := by
    rw [hz2, hρ, footFactor, hzw]
    show _ * (m / n) = 1
    rcases le_total (1 / 12) n with h | h
    · rw [max_eq_left (by linarith), hm, max_eq_left h]; field_simp; ring
    · rw [max_eq_right (by linarith), hm, max_eq_right h]; field_simp; ring
  ext l
  fin_cases l
  · show (1 - p 2 / √(coreDistSq g i p)) * (√(handleCoord g i p ^ 2 + p 2 ^ 2) - 1 / 4) = w 0
    rw [hR, add_sub_cancel_left, ha, ← mul_assoc, e, one_mul]
  · show (1 - p 2 / √(coreDistSq g i p)) * p 1 = w 1
    rw [hy, hb, ← mul_assoc, e, one_mul]

theorem continuousOn_footMap (i : Fin g) (σ : ℝ) :
    ContinuousOn (footMap i) (standardSurface g ∩ footRegion i σ) := by
  have hne : ∀ q ∈ standardSurface g ∩ footRegion i σ, √(coreDistSq g i q) ≠ 0 := fun q hq => by
    rcases foot_cases hq.1 hq.2 with ⟨-, h⟩ | h <;> linarith
  have hdiv : ContinuousOn (fun q => q 2 / √(coreDistSq g i q))
      (standardSurface g ∩ footRegion i σ) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.continuousOn.div
      (continuous_coreDistSq i).sqrt.continuousOn hne
  have hfac : ContinuousOn (fun q => 1 - q 2 / √(coreDistSq g i q))
      (standardSurface g ∩ footRegion i σ) := continuousOn_const.sub hdiv
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun l => ?_)
  fin_cases l
  · exact hfac.mul ((((continuous_handleCoord i).pow 2).add
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.pow 2)).sqrt.sub continuous_const).continuousOn
  · exact hfac.mul (EuclideanSpace.proj (1 : Fin 3)).continuous.continuousOn

theorem continuousOn_footInverse (i : Fin g) (σ : ℝ) :
    ContinuousOn (footInverse i σ) {w | 1 / 24 < planeRadius w ∧ planeRadius w < 1 / 8} := by
  set V := {w | 1 / 24 < planeRadius w ∧ planeRadius w < 1 / 8}
  have hc : ContinuousOn footFactor V :=
    (continuous_planeRadius.max continuous_const).continuousOn.div
      continuous_planeRadius.continuousOn fun w hw =>
        ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 24).trans hw.1)
  have hz : ContinuousOn footHeight V :=
    (continuous_const.max (continuous_const.sub continuous_planeRadius)).continuousOn
  have hl : ∀ l : Fin 2, ContinuousOn (fun w => footFactor w * w l) V := fun l =>
    hc.mul (EuclideanSpace.proj l).continuous.continuousOn
  have hX : ContinuousOn (fun w =>
      σ * √((1 / 4 + footFactor w * w 0) ^ 2 - footHeight w ^ 2)) V :=
    continuousOn_const.mul (((continuousOn_const.add (hl 0)).pow 2).sub (hz.pow 2)).sqrt
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun l => ?_)
  fin_cases l
  · exact ((continuousOn_const.mul (continuousOn_const.add hX)).div_const _).sub continuousOn_const
  · exact hl 1
  · exact hz

/-- A point of the circle of a foot has a chart. -/
theorem exists_chart_foot (i : Fin g) {σ : ℝ} (hσ : σ ^ 2 = 1) {x : standardSurface g}
    (hX : 0 < σ * handleCoord g i x) (hz : (x : Space) 2 = 0)
    (hc : coreDistSq g i x = (1 / 12) ^ 2) :
    ∃ Φ : OpenPartialHomeomorph (standardSurface g) (EuclideanSpace ℝ (Fin 2)), x ∈ Φ.source :=
  exists_planeChart (footMap i) (footInverse i σ) (U := footRegion i σ)
    (V := {w | 1 / 24 < planeRadius w ∧ planeRadius w < 1 / 8})
    ((isOpen_lt continuous_const (continuous_const.mul (continuous_handleCoord i))).and
      ((isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const).and
        ((isOpen_lt (continuous_coreDistSq i) continuous_const).and
          (isOpen_lt (continuous_handleCoord i).abs continuous_const))))
    ((isOpen_lt continuous_const continuous_planeRadius).and
      (isOpen_lt continuous_planeRadius continuous_const))
    (fun _ hq hU => footMap_spec hσ hq hU) (fun _ hw => footInverse_spec i hσ hw.1 hw.2)
    (continuousOn_footMap i σ) (continuousOn_footInverse i σ) x
    ⟨hX, by rw [hz]; norm_num, by rw [hc]; norm_num,
      lt_of_le_of_lt (abs_handleCoord_le_of_coreDistSq_le hc.le) (by norm_num)⟩

/-! ### The square -/

/-- The square `[-1, 1]²` of the plane. -/
def planeSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | |w 0| ≤ 1 ∧ |w 1| ≤ 1}

theorem isClosed_planeSquare : IsClosed planeSquare :=
  (isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous.abs continuous_const).and
    (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous.abs continuous_const)

theorem interior_planeSquare : interior planeSquare = {w | |w 0| < 1 ∧ |w 1| < 1} := by
  refine Subset.antisymm (fun w hw => ?_)
    (interior_maximal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.abs continuous_const).and
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous.abs continuous_const)))
  by_contra hne
  have hmem := interior_subset hw
  have : Filter.Tendsto (fun t : ℝ => t • w) (𝓝 1) (𝓝 w) := by
    have h : Continuous fun t : ℝ => t • w := by fun_prop
    simpa using h.tendsto 1
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ), t • w ∈ planeSquare :=
    (this.eventually (isOpen_interior.mem_nhds hw)).mono fun t ht => interior_subset ht
  obtain ⟨t, ht, ht1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
  obtain ⟨h0, h1⟩ := ht
  have ht1 : 1 < t := ht1
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (zero_lt_one.trans ht1)] at h0 h1
  rcases not_and_or.1 hne with h | h <;> nlinarith [not_lt.1 h]

theorem exists_homeomorph_planeSquare :
    ∃ e : planeSquare ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ w : planeSquare, e w ∈ boundary 2 _ ↔ max |(w : EuclideanSpace ℝ (Fin 2)) 0|
        |(w : EuclideanSpace ℝ (Fin 2)) 1| = 1 := by
  have hc : Convex ℝ planeSquare := by
    intro v hv w hw a b ha hb hab
    constructor <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      refine (abs_add_le _ _).trans ?_ <;>
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] <;>
      nlinarith [hv.1, hv.2, hw.1, hw.2]
  have hne : (interior planeSquare).Nonempty := ⟨0, by simp [interior_planeSquare]⟩
  have hb : Bornology.IsBounded planeSquare := by
    refine (Metric.isBounded_closedBall (x := 0) (r := 2)).subset fun w hw => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left zero_le_two,
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    nlinarith [hw.1, hw.2, abs_nonneg (w 0), abs_nonneg (w 1)]
  obtain ⟨h, -, h₂, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  rw [isClosed_planeSquare.closure_eq] at h₂
  let e := (h.image planeSquare).trans (Homeomorph.setCongr h₂)
  refine ⟨e, fun w => ?_⟩
  rw [← mem_preimage, preimage_boundary e,
    boundary_of_convex hc hne hb isClosed_planeSquare]
  simp only [mem_ofPred_eq, isClosed_planeSquare.frontier_eq, interior_planeSquare, mem_sdiff,
    w.2, true_and]
  constructor
  · intro h
    refine le_antisymm (max_le w.2.1 w.2.2) (not_lt.1 fun hlt => h (max_lt_iff.1 hlt))
  · intro h hlt
    exact absurd h (max_lt hlt.1 hlt.2).ne

/-- A point of the square outside the feet has a chart, and it is a boundary point exactly when
it is on the rim. -/
theorem exists_chart_square {x : standardSurface g}
    (hx : ∀ i, (1 / 12) ^ 2 < coreDistSq g i x) :
    (∃ Φ : OpenPartialHomeomorph (standardSurface g) (EuclideanHalfSpace 2), x ∈ Φ.source) ∧
      (x ∈ boundary 2 (standardSurface g) ↔ max |(x : Space) 0| |(x : Space) 1| = 1) := by
  let U : Set Space := ⋂ i, {q | (1 / 12) ^ 2 < coreDistSq g i q}
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_coreDistSq i)
  let k : EuclideanSpace ℝ (Fin 2) → Space := fun w => !₂[w 0, w 1, 0]
  let f : Space → EuclideanSpace ℝ (Fin 2) := fun q => !₂[q 0, q 1]
  have hkc : Continuous k := by fun_prop
  have hfc : Continuous f := by fun_prop
  have hq2 : ∀ q ∈ standardSurface g, q ∈ U → q 2 = 0 := by
    rintro q ⟨-, -, -, ⟨h, -⟩ | ⟨i, hi⟩⟩ hqU
    · exact h
    · exact absurd hi (mem_iInter.1 hqU i).ne'
  have hkf : ∀ q : Space, q 2 = 0 → k (f q) = q := fun q h => by
    ext l; fin_cases l <;> simp [k, f, h]
  have hfk : ∀ w, f (k w) = w := fun w => by ext l; fin_cases l <;> simp [k, f]
  have hx0 : (x : Space) ∈ U := mem_iInter.2 hx
  have hfmem : ∀ q ∈ standardSurface g, f q ∈ planeSquare := fun q hq => by
    simpa [planeSquare, f] using And.intro hq.1 hq.2.1
  let W : Set (standardSurface g) := Subtype.val ⁻¹' U
  let W' : Set planeSquare := (fun w : planeSquare => k w) ⁻¹' U
  let e : W ≃ₜ W' :=
    { toFun := fun q => ⟨⟨f q.1.1, hfmem _ q.1.2⟩, by
        show k (f q.1.1) ∈ U
        rw [hkf _ (hq2 _ q.1.2 q.2)]; exact q.2⟩
      invFun := fun w => ⟨⟨k w.1.1, by simpa [k] using w.1.2.1, by simpa [k] using w.1.2.2,
        le_of_eq (by simp [k]), Or.inl ⟨by simp [k], fun i => (mem_iInter.1 w.2 i).le⟩⟩, w.2⟩
      left_inv := fun q => Subtype.ext (Subtype.ext (hkf _ (hq2 _ q.1.2 q.2)))
      right_inv := fun w => Subtype.ext (Subtype.ext (hfk _))
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact hfc.comp (continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact hkc.comp (continuous_subtype_val.comp continuous_subtype_val) }
  obtain ⟨es, hes⟩ := exists_homeomorph_planeSquare
  have hW : IsOpen W := hU.preimage continuous_subtype_val
  have hW' : IsOpen W' := hU.preimage (hkc.comp continuous_subtype_val)
  have h1 : IsOpenEmbedding (Subtype.val : W → standardSurface g) := hW.isOpenEmbedding_subtypeVal
  have h2 : IsOpenEmbedding (fun q : W => es (e q).1) :=
    es.isOpenEmbedding.comp (hW'.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)
  let w₀ : W := ⟨x, hx0⟩
  refine ⟨?_, ?_⟩
  · have : Nonempty W := ⟨w₀⟩
    obtain ⟨χ, hχ⟩ :=
      (isTopologicalManifold_closedBall (n := 2)).exists_halfSpace_chart (es (e w₀).1)
    refine ⟨((h1.toOpenPartialHomeomorph _).symm.trans (h2.toOpenPartialHomeomorph _)).trans χ,
      ?_⟩
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.coe_trans]
    refine ⟨⟨⟨w₀, trivial, rfl⟩, trivial⟩, ?_⟩
    show es (e ((h1.toOpenPartialHomeomorph _).symm (w₀ : standardSurface g))).1 ∈ χ.source
    rw [h1.toOpenPartialHomeomorph_left_inv]
    exact hχ
  · rw [show x = (w₀ : standardSurface g) from rfl, mem_boundary_iff_of_isOpenEmbedding h1,
      ← mem_boundary_iff_of_isOpenEmbedding h2, hes]
    simp [e, f, w₀]

/-- A point of `F_g` is in the square outside the closed feet, or on a tube. -/
theorem standardSurface_cases (x : standardSurface g) :
    (∀ i, (1 / 12) ^ 2 < coreDistSq g i x) ∨
      ∃ i, coreDistSq g i x = (1 / 12) ^ 2 := by
  obtain ⟨-, -, -, h⟩ := x.2
  by_cases hc : ∀ i, coreDistSq g i x ≠ (1 / 12) ^ 2
  · rcases h with ⟨-, hall⟩ | ⟨i, hi⟩
    · exact Or.inl fun i => lt_of_le_of_ne (hall i) (hc i).symm
    · exact absurd hi (hc i)
  · push Not at hc
    exact Or.inr hc

/-- A point on a tube has a chart in the plane. -/
theorem exists_chart_of_coreDistSq {x : standardSurface g} {i : Fin g}
    (hi : coreDistSq g i x = (1 / 12) ^ 2) :
    ∃ Φ : OpenPartialHomeomorph (standardSurface g) (EuclideanSpace ℝ (Fin 2)), x ∈ Φ.source := by
  have hX := abs_handleCoord_le_of_coreDistSq_le hi.le
  rcases x.2.2.2.1.lt_or_eq with hz | hz
  · exact exists_chart_tube i hz (by linarith)
  · have hR := (bounds_of_coreDistSq_le hi.le).1
    rw [← hz, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs] at hR
    rcases le_total 0 (handleCoord g i x) with h | h
    · exact exists_chart_foot i (σ := 1) (one_pow 2)
        (by rw [abs_of_nonneg h] at hR; linarith) hz.symm hi
    · exact exists_chart_foot i (σ := -1) (by norm_num)
        (by rw [abs_of_nonpos h] at hR; linarith) hz.symm hi

/-- **`F_g` is a surface.** -/
theorem isTopologicalManifold_standardSurface (g : ℕ) :
    IsTopologicalManifold 2 (standardSurface g) := by
  refine isTopologicalManifold_of_compactSpace fun x => ?_
  rcases standardSurface_cases x with h | ⟨i, hi⟩
  · exact (exists_chart_square h).1
  · obtain ⟨Φ, hΦ⟩ := exists_chart_of_coreDistSq hi
    exact ⟨Φ.trans (EuclideanHalfSpace.expChart 2),
      by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hΦ, mem_univ _⟩⟩

/-- **The boundary of `F_g` is the rim of the square.** -/
theorem boundary_standardSurface (g : ℕ) :
    boundary 2 (standardSurface g) =
      {x : standardSurface g | max |(x : Space) 0| |(x : Space) 1| = 1} := by
  ext x
  rcases standardSurface_cases x with h | ⟨i, hi⟩
  · exact (exists_chart_square h).2
  · obtain ⟨Φ, hΦ⟩ := exists_chart_of_coreDistSq hi
    refine iff_of_false (notMem_boundary_of_mem_source Φ hΦ) fun h => ?_
    have h0 := abs_zero_lt_one (i := i) (q := x)
      (lt_of_le_of_lt (abs_handleCoord_le_of_coreDistSq_le hi.le) (by norm_num))
    have h1 := (bounds_of_coreDistSq_le hi.le).2.2
    exact absurd h (max_lt h0 (by linarith)).ne

/-! ### Connectedness -/

/-- A horizontal or vertical segment in the square outside the feet joins its ends. -/
theorem joinedIn_square {p q : Space}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p + t • q ∈ standardSurface g) :
    JoinedIn (standardSurface g) p q :=
  JoinedIn.ofLine (f := fun t => (1 - t) • p + t • q) (by fun_prop) (by simp) (by simp)
    (image_subset_iff.2 h)

/-- Every point of the square outside the feet is joined to the base point. -/
theorem joinedIn_basepoint_of_eq_zero {q : Space} (hq : q ∈ standardSurface g) (hz : q 2 = 0)
    (hall : ∀ i, (1 / 12) ^ 2 ≤ coreDistSq g i q) :
    JoinedIn (standardSurface g) q (surfaceBasepoint g) := by
  -- a point of height zero which is far from the axis lies in the surface
  have far : ∀ p : Space, |p 0| ≤ 1 → |p 1| ≤ 1 → p 2 = 0 →
      ((∀ i, (1 / 12) ^ 2 ≤ coreDistSq g i p) ∨ 1 / 12 ≤ |p 1| ∨ |p 0| = 1) →
      p ∈ standardSurface g := by
    intro p h0 h1 h2 h
    refine ⟨h0, h1, h2.ge, Or.inl ⟨h2, fun i => ?_⟩⟩
    rcases h with h | h | h
    · exact h i
    · exact le_trans (by nlinarith [sq_abs (p 1)]) (le_add_of_nonneg_left (sq_nonneg _))
    · refine (not_lt.1 fun hc => ?_)
      have := abs_zero_lt_one (i := i) (q := p)
        (lt_of_le_of_lt (abs_handleCoord_le_of_coreDistSq_le hc.le) (by norm_num))
      linarith
  -- moving the second coordinate away from the axis
  obtain ⟨s, hs, hqs⟩ : ∃ s : ℝ, |s| = 1 ∧ |q 1| = s * q 1 := by
    rcases le_total 0 (q 1) with h | h
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h, neg_one_mul]⟩
  have hs2 : s * s = 1 := by rw [← abs_mul_abs_self s, hs, one_mul]
  have j1 : JoinedIn (standardSurface g) q !₂[q 0, s, 0] := by
    refine joinedIn_square fun t ht => far _ ?_ ?_ ?_ ?_ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hz]
    · rw [show (1 - t) * q 0 + t * q 0 = q 0 by ring]; exact hq.1
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.2 ht.2), hs]
      nlinarith [hq.2.1, ht.2]
    · ring
    · left
      intro i
      refine (hall i).trans ?_
      simp only [coreDistSq, handleCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hz]
      rw [show (1 - t) * q 0 + t * q 0 = q 0 by ring,
        show (1 - t) * (0 : ℝ) + t * 0 = 0 by ring]
      have e : q 1 ^ 2 ≤ ((1 - t) * q 1 + t * s) ^ 2 := by
        have h : |q 1| ≤ s * ((1 - t) * q 1 + t * s) := by
          rw [hqs, mul_add, show s * ((1 - t) * q 1) = (1 - t) * (s * q 1) by ring,
            show s * (t * s) = t * (s * s) by ring, hs2]
          nlinarith [hq.2.1, hqs, ht.1]
        nlinarith [sq_abs (q 1), abs_nonneg (q 1), hs2]
      linarith
  have j2 : JoinedIn (standardSurface g) !₂[q 0, s, 0] !₂[-1, s, 0] := by
    refine joinedIn_square fun t ht => far _ ?_ ?_ ?_ (Or.inr (Or.inl ?_)) <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.2 ht.2), abs_neg,
        abs_one]
      nlinarith [hq.1, ht.2]
    · rw [show (1 - t) * s + t * s = s by ring, hs]
    · ring
    · rw [show (1 - t) * s + t * s = s by ring, hs]; norm_num
  have j3 : JoinedIn (standardSurface g) !₂[-1, s, 0] !₂[-1, -1, 0] := by
    refine joinedIn_square fun t ht => far _ ?_ ?_ ?_ (Or.inr (Or.inr ?_)) <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    · rw [show (1 - t) * -1 + t * -1 = (-1 : ℝ) by ring]; simp
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.2 ht.2), hs]
      simp
    · ring
    · rw [show (1 - t) * -1 + t * -1 = (-1 : ℝ) by ring]; simp
  have j4 : JoinedIn (standardSurface g) !₂[-1, -1, 0] (surfaceBasepoint g) := by
    refine joinedIn_square fun t ht => far _ ?_ ?_ ?_ (Or.inr (Or.inl ?_)) <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, surfaceBasepoint,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · rw [mul_zero, add_zero, abs_mul, abs_neg, abs_one, mul_one,
        abs_of_nonneg (sub_nonneg.2 ht.2)]
      linarith [ht.1]
    · rw [show (1 - t) * -1 + t * -1 = (-1 : ℝ) by ring]; simp
    · ring
    · rw [show (1 - t) * -1 + t * -1 = (-1 : ℝ) by ring]; norm_num
  exact ((j1.trans j2).trans j3).trans j4

/-- **`F_g` is path connected.** -/
theorem isPathConnected_standardSurface (g : ℕ) : IsPathConnected (standardSurface g) := by
  refine ⟨surfaceBasepoint g, (surfaceBasepoint g).2, fun {q} hq => JoinedIn.symm ?_⟩
  obtain ⟨h0, h1, h2, ⟨hz, hall⟩ | ⟨i, hi⟩⟩ := id hq
  · exact joinedIn_basepoint_of_eq_zero hq hz hall
  -- slide along the tube down to a foot
  set X := handleCoord g i q with hXdef
  set R := √(X ^ 2 + q 2 ^ 2) with hRdef
  obtain ⟨hR1, hR2, hy⟩ := bounds_of_coreDistSq_le hi.le
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR1
  have hR2' : R ^ 2 = X ^ 2 + q 2 ^ 2 := Real.sq_sqrt (by positivity)
  let p : ℝ → Space := fun t =>
    handlePoint i ((1 - t) * X + t * R) (q 1) (√(R ^ 2 - ((1 - t) * X + t * R) ^ 2))
  have hXR : |X| ≤ R := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, |(1 - t) * X + t * R| ≤ R := fun t ht => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_pos hR0]
    nlinarith [ht.2]
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, coreDistSq g i (p t) = (1 / 12) ^ 2 := fun t ht => by
    rw [← hi]
    simp only [coreDistSq, p, handleCoord_handlePoint, sub_self, add_zero]
    simp only [handlePoint, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero]
    rw [Real.sq_sqrt (sub_nonneg.2 (sq_le_sq.2 ((hle t ht).trans_eq (abs_of_pos hR0).symm))),
      add_sub_cancel, Real.sqrt_sq hR0.le]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ standardSurface g := fun t ht =>
    ⟨abs_handlePoint_zero_le i ((hle t ht).trans (hR2.trans (by norm_num))) _ _,
      (bounds_of_coreDistSq_le (hc t ht).le).2.2.trans (by norm_num), Real.sqrt_nonneg _,
      Or.inr ⟨i, hc t ht⟩⟩
  have j : JoinedIn (standardSurface g) q (p 1) := by
    refine JoinedIn.ofLine (f := p) (by unfold p handlePoint; fun_prop) ?_ rfl
      (image_subset_iff.2 hmem)
    simp only [p, sub_zero, one_mul, zero_mul, add_zero]
    rw [hR2', add_sub_cancel_left, Real.sqrt_sq h2, handlePoint_handleCoord]
  have hp2 : p 1 2 = 0 := by simp [p, handlePoint]
  refine j.trans (joinedIn_basepoint_of_eq_zero (hmem 1 (by simp)) hp2 fun k => ?_)
  rcases eq_or_ne k i with rfl | hki
  · exact (hc 1 (by simp)).ge
  · refine (lt_coreDistSq_of_ne hki ?_).le
    exact lt_of_le_of_lt (abs_handleCoord_le_of_coreDistSq_le (hc 1 (by simp)).le) (by norm_num)

instance pathConnectedSpace_standardSurface (g : ℕ) : PathConnectedSpace (standardSurface g) :=
  isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_standardSurface g)

end FiniteTypeFoundations

end
