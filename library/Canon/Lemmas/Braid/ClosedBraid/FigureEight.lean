import Canon.Lemmas.Braid.ClosedBraid.OfConfLoop
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Knot.FigureEight
import Canon.Lemmas.Knot.FigureEightMirror

/-!
# The figure-eight knot is the closure of a braid on three strands

The figure-eight knot `t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` turns three times
around the vertical axis, so it is a closed braid on three strands in the geometric sense: the
half-plane at the angle `θ` meets it in the three points with `3t = θ + 2πa`, `a = 0, 1, 2`. This
file reads its braid.

* `Braid.ClosedBraid.isClosure_of_confHomotopic_readsOn`: a link that winds around the axis
  along a loop of configurations is a closure of the braid of a word that a homotopic loop
  reads over a full turn.
* `Braid.ClosedBraid.readsOn_figureEight`: from the angle `π / 4` on, the three strands of the
  figure-eight knot read the word `σ₀⁻¹ σ₁ σ₀⁻¹ σ₁`: the differences of the radii and of the
  heights of two strands are products of sines and cosines, whose signs are known on the
  intervals between the four crossings of a turn.
* `Braid.ClosedBraid.isClosure_figureEight_inv`, `Braid.ClosedBraid.isClosure_figureEight`: the
  figure-eight knot is a closure of `σ₀⁻¹ σ₁ σ₀⁻¹ σ₁` and, as it is isotopic to its mirror
  image, of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`.
-/

open scoped Manifold ContDiff

namespace Braid

namespace ClosedBraid

open Real

variable {n m : ℕ}

/-! ### Links that read a word -/

/-- **A link that reads a word is a closure of its braid.** Let a link wind around the axis
along a loop of configurations, and let a loop homotopic to this one read the word `w` over a
full turn. Then the link is a closure of the braid of `w`. -/
theorem isClosure_of_confHomotopic_readsOn {ρ : Equiv.Perm (Fin n)} {r z r' z' : Fin n → ℝ → ℝ}
    (hhom : ConfHomotopic ρ r z r' z') {w : List (Fin (n - 1) × Bool)} {e : Fin n ≃ Fin n}
    (hread : ReadsOn r' z' w e 0 (2 * π)) (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod ρ (f c) * t),
      z (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t)) :
    IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L := by
  -- the strands are renumbered by their slots
  have hhom₁ := hhom.relabel e
  have hread₁ := hread.relabel e
  rw [Equiv.symm_trans_self] at hread₁
  have hc₁ := hhom₁.isConfLoop_right
  have hρw : (e.symm.trans ρ).trans e = strandPerm w := by
    ext a
    have h1 := ReadsOn.monodromy_eq hc₁ hread₁ a
    have h2 := ReadsOn.monodromy_eq (isConfLoop_strandPos w) (readsOn_strandPos w) a
    rw [Equiv.refl_apply] at h1 h2
    rw [h1, h2]
  rw [hρw] at hhom₁ hc₁
  -- the loop that reads the word is homotopic to the loop of the closed braid of the word
  obtain ⟨Φ, hΦ, hΦs, hhom₂⟩ :=
    ReadsOn.confHomotopic hc₁ (isConfLoop_strandPos w) hread₁ (readsOn_strandPos w)
  have hhom₃ := (ConfHomotopic.comp_reparam (isConfLoop_strandPos w) hΦ hΦs).symm
  have hall := (hhom₁.trans hhom₂).trans hhom₃
  have hf₁ : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (e (f c)) k := by
    intro k
    obtain ⟨c, hc1, hc2⟩ := hf (e.symm k)
    rw [← hρw]
    exact ⟨c, (sameCycle_conj_iff e ρ _ _).2 hc1,
      fun c' hc' => hc2 c' ((sameCycle_conj_iff e ρ _ _).1 hc')⟩
  have hper : ∀ c, Function.minimalPeriod (strandPerm w) (e (f c)) =
      Function.minimalPeriod ρ (f c) := by
    intro c
    rw [← hρw]
    exact minimalPeriod_conj e ρ (f c)
  refine ⟨w, closedBraid w (fun c => e (f c)) hf₁, rfl,
    isClosedBraid_closedBraid w (fun c => e (f c)) hf₁, ?_⟩
  refine (isotopic_of_confHomotopic hall (fun c => e (f c)) hf₁ L _ (fun c t => ?_)
    (fun c t => ?_)).symm
  · rw [hL, hper, Equiv.symm_apply_apply]
  · rw [closedBraid_apply]

/-! ### The strands of the figure-eight knot -/

/-- The sine is positive between `2πk` and `2πk + π`. -/
theorem sin_pos_of_turns (k : ℕ) {x : ℝ} (h1 : k * (2 * π) < x) (h2 : x < k * (2 * π) + π) :
    0 < sin x := by
  rw [← sin_sub_nat_mul_two_pi x k]
  exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- The sine is negative between `2πk - π` and `2πk`. -/
theorem sin_neg_of_turns (k : ℕ) {x : ℝ} (h1 : k * (2 * π) - π < x) (h2 : x < k * (2 * π)) :
    sin x < 0 := by
  rw [← sin_sub_nat_mul_two_pi x k]
  exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

/-- The cosine is positive between `2πk - π/2` and `2πk + π/2`. -/
theorem cos_pos_of_turns (k : ℕ) {x : ℝ} (h1 : k * (2 * π) - π / 2 < x)
    (h2 : x < k * (2 * π) + π / 2) : 0 < cos x := by
  rw [← cos_sub_nat_mul_two_pi x k]
  exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- The distance from the axis, at the angle `θ`, of the strand `a` of the figure-eight knot
`t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)`, which turns three times around the
axis: the strand `a` is the part of the knot with `3t = θ + 2πa`. -/
noncomputable def eightRadius (a : Fin 3) (θ : ℝ) : ℝ :=
  2 + cos (2 * (θ + 2 * π * ((a : ℕ) : ℝ)) / 3)

/-- The height, at the angle `θ`, of the strand `a` of the figure-eight knot. -/
noncomputable def eightHeight (a : Fin 3) (θ : ℝ) : ℝ :=
  sin (4 * (θ + 2 * π * ((a : ℕ) : ℝ)) / 3)

/-- The difference of the distances from the axis of two strands at the angle `θ`, as a product of
two sines. -/
theorem eightRadius_sub (a b : Fin 3) (θ : ℝ) : eightRadius a θ - eightRadius b θ =
    -2 * sin ((2 * θ + 2 * π * (((a : ℕ) : ℝ) + ((b : ℕ) : ℝ))) / 3) *
      sin (2 * π * (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / 3) := by
  unfold eightRadius
  rw [add_sub_add_left_eq_sub, cos_sub_cos]
  congr 2 <;> ring_nf

/-- The difference of the heights of two strands at the angle `θ`, as a product of a sine and a
cosine. -/
theorem eightHeight_sub (a b : Fin 3) (θ : ℝ) : eightHeight a θ - eightHeight b θ =
    2 * sin (4 * π * (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / 3) *
      cos ((4 * θ + 4 * π * (((a : ℕ) : ℝ) + ((b : ℕ) : ℝ))) / 3) := by
  unfold eightHeight
  rw [sin_sub_sin]
  congr 2 <;> ring_nf

/-! ### The radial order of the strands -/

/-- For `-π < θ < π / 2` the strand `1` is nearer to the axis than the strand `0`. -/
theorem eightRadius_one_lt_zero {θ : ℝ} (h1 : -π < θ) (h2 : θ < π / 2) :
    eightRadius 1 θ < eightRadius 0 θ := by
  have h := eightRadius_sub 0 1 θ
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h
  have hA : 0 < sin ((2 * θ + 2 * π * (0 + 1)) / 3) :=
    sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have hB : sin (2 * π * (0 - 1) / 3) < 0 :=
    sin_neg_of_neg_of_neg_pi_lt (by linarith [pi_pos]) (by linarith [pi_pos])
  nlinarith [mul_pos hA (neg_pos.mpr hB)]

/-- For `π / 2 < θ < 2 π` the strand `0` is nearer to the axis than the strand `1`. -/
theorem eightRadius_zero_lt_one {θ : ℝ} (h1 : π / 2 < θ) (h2 : θ < 2 * π) :
    eightRadius 0 θ < eightRadius 1 θ := by
  have h := eightRadius_sub 0 1 θ
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h
  have hA : sin ((2 * θ + 2 * π * (0 + 1)) / 3) < 0 :=
    sin_neg_of_turns 1 (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
  have hB : sin (2 * π * (0 - 1) / 3) < 0 :=
    sin_neg_of_neg_of_neg_pi_lt (by linarith [pi_pos]) (by linarith [pi_pos])
  nlinarith [mul_pos (neg_pos.mpr hA) (neg_pos.mpr hB)]

/-- For `2 π < θ < 7 π / 2` the strand `1` is nearer to the axis than the strand `0`. -/
theorem eightRadius_one_lt_zero' {θ : ℝ} (h1 : 2 * π < θ) (h2 : θ < 7 * π / 2) :
    eightRadius 1 θ < eightRadius 0 θ := by
  have h := eightRadius_sub 0 1 θ
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h
  have hA : 0 < sin ((2 * θ + 2 * π * (0 + 1)) / 3) :=
    sin_pos_of_turns 1 (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
  have hB : sin (2 * π * (0 - 1) / 3) < 0 :=
    sin_neg_of_neg_of_neg_pi_lt (by linarith [pi_pos]) (by linarith [pi_pos])
  nlinarith [mul_pos hA (neg_pos.mpr hB)]

/-- For `-π / 2 < θ < π` the strand `2` is nearer to the axis than the strand `0`. -/
theorem eightRadius_two_lt_zero {θ : ℝ} (h1 : -(π / 2) < θ) (h2 : θ < π) :
    eightRadius 2 θ < eightRadius 0 θ := by
  have h := eightRadius_sub 0 2 θ
  simp only [Fin.val_zero, Fin.val_two, Nat.cast_zero, Nat.cast_ofNat] at h
  have hA : sin ((2 * θ + 2 * π * (0 + 2)) / 3) < 0 :=
    sin_neg_of_turns 1 (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
  have hB : 0 < sin (2 * π * (0 - 2) / 3) := by
    rw [← sin_add_two_pi]
    exact sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  nlinarith [mul_pos (neg_pos.mpr hA) hB]

/-- For `π < θ < 5 π / 2` the strand `0` is nearer to the axis than the strand `2`. -/
theorem eightRadius_zero_lt_two {θ : ℝ} (h1 : π < θ) (h2 : θ < 5 * π / 2) :
    eightRadius 0 θ < eightRadius 2 θ := by
  have h := eightRadius_sub 0 2 θ
  simp only [Fin.val_zero, Fin.val_two, Nat.cast_zero, Nat.cast_ofNat] at h
  have hA : 0 < sin ((2 * θ + 2 * π * (0 + 2)) / 3) :=
    sin_pos_of_turns 1 (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
  have hB : 0 < sin (2 * π * (0 - 2) / 3) := by
    rw [← sin_add_two_pi]
    exact sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  nlinarith [mul_pos hA hB]

/-- For `0 < θ < 3 π / 2` the strand `2` is nearer to the axis than the strand `1`. -/
theorem eightRadius_two_lt_one {θ : ℝ} (h1 : 0 < θ) (h2 : θ < 3 * π / 2) :
    eightRadius 2 θ < eightRadius 1 θ := by
  have h := eightRadius_sub 1 2 θ
  simp only [Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat] at h
  have hA : 0 < sin ((2 * θ + 2 * π * (1 + 2)) / 3) :=
    sin_pos_of_turns 1 (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
  have hB : sin (2 * π * (1 - 2) / 3) < 0 :=
    sin_neg_of_neg_of_neg_pi_lt (by linarith [pi_pos]) (by linarith [pi_pos])
  nlinarith [mul_pos hA (neg_pos.mpr hB)]

/-- For `3 π / 2 < θ < 3 π` the strand `1` is nearer to the axis than the strand `2`. -/
theorem eightRadius_one_lt_two {θ : ℝ} (h1 : 3 * π / 2 < θ) (h2 : θ < 3 * π) :
    eightRadius 1 θ < eightRadius 2 θ := by
  have h := eightRadius_sub 1 2 θ
  simp only [Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat] at h
  have hA : sin ((2 * θ + 2 * π * (1 + 2)) / 3) < 0 :=
    sin_neg_of_turns 2 (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
  have hB : sin (2 * π * (1 - 2) / 3) < 0 :=
    sin_neg_of_neg_of_neg_pi_lt (by linarith [pi_pos]) (by linarith [pi_pos])
  nlinarith [mul_pos (neg_pos.mpr hA) (neg_pos.mpr hB)]

/-! ### The heights of the strands that cross -/

/-- For `π / 8 < θ < 7 π / 8` the strand `1` is below the strand `0`. -/
theorem eightHeight_one_lt_zero {θ : ℝ} (h1 : π / 8 < θ) (h2 : θ < 7 * π / 8) :
    eightHeight 1 θ < eightHeight 0 θ := by
  have h := eightHeight_sub 0 1 θ
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h
  have hA : 0 < cos ((4 * θ + 4 * π * (0 + 1)) / 3) :=
    cos_pos_of_turns 1 (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
  have hB : 0 < sin (4 * π * (0 - 1) / 3) := by
    rw [← sin_add_two_pi]
    exact sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  nlinarith [mul_pos hB hA]

/-- For `13 π / 8 < θ < 19 π / 8` the strand `1` is below the strand `0`. -/
theorem eightHeight_one_lt_zero' {θ : ℝ} (h1 : 13 * π / 8 < θ) (h2 : θ < 19 * π / 8) :
    eightHeight 1 θ < eightHeight 0 θ := by
  have h := eightHeight_sub 0 1 θ
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h
  have hA : 0 < cos ((4 * θ + 4 * π * (0 + 1)) / 3) :=
    cos_pos_of_turns 2 (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
  have hB : 0 < sin (4 * π * (0 - 1) / 3) := by
    rw [← sin_add_two_pi]
    exact sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  nlinarith [mul_pos hB hA]

/-- For `5 π / 8 < θ < 11 π / 8` the strand `0` is below the strand `2`. -/
theorem eightHeight_zero_lt_two {θ : ℝ} (h1 : 5 * π / 8 < θ) (h2 : θ < 11 * π / 8) :
    eightHeight 0 θ < eightHeight 2 θ := by
  have h := eightHeight_sub 0 2 θ
  simp only [Fin.val_zero, Fin.val_two, Nat.cast_zero, Nat.cast_ofNat] at h
  have hA : 0 < cos ((4 * θ + 4 * π * (0 + 2)) / 3) :=
    cos_pos_of_turns 2 (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
  have hB : sin (4 * π * (0 - 2) / 3) < 0 := by
    rw [← sin_add_two_pi]
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith [pi_pos]) (by linarith [pi_pos])
  nlinarith [mul_pos (neg_pos.mpr hB) hA]

/-- For `9 π / 8 < θ < 15 π / 8` the strand `2` is below the strand `1`. -/
theorem eightHeight_two_lt_one {θ : ℝ} (h1 : 9 * π / 8 < θ) (h2 : θ < 15 * π / 8) :
    eightHeight 2 θ < eightHeight 1 θ := by
  have h := eightHeight_sub 1 2 θ
  simp only [Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat] at h
  have hA : 0 < cos ((4 * θ + 4 * π * (1 + 2)) / 3) :=
    cos_pos_of_turns 3 (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
  have hB : 0 < sin (4 * π * (1 - 2) / 3) := by
    rw [← sin_add_two_pi]
    exact sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  nlinarith [mul_pos hB hA]

/-! ### The loop of configurations of the figure-eight knot -/

/-- The strands of the figure-eight knot in cylindrical coordinates. -/
theorem figureEightCurve_eq_cyl (a : Fin 3) (θ : ℝ) :
    Knot.figureEightCurve ((θ + 2 * π * ((a : ℕ) : ℝ)) / 3) =
      cyl (eightRadius a θ, eightHeight a θ) θ := by
  have h3 : 3 * ((θ + 2 * π * ((a : ℕ) : ℝ)) / 3) = θ + ((a : ℕ) : ℝ) * (2 * π) := by ring
  have h2 : 2 * ((θ + 2 * π * ((a : ℕ) : ℝ)) / 3) = 2 * (θ + 2 * π * ((a : ℕ) : ℝ)) / 3 := by
    ring
  have h4 : 4 * ((θ + 2 * π * ((a : ℕ) : ℝ)) / 3) = 4 * (θ + 2 * π * ((a : ℕ) : ℝ)) / 3 := by
    ring
  unfold Knot.figureEightCurve cyl eightRadius eightHeight
  rw [h3, h2, h4, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

/-- One turn later the strand `0` is at the distance from the axis at which the strand `1` was: the
strand `1` continues it. -/
theorem eightRadius_add_two_pi_zero (θ : ℝ) : eightRadius 0 (θ + 2 * π) = eightRadius 1 θ := by
  unfold eightRadius
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  congr 2
  ring

/-- One turn later the strand `1` is at the distance from the axis at which the strand `2` was: the
strand `2` continues it. -/
theorem eightRadius_add_two_pi_one (θ : ℝ) : eightRadius 1 (θ + 2 * π) = eightRadius 2 θ := by
  unfold eightRadius
  simp only [Fin.val_two, Fin.val_one, Nat.cast_ofNat, Nat.cast_one]
  congr 2
  ring

/-- One turn later the strand `2` is at the distance from the axis at which the strand `0` was: the
strand `0` continues it. -/
theorem eightRadius_add_two_pi_two (θ : ℝ) : eightRadius 2 (θ + 2 * π) = eightRadius 0 θ := by
  unfold eightRadius
  simp only [Fin.val_two, Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero]
  have h : 2 * (θ + 2 * π + 2 * π * 2) / 3 = 2 * (θ + 2 * π * 0) / 3 + (2 : ℕ) * (2 * π) := by
    push_cast
    ring
  rw [h, cos_add_nat_mul_two_pi]

/-- One turn later the strand `0` is at the height at which the strand `1` was. -/
theorem eightHeight_add_two_pi_zero (θ : ℝ) : eightHeight 0 (θ + 2 * π) = eightHeight 1 θ := by
  unfold eightHeight
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  congr 1
  ring

/-- One turn later the strand `1` is at the height at which the strand `2` was. -/
theorem eightHeight_add_two_pi_one (θ : ℝ) : eightHeight 1 (θ + 2 * π) = eightHeight 2 θ := by
  unfold eightHeight
  simp only [Fin.val_two, Fin.val_one, Nat.cast_ofNat, Nat.cast_one]
  congr 1
  ring

/-- One turn later the strand `2` is at the height at which the strand `0` was. -/
theorem eightHeight_add_two_pi_two (θ : ℝ) : eightHeight 2 (θ + 2 * π) = eightHeight 0 θ := by
  unfold eightHeight
  simp only [Fin.val_two, Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero]
  have h : 4 * (θ + 2 * π + 2 * π * 2) / 3 = 4 * (θ + 2 * π * 0) / 3 + (4 : ℕ) * (2 * π) := by
    push_cast
    ring
  rw [h, sin_add_nat_mul_two_pi]

/-- The three strands of the figure-eight knot form a loop of configurations; after a full turn
each strand continues as the next one. -/
theorem isConfLoop_figureEight : IsConfLoop (finRotate 3) eightRadius eightHeight where
  contDiff_r a := by
    unfold eightRadius
    fun_prop
  contDiff_z a := by
    unfold eightHeight
    fun_prop
  pos a θ := by
    unfold eightRadius
    linarith [neg_one_le_cos (2 * (θ + 2 * π * ((a : ℕ) : ℝ)) / 3)]
  inj θ a b hr hz := by
    have h : Knot.figureEightCurve ((θ + 2 * π * ((a : ℕ) : ℝ)) / 3) =
        Knot.figureEightCurve ((θ + 2 * π * ((b : ℕ) : ℝ)) / 3) := by
      rw [figureEightCurve_eq_cyl, figureEightCurve_eq_cyl, hr, hz]
    obtain ⟨k, hk⟩ := Knot.figureEightCurve_injective h
    have h0 : (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ) - 3 * (k : ℝ)) * (2 * π) = 0 := by
      linear_combination 3 * hk
    have h1 : ((a : ℕ) : ℝ) - ((b : ℕ) : ℝ) - 3 * (k : ℝ) = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · linarith [pi_pos]
    have h2 : ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) - 3 * k = 0 := by exact_mod_cast h1
    have ha := a.isLt
    have hb := b.isLt
    exact Fin.ext (by omega)
  shift_r a θ := by
    fin_cases a
    · exact eightRadius_add_two_pi_zero θ
    · exact eightRadius_add_two_pi_one θ
    · exact eightRadius_add_two_pi_two θ
  shift_z a θ := by
    fin_cases a
    · exact eightHeight_add_two_pi_zero θ
    · exact eightHeight_add_two_pi_one θ
    · exact eightHeight_add_two_pi_two θ

/-! ### Reading a word with three strands -/

/-- Three strands whose radii are in a fixed strict order stay in their slots. -/
theorem idleOn_of_three {r : Fin 3 → ℝ → ℝ} {e : Fin 3 ≃ Fin 3} {α β : ℝ} (x y w : Fin 3)
    (hx : e x = 0) (hy : e y = 1) (hw : e w = 2)
    (h1 : ∀ θ ∈ Set.Icc α β, r y θ < r x θ) (h2 : ∀ θ ∈ Set.Icc α β, r w θ < r y θ) :
    IdleOn r e α β := by
  intro θ hθ a b hab
  have hx' : e.symm 0 = x := by rw [← hx, e.symm_apply_apply]
  have hy' : e.symm 1 = y := by rw [← hy, e.symm_apply_apply]
  have hw' : e.symm 2 = w := by rw [← hw, e.symm_apply_apply]
  have k01 : r (e.symm 1) θ < r (e.symm 0) θ := by
    rw [hx', hy']
    exact h1 θ hθ
  have k02 : r (e.symm 2) θ < r (e.symm 0) θ := by
    rw [hx', hw']
    exact (h2 θ hθ).trans (h1 θ hθ)
  have k12 : r (e.symm 2) θ < r (e.symm 1) θ := by
    rw [hy', hw']
    exact h2 θ hθ
  have ha : a = e.symm (e a) := (e.symm_apply_apply a).symm
  have hb : b = e.symm (e b) := (e.symm_apply_apply b).symm
  rw [ha, hb]
  generalize e a = i at hab ⊢
  generalize e b = j at hab ⊢
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hab (by decide)
    | exact k01
    | exact k02
    | exact k12

/-- Three strands of which the two outer ones may pass each other: a crossing of the first
letter or of its inverse. -/
theorem crossOn_zero_of_three {r z : Fin 3 → ℝ → ℝ} {e : Fin 3 ≃ Fin 3} {α β : ℝ} (b₀ : Bool)
    (x y w : Fin 3) (hx : e x = 0) (hy : e y = 1) (hw : e w = 2)
    (h1 : ∀ θ ∈ Set.Icc α β, r w θ < r x θ) (h2 : ∀ θ ∈ Set.Icc α β, r w θ < r y θ)
    (h3 : ∀ θ ∈ Set.Icc α β, if b₀ then z x θ < z y θ else z y θ < z x θ) :
    CrossOn r z e ((0 : Fin (3 - 1)), b₀) α β := by
  intro θ hθ
  have hx' : e.symm 0 = x := by rw [← hx, e.symm_apply_apply]
  have hy' : e.symm 1 = y := by rw [← hy, e.symm_apply_apply]
  have hw' : e.symm 2 = w := by rw [← hw, e.symm_apply_apply]
  have k02 : r (e.symm 2) θ < r (e.symm 0) θ := by
    rw [hx', hw']
    exact h1 θ hθ
  have k12 : r (e.symm 2) θ < r (e.symm 1) θ := by
    rw [hy', hw']
    exact h2 θ hθ
  refine ⟨fun a b hab hn => ?_, fun a b ha hb => ?_⟩
  · have ha : a = e.symm (e a) := (e.symm_apply_apply a).symm
    have hb : b = e.symm (e b) := (e.symm_apply_apply b).symm
    rw [ha, hb]
    generalize e a = i at hab hn ⊢
    generalize e b = j at hab hn ⊢
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hab (by decide)
      | exact absurd ⟨rfl, rfl⟩ hn
      | exact k02
      | exact k12
  · have ha2 : a = x := e.injective (by rw [hx]; exact Fin.ext ha)
    have hb2 : b = y := e.injective (by rw [hy]; exact Fin.ext hb)
    rw [ha2, hb2]
    exact h3 θ hθ

/-- Three strands of which the two inner ones may pass each other: a crossing of the second
letter or of its inverse. -/
theorem crossOn_one_of_three {r z : Fin 3 → ℝ → ℝ} {e : Fin 3 ≃ Fin 3} {α β : ℝ} (b₀ : Bool)
    (x y w : Fin 3) (hx : e x = 0) (hy : e y = 1) (hw : e w = 2)
    (h1 : ∀ θ ∈ Set.Icc α β, r y θ < r x θ) (h2 : ∀ θ ∈ Set.Icc α β, r w θ < r x θ)
    (h3 : ∀ θ ∈ Set.Icc α β, if b₀ then z y θ < z w θ else z w θ < z y θ) :
    CrossOn r z e ((1 : Fin (3 - 1)), b₀) α β := by
  intro θ hθ
  have hx' : e.symm 0 = x := by rw [← hx, e.symm_apply_apply]
  have hy' : e.symm 1 = y := by rw [← hy, e.symm_apply_apply]
  have hw' : e.symm 2 = w := by rw [← hw, e.symm_apply_apply]
  have k01 : r (e.symm 1) θ < r (e.symm 0) θ := by
    rw [hx', hy']
    exact h1 θ hθ
  have k02 : r (e.symm 2) θ < r (e.symm 0) θ := by
    rw [hx', hw']
    exact h2 θ hθ
  refine ⟨fun a b hab hn => ?_, fun a b ha hb => ?_⟩
  · have ha : a = e.symm (e a) := (e.symm_apply_apply a).symm
    have hb : b = e.symm (e b) := (e.symm_apply_apply b).symm
    rw [ha, hb]
    generalize e a = i at hab hn ⊢
    generalize e b = j at hab hn ⊢
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hab (by decide)
      | exact absurd ⟨rfl, rfl⟩ hn
      | exact k01
      | exact k02
  · have ha2 : a = y := e.injective (by rw [hy]; exact Fin.ext ha)
    have hb2 : b = w := e.injective (by rw [hw]; exact Fin.ext hb)
    rw [ha2, hb2]
    exact h3 θ hθ

/-- Read from the angle `π / 4` on, the strands of the figure-eight knot cross four times in a
full turn, at the angles `π / 2`, `π`, `3π / 2` and `2π`, and read the word
`σ₀⁻¹ σ₁ σ₀⁻¹ σ₁`. -/
theorem readsOn_figureEight :
    ReadsOn (fun a θ => eightRadius a (θ + π / 4)) (fun a θ => eightHeight a (θ + π / 4))
      ([(0, false), (1, true), (0, false), (1, true)] : List (Fin (3 - 1) × Bool))
      (Equiv.refl (Fin 3)) 0 (2 * π) := by
  have hπ := pi_pos
  refine ⟨π / 8, 3 * π / 8, by linarith, by linarith, by linarith, ?_, ?_,
    5 * π / 8, 7 * π / 8, by linarith, by linarith, by linarith, ?_, ?_,
    9 * π / 8, 11 * π / 8, by linarith, by linarith, by linarith, ?_, ?_,
    13 * π / 8, 15 * π / 8, by linarith, by linarith, by linarith, ?_, ?_,
    by linarith, ?_⟩
  · exact idleOn_of_three 0 1 2 rfl rfl rfl
      (fun θ hθ => eightRadius_one_lt_zero (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => eightRadius_two_lt_one (by linarith [hθ.1]) (by linarith [hθ.2]))
  · exact crossOn_zero_of_three false 0 1 2 rfl rfl rfl
      (fun θ hθ => eightRadius_two_lt_zero (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => eightRadius_two_lt_one (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => eightHeight_one_lt_zero (by linarith [hθ.1]) (by linarith [hθ.2]))
  · exact idleOn_of_three 1 0 2 (by decide) (by decide) (by decide)
      (fun θ hθ => eightRadius_zero_lt_one (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => eightRadius_two_lt_zero (by linarith [hθ.1]) (by linarith [hθ.2]))
  · exact crossOn_one_of_three true 1 0 2 (by decide) (by decide) (by decide)
      (fun θ hθ => eightRadius_zero_lt_one (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => eightRadius_two_lt_one (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => eightHeight_zero_lt_two (by linarith [hθ.1]) (by linarith [hθ.2]))
  · exact idleOn_of_three 1 2 0 (by decide) (by decide) (by decide)
      (fun θ hθ => eightRadius_two_lt_one (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => eightRadius_zero_lt_two (by linarith [hθ.1]) (by linarith [hθ.2]))
  · exact crossOn_zero_of_three false 1 2 0 (by decide) (by decide) (by decide)
      (fun θ hθ => eightRadius_zero_lt_one (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => eightRadius_zero_lt_two (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => eightHeight_two_lt_one (by linarith [hθ.1]) (by linarith [hθ.2]))
  · exact idleOn_of_three 2 1 0 (by decide) (by decide) (by decide)
      (fun θ hθ => eightRadius_one_lt_two (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => eightRadius_zero_lt_one (by linarith [hθ.1]) (by linarith [hθ.2]))
  · exact crossOn_one_of_three true 2 1 0 (by decide) (by decide) (by decide)
      (fun θ hθ => eightRadius_one_lt_two (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => eightRadius_zero_lt_two (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => eightHeight_one_lt_zero' (by linarith [hθ.1]) (by linarith [hθ.2]))
  · exact idleOn_of_three 2 0 1 (by decide) (by decide) (by decide)
      (fun θ hθ => eightRadius_zero_lt_two (by linarith [hθ.1]) (by linarith [hθ.2]))
      (fun θ hθ => eightRadius_one_lt_zero' (by linarith [hθ.1]) (by linarith [hθ.2]))

/-! ### The figure-eight knot as a closure -/

/-- The figure-eight knot `t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` is a closure
of the braid `σ₀⁻¹ σ₁ σ₀⁻¹ σ₁` on three strands. -/
theorem isClosure_mk_figureEightWord_inv :
    IsClosure (BraidGroup.mk 3 (FreeGroup.mk [(0, false), (1, true), (0, false), (1, true)]))
      Knot.figureEight := by
  have hhom := ConfHomotopic.comp_reparam isConfLoop_figureEight (φ := fun θ => θ + π / 4)
    (by fun_prop) (fun θ => by ring)
  have hper : Function.minimalPeriod (finRotate 3) (0 : Fin 3) = 3 :=
    Function.minimalPeriod_eq_prime (by decide) (by decide)
  refine isClosure_of_confHomotopic_readsOn hhom readsOn_figureEight (fun _ => 0) (fun k => ?_)
    Knot.figureEight (fun c t => ?_)
  · refine ⟨0, ?_, fun c _ => Subsingleton.elim c 0⟩
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  · rw [hper]
    have h := figureEightCurve_eq_cyl 0 ((3 : ℕ) * t)
    rw [← h]
    simp [Knot.figureEight]

/-- The word `σ₀⁻¹ σ₁ σ₀⁻¹ σ₁` represents the braid `(σ 0)⁻¹ * σ 1 * (σ 0)⁻¹ * σ 1`. -/
theorem mk_figureEightWord_inv :
    BraidGroup.mk 3 (FreeGroup.mk [(0, false), (1, true), (0, false), (1, true)]) =
      (BraidGroup.σ 0)⁻¹ * BraidGroup.σ 1 * (BraidGroup.σ 0)⁻¹ * BraidGroup.σ 1 := by
  have h1 : (FreeGroup.mk [((0 : Fin (3 - 1)), false), (1, true), (0, false), (1, true)] :
      FreeGroup (Fin (3 - 1))) =
        (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 := rfl
  rw [h1]
  simp only [map_mul, map_inv, BraidGroup.mk_of]

/-- The word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` represents the braid `σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹`. -/
theorem mk_figureEightWord :
    BraidGroup.mk 3 (FreeGroup.mk [(0, true), (1, false), (0, true), (1, false)]) =
      BraidGroup.σ 0 * (BraidGroup.σ 1)⁻¹ * BraidGroup.σ 0 * (BraidGroup.σ 1)⁻¹ := by
  have h1 : (FreeGroup.mk [((0 : Fin (3 - 1)), true), (1, false), (0, true), (1, false)] :
      FreeGroup (Fin (3 - 1))) =
        FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ := rfl
  rw [h1]
  simp only [map_mul, map_inv, BraidGroup.mk_of]

/-- **The figure-eight knot is a closure of `σ₀⁻¹ σ₁ σ₀⁻¹ σ₁`**, the braid
`(σ 0)⁻¹ * σ 1 * (σ 0)⁻¹ * σ 1` on three strands. -/
theorem isClosure_figureEight_inv :
    IsClosure ((BraidGroup.σ 0)⁻¹ * BraidGroup.σ 1 * (BraidGroup.σ 0)⁻¹ * BraidGroup.σ 1 :
      BraidGroup 3) Knot.figureEight := by
  rw [← mk_figureEightWord_inv]
  exact isClosure_mk_figureEightWord_inv

/-- **The figure-eight knot is a closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`**, the braid
`σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹` on three strands: the knot is isotopic to its mirror image, and
the mirror image of a closed braid is the closed braid of the word with every letter inverted. -/
theorem isClosure_figureEight :
    IsClosure (BraidGroup.σ 0 * (BraidGroup.σ 1)⁻¹ * BraidGroup.σ 0 * (BraidGroup.σ 1)⁻¹ :
      BraidGroup 3) Knot.figureEight := by
  obtain ⟨w', L', hw, hL', hiso⟩ := isClosure_mk_figureEightWord_inv
  obtain ⟨L'', hL'', hiso'⟩ := hL'.exists_isotopic_of_mk_eq hw
  rw [← mk_figureEightWord]
  exact ⟨_, L''.mirror, rfl, hL''.mirror,
    ((hiso'.symm.trans hiso).map _ _ _ _).trans Knot.figureEight_isotopic_mirror.symm⟩

end ClosedBraid

end Braid
