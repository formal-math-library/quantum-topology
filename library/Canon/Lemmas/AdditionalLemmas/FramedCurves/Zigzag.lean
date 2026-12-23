import Canon.Lemmas.AdditionalLemmas.FramedCurves.Profile
import Canon.Lemmas.AdditionalLemmas.FramedCurves.Strand

/-!
# The zigzag

Three intervals cut the graph of the profile between its turning points, and below and above all of
it. Read over the lowest and the highest interval only, the graph can be straightened while it stays
a bordism.

## Main definitions and results

* `AdditionalLemmas.FramedCurves.cuts`: the three intervals.
* `AdditionalLemmas.FramedCurves.IsProfile`: functions whose graph is cut transversally by them, such as
  the profile and its mirror image.
* `AdditionalLemmas.FramedCurves.middle`: a function that agrees with the profile on the left and with
  its mirror image on the right.
* `AdditionalLemmas.FramedCurves.isCut_straightening`: the family of curves that straightens the profile.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat Set
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.FramedCurves

/-! ### The intervals -/

/-- The left ends of the three intervals. -/
def leftEnd : Fin 3 → ℝ := ![-60, -1 / 2, 50]

/-- The right ends of the three intervals. -/
def rightEnd : Fin 3 → ℝ := ![-50, 1 / 2, 60]

/-- The intervals `[-60, -50]`, `[-1/2, 1/2]` and `[50, 60]`. -/
def cuts (l : ℕ) : IntSimplex 2 l where
  a j _ := leftEnd j
  b j _ := rightEnd j
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := by fin_cases j <;> norm_num [leftEnd, rightEnd]
  a_mono i j hij _ := by
    fin_cases i <;> fin_cases j <;> norm_num [leftEnd] <;> exact absurd hij (by decide)
  b_mono i j hij _ := by
    fin_cases i <;> fin_cases j <;> norm_num [rightEnd] <;> exact absurd hij (by decide)

/-- A function whose graph is cut transversally by the three intervals. -/
structure IsProfile (φ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  bounded : ∀ x, |φ x| ≤ 60 → |x| ≤ 89
  deriv_ne_zero : ∀ x j, leftEnd j ≤ φ x → φ x ≤ rightEnd j → deriv φ x ≠ 0

/-- The part of a zigzag over an open set of places with ends away from the box. -/
theorem IsProfile.isCut {φ : ℝ → ℝ} (hφ : IsProfile φ) {k : ℕ} (g : Fin (k + 1) →o Fin 3)
    {V : Set ℝ} (hV : IsOpen V) (hc : ∀ x ∈ closure V, leftEnd (g 0) < φ x →
      φ x < rightEnd (g (Fin.last k)) → x ∈ V) :
    IsCut ((cuts 0).reindex g) (fun q => φ q.1) V where
  contDiff := hφ.contDiff.comp contDiff_fst
  isOpen := hV
  bounded := ⟨89, fun x _ s hs => hφ.bounded x <| by
    have h1 := (cuts 0).a_mono 0 (g 0) (Fin.zero_le _) s
    have h2 := (cuts 0).b_mono (g (Fin.last k)) 2 (Fin.le_last _) s
    exact abs_le.2 ⟨h1.trans (hs 0).1.le, (hs 0).2.le.trans h2⟩⟩
  mem_of_mem_closure x hx s hs := hc x hx (hs 0).1 (hs 0).2
  deriv_ne_zero j x _ _ h1 h2 := hφ.deriv_ne_zero x (g j) h1 h2

theorem isProfile_profile : IsProfile profile where
  contDiff := contDiff_profile
  bounded x hx := (abs_le_of_abs_profile_add_le (θ := 0) le_rfl (C := 60)
    (by simpa using hx)).trans_eq (by norm_num)
  deriv_ne_zero x j h1 h2 h0 := by
    rw [(hasDerivAt_profile x).deriv] at h0
    have h3 := abs_le.1 (abs_profile_add_le (x := x) (θ := 0) le_rfl zero_le_one (by simp [h0]))
    rw [mul_zero, zero_mul, add_zero] at h3
    fin_cases j
    · norm_num [rightEnd] at h2
      linarith
    · norm_num [leftEnd, rightEnd] at h1 h2
      rcases le_total x (-2) with hx | hx
      · linarith [le_profile_of_slope_nonpos hx h0.le]
      · rw [profileSlope_of_ge hx] at h0
        rw [profile_of_ge hx] at h1
        nlinarith
    · norm_num [leftEnd] at h1
      linarith

/-- The mirror image of a zigzag. -/
theorem IsProfile.comp_neg {φ : ℝ → ℝ} (hφ : IsProfile φ) : IsProfile fun x => φ (-x) where
  contDiff := hφ.contDiff.comp contDiff_neg
  bounded x hx := (abs_neg x).symm.trans_le (hφ.bounded _ hx)
  deriv_ne_zero x j h1 h2 := by
    rw [deriv_comp_neg]
    exact neg_ne_zero.2 (hφ.deriv_ne_zero _ j h1 h2)

/-- A function that agrees with the profile to the left of `2` and with its mirror image to the
right of `-2`. -/
def middle (x : ℝ) : ℝ := profile x + profile (-x) - (x ^ 2 - 1)

theorem middle_of_le {x : ℝ} (h : x ≤ 2) : middle x = profile x := by
  rw [middle, profile_of_ge (x := -x) (by linarith)]
  ring

theorem middle_of_ge {x : ℝ} (h : -2 ≤ x) : middle x = profile (-x) := by
  rw [middle, profile_of_ge h]
  ring

theorem middle_eventuallyEq_of_lt {x : ℝ} (h : x < 2) : middle =ᶠ[𝓝 x] profile :=
  Filter.eventually_of_mem (Iio_mem_nhds h) fun _ hy => middle_of_le (le_of_lt hy)

theorem middle_eventuallyEq_of_gt {x : ℝ} (h : -2 < x) : middle =ᶠ[𝓝 x] fun y => profile (-y) :=
  Filter.eventually_of_mem (Ioi_mem_nhds h) fun _ hy => middle_of_ge (le_of_lt hy)

theorem isProfile_middle : IsProfile middle where
  contDiff := (contDiff_profile.add (contDiff_profile.comp contDiff_neg)).sub (by fun_prop)
  bounded x hx := by
    rcases lt_or_ge x 2 with h | h
    · exact isProfile_profile.bounded x (middle_of_le h.le ▸ hx)
    · exact isProfile_profile.comp_neg.bounded x (middle_of_ge (by linarith : -2 ≤ x) ▸ hx)
  deriv_ne_zero x j h1 h2 := by
    rcases lt_or_ge x 2 with h | h
    · rw [(middle_eventuallyEq_of_lt h).deriv_eq]
      rw [middle_of_le h.le] at h1 h2
      exact isProfile_profile.deriv_ne_zero x j h1 h2
    · rw [(middle_eventuallyEq_of_gt (by linarith : -2 < x)).deriv_eq]
      rw [middle_of_ge (by linarith)] at h1 h2
      exact isProfile_profile.comp_neg.deriv_ne_zero x j h1 h2

/-! ### Straightening -/

/-- Selects the first and the last interval. -/
def outer : Fin 2 →o Fin 3 := ⟨![0, 2], by decide⟩

/-- The profile with its two turning points removed. -/
def straight (x : ℝ) : ℝ := profile x + 7 * x

theorem hasDerivAt_straight (x : ℝ) : HasDerivAt straight (profileSlope x + 7) x :=
  ((hasDerivAt_profile x).fun_add ((hasDerivAt_id x).const_mul _)).congr_deriv (by ring)

theorem isProfile_straight : IsProfile straight where
  contDiff := contDiff_profile.add (by fun_prop)
  bounded x hx := (abs_le_of_abs_profile_add_le (θ := 1) zero_le_one (C := 60)
    (by simpa [straight] using hx)).trans_eq (by norm_num)
  deriv_ne_zero x _ _ _ := (hasDerivAt_straight x).deriv ▸ (profileSlope_add_pos x).ne'

/-- While the profile is straightened, its graph is cut transversally by the first and the last
interval. -/
theorem isCut_straightening : IsCut ((cuts 1).reindex outer)
    (fun q => profile q.1 + 7 * Real.smoothTransition (q.2 1) * q.1) univ where
  contDiff := by
    have h1 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have h2 := contDiff_profile
    fun_prop
  isOpen := isOpen_univ
  bounded := ⟨89, fun x _ s hs => (abs_le_of_abs_profile_add_le (Real.smoothTransition.nonneg _)
    (abs_le.2 ⟨(hs 0).1.le, (hs 0).2.le⟩)).trans_eq (by norm_num)⟩
  mem_of_mem_closure _ _ _ _ := trivial
  deriv_ne_zero j x _ s h1 h2 h0 := by
    have h3 : HasDerivAt (fun y => profile y + 7 * Real.smoothTransition (s.1 1) * y)
        (profileSlope x + 7 * Real.smoothTransition (s.1 1)) x :=
      ((hasDerivAt_profile x).fun_add ((hasDerivAt_id x).const_mul _)).congr_deriv (by ring)
    have h4 := abs_le.1 (abs_profile_add_le (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _) (h3.deriv.symm.trans h0).le)
    fin_cases j
    · exact absurd (h4.1.trans h2) (not_le.2 (show (-50 : ℝ) < -40 by norm_num))
    · exact absurd (h1.trans h4.2) (not_le.2 (show (40 : ℝ) < 50 by norm_num))

/-- The mirror images of a family of curves. -/
theorem IsCut.comp_neg {k l : ℕ} {I : IntSimplex k l} {h : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    (hc : IsCut I h univ) : IsCut I (fun q => h (-q.1, q.2)) univ where
  contDiff := hc.contDiff.comp (by fun_prop)
  isOpen := isOpen_univ
  bounded := hc.bounded.imp fun _ hR x _ s hs => (abs_neg x).symm.trans_le (hR (-x) trivial s hs)
  mem_of_mem_closure _ _ _ _ := trivial
  deriv_ne_zero j x _ s h1 h2 := by
    rw [deriv_comp_neg (fun y => h (y, s.1))]
    exact neg_ne_zero.2 (hc.deriv_ne_zero j (-x) trivial s h1 h2)

end AdditionalLemmas.FramedCurves
