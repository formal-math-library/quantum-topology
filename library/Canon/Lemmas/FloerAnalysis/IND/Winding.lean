/-
Winding numbers of glued functions and of functions of two points of the unit disc.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.FloerAnalysis.IND.Trivialisation
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique

/-!
# Windings along the boundary of the disc

Complements to the winding along the unit circle: products, multiplication by a
function without zeros on the disc, uniqueness for functions glued from the same local
functions, and the splitting of the winding of the diagonal of a function of two points: when
`G z z'` has no zero for `z`, `z'` on one of the two closed arcs of the circle, the winding of
`z ↦ G (z, z)` is the winding of `z ↦ G (z, -i)` plus that of `z ↦ G (i, z)`, as each square of
an arc by itself is contractible.

## Main results

* `FloerAnalysis.Index.hasWinding_congr_unit`: units on the disc do not change the winding.
* `FloerAnalysis.Index.hasWinding_iff_of_glued`: the winding of glued functions.
* `FloerAnalysis.Index.hasWinding_diag`: the winding of the diagonal of a function of two points.
-/

noncomputable section

namespace FloerAnalysis

namespace Index

open Set Filter Metric Complex HeegaardFloer.ModelDisk
open scoped Real Topology

/-- The winding of a finite product. -/
theorem hasWinding_prod {ι : Type*} (t : Finset ι) {g : ι → ℂ → ℂ} {n : ι → ℤ}
    (hg : ∀ i ∈ t, HasWinding (g i) (n i)) :
    HasWinding (fun z => ∏ i ∈ t, g i z) (∑ i ∈ t, n i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasWinding_const one_ne_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hg a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))).congr
        fun z _ => (Finset.prod_insert (f := fun i => g i z) ha).symm

/-- Multiplication by a continuous function without zeros on the closed disc does not change the
winding. -/
theorem hasWinding_congr_unit {F F' u : ℂ → ℂ} {n : ℤ} (hF : HasWinding F n)
    (hu : ContinuousOn u (closedBall 0 1)) (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → F' z = u z * F z) : HasWinding F' n := by
  have := ((hasWinding_zero_of_forall_ne_zero hu hu0).mul hF).congr fun z hz => (h z hz).symm
  rwa [zero_add] at this

/-- Two functions glued from the same local functions by trivialisations of one cocycle have the
same winding. -/
theorem hasWinding_iff_of_glued {ι : Type*} {U : ι → Set ℂ} {g : ι → ι → ℂ → ℂ}
    {f : ι → ℂ → ℂ} (hg : IsCocycle (closedBall (0 : ℂ) 1) U g) {F F' : ℂ → ℂ}
    {s s' : ι → ℂ → ℂ}
    (hs : ∀ i, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ U i →
      ContinuousWithinAt (s i) (closedBall 0 1) a ∧ s i a ≠ 0)
    (hsg : ∀ i j, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ U i → a ∈ U j → s i a = s j a * g i j a)
    (hs' : ∀ i, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ U i →
      ContinuousWithinAt (s' i) (closedBall 0 1) a ∧ s' i a ≠ 0)
    (hsg' : ∀ i j, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ U i → a ∈ U j → s' i a = s' j a * g i j a)
    (hF : ∀ i, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ U i → F a = s i a * f i a)
    (hF' : ∀ i, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ U i → F' a = s' i a * f i a) {n : ℤ} :
    HasWinding F n ↔ HasWinding F' n := by
  have : Nonempty ι := ⟨(hg.exists_mem 0 (by simp)).choose⟩
  choose! i₀ hi₀ using hg.exists_mem
  have hq : ∀ i, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ U i →
      s' (i₀ a) a / s (i₀ a) a = s' i a / s i a := fun i a ha hai => by
    rw [hsg i (i₀ a) a ha hai (hi₀ a ha), hsg' i (i₀ a) a ha hai (hi₀ a ha),
      mul_div_mul_right _ _ (hg.ne_zero _ _ a ha hai (hi₀ a ha))]
  set u : ℂ → ℂ := fun a => s' (i₀ a) a / s (i₀ a) a with hu
  have hu0 : ∀ a ∈ closedBall (0 : ℂ) 1, u a ≠ 0 := fun a ha =>
    div_ne_zero (hs' _ a ha (hi₀ a ha)).2 (hs _ a ha (hi₀ a ha)).2
  have huc : ContinuousOn u (closedBall 0 1) := fun a ha => by
    refine ((hs' _ a ha (hi₀ a ha)).1.div (hs _ a ha (hi₀ a ha)).1
      (hs _ a ha (hi₀ a ha)).2).congr_of_eventuallyEq ?_ rfl
    filter_upwards [eventually_mem_nhdsWithin, hg.mem_nhdsWithin _ a ha (hi₀ a ha)] with b hbK hb
    exact hq _ b hbK hb
  have hrel : ∀ z : ℂ, ‖z‖ = 1 → F' z = u z * F z := fun z hz => by
    have hzK : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rw [hF _ z hzK (hi₀ z hzK), hF' _ z hzK (hi₀ z hzK), hu]
    have := (hs _ z hzK (hi₀ z hzK)).2
    field_simp
  refine ⟨fun h => hasWinding_congr_unit h huc hu0 hrel, fun h => ?_⟩
  exact hasWinding_congr_unit h (huc.inv₀ hu0) (fun a ha => inv_ne_zero (hu0 a ha))
    fun z hz => by
      have := hu0 z (mem_closedBall_zero_iff.2 hz.le)
      rw [hrel z hz, Pi.inv_apply, inv_mul_cancel_left₀ this]

/-- On a square of an arc by itself a function of two points without zeros has a continuous
argument. -/
theorem exists_argument_square {G : ℂ × ℂ → ℂ} {a b : ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G (Complex.exp (p.1 * I), Complex.exp (p.2 * I)))
      (Icc a b ×ˢ Icc a b))
    (h0 : ∀ p ∈ Icc a b ×ˢ Icc a b, G (Complex.exp ((p.1 : ℝ) * I), Complex.exp ((p.2 : ℝ) * I)) ≠ 0) :
    ∃ θ : ℝ × ℝ → ℝ, ContinuousOn θ (Icc a b ×ˢ Icc a b) ∧ ∀ p ∈ Icc a b ×ˢ Icc a b,
      Complex.exp (θ p * I) = G (Complex.exp (p.1 * I), Complex.exp (p.2 * I)) /
        ‖G (Complex.exp (p.1 * I), Complex.exp (p.2 * I))‖ := by
  obtain ⟨φ, hφ, he⟩ := ContinuousLog.hasLogOn_of_isCompact_convex
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc a b).prod (convex_Icc a b)) hG h0
  refine ⟨fun p => (φ p).im, Complex.continuous_im.comp_continuousOn hφ, fun p hp => ?_⟩
  have h : G (Complex.exp (p.1 * I), Complex.exp (p.2 * I)) = Complex.exp (φ p) := he p hp
  rw [h, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
  congr 1
  apply Complex.ext <;> simp

/-- **The winding of a diagonal.**  If `G` is continuous and without zeros at the pairs of points
of either closed arc, the winding of `z ↦ G (z, z)` is the sum of those of `z ↦ G (z, -i)` and
`z ↦ G (i, z)`. -/
theorem hasWinding_diag {G : ℂ × ℂ → ℂ}
    (hG : ContinuousOn G (closedBall 0 1 ×ˢ closedBall 0 1))
    (hα : ∀ z z' : ℂ, ‖z‖ = 1 → ‖z'‖ = 1 → 0 ≤ z.re → 0 ≤ z'.re → G (z, z') ≠ 0)
    (hβ : ∀ z z' : ℂ, ‖z‖ = 1 → ‖z'‖ = 1 → z.re ≤ 0 → z'.re ≤ 0 → G (z, z') ≠ 0) {n m : ℤ}
    (h₁ : HasWinding (fun z => G (z, -I)) n) (h₂ : HasWinding (fun z => G (I, z)) m) :
    HasWinding (fun z => G (z, z)) (n + m) := by
  have hex : ∀ t : ℝ, Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hGc : ∀ s : Set (ℝ × ℝ), ContinuousOn
      (fun p : ℝ × ℝ => G (Complex.exp (p.1 * I), Complex.exp (p.2 * I))) s := fun s =>
    hG.comp (by fun_prop) fun p _ => ⟨hex p.1, hex p.2⟩
  have hre : ∀ t : ℝ, (Complex.exp (t * I)).re = Real.cos t := Complex.exp_ofReal_mul_I_re
  have hn1 := Complex.norm_exp_ofReal_mul_I
  obtain ⟨θa, hθac, hθa⟩ := exists_argument_square (a := -(π / 2)) (b := π / 2) (hGc _)
    fun p hp => hα _ _ (hn1 _) (hn1 _) (by rw [hre]; exact Real.cos_nonneg_of_mem_Icc hp.1)
      (by rw [hre]; exact Real.cos_nonneg_of_mem_Icc hp.2)
  obtain ⟨θb, hθbc, hθb⟩ := exists_argument_square (a := π / 2) (b := 3 * π / 2) (hGc _)
    fun p hp => hβ _ _ (hn1 _) (hn1 _)
      (by rw [hre]; exact Real.cos_nonpos_of_pi_div_two_le_of_le hp.1.1 (by linarith [hp.1.2]))
      (by rw [hre]; exact Real.cos_nonpos_of_pi_div_two_le_of_le hp.2.1 (by linarith [hp.2.2]))
  have la : (-(π / 2) : ℝ) ∈ Icc (-(π / 2)) (π / 2) :=
    left_mem_Icc.2 neg_pi_div_two_le_pi_div_two
  have ra : π / 2 ∈ Icc (-(π / 2)) (π / 2) := right_mem_Icc.2 neg_pi_div_two_le_pi_div_two
  have lb : π / 2 ∈ Icc (π / 2) (3 * π / 2) := left_mem_Icc.2 pi_div_two_le_three_pi_div_two
  have rb : 3 * π / 2 ∈ Icc (π / 2) (3 * π / 2) :=
    right_mem_Icc.2 pi_div_two_le_three_pi_div_two
  obtain ⟨ϑ₁, ϑ₂, c₁, c₂, e₁, e₂, e⟩ := h₁
  obtain ⟨η₁, η₂, d₁, d₂, f₁, f₂, f⟩ := h₂
  have ka := sub_eq_sub_of_exp_eq neg_pi_div_two_le_pi_div_two
    (hθac.comp (f := fun t : ℝ => (t, -(π / 2))) (by fun_prop) fun t ht => ⟨ht, la⟩) c₁
    fun t ht => by
      rw [e₁ t ht, Function.comp_apply, hθa (t, _) ⟨ht, la⟩]
      simp only [HeegaardFloer.ModelDisk.exp_neg_pi_div_two_mul_I]
  have ka' := sub_eq_sub_of_exp_eq neg_pi_div_two_le_pi_div_two
    (hθac.comp (f := fun t : ℝ => (π / 2, t)) (by fun_prop) fun t ht => ⟨ra, ht⟩) d₁
    fun t ht => by
      rw [f₁ t ht, Function.comp_apply, hθa (_, t) ⟨ra, ht⟩]
      simp only [exp_pi_div_two_mul_I']
  have kb := sub_eq_sub_of_exp_eq pi_div_two_le_three_pi_div_two
    (hθbc.comp (f := fun t : ℝ => (t, 3 * π / 2)) (by fun_prop) fun t ht => ⟨ht, rb⟩) c₂
    fun t ht => by
      rw [e₂ t ht, Function.comp_apply, hθb (t, _) ⟨ht, rb⟩]
      simp only [exp_three_pi_div_two_mul_I]
  have kb' := sub_eq_sub_of_exp_eq pi_div_two_le_three_pi_div_two
    (hθbc.comp (f := fun t : ℝ => (π / 2, t)) (by fun_prop) fun t ht => ⟨lb, ht⟩) d₂
    fun t ht => by
      rw [f₂ t ht, Function.comp_apply, hθb (_, t) ⟨lb, ht⟩]
      simp only [exp_pi_div_two_mul_I']
  refine ⟨fun t => θa (t, t), fun t => θb (t, t),
    hθac.comp (by fun_prop) fun t ht => ⟨ht, ht⟩, hθbc.comp (by fun_prop) fun t ht => ⟨ht, ht⟩,
    fun t ht => hθa (t, t) ⟨ht, ht⟩, fun t ht => hθb (t, t) ⟨ht, ht⟩, ?_⟩
  simp only [Function.comp_apply] at ka ka' kb kb'
  push_cast
  linarith

end Index

end FloerAnalysis
