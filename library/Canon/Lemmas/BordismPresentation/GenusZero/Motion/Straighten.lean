/-
A smooth motion of the plane made a translation on small discs about given points.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.HeldDiscs
import Canon.Lemmas.BraidGroup.LoopDegree
import Canon.Lemmas.Surface.HalfTwistModel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Straightening a motion at its moving points

A motion of the plane which is smooth with its inverse is preceded by maps with support near
given points, so that near each of them it first is affine, then a rotation, then a translation.
The turns removed at the end are powers of full twists.

## Main results

* `BordismPresentation.GenusZero.exists_translating_family`: the straightening.
-/

open Set Metric Function unitInterval Homeomorph Surface
open scoped Topology ComplexConjugate

noncomputable section

namespace BordismPresentation.GenusZero

/-- The complex linear part of a real linear map of the plane. -/
def linPart (A : ℂ →L[ℝ] ℂ) : ℂ := (A 1 - Complex.I * A Complex.I) / 2

/-- The conjugate linear part of a real linear map of the plane. -/
def conjPart (A : ℂ →L[ℝ] ℂ) : ℂ := (A 1 + Complex.I * A Complex.I) / 2

/-- A real linear map of the plane is the sum of its two parts. -/
theorem apply_eq_linPart_add (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w = linPart A * w + conjPart A * conj w := by
  have h : w = w.re • (1 : ℂ) + w.im • Complex.I := by simp [Complex.re_add_im]
  have hc : conj w = w.re - w.im * Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  rw [hc]
  conv_rhs => arg 1; rw [← Complex.re_add_im w]
  simp only [linPart, conjPart, Complex.real_smul]
  linear_combination (w.im : ℂ) * (A Complex.I) * Complex.I_mul_I

/-- The parts of an injective map have different lengths. -/
theorem norm_linPart_ne {A : ℂ →L[ℝ] ℂ} (hA : Injective A) :
    ‖linPart A‖ ≠ ‖conjPart A‖ := by
  intro h
  have key : ∃ w : ℂ, w ≠ 0 ∧ A w = 0 := by
    by_cases ha : linPart A = 0
    · have hb : conjPart A = 0 := by simpa [ha] using h.symm
      exact ⟨1, one_ne_zero, by rw [apply_eq_linPart_add, ha, hb]; simp⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-conjPart A / linPart A) (n := 2) two_pos
    have hz1 : ‖z‖ = 1 := by
      have := congrArg norm hz
      rw [norm_pow, norm_div, norm_neg, ← h, div_self (norm_ne_zero_iff.2 ha)] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 this
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz1]; exact one_ne_zero)
    refine ⟨z, hz0, ?_⟩
    have hc : conj z = z⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz1]
      simp
    rw [apply_eq_linPart_add, hc]
    have : linPart A * z ^ 2 = -conjPart A := by rw [hz]; field_simp
    field_simp
    linear_combination this
  obtain ⟨w, hw, hAw⟩ := key
  exact hw (hA (hAw.trans (map_zero A).symm))

/-- The inverse of `w ↦ a w + c conj w` for real `a`. -/
theorem symmetric_apply_inverse (a : ℝ) (c w : ℂ) (h : ((a ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0) :
    (a : ℂ) * (a / ((a ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) * w + -c / ((a ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) * conj w) +
      c * conj (a / ((a ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) * w + -c / ((a ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) * conj w) =
      w := by
  simp only [map_add, map_mul, map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_conj]
  have hd : ((a ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) = (a : ℂ) * a - c * conj c := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [sq]
  generalize ((a ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) = d at h hd
  field_simp
  rw [hd]
  ring

/-- A loop of invertible real linear maps at the identity is joined, loop by loop, to one of
rotations: the change is a family which is the identity at both ends. -/
theorem exists_rotation_correction {A A' : I → ℂ →L[ℝ] ℂ} (hA : Continuous A)
    (hinv : ∀ t w, A' t (A t w) = w) (h0 : A 0 = 1) (h1 : A 1 = 1) :
    ∃ (u : I → ℂ) (L L' : I → I → ℂ →L[ℝ] ℂ), Continuous u ∧ (∀ t, ‖u t‖ = 1) ∧
      u 0 = 1 ∧ u 1 = 1 ∧ Continuous (fun q : I × I => L q.1 q.2) ∧
      Continuous (fun q : I × I => L' q.1 q.2) ∧ (∀ t v w, L t v (L' t v w) = w) ∧
      (∀ t, L t 0 = 1) ∧ (∀ v, L 0 v = 1) ∧ (∀ v, L 1 v = 1) ∧
      ∀ t w, A t (L t 1 w) = u t * w := by
  set α : I → ℂ := fun t => linPart (A t)
  set β : I → ℂ := fun t => conjPart (A t)
  have hα : Continuous α := by simp only [α, linPart]; fun_prop
  have hβ : Continuous β := by simp only [β, conjPart]; fun_prop
  have hα01 : ∀ t, A t = 1 → α t = 1 ∧ β t = 0 := fun t ht => by
    simp [α, β, linPart, conjPart, ht]
  -- the complex linear part stays the longer one
  have hlt : ∀ t, ‖β t‖ < ‖α t‖ := by
    intro t
    by_contra hle
    obtain ⟨s, hs⟩ : (0 : ℝ) ∈ range fun t => ‖α t‖ - ‖β t‖ :=
      mem_range_of_exists_le_of_exists_ge (hα.norm.sub hβ.norm)
        ⟨t, sub_nonpos.2 (not_lt.1 hle)⟩ ⟨0, by simp [hα01 0 h0]⟩
    exact norm_linPart_ne (LeftInverse.injective (hinv s)) (sub_eq_zero.1 hs)
  have hα0 : ∀ t, α t ≠ 0 := fun t => norm_pos_iff.1 ((norm_nonneg _).trans_lt (hlt t))
  set u : I → ℂ := fun t => α t / ‖α t‖
  have hu : Continuous u := hα.div (Complex.continuous_ofReal.comp hα.norm) fun t => by
    simpa using hα0 t
  have hu1 : ∀ t, ‖u t‖ = 1 := fun t => by simp [u, hα0 t]
  set b : I → ℂ := fun t => β t * conj (u t)
  have hb : Continuous b := hβ.mul (Complex.continuous_conj.comp hu)
  have hAP : ∀ t w, A t w = u t * ((‖α t‖ : ℂ) * w + b t * conj w) := fun t w => by
    have h1 : u t * (‖α t‖ : ℂ) = α t := by
      simp only [u]
      exact div_mul_cancel₀ _ (by simpa using hα0 t)
    have h2 : u t * conj (u t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu1]
      simp
    rw [apply_eq_linPart_add]
    linear_combination (-w) * h1 + (-(β t) * conj w) * h2
  -- the path from the identity to the symmetric factor, and its inverse
  set a : I × I → ℝ := fun q => (1 - q.2) + q.2 * ‖α q.1‖
  set c : I × I → ℂ := fun q => (q.2 : ℝ) * b q.1
  have hac : ∀ q, ‖c q‖ < a q := by
    intro q
    have hbn : ‖b q.1‖ = ‖β q.1‖ := by simp [b, hu1]
    simp only [a, c, norm_mul, Complex.norm_real, Real.norm_of_nonneg q.2.2.1, hbn]
    rcases eq_or_lt_of_le q.2.2.1 with h | h
    · simp [← h]
    · nlinarith [hlt q.1, q.2.2.2]
  let mk : ℂ → ℂ → ℂ →L[ℝ] ℂ := fun x y =>
    x • ContinuousLinearMap.id ℝ ℂ + y • Complex.conjCLE.toContinuousLinearMap
  have hmk : ∀ x y w, mk x y w = x * w + y * conj w := fun x y w => by
    simp [mk]
  set den : I × I → ℂ := fun q => ((a q ^ 2 - ‖c q‖ ^ 2 : ℝ) : ℂ)
  have hden : ∀ q, den q ≠ 0 := fun q => by
    have : ‖c q‖ ^ 2 < a q ^ 2 := by nlinarith [hac q, norm_nonneg (c q)]
    exact Complex.ofReal_ne_zero.2 (sub_pos.2 this).ne'
  have haC : Continuous a := by simp only [a]; fun_prop
  have hcC : Continuous c := by simp only [c]; fun_prop
  have hdenC : Continuous den := by simp only [den]; fun_prop
  have hmkC : ∀ {f g : I × I → ℂ}, Continuous f → Continuous g →
      Continuous fun q => mk (f q) (g q) := fun hf hg =>
    (hf.smul continuous_const).add (hg.smul continuous_const)
  have hLid : ∀ t v, a (t, v) = 1 → c (t, v) = 0 →
      mk ((a (t, v) : ℂ) / den (t, v)) (-c (t, v) / den (t, v)) = 1 := fun t v h h' => by
    ext w
    simp [hmk, den, h, h']
  refine ⟨u, fun t v => mk ((a (t, v) : ℂ) / den (t, v)) (-c (t, v) / den (t, v)),
    fun t v => mk (a (t, v)) (c (t, v)), hu, hu1, ?_, ?_, ?_, ?_, fun t v w => ?_, fun t => ?_,
    fun v => ?_, fun v => ?_, fun t w => ?_⟩
  · simp [u, hα01 0 h0]
  · simp [u, hα01 1 h1]
  · exact hmkC ((Complex.continuous_ofReal.comp haC).div hdenC hden) (hcC.neg.div hdenC hden)
  · exact hmkC (Complex.continuous_ofReal.comp haC) hcC
  · rw [hmk, hmk, map_add, map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    have hd : den (t, v) = (a (t, v) : ℂ) * a (t, v) - c (t, v) * conj (c (t, v)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [den, sq]
    field_simp [hden (t, v)]
    rw [hd]
    ring
  · exact hLid t 0 (by simp [a]) (by simp [c])
  · exact hLid 0 v (by simp [a, hα01 0 h0]) (by simp [c, b, hα01 0 h0])
  · exact hLid 1 v (by simp [a, hα01 1 h1]) (by simp [c, b, hα01 1 h1])
  · rw [hAP, show ((‖α t‖ : ℝ) : ℂ) = (a (t, 1) : ℂ) by simp [a],
      show b t = c (t, 1) by simp [c], hmk]
    exact congrArg (u t * ·) (symmetric_apply_inverse (a (t, 1)) (c (t, 1)) w (hden (t, 1)))

variable {ι : Type*} [Fintype ι] {p : ι → ℂ} {R r : ℝ}

/-- A homeomorphism fixed off a disc carries it into itself. -/
theorem apply_mem_ball_of_fixed {Φ : ℂ ≃ₜ ℂ} {a : ℂ} {δ : ℝ}
    (h : ∀ x, δ ≤ ‖x - a‖ → Φ x = x) {x : ℂ} (hx : ‖x - a‖ < δ) : ‖Φ x - a‖ < δ := by
  by_contra hge
  rw [Φ.injective (h (Φ x) (le_of_not_gt hge))] at hge
  exact hge hx

/-- One straightening in small discs about all the points: the motion preceded by maps supported
there. -/
theorem exists_precomp_family {δ : ℝ} (hδr : δ ≤ r)
    (hdisj : Pairwise fun i j => Disjoint (closedBall (p i) r) (closedBall (p j) r))
    (hin : ∀ i, closedBall (p i) r ⊆ ball 0 R) (Φ : ι → I → ℂ ≃ₜ ℂ)
    (hc : ∀ i, Continuous fun q : I × ℂ => Φ i q.1 q.2)
    (hfix : ∀ i t x, δ ≤ ‖x - p i‖ → Φ i t x = x) :
    ∃ Ψ : I → ℂ ≃ₜ ℂ, Continuous (fun q : I × ℂ => Ψ q.1 q.2) ∧
      (∀ t, Ψ t ∈ fixing (ball (0 : ℂ) R)ᶜ) ∧
      (∀ i t, ∀ x ∈ closedBall (p i) r, Ψ t x = Φ i t x) ∧
      (∀ t x, (∀ i, x ∉ closedBall (p i) r) → Ψ t x = x) ∧
      ∀ t, (∀ i, Φ i t = 1) → Ψ t = 1 := by
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := exists_disjoint_family (T := I) (fun _ => p) r
    (fun _ i j hij => (hdisj hij).mono ball_subset_closedBall ball_subset_closedBall) Φ hc
    fun i t x hx => hfix i t x (hδr.trans (by simpa [dist_eq_norm] using hx))
  refine ⟨Ψ, h1, fun t x hx => h3 t x fun i h => hx (hin i (ball_subset_closedBall h)),
    fun i t x hx => ?_, fun t x hx => h3 t x fun i h => hx i (ball_subset_closedBall h), h4⟩
  by_cases hxb : x ∈ ball (p i) r
  · exact h2 i t x hxb
  rw [hfix i t x (hδr.trans (by simpa [dist_eq_norm] using hxb))]
  refine h3 t x fun j hj => ?_
  rcases eq_or_ne j i with rfl | hji
  · exact hxb hj
  · exact (hdisj hji).le_bot ⟨ball_subset_closedBall hj, hx⟩

/-- A motion which is continuously differentiable with its inverse becomes affine near the
points, by a change which is trivial where it already is a translation there. -/
theorem exists_affine_family (hr : 0 < r)
    (hdisj : Pairwise fun i j => Disjoint (closedBall (p i) r) (closedBall (p j) r))
    (hin : ∀ i, closedBall (p i) r ⊆ ball 0 R) {F : I → ℂ ≃ₜ ℂ} {G G' : ℝ × ℂ → ℂ}
    (hG : ContDiff ℝ 1 G) (hG' : ContDiff ℝ 1 G') (hGF : ∀ (t : I) z, G (t, z) = F t z)
    (hG'F : ∀ (t : I) z, G' (t, z) = (F t).symm z) :
    ∃ (δ : ℝ) (A A' : ι → I → ℂ →L[ℝ] ℂ) (Φ : I → ℂ ≃ₜ ℂ), 0 < δ ∧ δ ≤ r ∧
      (∀ i, Continuous (A i)) ∧ (∀ i t w, A' i t (A i t w) = w) ∧
      Continuous (fun q : I × ℂ => Φ q.1 q.2) ∧ (∀ t, Φ t ∈ fixing (ball (0 : ℂ) R)ᶜ) ∧
      (∀ i t x, ‖x - p i‖ ≤ δ → F t (Φ t x) = F t (p i) + A i t (x - p i)) ∧
      ∀ t, (∀ i, ∀ z ∈ closedBall (p i) r, F t z = F t (p i) + (z - p i)) →
        Φ t = 1 ∧ ∀ i, A i t = 1 := by
  set A : ι → ℝ → ℂ →L[ℝ] ℂ := fun i t =>
    (fderiv ℝ G (t, p i)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  set B : ι → ℝ → ℂ →L[ℝ] ℂ := fun i t =>
    (fderiv ℝ G' (t, G (t, p i))).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  have hAc : ∀ i, Continuous (A i) := fun i =>
    ((hG.continuous_fderiv one_ne_zero).comp
      (by fun_prop : Continuous fun t : ℝ => (t, p i))).clm_comp continuous_const
  have hsec : ∀ (t : ℝ) (y : ℂ), HasFDerivAt (fun z => (t, z))
      (ContinuousLinearMap.inr ℝ ℝ ℂ) y := fun t y => by
    exact ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)).congr_fderiv (by ext <;> simp)
  have hslice : ∀ (t : I) z, HasFDerivAt (F t)
      ((fderiv ℝ G ((t : ℝ), z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) z := fun t z =>
    ((hG.differentiable one_ne_zero _).hasFDerivAt.comp z (hsec t z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (hGF t y).symm)
  have hslice' : ∀ (t : I) z, HasFDerivAt (F t).symm
      ((fderiv ℝ G' ((t : ℝ), z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) z := fun t z =>
    ((hG'.differentiable one_ne_zero _).hasFDerivAt.comp z (hsec t z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (hG'F t y).symm)
  have hBA : ∀ i (t : I), (B i t).comp (A i t) = 1 := fun i t => by
    have h := (hslice' t (F t (p i))).comp (p i) (hslice t (p i))
    rw [← hGF t (p i)] at h
    have h' : HasFDerivAt (fun z : ℂ => z) ((B i t).comp (A i t)) (p i) :=
      h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ((F t).symm_apply_apply y).symm)
    exact h'.unique (hasFDerivAt_id _)
  have hinv : ∀ i (t : I) w, B i t (A i t w) = w := fun i t w => by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L w) (hBA i t)
  -- the change, and its derivative
  set Γ : ι → ℝ × ℂ → ℂ := fun i q => G' (q.1, G (q.1, p i) + A i q.1 (q.2 - p i)) - q.2
  set D : ι → ℝ × ℂ → ℂ →L[ℝ] ℂ := fun i q =>
    ((fderiv ℝ G' (q.1, G (q.1, p i) + A i q.1 (q.2 - p i))).comp
      (ContinuousLinearMap.inr ℝ ℝ ℂ)).comp (A i q.1) - 1
  have hΓc : ∀ i, Continuous (Γ i) := fun i => by
    have := hAc i; have := hG.continuous; have := hG'.continuous
    simp only [Γ]; fun_prop
  have hDc : ∀ i, Continuous (D i) := fun i => by
    have h1 : Continuous fun q : ℝ × ℂ => (q.1, G (q.1, p i) + A i q.1 (q.2 - p i)) := by
      have := hAc i; have := hG.continuous; fun_prop
    exact ((((hG'.continuous_fderiv one_ne_zero).comp h1).clm_comp continuous_const).clm_comp
      ((hAc i).comp continuous_fst)).sub continuous_const
  have hΓd : ∀ i t x, HasFDerivAt (fun y => Γ i (t, y)) (D i (t, x)) x := fun i t x => by
    have h1 : HasFDerivAt (fun y => (t, G (t, p i) + A i t (y - p i)))
        ((ContinuousLinearMap.inr ℝ ℝ ℂ).comp (A i t)) x :=
      (hsec t _).comp x ((((A i t).hasFDerivAt).comp x
        ((hasFDerivAt_id x).sub_const (p i))).const_add (G (t, p i)) |>.congr_fderiv (by ext; simp))
    exact ((hG'.differentiable one_ne_zero _).hasFDerivAt.comp x h1).sub (hasFDerivAt_id x)
  have hD0 : ∀ i (t : I), D i (t, p i) = 0 := fun i t => by
    simp only [D, sub_self, map_zero, add_zero]
    exact sub_eq_zero.2 (hBA i t)
  have hΓ0 : ∀ i (t : I), Γ i (t, p i) = 0 := fun i t => by
    simp [Γ, hG'F, hGF]
  have hnear : ∀ i, ∃ δ > 0, ∀ t : I, ∀ x ∈ ball (p i) δ, ‖D i (t, x)‖ < 1 / 4 := by
    intro i
    obtain ⟨V, W, -, hW, hV, hpW, hVW⟩ := generalized_tube_lemma
      (s := range ((↑) : I → ℝ)) (isCompact_range continuous_subtype_val)
      (t := ({p i} : Set ℂ)) isCompact_singleton
      (isOpen_lt (hDc i).norm continuous_const : IsOpen {q | ‖D i q‖ < 1 / 4})
      (by rintro ⟨s, x⟩ ⟨⟨t, rfl⟩, rfl : x = p i⟩; simp [hD0])
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW (p i) (hpW rfl)
    exact ⟨δ, hδ, fun t x hx => hVW ⟨hV ⟨t, rfl⟩, hball hx⟩⟩
  choose δi hδi hball using hnear
  obtain ⟨δ, hδ, hδr, hδD⟩ : ∃ δ > 0, 2 * δ ≤ r ∧ ∀ i, 2 * δ < δi i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨r / 2, by positivity, by linarith, fun i => isEmptyElim i⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min δi
    refine ⟨min (r / 2) (δi i₀ / 3), by have := hδi i₀; positivity,
      by linarith [min_le_left (r / 2) (δi i₀ / 3)], fun i => ?_⟩
    linarith [min_le_right (r / 2) (δi i₀ / 3), hi₀ i, hδi i₀]
  have hL : ∀ i (t : I), ∀ x ∈ closedBall (p i) (2 * δ), ∀ y ∈ closedBall (p i) (2 * δ),
      ‖Γ i (t, x) - Γ i (t, y)‖ ≤ 1 / 4 * ‖x - y‖ := fun i t x hx y hy =>
    (convex_closedBall (p i) (2 * δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hΓd i t z).hasFDerivWithinAt)
      (fun z hz => (hball i t z (closedBall_subset_ball (hδD i) hz)).le) hy hx
  have hfam : ∀ i, ∃ Φ : I → ℂ ≃ₜ ℂ, Continuous (fun q : I × ℂ => Φ q.1 q.2) ∧
      (∀ t x, ‖x - p i‖ ≤ δ → Φ t x = x + Γ i (t, x)) ∧
      (∀ t x, 2 * δ ≤ ‖x - p i‖ → Φ t x = x) ∧
      ∀ t : I, (∀ x ∈ closedBall (p i) (2 * δ), Γ i (t, x) = 0) → Φ t = 1 := fun i =>
    exists_cutOff_family (T := I) (a := fun _ => p i) continuous_const hδ
      (r := fun t x => Γ i (t, x)) ((hΓc i).comp (by fun_prop)) (K := 1 / 4) (M := 1 / 4 * (2 * δ))
      (by norm_num) (by field_simp; norm_num) (fun t => hL i t)
      fun t x hx => by
        have h := hL i t x hx (p i) (mem_closedBall_self (by linarith))
        rw [hΓ0, sub_zero] at h
        exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) (by norm_num))
  choose Φi hc hin' hout hone using hfam
  obtain ⟨Φ, hΦc, hΦR, hΦ, -, hΦ1⟩ := exists_precomp_family hδr hdisj hin Φi hc hout
  refine ⟨δ, fun i t => A i t, fun i t => B i t, Φ, hδ, by linarith,
    fun i => (hAc i).comp continuous_subtype_val, hinv, hΦc, hΦR, fun i t x hx => ?_,
    fun t ht => ?_⟩
  · rw [hΦ i t x (mem_closedBall_iff_norm.2 (by linarith)), hin' i t x hx]
    simp [Γ, hG'F, hGF]
  · have hA1 : ∀ i, A i t = 1 := fun i => by
      refine (hslice t (p i)).unique ?_
      refine ((hasFDerivAt_id (p i)).const_add (F t (p i) - p i)).congr_of_eventuallyEq ?_
      filter_upwards [closedBall_mem_nhds (p i) hr] with z hz
      rw [ht i z hz]
      simp only [id]
      ring
    refine ⟨hΦ1 t fun i => hone i t fun x hx => ?_, hA1⟩
    simp only [Γ, hA1, one_apply_eq_self, hGF, hG'F]
    rw [← ht i x (closedBall_subset_closedBall hδr hx), (F t).symm_apply_apply, sub_self]

/-- **Straightening.**  A motion from the identity, continuously differentiable with its inverse
and ending with a map which fixes discs about the points, is changed into a motion which
translates small discs about them; the old end is the new one after full twists at the points. -/
theorem exists_translating_family (hr : 0 < r)
    (hdisj : Pairwise fun i j => Disjoint (closedBall (p i) r) (closedBall (p j) r))
    (hin : ∀ i, closedBall (p i) r ⊆ ball 0 R) {F : I → ℂ ≃ₜ ℂ} {G G' : ℝ × ℂ → ℂ}
    (hG : ContDiff ℝ 1 G) (hG' : ContDiff ℝ 1 G') (hGF : ∀ (t : I) z, G (t, z) = F t z)
    (hG'F : ∀ (t : I) z, G' (t, z) = (F t).symm z) (hF0 : F 0 = 1)
    (hFR : ∀ t, F t ∈ fixing (ball (0 : ℂ) R)ᶜ) (hF1 : ∀ i, ∀ z ∈ closedBall (p i) r, F 1 z = z) :
    ∃ (δ : ℝ) (F' : I → ℂ ≃ₜ ℂ) (k : ι → ℤ) (T : ℂ ≃ₜ ℂ), 0 < δ ∧ 2 * δ ≤ r ∧
      Continuous (fun q : I × ℂ => F' q.1 q.2) ∧ F' 0 = 1 ∧
      (∀ t, F' t ∈ fixing (ball (0 : ℂ) R)ᶜ) ∧
      (∀ t i, ∀ z ∈ closedBall (p i) δ, F' t z = F' t (p i) + (z - p i)) ∧
      (∀ i, ∀ z ∈ closedBall (p i) r,
        T z = Planar.turn (p i) (2 * Real.pi * k i) δ (2 * δ) z) ∧
      (∀ z, (∀ i, z ∉ closedBall (p i) r) → T z = z) ∧ F 1 = F' 1 * T := by
  have hFc : Continuous fun q : I × ℂ => F q.1 q.2 := by
    simp_rw [← hGF]; exact hG.continuous.comp (by fun_prop)
  obtain ⟨δ₁, A, A', Φ₁, hδ₁, hδ₁r, hAc, hinv, hΦ₁c, hΦ₁R, haff, hone⟩ :=
    exists_affine_family hr hdisj hin hG hG' hGF hG'F
  obtain ⟨hΦ₁0, hA0⟩ := hone 0 fun i z _ => by simp [hF0]
  obtain ⟨hΦ₁1, hA1⟩ := hone 1 fun i z hz => by
    rw [hF1 i z hz, hF1 i _ (mem_closedBall_self hr.le)]; ring
  choose u L L' huc hu1 hu0 hu1' hLc hL'c hLinv hL0 hLt0 hLt1 hLA using fun i =>
    exists_rotation_correction (hAc i) (hinv i) (hA0 i) (hA1 i)
  choose ε hε hεδ Φi₂ hΦi₂c hΦi₂ hΦi₂o hΦi₂1 using fun i =>
    exists_linear_family (hLc i) (hL'c i) (hLinv i) (hL0 i) (p i) hδ₁
  obtain ⟨Φ₂, hΦ₂c, hΦ₂R, hΦ₂, -, hΦ₂1⟩ :=
    exists_precomp_family hδ₁r hdisj hin Φi₂ hΦi₂c hΦi₂o
  -- angles of the rotations
  have hlift : ∀ i, ∃ θ : I → ℝ, Continuous θ ∧ θ 0 = 0 ∧
      ∀ t, Complex.exp (θ t * Complex.I) = u i t := by
    intro i
    obtain ⟨l, hl⟩ := BraidGroup.exists_lift_of_continuous
      ⟨fun t => ⟨u i t, norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)⟩,
        (huc i).subtype_mk _⟩
    have him : ∀ t, Complex.exp ((l t).im * Complex.I) = u i t := fun t => by
      have h : Complex.exp (l t) = u i t := hl t
      have hre : (l t).re = 0 := by
        have := congrArg norm h
        rwa [Complex.norm_exp, hu1, Real.exp_eq_one_iff] at this
      rw [← h]
      conv_rhs => rw [← Complex.re_add_im (l t), hre, Complex.ofReal_zero, zero_add]
    refine ⟨fun t => (l t).im - (l 0).im, (Complex.continuous_im.comp l.continuous).sub
      continuous_const, sub_self _, fun t => ?_⟩
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, him, him, hu0, div_one]
  choose θ hθc hθ0 hθ using hlift
  have hk : ∀ i, ∃ k : ℤ, θ i 1 = 2 * Real.pi * k := fun i => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 ((hθ i 1).trans (hu1' i))
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
  choose k hk using hk
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, ∀ i, δ ≤ ε i ∧ 2 * δ ≤ δ₁ := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε
    exact ⟨ε i₀ / 2, by have := hε i₀; positivity, fun i => ⟨by linarith [hi₀ i, hε i₀],
      by linarith [hεδ i₀]⟩⟩
  obtain ⟨δ', hδ', hδ'r, hδ'δ⟩ : ∃ δ' > 0, 2 * δ' ≤ r ∧ δ' ≤ δ :=
    ⟨min δ (r / 2), by positivity, by linarith [min_le_right δ (r / 2)], min_le_left _ _⟩
  have hturn : ∀ i (t : I) x, 2 * δ' ≤ ‖x - p i‖ →
      Planar.turnHomeo (p i) (-θ i t) δ' (2 * δ') x = x := fun i t x hx =>
    Planar.turn_of_ge (by linarith) hx
  obtain ⟨Φ₃, hΦ₃c, hΦ₃R, hΦ₃, hΦ₃o, hΦ₃1⟩ := exists_precomp_family hδ'r hdisj hin
    (fun i t => Planar.turnHomeo (p i) (-θ i t) δ' (2 * δ')) (fun i => by
      show Continuous fun q : I × ℂ => Planar.turn (p i) (-θ i q.1) δ' (2 * δ') q.2
      have := hθc i; have := Planar.continuous_profile δ' (2 * δ')
      unfold Planar.turn; fun_prop) hturn
  have h0 : ∀ i, Planar.turnHomeo (p i) (-θ i 0) δ' (2 * δ') = 1 := fun i =>
    Homeomorph.ext fun x => by simp [Planar.turnHomeo, Planar.turn, hθ0]
  have hmaps : ∀ i t x, ‖x - p i‖ ≤ δ' → ‖Φ₂ t x - p i‖ ≤ δ₁ := fun i t x hx => by
    have hxδ : ‖x - p i‖ < δ₁ := by linarith [(hδε i).2]
    rw [hΦ₂ i t x (mem_closedBall_iff_norm.2 (by linarith))]
    exact (apply_mem_ball_of_fixed (hΦi₂o i t) hxδ).le
  refine ⟨δ', fun t => F t * Φ₁ t * Φ₂ t * Φ₃ t, k, (Φ₃ 1)⁻¹, hδ', hδ'r,
    hFc.comp (continuous_fst.prodMk (hΦ₁c.comp (continuous_fst.prodMk
      (hΦ₂c.comp (continuous_fst.prodMk hΦ₃c))))),
    ?_, fun t => mul_mem (mul_mem (mul_mem (hFR t) (hΦ₁R t)) (hΦ₂R t)) (hΦ₃R t),
    fun t i z hz => ?_, fun i z hz => ?_, fun z hz => ?_, ?_⟩
  · simp [hF0, hΦ₁0, hΦ₂1 0 fun i => hΦi₂1 i 0 (hLt0 i), hΦ₃1 0 h0]
  · -- the new motion near the point `p i`
    have key : ∀ w, ‖w - p i‖ ≤ δ' →
        F t (Φ₁ t (Φ₂ t (Φ₃ t w))) = F t (p i) + (w - p i) := by
      intro w hw
      have e3 : Φ₃ t w = p i + Complex.exp ((-θ i t : ℝ) * Complex.I) * (w - p i) := by
        rw [hΦ₃ i t w (mem_closedBall_iff_norm.2 (by linarith))]
        show Planar.turn (p i) (-θ i t) δ' (2 * δ') w = _
        rw [Planar.turn_of_le (by linarith) hw]
        ring
      have hn : ‖Φ₃ t w - p i‖ ≤ δ' := by
        rw [e3, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hw
      rw [haff i t _ (hmaps i t _ hn), hΦ₂ i t _ (mem_closedBall_iff_norm.2 (by linarith)),
        hΦi₂ i t _ (hn.trans (hδ'δ.trans (hδε i).1)), add_sub_cancel_left, hLA, e3,
        add_sub_cancel_left, ← hθ, ← mul_assoc, ← Complex.exp_add]
      simp
    show F t (Φ₁ t (Φ₂ t (Φ₃ t z))) = F t (Φ₁ t (Φ₂ t (Φ₃ t (p i)))) + (z - p i)
    rw [key z (mem_closedBall_iff_norm.1 hz), key (p i) (by simpa using hδ'.le), sub_self, add_zero]
  · show (Φ₃ 1).symm z = _
    rw [Homeomorph.symm_apply_eq, hΦ₃ i 1 _ ?_]
    · show z = Planar.turn (p i) (-θ i 1) δ' (2 * δ') _
      rw [← hk i, Planar.turn_neg]
    · rw [mem_closedBall_iff_norm, Planar.norm_turn_sub]
      exact mem_closedBall_iff_norm.1 hz
  · show (Φ₃ 1).symm z = z
    rw [Homeomorph.symm_apply_eq, hΦ₃o 1 z hz]
  · simp [hΦ₁1, hΦ₂1 1 fun i => hΦi₂1 i 1 (hLt1 i), mul_assoc]

end BordismPresentation.GenusZero
