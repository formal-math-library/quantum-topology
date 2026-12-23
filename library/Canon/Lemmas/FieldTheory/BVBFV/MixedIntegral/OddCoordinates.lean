/-
The Berezin integral of a Gaussian weight times a polynomial over the coordinates of odd degree.
-/
import Canon.Lemmas.FieldTheory.BVBFV.MixedIntegral.EvenCoordinates
import Canon.Lemmas.Supplements.BVBFV.BerezinIntegral
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Integrals over odd coordinates

The Berezin integral is the coefficient of the product of the odd coordinates.  For a Gaussian
weight times a polynomial of all coordinates it is, up to a sign, the Gaussian integral times the
value of Wick's rule.  Contractions of even coordinates commute with all others, so the exponential
of the sum of the even and the odd contractions is the product of the exponentials.

## Main results

* `Supplements.MixedIntegral.sum_contractWith_add`: the exponential of a sum of contractions.
* `Supplements.MixedIntegral.exists_sign_odd`: the integral over the odd coordinates.
-/

open BVBFV Finset
open scoped Nat

noncomputable section

namespace Supplements.MixedIntegral

variable {m : ℕ} {deg : Fin m → ℤ} {W : GradedSpace.{0}}

/-! ### Contractions of polynomials -/

section Polynomials

variable (deg W) in
/-- The polynomials of order at most `N`. -/
def polynomials (N : ℕ) : Submodule ℂ (List (W.prod (lineSpace deg)).Point → ℂ) where
  carrier := {g | g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ ∧ ∀ l, N < l.length → g l = 0}
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, fun l hl => by
    rw [Pi.add_apply, hf.2 l hl, hg.2 l hl, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  smul_mem' c g hg := ⟨Submodule.smul_mem _ c hg.1, fun l hl => by
    rw [Pi.smul_apply, hg.2 l hl, smul_zero]⟩

variable {N : ℕ}

/-- The derivative of a polynomial along a line. -/
def derivative (r : Fin m) : Module.End ℂ (polynomials deg W N) where
  toFun g := ⟨insertion (linePoint deg W r) g, insertion_mem g.2.1 _, fun _ hl =>
    g.2.2 _ (Nat.lt_succ_of_lt hl)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The contraction with a matrix. -/
def contractWith (B : Matrix (Fin m) (Fin m) ℂ) : Module.End ℂ (polynomials deg W N) :=
  ∑ r, ∑ s, B r s • (derivative s * derivative r)

/-- The contraction of a polynomial as a sum of second derivatives. -/
theorem coe_contractWith (B : Matrix (Fin m) (Fin m) ℂ) (g : polynomials deg W N) :
    (contractWith B g : List (W.prod (lineSpace deg)).Point → ℂ) =
      ∑ r, ∑ s, B r s • insertion (linePoint deg W s) (insertion (linePoint deg W r) g) := by
  simp only [contractWith, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Submodule.coe_smul, Module.End.mul_apply]
  rfl

/-- The values of the contraction of a polynomial. -/
theorem contractWith_apply (B : Matrix (Fin m) (Fin m) ℂ) (g : polynomials deg W N)
    (l : List (W.prod (lineSpace deg)).Point) :
    (contractWith B g).1 l =
      ∑ r, ∑ s, B r s * g.1 (linePoint deg W r :: linePoint deg W s :: l) := by
  simp only [coe_contractWith, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- Contractions lower the order by two. -/
theorem contractWith_pow_apply_eq_zero (B : Matrix (Fin m) (Fin m) ℂ) (g : polynomials deg W N)
    (k : ℕ) (l : List (W.prod (lineSpace deg)).Point) (hl : N < l.length + 2 * k) :
    ((contractWith B ^ k) g).1 l = 0 := by
  induction k generalizing l with
  | zero => exact g.2.2 l hl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, contractWith_apply]
    exact sum_eq_zero fun r _ => sum_eq_zero fun s _ => mul_eq_zero_of_right _
      (ih _ (by simp only [List.length_cons]; omega))

/-- Contractions of polynomials are nilpotent. -/
theorem contractWith_pow_eq_zero (B : Matrix (Fin m) (Fin m) ℂ) :
    (contractWith B : Module.End ℂ (polynomials deg W N)) ^ (N + 1) = 0 :=
  LinearMap.ext fun g => Subtype.ext (funext fun l =>
    contractWith_pow_apply_eq_zero B g _ l (by omega))

/-- Contractions of coordinates of even degree commute with all. -/
theorem commute_contractWith {B : Matrix (Fin m) (Fin m) ℂ}
    (hB : ∀ r s, B r s ≠ 0 → Even (deg r) ∧ Even (deg s)) (B' : Matrix (Fin m) (Fin m) ℂ) :
    Commute (contractWith B : Module.End ℂ (polynomials deg W N)) (contractWith B') := by
  have h (r s : Fin m) (hr : Even (deg r)) :
      Commute (derivative r : Module.End ℂ (polynomials deg W N)) (derivative s) :=
    LinearMap.ext fun g => Subtype.ext
      (insertion_insertion_of_even g.2.1 (x := linePoint deg W r) hr _).symm
  refine Commute.sum_left _ _ _ fun r _ => Commute.sum_left _ _ _ fun s _ =>
    Commute.sum_right _ _ _ fun t _ => Commute.sum_right _ _ _ fun u _ => ?_
  by_cases hrs : B r s = 0
  · rw [hrs, zero_smul]
    exact Commute.zero_left _
  obtain ⟨hr, hs⟩ := hB r s hrs
  exact ((((h s u hs).mul_right (h s t hs)).mul_left
    ((h r u hr).mul_right (h r t hr))).smul_left _).smul_right _

/-- **The exponential of a sum of contractions.** -/
theorem sum_contractWith_add {B : Matrix (Fin m) (Fin m) ℂ}
    (hB : ∀ r s, B r s ≠ 0 → Even (deg r) ∧ Even (deg s)) (B' : Matrix (Fin m) (Fin m) ℂ) (z : ℂ)
    (g : polynomials deg W N) {K : ℕ} (hK : N < K) :
    ∑ k ∈ range K, (z ^ k / k !) • (contractWith (B + B') ^ k) g =
      ∑ j ∈ range K, (z ^ j / j !) • (contractWith B' ^ j)
        (∑ k ∈ range K, (z ^ k / k !) • (contractWith B ^ k) g) := by
  have hz (B : Matrix (Fin m) (Fin m) ℂ) :
      (z • contractWith B : Module.End ℂ (polynomials deg W N)) ^ K = 0 := by
    rw [smul_pow, pow_eq_zero_of_le hK (contractWith_pow_eq_zero B), smul_zero]
  have h1 (B : Matrix (Fin m) (Fin m) ℂ) (g : polynomials deg W N) :
      IsNilpotent.exp (z • contractWith B : Module.End ℂ (polynomials deg W N)) g =
        ∑ k ∈ range K, (z ^ k / k !) • (contractWith B ^ k) g := by
    rw [IsNilpotent.exp_eq_sum (hz B), LinearMap.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [← Rat.cast_smul_eq_qsmul ℂ, smul_pow, smul_smul, LinearMap.smul_apply, div_eq_inv_mul]
    push_cast
    rfl
  have h2 : (contractWith (B + B') : Module.End ℂ (polynomials deg W N)) =
      contractWith B + contractWith B' := by
    simp only [contractWith, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  rw [← h1, ← h1, ← h1, h2, smul_add, add_comm, IsNilpotent.exp_add_of_commute
    (((commute_contractWith hB B').symm.smul_left z).smul_right z) ⟨K, hz _⟩ ⟨K, hz _⟩]
  rfl

end Polynomials

/-! ### The integral over the odd coordinates -/

section Odd

variable {q : Matrix (Fin m) (Fin m) ℝ}

/-- The inverse of a block of a matrix without other entries in its rows. -/
theorem submatrix_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → Fin m}
    (hf : Function.Injective f) (hq : ∀ i s, q (f i) s ≠ 0 → s ∈ Set.range f) (hdet : q.det ≠ 0) :
    q.submatrix f f * q⁻¹.submatrix f f = 1 := by
  refine Matrix.ext fun i t => ?_
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv q (Ne.isUnit hdet)) (f i)) (f t)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← if_congr hf.eq_iff rfl rfl, ← h]
  exact Fintype.sum_of_injective f hf _ _ (fun s hs => by
    rw [by_contra fun h0 => hs (hq i s h0), zero_mul]) fun _ => rfl

/-- The space without coordinates, for functions of the lines alone. -/
abbrev noParameters : GradedSpace.{0} := lineSpace (Empty.elim : Empty → ℤ)

variable {k : ℕ} {deg' : Fin k → ℤ} {σ : Fin k → Fin m}

variable (deg deg' σ W) in
/-- A point on some of the lines, as one on all lines beside parameters. -/
def lineInclusion : (noParameters.prod (lineSpace deg')).Point → (W.prod (lineSpace deg)).Point
  | ⟨Sum.inr r, t⟩ => ⟨Sum.inr (σ r), t⟩

section Inclusion

variable (hd : ∀ r, deg (σ r) = deg' r)

include hd in
/-- The degree of a point on some of the lines. -/
theorem degree_lineInclusion (x : (noParameters.prod (lineSpace deg')).Point) :
    (W.prod (lineSpace deg)).degree (lineInclusion deg W deg' σ x).1 =
      (noParameters.prod (lineSpace deg')).degree x.1 := by
  obtain ⟨i | r, v⟩ := x
  · exact i.elim
  · exact hd r

include hd in
/-- Restricting a formal function to some of the lines. -/
theorem comp_lineInclusion_mem {g : List (W.prod (lineSpace deg)).Point → ℂ}
    (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ) :
    (fun l => g (l.map (lineInclusion deg W deg' σ))) ∈
      formalFunctions (noParameters.prod (lineSpace deg')) ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · obtain i | r := i
    · exact i.elim
    simp only [List.map_append, List.map_cons]
    exact hg.1 _ _ (Sum.inr (σ r)) v v'
  · obtain i | r := i
    · exact i.elim
    simp only [List.map_append, List.map_cons]
    exact hg.2.1 _ _ (Sum.inr (σ r)) c v
  · simp only [List.map_append, List.map_cons]
    rw [← degree_lineInclusion hd x, ← degree_lineInclusion hd y]
    exact hg.2.2 _ _ _ _

/-- The weight on some of the lines. -/
theorem lineQuadratic_map_lineInclusion (c : ℂ)
    (l : List (noParameters.prod (lineSpace deg')).Point) :
    lineQuadratic deg q c W (l.map (lineInclusion deg W deg' σ)) =
      lineQuadratic deg' (q.submatrix σ σ) c _ l := by
  match l with
  | [] => rfl
  | _ :: _ :: _ :: _ =>
    rw [lineQuadratic_of_length_ne _ _ (by simp), lineQuadratic_of_length_ne _ _ (by simp)]
  | [⟨Sum.inl i, _⟩] => exact i.elim
  | [⟨Sum.inr r, x⟩] => rfl
  | [⟨Sum.inl i, _⟩, _] => exact i.elim
  | [⟨Sum.inr r, x⟩, ⟨Sum.inl i, _⟩] => exact i.elim
  | [⟨Sum.inr r, x⟩, ⟨Sum.inr s, y⟩] => rfl

include hd in
/-- **The weighted integrand on some of the lines.** -/
theorem mul_exp_map_lineInclusion (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s)) (c : ℂ)
    (g : List (W.prod (lineSpace deg)).Point → ℂ)
    (l : List (noParameters.prod (lineSpace deg')).Point) :
    mul (exp (lineQuadratic deg q c W)) g (l.map (lineInclusion deg W deg' σ)) =
      mul (exp (lineQuadratic deg' (q.submatrix σ σ) c _))
        (fun k => g (k.map (lineInclusion deg W deg' σ))) l := by
  rw [mul_comp_map _ (degree_lineInclusion hd)]
  refine congrArg (mul · _ l) (funext fun k => ?_)
  rw [exp_comp_map _ (degree_lineInclusion hd) (twist_lineQuadratic hpar c)]
  simp only [lineQuadratic_map_lineInclusion]

end Inclusion

variable (deg) in
/-- The part of a matrix for the coordinates of odd degree. -/
def oddPart (q : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r s => if Odd (deg r) ∧ Odd (deg s) then q r s else 0

/-- The odd part of a matrix of even degree is of even degree. -/
theorem even_of_oddPart_ne_zero (r s : Fin m) (h : oddPart deg q r s ≠ 0) :
    Even (deg r + deg s) := by
  rw [oddPart, Matrix.of_apply] at h
  split_ifs at h with h1
  · exact h1.1.add_odd h1.2
  · exact absurd rfl h

variable (hσ : ∀ i, Odd (deg (σ i)))

include hσ in
/-- The block of the odd coordinates of the odd part. -/
theorem submatrix_oddPart : (oddPart deg q).submatrix σ σ = q.submatrix σ σ :=
  Matrix.ext fun r s => if_pos ⟨hσ r, hσ s⟩

variable (hinj : Function.Injective σ) (hrange : ∀ r, Odd (deg r) → r ∈ Set.range σ)
  (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s)) (hdet : q.det ≠ 0)

include hσ hinj hrange hpar hdet in
/-- The block of the odd coordinates and its inverse. -/
theorem submatrix_mul_inv_odd : q.submatrix σ σ * q⁻¹.submatrix σ σ = 1 :=
  submatrix_mul_inv hinj (fun i s h => hrange s ((Int.even_add'.1 (hpar _ _ h)).1 (hσ i))) hdet

include hσ hinj hrange hpar hdet in
/-- **Contractions of the odd coordinates.** -/
theorem iterate_contraction_lineInclusion {N : ℕ} (g : polynomials deg W N) (j : ℕ) :
    (contraction (fun r => deg (σ r)) (q.submatrix σ σ) noParameters)^[j]
        (fun k => g.1 (k.map (lineInclusion deg W (fun r => deg (σ r)) σ))) =
      fun k => ((contractWith ((oddPart deg q⁻¹).map Complex.ofReal) ^ j) g).1
        (k.map (lineInclusion deg W (fun r => deg (σ r)) σ)) := by
  have hinv : (q.submatrix σ σ)⁻¹ = q⁻¹.submatrix σ σ :=
    Matrix.inv_eq_right_inv (submatrix_mul_inv_odd hσ hinj hrange hpar hdet)
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    funext k
    rw [Module.End.mul_apply, contractWith_apply, contraction, hinv]
    have hB (r s : Fin m) (h : r ∉ Set.range σ ∨ s ∉ Set.range σ) :
        (oddPart deg q⁻¹).map Complex.ofReal r s = 0 := by
      rw [Matrix.map_apply, oddPart, Matrix.of_apply, if_neg fun h' => ?_, Complex.ofReal_zero]
      exact h.elim (fun h => h (hrange r h'.1)) fun h => h (hrange s h'.2)
    refine Fintype.sum_of_injective σ hinj _ _ (fun r hr => sum_eq_zero fun s _ => by
      rw [hB r s (Or.inl hr), zero_mul]) fun r => ?_
    refine Fintype.sum_of_injective σ hinj _ _ (fun s hs => by
      rw [hB _ s (Or.inr hs), zero_mul]) fun s => ?_
    rw [Matrix.map_apply, oddPart, Matrix.of_apply, if_pos ⟨hσ r, hσ s⟩]
    rfl

include hσ hinj hrange hpar hdet in
/-- **The integral over the odd coordinates**: the coefficient of their product in the weight times
a polynomial is up to a sign the Gaussian integral times the value of Wick's rule. -/
theorem exists_sign_odd (hsymm : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ (N : ℕ) (g : polynomials deg W N) (ħ : ℝ), 0 < ħ → ∀ K, N < K →
      mul (exp (lineQuadratic deg (oddPart deg q) (Complex.I / ħ) W)) g.1
          (List.ofFn fun r => linePoint deg W (σ r)) =
        ε * gaussianIntegral (fun r => deg (σ r)) (q.submatrix σ σ) ħ *
          ∑ j ∈ range K, (Complex.I * ħ / 2) ^ j / j ! *
            ((contractWith ((oddPart deg q⁻¹).map Complex.ofReal) ^ j) g).1 [] := by
  have h1 := submatrix_mul_inv_odd hσ hinj hrange hpar hdet
  have hsign (r s : Fin k) : q.submatrix σ σ r s = -q.submatrix σ σ s r := by
    rw [Matrix.submatrix_apply, hsymm, koszulSign, Int.negOnePow_odd _ ((hσ r).mul (hσ s))]
    simp
  obtain ⟨ε, hε, h⟩ := BerezinIntegral.exists_sign hσ
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (q.submatrix σ σ)
      (Matrix.det_ne_zero_of_right_inverse h1)) hsign
  refine ⟨ε, hε, fun N g ħ hħ K hK => ?_⟩
  obtain ⟨f, hf, hfħ⟩ := h _ (comp_lineInclusion_mem (σ := σ) (fun _ => rfl) g.2.1)
  have h2 := hfħ ħ hħ
  rw [exponential_eq_exp] at h2
  have h3 := mul_exp_map_lineInclusion (W := W) (σ := σ) (fun _ => rfl)
    (even_of_oddPart_ne_zero (q := q)) (Complex.I / ħ) g.1
    (List.ofFn fun r => ⟨Sum.inr r, (1 : ℝ)⟩)
  rw [List.map_ofFn, submatrix_oddPart hσ] at h3
  refine (h3.trans h2).trans (congrArg₂ (· * ·) rfl ?_)
  have h4 (j : ℕ) : f.coeff j = (Complex.I / 2) ^ j / (j ! : ℂ) *
      ((contractWith ((oddPart deg q⁻¹).map Complex.ofReal) ^ j) g).1 [] := by
    rw [← Polynomial.coeff_coe, hf, coeff_expectationValue]
    exact congrArg₂ (· * ·) rfl (congrFun
      (iterate_contraction_lineInclusion hσ hinj hrange hpar hdet g j) [])
  rw [Polynomial.eval_eq_sum_range' (n := max K (f.natDegree + 1)) (by omega)]
  refine Eq.trans ?_ (sum_subset (range_subset_range.2 (le_max_left K
    (f.natDegree + 1))) fun j _ hj => ?_).symm
  · exact sum_congr rfl fun j _ => by rw [h4]; ring
  · rw [mem_range, not_lt] at hj
    rw [contractWith_pow_apply_eq_zero _ _ _ _ (by simp only [List.length_nil]; omega), mul_zero]

end Odd

end Supplements.MixedIntegral
