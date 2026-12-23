/-
Fibre Gaussian integrals of exponentials of quadratic functionals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Wick
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Fibre integrals of exponentials

Let `S` be a quadratic functional and `e` vectors with `S (eᵣ, eₛ) = i/ħ q r s`.  Then the
restriction of `eˢ` to parameters times the lines of the `eᵣ` is the weight `exp (i Q / ħ)` times
`exp` of a functional with no term of second order in the lines, so Wick's rule gives its average.

## Main results

* `BVBFV.lineQuadratic_mem`: the quadratic form on the lines is a formal functional.
* `BVBFV.even_of_inv_apply_ne_zero`: the inverse matrix keeps parity.
* `BVBFV.exists_cofactor_exp`: the cofactor of the weight, and its average.
-/

noncomputable section

namespace BVBFV

variable {m : ℕ} {deg : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}

/-- The inverse of a matrix which keeps parity keeps parity. -/
theorem even_of_inv_apply_ne_zero (hdet : q.det ≠ 0)
    (hq : ∀ r s, q r s ≠ 0 → Even (deg r + deg s)) {r s : Fin m} (h : q⁻¹ r s ≠ 0) :
    Even (deg r + deg s) := by
  set σ : Fin m → ℝ := fun r => if Even (deg r) then 1 else -1
  have hσ : ∀ r, σ r * σ r = 1 := fun r => by simp only [σ]; split_ifs <;> norm_num
  have hσq : ∀ r s, σ r * q r s * σ s = q r s := fun r s => by
    by_cases h0 : q r s = 0
    · simp [h0]
    · have := Int.even_add.1 (hq r s h0)
      simp only [σ, this]
      split_ifs <;> ring
  have hinv : q * (Matrix.diagonal σ * q⁻¹ * Matrix.diagonal σ) = 1 := by
    have hD : Matrix.diagonal σ * q * Matrix.diagonal σ = q := by
      ext r s
      simp [Matrix.mul_apply, Matrix.diagonal, hσq]
    calc q * (Matrix.diagonal σ * q⁻¹ * Matrix.diagonal σ)
        = (Matrix.diagonal σ * q * Matrix.diagonal σ) *
            (Matrix.diagonal σ * q⁻¹ * Matrix.diagonal σ) := by rw [hD]
      _ = Matrix.diagonal σ * (q * (Matrix.diagonal σ * Matrix.diagonal σ) * q⁻¹) *
            Matrix.diagonal σ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        simp [Matrix.diagonal_mul_diagonal, hσ, Matrix.mul_nonsing_inv _ hdet.isUnit]
  have hrs : σ r * q⁻¹ r s * σ s = q⁻¹ r s := by
    have h1 := congrFun (congrFun (Matrix.inv_eq_right_inv hinv) r) s
    simpa [Matrix.mul_apply, Matrix.diagonal] using h1.symm
  by_contra hodd
  rw [Int.even_add] at hodd
  have : σ r * σ s = -1 := by
    simp only [σ]
    split_ifs <;> first | tauto | norm_num
  exact h (by linear_combination (-1 / 2 : ℝ) * hrs + q⁻¹ r s / 2 * this)

variable {W : GradedSpace.{0}}

/-- The quadratic form on the lines vanishes on lists of other lengths than two. -/
theorem lineQuadratic_of_length_ne (c : ℂ) (l : List (W.prod (lineSpace deg)).Point)
    (hl : l.length ≠ 2) : lineQuadratic deg q c W l = 0 := by
  match l with
  | [] | [_] | _ :: _ :: _ :: _ => simp [lineQuadratic]
  | [_, _] => simp at hl

/-- **The quadratic form on the lines is a formal functional** when its matrix is graded
symmetric. -/
theorem lineQuadratic_mem
    (hq : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r) (c : ℂ) :
    lineQuadratic deg q c W ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i a v => ?_, fun pre post x y => ?_⟩
  · by_cases hl : pre.length + (post.length + 1) = 2
    · match pre, post with
      | [], [⟨Sum.inl _, _⟩] => rcases i with i | i <;> simp [lineQuadratic]
      | [⟨Sum.inl _, _⟩], [] => rcases i with i | i <;> simp [lineQuadratic]
      | [], [⟨Sum.inr s, y⟩] =>
        rcases i with i | i
        · simp [lineQuadratic]
        · show c * (((show ℝ from v) + (show ℝ from v')) * (show ℝ from y) * q i s : ℝ) =
            c * ((show ℝ from v) * (show ℝ from y) * q i s : ℝ) +
              c * ((show ℝ from v') * (show ℝ from y) * q i s : ℝ)
          exact (by intros; push_cast; ring :
            ∀ u u' w z : ℝ, c * ((u + u') * w * z : ℝ) = c * (u * w * z : ℝ) + c * (u' * w * z : ℝ))
            _ _ _ _
      | [⟨Sum.inr r, x⟩], [] =>
        rcases i with i | i
        · simp [lineQuadratic]
        · show c * ((show ℝ from x) * ((show ℝ from v) + (show ℝ from v')) * q r i : ℝ) =
            c * ((show ℝ from x) * (show ℝ from v) * q r i : ℝ) +
              c * ((show ℝ from x) * (show ℝ from v') * q r i : ℝ)
          exact (by intros; push_cast; ring :
            ∀ w u u' z : ℝ, c * (w * (u + u') * z : ℝ) = c * (w * u * z : ℝ) + c * (w * u' * z : ℝ))
            _ _ _ _
      | [], [] | [], _ :: _ :: _ | _ :: _ :: _, _ | [_], _ :: _ =>
        simp only [List.length_cons, List.length_nil] at hl; omega
    · simp [lineQuadratic_of_length_ne, hl]
  · by_cases hl : pre.length + (post.length + 1) = 2
    · match pre, post with
      | [], [⟨Sum.inl _, _⟩] => rcases i with i | i <;> simp [lineQuadratic]
      | [⟨Sum.inl _, _⟩], [] => rcases i with i | i <;> simp [lineQuadratic]
      | [], [⟨Sum.inr s, y⟩] =>
        rcases i with i | i
        · simp [lineQuadratic]
        · show c * ((a * (show ℝ from v)) * (show ℝ from y) * q i s : ℝ) =
            (a : ℂ) * (c * ((show ℝ from v) * (show ℝ from y) * q i s : ℝ))
          exact (by intros; push_cast; ring :
            ∀ u w z : ℝ, c * ((a * u) * w * z : ℝ) = (a : ℂ) * (c * (u * w * z : ℝ))) _ _ _
      | [⟨Sum.inr r, x⟩], [] =>
        rcases i with i | i
        · simp [lineQuadratic]
        · show c * ((show ℝ from x) * (a * (show ℝ from v)) * q r i : ℝ) =
            (a : ℂ) * (c * ((show ℝ from x) * (show ℝ from v) * q r i : ℝ))
          exact (by intros; push_cast; ring :
            ∀ w u z : ℝ, c * (w * (a * u) * z : ℝ) = (a : ℂ) * (c * (w * u * z : ℝ))) _ _ _
      | [], [] | [], _ :: _ :: _ | _ :: _ :: _, _ | [_], _ :: _ =>
        simp only [List.length_cons, List.length_nil] at hl; omega
    · simp [lineQuadratic_of_length_ne, hl]
  · by_cases hl : pre.length + (post.length + 2) = 2
    · obtain ⟨rfl, rfl⟩ : pre = [] ∧ post = [] :=
        ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
      obtain ⟨i | r, u⟩ := x <;> obtain ⟨j | s, v⟩ := y
      · simp [lineQuadratic]
      · simp [lineQuadratic]
      · simp [lineQuadratic]
      · show c * ((show ℝ from u) * (show ℝ from v) * q r s : ℝ) =
          (((deg r * deg s).negOnePow : ℤˣ) : ℤ) *
            (c * ((show ℝ from v) * (show ℝ from u) * q s r : ℝ))
        rw [hq r s, koszulSign]
        exact (by intros; push_cast; ring : ∀ (n : ℤ) (u v z : ℝ),
          c * (u * v * ((n : ℝ) * z) : ℝ) = (n : ℂ) * (c * (v * u * z : ℝ))) _ _ _ _
    · simp [lineQuadratic_of_length_ne, hl]

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}

/-- The inclusion of the fibre sends the unit of a line to its vector. -/
theorem fibreInclusion_apply_linePoint (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (e : Fin m → Σ g, V g)
    (r : Fin m) :
    (fibreInclusion (B := B) Φ e).apply
        (linePoint (fun r => (e r).1) ((GradedSpace.ofDegrees V₀).prod B) r) =
      [leftPoint B (e r).2] := by
  simp only [GradedMap.apply, fibreInclusion, linePoint, List.map_cons, List.map_nil]
  exact congrArg (fun v => [leftPoint B v]) (one_smul ℝ (e r).2)

omit [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)] in
/-- Choices of images keep lengths. -/
theorem length_of_mem_choices {W W' : GradedSpace.{0}} (L : GradedMap W' W 0) :
    ∀ (l : List W'.Point) {k : List W.Point}, k ∈ L.choices l → k.length = l.length
  | [], k, hk => by simp_all [GradedMap.choices]
  | x :: l, k, hk => by
    simp only [GradedMap.choices, List.mem_flatMap, List.mem_map] at hk
    obtain ⟨y, -, r, hr, rfl⟩ := hk
    simp [length_of_mem_choices L l hr]

/-- A substitution of a functional supported on lists of length two is so supported. -/
theorem comap_of_length_ne {W W' : GradedSpace.{0}} (L : GradedMap W' W 0)
    {S : List W.Point → ℂ} (hS : ∀ l, l.length ≠ 2 → S l = 0) (l : List W'.Point)
    (hl : l.length ≠ 2) : comap L S l = 0 :=
  List.sum_eq_zero fun z hz => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
    exact hS k (by rwa [length_of_mem_choices L l hk])

/-- **The fibre integral of an exponential**: the cofactor of the weight in `c eˢ` and its
average. -/
theorem exists_cofactor_exp (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (e : Fin m → Σ g, V g) (ħ : ℝ)
    {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
    (hS : S ∈ formalFunctionals _ ℂ) (hev : ∀ b, twist b S = S)
    (h2 : ∀ l, l.length ≠ 2 → S l = 0)
    (hSe : ∀ r s, S [leftPoint B (e r).2, leftPoint B (e s).2] = Complex.I / ħ * (q r s : ℂ))
    (hdet : q.det ≠ 0) (hpar : ∀ r s, q r s ≠ 0 → Even ((e r).1 + (e s).1))
    (hsym : ∀ r s, q r s = koszulSign ℝ (e r).1 (e s).1 * q s r) (c : ℂ) :
    ∃ g ∈ formalFunctionals (((GradedSpace.ofDegrees V₀).prod B).prod
        (lineSpace fun r => (e r).1)) ℂ,
      comap (fibreInclusion Φ e) (c • exp S) =
        mul (exp (lineQuadratic (fun r => (e r).1) q (Complex.I / ħ) _)) g ∧
      (∀ l, Summable (wickTerm (fun r => (e r).1) q ħ _ g l)) ∧
      gaussianExpectation (fun r => (e r).1) q ħ _ g =
        c • exp fun l : List ((GradedSpace.ofDegrees V₀).prod B).Point =>
          let f := comap (fibreInclusion Φ e) S -
            lineQuadratic (fun r => (e r).1) q (Complex.I / ħ) _
          (f + (Complex.I * ħ / 2) • sourceSquare q f) (l.map (parameterPoint _ _)) := by
  set h := lineQuadratic (fun r => (e r).1) q (Complex.I / ħ)
    ((GradedSpace.ofDegrees V₀).prod B)
  have hh := twist_lineQuadratic (W := (GradedSpace.ofDegrees V₀).prod B) hpar (Complex.I / ħ)
  have hF : ∀ b, twist b (comap (fibreInclusion Φ e) S) = comap (fibreInclusion Φ e) S :=
    fun b => by rw [← comap_twist, hev]
  set f := comap (fibreInclusion Φ e) S - h with hfdef
  have hf : ∀ b, twist b f = f := fun b => by
    rw [hfdef, sub_eq_add_neg, twist_add, hF, ← neg_one_smul ℂ h, twist_smul, hh]
  have hflen : ∀ l, l.length ≠ 2 → f l = 0 := fun l hl => by
    rw [hfdef, Pi.sub_apply, comap_of_length_ne _ h2 l hl,
      show h l = 0 from lineQuadratic_of_length_ne _ l hl, sub_zero]
  have hline : ∀ r s, insertion (linePoint _ _ s) (insertion (linePoint _ _ r) f) = 0 := by
    intro r s
    funext l
    rcases l with _ | ⟨x, l⟩
    · show f [linePoint _ _ r, linePoint _ _ s] = 0
      rw [hfdef, Pi.sub_apply, comap_cons, fibreInclusion_apply_linePoint]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, comap_cons,
        fibreInclusion_apply_linePoint, comap_nil]
      show S [leftPoint B (e r).2, leftPoint B (e s).2] -
        Complex.I / ħ * (((1 : ℝ) * 1 * q r s : ℝ) : ℂ) = 0
      rw [hSe]
      simp
    · exact hflen _ (by simp)
  have hsrc : ∀ r, f [linePoint _ _ r] = 0 := fun r => hflen _ (by simp)
  have hinv : ∀ r s, q⁻¹ r s ≠ 0 → Even ((e r).1 + (e s).1) := fun r s =>
    even_of_inv_apply_ne_zero hdet hpar
  refine ⟨c • exp f, Submodule.smul_mem _ _ (exp_mem (Submodule.sub_mem _ (comap_mem _ hS)
    (lineQuadratic_mem hsym _))), ?_, fun l => ?_, ?_⟩
  · rw [comap_smul, comap_exp _ hev, mul_smul', ← exp_add hh hf, hfdef, add_sub_cancel]
  · refine summable_of_hasFiniteSupport ((finite_contraction_exp hf hline hsrc hinv
      (l.map fun x => ⟨Sum.inl x.1, x.2⟩)).subset fun k hk h0 => hk ?_)
    simp only [wickTerm, iterate_contraction_smul, Pi.smul_apply, h0, smul_zero, mul_zero]
  · rw [gaussianExpectation_smul, gaussianExpectation_exp hf hline hsrc hinv]

end BVBFV
