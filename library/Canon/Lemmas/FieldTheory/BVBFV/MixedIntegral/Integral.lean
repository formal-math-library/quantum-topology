/-
The integral of a Gaussian weight times a polynomial over even and odd coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.MixedIntegral.OddCoordinates

/-!
# Integrals over a graded space

The integral over a graded space is the oscillatory integral over the coordinates of even degree of
the Berezin integral over those of odd degree.  For a Gaussian weight times a polynomial it is, up
to a sign that depends on the weight alone, the Gaussian integral times the value of Wick's rule.

## Main results

* `Supplements.MixedIntegral.exists_sign_integral`: the integral over even and odd coordinates.
-/

open BVBFV Finset Filter MeasureTheory Topology
open scoped Nat Matrix

noncomputable section

namespace Supplements.MixedIntegral

variable {m : ℕ} {deg : Fin m → ℤ} {W : GradedSpace.{0}} {q : Matrix (Fin m) (Fin m) ℝ}

/-- A product at arguments on the first of which the first factor does not depend. -/
theorem mul_append_of_insertion_eq_zero {W : GradedSpace.{0}} {f : List W.Point → ℂ}
    (hf : ∀ b, twist b f = f) (g : List W.Point → ℂ) {k : List W.Point}
    (hk : ∀ y ∈ k, insertion y f = 0) (l : List W.Point) :
    mul f g (k ++ l) = mul f (fun l => g (k ++ l)) l := by
  induction k generalizing g with
  | nil => rfl
  | cons y k ih =>
    rw [List.cons_append, mul_cons, hk y List.mem_cons_self, zero_mul', hf, Pi.zero_apply,
      zero_add, ih _ fun z hz => hk z (List.mem_cons_of_mem _ hz)]
    rfl

/-- The Gaussian integral is the product of those over the even and the odd coordinates. -/
theorem exists_gaussianIntegral_eq {k : ℕ} {σ : Fin k → Fin m} (hσ : ∀ i, Odd (deg (σ i)))
    (hinj : Function.Injective σ) (hrange : ∀ r, Odd (deg r) → r ∈ Set.range σ) {ħ : ℝ} (hħ : 0 < ħ)
    (hq : (q.submatrix (Subtype.val : {r // Even (deg r)} → Fin m) Subtype.val).IsSymm)
    (hdet : (q.submatrix (Subtype.val : {r // Even (deg r)} → Fin m) Subtype.val).det ≠ 0) :
    ∃ G : ℂ, Tendsto (fun δ : ℝ => ∫ x : {r // Even (deg r)} → ℝ,
        Complex.exp (Complex.I / (2 * ħ) * (x ⬝ᵥ q.submatrix Subtype.val Subtype.val *ᵥ x : ℝ) -
          δ * (x ⬝ᵥ x : ℝ))) (𝓝[>] 0) (𝓝 G) ∧
      gaussianIntegral deg q ħ =
        G * gaussianIntegral (fun r => deg (σ r)) (q.submatrix σ σ) ħ := by
  have h := tendsto_integral_exp_quadratic hq hdet hħ
  refine ⟨_, h, ?_⟩
  have : IsEmpty {r // Even (deg (σ r))} := ⟨fun r => Int.not_even_iff_odd.2 (hσ r.1) r.2⟩
  rw [gaussianIntegral, h.limUnder_eq]
  refine congrArg₂ (· * ·) rfl ?_
  set τ : Fin k ≃ {r // Odd (deg r)} := Equiv.ofBijective (fun i => ⟨σ i, hσ i⟩)
    ⟨fun i j h => hinj (congrArg Subtype.val h), fun r => (hrange r.1 r.2).imp fun i h =>
      Subtype.ext h⟩
  set τ' : {i : Fin k // Odd (deg (σ i))} ≃ Fin k := Equiv.subtypeUnivEquiv hσ
  rw [BVBFV.gaussianIntegral_eq hħ (Subsingleton.elim _ _) (by simp), gaussianNormalisation,
    Fintype.card_congr τ', ← Fintype.card_congr τ,
    show (fun r : {i : Fin k // Odd (deg (σ i))} => r.1) = τ' from rfl,
    Matrix.det_submatrix_equiv_self, show q.submatrix σ σ = (q.submatrix
      (fun r : {r // Odd (deg r)} => r.1) fun r => r.1).submatrix τ τ from rfl,
    Matrix.det_submatrix_equiv_self]
  simp [Matrix.signature, Matrix.posInertia, Matrix.negInertia]

/-- A matrix of even degree is the sum of its even and its odd part. -/
theorem evenPart_add_oddPart (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s)) :
    evenPart deg q + oddPart deg q = q := by
  refine Matrix.ext fun r s => ?_
  rw [Matrix.add_apply, evenPart, oddPart, Matrix.of_apply, Matrix.of_apply]
  by_cases h : q r s = 0
  · simp [h]
  have h1 := Int.even_add.1 (hpar r s h)
  simp only [← Int.not_even_iff_odd]
  by_cases h2 : Even (deg r) <;> simp [h2, h1.not.1, h1.1]

/-- The weight is linear in the matrix. -/
theorem lineQuadratic_add (q q' : Matrix (Fin m) (Fin m) ℝ) (c : ℂ) :
    lineQuadratic deg (q + q') c W = lineQuadratic deg q c W + lineQuadratic deg q' c W := by
  funext l
  match l with
  | [] | [⟨Sum.inl _, _⟩] | [⟨Sum.inr _, _⟩] => simp [lineQuadratic]
  | [⟨Sum.inl _, _⟩, _] | [⟨Sum.inr _, _⟩, ⟨Sum.inl _, _⟩] => simp [lineQuadratic]
  | _ :: _ :: _ :: _ => simp [lineQuadratic]
  | [⟨Sum.inr r, x⟩, ⟨Sum.inr s, y⟩] =>
    show c * ((((show ℝ from x) * (show ℝ from y) * (q r s + q' r s) : ℝ)) : ℂ) =
      c * (((show ℝ from x) * (show ℝ from y) * q r s : ℝ) : ℂ) +
        c * (((show ℝ from x) * (show ℝ from y) * q' r s : ℝ) : ℂ)
    rw [mul_add, Complex.ofReal_add, mul_add]

/-- The weight does not depend on the lines without entries in its matrix. -/
theorem insertion_lineQuadratic_eq_zero {r : Fin m} (h : ∀ s, q r s = 0) (c : ℂ) :
    insertion (linePoint deg W r) (lineQuadratic deg q c W) = 0 := by
  funext l
  match l with
  | [] | [⟨Sum.inl _, _⟩] => rfl
  | _ :: _ :: _ => exact lineQuadratic_of_length_ne _ _ (by simp)
  | [⟨Sum.inr s, y⟩] =>
    exact (fun y z hz => by rw [hz, mul_zero, Complex.ofReal_zero, mul_zero] :
      ∀ y z : ℝ, z = 0 → c * ((1 * y * z : ℝ) : ℂ) = 0) _ _ (h s)

/-- The exponential does not depend on the arguments on which the exponent does not depend. -/
theorem insertion_exp_eq_zero {W : GradedSpace.{0}} {f : List W.Point → ℂ}
    (hf : ∀ b, twist b f = f) {y : W.Point} (hy : insertion y f = 0) : insertion y (exp f) = 0 :=
  funext fun l => (exp_cons hf y l).trans (by rw [hy, zero_mul'])

/-- Contractions of even coordinates pass a factor that does not depend on them. -/
theorem iterate_evenContraction_mul {A : Matrix {r // Even (deg r)} {r // Even (deg r)} ℂ}
    {f : List (W.prod (lineSpace deg)).Point → ℂ}
    (hf : ∀ b, twist b f = f) (hf0 : ∀ r, Even (deg r) → insertion (linePoint deg W r) f = 0)
    (g : List (W.prod (lineSpace deg)).Point → ℂ) (k : ℕ) :
    (evenContraction A)^[k] (mul f g) = mul f ((evenContraction A)^[k] g) := by
  have h (r : {r // Even (deg r)}) (g : List (W.prod (lineSpace deg)).Point → ℂ) :
      insertion (linePoint deg W r.1) (mul f g) = mul f (insertion (linePoint deg W r.1) g) :=
    funext fun l => (mul_cons f g _ l).trans (by rw [hf0 _ r.2, zero_mul', hf]; exact zero_add _)
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    simp only [evenContraction, h, mul_finset_sum', BVBFV.mul_smul']

/-- Contractions of even coordinates of a polynomial. -/
theorem iterate_evenContraction_eq (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))
    (hdet : q.det ≠ 0) {N : ℕ} (g : polynomials deg W N) (k : ℕ) :
    (evenContraction ((q.submatrix Subtype.val Subtype.val)⁻¹.map Complex.ofReal))^[k] g.1 =
      ((contractWith ((evenPart deg q⁻¹).map Complex.ofReal) ^ k) g).1 := by
  have hinv : (q.submatrix (Subtype.val : {r // Even (deg r)} → Fin m) Subtype.val)⁻¹ =
      q⁻¹.submatrix Subtype.val Subtype.val :=
    Matrix.inv_eq_right_inv (submatrix_mul_inv Subtype.val_injective (fun i s h =>
      ⟨⟨s, (Int.even_add.1 (hpar _ _ h)).1 i.2⟩, rfl⟩) hdet)
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_apply, hinv, coe_contractWith,
      evenContraction]
    have hB (r s : Fin m) (h : ¬Even (deg r) ∨ ¬Even (deg s)) :
        (evenPart deg q⁻¹).map Complex.ofReal r s = 0 := by
      rw [Matrix.map_apply, evenPart, Matrix.of_apply, if_neg fun h' => ?_, Complex.ofReal_zero]
      exact h.elim (fun h => h h'.1) fun h => h h'.2
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun r hr =>
      sum_eq_zero fun s _ => by
        rw [hB r s (Or.inl fun h => hr ⟨⟨r, h⟩, rfl⟩), zero_smul]) fun r => ?_
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun s hs => by
      rw [hB _ s (Or.inr fun h => hs ⟨⟨s, h⟩, rfl⟩), zero_smul]) fun s => ?_
    rw [Matrix.map_apply, Matrix.map_apply, evenPart, Matrix.of_apply, if_pos ⟨r.2, s.2⟩]
    rfl

/-- All contractions of a polynomial. -/
theorem iterate_contraction_eq {N : ℕ} (g : polynomials deg W N) (k : ℕ) :
    (contraction deg q W)^[k] g.1 = ((contractWith (q⁻¹.map Complex.ofReal) ^ k) g).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_apply, coe_contractWith,
      contraction_eq_sum]
    rfl

/-- **The integral over even and odd coordinates**: for a Gaussian weight times a polynomial take
the coefficient of the product of the odd coordinates, as a function of the even ones.  For `δ → 0`
its damped integrals tend, up to a sign that depends on the weight alone, to the Gaussian integral
times the value of Wick's rule. -/
theorem exists_sign_integral {k : ℕ} {σ : Fin k → Fin m} (hσ : ∀ i, Odd (deg (σ i)))
    (hinj : Function.Injective σ) (hrange : ∀ r, Odd (deg r) → r ∈ Set.range σ)
    (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s)) (hdet : q.det ≠ 0)
    (hsymm : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ (N : ℕ) (g : polynomials deg W N) (ħ : ℝ), 0 < ħ →
      ∃ H : ({r // Even (deg r)} → ℝ) → ℂ,
        (∀ x, HasSum (fun n : ℕ => (n ! : ℂ)⁻¹ * (along fun r => (x r : ℂ))^[n]
          (mul (exp (lineQuadratic deg q (Complex.I / ħ) W)) g.1)
            (List.ofFn fun i => linePoint deg W (σ i))) (H x)) ∧
        Tendsto (fun δ : ℝ => ∫ x : {r // Even (deg r)} → ℝ,
          Complex.exp (-(δ * (x ⬝ᵥ x : ℝ))) * H x) (𝓝[>] 0) (𝓝 (ε * gaussianIntegral deg q ħ *
            ∑ k ∈ range (N + 1), (Complex.I * ħ / 2) ^ k / k ! *
              (contraction deg q W)^[k] g.1 [])) := by
  obtain ⟨ε, hε, hodd⟩ := exists_sign_odd (W := W) hσ hinj hrange hpar hdet hsymm
  refine ⟨ε, hε, fun N g ħ hħ => ?_⟩
  have hqs : (q.submatrix (Subtype.val : {r // Even (deg r)} → Fin m) Subtype.val).IsSymm :=
    Matrix.IsSymm.ext fun i j => by
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hsymm, koszulSign,
        Int.negOnePow_even _ (j.2.mul_right _)]
      simp
  have hqd : (q.submatrix (Subtype.val : {r // Even (deg r)} → Fin m) Subtype.val).det ≠ 0 :=
    Matrix.det_ne_zero_of_right_inverse (submatrix_mul_inv Subtype.val_injective (fun i s h =>
      ⟨⟨s, (Int.even_add.1 (hpar _ _ h)).1 i.2⟩, rfl⟩) hdet)
  obtain ⟨G, hG, hGG⟩ := exists_gaussianIntegral_eq hσ hinj hrange hħ hqs hqd
  set c : ℂ := Complex.I / ħ with hc
  set A := lineQuadratic deg (evenPart deg q) c W with hA
  set A' := lineQuadratic deg (oddPart deg q) c W with hA'
  have hAe : ∀ b, twist b A = A := twist_lineQuadratic (fun r s h => by
    rw [evenPart, Matrix.of_apply] at h
    split_ifs at h with h1
    · exact h1.1.add h1.2
    · exact absurd rfl h) c
  have hAe' : ∀ b, twist b A' = A' := twist_lineQuadratic even_of_oddPart_ne_zero c
  have hsplit : exp (lineQuadratic deg q c W) = mul (exp A) (exp A') := by
    rw [← exp_add hAe hAe', ← lineQuadratic_add, evenPart_add_oddPart hpar]
  have hmem (p : Fin m → Fin m → Prop) [∀ r s, Decidable (p r s)] (hp : ∀ r s, p r s ↔ p s r) :
      lineQuadratic deg (Matrix.of fun r s => if p r s then q r s else 0) c W ∈
        formalFunctions (W.prod (lineSpace deg)) ℂ := lineQuadratic_mem (fun r s => by
    rw [Matrix.of_apply, Matrix.of_apply, hsymm r s, if_congr (hp r s) rfl rfl]
    split_ifs <;> simp) c
  have hAm : A ∈ formalFunctions (W.prod (lineSpace deg)) ℂ := hmem _ fun r s => and_comm
  have hAm' : A' ∈ formalFunctions (W.prod (lineSpace deg)) ℂ := hmem _ fun r s => and_comm
  have hA0 (y) (hy : y ∈ List.ofFn fun i => linePoint deg W (σ i)) : insertion y A = 0 := by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    exact insertion_lineQuadratic_eq_zero (fun s => by
      rw [evenPart, Matrix.of_apply, if_neg fun h => Int.not_even_iff_odd.2 (hσ i) h.1]) c
  have hA0' (r : Fin m) (hr : Even (deg r)) : insertion (linePoint deg W r) (exp A') = 0 :=
    insertion_exp_eq_zero hAe' (insertion_lineQuadratic_eq_zero (fun s => by
      rw [oddPart, Matrix.of_apply, if_neg fun h => Int.not_even_iff_odd.2 h.1 hr]) c)
  have hN (k : List {r // Even (deg r)}) (hk : N + 1 ≤ k.length) : mul (exp A') g.1
      (k.map (fun r => linePoint deg W r.1) ++ List.ofFn fun i => linePoint deg W (σ i)) = 0 := by
    rw [mul_append_of_insertion_eq_zero (twist_exp hAe') _ fun y hy => ?_,
      show (fun l => g.1 (k.map (fun r => linePoint deg W r.1) ++ l)) = 0 from funext fun l =>
        g.2.2 _ (by simp only [List.length_append, List.length_map]; omega), mul_zero']
    · rfl
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hy
      exact hA0' r.1 r.2
  have hh := mul_mem (exp_mem hAm') g.2.1
  refine ⟨fun x => Complex.exp (c * (x ⬝ᵥ q.submatrix Subtype.val Subtype.val *ᵥ x : ℝ) / 2) *
    ∑ n ∈ range (N + 1), (n ! : ℂ)⁻¹ * (along fun r => (x r : ℂ))^[n] (mul (exp A') g.1)
      (List.ofFn fun i => linePoint deg W (σ i)), fun x => ?_, ?_⟩
  · rw [hsplit, mul_assoc']
    exact hasSum_iterate_along_exp_mul hAe hAm (along_lineQuadratic_nil _ _)
      (along_along_lineQuadratic c x) _ hA0 fun n hn => iterate_along_eq_zero _ fun k hk =>
        hN k (hk ▸ hn)
  · convert tendsto_integral_even hħ.ne' hqs hqd hG hh hN using 2
    set a : ℕ → ℂ := fun k => (Complex.I * ħ / 2) ^ k / (k ! : ℂ)
    have h1 (k : ℕ) : (evenContraction ((q.submatrix Subtype.val Subtype.val)⁻¹.map
        Complex.ofReal))^[k] (mul (exp A') g.1) = mul (exp A')
          ((contractWith ((evenPart deg q⁻¹).map Complex.ofReal) ^ k) g).1 := by
      rw [iterate_evenContraction_mul (twist_exp hAe') hA0', iterate_evenContraction_eq hpar hdet]
    have h2 := hodd N (∑ k ∈ range (N + 1), a k •
      (contractWith ((evenPart deg q⁻¹).map Complex.ofReal) ^ k) g) ħ hħ (N + 1) N.lt_succ_self
    have h3 := congrArg (fun f : polynomials deg W N => f.1 []) (sum_contractWith_add (K := N + 1)
      (B := (evenPart deg q⁻¹).map Complex.ofReal) (fun r s h => ?_)
        ((oddPart deg q⁻¹).map Complex.ofReal) (Complex.I * ħ / 2) g N.lt_succ_self)
    · have h4 : (evenPart deg q⁻¹).map Complex.ofReal + (oddPart deg q⁻¹).map Complex.ofReal =
          q⁻¹.map Complex.ofReal :=
        (Matrix.map_add _ Complex.ofReal_add _ _).symm.trans (congrArg (Matrix.map · Complex.ofReal)
          (evenPart_add_oddPart fun r s => even_of_inv_apply_ne_zero hdet hpar))
      have h5 (B : Matrix (Fin m) (Fin m) ℂ) (f : polynomials deg W N) :
          (∑ k ∈ range (N + 1), a k • (contractWith B ^ k) f).1 =
            ∑ k ∈ range (N + 1), a k • ((contractWith B ^ k) f).1 := by
        rw [Submodule.coe_sum]
        rfl
      have h6 : ∑ k ∈ range (N + 1), a k * (contraction deg q W)^[k] g.1 [] =
          ∑ j ∈ range (N + 1), a j * ((contractWith ((oddPart deg q⁻¹).map Complex.ofReal) ^ j)
            (∑ k ∈ range (N + 1), a k •
              (contractWith ((evenPart deg q⁻¹).map Complex.ofReal) ^ k) g)).1 [] := by
        have h7 (B : Matrix (Fin m) (Fin m) ℂ) (f : polynomials deg W N) :
            (∑ k ∈ range (N + 1), a k • (contractWith B ^ k) f).1 [] =
              ∑ k ∈ range (N + 1), a k * ((contractWith B ^ k) f).1 [] := by
          rw [h5, Finset.sum_apply]
          rfl
        simp only [iterate_contraction_eq]
        rw [← h7, ← h7, ← h4]
        exact h3
      have h7 : ∑ k ∈ range (N + 1), a k * mul (exp A')
          ((contractWith ((evenPart deg q⁻¹).map Complex.ofReal) ^ k) g).1
            (List.ofFn fun i => linePoint deg W (σ i)) = mul (exp A') (∑ k ∈ range (N + 1), a k •
              (contractWith ((evenPart deg q⁻¹).map Complex.ofReal) ^ k) g).1
                (List.ofFn fun i => linePoint deg W (σ i)) := by
        rw [h5, mul_finset_sum', Finset.sum_apply]
        simp only [BVBFV.mul_smul', Pi.smul_apply, smul_eq_mul]
      rw [h6, hGG]
      simp only [h1]
      rw [h7, h2]
      ring
    · rw [Matrix.map_apply, evenPart, Matrix.of_apply] at h
      by_contra h'
      rw [if_neg h'] at h
      exact h Complex.ofReal_zero

end Supplements.MixedIntegral
