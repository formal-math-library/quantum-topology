/-
The Jacobi identity of the bracket of densities.
-/
import Canon.Lemmas.FieldTheory.BV.Koszul
import Canon.Lemmas.FieldTheory.BV.SlotDerivative
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Signs

/-!
# The Jacobi identity of the bracket of densities

The bracket of a bracket is a sum of second derivatives of the array at a point repeated, with the
products of three basis elements as coefficients.  The sum over the three shuffles vanishes by the
additivity of the weights.

## Main results

* `BVTheory.WeightedAlgebra.jacobi`
-/

open scoped Manifold ContDiff
open FurtherNotions.PolyDifferential FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

/-- Derivatives along a map that takes the lines in one place to lines. -/
theorem fderiv_comp_single {k m n : ℕ} {E : FieldBundle n (Rn n)} {s : Kernel E m}
    (hs : ContDiff ℝ ∞ s) {A : (Fin k → Rn n) → Fin m → Rn n} (hA : Differentiable ℝ A) {i : Fin k}
    {v : Rn n} {J : Finset (Fin m)} {y : Fin k → Rn n}
    (h : ∀ r : ℝ, A (y + r • (Pi.single i v : Fin k → Rn n)) =
      A y + r • ∑ j ∈ J, (Pi.single j v : Fin m → Rn n)) (β : Fin m → Fin E.size) :
    fderiv ℝ (fun y => s (A y) β) y (Pi.single i v) = ∑ j ∈ J, slotDeriv j v s (A y) β := by
  have hd : Differentiable ℝ fun y => s y β :=
    fun y => differentiableAt_pi.1 (hs.differentiable (by simp) y) β
  have h1 : fderiv ℝ (fun y => s (A y) β) y (Pi.single i v) =
      fderiv ℝ (fun y => s y β) (A y) (∑ j ∈ J, Pi.single j v) := by
    rw [← (hd (A y)).lineDeriv_eq_fderiv]
    refine ((hd.comp hA) y).lineDeriv_eq_fderiv.symm.trans ?_
    simp only [lineDeriv, Function.comp_apply, h]
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun j _ => (slotDeriv_apply j v hs _ _).symm

namespace WeightedAlgebra

variable {n : ℕ} (A : WeightedAlgebra (n + 1))

/-- The bracket of the first two places of an array with three. -/
theorem applyFirst_bracket_two {t : Kernel A.fields 3} (ht : ContDiff ℝ ∞ t)
    (y : Fin 2 → Rn (n + 1)) (γ : Fin 2 → Fin A.size) :
    applyFirst (k := 2) (l := 1) (A.bracket 2) t y γ =
      ∑ b, ∑ c, A.parity b * A.mul b c (γ 0) *
        (A.weight c * slotDeriv (E := A.fields) 0 (firstVector n) t ![y 0, y 0, y 1] ![b, c, γ 1] -
          A.weight b *
            slotDeriv (E := A.fields) 1 (firstVector n) t ![y 0, y 0, y 1] ![b, c, γ 1]) := by
  have hx : ∀ x : Fin 2 → Rn (n + 1), (Fin.append x (fun _ : Fin 1 => y 1) : Fin 3 → Rn (n + 1)) =
      ![x 0, x 1, y 1] := fun x => by
    funext i
    fin_cases i <;> rfl
  have hα : ∀ b c, (Fin.append ![b, c] (fun _ : Fin 1 => γ 1) : Fin 3 → Fin A.size) =
      ![b, c, γ 1] := fun b c => by
    funext i
    fin_cases i <;> rfl
  have hA : ContDiff ℝ ∞ fun x : Fin 2 → Rn (n + 1) => ![x 0, x 1, y 1] := contDiff_pi.2 fun i => by
    fin_cases i
    exacts [contDiff_apply ℝ _ 0, contDiff_apply ℝ _ 1, contDiff_const]
  have h (i : Fin 2) (b c : Fin A.size) : slotDeriv (E := A.fields) i (firstVector n)
      (fun (x : Fin 2 → Rn (n + 1)) α => t (Fin.append x fun _ : Fin 1 => y 1)
        (Fin.append α fun _ : Fin 1 => γ 1)) (fun _ => y 0) ![b, c] =
      slotDeriv (E := A.fields) i.castSucc (firstVector n) t ![y 0, y 0, y 1] ![b, c, γ 1] := by
    simp only [hx]
    have ht' : ContDiff ℝ ∞ fun (x : Fin 2 → Rn (n + 1)) (α : Fin 2 → Fin A.size) =>
        t ![x 0, x 1, y 1] (Fin.append α fun _ : Fin 1 => γ 1) :=
      contDiff_pi.2 fun α => (contDiff_pi.1 ht (Fin.append α fun _ : Fin 1 => γ 1)).comp hA
    rw [slotDeriv_apply _ _ ht']
    simp only [hα]
    refine (fderiv_comp_single ht (J := {i.castSucc}) (A := fun x => ![x 0, x 1, y 1])
      (hA.differentiable (by simp)) (fun r => ?_) _).trans (by simp)
    funext j
    fin_cases i <;> fin_cases j <;> simp
  have e : (γ ∘ Fin.natAdd 1 : Fin 1 → Fin A.size) = fun _ => γ 1 :=
    funext fun j => by fin_cases j; rfl
  have e' : (y ∘ Fin.natAdd 1 : Fin 1 → Rn (n + 1)) = fun _ => y 1 :=
    funext fun j => by fin_cases j; rfl
  unfold applyFirst
  rw [e, e']
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  exact congrArg₂ _ rfl (congrArg₂ _ (congrArg _ (h 0 b c)) (congrArg _ (h 1 b c)))

/-- The derivative of an array with the first point doubled. -/
theorem fderiv_double {n : ℕ} {E : FieldBundle n (Rn n)} {t : Kernel E 3} (ht : ContDiff ℝ ∞ t)
    (x : Rn n) (β : Fin 3 → Fin E.size) (i : Fin 2) (v : Rn n) :
    fderiv ℝ (fun y : Fin 2 → Rn n => t ![y 0, y 0, y 1] β) (fun _ => x) (Pi.single i v) =
      ∑ j ∈ (![{0, 1}, {2}] : Fin 2 → Finset (Fin 3)) i, slotDeriv j v t (fun _ => x) β := by
  have hA : ContDiff ℝ ∞ fun y : Fin 2 → Rn n => ![y 0, y 0, y 1] := contDiff_pi.2 fun i => by
    fin_cases i
    exacts [contDiff_apply ℝ _ 0, contDiff_apply ℝ _ 0, contDiff_apply ℝ _ 1]
  have hx : ![x, x, x] = fun _ => x := by
    funext i
    fin_cases i <;> rfl
  refine (fderiv_comp_single ht (J := (![{0, 1}, {2}] : Fin 2 → Finset (Fin 3)) i)
    (A := fun y => ![y 0, y 0, y 1]) (hA.differentiable (by simp)) (fun r => ?_) _).trans
    (by rw [hx])
  funext j
  fin_cases i <;> fin_cases j <;> simp

/-- The derivatives of the bracket of the first two places. -/
theorem slotDeriv_applyFirst_bracket_two {t : Kernel A.fields 3} (ht : ContDiff ℝ ∞ t)
    (x : Rn (n + 1)) (a d : Fin A.size) (i : Fin 2) :
    slotDeriv (E := A.fields) i (firstVector n) (applyFirst (k := 2) (l := 1) (A.bracket 2) t)
        (fun _ => x) ![a, d] = ∑ b, ∑ c, A.parity b * A.mul b c a *
      (A.weight c * ∑ j ∈ (![{0, 1}, {2}] : Fin 2 → Finset (Fin 3)) i, slotDeriv (E := A.fields) j
          (firstVector n) (slotDeriv (E := A.fields) 0 (firstVector n) t) (fun _ => x) ![b, c, d] -
        A.weight b * ∑ j ∈ (![{0, 1}, {2}] : Fin 2 → Finset (Fin 3)) i, slotDeriv (E := A.fields) j
          (firstVector n) (slotDeriv (E := A.fields) 1 (firstVector n) t) (fun _ => x)
            ![b, c, d]) := by
  have hA : ContDiff ℝ ∞ fun y : Fin 2 → Rn (n + 1) => ![y 0, y 0, y 1] := contDiff_pi.2 fun i => by
    fin_cases i
    exacts [contDiff_apply ℝ _ 0, contDiff_apply ℝ _ 0, contDiff_apply ℝ _ 1]
  have hD (j : Fin 3) (β : Fin 3 → Fin A.size) : ContDiff ℝ ∞ fun y : Fin 2 → Rn (n + 1) =>
      slotDeriv (E := A.fields) j (firstVector n) t ![y 0, y 0, y 1] β :=
    (contDiff_pi.1 (contDiff_slotDeriv j _ ht) β).comp hA
  have hs (γ : Fin 2 → Fin A.size) (b c : Fin A.size) : ContDiff ℝ ∞ fun y : Fin 2 → Rn (n + 1) =>
      A.parity b * A.mul b c (γ 0) *
        (A.weight c * slotDeriv (E := A.fields) 0 (firstVector n) t ![y 0, y 0, y 1] ![b, c, γ 1] -
          A.weight b *
            slotDeriv (E := A.fields) 1 (firstVector n) t ![y 0, y 0, y 1] ![b, c, γ 1]) :=
    contDiff_const.mul ((contDiff_const.mul (hD 0 _)).sub (contDiff_const.mul (hD 1 _)))
  rw [show applyFirst (k := 2) (l := 1) (A.bracket 2) t = fun y γ => _ from
    funext fun y => funext fun γ => A.applyFirst_bracket_two ht y γ,
    slotDeriv_apply _ _ (contDiff_pi.2 fun γ =>
      ContDiff.sum fun b _ => ContDiff.sum fun c _ => hs γ b c)]
  have h1 (j : Fin 3) (β : Fin 3 → Fin A.size) : DifferentiableAt ℝ (fun y : Fin 2 → Rn (n + 1) =>
      slotDeriv (E := A.fields) j (firstVector n) t ![y 0, y 0, y 1] β) fun _ => x :=
    (hD j β).differentiable (by simp) _
  rw [fderiv_fun_sum fun b _ => (ContDiff.sum fun c _ => hs _ b c).differentiable (by simp) _,
    _root_.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fderiv_fun_sum fun c _ => (hs _ b c).differentiable (by simp) _, _root_.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [fderiv_const_mul (((h1 0 _).const_mul _).fun_sub ((h1 1 _).const_mul _)),
    fderiv_fun_sub ((h1 0 _).const_mul _) ((h1 1 _).const_mul _), fderiv_const_mul (h1 0 _),
    fderiv_const_mul (h1 1 _), smul_apply, sub_apply, smul_apply, smul_apply,
    fderiv_double (contDiff_slotDeriv 0 _ ht), fderiv_double (contDiff_slotDeriv 1 _ ht)]
  rfl

/-- The bracket of a bracket. -/
theorem bracket_two_applyFirst {t : Kernel A.fields 3} (ht : ContDiff ℝ ∞ t) (x : Rn (n + 1))
    (e : Fin A.size) {D : Fin 3 → Fin 3 → (Fin 3 → Fin A.size) → ℝ}
    (hD : ∀ i j β, D i j β = slotDeriv (E := A.fields) i (firstVector n)
      (slotDeriv (E := A.fields) j (firstVector n) t) (fun _ => x) β) :
    A.bracket 2 (applyFirst (k := 2) (l := 1) (A.bracket 2) t) x e =
      ∑ b, ∑ c, ∑ d, A.parity c * A.tripleConst b c d e * (A.weight d *
        (A.weight c * (D 0 0 ![b, c, d] + D 1 0 ![b, c, d]) -
          A.weight b * (D 0 1 ![b, c, d] + D 1 1 ![b, c, d])) -
        (A.weight b + A.weight c + 1) *
          (A.weight c * D 2 0 ![b, c, d] - A.weight b * D 2 1 ![b, c, d])) := by
  let f (a b c d : Fin A.size) : ℝ := A.parity a * A.mul a d e *
    (A.parity b * A.mul b c a * (A.weight d *
        (A.weight c * (D 0 0 ![b, c, d] + D 1 0 ![b, c, d]) -
          A.weight b * (D 0 1 ![b, c, d] + D 1 1 ![b, c, d])) -
        A.weight a * (A.weight c * D 2 0 ![b, c, d] - A.weight b * D 2 1 ![b, c, d])))
  have h1 : A.bracket 2 (applyFirst (k := 2) (l := 1) (A.bracket 2) t) x e =
      ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    refine (congrArg₂ (fun y z => A.parity a * A.mul a d e * (A.weight d * y - A.weight a * z))
      (A.slotDeriv_applyFirst_bracket_two ht x a d 0)
      (A.slotDeriv_applyFirst_bracket_two ht x a d 1)).trans ?_
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [f, hD, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_singleton,
      Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide)]
    ring
  have h2 : ∑ a, ∑ d, ∑ b, ∑ c, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
    calc _ = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := Finset.sum_congr rfl fun a _ =>
          Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ =>
          Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm))
  rw [h1, h2]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl
    fun d _ => ?_
  rw [tripleConst, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : A.mul b c a = 0
  · simp [f, h]
  · simp only [f, ← A.parity_mul h, A.weight_mul b c a h]
    ring

/-- **The Jacobi identity.** -/
theorem jacobi {s : Kernel A.fields 3} (hs : ContDiff ℝ ∞ s) (x : Rn (n + 1)) (e : Fin A.size) :
    A.bracket 2 (applyFirst (k := 2) (l := 1) (A.bracket 2) s) x e +
      (A.bracket 2 (applyFirst (k := 2) (l := 1) (A.bracket 2) (reindex (Equiv.swap 1 2) s)) x e +
      A.bracket 2 (applyFirst (k := 2) (l := 1) (A.bracket 2) (reindex (finRotate 3).symm s)) x e) =
        0 := by
  let D (i j : Fin 3) (β : Fin 3 → Fin A.size) : ℝ := slotDeriv (E := A.fields) i (firstVector n)
    (slotDeriv (E := A.fields) j (firstVector n) s) (fun _ => x) β
  have hD (π : Equiv.Perm (Fin 3)) := A.bracket_two_applyFirst (t := reindex π s)
    (isSmoothKernel_iff_contDiff.1 ((isSmoothKernel_iff_contDiff.2 hs).reindex π)) x e
    (D := fun i j β => koszulSign (E := A.fields) π β * D (π.symm i) (π.symm j) (β ∘ π))
    fun i j β => by
      rw [slotDeriv_reindex _ _ _ hs, slotDeriv_reindex _ _ _ (contDiff_slotDeriv _ _ hs)]
      rfl
  have hD' (i j β) : D i j β = D j i β := congrFun₂ (slotDeriv_comm i j _ _ hs) _ β
  have h2 (f : Fin A.size → Fin A.size → Fin A.size → ℝ) :
      ∑ b, ∑ c, ∑ d, f b c d = ∑ b, ∑ c, ∑ d, f b d c :=
    Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have h3 (f : Fin A.size → Fin A.size → Fin A.size → ℝ) :
      ∑ b, ∑ c, ∑ d, f b c d = ∑ b, ∑ c, ∑ d, f c d b :=
    (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans Finset.sum_comm
  have p2 : (Equiv.swap 1 2 : Fin 3 → Fin 3) = ![0, 2, 1] := by decide
  have p3 : ((finRotate 3).symm : Fin 3 → Fin 3) = ![2, 0, 1] := by decide
  have k2 (b c d : Fin A.size) :
      koszulSign (E := A.fields) (Equiv.swap 1 2) ![b, d, c] = A.passSign c d := by
    simp only [koszulSign, p2, Fin.prod_univ_three]
    simp [passSign]
  have k3 (b c d : Fin A.size) : koszulSign (E := A.fields) (finRotate 3).symm ![c, d, b] =
      A.passSign b c * A.passSign b d := by
    simp only [koszulSign, p3, Fin.prod_univ_three]
    simp [passSign]
  rw [A.bracket_two_applyFirst hs x e (D := D) fun _ _ _ => rfl, hD, hD]
  refine (congrArg₂ _ rfl (congrArg₂ _ (h2 _) (h3 _))).trans ?_
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
    Finset.sum_eq_zero fun d _ => ?_
  have e2 : (![b, d, c] ∘ ![0, 2, 1] : Fin 3 → Fin A.size) = ![b, c, d] := by
    funext i
    fin_cases i <;> rfl
  have e3 : (![c, d, b] ∘ ![2, 0, 1] : Fin 3 → Fin A.size) = ![b, c, d] := by
    funext i
    fin_cases i <;> rfl
  have p3' : (finRotate 3 : Fin 3 → Fin 3) = ![1, 2, 0] := by decide
  simp only [k2, k3, Equiv.symm_swap, Equiv.symm_symm, p2, p3, p3', e2, e3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hD' 1 0, hD' 2 0, hD' 2 1]
  generalize (![b, c, d] : Fin 3 → Fin A.size) = β
  linear_combination
    (A.weight c * (A.weight d * (D 0 0 β + D 0 2 β) - A.weight b * (D 0 2 β + D 2 2 β)) -
      (A.weight b + A.weight d + 1) * (A.weight d * D 0 1 β - A.weight b * D 1 2 β)) *
        A.tripleConst_swap b c d e +
    (A.weight b * (A.weight d * (D 1 1 β + D 1 2 β) - A.weight c * (D 1 2 β + D 2 2 β)) -
      (A.weight c + A.weight d + 1) * (A.weight d * D 0 1 β - A.weight c * D 0 2 β)) *
        A.tripleConst_rotate b c d e

end WeightedAlgebra

end BVTheory
