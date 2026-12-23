/-
Algebra maps with the values of the iterated coproducts of the h-adic quantum group.
-/
import Canon.Hadic.Core
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.Hadic.Linear

/-!
# The iterated coproducts exist

For every `n` an algebra map of `U_h(𝔤)` to its `n`-th completed tensor power sends `H_i` to the
sum of `H_i` over the legs, `E_i` to the sum over the legs with `K_i` in the legs to the left,
and `F_i` to the sum over the legs with `K_i⁻¹` in the legs to the right. It is built by
induction, composing the coproduct with the inclusion of the first leg and of the others.

## Main statements

* `Export.DrinfeldLattice.exists_iterated_coproduct`: existence.
* `Export.DrinfeldLattice.iterated_coproduct_relations`: the values satisfy the relators.
-/

open PowerSeries QuantumGroup
open scoped TensorProduct

noncomputable section

namespace Export.DrinfeldLattice

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- A completed power of the quantum group and the class in it of a pure tensor. -/
abbrev classOf {n : ℕ} (e : Fin n → UhB k C t) : Hadic.completedPower k (UhB k C t) n :=
  Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ e)

/-- A completed power in the legs after the first of the next one. -/
def shift (n : ℕ) :
    Hadic.completedPower k (UhB k C t) n →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) (n + 1) :=
  Hadic.completionLift k (AlgHom.comp (Hadic.toCompletion k _)
    (PiTensorProduct.liftAlgHom
      ((PiTensorProduct.tprod k⟦X⟧ (s := fun _ : Fin (n + 1) => UhB k C t)).curryLeft 1)
      (by
        rw [MultilinearMap.curryLeft_apply, PiTensorProduct.one_def]
        congr 1 with j
        refine Fin.cases rfl (fun _ => rfl) j)
      fun x y => by
        rw [MultilinearMap.curryLeft_apply, MultilinearMap.curryLeft_apply,
          MultilinearMap.curryLeft_apply, PiTensorProduct.tprod_mul_tprod]
        congr 1 with j
        refine Fin.cases ?_ (fun _ => ?_) j <;> simp))

/-- The shift of a pure tensor. -/
theorem shift_classOf {n : ℕ} (e : Fin n → UhB k C t) :
    shift k C t n (classOf k C t e) = classOf k C t (Fin.cons 1 e) := by
  rw [shift, Hadic.completionLift_toCompletion]
  simp [classOf, MultilinearMap.curryLeft_apply]

/-- An element of the first leg commutes with the shifted power. -/
theorem commute_first_shift (n : ℕ) (a : UhB k C t) (u : Hadic.completedPower k (UhB k C t) n) :
    Commute ((Hadic.toCompletion k _).comp
      (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin (n + 1) => UhB k C t) 0) a)
      (shift k C t n u) := by
  have h : LinearMap.mulLeft k⟦X⟧ (classOf k C t (Pi.mulSingle 0 a)) ∘ₗ
        (shift k C t n).toLinearMap =
      LinearMap.mulRight k⟦X⟧ (classOf k C t (Pi.mulSingle 0 a)) ∘ₗ
        (shift k C t n).toLinearMap := by
    refine Hadic.completion_linearMap_ext k fun s => ?_
    refine DFunLike.congr_fun (f := (LinearMap.mulLeft k⟦X⟧ (classOf k C t (Pi.mulSingle 0 a)) ∘ₗ
        (shift k C t n).toLinearMap) ∘ₗ (Hadic.toCompletion k _).toLinearMap)
      (g := (LinearMap.mulRight k⟦X⟧ (classOf k C t (Pi.mulSingle 0 a)) ∘ₗ
        (shift k C t n).toLinearMap) ∘ₗ (Hadic.toCompletion k _).toLinearMap)
      (PiTensorProduct.ext (MultilinearMap.ext fun e => ?_)) s
    change classOf k C t (Pi.mulSingle 0 a) * shift k C t n (classOf k C t e) =
      shift k C t n (classOf k C t e) * classOf k C t (Pi.mulSingle 0 a)
    rw [shift_classOf, classOf, classOf, ← map_mul (Hadic.toCompletion k _),
      ← map_mul (Hadic.toCompletion k _), PiTensorProduct.tprod_mul_tprod,
      PiTensorProduct.tprod_mul_tprod]
    congr 2 with j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  exact LinearMap.congr_fun h u

/-- The first leg. -/
def firstLeg (n : ℕ) : UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) (n + 1) :=
  (Hadic.toCompletion k _).comp
    (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin (n + 1) => UhB k C t) 0)

/-- The map of the completed square by the first leg and, in the other legs, a given map. -/
def squareToPower {n : ℕ} (φ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) n) :
    Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Hadic.completedPower k (UhB k C t) (n + 1) :=
  Hadic.completedTensorLift k (firstLeg k C t n) ((shift k C t n).comp φ)
    fun a b => commute_first_shift k C t n a (φ b)

/-- The value of `squareToPower` on a tensor. -/
theorem squareToPower_tmul {n : ℕ}
    (φ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) n) (a b : UhB k C t) :
    squareToPower k C t φ (Hadic.tmul k a b) = firstLeg k C t n a * shift k C t n (φ b) := by
  rw [squareToPower]
  exact Hadic.completedTensorLift_tmul k _ _ _ a b

/-- The coproduct followed by the first leg and, in the other legs, a given map. -/
def nextPower {n : ℕ} (φ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) n) :
    UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) (n + 1) :=
  (squareToPower k C t φ).comp (UhB.comul k C t)

/-- An element in the first leg times a pure tensor in the others. -/
theorem firstLeg_mul_shift {n : ℕ} (a : UhB k C t) (e : Fin n → UhB k C t) :
    firstLeg k C t n a * shift k C t n (classOf k C t e) = classOf k C t (Fin.cons a e) := by
  rw [shift_classOf, firstLeg, AlgHom.comp_apply, PiTensorProduct.singleAlgHom_apply, classOf,
    classOf, ← map_mul (Hadic.toCompletion k _), PiTensorProduct.tprod_mul_tprod]
  congr 2 with j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

/-- An element in the first leg as a pure tensor. -/
theorem firstLeg_eq {n : ℕ} (a : UhB k C t) :
    firstLeg k C t n a = classOf k C t (Fin.cons a 1) := by
  rw [← firstLeg_mul_shift, classOf, ← PiTensorProduct.one_def, map_one, map_one, mul_one]

variable {k C t} {n : ℕ} (φ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) n) (i : I)

/-- The value at `E_i`. -/
theorem nextPower_E (h : φ (UhB.E k C t i) = ∑ l : Fin n, classOf k C t fun j : Fin n =>
      if j < l then (UhB.K k C t i : UhB k C t) else if j = l then UhB.E k C t i else 1) :
    nextPower k C t φ (UhB.E k C t i) = ∑ l : Fin (n + 1), classOf k C t fun j : Fin (n + 1) =>
      if j < l then (UhB.K k C t i : UhB k C t) else if j = l then UhB.E k C t i else 1 := by
  rw [nextPower, AlgHom.comp_apply, UhB.comul_E, map_add]
  rw [squareToPower_tmul, squareToPower_tmul]
  rw [map_one, map_one, mul_one, h, map_sum, Finset.mul_sum, Fin.sum_univ_succ,
    firstLeg_eq]
  simp only [firstLeg_mul_shift]
  refine congr_arg₂ (· + ·) (congrArg _ (funext fun j => ?_))
    (Finset.sum_congr rfl fun l _ => congrArg _ (funext fun j => ?_)) <;>
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [Fin.succ_ne_zero]

/-- The value at `F_i`. -/
theorem nextPower_F (h : φ (UhB.F k C t i) = ∑ l : Fin n, classOf k C t fun j : Fin n =>
      if j < l then 1 else if j = l then UhB.F k C t i
        else (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
    (hK' : φ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      classOf k C t fun _ => (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) :
    nextPower k C t φ (UhB.F k C t i) = ∑ l : Fin (n + 1), classOf k C t fun j : Fin (n + 1) =>
      if j < l then 1 else if j = l then UhB.F k C t i
        else (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [nextPower, AlgHom.comp_apply, UhB.comul_F, map_add]
  rw [squareToPower_tmul, squareToPower_tmul]
  rw [hK', map_one, one_mul, h, map_sum, Fin.sum_univ_succ,
    firstLeg_mul_shift]
  simp only [shift_classOf]
  refine congr_arg₂ (· + ·) (congrArg _ (funext fun j => ?_))
    (Finset.sum_congr rfl fun l _ => congrArg _ (funext fun j => ?_)) <;>
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [Fin.succ_ne_zero]

/-- The value at `H_i`. -/
theorem nextPower_H (h : φ (UhB.H k C t i) = ∑ l : Fin n, classOf k C t fun j : Fin n =>
      if j = l then UhB.H k C t i else 1) :
    nextPower k C t φ (UhB.H k C t i) = ∑ l : Fin (n + 1), classOf k C t fun j : Fin (n + 1) =>
      if j = l then UhB.H k C t i else 1 := by
  rw [nextPower, AlgHom.comp_apply, UhB.comul_H, map_add]
  rw [squareToPower_tmul, squareToPower_tmul]
  rw [map_one, map_one, mul_one, map_one, one_mul, h, map_sum, Fin.sum_univ_succ,
    firstLeg_eq]
  simp only [shift_classOf]
  refine congr_arg₂ (· + ·) (congrArg _ (funext fun j => ?_))
    (Finset.sum_congr rfl fun l _ => congrArg _ (funext fun j => ?_)) <;>
    refine Fin.cases ?_ (fun i => ?_) j <;>
    simp [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- The value at `K_i`. -/
theorem nextPower_K (h : φ (UhB.K k C t i : UhB k C t) =
      classOf k C t fun _ => (UhB.K k C t i : UhB k C t)) :
    nextPower k C t φ (UhB.K k C t i : UhB k C t) =
      classOf k C t fun _ => (UhB.K k C t i : UhB k C t) := by
  rw [nextPower, AlgHom.comp_apply, UhB.comul_K]
  rw [squareToPower_tmul]
  rw [h, firstLeg_mul_shift]
  exact congrArg _ (funext fun j => Fin.cases rfl (fun _ => rfl) j)

/-- The value at `K_i⁻¹`. -/
theorem nextPower_K_inv (h : φ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      classOf k C t fun _ => (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) :
    nextPower k C t φ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      classOf k C t fun _ => (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [nextPower, AlgHom.comp_apply, UhB.comul_K_inv]
  rw [squareToPower_tmul]
  rw [h, firstLeg_mul_shift]
  exact congrArg _ (funext fun j => Fin.cases rfl (fun _ => rfl) j)

variable (k C t)

/-- **Existence of the iterated coproducts.** -/
theorem exists_iterated_coproduct (n : ℕ) :
    ∃ φ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) n,
      (∀ i, φ (UhB.E k C t i) = ∑ l : Fin n, classOf k C t fun j : Fin n =>
        if j < l then (UhB.K k C t i : UhB k C t) else if j = l then UhB.E k C t i else 1) ∧
      (∀ i, φ (UhB.F k C t i) = ∑ l : Fin n, classOf k C t fun j : Fin n =>
        if j < l then 1 else if j = l then UhB.F k C t i
          else (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) ∧
      (∀ i, φ (UhB.H k C t i) = ∑ l : Fin n, classOf k C t fun j : Fin n =>
        if j = l then UhB.H k C t i else 1) ∧
      (∀ i, φ (UhB.K k C t i : UhB k C t) = classOf k C t fun _ => (UhB.K k C t i : UhB k C t)) ∧
      ∀ i, φ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
        classOf k C t fun _ => (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  induction n with
  | zero =>
    have hone : ∀ e : Fin 0 → UhB k C t, classOf k C t e = 1 := fun e => by
      rw [classOf, Subsingleton.elim e 1, ← PiTensorProduct.one_def, map_one]
    refine ⟨(Algebra.ofId k⟦X⟧ _).comp (UhB.counit k C t), fun i => ?_, fun i => ?_, fun i => ?_,
      fun i => ?_, fun i => ?_⟩ <;>
      simp [UhB.counit_E, UhB.counit_F, UhB.counit_H, UhB.counit_K, UhB.counit_K_inv, hone]
  | succ n ih =>
    obtain ⟨φ, hE, hF, hH, hK, hK'⟩ := ih
    exact ⟨nextPower k C t φ, fun i => nextPower_E φ i (hE i),
      fun i => nextPower_F φ i (hF i) (hK' i), fun i => nextPower_H φ i (hH i),
      fun i => nextPower_K φ i (hK i), fun i => nextPower_K_inv φ i (hK' i)⟩

/-- The values of the iterated coproducts on the generators satisfy the relators. -/
theorem iterated_coproduct_relations (n : ℕ) :
    ∀ r ∈ UhB.relators k t C, UhB.preEval k
      (fun i => ∑ l : Fin n, classOf k C t fun j : Fin n =>
        if j < l then (UhB.K k C t i : UhB k C t) else if j = l then UhB.E k C t i else 1)
      (fun i => ∑ l : Fin n, classOf k C t fun j : Fin n =>
        if j < l then 1 else if j = l then UhB.F k C t i
          else (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
      (fun i => ∑ l : Fin n, classOf k C t fun j : Fin n =>
        if j = l then UhB.H k C t i else 1) r = 0 := by
  obtain ⟨φ, hE, hF, hH, -, -⟩ := exists_iterated_coproduct k C t n
  simp only [← hE, ← hF, ← hH]
  exact UhB.preEval_algHom_eq_zero φ

end Export.DrinfeldLattice

end
