/-
The values and the recursions of the iterated coproducts of the h-adic quantum group.
-/
import Canon.Export.QuantumGroup.DrinfeldLattice
import Canon.Lemmas.Export.QuantumGroup.DrinfeldLattice.CoproductValues

/-!
# The recursions of the iterated coproducts

The iterated coproduct `Δ^(n)` of `U = U_h(𝔤)` has the standard values on the generators. From
them it follows that the new factor of `Δ^(n + 1)` can be split off on the right as well as on the
left: `Δ^(n + 1) = (Δ^(n) ⊗̂ id) ∘ Δ`. It can also come from the coproduct of the first factor:
`Δ^(n + 2) = (Δ ⊗̂ id) ∘ Δ^(n + 1)`.

## Main statements

* `Export.iteratedComul_values`: the values on the generators.
* `Export.iteratedComul_succ_right`: the recursion with the new factor on the right.
* `Export.iteratedComul_succ_head`: the recursion with the coproduct in the first factor.
-/

open PowerSeries QuantumGroup
open scoped TensorProduct

noncomputable section

namespace Export

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

/-- The inclusion of a completed power in the legs after the first is the shift. -/
theorem tailLegs_eq_shift (n : ℕ) :
    tailLegs k (UhB k C t) n = DrinfeldLattice.shift k C t n := by
  refine Hadic.completion_algHom_ext k fun s => ?_
  rw [tailLegs, DrinfeldLattice.shift, Hadic.completionMap_toCompletion,
    Hadic.completionLift_toCompletion]
  simp [tailPower, tailPowerLinear, PiTensorProduct.liftAlgHom]

/-- The recursion of the iterated coproducts in the form used by the values. -/
theorem iteratedComul_eq_nextPower (n : ℕ) :
    iteratedComul k C t (n + 1) =
      DrinfeldLattice.nextPower k C t (iteratedComul k C t n) := by
  have hp : ∀ a b : UhB k C t, prependLeg k C t n (iteratedComul k C t n) (a ⊗ₜ[k⟦X⟧] b) =
      DrinfeldLattice.squareToPower k C t (iteratedComul k C t n) (Hadic.tmul k a b) :=
    fun a b => by
    rw [prependLeg_tmul, DrinfeldLattice.squareToPower_tmul, tailLegs_eq_shift]
    rfl
  refine UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [iteratedComul, UhB.lift_E, UhB.tensE, map_add, hp, hp, DrinfeldLattice.nextPower,
      AlgHom.comp_apply, UhB.comul_E, map_add]
  · rw [iteratedComul, UhB.lift_F, UhB.tensF, map_add, hp, hp, DrinfeldLattice.nextPower,
      AlgHom.comp_apply, UhB.comul_F, map_add]
  · rw [iteratedComul, UhB.lift_H, UhB.tensH, map_add, hp, hp, DrinfeldLattice.nextPower,
      AlgHom.comp_apply, UhB.comul_H, map_add]

/-- The iterated coproducts take the standard values on the generators, `K_i` and `K_i⁻¹`. -/
theorem iteratedComul_values (n : ℕ) (i : I) :
    (iteratedComul k C t n (UhB.E k C t i) = ∑ l : Fin n, DrinfeldLattice.classOf k C t
        fun j : Fin n =>
          if j < l then (UhB.K k C t i : UhB k C t) else if j = l then UhB.E k C t i else 1) ∧
    (iteratedComul k C t n (UhB.F k C t i) = ∑ l : Fin n, DrinfeldLattice.classOf k C t
        fun j : Fin n => if j < l then 1 else if j = l then UhB.F k C t i
          else (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) ∧
    (iteratedComul k C t n (UhB.H k C t i) = ∑ l : Fin n, DrinfeldLattice.classOf k C t
        fun j : Fin n => if j = l then UhB.H k C t i else 1) ∧
    (iteratedComul k C t n (UhB.K k C t i : UhB k C t) =
      DrinfeldLattice.classOf k C t fun _ => (UhB.K k C t i : UhB k C t)) ∧
    iteratedComul k C t n (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      DrinfeldLattice.classOf k C t
        fun _ => (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  induction n with
  | zero =>
    have hone : ∀ e : Fin 0 → UhB k C t, DrinfeldLattice.classOf k C t e = 1 := fun e => by
      rw [DrinfeldLattice.classOf, Subsingleton.elim e 1, ← PiTensorProduct.one_def, map_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [iteratedComul, UhB.counit_E, UhB.counit_F, UhB.counit_H, UhB.counit_K,
        UhB.counit_K_inv, hone]
  | succ n ih =>
    obtain ⟨hE, hF, hH, hK, hK'⟩ := ih
    rw [iteratedComul_eq_nextPower]
    exact ⟨DrinfeldLattice.nextPower_E _ i hE, DrinfeldLattice.nextPower_F _ i hF hK',
      DrinfeldLattice.nextPower_H _ i hH, DrinfeldLattice.nextPower_K _ i hK,
      DrinfeldLattice.nextPower_K_inv _ i hK'⟩

variable (k C t)

/-- A completed power in the legs before the last of the next one, `x ↦ x ⊗̂ 1`. -/
def initLegs (n : ℕ) :
    Hadic.completedPower k (UhB k C t) n →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) (n + 1) :=
  Hadic.completionMap k (PiTensorProduct.liftAlgHom
    ((LinearMap.applyₗ (1 : UhB k C t)).compMultilinearMap
      (PiTensorProduct.tprod k⟦X⟧ (s := fun _ : Fin (n + 1) => UhB k C t)).curryRight)
    (by
      change PiTensorProduct.tprod k⟦X⟧ (Fin.snoc (α := fun _ : Fin (n + 1) => UhB k C t) 1 1) = 1
      rw [PiTensorProduct.one_def]
      congr 1 with j
      refine Fin.lastCases ?_ (fun _ => ?_) j <;> simp)
    fun x y => by
      change PiTensorProduct.tprod k⟦X⟧ (Fin.snoc (α := fun _ : Fin (n + 1) => UhB k C t) _ 1) =
        PiTensorProduct.tprod k⟦X⟧ (Fin.snoc (α := fun _ : Fin (n + 1) => UhB k C t) x 1) *
          PiTensorProduct.tprod k⟦X⟧ (Fin.snoc (α := fun _ : Fin (n + 1) => UhB k C t) y 1)
      rw [PiTensorProduct.tprod_mul_tprod]
      congr 1 with j
      refine Fin.lastCases ?_ (fun _ => ?_) j <;> simp)

/-- The value of `initLegs` on a pure tensor. -/
theorem initLegs_classOf {n : ℕ} (e : Fin n → UhB k C t) :
    initLegs k C t n (DrinfeldLattice.classOf k C t e) =
      DrinfeldLattice.classOf k C t (Fin.snoc (α := fun _ : Fin (n + 1) => UhB k C t) e 1) := by
  rw [initLegs, DrinfeldLattice.classOf, Hadic.completionMap_toCompletion]
  simp [DrinfeldLattice.classOf]

/-- The last leg, `b ↦ 1 ⊗̂ ⋯ ⊗̂ 1 ⊗̂ b`. -/
def lastLeg (n : ℕ) : UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) (n + 1) :=
  (Hadic.toCompletion k _).comp
    (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin (n + 1) => UhB k C t) (Fin.last n))

/-- A pure tensor in the first legs times an element in the last one. -/
theorem initLegs_mul_lastLeg {n : ℕ} (e : Fin n → UhB k C t) (b : UhB k C t) :
    initLegs k C t n (DrinfeldLattice.classOf k C t e) * lastLeg k C t n b =
      DrinfeldLattice.classOf k C t (Fin.snoc (α := fun _ : Fin (n + 1) => UhB k C t) e b) := by
  rw [initLegs_classOf, lastLeg, AlgHom.comp_apply, PiTensorProduct.singleAlgHom_apply,
    DrinfeldLattice.classOf, DrinfeldLattice.classOf, ← map_mul, PiTensorProduct.tprod_mul_tprod]
  congr 2 with j
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [(Fin.castSucc_lt_last _).ne]

/-- An element in the last leg times a pure tensor in the first legs. -/
theorem lastLeg_mul_initLegs {n : ℕ} (e : Fin n → UhB k C t) (b : UhB k C t) :
    lastLeg k C t n b * initLegs k C t n (DrinfeldLattice.classOf k C t e) =
      DrinfeldLattice.classOf k C t (Fin.snoc (α := fun _ : Fin (n + 1) => UhB k C t) e b) := by
  rw [initLegs_classOf, lastLeg, AlgHom.comp_apply, PiTensorProduct.singleAlgHom_apply,
    DrinfeldLattice.classOf, DrinfeldLattice.classOf, ← map_mul, PiTensorProduct.tprod_mul_tprod]
  congr 2 with j
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [(Fin.castSucc_lt_last _).ne]

/-- The first legs commute with the last one. -/
theorem commute_initLegs_lastLeg (n : ℕ) (u : Hadic.completedPower k (UhB k C t) n)
    (b : UhB k C t) : Commute (initLegs k C t n u) (lastLeg k C t n b) := by
  have h : LinearMap.mulRight k⟦X⟧ (lastLeg k C t n b) ∘ₗ (initLegs k C t n).toLinearMap =
      LinearMap.mulLeft k⟦X⟧ (lastLeg k C t n b) ∘ₗ (initLegs k C t n).toLinearMap := by
    refine Hadic.completion_linearMap_ext k fun s => ?_
    refine DFunLike.congr_fun (f := (LinearMap.mulRight k⟦X⟧ (lastLeg k C t n b) ∘ₗ
        (initLegs k C t n).toLinearMap) ∘ₗ (Hadic.toCompletion k _).toLinearMap)
      (g := (LinearMap.mulLeft k⟦X⟧ (lastLeg k C t n b) ∘ₗ
        (initLegs k C t n).toLinearMap) ∘ₗ (Hadic.toCompletion k _).toLinearMap)
      (PiTensorProduct.ext (MultilinearMap.ext fun e => ?_)) s
    exact (initLegs_mul_lastLeg k C t e b).trans (lastLeg_mul_initLegs k C t e b).symm
  exact LinearMap.congr_fun h u

/-- The map `f ⊗̂ id`, `a ⊗̂ b ↦ f a ⊗̂ b`, from the completed tensor square to a completed tensor
power, for an algebra map `f`. -/
def appendLeg {n : ℕ} (f : UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) n) :
    Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Hadic.completedPower k (UhB k C t) (n + 1) :=
  Hadic.completedTensorLift k ((initLegs k C t n).comp f) (lastLeg k C t n)
    fun a b => commute_initLegs_lastLeg k C t n (f a) b

/-- The value of `appendLeg` on a tensor. -/
theorem appendLeg_tmul {n : ℕ} (f : UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) n)
    (a b : UhB k C t) :
    appendLeg k C t f (Hadic.tmul k a b) = initLegs k C t n (f a) * lastLeg k C t n b := by
  rw [appendLeg]
  exact Hadic.completedTensorLift_tmul k _ _ _ a b

/-- The recursion `Δ^(n + 1) = (Δ^(n) ⊗̂ id) ∘ Δ`, with the new factor on the right. -/
theorem iteratedComul_succ_right (n : ℕ) (x : UhB k C t) :
    iteratedComul k C t (n + 1) x =
      appendLeg k C t (iteratedComul k C t n) (UhB.comul k C t x) := by
  have h1 : iteratedComul k C t n 1 = DrinfeldLattice.classOf k C t 1 := by
    rw [map_one, DrinfeldLattice.classOf, ← PiTensorProduct.one_def, map_one]
  refine AlgHom.congr_fun (φ₂ := (appendLeg k C t (iteratedComul k C t n)).comp
    (UhB.comul k C t)) (UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_) x
  · obtain ⟨hE, -, -, hK, -⟩ := iteratedComul_values (k := k) (C := C) (t := t) n i
    rw [(iteratedComul_values (n + 1) i).1, AlgHom.comp_apply, UhB.comul_E, map_add,
      appendLeg_tmul, appendLeg_tmul, hE, hK, map_sum, Finset.sum_mul, Fin.sum_univ_castSucc]
    simp only [initLegs_mul_lastLeg]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => congrArg _ (funext fun j => ?_))
      (congrArg _ (funext fun j => ?_)) <;>
      refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [Fin.castSucc_lt_last, (Fin.castSucc_lt_last _).ne', Fin.le_last]
  · obtain ⟨-, hF, -, -, hK'⟩ := iteratedComul_values (k := k) (C := C) (t := t) n i
    rw [(iteratedComul_values (n + 1) i).2.1, AlgHom.comp_apply, UhB.comul_F, map_add,
      appendLeg_tmul, appendLeg_tmul, hF, h1, initLegs_mul_lastLeg, map_sum, Finset.sum_mul,
      Fin.sum_univ_castSucc]
    simp only [initLegs_mul_lastLeg]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => congrArg _ (funext fun j => ?_))
      (congrArg _ (funext fun j => ?_)) <;>
      refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [Fin.castSucc_lt_last, (Fin.castSucc_lt_last _).ne', Fin.le_last]
  · obtain ⟨-, -, hH, -, -⟩ := iteratedComul_values (k := k) (C := C) (t := t) n i
    rw [(iteratedComul_values (n + 1) i).2.2.1, AlgHom.comp_apply, UhB.comul_H, map_add,
      appendLeg_tmul, appendLeg_tmul, hH, h1, initLegs_mul_lastLeg, map_sum, Finset.sum_mul,
      Fin.sum_univ_castSucc]
    simp only [initLegs_mul_lastLeg]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => congrArg _ (funext fun j => ?_))
      (congrArg _ (funext fun j => ?_)) <;>
      refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [(Fin.castSucc_lt_last _).ne']

/-- A completed power in the legs after the first two, `x ↦ 1 ⊗̂ 1 ⊗̂ x`. -/
def laterLegs (n : ℕ) :
    Hadic.completedPower k (UhB k C t) n →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) (n + 2) :=
  (DrinfeldLattice.shift k C t (n + 1)).comp (DrinfeldLattice.shift k C t n)

/-- The completed tensor square in the first two legs, `z ↦ z ⊗̂ 1`. -/
def firstTwoLegs (n : ℕ) : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
    Hadic.completedPower k (UhB k C t) (n + 2) :=
  DrinfeldLattice.squareToPower k C t (DrinfeldLattice.firstLeg k C t n)

/-- A tensor in the first two legs times a pure tensor in the others. -/
theorem firstTwoLegs_mul_laterLegs {n : ℕ} (a b : UhB k C t) (e : Fin n → UhB k C t) :
    firstTwoLegs k C t n (Hadic.tmul k a b) * laterLegs k C t n (DrinfeldLattice.classOf k C t e) =
      DrinfeldLattice.classOf k C t
        (Fin.cons (α := fun _ : Fin (n + 2) => UhB k C t) a
          (Fin.cons (α := fun _ : Fin (n + 1) => UhB k C t) b e)) := by
  rw [firstTwoLegs, DrinfeldLattice.squareToPower_tmul, laterLegs, AlgHom.comp_apply, mul_assoc,
    ← map_mul, DrinfeldLattice.firstLeg_mul_shift, DrinfeldLattice.firstLeg_mul_shift]

/-- The first two legs commute with the others. -/
theorem commute_firstTwoLegs_laterLegs (n : ℕ)
    (z : Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (u : Hadic.completedPower k (UhB k C t) n) :
    Commute (firstTwoLegs k C t n z) (laterLegs k C t n u) := by
  have h : LinearMap.mulRight k⟦X⟧ (laterLegs k C t n u) ∘ₗ (firstTwoLegs k C t n).toLinearMap =
      LinearMap.mulLeft k⟦X⟧ (laterLegs k C t n u) ∘ₗ (firstTwoLegs k C t n).toLinearMap := by
    refine Hadic.completedTensor_linearMap_ext k fun a b => ?_
    change firstTwoLegs k C t n (Hadic.tmul k a b) * laterLegs k C t n u =
      laterLegs k C t n u * firstTwoLegs k C t n (Hadic.tmul k a b)
    rw [firstTwoLegs, DrinfeldLattice.squareToPower_tmul]
    exact (DrinfeldLattice.commute_first_shift k C t (n + 1) a _).mul_left
      ((DrinfeldLattice.commute_first_shift k C t n b u).map (DrinfeldLattice.shift k C t (n + 1)))
  exact LinearMap.congr_fun h z

/-- The map `Δ ⊗̂ id` from a completed tensor power to the next one, which applies the coproduct
in the first leg, `a ⊗̂ x ↦ Δ a ⊗̂ x`. -/
def comulHead (n : ℕ) : Hadic.completedPower k (UhB k C t) (n + 1) →ₐ[k⟦X⟧]
    Hadic.completedPower k (UhB k C t) (n + 2) :=
  Hadic.completionLift k (PiTensorProduct.liftAlgHom
    { toFun := fun e => firstTwoLegs k C t n (UhB.comul k C t (e 0)) *
        laterLegs k C t n (DrinfeldLattice.classOf k C t (Fin.tail e))
      map_update_add' := fun {dec} e i x y => by
        obtain rfl : dec = fun a b => instDecidableEqFin _ a b := Subsingleton.elim _ _
        cases i using Fin.cases with
        | zero => simp [Fin.tail_update_zero, add_mul]
        | succ j =>
          simp [Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm,
            DrinfeldLattice.classOf, mul_add]
      map_update_smul' := fun {dec} e i c x => by
        obtain rfl : dec = fun a b => instDecidableEqFin _ a b := Subsingleton.elim _ _
        cases i using Fin.cases with
        | zero => simp [Fin.tail_update_zero]
        | succ j =>
          simp [Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm,
            DrinfeldLattice.classOf] }
    (by
      change firstTwoLegs k C t n (UhB.comul k C t 1) *
        laterLegs k C t n (DrinfeldLattice.classOf k C t 1) = 1
      rw [DrinfeldLattice.classOf, ← PiTensorProduct.one_def]
      simp only [map_one, mul_one])
    fun x y => by
      change firstTwoLegs k C t n (UhB.comul k C t (x 0 * y 0)) *
          laterLegs k C t n (DrinfeldLattice.classOf k C t (Fin.tail x * Fin.tail y)) =
        firstTwoLegs k C t n (UhB.comul k C t (x 0)) *
            laterLegs k C t n (DrinfeldLattice.classOf k C t (Fin.tail x)) *
          (firstTwoLegs k C t n (UhB.comul k C t (y 0)) *
            laterLegs k C t n (DrinfeldLattice.classOf k C t (Fin.tail y)))
      have h : DrinfeldLattice.classOf k C t (Fin.tail x * Fin.tail y) =
          DrinfeldLattice.classOf k C t (Fin.tail x) *
            DrinfeldLattice.classOf k C t (Fin.tail y) := by
        rw [DrinfeldLattice.classOf, DrinfeldLattice.classOf, DrinfeldLattice.classOf, ← map_mul,
          PiTensorProduct.tprod_mul_tprod]
      rw [h, map_mul, map_mul, map_mul]
      exact (commute_firstTwoLegs_laterLegs k C t n _ _).mul_mul_mul_comm _ _)

/-- The value of `comulHead` on a pure tensor. -/
theorem comulHead_classOf {n : ℕ} (e : Fin (n + 1) → UhB k C t) :
    comulHead k C t n (DrinfeldLattice.classOf k C t e) =
      firstTwoLegs k C t n (UhB.comul k C t (e 0)) *
        laterLegs k C t n (DrinfeldLattice.classOf k C t (Fin.tail e)) := by
  rw [comulHead, Hadic.completionLift_toCompletion]
  exact PiTensorProduct.lift.tprod e

/-- The coproduct of the unit. -/
theorem comul_one_eq : UhB.comul k C t 1 = Hadic.tmul k (1 : UhB k C t) (1 : UhB k C t) := by
  rw [map_one, Hadic.tmul, ← Algebra.TensorProduct.one_def, map_one]

/-- The recursion with the coproduct in the first leg at `E_i`. -/
theorem comulHead_iteratedComul_E (n : ℕ) (i : I) :
    comulHead k C t n (iteratedComul k C t (n + 1) (UhB.E k C t i)) =
      iteratedComul k C t (n + 2) (UhB.E k C t i) := by
  rw [(iteratedComul_values (n + 2) i).1, (iteratedComul_values (n + 1) i).1, map_sum,
    Fin.sum_univ_succ, Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n), ← add_assoc,
    comulHead_classOf, if_neg (lt_irrefl _), if_pos rfl, UhB.comul_E, map_add, add_mul,
    firstTwoLegs_mul_laterLegs, firstTwoLegs_mul_laterLegs]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun l _ => ?_)
  · refine congrArg _ (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;> simp [Fin.tail]
  · refine congrArg _ (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
      simp [Fin.tail, Fin.succ_succ_ne_one]
  · rw [comulHead_classOf, if_pos (Fin.succ_pos l), UhB.comul_K, firstTwoLegs_mul_laterLegs]
    refine congrArg _ (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
      simp [Fin.tail, Fin.one_lt_succ_succ]

/-- The recursion with the coproduct in the first leg at `F_i`. -/
theorem comulHead_iteratedComul_F (n : ℕ) (i : I) :
    comulHead k C t n (iteratedComul k C t (n + 1) (UhB.F k C t i)) =
      iteratedComul k C t (n + 2) (UhB.F k C t i) := by
  rw [(iteratedComul_values (n + 2) i).2.1, (iteratedComul_values (n + 1) i).2.1, map_sum,
    Fin.sum_univ_succ, Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n), ← add_assoc,
    comulHead_classOf, if_neg (lt_irrefl _), if_pos rfl, UhB.comul_F, map_add, add_mul,
    firstTwoLegs_mul_laterLegs, firstTwoLegs_mul_laterLegs]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun l _ => ?_)
  · refine congrArg _ (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;> simp [Fin.tail]
  · refine congrArg _ (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
      simp [Fin.tail, Fin.succ_succ_ne_one]
  · rw [comulHead_classOf, if_pos (Fin.succ_pos l), comul_one_eq, firstTwoLegs_mul_laterLegs]
    refine congrArg _ (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
      simp [Fin.tail, Fin.one_lt_succ_succ]

/-- The recursion with the coproduct in the first leg at `H_i`. -/
theorem comulHead_iteratedComul_H (n : ℕ) (i : I) :
    comulHead k C t n (iteratedComul k C t (n + 1) (UhB.H k C t i)) =
      iteratedComul k C t (n + 2) (UhB.H k C t i) := by
  rw [(iteratedComul_values (n + 2) i).2.2.1, (iteratedComul_values (n + 1) i).2.2.1, map_sum,
    Fin.sum_univ_succ, Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n), ← add_assoc,
    comulHead_classOf, if_pos rfl, UhB.comul_H, map_add, add_mul,
    firstTwoLegs_mul_laterLegs, firstTwoLegs_mul_laterLegs]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun l _ => ?_)
  · refine congrArg _ (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;> simp [Fin.tail]
  · refine congrArg _ (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
      simp [Fin.tail, Fin.succ_succ_ne_one]
  · rw [comulHead_classOf, if_neg (Fin.succ_ne_zero l).symm, comul_one_eq,
      firstTwoLegs_mul_laterLegs]
    refine congrArg _ (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
      simp [Fin.tail, (Fin.succ_ne_zero l.succ).symm, (Fin.succ_succ_ne_one l).symm]

/-- The recursion `Δ^(n + 2) = (Δ ⊗̂ id) ∘ Δ^(n + 1)`, with the coproduct in the first leg. -/
theorem iteratedComul_succ_head (n : ℕ) (x : UhB k C t) :
    iteratedComul k C t (n + 2) x = comulHead k C t n (iteratedComul k C t (n + 1) x) :=
  AlgHom.congr_fun (φ₂ := (comulHead k C t n).comp (iteratedComul k C t (n + 1)))
    (UhB.hom_ext (fun i => (comulHead_iteratedComul_E k C t n i).symm)
      (fun i => (comulHead_iteratedComul_F k C t n i).symm)
      fun i => (comulHead_iteratedComul_H k C t n i).symm) x

end Export

end
