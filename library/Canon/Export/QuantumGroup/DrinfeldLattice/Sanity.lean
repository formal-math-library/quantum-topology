/-
Tests of the iterated coproducts, the defects and the Drinfeld lattice.
-/
import Canon.Export.QuantumGroup.DrinfeldLattice
import Canon.Lemmas.Export.QuantumGroup.DrinfeldLattice.IteratedCoproduct
import Canon.Lemmas.Hadic.GroupDoubleCore
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.UhExp
import Canon.Lemmas.QuantumGroup.PBW.Rescaling

/-!
# The Drinfeld lattice, tested

The iterated coproducts have the values of the source on the generators, give back the identity
and the coproduct in the first two degrees, and satisfy the recursion, with the new factor split
off on the left or on the right, or made by the coproduct of the first factor.  The defects of `1`
and of `H_i` are the expected ones, `1`, `h H_i` and `h E_i` lie in the lattice and, in rank one,
`E` does not.  The layers are the parts of the lattice divisible by the powers of `h`, more than
the multiples of these powers.
-/

noncomputable section

namespace Export.DrinfeldLatticeSanity

open QuantumGroup PowerSeries
open scoped TensorProduct

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The image of a pure tensor in a completed power. -/
private def pure {n : ℕ} (e : Fin n → (UhB k C t)) : Hadic.completedPower k (UhB k C t) n :=
  Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ e)

private theorem pure_mul {n : ℕ} (e f : Fin n → (UhB k C t)) :
    pure k C t e * pure k C t f = pure k C t (e * f) := by
  rw [pure, pure, ← map_mul, PiTensorProduct.tprod_mul_tprod, pure]

private theorem pure_one {n : ℕ} : pure k C t (1 : Fin n → (UhB k C t)) = 1 := by
  rw [pure, ← PiTensorProduct.one_def, map_one]

private theorem headLeg_eq (n : ℕ) (a : UhB k C t) :
    headLeg k (UhB k C t) n a = pure k C t (Fin.cons a 1) := by
  rw [headLeg, AlgHom.comp_apply, PiTensorProduct.singleAlgHom_apply, pure]
  congr 2
  funext j
  cases j using Fin.cases <;> simp

private theorem tailLegs_pure {n : ℕ} (e : Fin n → (UhB k C t)) :
    tailLegs k (UhB k C t) n (pure k C t e) = pure k C t (Fin.cons 1 e) := by
  rw [tailLegs, pure, Hadic.completionMap_toCompletion, tailPower, AlgHom.ofLinearMap_apply,
    tailPowerLinear, PiTensorProduct.lift.tprod]
  rfl

private theorem headLeg_mul_tailLegs {n : ℕ} (a : UhB k C t) (e : Fin n → (UhB k C t)) :
    headLeg k (UhB k C t) n a * tailLegs k (UhB k C t) n (pure k C t e) =
      pure k C t (Fin.cons a e) := by
  rw [headLeg_eq, tailLegs_pure, pure_mul]
  congr 1
  funext j
  cases j using Fin.cases <;> simp

private theorem pure_single_succ {n : ℕ} (j : Fin n) (a : UhB k C t) :
    tailLegs k (UhB k C t) n (pure k C t (Pi.mulSingle j a)) =
      pure k C t (Pi.mulSingle j.succ a) := by
  rw [tailLegs_pure]
  congr 1
  funext l
  cases l using Fin.cases with
  | zero => simp [(Fin.succ_ne_zero j).symm]
  | succ l => simp [Pi.mulSingle_apply]

/-- `Δ^(0)` is the counit. -/
theorem iteratedComul_zero (x : UhB k C t) :
    iteratedComul k C t 0 x = algebraMap k⟦X⟧ _ (UhB.counit k C t x) :=
  rfl

private theorem succ_E (n : ℕ) (i : I) : iteratedComul k C t (n + 1) (UhB.E k C t i) =
    headLeg k (UhB k C t) n (UhB.E k C t i) + headLeg k (UhB k C t) n
      (UhB.K k C t i : UhB k C t) *
      tailLegs k (UhB k C t) n (iteratedComul k C t n (UhB.E k C t i)) := by
  rw [iteratedComul, UhB.lift_E, UhB.tensE, map_add, prependLeg_tmul, prependLeg_tmul,
    map_one, map_one, mul_one]

private theorem succ_F (n : ℕ) (i : I) : iteratedComul k C t (n + 1) (UhB.F k C t i) =
    headLeg k (UhB k C t) n (UhB.F k C t i) *
      tailLegs k (UhB k C t) n (iteratedComul k C t n
        (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) +
      tailLegs k (UhB k C t) n (iteratedComul k C t n (UhB.F k C t i)) := by
  rw [iteratedComul, UhB.lift_F, UhB.tensF, map_add, prependLeg_tmul, prependLeg_tmul,
    map_one, one_mul]

private theorem succ_H (n : ℕ) (i : I) : iteratedComul k C t (n + 1) (UhB.H k C t i) =
    headLeg k (UhB k C t) n (UhB.H k C t i) +
      tailLegs k (UhB k C t) n (iteratedComul k C t n (UhB.H k C t i)) := by
  rw [iteratedComul, UhB.lift_H, UhB.tensH, map_add, prependLeg_tmul, prependLeg_tmul]
  simp only [map_one, mul_one, one_mul]

/-- The recursion `Δ^(n + 1) = (id ⊗̂ Δ^(n)) ∘ Δ`. -/
theorem iteratedComul_succ (n : ℕ) (x : UhB k C t) :
    iteratedComul k C t (n + 1) x =
      Hadic.completionLift k (prependLeg k C t n (iteratedComul k C t n))
        (UhB.comul k C t x) := by
  have h : iteratedComul k C t (n + 1) =
      AlgHom.comp (Hadic.completionLift k (prependLeg k C t n (iteratedComul k C t n)))
        (UhB.comul k C t) := by
    refine UhB.hom_ext (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · rw [succ_E, AlgHom.comp_apply, UhB.comul_E, map_add]
      simp only [Hadic.tmul, Hadic.completionLift_toCompletion, prependLeg_tmul, map_one, mul_one]
    · rw [succ_F, AlgHom.comp_apply, UhB.comul_F, map_add]
      simp only [Hadic.tmul, Hadic.completionLift_toCompletion, prependLeg_tmul, map_one, one_mul]
    · rw [succ_H, AlgHom.comp_apply, UhB.comul_H, map_add]
      simp only [Hadic.tmul, Hadic.completionLift_toCompletion, prependLeg_tmul, map_one, one_mul,
        mul_one]
  rw [h, AlgHom.comp_apply]

/-- `Δ^(n)(H_i)` is the sum of the copies of `H_i` in the `n` legs. -/
theorem iteratedComul_H (n : ℕ) (i : I) :
    iteratedComul k C t n (UhB.H k C t i) =
      ∑ j : Fin n, Hadic.toCompletion k _
        (PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle j (UhB.H k C t i))) := by
  induction n with
  | zero => rw [iteratedComul_zero, UhB.counit_H, map_zero, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    rw [succ_H, ih, map_sum, Fin.sum_univ_succ, headLeg_eq]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => pure_single_succ k C t j _)
    rw [pure]
    congr 2
    funext l
    cases l using Fin.cases <;> simp

/-- `Δ^(n)(E_i)` is the sum of the tensors `K_i ⊗ ⋯ ⊗ K_i ⊗ E_i ⊗ 1 ⊗ ⋯ ⊗ 1`. -/
theorem iteratedComul_E (n : ℕ) (i : I) :
    iteratedComul k C t n (UhB.E k C t i) =
      ∑ j : Fin n, Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun l =>
        if l < j then (UhB.K k C t i : UhB k C t) else if l = j then UhB.E k C t i else 1) := by
  induction n with
  | zero => rw [iteratedComul_zero, UhB.counit_E, map_zero, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    rw [succ_E, ih, map_sum, Finset.mul_sum, Fin.sum_univ_succ, headLeg_eq]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
    · rw [pure]
      congr 2
      funext l
      cases l using Fin.cases <;> simp [Fin.succ_ne_zero]
    · rw [← pure, headLeg_mul_tailLegs, pure]
      congr 2
      funext l
      cases l using Fin.cases <;> simp [Fin.succ_pos]

/-- `Δ^(n)(F_i)` is the sum of the tensors `1 ⊗ ⋯ ⊗ 1 ⊗ F_i ⊗ K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹`. -/
theorem iteratedComul_F (n : ℕ) (i : I) :
    iteratedComul k C t n (UhB.F k C t i) =
      ∑ j : Fin n, Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun l =>
        if l < j then 1 else if l = j then UhB.F k C t i
          else (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) :=
  (iteratedComul_values n i).2.1

/-- The recursion `Δ^(n + 1) = (Δ^(n) ⊗̂ id) ∘ Δ`: the new factor can be split off on the right. -/
theorem iteratedComul_succ_right (n : ℕ) (x : UhB k C t) :
    iteratedComul k C t (n + 1) x =
      appendLeg k C t (iteratedComul k C t n) (UhB.comul k C t x) :=
  Export.iteratedComul_succ_right k C t n x

/-- The recursion `Δ^(n + 2) = (Δ ⊗̂ id) ∘ Δ^(n + 1)`: the new factor can come from the coproduct of
the first one. -/
theorem iteratedComul_succ_head (n : ℕ) (x : UhB k C t) :
    iteratedComul k C t (n + 2) x = comulHead k C t n (iteratedComul k C t (n + 1) x) :=
  Export.iteratedComul_succ_head k C t n x

/-- `Δ^(1)` is the identity. -/
theorem iteratedComul_one (x : UhB k C t) :
    iteratedComul k C t 1 x =
      Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => x) := by
  have h1 : ∀ a : (UhB k C t), (fun _ : Fin 1 => a) = Pi.mulSingle 0 a := fun a => by
    funext l
    simp [Subsingleton.elim l 0]
  rw [h1]
  change iteratedComul k C t 1 x = headLeg k (UhB k C t) 0 x
  refine AlgHom.congr_fun (UhB.hom_ext (fun i => ?_) (fun i => ?_) (fun i => ?_)) x
  · rw [succ_E, iteratedComul_zero, UhB.counit_E, map_zero, map_zero, mul_zero, add_zero]
  · rw [succ_F, iteratedComul_zero, iteratedComul_zero, UhB.counit_F, map_zero, map_zero,
      add_zero, UhB.counit_K_inv, map_one, map_one, mul_one]
  · rw [succ_H, iteratedComul_zero, UhB.counit_H, map_zero, map_zero, add_zero]

/-- `Δ^(2)` has the values of the coproduct on `E_i` and `F_i`. -/
theorem iteratedComul_two (i : I) :
    iteratedComul k C t 2 (UhB.E k C t i) =
        Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ ![UhB.E k C t i, 1]) +
          Hadic.toCompletion k _
            (PiTensorProduct.tprod k⟦X⟧ ![(UhB.K k C t i : UhB k C t), UhB.E k C t i]) ∧
      iteratedComul k C t 2 (UhB.F k C t i) =
        Hadic.toCompletion k _
            (PiTensorProduct.tprod k⟦X⟧
              ![UhB.F k C t i, (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)]) +
          Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ ![1, UhB.F k C t i]) := by
  constructor
  · rw [succ_E, iteratedComul_one, ← pure, headLeg_mul_tailLegs, headLeg_eq, pure, pure]
    congr 3 <;> funext l <;> fin_cases l <;> simp
  · rw [succ_F, iteratedComul_one, iteratedComul_one, ← pure, ← pure, headLeg_mul_tailLegs,
      tailLegs_pure, pure, pure]
    congr 3 <;> funext l <;> fin_cases l <;> simp

private theorem reduce_pure {n : ℕ} (e : Fin n → (UhB k C t)) :
    Hadic.completedPowerMap k n
        (LinearMap.id - Algebra.linearMap k⟦X⟧ (UhB k C t) ∘ₗ (UhB.counit k C t).toLinearMap)
        (pure k C t e) =
      pure k C t fun l => e l - algebraMap k⟦X⟧ (UhB k C t) (UhB.counit k C t (e l)) := by
  rw [pure, Hadic.completedPowerMap_toCompletion_tprod, pure]
  rfl

private theorem pure_eq_zero {n : ℕ} (e : Fin n → (UhB k C t)) (j : Fin n) (h : e j = 0) :
    pure k C t e = 0 := by
  rw [pure, MultilinearMap.map_coord_zero (PiTensorProduct.tprod k⟦X⟧) j h, map_zero]

/-- `δ_1 x = x - ε(x)`. -/
theorem uhDefect_one (x : UhB k C t) :
    uhDefect k C t 1 x = Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
      fun _ : Fin 1 => x - algebraMap k⟦X⟧ (UhB k C t) (UhB.counit k C t x)) := by
  rw [uhDefect, LinearMap.comp_apply, AlgHom.toLinearMap_apply, iteratedComul_one, ← pure,
    reduce_pure, pure]

/-- The defects of `1` of positive degree vanish, and that of degree zero is `1`. -/
theorem uhDefect_map_one :
    (∀ n, uhDefect k C t (n + 1) 1 = 0) ∧ uhDefect k C t 0 1 = 1 := by
  refine ⟨fun n => ?_, ?_⟩
  · rw [uhDefect, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, ← pure_one, reduce_pure]
    exact pure_eq_zero k C t _ 0 (by simp)
  · rw [uhDefect, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, ← pure_one, reduce_pure]
    congr 1
    exact funext fun l => l.elim0

/-- The defects of `H_i` vanish in every degree but one. -/
theorem uhDefect_H (n : ℕ) (hn : n ≠ 1) (i : I) : uhDefect k C t n (UhB.H k C t i) = 0 := by
  rw [uhDefect, LinearMap.comp_apply, AlgHom.toLinearMap_apply, iteratedComul_H, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← pure, reduce_pure]
  obtain ⟨l, hl⟩ : ∃ l : Fin n, l ≠ j :=
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by have := j.isLt; omega)
    exists_ne j
  exact pure_eq_zero k C t _ l (by simp [Pi.mulSingle_eq_of_ne hl])

private theorem mem_iff {x : (UhB k C t)} : x ∈ drinfeldLattice k C t ↔
    ∀ n, ∃ y, (X ^ n : k⟦X⟧) • y = uhDefect k C t n x := by
  simp [drinfeldLattice, Submodule.mem_iInf, LinearMap.mem_range]

/-- `1` lies in the lattice. -/
theorem one_mem : (1 : UhB k C t) ∈ drinfeldLattice k C t := by
  refine (mem_iff k C t).2 fun n => ?_
  cases n with
  | zero => exact ⟨uhDefect k C t 0 1, by rw [pow_zero, one_smul]⟩
  | succ n => exact ⟨0, by rw [smul_zero, (uhDefect_map_one k C t).1]⟩

/-- `h H_i` lies in the first layer: its defect of degree one is a multiple of `h`, and the
others vanish. -/
theorem X_smul_H_mem (i : I) :
    (X : k⟦X⟧) • UhB.H k C t i ∈ defectLayer k C t 1 := by
  refine (Submodule.mem_iInf _).2 fun n => ?_
  rw [Submodule.mem_comap, map_smul]
  by_cases hn : n = 1
  · subst hn
    exact ⟨_, by rw [LinearMap.lsmul_apply, max_self, pow_one]⟩
  · exact ⟨0, by rw [map_zero, uhDefect_H k C t n hn, smul_zero]⟩

private theorem exists_K_sub_one (i : I) :
    ∃ y : (UhB k C t), (UhB.K k C t i : UhB k C t) = 1 + (X : k⟦X⟧) • y := by
  obtain ⟨u, hu⟩ := UhB.exists_exp_eq_one_add_X_add (Polynomial k)
  have hs : HasSubst (UhB.cartanArg k (C.d i • t)) :=
    HasSubst.of_constantCoeff_zero' (UhB.constantCoeff_cartanArg k _)
  obtain ⟨v, hv⟩ : ∃ v, (exp (Polynomial k)).subst (UhB.cartanArg k (C.d i • t)) = 1 + X * v := by
    refine ⟨PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (C.d i • t) *
      (1 + UhB.cartanArg k (C.d i • t) * u.subst (UhB.cartanArg k (C.d i • t))), ?_⟩
    rw [hu, subst_add hs, subst_add hs, subst_mul hs, subst_pow hs, subst_X hs,
      ← coe_substAlgHom hs, map_one]
    simp only [UhB.cartanArg]
    ring
  refine ⟨UhB.cartanEval k (UhB.H k C t i) v, ?_⟩
  rw [UhB.K_eq_cartanEval, hv, map_add, map_one, map_mul, UhB.cartanEval, Hadic.seriesEval_X,
    smul_one_mul]

/-- `h E_i` lies in the lattice: its defect of degree `n` is `h (K_i - 1)^{⊗ (n-1)} ⊗ E_i`,
and `K_i - 1` is divisible by `h`. -/
theorem X_smul_E_mem (i : I) :
    (X : k⟦X⟧) • UhB.E k C t i ∈ drinfeldLattice k C t := by
  refine (mem_iff k C t).2 fun n => ?_
  rw [map_smul, uhDefect, LinearMap.comp_apply, AlgHom.toLinearMap_apply, iteratedComul_E,
    map_sum]
  cases n with
  | zero => exact ⟨_, by rw [pow_zero, one_smul]⟩
  | succ n =>
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ => ?_, zero_add]
    · obtain ⟨y, hy⟩ := exists_K_sub_one k C t i
      refine ⟨pure k C t fun l =>
        if l < Fin.last n then y - algebraMap k⟦X⟧ (UhB k C t) (UhB.counit k C t y)
          else UhB.E k C t i, ?_⟩
      rw [← pure, reduce_pure]
      have e : (fun l => (if l < Fin.last n then (UhB.K k C t i : UhB k C t)
            else if l = Fin.last n then UhB.E k C t i else 1) -
          algebraMap k⟦X⟧ (UhB k C t) (UhB.counit k C t
            (if l < Fin.last n then (UhB.K k C t i : UhB k C t)
            else if l = Fin.last n then UhB.E k C t i else 1))) =
          fun l => (if l < Fin.last n then (X : k⟦X⟧) else 1) •
            (if l < Fin.last n then y - algebraMap k⟦X⟧ (UhB k C t) (UhB.counit k C t y)
              else UhB.E k C t i) := by
        funext l
        by_cases hl : l < Fin.last n
        · simp only [if_pos hl, hy, map_add, map_one, Algebra.algebraMap_eq_smul_one, smul_sub,
            map_smul, smul_assoc]
          abel
        · simp [eq_of_le_of_not_lt l.le_last hl, UhB.counit_E]
      rw [e]
      simp only [pure]
      rw [MultilinearMap.map_smul_univ, map_smul, smul_smul]
      congr 1
      rw [Fin.prod_univ_castSucc, if_neg (lt_irrefl _), mul_one]
      simp [Fin.castSucc_lt_last, pow_succ']
    · rw [← pure, reduce_pure]
      exact pure_eq_zero k C t _ (Fin.last n)
        (by simp [not_lt.2 j.castSucc.le_last, (Fin.castSucc_lt_last j).ne'])

/-- An element of the lattice differs from its counit by a multiple of `h` as seen by every
linear form. -/
theorem dvd_of_mem {x : UhB k C t} (hx : x ∈ drinfeldLattice k C t)
    (f : UhB k C t →ₗ[k⟦X⟧] k⟦X⟧) :
    (X : k⟦X⟧) ∣ f (x - algebraMap k⟦X⟧ (UhB k C t) (UhB.counit k C t x)) := by
  obtain ⟨y, hy⟩ := (mem_iff k C t).1 hx 1
  have h := congrArg (Hadic.completedPowerForm k fun _ : Fin 1 => f) hy
  rw [uhDefect_one, Hadic.completedPowerForm_one_tprod, map_smul, pow_one, smul_eq_mul] at h
  exact ⟨_, h.symm⟩

/-- In rank one `E` is not in the lattice, so the lattice is not everything. -/
theorem E_notMem [Nontrivial k] (C : CartanDatum (Fin 1)) :
    UhB.E k C t 0 ∉ drinfeldLattice k C t := by
  intro h
  have h1 := dvd_of_mem k C t h
    ((Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ (0 : Fin 2) (1 : Fin 2)) ∘ₗ
      (UhB.rankOneRep k C t).toLinearMap)
  rw [UhB.counit_E, map_zero, sub_zero, X_dvd_iff] at h1
  simp [UhB.rankOneRep_E] at h1

/-- In rank one `H` is not in the lattice. -/
theorem H_notMem [Nontrivial k] (C : CartanDatum (Fin 1)) :
    UhB.H k C t 0 ∉ drinfeldLattice k C t := by
  intro h
  have h1 := dvd_of_mem k C t h
    ((Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ (0 : Fin 2) (0 : Fin 2)) ∘ₗ
      (UhB.rankOneRep k C t).toLinearMap)
  rw [UhB.counit_H, map_zero, sub_zero, X_dvd_iff] at h1
  simp [UhB.rankOneRep_H] at h1

/-- The defect of degree zero is the counit. -/
theorem uhDefect_zero (x : UhB k C t) :
    uhDefect k C t 0 x = algebraMap k⟦X⟧ _ (UhB.counit k C t x) := by
  have h := (uhDefect_map_one k C t).2
  rw [uhDefect, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one] at h
  rw [uhDefect, LinearMap.comp_apply, AlgHom.toLinearMap_apply, iteratedComul_zero,
    Algebra.algebraMap_eq_smul_one, map_smul, h]

/-- The `p`-th layer consists of the elements of the lattice that are divisible by `h ^ p` in the
whole algebra. -/
theorem mem_defectLayer_iff (p : ℕ) (x : UhB k C t) : x ∈ defectLayer k C t p ↔
    x ∈ drinfeldLattice k C t ∧ ∃ u, (X ^ p : k⟦X⟧) • u = x := by
  have key : x ∈ defectLayer k C t p ↔
      ∀ n, ∃ y, (X ^ max n p : k⟦X⟧) • y = uhDefect k C t n x := by
    simp [defectLayer, Submodule.mem_iInf, LinearMap.mem_range]
  rw [key]
  refine ⟨fun h => ⟨(mem_iff k C t).2 fun n => ?_, ?_⟩, fun hx n => ?_⟩
  · obtain ⟨y, hy⟩ := h n
    exact ⟨(X ^ (max n p - n) : k⟦X⟧) • y,
      by rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (le_max_left n p), hy]⟩
  · obtain ⟨y, hy⟩ := h 1
    obtain ⟨z, hz⟩ := h 0
    let Φ : Hadic.completedPower k (UhB k C t) 1 →ₗ[k⟦X⟧] (UhB k C t) :=
      Hadic.completionLinearLift k (PiTensorProduct.subsingletonEquiv
        (R := k⟦X⟧) (s := fun _ : Fin 1 => UhB k C t) 0).toLinearMap
    have h1 := congrArg Φ hy
    rw [uhDefect_one, map_smul, Hadic.completionLinearLift_toCompletion, LinearEquiv.coe_coe,
      PiTensorProduct.subsingletonEquiv_apply_tprod] at h1
    have h0 := congrArg
      (Hadic.completedPowerForm k (Fin.elim0 : Fin 0 → (UhB k C t) →ₗ[k⟦X⟧] k⟦X⟧)) hz
    rw [uhDefect_zero, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      Hadic.completedPowerForm_zero_one, smul_eq_mul, smul_eq_mul, mul_one, zero_max] at h0
    refine ⟨(X ^ (max 1 p - p) : k⟦X⟧) • Φ y +
      algebraMap k⟦X⟧ (UhB k C t) (Hadic.completedPowerForm k Fin.elim0 z), ?_⟩
    rw [smul_add, smul_smul, ← pow_add,
      Nat.add_sub_cancel' (le_max_right 1 p), h1, Algebra.smul_def, ← map_mul, h0, sub_add_cancel]
  · rcases le_total p n with hle | hle
    · rw [max_eq_left hle]; exact (mem_iff k C t).1 hx.1 n
    · obtain ⟨u, hu⟩ := hx.2
      exact ⟨uhDefect k C t n u, by rw [max_eq_right hle, ← hu, map_smul]⟩

/-- The layers start at the lattice and decrease. -/
theorem defectLayer_zero_and_anti :
    defectLayer k C t 0 = drinfeldLattice k C t ∧
      ∀ p, defectLayer k C t (p + 1) ≤ defectLayer k C t p := by
  refine ⟨Submodule.ext fun x => ?_, fun p x hx => ?_⟩
  · rw [mem_defectLayer_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, x, by rw [pow_zero, one_smul]⟩⟩
  · obtain ⟨hx, y, hy⟩ := (mem_defectLayer_iff k C t (p + 1) x).1 hx
    exact (mem_defectLayer_iff k C t p x).2
      ⟨hx, (X : k⟦X⟧) • y, by rw [smul_smul, ← pow_succ, hy]⟩

/-- In rank one `1` is not in the first layer. -/
theorem one_notMem_layer [Nontrivial k] :
    (1 : UhB k C t) ∉ defectLayer k C t 1 := by
  intro h
  obtain ⟨y, hy⟩ := ((mem_defectLayer_iff k C t 1 1).1 h).2
  have h1 := congrArg (fun z => constantCoeff (UhB.counit k C t z)) hy
  simp at h1

/-- A layer is larger than the multiples of a power of `h` in the lattice: in rank one `h H` lies
in the first layer and is `h` times no element of the lattice. -/
theorem X_smul_H_notMem_smul_lattice :
    ¬ ∃ y ∈ drinfeldLattice ℚ (CartanDatum.typeA 1) 1,
      (X : ℚ⟦X⟧) • y = (X : ℚ⟦X⟧) • UhB.H ℚ (CartanDatum.typeA 1) 1 0 := by
  rintro ⟨y, hy, e⟩
  let g : UhB ℚ (CartanDatum.typeA 1) 1 →ₗ[ℚ⟦X⟧] ℚ⟦X⟧ :=
    (Matrix.entryLinearMap ℚ⟦X⟧ ℚ⟦X⟧ (0 : Fin 2) (0 : Fin 2)) ∘ₗ
      (UhB.rankOneRep ℚ (CartanDatum.typeA 1) 1).toLinearMap
  have ec := congrArg (UhB.counit ℚ (CartanDatum.typeA 1) 1) e
  rw [map_smul, map_smul, UhB.counit_H, smul_zero, smul_eq_zero] at ec
  have ef := congrArg g e
  rw [map_smul, map_smul] at ef
  have h1 := dvd_of_mem ℚ _ 1 hy g
  rw [ec.resolve_left X_ne_zero, map_zero, sub_zero, smul_right_injective _ X_ne_zero ef,
    X_dvd_iff] at h1
  simp [g, UhB.rankOneRep_H] at h1

end Export.DrinfeldLatticeSanity

end
