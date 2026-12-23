import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeExpansion
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The dual of a finite semifree module

A semifree module on finitely many generators has a dual on the same generators in the opposite
degrees and ranks: the differential is the transpose, with the Koszul signs that make the
evaluation a chain map.

## Main definitions and results

* `DerivedGeometry.SemifreeModule.dual M`: the dual module.
* `DerivedGeometry.SemifreeModule.exists_evaluation`: the evaluation.
-/

universe v u

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- Congruent exponents give the same sign. -/
theorem negOnePow_eq_of_zmod {m n : ℤ} (h : (m : ZMod 2) = n) :
    (m.negOnePow : ℤ) = (n.negOnePow : ℤ) := by
  rw [(Int.negOnePow_eq_iff m n).2 (even_iff_two_dvd.2
    ((ZMod.intCast_eq_intCast_iff_dvd_sub n m 2).1 h.symm))]

section Dual

variable (M : SemifreeModule R.obj)

/-- The sign of the entry from `j` to `i` of the dual differential. -/
def dualSign (j i : M.basis) : ℤ :=
  ((M.degree j * (M.degree i + 1) + 1).negOnePow : ℤ)

variable [Fintype M.basis]

/-- The coefficient of the differential of a combination of finitely many generators. -/
theorem extendD_apply_fintype {ι : Type u} [Fintype ι] (δ : ι → (ι →₀ R.obj.carrier))
    (x : ι →₀ R.obj.carrier) (l : ι) :
    extendD R.obj δ x l = R.obj.d (x l) + ∑ i, Twist.twist R.obj (x i) * δ i l := by
  classical
  conv_lhs => rw [← Finsupp.univ_sum_single x, map_sum, Finsupp.finsetSum_apply]
  simp only [extendD_single, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib]
  rw [Finset.sum_eq_single l (fun i _ h => Finsupp.single_eq_of_ne h.symm)
    fun h => absurd (Finset.mem_univ l) h, Finsupp.single_eq_same]

/-- The dual of a semifree module on finitely many generators. -/
noncomputable def dual : SemifreeModule R.obj where
  basis := M.basis
  degree i := -M.degree i
  rank i := Finset.univ.sup M.rank - M.rank i
  differential j := Finsupp.equivFunOnFinite.symm fun i => M.dualSign j i • M.differential i j
  differential_mem j i := by
    refine zsmul_mem ?_ _
    have e : -M.degree j - 1 - -M.degree i = M.degree i - 1 - M.degree j := by ring
    rw [e]
    exact M.differential_mem i j
  rank_lt j i h := by
    have h' : M.differential i j ≠ 0 := fun e => h (by
      change M.dualSign j i • M.differential i j = 0
      rw [e, smul_zero])
    have := M.rank_lt i j h'
    have := Finset.le_sup (f := M.rank) (Finset.mem_univ i)
    omega
  differential_sq j := by
    ext l
    refine (extendD_apply_fintype _ _ l).trans ?_
    have hsq : R.obj.d (M.differential l j) +
        ∑ i, Twist.twist R.obj (M.differential l i) * M.differential i j = 0 :=
      (extendD_apply_fintype M.differential (M.differential l) j).symm.trans
        (DFunLike.congr_fun (M.differential_sq l) j)
    change R.obj.d (M.dualSign j l • M.differential l j) +
      ∑ i, Twist.twist R.obj (M.dualSign j i • M.differential i j) *
        (M.dualSign i l • M.differential l i) = 0
    refine Eq.trans ?_ ((congrArg (M.dualSign j l • ·) hsq).trans (smul_zero _))
    rw [smul_add, map_zsmul, Finset.smul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul, Twist.twist_apply (M.differential_mem i j),
      Twist.twist_apply (M.differential_mem l i), smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_smul,
      R.property (M.differential_mem i j) (M.differential_mem l i), smul_smul, smul_smul]
    refine congrArg (· • _) ?_
    simp only [dualSign, ← Units.val_mul, ← Int.negOnePow_add]
    refine negOnePow_eq_of_zmod ?_
    push_cast
    generalize (M.degree i : ZMod 2) = a
    generalize (M.degree j : ZMod 2) = b
    generalize (M.degree l : ZMod 2) = c
    revert a b c
    decide

@[simp] theorem dual_degree (i : M.basis) : M.dual.degree i = -M.degree i := rfl

theorem dual_differential (j i : M.basis) :
    M.dual.differential j i = M.dualSign j i • M.differential i j := rfl

open Classical in
/-- The evaluation of the dual on the module, as a map of the pair into the unit. -/
theorem exists_evaluation :
    ∃ g : MultilinearMap (𝟙 R.obj) (fun a => (![M.dual, M] a).toDGModule)
        (Finset.univ : Finset (Fin 2)) (SemifreeModule.unit R.obj).toDGModule,
      ∀ i : Gens ![M.dual, M] Finset.univ, g.toFun (genTuple i) =
        if (i ⟨0, Finset.mem_univ _⟩ : M.basis) = (i ⟨1, Finset.mem_univ _⟩ : M.basis) then
          ((SemifreeModule.unit R.obj).gen PUnit.unit).val else 0 := by
  let e₀ := ((SemifreeModule.unit R.obj).gen PUnit.unit).val
  let w : Gens ![M.dual, M] (Finset.univ : Finset (Fin 2)) →
      (SemifreeModule.unit R.obj).toDGModule.carrier := fun i =>
    if (i ⟨0, Finset.mem_univ _⟩ : M.basis) = (i ⟨1, Finset.mem_univ _⟩ : M.basis) then e₀ else 0
  refine exists_multilinearMap (M := ![M.dual, M]) (𝟙 R.obj) Finset.univ _ w (fun i => ?_)
    fun f hf hw i => ?_
  · simp only [w]
    split
    · next h =>
      have e : ∑ a : ↥(Finset.univ : Finset (Fin 2)), (![M.dual, M] a.1).degree (i a) = 0 := by
        rw [Finset.sum_coe_sort_eq_attach, show (Finset.univ : Finset (Fin 2)).attach =
          {⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩} by decide,
          Finset.sum_pair (by decide)]
        exact (congrArg (fun z => -M.degree z + M.degree _) h).trans (neg_add_cancel _)
      rw [e]
      exact ((SemifreeModule.unit R.obj).gen PUnit.unit).mem
    · exact zero_mem _
  let j₀ : M.basis := i ⟨0, Finset.mem_univ _⟩
  let i₀ : M.basis := i ⟨1, Finset.mem_univ _⟩
  have hval : ∀ (y : ∀ a, ((![M.dual, M] a).toDGModule).Homog) (p q : M.basis),
      y 0 = M.dual.gen p → y 1 = M.gen q → f y = if p = q then e₀ else 0 := by
    intro y p q h0 h1
    let g : Gens ![M.dual, M] (Finset.univ : Finset (Fin 2)) := fun a =>
      Fin.cases (motive := fun c => (![M.dual, M] c).basis) p
        (Fin.cases (motive := fun c : Fin 1 => (![M.dual, M] c.succ).basis) q fun c => c.elim0) a.1
    refine (hf.congr fun a ha => ?_).trans (hw g)
    rw [genTuple_of_mem g (Finset.mem_univ a)]
    clear ha
    revert a
    refine Fin.cases h0 fun a => ?_
    exact Fin.cases h1 (fun a => a.elim0) a
  have hd₀ : (SemifreeModule.unit R.obj).toDGModule.d e₀ = 0 :=
    ((SemifreeModule.unit R.obj).d_gen PUnit.unit).trans rfl
  have hwz : (SemifreeModule.unit R.obj).toDGModule.d (w i) = 0 := by
    simp only [w]
    split
    exacts [hd₀, map_zero _]
  rw [hwz, Fin.sum_univ_two]
  have x0 : genTuple i 0 = M.dual.gen j₀ := genTuple_of_mem i (Finset.mem_univ _)
  have x1 : genTuple i 1 = M.gen i₀ := genTuple_of_mem i (Finset.mem_univ _)
  have hb0 : (genTuple i 0).boundary = ⟨-M.degree j₀ - 1, M.dual.differential j₀,
      fun b => M.dual.differential_mem j₀ b⟩ := by
    rw [x0]
    exact DGModule.Homog.ext rfl (M.dual.d_gen j₀)
  have hb1 : (genTuple i 1).boundary = ⟨M.degree i₀ - 1, M.differential i₀,
      fun b => M.differential_mem i₀ b⟩ := by
    rw [x1]
    exact DGModule.Homog.ext rfl (M.d_gen i₀)
  rw [hb0, hb1]
  have hk0 : ∀ l : M.basis, f (DGModule.slot (genTuple i) 0 (M.dual.gen l)) =
      if l = i₀ then e₀ else 0 := fun l =>
    hval _ l i₀ (Function.update_self _ _ _)
      ((Function.update_of_ne (by decide) _ _).trans x1)
  have hk1 : ∀ l : M.basis, f (DGModule.slot (genTuple i) 1 (M.gen l)) =
      if j₀ = l then e₀ else 0 := fun l =>
    hval _ j₀ l ((Function.update_of_ne (by decide) _ _).trans x0) (Function.update_self _ _ _)
  have hB0 : ∀ δ : Fin 2 → ℤ, before (Finset.univ : Finset (Fin 2)) 0 δ = 0 := fun δ => by
    rw [before, Fin.sum_univ_two]
    simp
  have hB1 : ∀ δ : Fin 2 → ℤ, before (Finset.univ : Finset (Fin 2)) 1 δ = δ 0 := fun δ => by
    rw [before, Fin.sum_univ_two]
    simp
  let P : Fin 2 → SemifreeModule R.obj := ![M.dual, M]
  let : Fintype (P 0).basis := ‹Fintype M.basis›
  let : Fintype (P 1).basis := ‹Fintype M.basis›
  have E0 := hf.apply_slot_finsupp (M := P) (a := 0) (Finset.mem_univ 0) (genTuple i)
    (n := -M.degree j₀ - 1) (M.dual.differential j₀) fun b => M.dual.differential_mem j₀ b
  have E1 := hf.apply_slot_finsupp (M := P) (a := 1) (Finset.mem_univ 1) (genTuple i)
    (n := M.degree i₀ - 1) (M.differential i₀) fun b => M.differential_mem i₀ b
  have T0 := E0.trans (Finset.sum_eq_single (M := (SemifreeModule.unit R.obj).toDGModule.carrier)
    i₀ (fun l _ h => by erw [hk0 l, if_neg h, smul_zero, smul_zero])
    fun h => absurd (Finset.mem_univ _) h)
  have T1 := E1.trans (Finset.sum_eq_single (M := (SemifreeModule.unit R.obj).toDGModule.carrier)
    j₀ (fun l _ h => by erw [hk1 l, if_neg (Ne.symm h), smul_zero, smul_zero])
    fun h => absurd (Finset.mem_univ _) h)
  erw [T0, T1, hk0 i₀, hk1 j₀, if_pos rfl, if_pos rfl]
  simp only [hB0, hB1, x0]
  change (0 : (SemifreeModule.unit R.obj).toDGModule.carrier) =
    ((0 : ℤ).negOnePow : ℤ) • ((((-M.degree j₀ - 1 - -M.degree i₀) * (0 + 0)).negOnePow : ℤ) •
      ((M.dualSign j₀ i₀ • M.differential i₀ j₀) • e₀)) +
    ((-M.degree j₀).negOnePow : ℤ) •
      ((((M.degree i₀ - 1 - M.degree j₀) * (-M.degree j₀ + 0)).negOnePow : ℤ) •
        (M.differential i₀ j₀ • e₀))
  rw [smul_assoc (M.dualSign j₀ i₀), smul_smul, smul_smul, smul_smul, ← add_smul]
  refine Eq.symm (smul_eq_zero_of_left (M₀ := ℤ) ?_ _)
  simp only [dualSign, Int.negOnePow_zero, mul_zero, add_zero, Units.val_one, one_mul]
  rw [← Units.val_mul, ← Int.negOnePow_add,
    show ((M.degree j₀ * (M.degree i₀ + 1) + 1).negOnePow : ℤ) =
      -((M.degree j₀ * (M.degree i₀ + 1)).negOnePow : ℤ) by
        rw [Int.negOnePow_succ, Units.val_neg]]
  refine neg_add_eq_zero.2 (negOnePow_eq_of_zmod ?_)
  push_cast
  generalize (M.degree i₀ : ZMod 2) = a
  generalize (M.degree j₀ : ZMod 2) = b
  revert a b
  decide

end Dual

end DerivedGeometry.SemifreeModule
