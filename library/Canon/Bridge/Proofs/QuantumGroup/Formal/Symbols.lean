/-
The relations of the two presentations of the h-adic quantum group over series in a square root.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Parameter
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootMaps

/-!
# The relations of `U_√h` in the two parts of the library

The two parts of the library present `U_√h` by series over the free algebra on the same symbols, ordered
differently.  The reordering takes the relations of `Canon.FormalQuantumGroup` at `ℏ = X ^ 2`
to the relators of `QuantumGroup.UhB` at `t = X / 2`, and every relator arises so.

## Main definitions

* `Bridge.UhFormal.symbols`, `Bridge.UhFormal.symbolsInv`: the reordering of the symbols.
* `Bridge.UhFormal.seriesMk`: the class in `U_√h` of a series over the other part of the library's symbols.

## Main statements

* `Bridge.UhFormal.seriesMk_squareParameter_rel`: the other part of the library's relations hold in `U_√h`.
* `Bridge.UhFormal.exists_rel_of_mem_relators`: every relator is one of them.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup

namespace Bridge.UhFormal

open QuantumGroup (CartanDatum UhB UhSqrt)
open QuantumGroup.UhB (Pre preE preF preH preCartan preSerre relators)

variable {I : Type*} (k : Type*) [Field k] [CharZero k] [Algebra ℚ k] (C : CartanDatum I)

/-- The quantum group `U_√h` as the member of the family of h-adic quantum groups at `X / 2`. -/
abbrev U : Type _ := UhB k C (UhSqrt.parameter k)

variable {k}

variable (I k) in
/-- The symbols of the other part of the library as those of this one. -/
def symbols : Free I k →ₐ[k] FreeAlgebra k (I ⊕ I ⊕ I) :=
  FreeAlgebra.lift k (Sum.elim (fun i => FreeAlgebra.ι k (Sum.inr (Sum.inr i)))
    (Sum.elim (fun i => FreeAlgebra.ι k (Sum.inl i))
      fun i => FreeAlgebra.ι k (Sum.inr (Sum.inl i))))

variable (I k) in
/-- The symbols of this library as those of the other one. -/
def symbolsInv : FreeAlgebra k (I ⊕ I ⊕ I) →ₐ[k] Free I k :=
  FreeAlgebra.lift k (Sum.elim freeE (Sum.elim freeF freeH))

omit [CharZero k] [Algebra ℚ k] in
@[simp]
theorem symbols_freeH (i : I) :
    symbols I k (freeH i) = FreeAlgebra.ι k (Sum.inr (Sum.inr i)) := by
  simp [symbols, freeH]

omit [CharZero k] [Algebra ℚ k] in
@[simp]
theorem symbols_freeE (i : I) : symbols I k (freeE i) = FreeAlgebra.ι k (Sum.inl i) := by
  simp [symbols, freeE]

omit [CharZero k] [Algebra ℚ k] in
@[simp]
theorem symbols_freeF (i : I) :
    symbols I k (freeF i) = FreeAlgebra.ι k (Sum.inr (Sum.inl i)) := by
  simp [symbols, freeF]

omit [CharZero k] [Algebra ℚ k] in
/-- The reorderings are inverse to each other. -/
theorem symbolsInv_comp_symbols :
    (symbolsInv I k).comp (symbols I k) = AlgHom.id k (Free I k) :=
  FreeAlgebra.hom_ext (funext fun x => by
    rcases x with i | i | i <;> simp [symbols, symbolsInv, freeH, freeE, freeF])

/-- The class in `U_√h` of a series over the symbols of the other part of the library. -/
def seriesMk : PowerSeries (Free I k) →+* U k C :=
  (QuantumGroup.UhB.mk k C (UhSqrt.parameter k)).comp
    (PowerSeries.map (symbols I k : Free I k →+* FreeAlgebra k (I ⊕ I ⊕ I)))

omit [CharZero k] in
/-- The class of the variable. -/
theorem seriesMk_X : seriesMk C (X : PowerSeries (Free I k)) = (X : k⟦X⟧) • (1 : U k C) := by
  rw [seriesMk, RingHom.comp_apply, map_X, QuantumGroup.UhB.mk_X]

variable {C}

omit [CharZero k] [Algebra ℚ k] in
/-- The reordering on a constant series. -/
theorem map_symbols_squareParameter_C (x : Free I k) :
    PowerSeries.map (symbols I k : Free I k →+* FreeAlgebra k (I ⊕ I ⊕ I))
        (Canon.HAdic.squareParameter (k := k) (PowerSeries.C x)) =
      PowerSeries.C (symbols I k x) := by
  rw [Canon.HAdic.squareParameter_C, map_C]
  rfl

/-- The reordering takes the commutator series to the Cartan series. -/
theorem map_symbols_kRatio (i : I) :
    PowerSeries.map (symbols I k : Free I k →+* FreeAlgebra k (I ⊕ I ⊕ I))
        (Canon.HAdic.squareParameter (k := k) (kRatio (k := k) (scaling k C) i (freeH i))) =
      preCartan k i (QuantumGroup.UhB.cartanSeries k (C.d i • UhSqrt.parameter k)) := by
  have h := mapAlgHom_kRatio (scaling k C) (Polynomial.aeval (freeH (k := k) i)) i Polynomial.X
  rw [Polynomial.aeval_X] at h
  rw [← h, ← Canon.HAdic.mapAlgHom_squareParameter, squareParameter_kRatio, preCartan,
    mapAlgHom_apply, ← RingHom.comp_apply, ← PowerSeries.map_comp]
  congr 2
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp
  · simp

/-- The reordering takes a Serre element to the Serre relator. -/
theorem map_symbols_serre (i j : I) (x : I → Free I k) :
    PowerSeries.map (symbols I k : Free I k →+* FreeAlgebra k (I ⊕ I ⊕ I))
      (Canon.HAdic.squareParameter (k := k)
        (serre (scaling k C) C.cartan (fun l => PowerSeries.C (x l)) i j)) =
      preSerre k (UhSqrt.parameter k) C i j (PowerSeries.C (symbols I k (x i)))
        (PowerSeries.C (symbols I k (x j))) := by
  have hs : ∀ r : k⟦X⟧, PowerSeries.map
      (symbols I k : Free I k →+* FreeAlgebra k (I ⊕ I ⊕ I))
      (Canon.HAdic.squareParameter (k := k) (scalarSeries r)) =
      QuantumGroup.UhB.preScalar k (Canon.HAdic.squareParameter (k := k) r) := fun r => by
    ext n
    by_cases hn : Even n <;>
      simp [scalarSeries, QuantumGroup.UhB.preScalar, Canon.HAdic.coeff_squareParameter, hn]
  have hq : ∀ n l : ℕ, Canon.HAdic.squareParameter (k := k)
      (Canon.qBinom (q (scaling k C) i) n l) =
        QuantumGroup.qBinomial (QuantumGroup.UhB.q k (UhSqrt.parameter k) ^ C.d i) n l := by
    intro n l
    rw [QuantumGroup.otherQBinom_eq]
    change (Canon.HAdic.squareParameter (k := k) (A := k)).toRingHom _ = _
    rw [QuantumGroup.map_qBinomial]
    congr 1
    exact Units.ext (squareParameter_q C i)
  simp only [serre, preSerre, map_sum, map_mul, map_pow, map_neg, map_one,
    map_symbols_squareParameter_C, hs, hq, CartanDatum.serreExp]

/-- Every relation of the other part of the library holds in `U_√h`. -/
theorem seriesMk_squareParameter_rel {r : PowerSeries (Free I k)}
    (hr : Rel (scaling k C) C.cartan r) :
    seriesMk C (Canon.HAdic.squareParameter (k := k) r) = 0 := by
  classical
  rw [seriesMk, RingHom.comp_apply]
  refine QuantumGroup.UhB.mk_eq_zero_of_mem_relators k C _ ?_
  cases hr with
  | H_H i j =>
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, j, ?_⟩)))))
    simp [map_symbols_squareParameter_C, preH]
  | H_E i j =>
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, ?_⟩)))))
    rw [map_symbols_squareParameter_C]
    simp [preH, preE, Int.cast_smul_eq_zsmul]
  | H_F i j =>
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, ?_⟩))))
    rw [map_symbols_squareParameter_C]
    simp [preH, preF, Int.cast_smul_eq_zsmul]
  | E_F i j =>
    by_cases hij : i = j
    · subst hij
      refine Or.inl (Or.inl (Or.inl (Or.inr ⟨i, ?_⟩)))
      rw [if_pos rfl, map_sub, map_sub, map_symbols_squareParameter_C, map_symbols_kRatio]
      simp [preE, preF]
    · refine Or.inl (Or.inl (Or.inr ⟨i, j, hij, ?_⟩))
      rw [if_neg hij, sub_zero, map_symbols_squareParameter_C]
      simp [preE, preF]
  | serre_E i j h =>
    refine Or.inl (Or.inr ⟨i, j, h, ?_⟩)
    rw [map_symbols_serre]
    simp [preE]
  | serre_F i j h =>
    refine Or.inr ⟨i, j, h, ?_⟩
    rw [map_symbols_serre]
    simp [preF]

/-- Every relator of `U_√h` is a relation of the other part of the library at `ℏ = X ^ 2`. -/
theorem exists_rel_of_mem_relators {r : Pre k I}
    (hr : r ∈ relators k (UhSqrt.parameter k) C) :
    ∃ r', Rel (scaling k C) C.cartan r' ∧
      PowerSeries.map (symbolsInv I k : FreeAlgebra k (I ⊕ I ⊕ I) →+* Free I k) r =
        Canon.HAdic.squareParameter (k := k) r' := by
  classical
  suffices ∃ r', Rel (scaling k C) C.cartan r' ∧
      r = PowerSeries.map (symbols I k : Free I k →+* FreeAlgebra k (I ⊕ I ⊕ I))
        (Canon.HAdic.squareParameter (k := k) r') by
    obtain ⟨r', hr', rfl⟩ := this
    refine ⟨r', hr', ?_⟩
    ext n
    simp only [coeff_map, RingHom.coe_coe]
    exact DFunLike.congr_fun (symbolsInv_comp_symbols (I := I) (k := k)) _
  rcases hr with
    (((((⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩) |
    ⟨i, j, hij, rfl⟩) | ⟨i, j, hij, rfl⟩
  · refine ⟨_, Rel.H_H i j, ?_⟩
    simp [map_symbols_squareParameter_C, preH]
  · refine ⟨_, Rel.H_E i j, ?_⟩
    rw [map_symbols_squareParameter_C]
    simp [preH, preE, Int.cast_smul_eq_zsmul]
  · refine ⟨_, Rel.H_F i j, ?_⟩
    rw [map_symbols_squareParameter_C]
    simp [preH, preF, Int.cast_smul_eq_zsmul]
  · refine ⟨_, Rel.E_F i i, ?_⟩
    rw [if_pos rfl, map_sub, map_sub, map_symbols_squareParameter_C, map_symbols_kRatio]
    simp [preE, preF]
  · refine ⟨_, Rel.E_F i j, ?_⟩
    rw [if_neg hij, sub_zero, map_symbols_squareParameter_C]
    simp [preE, preF]
  · refine ⟨_, Rel.serre_E i j hij, ?_⟩
    rw [map_symbols_serre]
    simp [preE]
  · refine ⟨_, Rel.serre_F i j hij, ?_⟩
    rw [map_symbols_serre]
    simp [preF]

end Bridge.UhFormal
