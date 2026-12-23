/-
Rescaled triples and the Kostant slices of the Jordan blocks.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Slice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearKilling

/-!
# Rescaled triples and the slice of a Jordan block

A principal triple stays principal when `e` is multiplied by `c ≠ 0` and `f` by `c⁻¹`.  For
`SL_{m+1}` this absorbs the factor between the Killing and the trace form, so the trace forms of
the sums of the Jordan block and the traceless commutant of its partner are a Kostant slice.

## Main results

* `ComplexAlgebraicGroup.IsPrincipalSl2Triple.rescale`: rescaling a principal triple.
* `ComplexAlgebraicGroup.isKostantSlice_jordan`: the slice of the Jordan block, by the trace form.
* `ComplexAlgebraicGroup.isKostantSlice_specialLinear_two`,
  `ComplexAlgebraicGroup.isKostantSlice_specialLinear_three`: the slices of `SL₂` and `SL₃`.
-/

noncomputable section

open HopfAlgebra Matrix

/-- An `𝔰𝔩₂`-triple stays one when `e` and `f` are rescaled inversely. -/
theorem IsSl2Triple.rescale {R L : Type*} [Field R] [LieRing L] [LieAlgebra R L] {h e f : L}
    (ht : IsSl2Triple h e f) {c : R} (hc : c ≠ 0) : IsSl2Triple h (c • e) (c⁻¹ • f) where
  h_ne_zero := ht.h_ne_zero
  lie_e_f := by rw [smul_lie, lie_smul, ht.lie_e_f, smul_smul, mul_inv_cancel₀ hc, one_smul]
  lie_h_e_nsmul := by rw [lie_smul, ht.lie_h_e_nsmul, smul_comm]
  lie_h_f_nsmul := by rw [lie_smul, ht.lie_h_f_nsmul, smul_neg, smul_comm]

namespace ComplexAlgebraicGroup

variable {G : ComplexAlgebraicGroup}

/-- A principal triple stays one when `e` and `f` are rescaled inversely. -/
theorem IsPrincipalSl2Triple.rescale {e h f : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f)
    {c : ℂ} (hc : c ≠ 0) : IsPrincipalSl2Triple (c • e) h (c⁻¹ • f) :=
  ⟨hehf.1.rescale hc, by rw [map_smul, LinearMap.ker_smul _ _ hc]; exact hehf.2⟩

/-- The members of a Slodowy slice. -/
theorem mem_slodowySlice {e h f : G.LieAlg} (ht : IsSl2Triple h e f) {x : G.LieAlg} :
    x ∈ slodowySlice ht ↔ ⁅f, x - e⁆ = 0 := by
  rw [slodowySlice, AffineSubspace.mem_mk', LinearMap.mem_ker, LieAlgebra.ad_apply, vsub_eq_sub]

open SpecialLinearLie in
/-- The trace forms of the sums of the Jordan block of `SL_{m+1}` and a traceless matrix that
commutes with the lower member of its triple form a Kostant slice. -/
theorem isKostantSlice_jordan {m : ℕ} (hm : 0 < m) :
    @IsKostantSlice (specialLinear (m + 1)) (traceDual '' {M |
      (M - jordan (m + 1)).trace = 0 ∧ Commute (lower (m + 1)) (M - jordan (m + 1))}) := by
  obtain ⟨e, h, f, he, -, hf, ht, hreg, -⟩ := exists_jordanTriple hm
  have hP : IsPrincipalSl2Triple e h f := ⟨ht, hreg⟩
  let k : ℂ := 2 * ((m + 1 : ℕ) : ℂ)
  have hk : k ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 m.succ_ne_zero)
  refine ⟨isSemisimple (m + 1), _, h, _, hP.rescale (inv_ne_zero hk), ?_⟩
  let inst := isSemisimple (m + 1)
  ext ν
  constructor
  · rintro ⟨M, ⟨hM, hc⟩, rfl⟩
    obtain ⟨v, hv⟩ := exists_mat_eq hM
    refine ⟨k⁻¹ • e + k⁻¹ • v, (mem_slodowySlice _).2 ?_, ?_⟩
    · have hfv : ⁅f, v⁆ = 0 := mat_injective (by
        rw [mat_lie, hf, hv, hc.eq, sub_self, map_zero])
      rw [add_sub_cancel_left, inv_inv, smul_lie, lie_smul, hfv, smul_zero, smul_zero]
    · rw [killingForm_eq_traceDual, map_add, map_smul, map_smul, ← smul_add, he, hv,
        smul_smul, mul_inv_cancel₀ hk, one_smul, add_sub_cancel]
  · rintro ⟨x, hx, rfl⟩
    have hx' := (mem_slodowySlice _).1 hx
    rw [inv_inv, smul_lie, smul_eq_zero, or_iff_right hk] at hx'
    have hM : k • mat x - jordan (m + 1) = k • mat (x - k⁻¹ • e) := by
      rw [map_sub, map_smul, he, smul_sub, smul_smul, mul_inv_cancel₀ hk, one_smul]
    refine ⟨k • mat x, ⟨?_, ?_⟩, (killingForm_eq_traceDual x).symm⟩
    · rw [hM, Matrix.trace_smul, trace_mat, smul_zero]
    · rw [hM]
      have h0 := congrArg mat hx'
      rw [mat_lie, hf, map_zero, sub_eq_zero] at h0
      exact (show Commute _ _ from h0).smul_right k

open SpecialLinearLie in
/-- The trace forms of the matrices `(0 1; t 0)` form a Kostant slice of `SL₂`. -/
theorem isKostantSlice_specialLinear_two :
    @IsKostantSlice (specialLinear 2) (Set.range fun t : ℂ ↦ traceDual !![0, 1; t, 0]) := by
  have hJ : jordan (1 + 1) = !![0, 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jordan]
  have hL : lower (1 + 1) = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [lower]
  convert isKostantSlice_jordan one_pos using 1
  refine (Set.range_comp traceDual fun t : ℂ ↦ !![0, 1; t, 0]).trans ?_
  rw [hJ, hL]
  congr 1
  ext M
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨by simp [Matrix.trace_fin_two], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨ht, hc⟩
    refine ⟨M 1 0, ?_⟩
    have h00 := congrFun₂ hc.eq 0 0
    have h10 := congrFun₂ hc.eq 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] at ht h00 h10
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind

open SpecialLinearLie in
/-- The trace forms of the matrices `(0 1 0; p 0 1; q p 0)` form a Kostant slice of `SL₃`. -/
theorem isKostantSlice_specialLinear_three :
    IsKostantSlice (G := specialLinear 3) (Set.range fun p : ℂ × ℂ ↦
      traceDual !![0, 1, 0; p.1, 0, 1; p.2, p.1, 0]) := by
  have hJ : jordan (2 + 1) = !![0, 1, 0; 0, 0, 1; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jordan]
  have hL : lower (2 + 1) = !![0, 0, 0; 2, 0, 0; 0, 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lower] <;> norm_num
  convert isKostantSlice_jordan (m := 2) two_pos using 1
  refine (Set.range_comp traceDual
    fun p : ℂ × ℂ ↦ !![0, 1, 0; p.1, 0, 1; p.2, p.1, 0]).trans ?_
  rw [hJ, hL]
  congr 1
  ext M
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨by simp [Matrix.trace_fin_three], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_three]; try ring)
  · rintro ⟨ht, hc⟩
    refine ⟨(M 1 0, M 2 0), ?_⟩
    have c := congrFun₂ hc.eq
    have c00 := c 0 0
    have c01 := c 0 1
    have c10 := c 1 0
    have c11 := c 1 1
    have c20 := c 2 0
    have c21 := c 2 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace_fin_three]
      at ht c00 c01 c10 c11 c20 c21
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind

end ComplexAlgebraicGroup

end
