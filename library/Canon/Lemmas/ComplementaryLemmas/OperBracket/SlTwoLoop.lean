import Canon.Lemmas.ComplementaryLemmas.OperBracket.Loop
import Canon.Lemmas.Lie.Sl2Chevalley
import Canon.Lemmas.LieAlgebra.Classification.TraceForm

/-!
The loop algebra `𝔰𝔩₂((t))` in the coordinates `a h + b e + c f`: the bracket, `d/dt`, the residue
pairing of the trace form, and the level set `f + 𝔟((t))` of the opers.
-/

noncomputable section

namespace ComplementaryLemmas.OperBracket.SlTwo

open LieAlgebra TensorProduct LieAlgebra.SpecialLinear Sl2Chevalley GelfandDickey
open LaurentSeries (derivative)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k]

theorem form_apply (x y : sl (Fin 2) k) : (sl (Fin 2) k).matrixTraceForm x y =
    x.1 0 0 * y.1 0 0 + x.1 0 1 * y.1 1 0 + (x.1 1 0 * y.1 0 1 + x.1 0 0 * y.1 0 0) := by
  rw [LieSubalgebra.matrixTraceForm_apply, Matrix.trace_fin_two, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, val_one_one, val_one_one, neg_mul_neg]

/-- The element `a h + b e + c f` of `𝔰𝔩₂((t))`. -/
def comb (a b c : LaurentSeries k) : formalLoopAlgebra k (sl (Fin 2) k) :=
  a ⊗ₜ h k + b ⊗ₜ e k + c ⊗ₜ f k

theorem exists_comb (u : formalLoopAlgebra k (sl (Fin 2) k)) : ∃ a b c, u = comb a b c := by
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, 0, by simp [comb]⟩
  | add u v hu hv =>
    obtain ⟨a, b, c, rfl⟩ := hu
    obtain ⟨a', b', c', rfl⟩ := hv
    exact ⟨a + a', b + b', c + c', by simp only [comb, TensorProduct.add_tmul]; abel⟩
  | tmul r z =>
    refine ⟨z.1 0 0 • r, z.1 0 1 • r, z.1 1 0 • r, ?_⟩
    conv_lhs => rw [decomp k z]
    simp only [comb, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    abel

theorem smul_comb (α a b c : LaurentSeries k) : α • comb a b c = comb (α * a) (α * b) (α * c) := by
  simp only [comb, smul_add, TensorProduct.smul_tmul', smul_eq_mul]

theorem loopDeriv_comb (a b c : LaurentSeries k) : loopDeriv k _ (comb a b c) =
    comb (derivative k a) (derivative k b) (derivative k c) := by
  simp only [comb, map_add, loopDeriv_tmul]

theorem coeff_two_mul (x : LaurentSeries k) (n : ℤ) : (2 * x).coeff n = 2 * x.coeff n := by
  rw [two_mul, two_mul, HahnSeries.coeff_add]

/-- `Res tr((a h + b e + c f)(a' h + b' e + c' f)) = Res (2aa' + bc' + cb')`. -/
theorem res_comb (a b c a' b' c' : LaurentSeries k) :
    loopResidueForm k (sl (Fin 2) k).matrixTraceForm (comb a b c) (comb a' b' c') =
      (2 * (a * a') + (b * c' + c * b')).coeff (-1) := by
  have hhh : (sl (Fin 2) k).matrixTraceForm (h k) (h k) = 2 := by
    rw [form_apply]; simp [h, val_singleSubSingle]; norm_num
  have hee : (sl (Fin 2) k).matrixTraceForm (e k) (e k) = 0 := by
    rw [form_apply]; simp [e, val_single]
  have hef : (sl (Fin 2) k).matrixTraceForm (e k) (f k) = 1 := by
    rw [form_apply]; simp [e, f, val_single]
  have heh : (sl (Fin 2) k).matrixTraceForm (e k) (h k) = 0 := by
    rw [form_apply]; simp [e, h, val_single, val_singleSubSingle]
  have hfe : (sl (Fin 2) k).matrixTraceForm (f k) (e k) = 1 := by
    rw [form_apply]; simp [e, f, val_single]
  have hff : (sl (Fin 2) k).matrixTraceForm (f k) (f k) = 0 := by
    rw [form_apply]; simp [f, val_single]
  have hfh : (sl (Fin 2) k).matrixTraceForm (f k) (h k) = 0 := by
    rw [form_apply]; simp [f, h, val_single, val_singleSubSingle]
  have hhe : (sl (Fin 2) k).matrixTraceForm (h k) (e k) = 0 := by
    rw [form_apply]; simp [e, h, val_single, val_singleSubSingle]
  have hhf : (sl (Fin 2) k).matrixTraceForm (h k) (f k) = 0 := by
    rw [form_apply]; simp [f, h, val_single, val_singleSubSingle]
  simp only [comb, map_add, LinearMap.add_apply, loopResidueForm_tmul, hee, hef, heh, hfe, hff,
    hfh, hhe, hhf, hhh, mul_zero, mul_one, add_zero, zero_add, HahnSeries.coeff_add, coeff_two_mul]
  ring

theorem derivative_two : derivative k (2 : LaurentSeries k) = 0 := by
  rw [← map_ofNat (HahnSeries.C : k →+* LaurentSeries k) 2, HahnSeries.C_apply,
    LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  simp

theorem coeff_derivative_neg_one (x : LaurentSeries k) : (derivative k x).coeff (-1) = 0 := by
  rw [coeff_derivative]
  simp

theorem res_smul (α : LaurentSeries k) (u v : formalLoopAlgebra k (sl (Fin 2) k)) :
    loopResidueForm k (sl (Fin 2) k).matrixTraceForm (α • u) v =
      loopResidueForm k (sl (Fin 2) k).matrixTraceForm u (α • v) := by
  obtain ⟨a, b, c, rfl⟩ := exists_comb u
  obtain ⟨a', b', c', rfl⟩ := exists_comb v
  rw [smul_comb, smul_comb, res_comb, res_comb]
  congr 1
  ring

attribute [local instance 2000] LieRingModule.toBracket

theorem lie_comb (a b c a' b' c' : LaurentSeries k) : ⁅comb a b c, comb a' b' c'⁆ =
    comb (b * c' - c * b') (2 * (a * b' - b * a')) (2 * (c * a' - a * c')) := by
  have hfe : ⁅f k, e k⁆ = -h k := by rw [← lie_skew, lie_e_f]
  have heh : ⁅e k, h k⁆ = -((2 : k) • e k) := by rw [← lie_skew, lie_h_e]
  have hfh : ⁅f k, h k⁆ = (2 : k) • f k := by rw [← lie_skew, lie_h_f, neg_neg]
  simp only [comb, lie_add, add_lie, lie_tmul_tmul, lie_self, lie_e_f, lie_h_e, lie_h_f, hfe, heh,
    hfh, TensorProduct.tmul_zero, TensorProduct.tmul_neg, TensorProduct.tmul_add,
    TensorProduct.sub_tmul, two_mul, TensorProduct.add_tmul, two_smul]
  abel

theorem connection_comb (a b c a' b' c' : LaurentSeries k) :
    connection (comb a b c) (comb a' b' c') = comb (derivative k a' + (b * c' - c * b'))
      (derivative k b' + 2 * (a * b' - b * a')) (derivative k c' + 2 * (c * a' - a * c')) := by
  rw [connection_apply, loopDeriv_comb, lie_comb]
  simp only [comb, TensorProduct.add_tmul]
  abel

variable [CharZero k]

theorem principalNilpotent_eq : (Sl2Chevalley.basis k).principalNilpotent = f k := by
  simp [Basis.principalNilpotent, Sl2Chevalley.basis]

theorem mem_lieSpan_e_iff_exists_smul (x : sl (Fin 2) k) :
    x ∈ LieSubalgebra.lieSpan k _ (Set.range (Sl2Chevalley.basis k).e) ↔ ∃ c : k, c • e k = x := by
  have h : (LieSubalgebra.lieSpan k _ (Set.range (Sl2Chevalley.basis k).e)).toSubmodule =
      Submodule.span k {e k} := by
    refine (LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero ?_).trans
      (congrArg _ Set.range_const)
    rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
    exact lie_self _
  rw [← LieSubalgebra.mem_toSubmodule, h, Submodule.mem_span_singleton]

/-- The opers of `𝔰𝔩₂` are the connections `d + (a h + b e + f) dt`. -/
theorem comb_mem_operLevelSet_iff (a b c : LaurentSeries k) :
    comb a b c ∈ operLevelSet k (sl (Fin 2) k).matrixTraceForm
      (LieSubalgebra.lieSpan k _ (Set.range (Sl2Chevalley.basis k).e))
      (Sl2Chevalley.basis k).principalNilpotent ↔ c = 1 := by
  have hf : (1 : LaurentSeries k) ⊗ₜ[k] (Sl2Chevalley.basis k).principalNilpotent = comb 0 0 1 := by
    simp [comb, principalNilpotent_eq]
  have he (r : k) (u : LaurentSeries k) : u ⊗ₜ[k] (r • e k) = comb 0 (r • u) 0 := by
    simp [comb, TensorProduct.smul_tmul]
  refine ⟨fun h => ?_, ?_⟩
  · ext n
    have h1 := h (HahnSeries.single (-1 - n) 1) (e k)
      ((mem_lieSpan_e_iff_exists_smul _).2 ⟨1, one_smul k _⟩)
    have h2 (x : LaurentSeries k) : (HahnSeries.single (-1 - n) (1 : k) * x).coeff (-1) =
        x.coeff n := by
      have h3 := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := x) (a := n) (b := -1 - n)
      rwa [show n + (-1 - n) = -1 by ring, one_mul] at h3
    have h4 := he 1 (HahnSeries.single (-1 - n) 1)
    rw [one_smul, one_smul] at h4
    rw [h4, hf, res_comb, res_comb] at h1
    simpa only [zero_mul, mul_zero, zero_add, add_zero, h2] using h1
  · rintro rfl u x hx
    obtain ⟨r, rfl⟩ := (mem_lieSpan_e_iff_exists_smul x).1 hx
    rw [he, hf, res_comb, res_comb]
    simp only [zero_mul, mul_zero, zero_add, add_zero]

end ComplementaryLemmas.OperBracket.SlTwo
