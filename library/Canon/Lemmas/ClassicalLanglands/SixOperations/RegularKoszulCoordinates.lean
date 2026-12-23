import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamFrame
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Transpose

/-!
# Regular sequences of functions and derivations on a ring of operators

In a ring `D` with a differential frame over `R`, a regular sequence of functions is regular for
left and for right multiplication on `D`, and so are the derivations of the frame.  With
`RightQuotient.ext_eq_zero` this concentrates `Ext^q(D ⧸ ∑ D a i, D)` in the degree of the number
of elements, where it is `D ⧸ ∑ a i D`: for functions the case of a closed immersion in
coordinates, for derivations that of a projection.

## Main results

* `RightQuotient.isRightRegular_iff_op`: exchanging left and right by the opposite ring.
* `RightQuotient.isLeftRegular_coeff`, `RightQuotient.isRightRegular_coeff`: functions.
* `RightQuotient.isLeftRegular_op_self`: derivations.
-/

noncomputable section

universe u

open MulOpposite

namespace ClassicalLanglands.SixOperations.RightQuotient

section Opposite

variable {D : Type u} [Ring D] {d : ℕ} (a : Fin d → D)

/-- A left ideal spanned by some of the elements, read in the opposite ring. -/
theorem mem_leftIdeal_iff_op {j : ℕ} {x : D} :
    x ∈ leftIdeal a j ↔ op x ∈ imageSpan (fun l => op (a l)) (ModuleCat.of Dᵐᵒᵖ Dᵐᵒᵖ) j := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      refine AddSubgroup.mem_iSup_of_mem (ι := {l : Fin d // l.1 < j}) ⟨l, hl⟩ ?_
      exact ⟨(1 : Dᵐᵒᵖ), mul_one (op (a l))⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx =>
      refine (iSup_le fun l => ?_ : imageSpan (fun l => op (a l)) (ModuleCat.of Dᵐᵒᵖ Dᵐᵒᵖ) j ≤
        (imageSpan (fun l => op (a l)) (ModuleCat.of Dᵐᵒᵖ Dᵐᵒᵖ) j).comap
          (AddMonoidHom.mulRight (op c))) hx
      rintro _ ⟨y, rfl⟩
      exact AddSubgroup.mem_iSup_of_mem l ⟨(y * op c : Dᵐᵒᵖ), (mul_assoc _ _ _).symm⟩
  · refine (iSup_le fun l => ?_ : _ ≤ (leftIdeal a j).toAddSubgroup.comap
      (opAddEquiv : D ≃+ Dᵐᵒᵖ).symm.toAddMonoidHom) hx
    rintro _ ⟨y, rfl⟩
    show (unop y : D) * a l.1 ∈ leftIdeal a j
    exact Submodule.smul_mem _ (unop y : D) (Submodule.subset_span ⟨l.1, l.2, rfl⟩)

/-- Regularity on the right is regularity on the left in the opposite ring. -/
theorem isRightRegular_iff_op :
    IsRightRegular a ↔ IsLeftRegular (fun l => op (a l)) (ModuleCat.of Dᵐᵒᵖ Dᵐᵒᵖ) := by
  constructor
  · exact fun h i m hm => (mem_leftIdeal_iff_op a).1 (h i (unop m) ((mem_leftIdeal_iff_op a).2 hm))
  · exact fun h i x hx => (mem_leftIdeal_iff_op a).2 (h i (op x) ((mem_leftIdeal_iff_op a).1 hx))

theorem imageSpan_neg (M : ModuleCat.{u} D) (j : ℕ) :
    imageSpan (fun l => -a l) M j = imageSpan a M j := by
  refine iSup_congr fun l => ?_
  ext m
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨-x, (smul_neg (a l.1) x).trans (neg_smul (a l.1) x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨-x, neg_smul_neg (a l.1) x⟩

theorem IsLeftRegular.neg {M : ModuleCat.{u} D} (h : IsLeftRegular a M) :
    IsLeftRegular (fun l => -a l) M := fun i m hm => by
  rw [imageSpan_neg] at hm ⊢
  exact h i m (neg_mem_iff.1 (by rwa [← neg_smul]))

end Opposite

variable {R D : Type u} [CommRing R] [Ring D] {n d : ℕ} (Φ : DifferentialFrame R D n)
  (y : Fin d → R)

/-- The elements of `∑ y l D` are the operators whose coefficients, written on the left, lie in
the ideal of the `y l`. -/
theorem mem_imageSpan_coeff_iff {j : ℕ} {P : D} :
    P ∈ imageSpan (fun l => Φ.coeff (y l)) (ModuleCat.of D D) j ↔
      ∀ α, MvPolynomial.coeff α (Φ.nf.symm P) ∈ leftIdeal y j := by
  classical
  constructor
  · intro hP α
    refine (iSup_le fun l => ?_ :
      imageSpan (fun l => Φ.coeff (y l)) (ModuleCat.of D D) j ≤
        (leftIdeal y j).toAddSubgroup.comap
          ((MvPolynomial.coeffAddMonoidHom α).comp Φ.nf.symm.toAddMonoidHom)) hP
    rintro _ ⟨Q, rfl⟩
    obtain ⟨s, rfl⟩ := Φ.nf.surjective Q
    show MvPolynomial.coeff α (Φ.nf.symm (Φ.coeff (y l.1) * Φ.nf s)) ∈ leftIdeal y j
    rw [← Φ.nf_C_mul, AddEquiv.symm_apply_apply, MvPolynomial.coeff_C_mul, mul_comm]
    exact Submodule.smul_mem _ (MvPolynomial.coeff α s) (Submodule.subset_span ⟨l, l.2, rfl⟩)
  · intro hP
    rw [← Φ.nf.apply_symm_apply P, MvPolynomial.as_sum (Φ.nf.symm P), map_sum]
    refine sum_mem fun α _ => ?_
    rw [Φ.nf_monomial]
    have hr := hP α
    generalize MvPolynomial.coeff α (Φ.nf.symm P) = r at hr
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨l, hl, rfl⟩ := hr
      exact AddSubgroup.mem_iSup_of_mem ⟨l, hl⟩ ⟨Φ.opMonomial α, rfl⟩
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | add r r' _ _ hr hr' => rw [map_add, add_mul]; exact add_mem hr hr'
    | smul c r _ hr =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      refine (iSup_le fun l => ?_ : imageSpan (fun l => Φ.coeff (y l)) (ModuleCat.of D D) j ≤
        (imageSpan (fun l => Φ.coeff (y l)) (ModuleCat.of D D) j).comap
          (AddMonoidHom.mulLeft (Φ.coeff c))) hr
      rintro _ ⟨Q, rfl⟩
      refine AddSubgroup.mem_iSup_of_mem l ⟨(Φ.coeff c * Q : D), ?_⟩
      show Φ.coeff (y l.1) * (Φ.coeff c * Q) = Φ.coeff c * (Φ.coeff (y l.1) * Q)
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm]

/-- A regular sequence of functions is regular for left multiplication on the operators. -/
theorem isLeftRegular_coeff (hy : IsRightRegular y) :
    IsLeftRegular (fun l => Φ.coeff (y l)) (ModuleCat.of D D) := by
  intro i P hP
  rw [mem_imageSpan_coeff_iff] at hP ⊢
  intro α
  refine hy i _ ?_
  have h := hP α
  obtain ⟨s, rfl⟩ := Φ.nf.surjective P
  have e : Φ.nf.symm (Φ.coeff (y i) * Φ.nf s) = MvPolynomial.C (y i) * s := by
    rw [← Φ.nf_C_mul, AddEquiv.symm_apply_apply]
  rw [show Φ.nf.symm (Φ.coeff (y i) • Φ.nf s) = _ from e, MvPolynomial.coeff_C_mul] at h
  rwa [AddEquiv.symm_apply_apply, mul_comm]

/-- A regular sequence of functions is regular for right multiplication on the operators. -/
theorem isRightRegular_coeff (hy : IsRightRegular y) :
    IsRightRegular fun l => Φ.coeff (y l) :=
  (isRightRegular_iff_op _).2 (isLeftRegular_coeff Φ.transpose y hy)

/-- The chosen derivations are regular for left multiplication on the operators. -/
theorem isLeftRegular_op_self (e : Fin d → Fin n) (he : Function.Injective e) :
    IsLeftRegular (ops Φ e) (ModuleCat.of D D) := by
  have h := ((isRightRegular_iff_op _).1 (isRightRegular_op Φ.transpose e he)).neg
  -- the transposed derivations are the derivations with their sign changed
  intro i P hP
  let ψ : D →+ Dᵐᵒᵖᵐᵒᵖ :=
    (opAddEquiv : Dᵐᵒᵖ ≃+ Dᵐᵒᵖᵐᵒᵖ).toAddMonoidHom.comp
      (opAddEquiv : D ≃+ Dᵐᵒᵖ).toAddMonoidHom
  have hop : ∀ l, -op (Φ.transpose.op (e l)) = op (op (Φ.op (e l))) := fun l => by
    show -op (op (-Φ.op (e l))) = _
    rw [op_neg, op_neg, neg_neg]
  have hmap : ∀ j P, P ∈ imageSpan (ops Φ e) (ModuleCat.of D D) j ↔
      ψ P ∈ imageSpan (fun l => -op (Φ.transpose.op (e l)))
        (ModuleCat.of Dᵐᵒᵖᵐᵒᵖ Dᵐᵒᵖᵐᵒᵖ) j := by
    intro j P
    simp only [hop]
    constructor
    · refine fun hP => (iSup_le fun l => ?_ : imageSpan (ops Φ e) (ModuleCat.of D D) j ≤
        (imageSpan (fun l => op (op (Φ.op (e l)))) (ModuleCat.of Dᵐᵒᵖᵐᵒᵖ Dᵐᵒᵖᵐᵒᵖ) j).comap ψ) hP
      rintro _ ⟨Q, rfl⟩
      exact AddSubgroup.mem_iSup_of_mem l ⟨ψ Q, rfl⟩
    · refine fun hP => (iSup_le fun l => ?_ : _ ≤ (imageSpan (ops Φ e) (ModuleCat.of D D) j).comap
        (((opAddEquiv : D ≃+ Dᵐᵒᵖ).trans opAddEquiv).symm.toAddMonoidHom)) hP
      rintro _ ⟨Q, rfl⟩
      exact AddSubgroup.mem_iSup_of_mem l ⟨(unop (unop Q) : D), rfl⟩
  refine (hmap _ _).2 (h i _ ?_)
  have := (hmap _ _).1 hP
  show -op (Φ.transpose.op (e i)) • ψ P ∈ _
  rw [hop]
  exact this

end ClassicalLanglands.SixOperations.RightQuotient

end
