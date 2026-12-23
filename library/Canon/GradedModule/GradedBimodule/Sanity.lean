import Canon.GradedModule.GradedBimodule
import Canon.KLR.BraidingFunctor
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for graded bimodules

Both actions add the degrees, so a product of homogeneous elements lies in no other degree. A
graded algebra over itself and the bimodule of crossed red strands are examples. Polynomials all in
one degree, the complex numbers with conjugate scalars on one side and a piece made of the real
numbers are not.
-/

namespace GradedBimoduleSanity

open MulOpposite RightGradedModuleCat AddMonoidAlgebra

universe u v w

variable {k : Type w} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} {Λ : Type v} [AddCommGroupWithOne Λ]
  [DecidableEq Λ]

/-- A homogeneous element at the right sends degree `z` into no degree but `z + n`. -/
theorem eq_zero_of_op_smul_mem (G : GradedBimodule 𝒜 ℬ Λ) {z z' : Λ} {n : ℤ} {b : B}
    {p : G.carrier} (hb : b ∈ ℬ n) (hp : p ∈ G.deg z) (h : op b • p ∈ G.deg z')
    (hne : z' ≠ z + (n : Λ)) : op b • p = 0 := by
  let : DirectSum.Decomposition G.deg := G.isInternal.chooseDecomposition
  exact (DirectSum.decompose_of_mem_same G.deg h).symm.trans
    (DirectSum.decompose_of_mem_ne G.deg (G.op_smul_mem hb hp) hne.symm)

/-- A homogeneous element at the left sends degree `z` into no degree but `n + z`. -/
theorem eq_zero_of_smul_mem (G : GradedBimodule 𝒜 ℬ Λ) {z z' : Λ} {n : ℤ} {a : A}
    {p : G.carrier} (ha : a ∈ 𝒜 n) (hp : p ∈ G.deg z) (h : a • p ∈ G.deg z')
    (hne : z' ≠ (n : Λ) + z) : a • p = 0 := by
  let : DirectSum.Decomposition G.deg := G.isInternal.chooseDecomposition
  exact (DirectSum.decompose_of_mem_same G.deg h).symm.trans
    (DirectSum.decompose_of_mem_ne G.deg (G.smul_mem ha hp) hne.symm)

/-- A graded bimodule that is not zero has a homogeneous element that is not zero. -/
theorem exists_deg_ne_bot (G : GradedBimodule 𝒜 ℬ Λ) [Nontrivial G.carrier] :
    ∃ z, G.deg z ≠ ⊥ := by
  by_contra! h
  obtain ⟨p, hp⟩ := exists_ne (0 : G.carrier)
  obtain ⟨f, rfl⟩ := G.isInternal.2 p
  refine hp ((congrArg _ (DFinsupp.ext fun z => Subtype.ext ?_)).trans (map_zero _))
  exact AddSubgroup.mem_bot.1 (h z ▸ (f z).2)

/-- A scalar passes from one side to the other. -/
theorem scalar_left_eq_right (G : GradedBimodule 𝒜 ℬ Λ) (r : k) (a : A) (p : G.carrier) :
    (a * algebraMap k A r) • p = op (algebraMap k B r) • a • p := by
  rw [← Algebra.commutes, mul_smul, G.central]

/-- A piece is stable under the scalars from either side. -/
theorem scalar_smul_mem (G : GradedBimodule 𝒜 ℬ Λ) (r : k) {z : Λ} {p : G.carrier}
    (hp : p ∈ G.deg z) : op (algebraMap k B r) • p ∈ G.deg z :=
  G.central r p ▸ G.algebraMap_smul_mem r hp

/-- A graded algebra over itself. -/
noncomputable def regular (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] :
    GradedBimodule 𝒜 𝒜 ℤ where
  carrier := A
  central r p := Algebra.commutes r p
  deg z := (𝒜 z).toAddSubgroup
  isInternal := DirectSum.Decomposition.isInternal 𝒜
  smul_mem {n z a p} ha hp := by
    simpa using SetLike.mul_mem_graded ha (Submodule.mem_toAddSubgroup _ |>.1 hp)
  op_smul_mem {n z b p} hb hp := by
    simpa using SetLike.mul_mem_graded (Submodule.mem_toAddSubgroup _ |>.1 hp) hb
  algebraMap_smul_mem r z p hp := by
    simpa [← Algebra.smul_def] using (𝒜 z).smul_mem r hp

/-- The polynomials in a variable of degree `2`, over themselves: `1` is of degree `0`, the variable
of degree `2` and not of degree `0`. -/
theorem exists_polynomial :
    ∃ G : GradedBimodule (gradeBy ℚ (multiplesHom ℤ (2 : ℤ)))
        (gradeBy ℚ (multiplesHom ℤ (2 : ℤ))) ℤ,
      ∃ e : G.carrier ≃+ AddMonoidAlgebra ℚ ℕ,
        (∀ a p, e (a • p) = a * e p) ∧ (∀ b p, e (op b • p) = e p * b) ∧
          e.symm 1 ∈ G.deg 0 ∧ e.symm (single 1 1) ∈ G.deg 2 ∧
          e.symm (single 1 1) ∉ G.deg 0 := by
  refine ⟨regular _, AddEquiv.refl _, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, fun h => ?_⟩
  · show (single 0 1 : AddMonoidAlgebra ℚ ℕ) ∈ gradeBy ℚ (multiplesHom ℤ (2 : ℤ)) 0
    simpa using single_mem_gradeBy (multiplesHom ℤ (2 : ℤ)) 0 (1 : ℚ)
  · show (single 1 1 : AddMonoidAlgebra ℚ ℕ) ∈ gradeBy ℚ (multiplesHom ℤ (2 : ℤ)) 2
    simpa using single_mem_gradeBy (multiplesHom ℤ (2 : ℤ)) 1 (1 : ℚ)
  · have h' : (single 1 1 : AddMonoidAlgebra ℚ ℕ) ∈ gradeBy ℚ (multiplesHom ℤ (2 : ℤ)) 0 := h
    simpa using (mem_gradeBy_iff ℚ _ _ _).1 h'

/-- The polynomials in a variable of degree `2` cannot all lie in degree `0`, whatever the grading
of the scalars at the left. -/
theorem polynomial_deg_zero_ne_top (𝒜 : ℤ → Submodule ℚ ℚ)
    (G : GradedBimodule 𝒜 (gradeBy ℚ (multiplesHom ℤ (2 : ℤ))) ℤ) :
    ¬ ∃ e : G.carrier ≃+ AddMonoidAlgebra ℚ ℕ,
      (∀ b p, e (op b • p) = e p * b) ∧ G.deg 0 = ⊤ := by
  rintro ⟨e, hr, h0⟩
  have hx : (single 1 1 : AddMonoidAlgebra ℚ ℕ) ∈ gradeBy ℚ (multiplesHom ℤ (2 : ℤ)) 2 := by
    simpa using single_mem_gradeBy (multiplesHom ℤ (2 : ℤ)) 1 (1 : ℚ)
  have h := AddSubgroup.disjoint_def.1
    (G.isInternal.addSubgroup_iSupIndep.pairwiseDisjoint (by norm_num : (0 : ℤ) ≠ 0 + 2))
    (h0 ▸ AddSubgroup.mem_top _)
    (G.op_smul_mem hx (h0 ▸ AddSubgroup.mem_top (e.symm 1)) :
      op (single 1 1 : AddMonoidAlgebra ℚ ℕ) • e.symm 1 ∈ G.deg (0 + 2))
  simpa [hr] using congrArg e h

/-- The complex numbers with conjugate scalars at the right are no graded bimodule over `ℂ`. -/
theorem conjugate_right (𝒜 ℬ : ℤ → Submodule ℂ ℂ) (G : GradedBimodule 𝒜 ℬ ℤ) :
    ¬ ∃ e : G.carrier ≃+ ℂ, (∀ a p, e (a • p) = a * e p) ∧
      ∀ b p, e (op b • p) = starRingEnd ℂ b * e p := by
  rintro ⟨e, hl, hr⟩
  have h := congrArg e (G.central Complex.I (e.symm 1))
  rw [hl, hr] at h
  simp [Complex.ext_iff] at h
  norm_num at h

/-- The column vectors, with matrices acting at the left and their transposes at the right, are no
graded bimodule over the matrices: the two actions do not commute. -/
theorem transpose_right (𝒜 ℬ : ℤ → Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (G : GradedBimodule 𝒜 ℬ ℤ) :
    ¬ ∃ e : G.carrier ≃+ (Fin 2 → ℚ),
      (∀ (a : Matrix (Fin 2) (Fin 2) ℚ) p, e (a • p) = a.mulVec (e p)) ∧
        ∀ (b : Matrix (Fin 2) (Fin 2) ℚ) p, e (op b • p) = b.transpose.mulVec (e p) := by
  rintro ⟨e, hl, hr⟩
  have h := congrArg e (smul_comm (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)
    (op !![0, 1; 0, 0] : (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ) (e.symm ![1, 0]))
  rw [hl, hr, hr, hl] at h
  simpa [Matrix.mulVec, dotProduct] using congrFun h 0

/-- The real numbers are no piece of `ℂ` as a graded bimodule over `ℂ`. -/
theorem deg_zero_ne_real (𝒜 ℬ : ℤ → Submodule ℂ ℂ) (G : GradedBimodule 𝒜 ℬ ℤ) :
    ¬ ∃ e : G.carrier ≃+ ℂ, (∀ a p, e (a • p) = a * e p) ∧
      ∀ p, p ∈ G.deg 0 ↔ (e p).im = 0 := by
  rintro ⟨e, hl, h0⟩
  have h := (h0 _).1 (G.algebraMap_smul_mem Complex.I ((h0 (e.symm 1)).2 (by simp)))
  simp [hl] at h

/-- The bimodule of crossed red strands is a graded bimodule. -/
theorem exists_braiding {I : Type u} [Fintype I] {K : Type u} [Field K]
    {C : QuantumGroup.CartanDatum I} {E : Type*} [AddCommGroup E] [Module ℂ E]
    {Rz : QuantumGroup.Realization C E} (form : Rz.InvariantForm)
    (Q : I → I → MvPolynomial (Fin 2) K) [Fact (KLRAlgebra.IsHomogeneous C.pairing Q)] {l : ℕ}
    (lam : Fin l → I → ℕ) (μ : KLR.RedWeights Rz lam) (x : Equiv.Perm (Fin l)) (ν : Multiset I) :
    ∃ G : GradedBimodule
        (KLR.TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)
        (KLR.TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q (lam ∘ ⇑x⁻¹) ν) ℂ,
      G.carrier = KLR.BraidingBimodule Q lam x ν :=
  ⟨KLR.BraidingBimodule.gradedBimodule form Q lam μ x ν, rfl⟩

end GradedBimoduleSanity
