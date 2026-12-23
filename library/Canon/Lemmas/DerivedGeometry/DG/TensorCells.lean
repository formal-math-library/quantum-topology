import Canon.DerivedGeometry.DG.SemifreeModule
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness

/-!
# The tensor product with a semifree algebra as a semifree module

For commutative dg algebras `A` and `Q`, with `Q` semifree, the tensor product `A ⊗ Q` is a
semifree module over `A` on the monomials of `Q`: the rank of a monomial is its degree, and its
differential has the scalar coefficients of its differential in `Q`.

## Main definitions and results

* `DerivedGeometry.FreeGenerators.tensorModule G A`: the semifree module.
* `DerivedGeometry.FreeGenerators.tensorCoords G A`: the comparison with `A ⊗ Q`.
* `DerivedGeometry.FreeGenerators.tensorCoords_tensorMap`: naturality in `A`.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat DerivedGeometry.Twist
open scoped TensorProduct

namespace DerivedGeometry.FreeGenerators

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] {Q : CommDGAlgCat.{u} k} (G : FreeGenerators Q)

/-- The exponents of the monomials in the basis. -/
abbrev Monomial : Type u :=
  {e : G.Index →₀ ℕ // ∀ i, Odd (G.degree i) → e i ≤ 1}

/-- A monomial has its weight as degree. -/
theorem basis_mem (e : G.Monomial) : G.basis e ∈ Q.obj.deg (G.weight e.1 : ℤ) := by
  rw [G.basis_eq]
  exact orderedMonomial_mem_deg G.gen_mem e.1

/-- The coordinates of a homogeneous element are zero outside the monomials of its degree. -/
theorem weight_eq_of_repr_ne_zero {m : ℤ} {q : Q.obj.carrier} (hq : q ∈ Q.obj.deg m)
    {e : G.Monomial} (he : G.basis.repr q e ≠ 0) : (G.weight e.1 : ℤ) = m := by
  have hspan : q ∈ Submodule.span k (G.basis '' {e | (G.weight e.1 : ℤ) = m}) := by
    have h : ((decompose Q.obj.deg q) m : Q.obj.carrier) = q := decompose_of_mem_same _ hq
    rw [← h]
    have key : ∀ x : Q.obj.carrier, ((decompose Q.obj.deg x) m : Q.obj.carrier) ∈
        Submodule.span k (G.basis '' {e | (G.weight e.1 : ℤ) = m}) := fun x => by
      induction G.basis.mem_span x using Submodule.span_induction with
      | zero => simp
      | add x y _ _ hx hy =>
        rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
        exact add_mem hx hy
      | smul c x _ hx =>
        rw [decompose_smul]
        exact Submodule.smul_mem _ c hx
      | mem x hx =>
        obtain ⟨e, rfl⟩ := hx
        by_cases he : (G.weight e.1 : ℤ) = m
        · rw [decompose_of_mem_same _ (he ▸ G.basis_mem e)]
          exact Submodule.subset_span ⟨e, he, rfl⟩
        · rw [decompose_of_mem_ne _ (G.basis_mem e) he]
          exact zero_mem _
    exact key q
  exact G.basis.repr_support_subset_of_mem_span _ hspan (Finsupp.mem_support_iff.2 he)

variable (A : CommDGAlgCat.{u} k)

/-- The coordinates of `A ⊗ Q` on the monomials of `Q`. -/
noncomputable def tensorCoords : TensorCarrier A Q ≃ₗ[k] (G.Monomial →₀ A.obj.carrier) :=
  (GradedTensorProduct.of k A.obj.deg Q.obj.deg).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl k A.obj.carrier) G.basis.repr ≪≫ₗ
    TensorProduct.finsuppScalarRight k k A.obj.carrier G.Monomial

/-- The coordinates of a pure tensor. -/
theorem tensorCoords_tm (a : A.obj.carrier) (q : Q.obj.carrier) (e : G.Monomial) :
    G.tensorCoords A (tm a q) e = G.basis.repr q e • a := by
  rw [tensorCoords, LinearEquiv.trans_apply, LinearEquiv.trans_apply, tm,
    GradedTensorProduct.tmul, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, TensorProduct.finsuppScalarRight_apply_tmul_apply]

/-- The coordinates of a tensor with a monomial. -/
theorem tensorCoords_tm_basis (a : A.obj.carrier) (e : G.Monomial) :
    G.tensorCoords A (tm a (G.basis e)) = Finsupp.single e a := by
  classical
  ext e'
  rw [tensorCoords_tm, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  split <;> simp

/-- The differential of a monomial, with coefficients in `A`. -/
noncomputable def tensorDifferential (e : G.Monomial) : G.Monomial →₀ A.obj.carrier :=
  G.tensorCoords A (tm 1 (Q.obj.d (G.basis e)))

theorem tensorDifferential_apply (e j : G.Monomial) :
    G.tensorDifferential A e j = G.basis.repr (Q.obj.d (G.basis e)) j • (1 : A.obj.carrier) :=
  G.tensorCoords_tm A _ _ j

/-- The coordinates turn the differential of `A ⊗ Q` into that of the semifree module. -/
theorem tensorCoords_tensorD (x : TensorCarrier A Q) :
    G.tensorCoords A (tensorD A Q x) =
      SemifreeModule.extendD A.obj (G.tensorDifferential A) (G.tensorCoords A x) := by
  suffices h : ∀ c : G.Monomial →₀ A.obj.carrier,
      G.tensorCoords A (tensorD A Q ((G.tensorCoords A).symm c)) =
        SemifreeModule.extendD A.obj (G.tensorDifferential A) c by
    simpa using h (G.tensorCoords A x)
  intro c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single e a =>
    rw [SemifreeModule.extendD_single, ← tensorCoords_tm_basis, LinearEquiv.symm_apply_apply]
    induction a using DirectSum.Decomposition.inductionOn A.obj.deg with
    | zero => simp [zero_tm]
    | add a b ha hb =>
      rw [add_tm, map_add, map_add, ha, hb, map_add, map_add, add_smul, Finsupp.single_add]
      abel
    | @homogeneous i a =>
      rw [tensorD_tm _ a.2, map_add, map_zsmul, tensorCoords_tm_basis, twist_apply a.2]
      refine congrArg _ (Finsupp.ext fun j => ?_)
      rw [Finsupp.smul_apply, Finsupp.smul_apply, tensorCoords_tm, tensorDifferential_apply,
        smul_eq_mul, smul_mul_assoc, mul_smul_comm, mul_one]

/-- The tensor product `A ⊗ Q` as a semifree module over `A` on the monomials of `Q`. -/
noncomputable def tensorModule : SemifreeModule A.obj where
  basis := G.Monomial
  degree e := (G.weight e.1 : ℤ)
  rank e := G.weight e.1
  differential := G.tensorDifferential A
  differential_mem e j := by
    rw [tensorDifferential_apply]
    by_cases h : G.basis.repr (Q.obj.d (G.basis e)) j = 0
    · simp [h]
    · rw [show (G.weight e.1 : ℤ) - 1 - G.weight j.1 = 0 by
        rw [G.weight_eq_of_repr_ne_zero (Q.obj.d_mem (G.basis_mem e)) h, sub_self]]
      exact Submodule.smul_mem _ _ (SetLike.one_mem_graded _)
  rank_lt e j h := by
    rw [tensorDifferential_apply] at h
    have h' := G.weight_eq_of_repr_ne_zero (Q.obj.d_mem (G.basis_mem e))
      (fun h' => h (by rw [h', zero_smul]))
    omega
  differential_sq e := by
    rw [tensorDifferential, ← G.tensorCoords_tensorD,
      tensorD_tm _ (SetLike.one_mem_graded A.obj.deg), DGAlgCat.d_unit, Q.obj.d_d]
    simp [zero_tm, tm_zero]

variable {A}

/-- The coordinates respect the degrees. -/
theorem tensorCoords_mem_iff {n : ℤ} {x : TensorCarrier A Q} :
    G.tensorCoords A x ∈ (G.tensorModule A).degSubgroup n ↔ x ∈ tensorDeg A Q n := by
  refine ⟨fun h => ?_, fun hx => ?_⟩
  · rw [← (G.tensorCoords A).symm_apply_apply x, ← (G.tensorCoords A x).sum_single,
      Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun e _ => ?_
    rw [← tensorCoords_tm_basis, LinearEquiv.symm_apply_apply]
    exact Submodule.subset_span
      ⟨_, _, _, _, sub_add_cancel n (G.weight e.1 : ℤ), h e, G.basis_mem e, rfl⟩
  · induction hx using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact fun e => Submodule.smul_mem _ c (hx e)
    | mem x hx =>
      obtain ⟨i, j, a, q, rfl, ha, hq, rfl⟩ := hx
      intro (e : G.Monomial)
      change G.tensorCoords A (tm a q) e ∈ A.obj.deg (i + j - (G.weight e.1 : ℤ))
      rw [tensorCoords_tm]
      by_cases h : G.basis.repr q e = 0
      · simp [h]
      · rw [G.weight_eq_of_repr_ne_zero hq h, add_sub_cancel_right]
        exact Submodule.smul_mem _ _ ha

/-- The coordinates are linear over `A`. -/
theorem tensorCoords_tm_one_mul (a : A.obj.carrier) (x : TensorCarrier A Q) :
    G.tensorCoords A (tm a 1 * x) = a • G.tensorCoords A x := by
  induction x using tensor_induction with
  | h0 => simp
  | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, smul_add]
  | h i j a' q ha' hq =>
    rw [tm_mul a q (SetLike.one_mem_graded Q.obj.deg) ha', zero_mul, Int.negOnePow_zero,
      Units.val_one, one_smul, one_mul]
    exact Finsupp.ext fun e => by
      rw [Finsupp.smul_apply, tensorCoords_tm, tensorCoords_tm, smul_eq_mul, mul_smul_comm]

/-- The coordinates are natural in the algebra. -/
theorem tensorCoords_tensorMap {B : CommDGAlgCat.{u} k} (f : A ⟶ B) (x : TensorCarrier A Q) :
    G.tensorCoords B (tensorMapLinear f (𝟙 Q) x) =
      (G.tensorModule A).toBaseChange f.hom (G.tensorCoords A x) := by
  induction x using tensor_induction with
  | h0 =>
    rw [map_zero, map_zero, map_zero]
    exact (map_zero ((G.tensorModule A).toBaseChange f.hom)).symm
  | hadd x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    exact (map_add ((G.tensorModule A).toBaseChange f.hom) _ _).symm
  | h i j a q _ _ =>
    refine Finsupp.ext fun e => ?_
    rw [tensorMapLinear_tm, tensorCoords_tm]
    show _ = f.hom.toAlgHom (G.tensorCoords A (tm a q) e)
    rw [tensorCoords_tm, map_smul]
    rfl

/-- The base change of `A ⊗ Q` along `f` has the differential of `B ⊗ Q`. -/
theorem tensorModule_baseChange_differential {B : CommDGAlgCat.{u} k} (f : A ⟶ B) :
    ((G.tensorModule A).baseChange f.hom).differential = G.tensorDifferential B :=
  funext fun e => Finsupp.ext fun j =>
    ((congrArg f.hom.toAlgHom (G.tensorDifferential_apply A e j)).trans
      ((map_smul f.hom.toAlgHom _ _).trans (by rw [map_one]))).trans
      (G.tensorDifferential_apply B e j).symm

end DerivedGeometry.FreeGenerators
