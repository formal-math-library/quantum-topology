import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# An ordinary algebra extended by a shifted module

For a commutative algebra `T`, a `T`-module `N` and an integer `j`, the algebra `T ⊕ N` with `T`
in degree zero, `N` in degree `j`, square-zero and with zero differential is a commutative dg
algebra.

## Main definitions

* `DerivedGeometry.squareZeroShift k T N j`: the algebra.
* `DerivedGeometry.squareZeroShiftBase`: its endomorphism that forgets the module part.
-/

universe u

open CategoryTheory DirectSum TrivSqZeroExt

namespace DerivedGeometry

variable (k : Type u) [CommRing k] (T : Type u) [CommRing T] [Algebra k T] (N : Type u)
  [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
  [IsScalarTower k T N] (j : ℤ)

/-- The elements of degree `n`. -/
def shiftDeg (n : ℤ) : Submodule k (TrivSqZeroExt T N) where
  carrier := {x | (n ≠ 0 → x.fst = 0) ∧ (n ≠ j → x.snd = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  add_mem' {x y} hx hy := ⟨fun h => by simp [hx.1 h, hy.1 h], fun h => by simp [hx.2 h, hy.2 h]⟩
  smul_mem' c x hx := ⟨fun h => by simp [hx.1 h], fun h => by simp [hx.2 h]⟩

instance shiftDeg.gradedMonoid : SetLike.GradedMonoid (shiftDeg k T N j) where
  one_mem := ⟨fun h => absurd rfl h, fun _ => rfl⟩
  mul_mem m n x y hx hy := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [fst_mul]
      by_cases hm : m = 0
      · rw [hy.1 (by omega), mul_zero]
      · rw [hx.1 hm, zero_mul]
    · rw [snd_mul]
      have e₁ : x.fst • y.snd = 0 := by
        by_cases hm : m = 0
        · rw [hy.2 (by omega), smul_zero]
        · rw [hx.1 hm, zero_smul]
      have e₂ : MulOpposite.op y.fst • x.snd = 0 := by
        by_cases hn : n = 0
        · rw [hx.2 (by omega), smul_zero]
        · rw [hy.1 hn, MulOpposite.op_zero, zero_smul]
      rw [e₁, e₂, add_zero]

/-- The part of degree `n`. -/
noncomputable def shiftComponent (n : ℤ) : TrivSqZeroExt T N →ₗ[k] TrivSqZeroExt T N where
  toFun x := inl (if n = 0 then x.fst else 0) + inr (if n = j then x.snd else 0)
  map_add' x y := by ext <;> split_ifs <;> simp [*]
  map_smul' c x := by ext <;> split_ifs <;> simp [*]

variable {k T N j}

omit [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] in
theorem shiftComponent_of_mem {n m : ℤ} {x : TrivSqZeroExt T N} (hx : x ∈ shiftDeg k T N j m) :
    shiftComponent k T N j n x = if m = n then x else 0 := by
  ext
  · by_cases h : m = n
    · subst h
      by_cases h0 : m = 0 <;> simp [shiftComponent, h0]
      exact (hx.1 h0).symm
    · by_cases h0 : n = 0
      · subst h0
        simp [shiftComponent, h, hx.1 h]
      · simp [shiftComponent, h, h0]
  · by_cases h : m = n
    · subst h
      by_cases h0 : m = j <;> simp [shiftComponent, h0]
      exact (hx.2 h0).symm
    · by_cases h0 : n = j
      · subst h0
        simp [shiftComponent, h, hx.2 h]
      · simp [shiftComponent, h, h0]

theorem isInternal_shiftDeg : DirectSum.IsInternal (shiftDeg k T N j) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
    have hle : (⨆ (m) (_ : m ≠ n), shiftDeg k T N j m) ≤
        LinearMap.ker (shiftComponent k T N j n) :=
      iSup₂_le fun m hm y hy => by
        rw [LinearMap.mem_ker, shiftComponent_of_mem hy, if_neg hm]
    have h := LinearMap.mem_ker.1 (hle hx')
    rwa [shiftComponent_of_mem hx, if_pos rfl] at h
  · refine Submodule.eq_top_iff'.2 fun x => ?_
    rw [← inl_fst_add_inr_snd_eq x]
    exact add_mem
      (Submodule.mem_iSup_of_mem 0 ⟨fun h => absurd rfl h, fun _ => by simp⟩)
      (Submodule.mem_iSup_of_mem j ⟨fun _ => by simp, fun h => absurd rfl h⟩)

noncomputable instance shiftDeg.gradedAlgebra : GradedAlgebra (shiftDeg k T N j) :=
  { shiftDeg.gradedMonoid k T N j with
    toDecomposition := isInternal_shiftDeg.chooseDecomposition }

variable (k T N j)

/-- `T ⊕ N` with `N` in degree `j`, as a commutative dg algebra with zero differential. -/
noncomputable def squareZeroShift : CommDGAlgCat.{u} k where
  obj :=
    { carrier := TrivSqZeroExt T N
      deg := shiftDeg k T N j
      d := 0
      d_mem := fun _ => zero_mem _
      d_d := fun _ => rfl
      d_mul := fun _ _ => by simp }
  property := fun {m n} x y hx hy => by
    rw [mul_comm x y]
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    · have e : y * x = 0 := by
        ext <;> simp [hx.1 hm, hy.1 hn]
      rw [e, smul_zero]

/-- The endomorphism that forgets the module part. -/
noncomputable def squareZeroShiftBase : squareZeroShift k T N j ⟶ squareZeroShift k T N j :=
  ObjectProperty.homMk
    { toAlgHom := (inlAlgHom k T N).comp (fstHom k T N)
      map_mem := fun hx => ⟨fun h => hx.1 h, fun _ => rfl⟩
      map_d := fun _ => map_zero ((inlAlgHom k T N).comp (fstHom k T N)) }

theorem squareZeroShiftBase_apply (x : TrivSqZeroExt T N) :
    (squareZeroShiftBase k T N j).hom.toAlgHom x = inl x.fst :=
  rfl

omit [IsCentralScalar T N] in
/-- Two elements without base part multiply to zero. -/
theorem sub_base_mul_sub_base (x y : TrivSqZeroExt T N) :
    (x - inl x.fst) * (y - inl y.fst) = 0 := by
  ext <;> simp

end DerivedGeometry
