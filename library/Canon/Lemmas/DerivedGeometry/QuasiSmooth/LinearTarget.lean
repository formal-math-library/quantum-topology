import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Finsupp.SMul

/-!
# A square-zero extension with a graded free module

For a commutative algebra `H` and a family of degrees on an index type `ι`, the algebra
`H ⊕ (ι →₀ H)` with square-zero second summand, `H` in degree zero, the basis in the given degrees
and zero differential is a commutative dg algebra. Graded maps into it read off linear parts.

* `DerivedGeometry.linearTarget k H deg`: the algebra.
-/

universe u

open CategoryTheory DirectSum TrivSqZeroExt

namespace DerivedGeometry

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [Algebra k H] {ι : Type u}
  (deg : ι → ℕ)

/-- The underlying commutative algebra. -/
abbrev LinearCarrier (ι : Type u) : Type u := TrivSqZeroExt H (ι →₀ H)

/-- The grading. -/
def linearDeg (n : ℤ) : Submodule k (LinearCarrier H ι) where
  carrier := {x | (n ≠ 0 → x.fst = 0) ∧ ∀ i, (deg i : ℤ) ≠ n → x.snd i = 0}
  zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  add_mem' {x y} hx hy := ⟨fun h => by simp [hx.1 h, hy.1 h],
    fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩
  smul_mem' c x hx := ⟨fun h => by simp [hx.1 h], fun i hi => by simp [hx.2 i hi]⟩

variable {k H deg}

theorem mem_linearDeg {n : ℤ} {x : LinearCarrier H ι} :
    x ∈ linearDeg k H deg n ↔
      (n ≠ 0 → x.fst = 0) ∧ ∀ i, (deg i : ℤ) ≠ n → x.snd i = 0 :=
  Iff.rfl

theorem linearDeg_mul {m n : ℤ} {x y : LinearCarrier H ι} (hx : x ∈ linearDeg k H deg m)
    (hy : y ∈ linearDeg k H deg n) : x * y ∈ linearDeg k H deg (m + n) := by
  refine ⟨fun h => ?_, fun i hi => ?_⟩
  · rw [fst_mul]
    by_cases hm : m = 0
    · rw [hy.1 (by omega), mul_zero]
    · rw [hx.1 hm, zero_mul]
  · rw [snd_mul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
    have e₁ : x.fst • y.snd i = 0 := by
      by_cases hm : m = 0
      · rw [hy.2 i (by omega), smul_zero]
      · rw [hx.1 hm, zero_smul]
    have e₂ : MulOpposite.op y.fst • x.snd i = 0 := by
      by_cases hn : n = 0
      · rw [hx.2 i (by omega), smul_zero]
      · rw [hy.1 hn, MulOpposite.op_zero, zero_smul]
    rw [e₁, e₂, add_zero]

instance linearDeg.gradedMonoid : SetLike.GradedMonoid (linearDeg k H deg) where
  one_mem := ⟨fun h => absurd rfl h, fun i _ => by simp⟩
  mul_mem _ _ _ _ := linearDeg_mul

variable (k H deg)

/-- The part of degree `n`. -/
noncomputable def linearComponent (n : ℤ) : LinearCarrier H ι →ₗ[k] LinearCarrier H ι where
  toFun x := inl (if n = 0 then x.fst else 0) + inr (x.snd.filter fun i => (deg i : ℤ) = n)
  map_add' x y := by
    ext i
    · split_ifs <;> simp [*]
    · by_cases h : (deg i : ℤ) = n <;> simp [h]
  map_smul' c x := by
    ext i
    · split_ifs <;> simp [*]
    · by_cases h : (deg i : ℤ) = n <;> simp [h]

variable {k H deg}

theorem linearComponent_mem (n : ℤ) (x : LinearCarrier H ι) :
    linearComponent k H deg n x ∈ linearDeg k H deg n :=
  ⟨fun h => by simp [linearComponent, h], fun i hi => by simp [linearComponent, hi]⟩

theorem linearComponent_of_mem {n m : ℤ} {x : LinearCarrier H ι}
    (hx : x ∈ linearDeg k H deg m) : linearComponent k H deg n x = if m = n then x else 0 := by
  ext i
  · by_cases h : m = n <;> by_cases hn : n = 0
    · simp [linearComponent, h, hn]
    · simp [linearComponent, h, hn, hx.1 (h ▸ hn)]
    · subst hn
      simp [linearComponent, h, hx.1 h]
    · simp [linearComponent, h, hn]
  · by_cases h : m = n <;> by_cases hi : (deg i : ℤ) = n
    · simp [linearComponent, h, hi]
    · simp [linearComponent, h, hi, hx.2 i (h ▸ hi)]
    · simp [linearComponent, h, hi, hx.2 i (hi ▸ Ne.symm h)]
    · simp [linearComponent, h, hi]

theorem isInternal_linearDeg : DirectSum.IsInternal (linearDeg k H deg) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
    have hle : (⨆ (m) (_ : m ≠ n), linearDeg k H deg m) ≤
        LinearMap.ker (linearComponent k H deg n) :=
      iSup₂_le fun m hm y hy => by
        rw [LinearMap.mem_ker, linearComponent_of_mem hy, if_neg hm]
    have h := LinearMap.mem_ker.1 (hle hx')
    rwa [linearComponent_of_mem hx, if_pos rfl] at h
  · refine Submodule.eq_top_iff'.2 fun x => ?_
    let s : Finset ℤ := insert 0 (x.snd.support.image fun i => (deg i : ℤ))
    have hx : x = ∑ n ∈ s, linearComponent k H deg n x := by
      ext i
      · rw [fst_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_insert_self _ _)
          fun n _ hn => by simp [linearComponent, hn]]
        simp [linearComponent]
      · rw [snd_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single (deg i : ℤ)
          (fun n _ hn => by simp [linearComponent, Ne.symm hn]) fun h => ?_]
        · simp [linearComponent]
        · have hi : x.snd i = 0 := by
            by_contra hi
            exact h (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hi)))
          simp [linearComponent, hi]
    rw [hx]
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.mem_iSup_of_mem n (linearComponent_mem n x)

noncomputable instance linearDeg.gradedAlgebra : GradedAlgebra (linearDeg k H deg) :=
  { linearDeg.gradedMonoid with
    toDecomposition := isInternal_linearDeg.chooseDecomposition }

variable (k H deg)

/-- `H ⊕ (ι →₀ H)` as a commutative dg algebra with zero differential. -/
noncomputable def linearTarget : CommDGAlgCat.{u} k where
  obj :=
    { carrier := LinearCarrier H ι
      deg := linearDeg k H deg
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
        ext i <;> simp [hx.1 hm, hy.1 hn]
      rw [e, smul_zero]

end DerivedGeometry
