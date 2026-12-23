import Canon.Lemmas.ClassicalLanglands.Picard.TableIdeal
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Bundle
import Mathlib.RingTheory.Adjoin.FG

/-!
# The bundle of a family of divisors on the overlap of two charts

A table on the overlap of the charts of a curve, that is a family of divisors avoiding the zeros
and poles of the coordinate, gives a line bundle on both charts: the ideals of the family. We
also record the structure bundle.
-/

open Polynomial
open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

section Rebase

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] {ι : Type u}
  [Fintype ι] [DecidableEq ι] {b : ι → A} {R : Type u} [CommRing R] [Algebra k R]

omit [DecidableEq ι] in
/-- An ideal with quotient free on `b` has quotient free on every unit multiple of `b`. -/
theorem FreeQuotient.bijective_rebase (I : FreeQuotient k b R) (v : Aˣ) :
    Function.Bijective (combination (fun j ↦ (v : A) * b j) I.1) := by
  let m : ((R ⊗[k] A) ⧸ I.1)ˣ := Units.map (Ideal.Quotient.mk I.1).toMonoidHom
    (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := A)).toMonoidHom v)
  have h : ∀ c, combination (fun j ↦ (v : A) * b j) I.1 c = (m : (R ⊗[k] A) ⧸ I.1) *
      combination b I.1 c := fun c ↦ by
    rw [combination_apply, combination_apply]
    change _ = Ideal.Quotient.mk I.1 ((1 : R) ⊗ₜ (v : A)) * _
    rw [← map_mul, Finset.mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [show ⇑(combination (fun j ↦ (v : A) * b j) I.1) =
      (fun x ↦ (m : (R ⊗[k] A) ⧸ I.1) * x) ∘ combination b I.1 from funext h]
  exact m.mulLeft_bijective.comp I.2

/-- The table of the same ideal on a unit multiple of the family. -/
noncomputable def CoordTable.rebase (φ : CoordTable (k := k) b R) (v : Aˣ) :
    CoordTable (k := k) (fun j ↦ (v : A) * b j) R :=
  (FreeQuotient.tableEquiv _).symm
    ⟨φ.ideal, (FreeQuotient.tableEquiv b φ).bijective_rebase v⟩

theorem CoordTable.ideal_rebase (φ : CoordTable (k := k) b R) (v : Aˣ) :
    (φ.rebase v).ideal = φ.ideal :=
  congrArg Subtype.val ((FreeQuotient.tableEquiv _).apply_symm_apply
    ⟨φ.ideal, (FreeQuotient.tableEquiv b φ).bijective_rebase v⟩)

end Rebase

namespace TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k)

theorem finiteType₀ : Algebra.FiniteType k C.A₀ := by
  let := (aeval (R := k) C.t).toRingHom.toAlgebra
  have : IsScalarTower k k[X] C.A₀ := IsScalarTower.of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : Module.Finite k[X] C.A₀ := C.finite₀
  exact Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance

theorem finiteType₁ : Algebra.FiniteType k C.A₁ := by
  let := (aeval (R := k) C.s).toRingHom.toAlgebra
  have : IsScalarTower k k[X] C.A₁ := IsScalarTower.of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : Module.Finite k[X] C.A₁ := C.finite₁
  exact Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance

theorem finiteType : Algebra.FiniteType k C.A := by
  classical
  obtain ⟨S, hS⟩ := C.finiteType₀.out
  refine ⟨insert (C.i₁ C.s) (S.image C.i₀), eq_top_iff.2 fun a _ ↦ ?_⟩
  let T := Algebra.adjoin k ((insert (C.i₁ C.s) (S.image C.i₀) : Finset C.A) : Set C.A)
  have hrange : C.i₀.range ≤ T := by
    rw [← Algebra.map_top, ← hS, AlgHom.map_adjoin, ← Finset.coe_image]
    exact Algebra.adjoin_mono fun x hx ↦ Finset.mem_insert_of_mem hx
  obtain ⟨n, hn⟩ := C.exists_pow₀ a
  have hs : C.i₁ C.s ∈ T := Algebra.subset_adjoin (Finset.mem_insert_self _ _)
  have ha : a = C.i₁ C.s ^ n * (C.i₀ C.t ^ n * a) := by
    rw [← mul_assoc, ← mul_pow, mul_comm (C.i₁ C.s), C.mul_eq_one, one_pow, one_mul]
  rw [ha]
  exact mul_mem (pow_mem hs n) (hrange hn)

theorem not_finite₀ : ¬ Module.Finite k C.A₀ := fun _ ↦
  C.transcendental₀ (Algebra.IsIntegral.isIntegral C.t).isAlgebraic

theorem not_finite₁ : ¬ Module.Finite k C.A₁ := fun _ ↦
  C.transcendental₁ (Algebra.IsIntegral.isIntegral C.s).isAlgebraic

theorem not_finite : ¬ Module.Finite k C.A := fun _ ↦ C.transcendental₀ <| by
  have h : IsAlgebraic k (C.i₀ C.t) := (Algebra.IsIntegral.isIntegral (C.i₀ C.t)).isAlgebraic
  exact (isAlgebraic_algHom_iff C.i₀ C.injective₀).1 h

variable (R : Type u) [CommRing R] [Algebra k R]

/-- The functions on the overlap over `R` are the functions on the first chart with powers of
the coordinate inverted. -/
theorem exists_pow_res₀ (x : R ⊗[k] C.A) :
    ∃ n : ℕ, (C.coord R : R ⊗[k] C.A) ^ n * x ∈ (C.res₀ R).range := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul r a =>
    obtain ⟨n, c, hc⟩ := C.exists_pow₀ a
    refine ⟨n, r ⊗ₜ c, ?_⟩
    simp [coord, Algebra.TensorProduct.tmul_pow, ← hc]
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    have ht : (C.coord R : R ⊗[k] C.A) ∈ (C.res₀ R).range := ⟨_, C.res₀_tmul_t R⟩
    refine ⟨n + m, ?_⟩
    rw [mul_add]
    refine add_mem ?_ ?_
    · rw [pow_add, mul_comm _ (_ ^ m), mul_assoc]; exact mul_mem (pow_mem ht m) hn
    · rw [pow_add, mul_assoc]; exact mul_mem (pow_mem ht n) hm

/-- The functions on the overlap over `R` are the functions on the second chart with powers of
the coordinate inverted. -/
theorem exists_pow_res₁ (x : R ⊗[k] C.A) :
    ∃ n : ℕ, (↑(C.coord R)⁻¹ : R ⊗[k] C.A) ^ n * x ∈ (C.res₁ R).range := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul r a =>
    obtain ⟨n, c, hc⟩ := C.exists_pow₁ a
    refine ⟨n, r ⊗ₜ c, ?_⟩
    simp [coord, Algebra.TensorProduct.tmul_pow, ← hc]
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    have ht : (↑(C.coord R)⁻¹ : R ⊗[k] C.A) ∈ (C.res₁ R).range := ⟨_, C.res₁_tmul_s R⟩
    refine ⟨n + m, ?_⟩
    rw [mul_add]
    refine add_mem ?_ ?_
    · rw [pow_add, mul_comm _ (_ ^ m), mul_assoc]; exact mul_mem (pow_mem ht m) hn
    · rw [pow_add, mul_assoc]; exact mul_mem (pow_mem ht n) hm

/-- The structure bundle. -/
noncomputable def Bundle.trivial : C.Bundle R where
  M₀ := R ⊗[k] C.A₀
  M₁ := R ⊗[k] C.A₁
  M := R ⊗[k] C.A
  ι₀ := (C.res₀ R).toLinearMap
  ι₁ := (C.res₁ R).toLinearMap
  map_smul₀ a p := map_mul (C.res₀ R) a p
  map_smul₁ a p := map_mul (C.res₁ R) a p
  injective₀ := C.res₀_injective R
  injective₁ := C.res₁_injective R
  exists_pow₀ := C.exists_pow_res₀ R
  exists_pow₁ := C.exists_pow_res₁ R

variable {C R} [IsAlgClosed k] {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The ideal sheaf of a family of divisors on the overlap, as a bundle. The family `b₀` on the
first chart gives the table; `b₁` is a multiple of it by a power of the coordinate coming from
the second chart. -/
noncomputable def Bundle.ofTable {b₀ : ι → C.A₀}
    (φ : CoordTable (k := k) (fun j ↦ C.i₀ (b₀ j)) R) (b₁ : ι → C.A₁) (v : C.Aˣ)
    (hb : ∀ j, C.i₁ (b₁ j) = (v : C.A) * C.i₀ (b₀ j)) : C.Bundle R := by
  let φ₀ := φ.comap C.i₀ (b' := b₀) fun _ ↦ rfl
  let φ₁ := (φ.rebase v).comap C.i₁ (b' := b₁) hb
  have := C.finiteType₀
  have := C.finiteType₁
  have := C.finiteType
  have h₀ : ∀ x, x ∈ φ₀.ideal ↔ C.res₀ R x ∈ φ.ideal := fun x ↦ by
    rw [CoordTable.ideal_comap, Ideal.mem_comap]
    exact Iff.rfl
  have h₁ : ∀ x, x ∈ φ₁.ideal ↔ C.res₁ R x ∈ φ.ideal := fun x ↦ by
    rw [CoordTable.ideal_comap, Ideal.mem_comap, CoordTable.ideal_rebase]
    exact Iff.rfl
  exact
  { M₀ := φ₀.ideal
    M₁ := φ₁.ideal
    M := φ.ideal
    invertible₀ := φ₀.invertible_ideal C.not_finite₀
    invertible₁ := φ₁.invertible_ideal C.not_finite₁
    invertible := φ.invertible_ideal C.not_finite
    ι₀ :=
      { toFun := fun x ↦ ⟨C.res₀ R x, (h₀ _).1 x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add (C.res₀ R) _ _)
        map_smul' := fun r x ↦ Subtype.ext (map_smul (C.res₀ R) _ _) }
    ι₁ :=
      { toFun := fun x ↦ ⟨C.res₁ R x, (h₁ _).1 x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add (C.res₁ R) _ _)
        map_smul' := fun r x ↦ Subtype.ext (map_smul (C.res₁ R) _ _) }
    map_smul₀ := fun a p ↦ Subtype.ext (map_mul (C.res₀ R) a p)
    map_smul₁ := fun a p ↦ Subtype.ext (map_mul (C.res₁ R) a p)
    injective₀ := fun x y h ↦ Subtype.ext (C.res₀_injective R (congrArg Subtype.val h))
    injective₁ := fun x y h ↦ Subtype.ext (C.res₁_injective R (congrArg Subtype.val h))
    exists_pow₀ := fun m ↦ by
      obtain ⟨n, y, hy⟩ := C.exists_pow_res₀ R m
      exact ⟨n, ⟨y, (h₀ y).2 (hy ▸ Ideal.mul_mem_left _ _ m.2)⟩, Subtype.ext hy⟩
    exists_pow₁ := fun m ↦ by
      obtain ⟨n, y, hy⟩ := C.exists_pow_res₁ R m
      exact ⟨n, ⟨y, (h₁ y).2 (hy ▸ Ideal.mul_mem_left _ _ m.2)⟩, Subtype.ext hy⟩ }

end TwoChartCurve

end ClassicalLanglands.Picard
