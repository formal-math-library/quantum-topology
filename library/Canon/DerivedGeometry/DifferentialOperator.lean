import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Grothendieck's algebraic differential operators

For a commutative algebra `A` over a commutative ring `k` and `A`-modules `M`, `N`, a `k`-linear
map `P : M → N` has order at most `0` when it is `A`-linear, and order at most `n + 1` when each
commutator `[P, a]`, `a ∈ A`, has order at most `n`. The operators of finite order from `A` to
itself form the `k`-algebra `differentialOperators k A`.

The sheaf version on a scheme over `k` is in `Canon.DerivedGeometry.DifferentialOperatorSheaf`.
-/

namespace DerivedGeometry

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

section Modules

variable {M N L : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]

/-- The commutator `[P, a] : m ↦ P (a • m) - a • P m` of a linear map with a scalar of `A`. -/
def scalarCommutator (P : M →ₗ[k] N) (a : A) : M →ₗ[k] N :=
  P ∘ₗ Algebra.lsmul k k M a - Algebra.lsmul k k N a ∘ₗ P

@[simp]
theorem scalarCommutator_apply (P : M →ₗ[k] N) (a : A) (m : M) :
    scalarCommutator P a m = P (a • m) - a • P m :=
  rfl

variable (A) in
/-- `IsDifferentialOperatorLE A n P`: the `k`-linear map `P : M → N` between `A`-modules is a
differential operator of order at most `n`, in Grothendieck's sense. Order at most `0` means
`A`-linear; order at most `n + 1` means that every commutator `[P, a]` has order at most `n`.

See more: Grothendieck, EGA IV 16.8.8 -/
def IsDifferentialOperatorLE : ℕ → (M →ₗ[k] N) → Prop
  | 0, P => ∀ (a : A) (m : M), P (a • m) = a • P m
  | n + 1, P => ∀ a : A, IsDifferentialOperatorLE n (scalarCommutator P a)

@[simp]
theorem isDifferentialOperatorLE_zero_iff {P : M →ₗ[k] N} :
    IsDifferentialOperatorLE A 0 P ↔ ∀ (a : A) (m : M), P (a • m) = a • P m :=
  Iff.rfl

theorem isDifferentialOperatorLE_succ_iff {n : ℕ} {P : M →ₗ[k] N} :
    IsDifferentialOperatorLE A (n + 1) P ↔
      ∀ a : A, IsDifferentialOperatorLE A n (scalarCommutator P a) :=
  Iff.rfl

namespace IsDifferentialOperatorLE

theorem zero (n : ℕ) : IsDifferentialOperatorLE A n (0 : M →ₗ[k] N) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro a
    have : scalarCommutator (0 : M →ₗ[k] N) a = 0 := by ext m; simp
    rwa [this]

theorem add {n : ℕ} {P Q : M →ₗ[k] N} (hP : IsDifferentialOperatorLE A n P)
    (hQ : IsDifferentialOperatorLE A n Q) : IsDifferentialOperatorLE A n (P + Q) := by
  induction n generalizing P Q with
  | zero => intro a m; simp [hP a m, hQ a m]
  | succ n ih =>
    intro a
    have : scalarCommutator (P + Q) a = scalarCommutator P a + scalarCommutator Q a := by
      ext m; simp; abel
    rw [this]
    exact ih (hP a) (hQ a)

theorem smul {n : ℕ} (c : k) {P : M →ₗ[k] N} (hP : IsDifferentialOperatorLE A n P) :
    IsDifferentialOperatorLE A n (c • P) := by
  induction n generalizing P with
  | zero => intro a m; simp [hP a m, smul_comm a c]
  | succ n ih =>
    intro a
    have : scalarCommutator (c • P) a = c • scalarCommutator P a := by
      ext m; simp [smul_sub, smul_comm a c]
    rw [this]
    exact ih (hP a)

theorem succ {n : ℕ} {P : M →ₗ[k] N} (hP : IsDifferentialOperatorLE A n P) :
    IsDifferentialOperatorLE A (n + 1) P := by
  induction n generalizing P with
  | zero =>
    intro a b m
    have h : scalarCommutator P a = 0 := by ext m; simp [hP a m]
    simp [h]
  | succ n ih => exact fun a => ih (hP a)

theorem mono {m n : ℕ} (h : m ≤ n) {P : M →ₗ[k] N} (hP : IsDifferentialOperatorLE A m P) :
    IsDifferentialOperatorLE A n P :=
  Nat.le_induction hP (fun _ _ ih => ih.succ) n h

/-- A composite of operators of order at most `m` and `n` has order at most `m + n`. -/
theorem comp {m n : ℕ} {P : N →ₗ[k] L} {Q : M →ₗ[k] N} (hP : IsDifferentialOperatorLE A m P)
    (hQ : IsDifferentialOperatorLE A n Q) : IsDifferentialOperatorLE A (m + n) (P ∘ₗ Q) := by
  obtain ⟨s, hs⟩ : ∃ s, m + n = s := ⟨_, rfl⟩
  rw [hs]
  induction s generalizing m n P Q with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 hs
    intro a x
    simp [hQ a x, hP a]
  | succ s ih =>
    intro a
    have e : scalarCommutator (P ∘ₗ Q) a =
        P ∘ₗ scalarCommutator Q a + scalarCommutator P a ∘ₗ Q := by
      ext x; simp
    rw [e]
    refine add ?_ ?_
    · rcases n with _ | n
      · have h : scalarCommutator Q a = 0 := by ext x; simp [hQ a x]
        simpa [h] using zero (M := M) (N := L) (k := k) (A := A) s
      · exact ih hP (hQ a) (by omega)
    · rcases m with _ | m
      · have h : scalarCommutator P a = 0 := by ext x; simp [hP a x]
        simpa [h] using zero (M := M) (N := L) (k := k) (A := A) s
      · exact ih (hP a) hQ (by omega)

/-- Multiplication by an element of `A` has order zero. -/
theorem lsmul (a : A) : IsDifferentialOperatorLE A 0 (Algebra.lsmul k k M a : M →ₗ[k] M) :=
  fun b m => smul_comm a b m

end IsDifferentialOperatorLE

end Modules

variable (k A) in
/-- The `k`-algebra `D_{A/k}` of Grothendieck differential operators of `A` relative to `k`: the
`k`-linear endomorphisms of `A` of some finite order, under composition.

See more: Grothendieck, EGA IV 16.8.8 -/
def differentialOperators : Subalgebra k (Module.End k A) where
  carrier := {P | ∃ n, IsDifferentialOperatorLE A n P}
  mul_mem' := by rintro P Q ⟨m, hP⟩ ⟨n, hQ⟩; exact ⟨m + n, hP.comp hQ⟩
  one_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro P Q ⟨m, hP⟩ ⟨n, hQ⟩
    exact ⟨max m n, (hP.mono (le_max_left m n)).add (hQ.mono (le_max_right m n))⟩
  zero_mem' := ⟨0, IsDifferentialOperatorLE.zero 0⟩
  algebraMap_mem' c := ⟨0, fun a m => by simp⟩

theorem mem_differentialOperators {P : Module.End k A} :
    P ∈ differentialOperators k A ↔ ∃ n, IsDifferentialOperatorLE A n P :=
  Iff.rfl

/-- Multiplication operators, as an algebra map into the differential operators. -/
def mulOperator : A →ₐ[k] differentialOperators k A :=
  (Algebra.lsmul k k A).codRestrict _ fun a => ⟨0, IsDifferentialOperatorLE.lsmul a⟩

@[simp]
theorem mulOperator_apply (a x : A) : (mulOperator (k := k) a : Module.End k A) x = a * x :=
  rfl

/-- A derivation is a differential operator of order at most one. -/
theorem Derivation.isDifferentialOperatorLE_one (D : Derivation k A A) :
    IsDifferentialOperatorLE A 1 (D : A →ₗ[k] A) := by
  intro a b m
  simp [Derivation.leibniz]
  ring

end DerivedGeometry
