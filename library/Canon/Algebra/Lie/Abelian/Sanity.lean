import Canon.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
Tests for `LieAlgebra.IsAbelian`: agreement with Mathlib's `IsLieAbelian`, the zero bracket on
a finite-dimensional complex vector space, the non-abelian Lie algebras `gl₂(ℂ)` and `sl₂(ℂ)`,
and the first properties (one-dimensional Lie algebras, subalgebras, images, centre, derived
ideal, commutative rings).
-/

namespace AbelianLieSanity

open LieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

/-- A copy of a module, to carry the zero bracket. -/
def ZeroBracket (V : Type*) : Type _ := V

instance (V : Type*) [AddCommGroup V] : AddCommGroup (ZeroBracket V) :=
  inferInstanceAs (AddCommGroup V)

instance (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] : Module R (ZeroBracket V) :=
  inferInstanceAs (Module R V)

instance (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] [Module.Finite R V] :
    Module.Finite R (ZeroBracket V) :=
  inferInstanceAs (Module.Finite R V)

/-- The zero bracket makes any abelian group a Lie ring. -/
instance (V : Type*) [AddCommGroup V] : LieRing (ZeroBracket V) where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero 0).symm

/-- The zero bracket makes any module a Lie algebra. -/
instance (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :
    LieAlgebra R (ZeroBracket V) where
  lie_smul _ _ _ := (smul_zero _).symm

/-- The notion is Mathlib's `IsLieAbelian`. -/
theorem isAbelian_iff_isLieAbelian (L : Type*) [LieRing L] : IsAbelian L ↔ IsLieAbelian L :=
  ⟨fun h => ⟨h⟩, fun h => h.trivial⟩

/-- The converse in the source: a finite-dimensional complex vector space with the zero
bracket is a finite-dimensional complex Lie algebra, and it is abelian. -/
theorem isAbelian_zeroBracket (n : ℕ) :
    IsAbelian (ZeroBracket (Fin n → ℂ)) ∧ Module.finrank ℂ (ZeroBracket (Fin n → ℂ)) = n :=
  ⟨fun _ _ => rfl, Module.finrank_fin_fun ℂ⟩

/-- The zero bracket on any module is abelian. -/
theorem isAbelian_zeroBracket_module (V : Type*) [AddCommGroup V] : IsAbelian (ZeroBracket V) :=
  fun _ _ => rfl

/-- `gl₂(ℂ)`, the `2 × 2` complex matrices with the commutator bracket, is not abelian. -/
theorem not_isAbelian_matrix : ¬ IsAbelian (Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have h1 := h !![0, 1; 0, 0] !![0, 0; 1, 0]
  rw [Ring.lie_def] at h1
  have := congrFun (congrFun h1 0) 0
  simp at this

/-- Also in characteristic two, where the bracket is symmetric, `gl₂` is not abelian. -/
theorem not_isAbelian_matrix_zmod_two : ¬ IsAbelian (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  intro h
  have h1 := h !![0, 1; 0, 0] !![0, 0; 1, 0]
  rw [Ring.lie_def] at h1
  have := congrFun (congrFun h1 0) 0
  simp at this

/-- `sl₂(ℂ)` is not abelian: `⁅e, f⁆ = h ≠ 0`. -/
theorem not_isAbelian_sl_two : ¬ IsAbelian (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  intro h
  have he : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := by
    simp [LieAlgebra.SpecialLinear.sl, Matrix.trace, Fin.sum_univ_two]
  have hf : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := by
    simp [LieAlgebra.SpecialLinear.sl, Matrix.trace, Fin.sum_univ_two]
  have h1 := congrArg Subtype.val (h ⟨_, he⟩ ⟨_, hf⟩)
  rw [LieSubalgebra.coe_bracket, Ring.lie_def] at h1
  have := congrFun (congrFun h1 0) 0
  simp at this

/-- A ring with the commutator bracket is abelian exactly when it is commutative. -/
theorem isAbelian_ring_iff (A : Type*) [Ring A] : IsAbelian A ↔ ∀ a b : A, a * b = b * a := by
  constructor
  · intro h a b
    have := h a b
    rwa [Ring.lie_def, sub_eq_zero] at this
  · intro h a b
    rw [Ring.lie_def, sub_eq_zero]
    exact h a b

/-- `ℂ` with the commutator bracket is abelian. -/
theorem isAbelian_complex : IsAbelian ℂ :=
  (isAbelian_ring_iff ℂ).mpr mul_comm

/-- A one-dimensional Lie algebra over a field is abelian. -/
theorem isAbelian_of_finrank_eq_one (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (h : Module.finrank K L = 1) : IsAbelian L := by
  obtain ⟨v, hv⟩ := finrank_eq_one_iff'.mp h
  intro x y
  obtain ⟨a, rfl⟩ := hv.2 x
  obtain ⟨b, rfl⟩ := hv.2 y
  rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- A Lie ring that embeds into an abelian one is abelian; in particular every Lie subalgebra
of an abelian Lie algebra is abelian. -/
theorem IsAbelian_of_injective {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') (hf : Function.Injective f)
    (h : IsAbelian L') : IsAbelian L := by
  intro x y
  apply hf
  rw [LieHom.map_lie, h, map_zero]

/-- The image of an abelian Lie algebra under a surjective homomorphism is abelian. -/
theorem IsAbelian_of_surjective {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') (hf : Function.Surjective f)
    (h : IsAbelian L) : IsAbelian L' := by
  intro x y
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  rw [← LieHom.map_lie, h, map_zero]

/-- A Lie algebra is abelian exactly when its centre is everything. -/
theorem isAbelian_iff_center_eq_top (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    IsAbelian L ↔ LieAlgebra.center R L = ⊤ := by
  rw [isAbelian_iff_isLieAbelian]
  exact LieAlgebra.isLieAbelian_iff_center_eq_top R L

/-- A Lie algebra is abelian exactly when its derived ideal `⁅L, L⁆` vanishes. -/
theorem isAbelian_iff_derived_eq_bot (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    IsAbelian L ↔ ⁅(⊤ : LieIdeal R L), (⊤ : LieIdeal R L)⁆ = ⊥ := by
  rw [LieSubmodule.lie_eq_bot_iff]
  exact ⟨fun h x _ y _ => h x y, fun h x y => h x (LieSubmodule.mem_top x) y (LieSubmodule.mem_top y)⟩

end AbelianLieSanity
