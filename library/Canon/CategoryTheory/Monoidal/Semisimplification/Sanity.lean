import Canon.CategoryTheory.Monoidal.Semisimplification
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.ZMod.Basic

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.MonoidalCategory.Sanity

section Diagrams

/-- `V^{⊗0}` is the unit object. -/
theorem tensorPow_zero {D : Type u} [Category.{v} D] [MonoidalCategory D] (V : D) :
    tensorPow V 0 = 𝟙_ D :=
  rfl

instance : Subsingleton (PartitionDiagram 0 0) :=
  ⟨fun _ _ => Setoid.ext fun a _ => by rcases a with a | a <;> exact a.elim0⟩

/-- The crossing with a through strand on the right is the crossing of strands `0, 1` of
`[3]` (top `0` joined to bottom `1`, `1` to `0`, `2` to `2`). -/
theorem PartitionDiagram.swap_whiskerRight :
    PartitionDiagram.swap.whiskerRight = Setoid.ker (Sum.elim (Equiv.swap (0 : Fin 3) 1) id) := by
  ext x y
  constructor
  · intro h
    induction h with
    | rel x y h =>
      rcases h with ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, h⟩
      · rw [Setoid.ker_def]; decide
      · rw [PartitionDiagram.swap, Setoid.ker_def] at h; rw [Setoid.ker_def]; revert h
        rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;> decide
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Setoid.trans' _ ih₁ ih₂
  · intro h
    rw [Setoid.ker_def] at h
    have g : ∀ a b : Fin 2 ⊕ Fin 2, PartitionDiagram.swap.r a b →
        PartitionDiagram.swap.whiskerRight.r (Sum.map Fin.castSucc Fin.castSucc a)
          (Sum.map Fin.castSucc Fin.castSucc b) :=
      fun a b hab => Relation.EqvGen.rel _ _ (Or.inr ⟨a, b, rfl, rfl, hab⟩)
    have l : PartitionDiagram.swap.whiskerRight.r (Sum.inl 2) (Sum.inr 2) :=
      Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩)
    revert h
    rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;> intro h <;>
      first
      | exact absurd h (by decide)
      | exact Setoid.refl' _ _
      | exact l
      | exact Setoid.symm' _ l
      | exact g (Sum.inl 0) (Sum.inr 1) (Setoid.ker_def.2 rfl)
      | exact g (Sum.inl 1) (Sum.inr 0) (Setoid.ker_def.2 rfl)
      | exact g (Sum.inr 1) (Sum.inl 0) (Setoid.ker_def.2 rfl)
      | exact g (Sum.inr 0) (Sum.inl 1) (Setoid.ker_def.2 rfl)

end Diagrams

end CategoryTheory.MonoidalCategory.Sanity

namespace Matrix.GeneralLinearGroup.Sanity

variable (k : Type*) [Field k]

/-- `X_m = ∧^{2^m} kⁿ` carries the natural action: `g (v₁ ∧ ⋯) = g v₁ ∧ ⋯`. -/
theorem exteriorTwoPowRep_ιMulti (n m : ℕ) (g : GL (Fin n) k) (v : Fin (2 ^ m) → Fin n → k) :
    exteriorTwoPowRep k n m g (exteriorPower.ιMulti k (2 ^ m) v) =
      exteriorPower.ιMulti k (2 ^ m) fun i => (g : Matrix (Fin n) (Fin n) k) *ᵥ v i := by
  simp only [exteriorTwoPowRep, Representation.exteriorPower, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Function.comp_apply, Units.coeHom_apply, coe_toLin, MonoidHom.coe_mk,
    OneHom.coe_mk, exteriorPower.map_apply_ιMulti, Function.comp_def, mulVecBilin_apply]

/-- A scalar `c ∈ GL_n(k)` acts on `X_m = ∧^{2^m} kⁿ` by `c^{2^m}`. -/
theorem exteriorTwoPowRep_scalar (n m : ℕ) (c : kˣ) :
    exteriorTwoPowRep k n m (scalar (Fin n) c) = (c : k) ^ (2 ^ m) • LinearMap.id := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
  have h : (fun i => ((scalar (Fin n) c : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) *ᵥ v i) =
      fun i => (c : k) • v i := by
    funext i j
    simp only [scalar, RingHom.toMonoidHom_eq_coe, Units.coe_map, MonoidHom.coe_coe, scalar_apply,
      mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
    exteriorTwoPowRep_ιMulti, h, AlternatingMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq]

/-- Test (binary expansion and Lucas): `6 = 2¹ + 2²`, and `m` indexes a generator exactly when
`(6 choose 2^m)` is odd. -/
theorem tiltGeneratorIndices_six :
    tiltGeneratorIndices 6 = [1, 2] ∧
      ∀ m < 3, (m ∈ tiltGeneratorIndices 6 ↔ Odd (Nat.choose 6 (2 ^ m))) := by
  have h : tiltGeneratorIndices 6 = [1, 2] := by
    rw [tiltGeneratorIndices, show (6 : ℕ) = 2 * (2 * 1 + 1) from rfl, Nat.bitIndices_two_mul,
      Nat.bitIndices_two_mul_add_one, Nat.bitIndices_one]
    rfl
  exact ⟨h, by rw [h]; decide⟩

/-- A power of two `n = 2^a` has the single generator `X_a = ∧^n V`. -/
theorem tiltGeneratorIndices_two_pow (a : ℕ) : tiltGeneratorIndices (2 ^ a) = [a] :=
  Nat.bitIndices_two_pow a

end Matrix.GeneralLinearGroup.Sanity
