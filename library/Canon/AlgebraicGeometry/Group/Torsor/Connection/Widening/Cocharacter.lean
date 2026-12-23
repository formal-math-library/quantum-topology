import Canon.AlgebraicGeometry.Group.Torsor.Connection
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic

namespace CocharacterWidening

open CategoryTheory

/-- The universal `ℤ`-system `n ↦ n` on `Discrete ℤ`, with its additive braided structure
(`Discrete.addMonoidalFunctorBraided` at the identity). -/
def univZ : CharacterLineBundles ℤ (Discrete ℤ) :=
  ⟨Discrete.addMonoidalFunctor (AddMonoidHom.id ℤ)⟩

/-- Fact (1), `Discrete.addMonoidalFunctorBraided` at the instance: the first projection
`ℤ × ℤ/2 → ℤ` is a braided functor `Discrete (ℤ × ℤ/2) ⥤ Discrete ℤ`. -/
theorem nonempty_braided_fst :
    Nonempty (Discrete.addMonoidalFunctor (AddMonoidHom.fst ℤ (ZMod 2))).Braided :=
  ⟨inferInstance⟩

/-- Fact (1), `map` and `ofCocharacter` at the instance: for `Λ = ℤ × ℤ/2` and `χ = fst`, the
system `ofCocharacter univZ χ` has `L_{(3, 1)} = Ω^3`, the value of `map` along `χ`. -/
theorem ofCocharacter_fst_obj :
    (univZ.ofCocharacter (AddMonoidHom.fst ℤ (ZMod 2))).toFunctor.obj ⟨(3, 1)⟩ = ⟨3⟩ ∧
      (univZ.map (AddMonoidHom.fst ℤ (ZMod 2))).toFunctor.obj ⟨(3, 1)⟩ = ⟨3⟩ :=
  ⟨rfl, rfl⟩

/-- Fact (2), the dropped assumption negated at the same instance: `ℤ × ℤ/2` is no lattice, it is
not a free `ℤ`-module (`2 • (0, 1) = 0` with `(0, 1) ≠ 0`). -/
theorem not_free_int_prod_zmod_two : ¬ Module.Free ℤ (ℤ × ZMod 2) := by
  intro h
  have h2 : (2 : ℤ) • ((0 : ℤ), (1 : ZMod 2)) = 0 := by
    refine Prod.ext (by simp) ?_
    show (2 : ℤ) • (1 : ZMod 2) = 0
    rw [two_zsmul]
    rfl
  have h3 : ((0 : ℤ), (1 : ZMod 2)) = 0 := (smul_eq_zero_iff_right two_ne_zero).1 h2
  have h4 : (1 : ZMod 2) = 0 := congrArg Prod.snd h3
  exact absurd h4 (by decide)

end CocharacterWidening
