import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootSpanned

/-!
# The Lie algebras of the multiplicative and of the trivial group

The Lie algebra of the multiplicative group is a line, that of the trivial group is zero.

## Main definitions

* `HopfAlgebra.multiplicativeLieBasis`, `HopfAlgebra.trivialLieBasis`.
-/

noncomputable section

universe u

namespace HopfAlgebra

variable (k : Type u) [Field k]

/-- The Lie algebra of the multiplicative group is the line of `d/dt` at `1`. -/
def multiplicativeLieBasis :
    Module.Basis (Fin 1) k (PointDerivation k (AddMonoidAlgebra k ℤ)) :=
  .map (Module.Basis.singleton (Fin 1) k) <|
    (LinearEquiv.ofBijective (characterDifferential (k := k) (X := ℤ) 1)
      ⟨fun x y h ↦ eq_of_forall_characterDifferential fun χ ↦ by
          obtain ⟨l, rfl⟩ := exists_torusVector_eq x
          obtain ⟨m, rfl⟩ := exists_torusVector_eq y
          simp only [characterDifferential_torusVector] at h ⊢
          rw [show l = m from AddMonoidHom.ext_int h],
        fun c ↦ ⟨torusVector k ℤ (zmultiplesHom k c), by simp⟩⟩).symm

/-- The Lie algebra of the trivial group is zero. -/
def trivialLieBasis : Module.Basis (Fin 0) k (PointDerivation k k) :=
  have : Subsingleton (PointDerivation k k) := ⟨fun x y ↦ PointDerivation.ext fun a ↦ by
    rw [show a = a • (1 : k) from (mul_one a).symm, map_smul, map_smul, PointDerivation.toForm_one,
      PointDerivation.toForm_one]⟩
  Module.Basis.empty _

end HopfAlgebra
