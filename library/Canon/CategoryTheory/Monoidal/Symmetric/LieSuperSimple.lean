import Canon.CategoryTheory.Monoidal.Symmetric.LieObject


variable {k : Type*} [Field k] {L : Type*} [AddCommGroup L] [Module k L]
  {𝓛 : ZMod 2 → Submodule k L} [DirectSum.Decomposition 𝓛]

namespace LieSuperalgebra

structure IsGradedIdeal (g : LieSuperalgebra 𝓛) (J : Submodule k L) : Prop where
  homogeneous : ∀ x ∈ J, ∀ i, (DirectSum.decompose 𝓛 x i : L) ∈ J
  bracket_mem : ∀ x, ∀ y ∈ J, g.bracket x y ∈ J

structure IsSimple (g : LieSuperalgebra 𝓛) : Prop where
  bracket_ne_zero : g.bracket ≠ 0
  eq_bot_or_eq_top : ∀ J : Submodule k L, g.IsGradedIdeal J → J = ⊥ ∨ J = ⊤

end LieSuperalgebra
