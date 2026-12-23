import Canon.AlgebraicTopology.Spectrum.Sequential
import Canon.AlgebraicTopology.SteenrodAlgebra.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Limits


universe u v

open CategoryTheory Limits Opposite PointedTopCat TensorProduct

namespace SteenrodAlgebra

noncomputable def comulSq (k : ℕ) : SteenrodAlgebra 2 ⊗[ZMod 2] SteenrodAlgebra 2 :=
  ∑ x ∈ Finset.antidiagonal k, power 2 x.1 ⊗ₜ power 2 x.2

noncomputable def comulFree :
    FreeAlgebra (ZMod 2) Generator →ₐ[ZMod 2] SteenrodAlgebra 2 ⊗[ZMod 2] SteenrodAlgebra 2 :=
  FreeAlgebra.lift (ZMod 2) fun
    | .bockstein => comulSq 1
    | .power k => comulSq k

noncomputable def comul (h : ∀ ⦃x y⦄, AdemRel 2 x y → comulFree x = comulFree y) :
    SteenrodAlgebra 2 →ₐ[ZMod 2] SteenrodAlgebra 2 ⊗[ZMod 2] SteenrodAlgebra 2 :=
  RingQuot.liftAlgHom (ZMod 2) ⟨comulFree, h⟩

end SteenrodAlgebra
