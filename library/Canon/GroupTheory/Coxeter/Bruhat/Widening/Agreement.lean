import Canon.GroupTheory.Coxeter.Bruhat
import Canon.LinearAlgebra.RootSystem.AffineWeylGroup
import Mathlib.LinearAlgebra.RootSystem.Base

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- Fiebig's formula for the affine reflections of `Ŝ`: on `N`,
`s_{α,m}(v) = v - (⟨α, v⟩ - m) α^∨`, with `⟨α, v⟩ = P.root' i v` and `α^∨ = P.coroot i`. -/
theorem flip_affineReflection_apply_eq_sub_smul (i : ι) (m : ℤ) (v : N) :
    P.flip.affineReflection i m v = v - (P.root' i v - m) • P.coroot i := by
  rw [affineReflection_apply, ← coreflection_eq_flip_reflection, coreflection_apply, sub_smul,
    sub_sub_eq_add_sub, Int.cast_smul_eq_zsmul, flip_root]
  abel

end RootPairing
