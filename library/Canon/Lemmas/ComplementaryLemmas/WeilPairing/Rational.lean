import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Dual
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.RationalTensor

/-!
# The Weil pairing of the rational Tate modules

The Weil pairing of the adelic Tate modules of an abelian variety and its dual extends to a
`ℚ`-bilinear pairing of the rational Tate modules, with values in `𝔸_f(1) = ℚ ⊗ lim μ_n`.

## Main definitions

* `ComplementaryLemmas.WeilPairing.rationalPairing`: the pairing.
-/

universe u

open CategoryTheory MonObj AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.WeilPairing

variable {K : Type u} [Field K] {A B : Over (Spec (CommRingCat.of K))} [GrpObj A]
  [IsAbelianVariety A] [GrpObj B] [IsAbelianVariety B] [IsCommMonObj A] [IsCommMonObj B]
  {P : RigidifiedLineBundle η[A] B} (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw)

/-- **The Weil pairing** `V_f A × V_f A^∨ → 𝔸_f(1)`. -/
def rationalPairing : rationalAdelicTateModule A →ₗ[ℚ] rationalAdelicTateModule B →ₗ[ℚ]
    ℚ ⊗[ℤ] Additive (rootsOfUnityLimit (AlgebraicClosure K)) :=
  rationalExtension (AddMonoidHom.mk' (fun x => MonoidHom.toAdditive (tatePairing hP hT x.toMul))
    fun x x' => by ext y; simp)

theorem rationalPairing_tmul_tmul (q r : ℚ) (x : adelicTateModule A) (y : adelicTateModule B) :
    rationalPairing hP hT (q ⊗ₜ .ofMul x) (r ⊗ₜ .ofMul y) =
      (q * r) ⊗ₜ[ℤ] Additive.ofMul (tatePairing hP hT x y) :=
  rationalExtension_tmul_tmul _ _ _ _ _

end ComplementaryLemmas.WeilPairing
