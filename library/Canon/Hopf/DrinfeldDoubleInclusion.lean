/-
The inclusions of a finite-dimensional Hopf algebra and of its dual in the Drinfeld double, and
the monad that the first induces on representations, with the family of the canonical R-matrix.
-/
import Canon.Hopf.FDRep.InductionOpmonoidal
import Canon.Lemmas.Hopf.DoubleRMatrix

/-!
# The inclusions in the Drinfeld double

Let `H` be a finite-dimensional Hopf algebra over a field `k`.

## Main definitions

* `Hopf.DrinfeldDouble.inrBialgHom k H`: the inclusion `h ↦ 1 ⊗ h` of `H` in `D(H)`, a morphism
  of bialgebras.
* `Hopf.DrinfeldDouble.dualInclusion k H`: the inclusion `f ↦ f ⊗ 1` of `H*` in `D(H)`, on linear
  forms.
* `Hopf.DrinfeldDouble.doubleMonad k H`: the monad `X ↦ D(H) ⊗_H X` on the finite-dimensional
  representations of `H`.
* `Hopf.DrinfeldDouble.fdRepBraidedCategory k H`: the braiding of `D(H)`-mod.
* `Hopf.DrinfeldDouble.doubleMonadRMatrix k H`: the family that the canonical R-matrix of
  `D(H)` induces on it.
-/

open TensorProduct CategoryTheory MonoidalCategory

namespace Hopf.DrinfeldDouble

universe u

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The inclusion `h ↦ 1 ⊗ h` of `H` in its Drinfeld double, a morphism of bialgebras.

See more: egno-tensor-categories p.182 -/
noncomputable def inrBialgHom : H →ₐc[k] DrinfeldDouble k H :=
  BialgHom.ofAlgHom
    (AlgHom.ofLinearMap (inr k H) (inr_one k H) fun a b => (inr_mul_inr k H a b).symm)
    (AlgHom.ext fun a => by
      change (TensorProduct.lid k k).toLinearMap (Dual.counit k H 1 ⊗ₜ[k] Coalgebra.counit a) = _
      simp)
    (AlgHom.ext fun a => (comul_inr k H a).symm)

/-- The inclusion `f ↦ f ⊗ 1` of the linear forms on `H` in its Drinfeld double, whose image is
the Hopf subalgebra `H*cop`.

See more: egno-tensor-categories p.182 -/
noncomputable def dualInclusion : Module.Dual k H →ₗ[k] DrinfeldDouble k H :=
  inl k H ∘ₗ (Dual.linearEquiv k H).symm.toLinearMap

/-- The monad `T(X) = D(H) ⊗_H X` of the adjunction between induction and restriction along the
inclusion, on finite-dimensional representations of `H`: `D(H)` is a right `H`-module through the
inclusion, `H` acts on `D(H) ⊗_H X` by left multiplication, and the unit and the multiplication
are those of `D(H)`.

See more: standard textbooks
Convention: this is the monad alone; its opmonoidal structure is the instance `FDRep.inductionMonadOplaxMonoidal` of the same inclusion. -/
noncomputable abbrev doubleMonad : Monad (FDRep k H) :=
  FDRep.inductionMonad (inrBialgHom k H)

/-- The R-matrix that the universal R-matrix `R = ∑ᵢ eᵢ ⊗ eⁱ` of `D(H)` induces on the monad
`D(H) ⊗_H -` of `H`-mod: `x ⊗ y ↦ ∑ᵢ (eⁱ ⊗ y) ⊗ (eᵢ ⊗ x)`, the units followed by the braiding
`σ ∘ R` of `D(H)`-mod. Followed by the actions of two modules of the monad it gives back their
braiding as representations of `D(H)`, and it reads a module as an object of the centre by
`γ_X = σ ∘ R : X ⊗ V → V ⊗ X`, the half-braidings of Etingof, Gelaki, Nikshych and Ostrik.

See more: egno-tensor-categories p.181
See more: egno-tensor-categories p.216
See more: bruguieres-virelizier-quantum-double-hopf p.49
Convention: sources differ in side; this is EGNO's (X⊗Z → Z⊗X, σ∘R, H acting on x, H* on y): for T = id on H-mod the family is Bruguières–Virelizier's right-handed R' = R^{*-1}, the mirror of (u⊗id)∂, also their r of D(A) descended from H = k; quasitriangularity of D(H) is input. -/
noncomputable abbrev doubleMonadRMatrix (X Y : FDRep k H) :
    X ⊗ Y ⟶ (doubleMonad k H).obj Y ⊗ (doubleMonad k H).obj X :=
  FDRep.inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H) X Y

/-- The braiding of the finite-dimensional representations of `D(H)` by the canonical R-matrix
`R = ∑ᵢ eᵢ ⊗ eⁱ`: `c_{U,V} (u ⊗ v) = ∑ᵢ eⁱ v ⊗ eᵢ u`.

See more: egno-tensor-categories p.216 -/
@[instance_reducible]
noncomputable def fdRepBraidedCategory : BraidedCategory (FDRep k (DrinfeldDouble k H)) :=
  FDRep.braidedCategory (isUniversalRMatrix_rMatrix k H)

end Hopf.DrinfeldDouble
