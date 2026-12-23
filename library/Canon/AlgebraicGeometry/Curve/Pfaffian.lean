import Canon.AlgebraicGeometry.Curve.ThetaCharacteristic
import Canon.LinearAlgebra.ExteriorPower.DetLine
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Dual

universe u

open CategoryTheory Opposite Module TensorProduct MonoidalCategory

namespace Module

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The determinant `det(V; L₊, L₋) = det L₊ ⊗ det L₋ ⊗ (det V)^∨` of the complex
`L₊ ⊕ L₋ → V` (degrees `0, 1`): when `(V; L₊, L₋)` models `RΓ(X, E)`, the fibre `det RΓ(X, E)`.
A `def` with its own instances: `AddCommGroup` does not resolve on the nested tensor product.
See more: beilinson-drinfeld-hitchin, 4.2.1, unnumbered.
Catalogue: rt-con-determinant-cohomology-line-bundle. -/
noncomputable def detTriple (Lp Lm : Submodule R V) : Type _ :=
  detLine R Lp ⊗[R] detLine R Lm ⊗[R] Dual R (detLine R V)

/-- The additive group of `det(V; L₊, L₋)`, that of the tensor product.
See more: beilinson-drinfeld-hitchin, 4.2.1, unnumbered.
Catalogue: rt-con-determinant-cohomology-line-bundle. -/
noncomputable instance (Lp Lm : Submodule R V) : AddCommGroup (detTriple Lp Lm) :=
  @TensorProduct.addCommGroup R _ (detLine R Lp ⊗[R] detLine R Lm) (Dual R (detLine R V))
    TensorProduct.addCommGroup _ _ _

/-- The `R`-module structure of `det(V; L₊, L₋)`, that of the tensor product.
See more: beilinson-drinfeld-hitchin, 4.2.1, unnumbered.
Catalogue: rt-con-determinant-cohomology-line-bundle. -/
noncomputable instance (Lp Lm : Submodule R V) : Module R (detTriple Lp Lm) :=
  inferInstanceAs (Module R (detLine R Lp ⊗[R] detLine R Lm ⊗[R] Dual R (detLine R V)))

/-- The normalized determinant `ν(F) = det RΓ(X, W_F) ⊗ det RΓ(X, O_X ⊗ W)^{⊗ -1}`, for models
`(V; L₊, L₋)` of `RΓ(X, W_F)` and `(V₀; L₀₊, L₀₋)` of `RΓ(X, O_X ⊗ W)`.
See more: beilinson-drinfeld-hitchin, 4.3.1, equations (185)-(186).
Catalogue: rt-con-normalized-pfaffian-pf-l-f-normalized-determinant-nu. -/
abbrev normalizedDet {V₀ : Type*} [AddCommGroup V₀] [Module R V₀] (Lp Lm : Submodule R V)
    (L₀p L₀m : Submodule R V₀) : Type _ :=
  detTriple Lp Lm ⊗[R] Dual R (detTriple L₀p L₀m)

/-- A pairing `B : M × M → N` valued in a module `N` is symmetric and perfect: `B x y = B y x`, and
`x ↦ B x` is a bijection `M ≃ Hom(M, N)`.  On a curve this is the condition on the sections over an
affine open set, with `N = ω(U)`; the vector bundles with such a pairing are
`AlgebraicGeometry.Scheme.OmegaOrthogonalBundle`.
See more: beilinson-drinfeld-hitchin, 4.2.1.
Catalogue: rt-def-omega-orthogonal-bundle. -/
structure _root_.LinearMap.IsSymmetricPerfectPairing {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (B : M →ₗ[R] M →ₗ[R] N) : Prop where
  symm : ∀ x y, B x y = B y x
  bijective : Function.Bijective B

end Module

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- An `O_X`-module as a presheaf of modules over the commutative rings `U ↦ Γ(X, U)`.
See more: beilinson-drinfeld-hitchin, 4.2.1.
Catalogue: rt-def-omega-orthogonal-bundle. -/
def Modules.toCommPresheaf (Q : X.Modules) :
    _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat) := Q.val

/-- The pairing on sections `Q(U) × Q(U) → ω(U)` induced by a map `Q ⊗ Q ⟶ ω`.
See more: beilinson-drinfeld-hitchin, 4.2.1.
Catalogue: rt-def-omega-orthogonal-bundle. -/
noncomputable def Modules.sectionPairing {Q ω : X.Modules}
    (φ : Q.toCommPresheaf ⊗ Q.toCommPresheaf ⟶ ω.toCommPresheaf) (U : X.Opens) :
    Q.toCommPresheaf.obj (op U) →ₗ[(X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op U)]
      Q.toCommPresheaf.obj (op U) →ₗ[(X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op U)]
        ω.toCommPresheaf.obj (op U) :=
  TensorProduct.curry (φ.app (op U)).hom

/-- An `ω`-orthogonal bundle on `f : X ⟶ Spec R`: a vector bundle `Q` (quasi-coherent, with
finite projective sections on affine opens) with a non-degenerate symmetric pairing
`Q ⊗ Q → ω_{X/R}` (symmetric on all sections, perfect on affine opens): the objects of `ω-Ort`.
`2` is invertible in `R`: in characteristic `2` the source (4.2.16) uses a quadratic form instead.
The source takes `X` to be a smooth complete curve over `ℂ`.  Here `f` is arbitrary, and `ω_{X/R}`
are its relative differentials, which are a line bundle if `f` is smooth of relative dimension one.
See more: beilinson-drinfeld-hitchin, 4.2.1.
Catalogue: rt-def-omega-orthogonal-bundle. -/
structure OmegaOrthogonalBundle {R : CommRingCat.{u}} (f : X ⟶ Spec R) [Invertible (2 : R)] where
  /-- The underlying `O_X`-module `Q`. -/
  bundle : X.Modules
  quasicoherent : SheafOfModules.isQuasicoherent X.ringCatSheaf bundle
  finite : ∀ U : X.Opens, IsAffineOpen U →
    Module.Finite ((X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op U))
      (bundle.toCommPresheaf.obj (op U))
  projective : ∀ U : X.Opens, IsAffineOpen U →
    Module.Projective ((X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op U))
      (bundle.toCommPresheaf.obj (op U))
  /-- The pairing `Q ⊗ Q → ω_X`, as a map out of the presheaf tensor product. -/
  pairing : bundle.toCommPresheaf ⊗ bundle.toCommPresheaf ⟶
    (relativeDifferentials f).toCommPresheaf
  symm : ∀ (U : X.Opens) (x y), Modules.sectionPairing pairing U x y =
    Modules.sectionPairing pairing U y x
  perfect : ∀ U : X.Opens, IsAffineOpen U →
    (Modules.sectionPairing pairing U).IsSymmetricPerfectPairing

end AlgebraicGeometry.Scheme

namespace LinearMap.BilinForm

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A Lagrangian triple `(V; L₊, L₋)`: a non-degenerate symmetric form on `V` with two Lagrangian
subspaces (`L^⊥ = L`), the finite-dimensional model of an `ω`-orthogonal bundle. `2` is
invertible in `k`: in characteristic `2` the source (4.2.16) uses a quadratic form instead.
See more: beilinson-drinfeld-hitchin, §4.0.2, unnumbered.
Catalogue: rt-def-pfaffian-line-bundle-2. -/
structure LagrangianTriple (k V : Type*) [Field k] [Invertible (2 : k)] [AddCommGroup V]
    [Module k V] where
  /-- The symmetric form on `V`. -/
  form : LinearMap.BilinForm k V
  isSymm : form.IsSymm
  nondegenerate : form.Nondegenerate
  /-- The Lagrangian `L₊`. -/
  plus : Submodule k V
  /-- The Lagrangian `L₋`. -/
  minus : Submodule k V
  orthogonal_plus : form.orthogonal plus = plus
  orthogonal_minus : form.orthogonal minus = minus

namespace LagrangianTriple

variable [Invertible (2 : k)] (T : LagrangianTriple k V)

/-- The Pfaffian line `Pf(V; L₊, L₋) = det(L₊ ∩ L₋)`, the canonical square root of
`det(V; L₊, L₋)` (the form identifies `V/(L₊ + L₋)` with `(L₊ ∩ L₋)^∨`).
See more: beilinson-drinfeld-hitchin, §4.0.2, unnumbered.
Catalogue: rt-def-pfaffian-line-bundle-2. -/
abbrev pfaffian : Type _ := detLine k ↥(T.plus ⊓ T.minus)

/-- The parity `p = dim(L₊ ∩ L₋) mod 2` (for a Lagrangian model of a bundle `Q`, whose
`L₊ ∩ L₋ ≃ₗ[k] H⁰(X, Q)`, this is `p(Q) = h⁰(X, Q) mod 2`).
See more: beilinson-drinfeld-hitchin, Remark (iii) after 4.2.1, unnumbered.
Catalogue: rt-con-alternative-isomorphisms-c-pf-tensor2-det-rgamma. -/
noncomputable def parity : ZMod 2 := (finrank k ↥(T.plus ⊓ T.minus) : ZMod 2)

/-- The isomorphisms `c± = i^{±p²} c_i : Pf^{⊗2} → det`, for `c = c_i`, `i² = -1` and `ε = ±1`;
the exponent `ε p²` only matters mod `4`, where `i⁴ = 1`.
See more: beilinson-drinfeld-hitchin, Remark (iii) after 4.2.1, unnumbered.
Catalogue: rt-con-alternative-isomorphisms-c-pf-tensor2-det-rgamma. -/
noncomputable def pfaffianSqIsoPM (c : T.pfaffian ⊗[k] T.pfaffian ≃ₗ[k] detTriple T.plus T.minus)
    (i : kˣ) (_hi : (i : k) ^ 2 = -1) (ε : ℤˣ) :
    T.pfaffian ⊗[k] T.pfaffian ≃ₗ[k] detTriple T.plus T.minus :=
  (LinearEquiv.smulOfUnit (i ^ ((ε : ℤ) * (T.parity.val : ℤ) ^ 2))).trans c

/-- The normalized Pfaffian `Pf_{L,F} = Pf(W_F ⊗ L) ⊗ Pf(W ⊗ L)^{⊗ -1}` (`T, T₀` model these).
See more: beilinson-drinfeld-hitchin, 4.3.1, equations (185)-(186).
Catalogue: rt-con-normalized-pfaffian-pf-l-f-normalized-determinant-nu. -/
abbrev normalizedPfaffian {V₀ : Type*} [AddCommGroup V₀] [Module k V₀]
    (T₀ : LagrangianTriple k V₀) : Type _ :=
  T.pfaffian ⊗[k] Dual k T₀.pfaffian

end LagrangianTriple

/-- The Lagrangian `A^⊥ ⊕ A ⊆ W^∨ ⊕ W` of the hyperbolic form `LinearMap.dualProd`. For a model
`(W; A, B)` of `RΓ(X, E)`, `(W^∨ ⊕ W; A^⊥ ⊕ A, B^⊥ ⊕ B)` models `E ⊕ (E^∨ ⊗ ω)` in (180).
See more: beilinson-drinfeld-hitchin, 4.2.12, equation (180).
Catalogue: rt-con-canonical-isomorphism-pf-det-rgamma. -/
def dualProdLagrangian {W : Type*} [AddCommGroup W] [Module k W] (A : Submodule k W) :
    Submodule k (Dual k W × W) :=
  A.dualAnnihilator.prod A

end LinearMap.BilinForm

namespace AlgebraicGeometry.Scheme.OmegaOrthogonalBundle

/-- The global sections `Γ(X, Q)` of an `O_X`-module as a `k`-vector space, `k` acting through
`f : X ⟶ Spec k`, i.e. through `k ≅ Γ(Spec k, ⊤) ⟶ Γ(X, ⊤)`.
See more: beilinson-drinfeld-hitchin, §4.0.2, unnumbered.
Catalogue: rt-def-pfaffian-line-bundle-2. -/
noncomputable abbrev globalSectionsModule {X : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (CommRingCat.of k)) (Q : X.Modules) : Module k (Q.toCommPresheaf.obj (op ⊤)) :=
  Module.compHom (R := (X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op ⊤)) _
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop).hom

end AlgebraicGeometry.Scheme.OmegaOrthogonalBundle
