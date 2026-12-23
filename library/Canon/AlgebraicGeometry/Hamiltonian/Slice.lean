/-
Kostant slices and the symplectic subvarieties `G × S` of the cotangent bundle.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Cotangent
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Rank
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# Kostant slices and their bundles

The Slodowy slice of an `𝔰𝔩₂`-triple `(e, h, f)` is the affine subspace `e + 𝔤^f` of `𝔤`.  For a
principal triple of a semisimple `𝔤` its image in `𝔤*` under the Killing form is a Kostant
slice `S`, and the symplectic subvariety `G × S` of `T*G ≅ G × 𝔤*`, on which `G` acts by left
translations, is the Hamiltonian variety that Moore and Tachikawa attach to the cap.

## Main definitions

* `ComplexAlgebraicGroup.IsPrincipalSl2Triple`: a principal `𝔰𝔩₂`-triple in the Lie algebra.
* `ComplexAlgebraicGroup.slodowySlice`: the affine subspace `e + 𝔤^f` of an `𝔰𝔩₂`-triple.
* `ComplexAlgebraicGroup.kostantSlice`: the slice of a principal triple, in `𝔤*`.
* `ComplexAlgebraicGroup.IsKostantSlice S`: `S` is the Kostant slice of a principal triple.
* `HamiltonianAlgebra.IsSliceBundle S Z`: `Z` is `G × S` with the restricted structure.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace ComplexAlgebraicGroup

variable {G : ComplexAlgebraicGroup}

/-- A principal `𝔰𝔩₂`-triple `(e, h, f)` in the Lie algebra `𝔤` of a complex algebraic group:
`⁅e, f⁆ = h`, `⁅h, e⁆ = 2 e`, `⁅h, f⁆ = -2 f`, and `e` is regular, its centraliser having
dimension the rank of `𝔤`. For connected `G` with semisimple Lie algebra any two are conjugate
(`StatementNotions.exists_adjoint_eq_of_isPrincipalSl2Triple`).

See more: moore-tachikawa-2d-tqfts-whose p.7 -/
def IsPrincipalSl2Triple (e h f : PointDerivation ℂ G.functions) : Prop :=
  IsSl2Triple h e f ∧
    Module.finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ G.LieAlg e)) =
      LieAlgebra.rank ℂ G.LieAlg

/-- The Slodowy slice `S_e = e + 𝔤^f` of an `𝔰𝔩₂`-triple `(e, h, f)` in `𝔤`: the affine subspace
through `e` whose direction is the centraliser of `f`. Its points are the `x` with `⁅f, x - e⁆ = 0`,
by `ComplexAlgebraicGroup.mem_slodowySlice`; the slices of two principal triples are conjugate, by
`ComplexAlgebraicGroup.exists_adjoint_image_slodowySlice`.

See more: moore-tachikawa-2d-tqfts-whose p.7 -/
def slodowySlice {e h f : G.LieAlg} (_ : IsSl2Triple h e f) : AffineSubspace ℂ G.LieAlg :=
  AffineSubspace.mk' e (LinearMap.ker (LieAlgebra.ad ℂ G.LieAlg f))

/-- The Kostant slice of a principal `𝔰𝔩₂`-triple of a group with semisimple Lie algebra `𝔤`:
the Slodowy slice at the principal nilpotent `e`, moved to `𝔤*` by the Killing form, which is
nondegenerate as `𝔤` is semisimple. It does not depend on the triple up to the coadjoint action of a
connected group, by `ComplexAlgebraicGroup.exists_coadjoint_image_kostantSlice`; for `SL_{m+1}` it
is the slice of the Jordan block, by `ComplexAlgebraicGroup.isKostantSlice_jordan`.

See more: moore-tachikawa-2d-tqfts-whose p.7
Convention: `𝔤 ≅ 𝔤*` by the Killing form; a multiple of it moves the slice of `(e, h, f)` to that of a triple `(c e, h, c⁻¹ f)`. -/
def kostantSlice [LieAlgebra.IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg}
    (hehf : IsPrincipalSl2Triple e h f) : Set (Module.Dual ℂ (PointDerivation ℂ G.functions)) :=
  killingForm ℂ G.LieAlg '' slodowySlice hehf.1

/-- A subset `S` of `𝔤*` is a Kostant slice: `𝔤` is semisimple and `S` is the Kostant slice of
some principal `𝔰𝔩₂`-triple, that is the Slodowy slice at a principal nilpotent element read in
`𝔤*`. For connected `G` any two Kostant slices are conjugate under the coadjoint action
(`StatementNotions.exists_eq_coadjointImage`), and each meets every regular coadjoint orbit
transversally in exactly one point (`StatementNotions.isRegularSlice_of_isKostantSlice`). Any
nondegenerate invariant form on `𝔤` in the place of the Killing form gives the same subsets of `𝔤*`,
by `ComplexAlgebraicGroup.isKostantSlice_iff_exists_image`. A connected semisimple group that is not
trivial has a Kostant slice, by `ComplexAlgebraicGroup.exists_isKostantSlice`.

See more: moore-tachikawa-2d-tqfts-whose p.7 -/
def IsKostantSlice (S : Set (Module.Dual ℂ (PointDerivation ℂ G.functions))) : Prop :=
  ∃ (_ : LieAlgebra.IsSemisimple ℂ G.LieAlg) (e h f : G.LieAlg)
    (hehf : IsPrincipalSl2Triple e h f), S = kostantSlice hehf

/-- The value of a function on `G × 𝔤*` at the point `(g, ν)`. -/
def cotangentEval (g : G.Point) (ν : Module.Dual ℂ G.LieAlg) :
    G.CotangentFunctions →ₐ[ℂ] ℂ :=
  (SymmetricAlgebra.lift ν).comp (restrictFibre g)

end ComplexAlgebraicGroup

namespace HamiltonianAlgebra

open ComplexAlgebraicGroup

variable {G : ComplexAlgebraicGroup}

/-- The Hamiltonian algebra `Z` of `G` is `G × S`, for `S` a Kostant slice in `𝔤*`: the
symplectic subvariety of `T*G ≅ G × 𝔤*` with the restricted symplectic form, the action of `G`
by left translation and the restricted moment map.  Its algebra is that of the functions on
`T*G` modulo those vanishing on `G × S`; every function on it extends to a function on `T*G`
whose Hamiltonian vector field is tangent to `G × S`, and the bracket with such a function is
the restriction of the bracket on `T*G`. It is the bracket of the restricted
form, by `StatementNotions.isSliceBundle_iff_restrictedForm`.  For connected `G` a bundle of one
Kostant slice is a bundle of every other (`StatementNotions.isSliceBundle_iff_of_isKostantSlice`).
Every Kostant slice of a semisimple `G` has one, an algebra of functions on `G × S`
(`FurtherTheory.GinzburgKazhdan.exists_bundle`), and only one up to isomorphism
(`HamiltonianSliceSanity.isomorphic_of_isSliceBundle`).

See more: moore-tachikawa-2d-tqfts-whose p.7
Convention: a subvariety is symplectic when each function on it has an extension with tangent Hamiltonian field; these extensions then give the bracket of the restricted form. -/
def IsSliceBundle (S : Set (Module.Dual ℂ (PointDerivation ℂ G.functions)))
    (Z : HamiltonianAlgebra fun _ : Unit ↦ G) : Prop :=
  IsKostantSlice S ∧
  ∃ (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G)))
    (e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier) (π : T.carrier →ₐ[ℂ] Z.carrier),
    T.IsCotangentTrivialization e ∧ Function.Surjective π ∧
    (∀ x, π (e x) = 0 ↔ ∀ g, ∀ ν ∈ S, cotangentEval g ν x = 0) ∧
    (∀ z, ∃ a, π a = z ∧ ∀ b, π b = 0 → π (T.poisson.bracket a b) = 0) ∧
    (∀ a, (∀ b, π b = 0 → π (T.poisson.bracket a b) = 0) →
      ∀ b, π (T.poisson.bracket a b) = Z.poisson.bracket (π a) (π b)) ∧
    (∀ g a, π ((T.action (.inl ())).act g a) = (Z.action ()).act g (π a)) ∧
    ∀ ξ, π ((T.action (.inl ())).comoment ξ) = (Z.action ()).comoment ξ

end HamiltonianAlgebra
