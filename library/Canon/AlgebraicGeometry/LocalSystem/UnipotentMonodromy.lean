/-
Local systems on a punctured curve with a regular singularity and unipotent monodromy.
-/
import Canon.AffineGroup.GaugeTransform
import Canon.CharacterStack.Torsor
import Canon.RingTheory.LaurentSeries.Derivation
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Local systems with a regular singularity and unipotent monodromy at a point

Let `X` be a smooth projective connected curve over `ℂ` and `y` a point of it.  The punctured
curve `X ∖ {y}` is affine, and we describe `(X, y)` by the ring `B` of its functions together
with their Laurent expansions at `y` in a formal coordinate `t`.  For an affine algebraic group
`G = Spec H` over `ℂ`, a local system on `X ∖ {y}` is a `G`-torsor over `B` with a connection,
that is an equivariant lift of vector fields.

A trivialisation of the torsor over the punctured formal disc at `y` turns the connection into
`d/dt + φ` with `φ ∈ 𝔤 ⊗ ℂ⸨t⸩`.  The local system has a regular singularity with unipotent
monodromy at `y` when some such trivialisation makes the pole of `φ` at most simple with a
nilpotent residue `N`: the trivialisation extends the bundle across `y`, and the monodromy is
then conjugate to `exp (-2πi N)`.

## Main definitions

* `CurveAtPoint`: the pair `(X, y)`.
* `CurveAtPoint.LocalSystem C H`: bundles with connection on `X ∖ {y}`.
* `CurveAtPoint.LocalSystem.IsRegularSingularUnipotent`: the condition at `y`.
* `CurveAtPoint.LocalSystem.Iso`: isomorphisms of local systems.
* `CurveAtPoint.UnipotentLocalSystem C H`: local systems satisfying the condition.
-/

open scoped LaurentSeries TensorProduct

noncomputable section

open AffineGroup

/-- A **smooth projective connected complex curve with a chosen point** `(X, y)`, described by
the ring `B` of functions on the affine curve `X ∖ {y}` and their Laurent expansions at `y` in
a formal coordinate `t`.  Here `B` is a finitely generated Dedekind domain over `ℂ`; the only
functions without a pole at `y` are the constants, so `y` is the one point of `X` outside
`Spec B`; some quotient of two functions has a simple zero at `y`, so `t` is a coordinate
there; and some vector field on `X ∖ {y}` is non-zero near `y`.

See more: standard textbooks
Convention: `X` is connected and is the smooth completion of the affine curve `Spec B`; a choice of formal coordinate at `y` is part of the datum. -/
structure CurveAtPoint where
  /-- The functions on the punctured curve. -/
  B : Type
  [commRing : CommRing B]
  [algebra : Algebra ℂ B]
  [finiteType : Algebra.FiniteType ℂ B]
  [isDedekindDomain : IsDedekindDomain B]
  /-- The Laurent expansion at the point. -/
  expansion : B →ₐ[ℂ] ℂ⸨X⸩
  /-- The functions regular at the point are the constants. -/
  regular_eq_const : ∀ b : B, (∀ n < 0, (expansion b).coeff n = 0) →
    b ∈ Set.range (algebraMap ℂ B)
  /-- The variable of the expansion is a coordinate at the point. -/
  exists_uniformizer : ∃ a b : B, expansion a ≠ 0 ∧ expansion b ≠ 0 ∧
    (expansion b).order = (expansion a).order + 1
  /-- A vector field that is non-zero near the point. -/
  exists_vectorField : ∃ (δ : Derivation ℂ B B) (f : ℂ⸨X⸩), f ≠ 0 ∧
    ∀ b, expansion (δ b) = f * LaurentSeries.derivationT ℂ ℂ (expansion b)

namespace CurveAtPoint

instance instCommRing (C : CurveAtPoint) : CommRing C.B := C.commRing

instance instAlgebra (C : CurveAtPoint) : Algebra ℂ C.B := C.algebra

instance instFiniteType (C : CurveAtPoint) : Algebra.FiniteType ℂ C.B := C.finiteType

instance instIsDedekindDomain (C : CurveAtPoint) : IsDedekindDomain C.B := C.isDedekindDomain

variable (C : CurveAtPoint) (H : Type) [CommRing H] [HopfAlgebra ℂ H]

/-- A **local system** `(F, ∇)` on `X ∖ {y}` with structure group `G = Spec H`: an algebraic
`G`-bundle `F` on the punctured curve and a connection `∇` on it.  The connection is the lift
of each vector field `δ` on the curve to a horizontal vector field on the total space that
commutes with `G`, linear over the functions on the curve.

See more: frenkel-langlands-loop-groups p.353
See more: frenkel-langlands-loop-groups p.387
See more: fock-goncharov-moduli-local-systems p.43
See more: beilinson-drinfeld-hitchin p.4
Convention: `G` is any affine algebraic group over `ℂ`; bundles are torsors over the affine curve `Spec B` with `G` acting on the right; flatness is not asked, as every connection on a curve is flat. -/
structure LocalSystem [Algebra.FiniteType ℂ H] where
  /-- The bundle. -/
  bundle : Torsor ℂ H C.B
  /-- The horizontal lift of a vector field. -/
  lift : Derivation ℂ C.B C.B →+ Derivation ℂ bundle.carrier bundle.carrier
  lift_smul : ∀ (b : C.B) (δ : Derivation ℂ C.B C.B) (x : bundle.carrier),
    lift (b • δ) x = bundle.str b * lift δ x
  lift_str : ∀ (δ : Derivation ℂ C.B C.B) (b : C.B), lift δ (bundle.str b) = bundle.str (δ b)
  lift_equivariant : ∀ (δ : Derivation ℂ C.B C.B) (x : bundle.carrier),
    bundle.coact (lift δ x) = (lift δ : bundle.carrier →ₗ[ℂ] bundle.carrier).rTensor H
      (bundle.coact x)

variable {C H}

/-- The contraction `x ↦ ∑ p x₀ * φ x₁` of a form `φ` with the coaction `x ↦ ∑ x₀ ⊗ x₁` of a
torsor at its point `p`: the derivative of functions on the torsor along the vertical vector
`φ` at `p`. -/
def contract {k S P H : Type} [CommRing k] [CommRing S] [Algebra k S] [CommRing P] [Algebra k P]
    [CommRing H] [HopfAlgebra k H] (coact : P →ₐ[k] P ⊗[k] H) (p : P →ₐ[k] S)
    (φ : lieForms k H S) : P →ₗ[k] S :=
  LinearMap.mul' k S ∘ₗ TensorProduct.map p.toLinearMap φ.1 ∘ₗ coact.toLinearMap

namespace LocalSystem

variable [Algebra.FiniteType ℂ H] (E : LocalSystem C H)

/-- A trivialisation of the bundle over the punctured formal disc at the point: a section
there. -/
def FormalSection : Type :=
  {p : E.bundle.carrier →ₐ[ℂ] ℂ⸨X⸩ // p.comp E.bundle.str = C.expansion}

/-- The connection is `d/dt + φ` in the trivialisation given by the section `p`. -/
def HasForm (p : E.FormalSection) (φ : lieForms ℂ H ℂ⸨X⸩) : Prop :=
  ∀ (δ : Derivation ℂ C.B C.B) (f : ℂ⸨X⸩),
    (∀ b, C.expansion (δ b) = f * LaurentSeries.derivationT ℂ ℂ (C.expansion b)) →
      ∀ x, f * LaurentSeries.derivationT ℂ ℂ (p.1 x) - p.1 (E.lift δ x) =
        f * contract E.bundle.coact p.1 φ x

end LocalSystem

/-- The form `φ dt` has at most a simple pole at the centre of the disc. -/
def HasPoleLEOne (φ : lieForms ℂ H ℂ⸨X⸩) : Prop :=
  ∀ x, ∀ n < (-1 : ℤ), (φ.1 x).coeff n = 0

/-- The residue of the form `φ dt`, an element of the Lie algebra of `G`. -/
def residue (φ : lieForms ℂ H ℂ⸨X⸩) : H →ₗ[ℂ] ℂ where
  toFun x := (φ.1 x).coeff (-1)
  map_add' x y := by simp
  map_smul' c x := by
    rw [AffineGroup.lieForms_apply_smul, HahnSeries.algebraMap_apply',
      PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, Algebra.algebraMap_self, RingHom.id_apply]

/-- An element `N` of the Lie algebra of `G` is nilpotent: it acts locally nilpotently on the
functions on `G`, hence nilpotently in every finite-dimensional representation. -/
def IsNilpotent (N : H →ₗ[ℂ] ℂ) : Prop :=
  ∀ x : H, ∃ n : ℕ, (((TensorProduct.rid ℂ H).toLinearMap ∘ₗ N.lTensor H ∘ₗ
    Coalgebra.comul) ^ n) x = 0

/-- The form `φ dt` extends over the centre of the disc with a simple pole and nilpotent
residue. -/
def HasUnipotentPole (φ : lieForms ℂ H ℂ⸨X⸩) : Prop :=
  HasPoleLEOne φ ∧ IsNilpotent (residue φ)

namespace LocalSystem

/-- The local system has a **regular singularity with unipotent monodromy** at `y`: over the
punctured formal disc at `y` the bundle has a trivialisation, hence an extension across `y`, in
which the connection is `d/dt + φ` with at most a simple pole and with nilpotent residue.

See more: frenkel-langlands-loop-groups p.353
See more: frenkel-langlands-loop-groups p.387
See more: fock-goncharov-moduli-local-systems p.43
Convention: both conditions are read on the formal neighbourhood of `y`, as one extension with a simple pole and nilpotent residue `N`, for which the monodromy around `y` is conjugate to the unipotent element `exp (-2πi N)`. -/
def IsRegularSingularUnipotent [Algebra.FiniteType ℂ H] (E : LocalSystem C H) : Prop :=
  ∃ (p : E.FormalSection) (φ : lieForms ℂ H ℂ⸨X⸩), E.HasForm p φ ∧ HasUnipotentPole φ

/-- An **isomorphism** of local systems on `X ∖ {y}`: an isomorphism of `G`-bundles over the
punctured curve that carries one connection to the other.

See more: standard textbooks
Convention: it is given by the map on functions, from those on the bundle of `E` to those on the bundle of `E'`. -/
structure Iso [Algebra.FiniteType ℂ H] (E E' : LocalSystem C H) where
  /-- The isomorphism on functions. -/
  toAlgEquiv : E.bundle.carrier ≃ₐ[ℂ] E'.bundle.carrier
  isHom : Torsor.IsHom (AlgHom.id ℂ C.B) E.bundle E'.bundle toAlgEquiv.toAlgHom
  map_lift : ∀ (δ : Derivation ℂ C.B C.B) (x : E.bundle.carrier),
    toAlgEquiv (E.lift δ x) = E'.lift δ (toAlgEquiv x)

end LocalSystem

variable (C H)

/-- A **local system on `X` with regular singularity and unipotent monodromy at `y`**: a pair
`(F, ∇)` on `X ∖ {y}` satisfying both conditions at `y`.  Two of them are isomorphic when
there is a `CurveAtPoint.LocalSystem.Iso` between them.

See more: frenkel-langlands-loop-groups p.353
See more: frenkel-langlands-loop-groups p.387
See more: fock-goncharov-moduli-local-systems p.43
Convention: the structure group is any affine algebraic group over `ℂ`, for example the Langlands dual of a reductive group. -/
def UnipotentLocalSystem [Algebra.FiniteType ℂ H] : Type 1 :=
  {E : LocalSystem C H // E.IsRegularSingularUnipotent}

variable {C H} in
/-- The underlying bundle with connection on `X ∖ {y}`. -/
def UnipotentLocalSystem.toLocalSystem [Algebra.FiniteType ℂ H] (U : UnipotentLocalSystem C H) :
    LocalSystem C H :=
  U.1

end CurveAtPoint
