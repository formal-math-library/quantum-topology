/-
Holomorphic symplectic varieties with Hamiltonian actions of two groups, and their composition.
-/
import Canon.AlgebraicGeometry.Hamiltonian.CotangentFunctions
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Basic
import Canon.Lemmas.InvariantTheory.Comodule.Points

/-!
# Symplectic correspondences between complex algebraic groups

Moore and Tachikawa take as morphisms between complex algebraic groups the holomorphic symplectic
varieties with a Hamiltonian action of both groups and a commuting action of `ℂ^×` that scales the
symplectic form, up to isomorphism.  Such a variety is called a correspondence here.  It is affine
and is given by its coordinate ring.  Correspondences compose by symplectic reduction by the
diagonal copy of the middle group.

## Main definitions

* `FurtherTheorems.MooreTachikawa.Scaling P`: an action of `ℂ^×` of weight `-2` on the symplectic form.
* `FurtherTheorems.MooreTachikawa.Correspondence G H`: a symplectic variety with scaling and with
  commuting Hamiltonian actions of `G` and `H`.
* `Correspondence.Isomorphic`: the identification of correspondences.
* `Correspondence.IsComposite X Y Z`: the correspondence `Z` is the symplectic reduction of `X × Y`
  by the middle group.
* `Correspondence.IsCotangent T`: the correspondence `T` is the cotangent bundle of the group.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup
open LaurentPolynomial (T)

namespace FurtherTheorems.MooreTachikawa

/-- An algebraic action `ψ` of `ℂ^×` on an affine Poisson scheme that scales a symplectic form with
weight `-2`, `ψ_t^* ω = t⁻² ω`.  It is given by a coaction of the Laurent polynomials on the
coordinate ring.  The law is stated for the Poisson bracket.  On a holomorphic symplectic variety it
says exactly that `ψ_t^* ω = t⁻² ω` for the symplectic form
(`FurtherTheorems.MooreTachikawa.exists_scaling_iff_isPullbackForm`).

See more: moore-tachikawa-2d-tqfts-whose p.5
Convention: a point `t` acts on functions through `ψ_{t⁻¹}`, as the points of the groups do, so the law reads `t² • t {a, b} = {t a, t b}`, where `t²` is the value `t (T 2)` of a Laurent polynomial. -/
structure Scaling {A : Type} [CommRing A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A) where
  /-- The coaction of the functions on `ℂ^×`. -/
  coaction : RightComodule ℂ (LaurentPolynomial ℂ) A
  /-- The coaction preserves one. -/
  coact_one : coaction.coact 1 = 1
  /-- The coaction preserves products. -/
  coact_mul : ∀ a b, coaction.coact (a * b) = coaction.coact a * coaction.coact b
  /-- The symplectic form has weight `-2`. -/
  scale_bracket : ∀ (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (a b : A),
    t (T 2) • coaction.formAction t.toLinearMap (P.bracket a b) =
      P.bracket (coaction.formAction t.toLinearMap a) (coaction.formAction t.toLinearMap b)

namespace Scaling

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}

/-- The coaction as an algebra map. -/
def coactAlgHom (s : Scaling P) : A →ₐ[ℂ] A ⊗[ℂ] LaurentPolynomial ℂ :=
  AlgHom.ofLinearMap s.coaction.coact s.coact_one s.coact_mul

/-- The automorphism of the coordinate ring by which a point of `ℂ^×` acts. -/
def act (s : Scaling P) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) : A →ₐ[ℂ] A :=
  (Algebra.TensorProduct.rid ℂ ℂ A).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℂ A) t).comp s.coactAlgHom)

theorem isAlgebraCoaction (s : Scaling P) : s.coaction.IsAlgebraCoaction :=
  ⟨s.coact_one, s.coact_mul⟩

theorem act_apply (s : Scaling P) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (x : A) :
    s.act t x = s.coaction.formAction t.toLinearMap x :=
  s.isAlgebraCoaction.point_apply t x

theorem act_bracket (s : Scaling P) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (a b : A) :
    t (T 2) • s.act t (P.bracket a b) = P.bracket (s.act t a) (s.act t b) := by
  rw [act_apply, act_apply, act_apply, s.scale_bracket]

/-- A scaling is a comodule algebra whose points scale the bracket. -/
theorem exists_of_point {C : RightComodule ℂ (LaurentPolynomial ℂ) A} (hC : C.IsAlgebraCoaction)
    (h : ∀ t a b, t (T 2) • hC.point t (P.bracket a b) = P.bracket (hC.point t a) (hC.point t b)) :
    ∃ s : Scaling P, ∀ t, s.act t = hC.point t := by
  have hp : ∀ t x, C.formAction (AlgHom.toLinearMap t) x = hC.point t x :=
    fun t x ↦ (hC.point_apply t x).symm
  exact ⟨⟨C, hC.coact_one, hC.coact_mul, fun t a b ↦ by rw [hp, hp, hp, h]⟩, fun t ↦ rfl⟩

end Scaling

/-- A symplectic correspondence from the group `G` to the group `H`: an affine holomorphic
symplectic variety, given by its coordinate ring, with commuting Hamiltonian actions of `G` and `H`
and an action of `ℂ^×` that commutes with them and scales the symplectic form with weight `-2`.
Every symplectic variety with such actions and finitely many symplectic leaves is exactly one
correspondence (`FurtherTheorems.MooreTachikawa.Correspondence.exists_isomorphic_iff_isModel`).

See more: moore-tachikawa-2d-tqfts-whose p.5
Convention: all smooth affine varieties are included, and reduced singular ones with finitely many symplectic leaves, so that quotients stay in the class; the groups are any affine algebraic ones; the moment maps are data, each fixed by the other group and of the weight of the symplectic form. -/
structure Correspondence (G H : ComplexAlgebraicGroup) where
  /-- The coordinate ring. -/
  carrier : Type
  [commRing : CommRing carrier]
  [algebra : Algebra ℂ carrier]
  /-- The Poisson bracket of the symplectic form. -/
  poisson : PoissonAlgebra ℂ carrier
  /-- The variety is holomorphic symplectic. -/
  isSymplectic : poisson.IsHolomorphicSymplecticVariety
  /-- The Hamiltonian vectors span the tangent vectors of each closed subvariety at its generic
  point: there are finitely many symplectic leaves. -/
  isHolonomic : GarsideBaxter.MooreTachikawa.IsHolonomic poisson
  /-- The Hamiltonian action of the source. -/
  source : HamiltonianAction poisson G
  /-- The Hamiltonian action of the target. -/
  target : HamiltonianAction poisson H
  /-- The two groups commute. -/
  act_comm : ∀ g h x, source.act g (target.act h x) = target.act h (source.act g x)
  /-- The source fixes the moment map of the target. -/
  source_comoment : ∀ g η, source.act g (target.comoment η) = target.comoment η
  /-- The target fixes the moment map of the source. -/
  target_comoment : ∀ h ξ, target.act h (source.comoment ξ) = source.comoment ξ
  /-- The action of `ℂ^×`. -/
  scaling : Scaling poisson
  /-- The scaling commutes with the source. -/
  scale_source : ∀ t g x, scaling.act t (source.act g x) = source.act g (scaling.act t x)
  /-- The scaling commutes with the target. -/
  scale_target : ∀ t h x, scaling.act t (target.act h x) = target.act h (scaling.act t x)
  /-- The moment map of the source has the weight of the symplectic form. -/
  scale_source_comoment : ∀ t ξ,
    scaling.act t (source.comoment ξ) = t (T 2) • source.comoment ξ
  /-- The moment map of the target has the weight of the symplectic form. -/
  scale_target_comoment : ∀ t η,
    scaling.act t (target.comoment η) = t (T 2) • target.comoment η

namespace Correspondence

variable {G H K : ComplexAlgebraicGroup}

instance instCommRing (X : Correspondence G H) : CommRing X.carrier := X.commRing

instance instAlgebra (X : Correspondence G H) : Algebra ℂ X.carrier := X.algebra

/-- An isomorphism of symplectic correspondences, on functions: it respects the symplectic forms and
commutes with both groups and with the scalings.

See more: moore-tachikawa-2d-tqfts-whose p.5
Convention: the moment maps are data, so an isomorphism respects them. -/
structure IsIsomorphism (X Y : Correspondence G H) (e : X.carrier ≃ₐ[ℂ] Y.carrier) : Prop where
  /-- The isomorphism respects the symplectic forms. -/
  bracket : ∀ a b, e (X.poisson.bracket a b) = Y.poisson.bracket (e a) (e b)
  /-- It commutes with the source. -/
  source_act : ∀ g a, e (X.source.act g a) = Y.source.act g (e a)
  /-- It commutes with the target. -/
  target_act : ∀ h a, e (X.target.act h a) = Y.target.act h (e a)
  /-- It respects the moment maps of the source. -/
  source_comoment : ∀ ξ, e (X.source.comoment ξ) = Y.source.comoment ξ
  /-- It respects the moment maps of the target. -/
  target_comoment : ∀ η, e (X.target.comoment η) = Y.target.comoment η
  /-- It commutes with the scalings. -/
  scaling_act : ∀ t a, e (X.scaling.act t a) = Y.scaling.act t (e a)

/-- Two correspondences are isomorphic. -/
def Isomorphic (X Y : Correspondence G H) : Prop :=
  ∃ e, IsIsomorphism X Y e

/-- The functions on `X × Y` that the diagonal middle group fixes. -/
def invariants (X : Correspondence G H) (Y : Correspondence H K) :
    Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier) :=
  ⨅ h : H.Point, AlgHom.equalizer
    (Algebra.TensorProduct.map (X.target.act h) (Y.source.act h)) (AlgHom.id ℂ _)

/-- The functions on `X × Y` that vanish where the moment map of the diagonal middle group does. -/
def zeroLocusIdeal (X : Correspondence G H) (Y : Correspondence H K) :
    Ideal (X.carrier ⊗[ℂ] Y.carrier) :=
  (Ideal.span (Set.range fun η : H.LieAlg ↦
    X.target.comoment η ⊗ₜ[ℂ] (1 : Y.carrier) +
      (1 : X.carrier) ⊗ₜ[ℂ] Y.source.comoment η)).radical

/-- The correspondence `Z` is the holomorphic symplectic quotient of `X × Y` by the diagonal copy of
the middle group `H`: the quotient by `H` of the points where the moment maps of `X` and `Y` add up
to zero.  The map `π` restricts invariant functions to these points.  The symplectic form, the
groups `G` and `K` with their moment maps and the scaling come from `X × Y`.  For a reductive group
`H` it is the symplectic composite of the Hamiltonian varieties `X` and `Y`
(`Supplements.Hamiltonian.isSymplecticComposite_toVariety_iff`).

See more: moore-tachikawa-2d-tqfts-whose p.5
Convention: the quotient is affine and reduced, and its functions are the restrictions of the invariant functions on `X × Y`, which for a reductive group are all the invariant functions on the zero locus. -/
structure IsReduction (X : Correspondence G H) (Y : Correspondence H K) (Z : Correspondence G K)
    (π : invariants X Y →ₐ[ℂ] Z.carrier) : Prop where
  /-- Every function on the quotient comes from an invariant function. -/
  surjective : Function.Surjective π
  /-- An invariant function vanishes on the quotient when it vanishes on the zero locus. -/
  eq_zero_iff : ∀ z, π z = 0 ↔ (z : X.carrier ⊗[ℂ] Y.carrier) ∈ zeroLocusIdeal X Y
  /-- The bracket comes from that of `X × Y`. -/
  bracket : ∀ z w : invariants X Y, ∃ r : invariants X Y,
    (r : X.carrier ⊗[ℂ] Y.carrier) = (X.poisson.tensorProduct Y.poisson).bracket z w ∧
      π r = Z.poisson.bracket (π z) (π w)
  /-- The source acts through `X`. -/
  source_act : ∀ (g : G.Point) (z : invariants X Y), ∃ r : invariants X Y,
    (r : X.carrier ⊗[ℂ] Y.carrier) =
      Algebra.TensorProduct.map (X.source.act g) (AlgHom.id ℂ Y.carrier) z ∧
        π r = Z.source.act g (π z)
  /-- The target acts through `Y`. -/
  target_act : ∀ (k : K.Point) (z : invariants X Y), ∃ r : invariants X Y,
    (r : X.carrier ⊗[ℂ] Y.carrier) =
      Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) (Y.target.act k) z ∧
        π r = Z.target.act k (π z)
  /-- The moment map of the source comes from `X`. -/
  source_comoment : ∀ ξ, ∃ r : invariants X Y,
    (r : X.carrier ⊗[ℂ] Y.carrier) = X.source.comoment ξ ⊗ₜ 1 ∧ π r = Z.source.comoment ξ
  /-- The moment map of the target comes from `Y`. -/
  target_comoment : ∀ ζ, ∃ r : invariants X Y,
    (r : X.carrier ⊗[ℂ] Y.carrier) = 1 ⊗ₜ Y.target.comoment ζ ∧ π r = Z.target.comoment ζ
  /-- The scaling comes from both factors. -/
  scaling_act : ∀ (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (z : invariants X Y), ∃ r : invariants X Y,
    (r : X.carrier ⊗[ℂ] Y.carrier) =
      Algebra.TensorProduct.map (X.scaling.act t) (Y.scaling.act t) z ∧
        π r = Z.scaling.act t (π z)

/-- The correspondence `Z` is the composite of `X` and `Y`. -/
def IsComposite (X : Correspondence G H) (Y : Correspondence H K) (Z : Correspondence G K) : Prop :=
  ∃ π, IsReduction X Y Z π

/-- The isomorphism `e` identifies the correspondence `C` from `G` to itself with the cotangent
bundle `T*G ≅ G × 𝔤*`, trivialised by left-invariant forms, on which `(a, b)` acts by
`(g, ν) ↦ (a g b⁻¹, Ad*_b ν)`.  An element of `𝔤` is a linear function on the fibre `𝔤*`.  Such an
isomorphism exists exactly when `C` is `T*G` with its canonical symplectic form, the action by left
and right translations and the scaling of the fibres
(`FurtherTheorems.MooreTachikawa.Correspondence.isCotangent_iff_canonicalForm`).

See more: moore-tachikawa-2d-tqfts-whose p.5
Convention: the canonical symplectic form has the sign for which the moment maps of left and right translation, `ν (Ad_{g⁻¹} ξ)` and `-ν η`, generate the actions `f ↦ d/dt f(exp(-tξ) x)`; the group `ℂ^×` fixes `G` and scales the fibre. -/
structure IsTrivialization (C : Correspondence G G) (e : G.CotangentFunctions ≃ₐ[ℂ] C.carrier) :
    Prop where
  /-- Functions on the group commute. -/
  bracket_base : ∀ f f', C.poisson.bracket (e (baseFunction f)) (e (baseFunction f')) = 0
  /-- A linear function on the fibre differentiates functions on the group. -/
  bracket_fibre_base : ∀ η f, C.poisson.bracket (e (fibreFunction η)) (e (baseFunction f)) =
    -e (baseFunction (TensorProduct.rid ℂ G.functions
      ((PointDerivation.toForm ℂ G.functions η).lTensor G.functions (Coalgebra.comul f))))
  /-- The bracket of linear functions on the fibre is minus the Lie bracket. -/
  bracket_fibre : ∀ η η', C.poisson.bracket (e (fibreFunction η)) (e (fibreFunction η')) =
    -e (fibreFunction ⁅η, η'⁆)
  /-- The source translates the group on the left. -/
  source_base : ∀ g f, C.source.act g (e (baseFunction f)) =
    e (baseFunction (leftShift (pointInv g) f))
  /-- The source fixes the fibre coordinates. -/
  source_fibre : ∀ g η, C.source.act g (e (fibreFunction η)) = e (fibreFunction η)
  /-- The target translates the group on the right. -/
  target_base : ∀ g f, C.target.act g (e (baseFunction f)) = e (baseFunction (rightShift g f))
  /-- The target acts on the fibre coordinates by the adjoint action. -/
  target_fibre : ∀ g η, C.target.act g (e (fibreFunction η)) =
    e (fibreFunction (PointDerivation.adjoint g η))
  /-- The moment map of the source. -/
  source_comoment : ∀ (g : G.Point) (ξ : G.LieAlg),
    restrictFibre g (e.symm (C.source.comoment ξ)) =
      SymmetricAlgebra.ι ℂ G.LieAlg (PointDerivation.adjoint (pointInv g) ξ)
  /-- The moment map of the target. -/
  target_comoment : ∀ η, C.target.comoment η = -e (fibreFunction η)
  /-- The scaling fixes the group. -/
  scaling_base : ∀ t f, C.scaling.act t (e (baseFunction f)) = e (baseFunction f)
  /-- The scaling has weight two on the fibre coordinates. -/
  scaling_fibre : ∀ t η, C.scaling.act t (e (fibreFunction η)) = t (T 2) • e (fibreFunction η)

/-- The correspondence `C` is the cotangent bundle of the group. -/
def IsCotangent (C : Correspondence G G) : Prop :=
  ∃ e, IsTrivialization C e

end Correspondence

end FurtherTheorems.MooreTachikawa
