import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionFunctorSheaf
import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionGroup
import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionRepresentable
import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionUniversal
import Canon.Lemmas.ClassicalLanglands.Connection.ForgetfulHom
import Canon.Lemmas.ClassicalLanglands.Connection.OneFormKernel
import Canon.Lemmas.ClassicalLanglands.Connection.OneForms
import Canon.Lemmas.ClassicalLanglands.Connection.TotalSpaceGeometry
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.DimensionLower

/-!
# The moduli scheme of line bundles with connection on an abelian variety

Over a dual `(B, Q)` of an abelian variety `A` of dimension `g` the rigidified line bundles with
integrable connection have a fine moduli scheme `S`: a smooth connected commutative group scheme
of dimension `2g`, whose group law is the tensor product, affine and smooth over `B` by the
homomorphism forgetting the connection, with the vector group of the one-forms as kernel.

## Main results

* `ClassicalLanglands.exists_connectionModuli`: the moduli scheme.
* `ClassicalLanglands.exists_connectionModuli_representableBy`: with its universal derivatives.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  DerivedGeometry

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj B]
  [IsAbelianVariety B]

/-- The fine moduli scheme of rigidified line bundles with integrable connection on an abelian
variety, as the scheme over the dual representing the commuting derivatives along an invariant
frame on the pullbacks of the Poincaré bundle, with the universal derivatives. -/
theorem exists_connectionModuli_representableBy [IsCommMonObj A] (F : InvariantFrame A) {g : ℕ}
    (hg : topologicalKrullDim A.left = g)
    {Q : RigidifiedLineBundle η[A] B} (hQ : IsDualAbelianVariety A B Q) (hT : Q.IsTensorLaw) :
    ∃ (V : Over B.left) (_ : GrpObj ((Over.map B.hom).obj V))
      (P : ConnectionLineBundle A ((Over.map B.hom).obj V))
      (e : (connectionFunctor F Q.bundle.2).RepresentableBy V)
      (φ₀ : (Scheme.Modules.pullback (A ◁ point V).left).obj Q.bundle.1 ≅ P.obj),
      P.IsUniversal ∧ P.IsTensorLaw ∧ IsCommMonObj ((Over.map B.hom).obj V) ∧
        SmoothOfRelativeDimension (2 * g) ((Over.map B.hom).obj V).hom ∧
        ConnectedSpace ((Over.map B.hom).obj V).left ∧ IsMonHom (point V) ∧
        Flat (point V).left ∧ AlgebraicGeometry.Surjective (point V).left ∧
        IsAffineHom (point V).left ∧ SmoothOfRelativeDimension g (point V).left ∧
        P.IsForgetfulMap Q (point V) ∧ P.HasOneFormKernel (point V) ∧
        (Scheme.Modules.pullback (sectionAlong η[A] ((Over.map B.hom).obj V)).left).map φ₀.hom ≫
          P.toRigidified.rigidification.hom = (Q.pullback (point V)).rigidification.hom ∧
        (FrameDerivative.ofConnection P.connection).congrIso φ₀ = e.homEquiv (𝟙 V) := by
  have := IsAbelianVariety.smooth A
  have := IsAbelianVariety.isIntegral B
  have hF : F.rank = g := F.rank_eq hg
  obtain ⟨V, ⟨e⟩, haff, hsm, hirr, hsurj⟩ := exists_representableBy_connectionFunctor F
    (isUnit_iff_ne_zero.2 two_ne_zero) Q.bundle.2 ⟨Q.rigidification⟩ hQ.hasPicZeroFibres
  obtain ⟨P, φ₀, hP, hπ, hφ₀, ha₀⟩ := exists_isUniversal_of_representableBy F hQ e
  obtain ⟨_, hlaw, hcomm⟩ := ConnectionLineBundle.exists_grpObj_isTensorLaw F hP
  rw [hF] at hsm
  have : SmoothOfRelativeDimension g (point V).left := hsm
  have : GeometricallyIrreducible (point V).left := hirr
  obtain ⟨hconn, hdim⟩ := connectedSpace_and_smoothOfRelativeDimension_total (point V) (n := g)
    (hQ.topologicalKrullDim_eq hT hg)
  have : Smooth (point V).left := SmoothOfRelativeDimension.smooth g _
  have hmon : IsMonHom (point V) := hπ.isMonHom hlaw hQ hT
  exact ⟨V, inferInstance, P, e, φ₀, hP, hlaw, hcomm, two_mul g ▸ hdim, hconn, hmon,
    inferInstance, hsurj, haff, hsm, hπ,
    ConnectionLineBundle.hasOneFormKernel hQ hT hP hlaw hπ, hφ₀, ha₀⟩

/-- The fine moduli scheme of rigidified line bundles with integrable connection on an abelian
variety, over its dual. -/
theorem exists_connectionModuli {g : ℕ} (hg : topologicalKrullDim A.left = g)
    {Q : RigidifiedLineBundle η[A] B} (hQ : IsDualAbelianVariety A B Q) (hT : Q.IsTensorLaw) :
    ∃ (S : Over (Spec (CommRingCat.of k))) (_ : GrpObj S) (P : ConnectionLineBundle A S)
      (π : S ⟶ B),
      P.IsUniversal ∧ P.IsTensorLaw ∧ IsCommMonObj S ∧ SmoothOfRelativeDimension (2 * g) S.hom ∧
        ConnectedSpace S.left ∧ IsMonHom π ∧ Flat π.left ∧ AlgebraicGeometry.Surjective π.left ∧
        IsAffineHom π.left ∧ SmoothOfRelativeDimension g π.left ∧ P.IsForgetfulMap Q π ∧
        P.HasOneFormKernel π := by
  have : IsCommMonObj A := IsAbelianVariety.isCommMonObj A
  have := IsAbelianVariety.smooth A
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  obtain ⟨V, i, P, -, -, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, -, -⟩ :=
    exists_connectionModuli_representableBy F hg hQ hT
  exact ⟨_, i, P, point V, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩

end ClassicalLanglands

end
