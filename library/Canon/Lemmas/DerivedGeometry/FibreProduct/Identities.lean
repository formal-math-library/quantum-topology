import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.AffineOpens
import Canon.Lemmas.DerivedGeometry.Laft.FibreProduct
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Invariance
import Canon.Lemmas.InfinityCat.PathPointInitial
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineStack

/-!
# The fibre product of identities of an affine scheme

The fibre product of `X` with itself over `X` is equivalent to `X`.  So if `X` is the spectrum of an
algebra, it is the spectrum of the same algebra.

## Main results

* `DerivedGeometry.Prestack.exists_isStronglyInitial_fibreProduct_id`
* `DerivedGeometry.Prestack.isSchemeAlmostFiniteType_fibreProduct_of_isStronglyInitial`
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X : Prestack k}

/-- The diagonal of `X`, with values in the fibre product of identities. -/
private noncomputable def diagonalId (X : Prestack k) : X ⟶ fibreProduct (𝟙 X) (𝟙 X) :=
  ObjectProperty.homMk (InfinityCat.pathFibreProduct.lift (𝟙 _) (𝟙 _) rfl)

private theorem isEquivalence_diagonalId (X : Prestack k) :
    InfinityCat.IsEquivalence (Hom.points (diagonalId X)) :=
  have := animatedAlgebras.quasicategory k
  InfinityCat.pathFibreProduct.isEquivalence_lift_id (𝟙 X.obj) X.property X.property

variable {x : X.points _⦋0⦌} (hx : InfinityCat.IsStronglyInitial x)
include hx

/-- The fibre product of identities of the spectrum of an algebra is one of the same algebra. -/
theorem exists_isStronglyInitial_fibreProduct_id :
    ∃ p : (fibreProduct (𝟙 X) (𝟙 X)).points _⦋0⦌, InfinityCat.IsStronglyInitial p ∧
      (fibreProduct (𝟙 X) (𝟙 X)).proj.app _ p = X.proj.app _ x :=
  ⟨_, (isEquivalence_diagonalId X).isStronglyInitial_app hx,
    congrArg (fun ψ => ψ.app (op ⦋0⦌) x) (Over.w (diagonalId X).hom)⟩

/-- The fibre product of identities of an affine scheme almost of finite type is one. -/
theorem isSchemeAlmostFiniteType_fibreProduct_of_isStronglyInitial [Algebra ℚ k]
    (hX : IsSchemeAlmostFiniteType X) :
    IsSchemeAlmostFiniteType (fibreProduct (𝟙 X) (𝟙 X)) := by
  have := animatedAlgebras.quasicategory k
  have hφ := isEquivalence_diagonalId X
  have hp := hφ.isStronglyInitial_app hx
  obtain ⟨X₀, e, he, hs⟩ := hX.2.2
  obtain ⟨e', he'⟩ := (exists_isUnderlyingScheme_iff (φ := diagonalId X)
    (isWeakEquivalence_fibre_of_isEquivalence _ hφ)).1 ⟨e, he⟩
  refine ⟨⟨FurtherNotions.isDerivedStack_of_isStronglyInitial (fibreProduct (𝟙 X) (𝟙 X)).property hp, 1,
      fun _ => Set.univ,
      fun _ => ⟨fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩,
        ⟨(Hom.points (diagonalId X)).app _ x, fun _ => trivial⟩, fun n σ hσ => ?_⟩,
      fun x _ => ⟨0, trivial⟩⟩,
    isLocallyAlmostOfFiniteType_fibreProduct _ _ hX.2.1 hX.2.1 hX.2.1, X₀, e', he', hs⟩
  obtain ⟨τ, hτ⟩ := hp n (σ ≫ (InfinityCat.fullSubcomplex _ Set.univ).ι) (congrArg Subtype.val hσ)
  exact AffineOpens.exists_extension_of_mem σ τ hτ

end DerivedGeometry.Prestack
