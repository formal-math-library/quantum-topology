import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.AffineLine
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.LinearMonoidAlgebra

/-!
# The affine line over an Eilenberg-MacLane spectrum

For a commutative ring `A` the affine line over the ring spectrum `HA` is a toric variety.

## Main definitions

* `ComplementaryLemmas.LinearSphereRing.monoidAlgebra`: the monoid algebras over `HA`, as a functor.
* `ComplementaryLemmas.LinearSphereRing.affineLine`: the affine line over `HA`.
-/

open CategoryTheory FurtherNotions PointedCone AlgebraicGeometry.Spectral

noncomputable section

namespace ComplementaryLemmas.LinearSphereRing

open SpectralScheme

/-- Maps of ring spectra are determined by their values. -/
theorem hom_ext_apply {A B : CommutativeRingSpectrum} {φ ψ : A ⟶ B}
    (h : ∀ n x, φ.hom.f n x = ψ.hom.f n x) : φ = ψ := by
  obtain ⟨⟨⟨f, _, _, _, _⟩, _, _⟩⟩ := φ
  obtain ⟨⟨⟨g, _, _, _, _⟩, _, _⟩⟩ := ψ
  obtain rfl : f = g := funext fun n => funext (h n)
  rfl

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

theorem ringMap_comp (g : A →+* B) (h : B →+* C) : ringMap (h.comp g) = ringMap g ≫ ringMap h :=
  hom_ext_apply fun _ _ => ext_value fun _ => rfl

variable (A)

theorem ringMap_id : ringMap (.id A) = 𝟙 (linearSphereRing A) :=
  hom_ext_apply fun _ _ => ext_value fun _ => rfl

/-- The functor that sends a commutative monoid `M` to the monoid algebra `H(A[M])` of `HA`. -/
def monoidAlgebra : CommMonCat.{0} ⥤ Under (linearSphereRing A) where
  obj M := Under.mk (ringMap (algebraMap A (MonoidAlgebra A M)))
  map f := Under.homMk (ringMap (MonoidAlgebra.mapDomainRingHom A f.hom))
    ((ringMap_comp _ _).symm.trans
      (congrArg ringMap (MonoidAlgebra.mapDomainRingHom_comp_algebraMap f.hom)))
  map_id _ := Under.UnderMorphism.ext
    ((congrArg ringMap MonoidAlgebra.mapDomainRingHom_id).trans (ringMap_id _))
  map_comp f g := Under.UnderMorphism.ext
    ((congrArg ringMap (MonoidAlgebra.mapDomainRingHom_comp g.hom f.hom)).trans (ringMap_comp _ _))

/-- The elements of `M` as points of the monoid algebra, natural in `M`. -/
def basis : 𝟭 CommMonCat.{0} ⟶ monoidAlgebra A ⋙ Under.forget _ ⋙ strictPoints where
  app M := ConcreteCategory.ofHom (basisPoint A M)
  naturality M N f := CommMonCat.hom_ext (MonoidHom.ext fun m => by
    refine (MulEquiv.symm_apply_eq (pointsEquiv _)).2 (Eq.symm ?_)
    refine (congrArg (MonoidAlgebra.mapDomainRingHom A f.hom)
      ((pointsEquiv _).apply_symm_apply (MonoidAlgebra.of A M m))).trans ?_
    exact MonoidAlgebra.mapDomain_single)

/-- **The affine line over `HA`** as a toric variety. -/
def affineLine {F : RationalPolyhedralFan ℤ} (hF : F.cones = {⊥, positive ℤ ℤ}) :
    ToricVariety (linearSphereRing A) F :=
  AffineLine.toricVariety hF (G := dualMonoids F.cones ⋙ monoidAlgebra A)
    (χ := Functor.whiskerLeft (dualMonoids F.cones) (basis A))
    fun σ => isMonoidAlgebra A ((dualMonoids F.cones).obj σ)

end ComplementaryLemmas.LinearSphereRing
