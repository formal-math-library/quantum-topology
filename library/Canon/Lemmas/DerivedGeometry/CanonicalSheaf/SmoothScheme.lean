import Canon.DerivedGeometry.CanonicalSheaf
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Smooth

/-!
# Smooth schemes of pure dimension, recognised by their underlying schemes

## Main results

* `DerivedGeometry.Prestack.HasAffineOpenCover.of_finite`: finite affine covers are affine covers.
* `DerivedGeometry.Prestack.isSmoothOfDimension_of_isUnderlyingScheme`: a classical derived stack
  with an affine cover is a smooth scheme of pure dimension when an underlying scheme is one.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- A finite cover by affine Zariski opens is a cover by affine Zariski opens. -/
theorem HasAffineOpenCover.of_finite
    (h : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Y.proj) : HasAffineOpenCover Y := by
  intro x hx
  obtain ⟨n, P, hP, hcov⟩ := h
  obtain ⟨i, hi⟩ := hcov x hx
  obtain ⟨⟨y, hy⟩, hinit⟩ := (hP i).2
  obtain ⟨a⟩ := hinit.nonempty_edge ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hi⟩
  exact ⟨y, ⟨P i, (hP i).1, hy, hinit⟩, ⟨a.map (InfinityCat.fullSubcomplex Y.points (P i)).ι⟩⟩

/-- A derived stack with a cover by affine opens that are spectra of ordinary algebras is a smooth
scheme of pure dimension `d` when a scheme underlying it is smooth of relative dimension `d`. -/
theorem isSmoothOfDimension_of_isUnderlyingScheme (hY : IsDerivedStack Y.obj)
    (hcov : HasAffineOpenCover Y)
    (hcl : ∀ y, IsAffineOpenPoint Y y → animatedAlgebras.IsTruncated 0 (Y.proj.app _ y))
    {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {e : (classicalPoints Y.obj).left ⟶ schemePointsNerve X₀} (he : IsUnderlyingScheme Y.obj X₀ e)
    {d : ℕ} (hd : SmoothOfRelativeDimension d X₀.hom) : IsSmoothOfDimension Y d := by
  refine ⟨hY, hcov, fun y hy => ⟨hcl y hy, ?_⟩⟩
  obtain ⟨F, hF⟩ := exists_openImmersion_of_isAffineOpenPoint he y hy
  have : SmoothOfRelativeDimension 0 F.left := inferInstance
  have h : SmoothOfRelativeDimension (0 + d) (F.left ≫ X₀.hom) := inferInstance
  rwa [Over.w F, zero_add] at h

end DerivedGeometry.Prestack

end
