/-
The homology of the image of a projection.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.GradedHomology
import Canon.Lemmas.ChainFactorization.DerivedExtension.Projection

/-!
# The homology of the image of a projection

Quasi-isomorphisms that commute with projections keep the homology of the images.

## Main definitions

* `ChainFactorization.DerivedExtension.GComplex.toFamily`: a complex as a family with one member.

## Main results

* `ChainFactorization.ClosedSector.hasHomology_image_iff`
* `ChainFactorization.ClosedSector.mem_range_iff_of_isHomologyIso`
-/

universe w v u

namespace ChainFactorization

open CategoryTheory DerivedExtension

/-- A complex as a family with one member. -/
@[reducible]
def DerivedExtension.GComplex.toFamily {R : Type w} [CommRing R] (C : GComplex.{w, v} R) :
    ComplexFamily.{w, v} R Unit where
  obj _ := C.carrier
  deg _ := C.deg
  decomposition _ := C.decomposition
  d _ := C.d
  d_mem := C.d_mem
  d_d := C.d_d

namespace ClosedSector

variable {K : Type u} [Field K] {C D : GComplex.{u, u} K} {P : C.Projection} {Q : D.Projection}
  {H : ℤ → ModuleCat.{u} K}

/-- **Quasi-isomorphisms that commute with projections** keep the homology of the images. -/
theorem hasHomology_image_iff {f : C.carrier →ₗ[K] D.carrier}
    (hf : ∀ {n : ℤ} {x : C.carrier}, x ∈ C.deg n → f x ∈ D.deg n)
    (h : ∀ x, f (P.proj x) = Q.proj (f x)) (hq : IsHomologyIso C.d D.d f) :
    HasHomology P.image.toFamily () H ↔ HasHomology Q.image.toFamily () H :=
  ⟨fun H => H.map hf (GComplex.Projection.isHomologyIso_restrict h hq),
    fun H => H.comap hf (GComplex.Projection.isHomologyIso_restrict h hq)⟩

/-- **Quasi-isomorphisms to the image of a projection** detect boundaries. -/
theorem mem_range_iff_of_isHomologyIso {M : Type*} [AddCommGroup M] [Module K M] {d : M →ₗ[K] M}
    {c : K} {f : M →ₗ[K] P.image.carrier} (hc : c * c = 1)
    (hf : IsHomologyIso d (c • P.image.d) f) {x : M} (hx : d x = 0) :
    (f x).1 ∈ LinearMap.range C.d ↔ x ∈ LinearMap.range d := by
  refine ⟨fun ⟨y, hy⟩ => hf.2.1 x hx ⟨c • P.proj.rangeRestrict y, Subtype.ext ?_⟩, ?_⟩
  · rw [LinearMap.smul_apply, map_smul, smul_smul, hc, one_smul]
    exact (P.d_proj y).trans ((congrArg P.proj hy).trans (P.mem_range.1 (f x).2))
  · rintro ⟨z, rfl⟩
    exact ⟨c • (f z).1, (map_smul _ _ _).trans
      (congrArg Subtype.val (LinearMap.congr_fun hf.1 z)).symm⟩

end ClosedSector

end ChainFactorization
