import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsMultiplicity
import Canon.Other.Proofs.Lemmas.Manifold.Circle.SphereEulerStructures
import Canon.Other.Proofs.Lemmas.Manifold.CircleSphereTori
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SphereValues
import Canon.Other.Proofs.Lemmas.Skein.LensBasis.TwoCores

/-!
# The two opposite cores of the product of the circle and the sphere

The product of the circle and the sphere is two solid tori. Their framed cores, threaded by
polynomials, are the product of the polynomials in the longitude of the torus between them, and a
meridian of one core is a trivial circle. This is the part about the cores of the sector trace of
the product, without the spanning of the solid torus by its core, which is not needed for values.

## Main definitions

* `Canon.CircleSurgery.nearFramedCore`, `Canon.CircleSurgery.farFramedCore`: the two cores;
* `Canon.CircleSurgery.coresSkeinMap`: skeins of the torus between them in the product.

## Main results

* `Canon.CircleSurgery.threadEach_framedCores`
* `Canon.CircleSurgery.smul_coresSkeinMap_chebyshev`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

namespace SolidTorus

/-- The band of the core is the constant direction of the disc along it. -/
lemma coreLink_band_eq (t : ℝ) (i : Fin (coreLink 0).numComponents) :
    (coreLink 0).band i t = tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) Link.tubeCover
      ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
  let f : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
    ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  rw [show Link.tubeCover = cover ∘ f from funext fun p => rfl,
    tangentMap_comp_at _ (contMDiff_cover.mdifferentiableAt (by simp))
      f.differentiableAt.mdifferentiableAt]
  refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover)
    (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
  · show windingCurve 1 0 0 t = f (t, 0)
    simp [f, windingCurve]
  · show windingFraming 0 0 1 t = mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) f (t, 0) ((0 : ℝ), (1 : ℂ))
    rw [mfderiv_eq_fderiv, f.fderiv]
    refine Prod.ext ?_ ?_
    · show (0 : ℝ) = 2 * Real.pi * 0
      simp
    · show (1 : ℂ) * turn 0 t = 1
      simp [turn]

end SolidTorus

namespace CircleSurgery

open SolidTorus (coreLink tube shell coverLink coverPoint windingCurve windingFraming
  shearedCurve)

lemma nearTube_contMDiff : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ nearTube :=
  isLocalDiffeomorph_nearTube.contMDiff

lemma farTube_contMDiff : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ farTube :=
  isLocalDiffeomorph_farTube.contMDiff

/-- The core of the first solid torus of the product, framed along the disc. -/
def nearFramedCore : FramedLink (𝓡 3) CircleTimesSphere :=
  (coreLink 0).map nearTube_contMDiff nearTube_injective
    isOrientationPreserving_nearTube.injective_mfderiv

/-- The core of the second solid torus of the product, framed along the disc. -/
def farFramedCore : FramedLink (𝓡 3) CircleTimesSphere :=
  (coreLink 0).map farTube_contMDiff farTube_injective
    isOrientationPreserving_farTube.injective_mfderiv

lemma band_nearFramedCore (t : ℝ) (i : Fin nearFramedCore.numComponents) :
    nearFramedCore.band i t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (nearTube ∘ Link.tubeCover)
      ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
  rw [tangentMap_comp_at _ (nearTube_contMDiff.mdifferentiableAt (by simp))
    (isLocalDiffeomorph_tubeCover.contMDiff.mdifferentiableAt (by simp)),
    ← SolidTorus.coreLink_band_eq t i]
  rfl

lemma band_farFramedCore (t : ℝ) (i : Fin farFramedCore.numComponents) :
    farFramedCore.band i t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (farTube ∘ Link.tubeCover)
      ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
  rw [tangentMap_comp_at _ (farTube_contMDiff.mdifferentiableAt (by simp))
    (isLocalDiffeomorph_tubeCover.contMDiff.mdifferentiableAt (by simp)),
    ← SolidTorus.coreLink_band_eq t i]
  rfl

lemma disjoint_image_framedCores : Disjoint nearFramedCore.image farFramedCore.image := by
  rw [nearFramedCore, farFramedCore, FramedLink.image_map, FramedLink.image_map, disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨y, hy, h⟩
  exact (farTube_eq_nearTube_iff.1 h).1
    (LensSpace.snd_eq_zero_of_mem_image_parallel (w := fun _ => 1) _ hy)

section

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The skein of the product given by a skein of the torus between its two solid tori. -/
def coresSkeinMap : SkeinAlgebra Skein.Torus.orientation R A →ₗ[R]
    SkeinModule flatOrientation R A :=
  (SkeinModule.map R A contMDiff_fromLens fromLens_injective isOrientationPreserving_fromLens).comp
    (LensSpace.heegaardMap zeroGluing R A)

/-- The two cores threaded by polynomials are the product of the polynomials in the longitude. -/
theorem threadEach_framedCores (P Q : R[X]) :
    SkeinModule.threadEach flatOrientation A (nearFramedCore.union farFramedCore disjoint_image_framedCores)
        (Fin.append (fun _ => P) fun _ => Q) =
      coresSkeinMap (aeval (Skein.Torus.threaded A 1 0) (P * Q)) := by
  have h := LensSpace.threadEach_twoCores (G := zeroGluing) (A := A) P Q
  rw [map_mul]
  refine Eq.trans ?_ (congrArg (SkeinModule.map R A contMDiff_fromLens fromLens_injective
    isOrientationPreserving_fromLens) h)
  refine Eq.trans (SkeinModule.threadEach_of_band_eq
    (K := (LensSpace.twoCores zeroGluing).map contMDiff_fromLens fromLens_injective
      isOrientationPreserving_fromLens.injective_mfderiv)
    (K' := nearFramedCore.union farFramedCore disjoint_image_framedCores) (Equiv.refl _) (fun _ => false)
    (fun (i : Fin 2) t => ?_) (Fin.append (fun _ => P) fun _ => Q))
    (SkeinModule.threadEach_map _ _ contMDiff_fromLens fromLens_injective
      isOrientationPreserving_fromLens)
  fin_cases i
  · show tangentMap _ _ nearTube ((coreLink 0).band (0 : Fin 1) t) = tangentMap _ _ fromLens
      (tangentMap _ _ (LensSpace.right zeroGluing) ((coreLink 0).band (0 : Fin 1) t))
    rw [← tangentMap_comp_at _ (contMDiff_fromLens.mdifferentiableAt (by simp))
      (LensSpace.contMDiff_right.mdifferentiableAt (by simp))]
    rfl
  · show tangentMap _ _ farTube ((coreLink 0).band (0 : Fin 1) t) = tangentMap _ _ fromLens
      (tangentMap _ _ (LensSpace.left zeroGluing) ((coreLink 0).band (0 : Fin 1) t))
    rw [← tangentMap_comp_at _ (contMDiff_fromLens.mdifferentiableAt (by simp))
      (LensSpace.contMDiff_left.mdifferentiableAt (by simp))]
    rfl

/-- The empty skein of the torus gives the empty link. -/
lemma coresSkeinMap_one :
    coresSkeinMap (1 : SkeinAlgebra Skein.Torus.orientation R A) =
      SkeinModule.mk flatOrientation R A (FramedLink.emptyLink _ _) := by
  rw [coresSkeinMap, LinearMap.comp_apply, SkeinAlgebra.one_eq_mk]
  refine (congrArg _ (SkeinModule.map_mk LensSpace.contMDiff_heegaard LensSpace.heegaard_injective
    LensSpace.isOrientationPreserving_heegaard _)).trans ((SkeinModule.map_mk ..).trans ?_)
  exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
    ((iUnion_eq_empty.2 fun i => i.elim0).trans (iUnion_eq_empty.2 fun i => i.elim0).symm))

/-- A meridian of one core is a trivial circle, so the colour of a core is killed by the
difference of the eigenvalue of the meridian at it and at zero. -/
lemma smul_coresSkeinMap_chebyshev (k : ℤ) :
    (-((A ^ (2 * k + 2) : Rˣ) : R) - ((A ^ (-(2 * k + 2)) : Rˣ) : R) +
        ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) •
      coresSkeinMap (aeval (Skein.Torus.threaded A 1 0) (Chebyshev.S R k)) = 0 := by
  have h₁ := SolidTorus.shellMap_colour_mul_aeval (R := R) (A := A) k Polynomial.X
  rw [aeval_X, eval_X, LensSpace.shearedCurve_longitude,
    show shearedCurve A 0 (0, 1) = Skein.Torus.threaded (R := R) A 0 1 by simp [shearedCurve]]
    at h₁
  have h₂ := LensSpace.leftShellMap_meridian (G := zeroGluing) (R := R) (A := A)
  rw [show zeroGluing.p = -0 from rfl, show zeroGluing.q = -1 from rfl,
    Skein.Torus.threaded_neg] at h₂
  have e₁ := LensSpace.heegaardMap_mul_left (G := zeroGluing) h₁ 1
  have e₂ := LensSpace.heegaardMap_mul_right (G := zeroGluing) h₂
    (aeval (Skein.Torus.threaded A 1 0) (Chebyshev.S R k))
  rw [mul_one, mul_one] at e₁
  rw [mul_one, e₁] at e₂
  show _ • SkeinModule.map R A contMDiff_fromLens fromLens_injective
    isOrientationPreserving_fromLens (LensSpace.heegaardMap zeroGluing R A _) = 0
  rw [← map_smul, add_smul, e₂, neg_smul, neg_add_cancel, map_zero]

end

end CircleSurgery

end Canon
