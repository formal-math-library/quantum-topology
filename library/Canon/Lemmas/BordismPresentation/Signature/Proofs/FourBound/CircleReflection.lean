/-
The tubes of the unit circle under a reflection of the sphere, and transported surgeries.
-/
import Canon.Lemmas.Bordism.SphereReflection
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnknotSurgery

/-!
# Reflected tubes of the unit circle

Negating the second coordinate is a reflection of the sphere, which carries the standard tube of
the unit circle twisted `f` times to the tube twisted `-f` times with the circle run backwards.
A surgery is carried to a second manifold by an orientation preserving diffeomorphism of the first.

## Main results

* `BordismPresentation.Signature.isFramedSurgeryGluing_transport`.
* `BordismPresentation.Signature.exists_sphereReflection_circleTube`.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Function Topology Canon Canon.CircleSurgery
open Canon.Link.IsOpenTubeFamily (sphereTube)

noncomputable section

namespace BordismPresentation.Signature

variable {M M' N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  [T2Space M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {o₁ : ManifoldOrientation (𝓡 3) M'} {ι : Type*} {τ : ι → Circle × ℂ → M}
  {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- A surgery gluing read in a second manifold through an orientation preserving diffeomorphism:
the tubes are pushed forward and the gluing map is read backwards. -/
theorem isFramedSurgeryGluing_transport (g : IsFramedSurgeryGluing o o' τ σ ψ)
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (hΦ : IsOrientationPreserving o o₁ Φ) :
    IsFramedSurgeryGluing o₁ o' (fun i => Φ ∘ τ i) σ (ψ ∘ Φ.symm) := by
  set C := ⋃ i, coreCircle (τ i)
  have hcore : (⋃ i, coreCircle (Φ ∘ τ i)) = Φ '' C := by
    rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    simp only [coreCircle, ← range_comp]
    rfl
  have hmaps : MapsTo Φ.symm (Φ '' C)ᶜ Cᶜ := fun x hx hm =>
    hx ⟨_, hm, Φ.apply_symm_apply x⟩
  refine
    { link :=
        { tube := fun i => (g.link.tube i).comp_of_subset (subset_univ _) Φ.injective.injOn
            (fun x _ => Φ.isLocalDiffeomorph x) fun x _ => hΦ x
          disjoint := fun i j hij => by
            show Disjoint (range (Φ ∘ τ i)) (range (Φ ∘ τ j))
            rw [range_comp, range_comp]
            exact (g.link.disjoint hij).image Φ.injective.injOn (subset_univ _) (subset_univ _)
          finite := g.link.finite }
      newTube_isOpenEmbedding := g.newTube_isOpenEmbedding
      newTube_isLocalDiffeomorph := g.newTube_isLocalDiffeomorph
      newTube_disjoint := g.newTube_disjoint
      contMDiffOn := by
        rw [hcore]
        exact g.contMDiffOn.comp Φ.symm.contMDiff.contMDiffOn hmaps
      injOn := by
        rw [hcore]
        exact g.injOn.comp Φ.symm.injective.injOn hmaps
      image_compl := ?_
      orientation := fun x hx => ?_
      gluing := fun i z w hw => by
        simpa only [comp_apply, Φ.symm_apply_apply] using g.gluing i z w hw }
  · rw [hcore, image_comp, ← g.image_compl]
    refine congrArg (ψ '' ·) (Subset.antisymm (image_subset_iff.2 hmaps) fun y hy => ?_)
    refine ⟨Φ y, fun hm => hy ?_, Φ.symm_apply_apply y⟩
    obtain ⟨z, hz, hzy⟩ := hm
    exact Φ.injective hzy ▸ hz
  · have hx' : Φ.symm x ∈ Cᶜ := hmaps (hcore ▸ fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact hx i hi)
    exact (g.preservesOrientationAt hx').comp (hΦ.symm_diffeomorph x)
      ((g.contMDiffOn.contMDiffAt (g.isOpen_compl_core.mem_nhds hx')).mdifferentiableAt (by simp))
      (Φ.symm.contMDiff.mdifferentiableAt (by simp))

open BordismB in
/-- **A reflection of the sphere** carries the tube of the unit circle twisted `f` times to the
one twisted `-f` times, the circle reversed. -/
theorem exists_sphereReflection_circleTube :
    ∃ R : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (ClosedOrientedManifold.sphere 3).reverse.carrier,
      (ClosedOrientedManifold.sphere 3).orientation.Preserves
        (ClosedOrientedManifold.sphere 3).reverse.orientation R ∧
      ∀ (f : ℤ) (i : Fin (Link.unlink 1).numComponents) (z : Circle) (w : ℂ),
        R (sphereTube (L := Link.unlink 1) (fun _ => circleTube f) i (z, w)) =
          sphereTube (L := Link.unlink 1) (fun _ => circleTube (-f)) i (z⁻¹, w) := by
  let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (Submodule.span ℝ {e})ᗮ.reflection
  have hA : ∀ x : EuclideanSpace ℝ (Fin 4), A x = x - (2 * x 1) • e := fun x => by
    show (Submodule.span ℝ {e})ᗮ.reflection x = _
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp [e, EuclideanSpace.inner_single_left, two_mul, sub_eq_add_neg, add_smul]
    abel
  have hdet : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
    have h1 := (Submodule.span ℝ {e})ᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp [e]), pow_one] at h1
    exact h1.trans_lt (by norm_num)
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  let R : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (ClosedOrientedManifold.sphere 3).reverse.carrier :=
    { toEquiv := Manifold.sphereEquiv A
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 3) A).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 3) A.symm).of_le le_top }
  have hR : (Manifold.sphereOrientation 3).Reverses (Manifold.sphereOrientation 3)
      (Manifold.sphereEquiv A) := by
    rw [Manifold.reverses_sphereEquiv_iff]
    exact hdet
  refine ⟨R, hR, fun f i z w => ?_⟩
  obtain ⟨⟨t, v⟩, hq⟩ := Link.surjective_tubeCover (z, w)
  obtain ⟨hz, rfl⟩ := Prod.ext_iff.1 hq
  change Circle.exp (2 * Real.pi * t) = z at hz
  subst hz
  have hinv : ((Circle.exp (2 * Real.pi * t))⁻¹, v) = Link.tubeCover (-t, v) := by
    simp [Link.tubeCover, ← Circle.exp_neg]
  show R (sphereTube (L := Link.unlink 1) (fun _ => circleTube f) i (Link.tubeCover (t, v))) =
    sphereTube (L := Link.unlink 1) (fun _ => circleTube (-f)) i
      ((Circle.exp (2 * Real.pi * t))⁻¹, v)
  rw [hinv]
  simp only [sphereTube, comp_apply,
    Link.onSolidTorus_tubeCover ((isOpenTubeFamily_circleTube f).periodic i),
    Link.onSolidTorus_tubeCover ((isOpenTubeFamily_circleTube (-f)).periodic i)]
  -- the coordinates of the two points
  have hc : twistCoord (-f) (-t, v) =
      (conj (twistCoord f (t, v)).1, (twistCoord f (t, v)).2) := by
    simp only [twistCoord, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Int.cast_neg]
    refine Prod.ext (congrArg _ ?_) (congrArg (v * Complex.exp ·) ?_) <;> push_cast <;> ring_nf
  have hp : circleTube (-f) (-t, v) =
      !₂[circleTube f (t, v) 0, -circleTube f (t, v) 1, circleTube f (t, v) 2] := by
    ext j
    fin_cases j <;> simp [circleTube, pairChart, hc]
  rw [hp]
  refine Subtype.ext ((hA _).trans ?_)
  ext j
  fin_cases j <;>
    simp [toSphereThree, SphereThree.mk', sqLength, e]
  ring

end BordismPresentation.Signature

end
