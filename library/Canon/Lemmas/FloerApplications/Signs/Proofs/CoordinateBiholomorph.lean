/-
Coordinate systems of orientations and biholomorphisms of the surface.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateSystems
import Canon.Lemmas.FloerApplications.Sutured.BiholomorphismHomology
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.GaugePush
import Canon.Lemmas.FloerTheory.TwistedInfinity.SignedMatrix

/-!
# Coordinate systems and biholomorphisms

A biholomorphism of two surfaces carries the torus of a family of circles to that of the images, and
the velocities to the velocities.  So coordinate frames are pulled back to coordinate frames, and
the systems of orientations which correspond are coordinate systems together.

## Main result

* `FarFloer.Signs.IsCoordinateSystem.of_biholomorph`
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModuliTransport
open HeegaardFloer.ClassMaslov
open FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Orientation FloerAnalysis.Transport
open FloerTheory.TwistedInfinity
open FarFloer.Sutured

noncomputable section

namespace FarFloer.Signs

section Frames

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}

/-- The frames of the velocities are carried by biholomorphisms of the surfaces. -/
theorem mfderiv_torusFrame (τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') {c : Fin d → Circle → S}
    (hc : IsCurveFamily c) (s : Fin d → Circle) (A : Matrix (Fin d) (Fin d) ℝ) :
    (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (symMap τ)
      (SymmetricProductSpace.mk fun k => c k (s k)) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).comp
        (torusFrame c s A) = torusFrame (fun k => τ ∘ c k) s A := by
  let p (k : Fin d) : S := c k (s k)
  have h1 : MDifferentiable (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S) → _) :=
    SymmetricProductSpace.contMDiff_mk.mdifferentiable one_ne_zero
  have h1' : MDifferentiable (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S') → _) :=
    SymmetricProductSpace.contMDiff_mk.mdifferentiable one_ne_zero
  have h2 := hasMFDerivAt_rearrange τ (.refl _) p
  have h3 := ((symMap (d := d) τ).mdifferentiable (by simp) _).hasMFDerivAt.comp p
    (h1 p).hasMFDerivAt
  have h4 := (h1' fun k => τ (p k)).hasMFDerivAt.comp p h2
  have h5 := hasMFDerivAt_unique h3 ((funext fun q => (symMap_mk τ q).symm :
    (SymmetricProductSpace.mk ∘ fun (q : Fin d → S) k => τ (q k)) =
      symMap τ ∘ SymmetricProductSpace.mk) ▸ h4)
  refine ContinuousLinearMap.ext fun v => (DFunLike.congr_fun h5 _).trans
    (congrArg (quotientDeriv _ _) (funext fun k => ?_))
  have h6 (w : Fin d → ℂ) : Matrix.toLin' (Matrix.diagonal w * A.map (fun r : ℝ => (r : ℂ))) v k =
      w k * (A.map (fun r : ℝ => (r : ℂ))).mulVec v k := by
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  refine (congrArg (derivFactor τ (p k) * ·) (h6 _)).trans (Eq.trans ?_ (h6 _).symm)
  rw [INV.velocity_comp τ (hc.continuous k) (hc.velocity_ne_zero k _), mul_assoc]

/-- A biholomorphism of the surfaces as a map of the symmetric products. -/
abbrev symPart (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') :
    OpenPartialHomeomorph (SymmetricProductSpace S d) (SymmetricProductSpace S' d) :=
  (realDiffeomorph (symMap σ)).toHomeomorph.toOpenPartialHomeomorph

/-- **Coordinate frames are pulled back** along biholomorphisms of the surfaces. -/
private theorem IsCoordinateFrame.pull (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')
    {T' : Set (SymmetricProductSpace S' d)}
    {f : SymmetricProductSpace S' d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hf : IsCoordinateFrame T' f)
    {T : Set (SymmetricProductSpace S d)} (hT : realDiffeomorph (symMap σ) '' T = T') :
    IsCoordinateFrame T (pullFrame (symPart σ) f) := by
  obtain ⟨c, hc, hcs, rfl, M, hM, hMd, hM0, hfM⟩ := hf
  refine ⟨fun k => σ.symm ∘ c k, ⟨fun k => σ.symm.injective.comp (hc.injective k),
    fun i j hij => ?_, fun k => ?_, fun k s => ?_⟩,
    fun k => (realMap σ.symm).contMDiff.comp (hcs k), ?_, M, hM, hMd, hM0, fun s => ?_⟩
  · rw [onFun, comp_apply, comp_apply, range_comp, range_comp]
    exact (disjoint_image_iff (show Injective σ.symm from σ.symm.injective)).2 (hc.disjoint hij)
  · exact ((realMap σ.symm).contMDiff.of_le (by simp)).comp (hc.contMDiff k)
  · rw [INV.velocity_comp σ.symm (hc.continuous k) (hc.velocity_ne_zero k s)]
    exact mul_ne_zero (derivFactor_ne_zero σ.symm _) (hc.velocity_ne_zero k s)
  · exact (image_torus_symMap (σ := σ.symm) (π := .refl _)
      fun k => range_comp σ.symm (c k)).symm.trans (image_symm_eq hT)
  · have h2 : symPart σ (SymmetricProductSpace.mk fun k => (σ.symm ∘ c k) (s k)) =
        SymmetricProductSpace.mk fun k => c k (s k) := (symMap_mk σ _).trans (by simp)
    let D (y : SymmetricProductSpace S' d) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (symPart σ).symm y
    change (D (symPart σ _)).comp (f (symPart σ _)) = _
    rw [h2, hfM]
    exact mfderiv_torusFrame σ.symm hc s _

variable (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')

/-- The map of the symmetric products is holomorphic. -/
theorem mdifferentiable_symPart :
    (symPart (d := d) σ).MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) :=
  (symMap σ).toOpenPartialHomeomorph_mdifferentiable (by simp)

/-- Tori of two surfaces which correspond tame the complex structures alike. -/
private theorem isTamedPath_complexPath_image {Tα Tβ : Set (SymmetricProductSpace S d)}
    {Tα' Tβ' : Set (SymmetricProductSpace S' d)} (hα : realDiffeomorph (symMap σ) '' Tα = Tα')
    (hβ : realDiffeomorph (symMap σ) '' Tβ = Tβ') (h : IsTamedPath Tα Tβ (complexPath d _)) :
    IsTamedPath Tα' Tβ' (complexPath d _) := by
  refine ⟨isAlmostComplexPath_of_intertwines (Φ := realDiffeomorph (symMap σ)) (fun _ _ v =>
    mfderiv_real_smul_I ((symMap σ).mdifferentiable (by simp) _) v) h.1, fun x => ?_⟩
  obtain ⟨β, hβ', hpos, ha, hb⟩ := h.2 ((symPart σ).symm x)
  let L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (symPart σ).symm x
  have hL : Injective L := (mdifferentiable_symPart σ).symm.mfderiv_injective (mem_univ x)
  have h1 {T : Set (SymmetricProductSpace S d)} {T' : Set (SymmetricProductSpace S' d)}
      (hT : realDiffeomorph (symMap σ) '' T = T') {v : Fin d → ℂ} (hv : v ∈ tangentVectors T' x) :
      L v ∈ tangentVectors T ((symPart σ).symm x) :=
    pull_mem_tangentVectors (mdifferentiable_symPart σ)
      (realDiffeomorph (symMap σ)).symm.contMDiff.contMDiffOn (subset_univ _) hT hv
  have h2 (v : Fin d → ℂ) (hv : v ≠ 0) : 0 < β (L v) (L (Complex.I • v)) := by
    rw [L.map_smul]
    exact hβ'.pos _ fun h0 => hv (hL (h0.trans (map_zero L).symm))
  refine ⟨β.bilinearComp (L.restrictScalars ℝ) (L.restrictScalars ℝ),
    ⟨fun v w => hβ'.skew _ _, fun v w => ?_, h2⟩, fun _ _ => h2,
    fun hx v hv w hw => ha ((image_symm_eq hα).le ⟨x, hx, rfl⟩) _ (h1 hα hv) _ (h1 hα hw),
    fun hx v hv w hw => hb ((image_symm_eq hβ).le ⟨x, hx, rfl⟩) _ (h1 hβ hv) _ (h1 hβ hw)⟩
  show β (L _) (L _) = _
  rw [L.map_smul, L.map_smul]
  exact hβ'.map_smul_I _ _

end Frames

variable {D : PointedDiagram} {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] [Nonempty S'] (σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')
  {Tα' Tβ' : Set (SymmetricProductSpace S' D.d)}
  (hα : realDiffeomorph (symMap (d := D.d) σ) '' torus (range ∘ D.lower) = Tα')
  (hβ : realDiffeomorph (symMap (d := D.d) σ) '' torus (range ∘ D.upper) = Tβ')

/-- **Coordinate systems are carried by biholomorphisms**: a system with the signs of a coordinate
system at the representatives carried by a biholomorphism is a coordinate system. -/
theorem IsCoordinateSystem.of_biholomorph {o : TamedSystem D}
    {o' : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace S' D.d) | IsTamedPath Tα' Tβ' J} Tα' Tβ'} (ho' : IsCoordinateSystem o')
    (h : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y)
      (r : StripRep D.d (SymmetricProductSpace D.Surface D.d)) (b : StripBorder D.d), r.IsOver φ →
      b.IsFraming (r.operator (complexPath _ _)) (stripSections D.d) (stripTargets D.d)
        (stripForms D.d) →
      o.sign φ (complexPath _ _) r b = o'.sign (x := intersectionImage hα hβ x)
        (y := intersectionImage hα hβ y) (classImage hα hβ rfl rfl φ) (complexPath _ _)
          (pushRep (realDiffeomorph (symMap σ)) r) b) :
    IsCoordinateSystem o := by
  obtain ⟨sgn, hsys, hins, F, hF, μ, hFα, hFβ, hr⟩ := ho'
  have hΘ := mdifferentiable_symPart (d := D.d) σ
  have hd := (realDiffeomorph (symMap (d := D.d) σ)).contMDiff.contMDiffOn (s := univ)
  have hd' := (realDiffeomorph (symMap (d := D.d) σ)).symm.contMDiff.contMDiffOn (s := univ)
  let F₀ := pullTori hΘ hd hd' hΘ hd hd' (subset_univ _) (subset_univ _) hα hβ (fun _ _ => .rfl) F
  have hF₀ : F₀.ExtendsLocally := extendsLocally_pullTori hΘ hd hd' hΘ hd hd' _ _ hα hβ _ F hF
  refine ⟨sgn, hsys, hins, F₀, hF₀, fun x => μ (intersectionImage hα hβ x), hFα.pull σ hα,
    hFβ.pull σ hβ, fun x y φ => hasSignRatio_of_complexPath fun r b hrφ hb => ?_⟩
  have hI := isTamedPath_complexPath D
  have hI' := isTamedPath_complexPath_image σ hα hβ hI
  have hr' := isOver_pushRep hα hβ rfl rfl hrφ
  have hc : IsCarried (symPart σ) F₀ F r (pushRep (realDiffeomorph (symMap σ)) r) :=
    ⟨hΘ, hd, fun _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => pushDeriv_pullFrame hΘ _ trivial, fun _ _ => pushDeriv_pullFrame hΘ _ trivial,
      fun _ _ => rfl⟩
  exact (h x y φ r b hrφ hb).trans ((hr (intersectionImage hα hβ x) (intersectionImage hα hβ y)
    (classImage hα hβ rfl rfl φ) _ _ hI' hr' b (by
      rwa [operator_complexPath_push hc hrφ hr'])).trans (congrArg _
        (orientationSign_push hc hrφ hr' hI hI' hF₀ hF hsys.isModelSign trivial trivial b)))

end FarFloer.Signs
