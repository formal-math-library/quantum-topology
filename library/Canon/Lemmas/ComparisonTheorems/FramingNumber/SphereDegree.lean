/-
The class of the complex orientation of the complex plane of dimension two by integration.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.ComparisonTheorems.FramingNumber.OriginValue
import Canon.Lemmas.ComparisonTheorems.FramingNumber.SphereDirection
import Canon.Lemmas.ComparisonTheorems.FramingNumber.SphereSimplex
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Geometry.Manifold.StandardSmoothSimplex
import Canon.Lemmas.Geometry.Manifold.OpenRestrict
import Canon.Lemmas.Geometry.Manifold.SphericalBoundary
import Canon.Lemmas.Manifold.ChartSign
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp

/-!
# The complex orientation of `ℂ²` by integration

The class of the complex orientation of `ℂ²` takes on a chain whose boundary misses the origin the
integral over this boundary of the volume form of the three-sphere, pulled back along the direction
of a vector, divided by the volume `2π²` of the sphere.  Both are equal to one on a small positively
oriented simplex round the origin, and every chain is a multiple of it up to boundaries and chains
off the origin.

## Main results

* `ComparisonTheorems.FramingNumber.chainIntegral_sphereDirection_chainBoundary`: chains of `ℂ²`.
* `ComparisonTheorems.FramingNumber.chainIntegral_sphereDirection_comp`: chains of a manifold with a
  smooth map to `ℂ²`.
-/

open AlgebraicTopology Manifold Module ModuliIntersectionData RadialCone Set CategoryTheory
open Simplicial Opposite AlgebraicTopology.relativeCohomology
open scoped ContDiff Topology Real

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- The complement of the origin of `ℂ²`. -/
def puncturedPlane : TopologicalSpace.Opens (Fin 2 → ℂ) :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The direction is a smooth map of the complement of the origin. -/
theorem contMDiff_sphereDirection :
    ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 4 → ℝ) ∞ fun w : puncturedPlane => sphereDirection w := by
  refine (contMDiffOn_iff_contDiffOn.2 contDiffOn_sphereDirection).comp_contMDiff
    contMDiff_subtype_val fun w => w.2

/-- The volume form of the sphere vanishes over the boundaries of singular chains off the
origin. -/
theorem chainIntegral_sphereDirection_eq_zero
    {b : SmoothSimplex 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) 3 →₀ ℤ} {u : singularChain (Fin 2 → ℂ) 4}
    (hu : u ∈ singularChainsIn (Fin 2 → ℂ) {0}ᶜ 4)
    (hb : singularChainBoundary (Fin 2 → ℂ) 4 u = toSingularChain 3 b) :
    chainIntegral 𝓘(ℝ, Fin 2 → ℂ) (pullback 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 4 → ℝ) sphereDirection
      (coordForm sphereForm)) b = 0 := by
  classical
  let ι : C(puncturedPlane, Fin 2 → ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the chain comes from the complement of the origin
  have hsupp : ∀ σ ∈ b.support, ∀ t, σ.1 t ∈ puncturedPlane := by
    have h := singularChainBoundary_mem_singularChainsIn hu
    rw [hb, mem_singularChainsIn_iff] at h
    intro σ hσ t
    have h1 : σ.toSingular ∈ (toSingularChain 3 b).support := by
      rw [Finsupp.mem_support_iff] at hσ ⊢
      rwa [toSingularChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply]
      exact fun σ τ h => Subtype.ext (funext fun x => by
        rw [← σ.toSingular_apply, ← τ.toSingular_apply, h])
    have h2 := h _ h1 t
    rwa [show SingularSimplex.toMap σ.toSingular t = σ.1 t from σ.toSingular_apply t] at h2
  obtain ⟨d, hd, -⟩ := exists_pushChain_subtypeVal_eq hsupp
  obtain ⟨u', rfl⟩ := exists_singularChainPush_eq_of_isEmbedding (f := ι)
    Topology.IsEmbedding.subtypeVal (c := u) (by
      rwa [show range ι = {0}ᶜ from Subtype.range_coe])
  have hd' : singularChainBoundary puncturedPlane 4 u' = toSingularChain 3 d := by
    refine singularChainPush_injective 3 (f := ι) Subtype.val_injective ?_
    refine (singularChainBoundary_singularChainPush (f := ι) 4 u').symm.trans (hb.trans ?_)
    rw [← hd]
    exact toSingularChain_pushChain contMDiff_subtype_val 3 d
  -- a smooth chain with that boundary
  obtain ⟨v, rfl⟩ := exists_chainBoundary_eq_of_singularChainBoundary_eq
    (I := 𝓘(ℝ, Fin 2 → ℂ)) (M := puncturedPlane) (V := Fin 2 → ℂ) (ι := Subtype.val)
    (U := {0}ᶜ)
    (r := fun w => if h : w ≠ 0 then ⟨w, h⟩ else ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩)
    contMDiff_subtype_val isOpen_compl_singleton (fun w hw => by
      rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
      refine contMDiffWithinAt_id.congr (fun y hy => ?_) ?_
      · exact congrArg Subtype.val (dif_pos hy)
      · exact congrArg Subtype.val (dif_pos hw)) (fun w => w.2) (fun w => dif_pos w.2) hd'
  have hcomp : pullback 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (Subtype.val : puncturedPlane → Fin 2 → ℂ)
      (pullback 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 4 → ℝ) sphereDirection (coordForm sphereForm)) =
      pullback 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 4 → ℝ) (fun w : puncturedPlane => sphereDirection w)
        (coordForm sphereForm) := funext fun w =>
    pullback_pullback_apply ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiffOn_iff_contDiffOn.2 contDiffOn_sphereDirection).contMDiffAt
        (isOpen_compl_singleton.mem_nhds w.2) |>.mdifferentiableAt (by simp)) _
  rw [← hd, chainIntegral_pushChain, hcomp]
  exact chainIntegral_sphereForm_chainBoundary contMDiff_sphereDirection
    (fun w => sum_sq_sphereDirection w.2) v

/-- The affine map of `ℝ⁴` to `ℂ²` with a given linear part. -/
def affinePlane (a : Fin 4 → ℝ) (L : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ)) (x : Fin 4 → ℝ) : Fin 2 → ℂ :=
  realCoordinates.symm (a + L x)

/-- It is smooth. -/
theorem contMDiff_affinePlane (a : Fin 4 → ℝ) (L : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ)) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 2 → ℂ) ∞ (affinePlane a L) :=
  (realCoordinates.symm.contDiff.comp (contDiff_const.add L.contDiff)).contMDiff

/-- **A positive generating simplex.** -/
theorem exists_generating_simplex :
    ∃ (a : Fin 4 → ℝ) (L : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ)) (x₀ : Fin 4 → ℝ),
      0 < LinearMap.det (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) ∧ (∀ j, 0 < x₀ j) ∧ ∑ j, x₀ j < 1 ∧
      a + L x₀ = 0 ∧
      IsLocalGenerator 0 ((SmoothSimplex.standard 4).map (contMDiff_affinePlane a L)).toSingular ∧
      ∃ h, evalChain ℤ ℤ (Finsupp.single
        ((SmoothSimplex.standard 4).map (contMDiff_affinePlane a L)).toSingular 1) h
          (complexGenerator 2) = 1 := by
  have hD : IsOpen (realCoordinates.symm ⁻¹' Metric.ball (0 : Fin 2 → ℂ) 1) :=
    Metric.isOpen_ball.preimage realCoordinates.symm.continuous
  obtain ⟨p, hp, t₀, w, ht₀, h0, hw, hωw, hgen, hbd⟩ := exists_affineSimplexOn_isLocalGenerator
    (F := Fin 4 → ℝ) (d := 3) (by simp) hD
    (g := realCoordinates.symm) realCoordinates.symm.continuous.continuousOn
    realCoordinates.symm.injective.injOn
    (fun U _ hU => realCoordinates.symm.toHomeomorph.isOpenMap U hU) (q := 0)
    (by simp) (Pi.basisFun ℝ (Fin 4)).orientation
  let L : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
    ((Pi.basisFun ℝ (Fin 4)).equiv w (Equiv.refl _)).toContinuousLinearEquiv
  have hLw : ∀ j, L (Pi.single j 1) = w j := fun j => by
    have h := (Pi.basisFun ℝ (Fin 4)).equiv_apply j w (Equiv.refl _)
    rwa [Pi.basisFun_apply] at h
  have hL : ∀ x : Fin 4 → ℝ, L x = ∑ j, x j • w j := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hLw]
  have haff : ∀ t : stdSimplex ℝ (Fin 5),
      p 0 + L (Fin.tail t.1) = SingularSimplex.affine p t := fun t => by
    have ht : t.1 0 + ∑ j : Fin 4, t.1 j.succ = 1 := by
      rw [← Fin.sum_univ_succ]
      exact t.2.2
    rw [hL, SingularSimplex.affine_apply, Fin.sum_univ_succ (f := fun i => t i • p i)]
    simp only [Fin.tail, hw, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [show ∑ j : Fin 4, t.1 j.succ = 1 - t.1 0 by linarith, sub_smul, one_smul]
    exact (show ∀ u v S : Fin 4 → ℝ, u + (S - (u - v)) = v + S from fun u v S => by abel) _ _ _
  have hdet0 : 0 < (Pi.basisFun ℝ (Fin 4)).det w :=
    ((Pi.basisFun ℝ (Fin 4)).orientation_eq_iff_det_pos w).1 hωw.symm
  have hdet : LinearMap.det (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      (Pi.basisFun ℝ (Fin 4)).det w := by
    have h := (Pi.basisFun ℝ (Fin 4)).det_comp (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
      (Pi.basisFun ℝ (Fin 4))
    rw [Module.Basis.det_self, mul_one] at h
    rw [← h]
    congr 1
    funext j
    simp [hLw]
  have hsing : ((SmoothSimplex.standard 4).map (contMDiff_affinePlane (p 0) L)).toSingular =
      affineSimplexOn realCoordinates.symm.continuous.continuousOn p hp :=
    SingularSimplex.ext_toMap fun t => by
      refine (SmoothSimplex.toSingular_apply _ t).trans ?_
      rw [affineSimplexOn, SingularSimplex.toMap_ofMap]
      exact congrArg realCoordinates.symm (haff t)
  rw [map_zero] at hgen hbd
  refine ⟨p 0, L, fun j => t₀ j.succ, hdet ▸ hdet0, fun j => ht₀ _, ?_, (haff t₀).trans h0,
    hsing ▸ hgen, hsing ▸ hbd, ?_⟩
  · have h1 : t₀ 0 + ∑ j : Fin 4, t₀ j.succ = 1 := by
      rw [← Fin.sum_univ_succ]
      exact t₀.2.2
    linarith [ht₀ 0]
  · have hsum : ∀ t : stdSimplex ℝ (Fin 5), realCoordinates.symm (SingularSimplex.affine p t) =
        SingularSimplex.affine (fun i => realCoordinates.symm (p i)) t := fun t => by
      rw [SingularSimplex.affine_apply, SingularSimplex.affine_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    refine evalChain_complexGenerator_single (m := 1) (p := fun i => realCoordinates.symm (p i))
      ⟨fun j => ?_, ⟨t₀, ht₀, t₀.2.2, ?_⟩, ?_⟩ (fun t => ?_) _
    · have h := hp (stdSimplex.vertex j)
      rwa [SingularSimplex.affine_apply, Finset.sum_eq_single j (fun i _ hi => by
        simp [stdSimplex.vertex, hi]) (by simp),
        show (stdSimplex.vertex j : stdSimplex ℝ (Fin 5)) j = 1 by simp [stdSimplex.vertex],
        one_smul] at h
    · refine (StableMappingClass.Moduli.affine_eq_sum_complex
        (fun i => realCoordinates.symm (p i)) t₀).symm.trans ?_
      rw [← hsum, h0, map_zero]
    · refine lt_of_lt_of_eq hdet0 ?_
      rw [Module.Basis.det_apply, ← Matrix.det_transpose]
      congr 1
      ext i c
      fin_cases c <;> simp [Module.Basis.toMatrix_apply, hw, realCoordinates]
    · refine (SmoothSimplex.toSingular_apply _ t).trans ?_
      exact (congrArg realCoordinates.symm (haff t)).trans (hsum t)

/-- The direction of a vector with given real coordinates. -/
theorem sphereDirection_comp_symm :
    sphereDirection ∘ realCoordinates.symm = fun y => (√(∑ i, y i ^ 2))⁻¹ • y := by
  funext y
  rw [Function.comp_apply, sphereDirection, ← sum_sq_realCoordinates,
    realCoordinates.apply_symm_apply]

/-- The pull-back of the volume form of the sphere along the direction, at a zero of the map. -/
theorem sphereForm_sphereDirection_zero : sphereForm (sphereDirection 0) = 0 := by
  rw [sphereDirection, map_zero, smul_zero]
  exact map_zero detForm.curryLeft

/-- The pull-back of the volume form of the sphere along the direction, read on `ℝ⁴`. -/
theorem pullback_realCoordinates_symm :
    pullback 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 2 → ℂ) realCoordinates.symm
      (pullback 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 4 → ℝ) sphereDirection (coordForm sphereForm)) =
        coordForm angleForm := by
  funext y
  ext v
  by_cases hy : y = 0
  · subst hy
    have h1 : sphereForm (sphereDirection (realCoordinates.symm 0)) = 0 := by
      rw [map_zero, sphereForm_sphereDirection_zero]
    have h2 : angleForm 0 = 0 := by
      rw [angleForm, show RadialCone.sphereForm 0 = 0 from map_zero detForm.curryLeft, smul_zero]
    exact Eq.trans (b := (0 : ℝ)) (DFunLike.congr_fun h1 _) (DFunLike.congr_fun h2 v).symm
  · have hd := (contDiffOn_sphereDirection.contDiffAt (isOpen_compl_singleton.mem_nhds
      (show realCoordinates.symm y ∈ ({0}ᶜ : Set (Fin 2 → ℂ)) from fun h => hy
        ((map_eq_zero_iff _ realCoordinates.symm.injective).1 h)))).differentiableAt (by simp)
    rw [pullback_pullback_apply
      realCoordinates.symm.differentiableAt.mdifferentiableAt hd.mdifferentiableAt,
      sphereDirection_comp_symm, pullback_apply, mfderiv_eq_fderiv]
    exact sphereForm_comp_fderiv hy v

/-- **The complex orientation of `ℂ²` by integration.** -/
theorem chainIntegral_sphereDirection_chainBoundary
    (c : SmoothSimplex 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) 4 →₀ ℤ)
    (hc : singularChainBoundary (Fin 2 → ℂ) 4 (toSingularChain 4 c) ∈
      singularChainsIn (Fin 2 → ℂ) {0}ᶜ 3) :
    chainIntegral 𝓘(ℝ, Fin 2 → ℂ) (pullback 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 4 → ℝ) sphereDirection
      (coordForm sphereForm)) (chainBoundary 3 c) =
        2 * π ^ 2 * (evalChain ℤ ℤ (toSingularChain 4 c) hc (complexGenerator 2) : ℤ) := by
  obtain ⟨a, L, x₀, hL, hx₀, hx₁, h0, hgen, hbd, hval⟩ := exists_generating_simplex
  set s := (SmoothSimplex.standard 4).map (contMDiff_affinePlane a L) with hs
  obtain ⟨m, hm⟩ := hgen.2 _ hc
  have hv : evalChain ℤ ℤ (toSingularChain 4 c) hc (complexGenerator 2) = m := by
    obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (complexGenerator 2)
    rw [← hη, evalChain_mk, Finsupp.linearCombination_single, one_smul] at hval
    rw [← hη, evalChain_mk]
    refine (hm.linearCombination_eq (R := ℤ) (mem_relativeCochains_iff_isVanishingOn.1 η.2.1)
      η.2.2).trans ?_
    rw [Finsupp.linearCombination_single, hval, smul_eq_mul, mul_one]
  obtain ⟨w, u, hu, hw⟩ := hm
  have hb : singularChainBoundary (Fin 2 → ℂ) 4 u =
      toSingularChain 3 (m • chainBoundary 3 (Finsupp.single s 1) - chainBoundary 3 c) := by
    have h1 := singularChainBoundary_singularChainBoundary_succ 4 w
    rw [hw, map_sub, map_sub] at h1
    rw [map_sub, map_smul, ← singularChainBoundary_toSingularChain,
      ← singularChainBoundary_toSingularChain, toSingularChain_single, ← map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    exact (sub_eq_zero.1 h1).symm
  have h2 := chainIntegral_sphereDirection_eq_zero hu hb
  rw [map_sub, map_smul, sub_eq_zero] at h2
  have hτ : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ fun x => a + L x :=
    (contDiff_const.add L.contDiff).contMDiff
  have hι : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 2 → ℂ) ∞ realCoordinates.symm :=
    realCoordinates.symm.contDiff.contMDiff
  have hs' : Finsupp.single s (1 : ℤ) = pushChain hι 4
      (Finsupp.single ((SmoothSimplex.standard 4).map hτ) 1) := by
    rw [pushChain_single]
    rfl
  rw [hv, ← h2, hs', chainBoundary_pushChain, chainIntegral_pushChain,
    pullback_realCoordinates_symm, chainIntegral_angleForm_boundary hL hx₀ hx₁ h0 hτ, zsmul_eq_mul]
  ring

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- The pull-back along the direction of a map is the pull-back of that along the direction. -/
theorem pullback_sphereDirection_comp {f : M → Fin 2 → ℂ} (hf : ContMDiff I 𝓘(ℝ, Fin 2 → ℂ) ∞ f) :
    pullback I 𝓘(ℝ, Fin 2 → ℂ) f
      (pullback 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 4 → ℝ) sphereDirection (coordForm sphereForm)) =
        pullback I 𝓘(ℝ, Fin 4 → ℝ) (sphereDirection ∘ f) (coordForm sphereForm) := by
  funext x
  by_cases hx : f x = 0
  · have h : sphereForm (sphereDirection (f x)) = 0 := by
      rw [hx, sphereForm_sphereDirection_zero]
    ext v
    exact Eq.trans (b := (0 : ℝ)) (DFunLike.congr_fun h _) (DFunLike.congr_fun h _).symm
  · exact pullback_pullback_apply ((hf x).mdifferentiableAt (by simp))
      ((contDiffOn_sphereDirection.contDiffAt
        (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)).mdifferentiableAt _

/-- **The pull-back of the complex orientation of `ℂ²` by integration.** -/
theorem chainIntegral_sphereDirection_comp [IsManifold I ∞ M] {f : M → Fin 2 → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, Fin 2 → ℂ) ∞ f) (c : SmoothSimplex I M 4 →₀ ℤ)
    (hc : singularChainBoundary M 4 (toSingularChain 4 c) ∈ singularChainsIn M (f ⁻¹' {0}ᶜ) 3) :
    chainIntegral I (pullback I 𝓘(ℝ, Fin 4 → ℝ) (sphereDirection ∘ f) (coordForm sphereForm))
      (chainBoundary 3 c) = 2 * π ^ 2 * (evalChain ℤ ℤ (toSingularChain 4 c) hc
        (relativeCohomology.map ℤ ℤ 4 ⟨f, hf.continuous⟩ (mapsTo_preimage f {0}ᶜ)
          (complexGenerator 2)) : ℤ) := by
  let F : C(M, Fin 2 → ℂ) := ⟨f, hf.continuous⟩
  have hF : singularChainBoundary (Fin 2 → ℂ) 4 (toSingularChain 4 (pushChain hf 4 c)) ∈
      singularChainsIn (Fin 2 → ℂ) {0}ᶜ 3 := by
    rw [toSingularChain_pushChain]
    exact singularChainBoundary_singularChainPush (f := F) 4 (toSingularChain 4 c) ▸
      singularChainPush_mem_singularChainsIn 3 F (fun _ hx => hx) hc
  have h := chainIntegral_sphereDirection_chainBoundary (pushChain hf 4 c) hF
  rw [chainBoundary_pushChain, chainIntegral_pushChain, pullback_sphereDirection_comp hf] at h
  rw [h]
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (complexGenerator 2)
  rw [← hη, map_mk, evalChain_mk, evalChain_mk, toSingularChain_pushChain]
  congr 2
  exact (linearCombination_singularCochainMap_eq (R := ℤ) 4 F η.1 _).symm

end ComparisonTheorems.FramingNumber
