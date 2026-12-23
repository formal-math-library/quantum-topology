import Canon.CyclicExpansion.Proofs.Existence.CircleAlgebra
import Canon.CyclicExpansion.Proofs.Existence.SaddleValue
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDisc
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A circle bounding a disc beside coloured fibres

Over a disc of the surface the product with the circle is a solid torus, in which the fibre of the
centre is the core and the boundary circle a meridian framed along the core. So the circle may be
left out when the polynomial of the fibre is exchanged for its transform.

## Main results

* `Canon.exists_discTube`: the solid torus over a disc.
* `Canon.CurveSystem.pointsValue_circle`: the circle is left out.
-/

noncomputable section

open Set Filter Function Topology Polynomial Module Metric
open scoped Manifold ContDiff Real

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The solid torus over a plane piece of the surface. -/
def circleTube (h : ℂ → X) (q : Circle × ℂ) : X × Circle := (h q.2, q.1)

omit [TopologicalSpace X] in
theorem injective_circleTube {h : ℂ → X} (hh : Injective h) : Injective (circleTube h) :=
  fun _ _ e => Prod.ext (congrArg Prod.snd e :) (hh (congrArg Prod.fst e))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

theorem contMDiff_circleTube {h : ℂ → X} (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ h) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod (𝓡 1)) ∞ (circleTube h) :=
  (hs.comp contMDiff_snd).prodMk contMDiff_fst

/-- The differential of the solid torus over a piece. -/
theorem mfderiv_circleTube_apply {h : ℂ → X} (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ h) (q : Circle × ℂ)
    (v : EuclideanSpace ℝ (Fin 1) × ℂ) :
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod (𝓡 1)) (circleTube h) q v =
      ((mfderiv 𝓘(ℝ, ℂ) (𝓡 2) h q.2 v.2, v.1) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) h q.2 := hs.mdifferentiableAt (by simp)
  change mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod (𝓡 1))
    (fun z => ((h ∘ Prod.snd) z, Prod.fst z)) q v = _
  rw [mfderiv_prodMk (hd.comp q mdifferentiableAt_snd) mdifferentiableAt_fst,
    mfderiv_comp q hd mdifferentiableAt_snd, mfderiv_snd, mfderiv_fst]
  rfl

/-- The image of a point and vector of the cover in the solid torus over a piece. -/
theorem tangentMap_circleTube_coverPoint [IsManifold (𝓡 2) ∞ X] {h : ℂ → X}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ h) (x v : ℝ × ℂ) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod (𝓡 1)) (circleTube h)
        (SolidTorus.coverPoint x v) =
      (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
        (tangentMap 𝓘(ℝ, ℂ) (𝓡 2) h ⟨x.2, v.2⟩,
          ⟨Circle.exp x.1, TQFT.circleVelocity (Circle.exp x.1) v.1⟩) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) h x.2 := hs.mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp x.1 :=
    contMDiff_circleExp.mdifferentiableAt (n := ∞) (by simp)
  have h1 := hd.hasMFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).hasMFDerivAt
  have h2 := he.hasMFDerivAt.comp x (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).hasMFDerivAt
  rw [SolidTorus.coverPoint, ← tangentMap_comp_at _
    ((contMDiff_circleTube hs).mdifferentiableAt (by simp))
    (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 1))
    (fun z => ((h ∘ Prod.snd) z, (⇑Circle.exp ∘ Prod.fst) z)) x v = _
  rw [(h1.prodMk h2).mfderiv]
  refine Prod.ext rfl ?_
  exact congrArg (fun φ => φ v.1) (TQFT.differential_circleExp x.1)

theorem det_conj_cover :
    LinearMap.det ((LinearMap.id (R := ℝ) (M := ℝ)).prodMap
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).toLinearMap) = -1 := by
  rw [← LinearMap.det_toMatrix SolidTorus.coverBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, SolidTorus.coverBasis]

variable [IsManifold (𝓡 2) ∞ X] {o : ManifoldOrientation (𝓡 2) X}

/-- Either of a piece and its mirror gives a positively oriented solid torus. -/
theorem isOrientationPreserving_circleTube_or_conj {h : ℂ → X}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ h) (hi : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) h z)) :
    IsOrientationPreserving SolidTorus.orientation (o.prod TQFT.circleOrientation) (circleTube h) ∨
      IsOrientationPreserving SolidTorus.orientation (o.prod TQFT.circleOrientation)
        (circleTube (h ∘ Complex.conjCLE)) := by
  have hT := contMDiff_circleTube hs
  have hb : ∀ q, Bijective
      (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod (𝓡 1)) (circleTube h) q) := fun q => by
    have hq : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) h q.2) := ⟨hi q.2,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) h q.2).toLinearMap)
        (show finrank ℝ ℂ = finrank ℝ (EuclideanSpace ℝ (Fin 2)) by
          rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin])).1 (hi q.2)⟩
    refine ⟨fun v v' e => ?_, fun w => ?_⟩
    · have e' := (mfderiv_circleTube_apply hs q v).symm.trans
        (Eq.trans e (mfderiv_circleTube_apply hs q v'))
      exact Prod.ext (congrArg Prod.snd e' :) (hq.1 (congrArg Prod.fst e'))
    · obtain ⟨v, hv⟩ := hq.2 w.1
      exact ⟨((w.2, v) : EuclideanSpace ℝ (Fin 1) × ℂ),
        (mfderiv_circleTube_apply hs q _).trans (Prod.ext hv rfl)⟩
  have hu : IsPreconnected (univ : Set (Circle × ℂ)) := isPreconnected_univ
  rcases preservesOrientationAt_or_neg (o := SolidTorus.orientation)
      (o' := o.prod TQFT.circleOrientation) (hb (1, 0)) with h0 | h0
  · exact .inl fun q => h0.of_isPreconnected hu
      (fun y _ => (hT.of_le (by simp)) y) (fun y _ => hb y) trivial trivial
  · refine .inr fun q => ?_
    obtain ⟨x, rfl⟩ := SolidTorus.surjective_cover q
    let L : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      (ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    let c : Circle × ℂ → Circle × ℂ := Prod.map id Complex.conjCLE
    have hc : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ c :=
      contMDiff_id.prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff
    have hL : PreservesOrientationAt SolidTorus.coverManifoldOrientation
        (-SolidTorus.coverManifoldOrientation) L x := by
      refine (preservesOrientationAt_or_neg ?_).resolve_left fun hp => ?_
      · rw [show differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) L x = L from
          (L.hasFDerivAt (x := x)).hasMFDerivAt.mfderiv]
        exact Function.bijective_id.prodMap Complex.conjCLE.bijective
      · have hp' : PreservesOrientation L.toLinearMap SolidTorus.coverOrientation
            SolidTorus.coverOrientation := by
          have hp₀ : PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) L x).toLinearMap
              SolidTorus.coverOrientation SolidTorus.coverOrientation := hp
          rwa [show differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) L x = L from
            (L.hasFDerivAt (x := x)).hasMFDerivAt.mfderiv] at hp₀
        rw [preservesOrientation_self_iff_det_pos, show L.toLinearMap =
          (LinearMap.id (R := ℝ) (M := ℝ)).prodMap
            (Complex.conjCLE : ℂ →L[ℝ] ℂ).toLinearMap from rfl, det_conj_cover] at hp'
        linarith
    have hcov := SolidTorus.contMDiff_cover
    have hneg : PreservesOrientationAt (-SolidTorus.coverManifoldOrientation)
        (-SolidTorus.orientation) SolidTorus.cover (L x) :=
      preservesOrientationAt_neg_neg_iff.2 (SolidTorus.preserves_orientation_cover (L x))
    have hLd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) L x :=
      L.differentiableAt.mdifferentiableAt
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (L x) :=
      hcov.mdifferentiableAt (by simp)
    have hcL : PreservesOrientationAt SolidTorus.coverManifoldOrientation
        (-SolidTorus.orientation) (c ∘ SolidTorus.cover) x := by
      have hfun : c ∘ SolidTorus.cover = SolidTorus.cover ∘ L := funext fun z => rfl
      rw [hfun]
      exact PreservesOrientationAt.comp (o' := -SolidTorus.coverManifoldOrientation) hneg hL hcd hLd
    have hcq : PreservesOrientationAt SolidTorus.orientation (-SolidTorus.orientation) c
        (SolidTorus.cover x) :=
      PreservesOrientationAt.of_comp_right (o := SolidTorus.coverManifoldOrientation)
        (SolidTorus.preserves_orientation_cover x) hcL (hc.mdifferentiableAt (by simp))
        (hcov.mdifferentiableAt (by simp))
    have h1 : PreservesOrientationAt (-SolidTorus.orientation) (o.prod TQFT.circleOrientation)
        (circleTube h) (c (SolidTorus.cover x)) :=
      preservesOrientationAt_neg_left_iff.2 (h0.of_isPreconnected hu
        (fun y _ => (hT.of_le (by simp)) y) (fun y _ => hb y) trivial trivial)
    have hfun : circleTube (h ∘ Complex.conjCLE) = circleTube h ∘ c := funext fun z => rfl
    have hTd : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod (𝓡 1)) (circleTube h)
        (c (SolidTorus.cover x)) := hT.mdifferentiableAt (by simp)
    have hcd' : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) c
        (SolidTorus.cover x) := hc.mdifferentiableAt (by simp)
    change PreservesOrientationAt SolidTorus.orientation (o.prod TQFT.circleOrientation)
      (circleTube (h ∘ Complex.conjCLE)) (SolidTorus.cover x)
    rw [hfun]
    exact PreservesOrientationAt.comp (o' := -SolidTorus.orientation) h1 hcq hTd hcd'

/-- A closed disc bounded by a curve is a round disc in a positively oriented plane piece whose
closure avoids a given closed set off the disc. -/
theorem exists_discTube {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : ManifoldOrientation (𝓡 2) X) (γ : SimpleClosedCurve (𝓡 2) X) {f : ℂ → X}
    (hf : ContinuousOn f (closedBall 0 1)) (hfi : InjOn f (closedBall 0 1))
    (hfγ : f '' sphere 0 1 = γ.range) {K : Set X} (hK : IsClosed K)
    (hd : Disjoint K (f '' closedBall 0 1)) :
    ∃ (h : ℂ → X) (ρ : ℝ), 0 < ρ ∧ IsOpenEmbedding h ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ h ∧
      IsOrientationPreserving SolidTorus.orientation (o.prod TQFT.circleOrientation)
        (circleTube h) ∧
      h '' closedBall 0 ρ = f '' closedBall 0 1 ∧ h '' sphere 0 ρ = f '' sphere 0 1 ∧
      Disjoint K (closure (range h)) := by
  obtain ⟨g, hg, hgs, hgi, hgd, hgc⟩ := γ.exists_planeChart_of_isDiscMap
    (S := { carrier := X, orientation := o }) (f := f) ⟨hf, hfi⟩ hfγ
  have hsub : closedBall (0 : ℂ) 1 ⊆ g ⁻¹' Kᶜ := fun z hz hzK =>
    disjoint_left.1 hd hzK (hgd ▸ mem_image_of_mem g hz)
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (hg.continuous.isOpen_preimage _ hK.isOpen_compl) hsub
  rw [cthickening_closedBall hδ.le zero_le_one] at hδsub
  set R := δ + 1
  have hR : 1 < R := by linarith
  set u : ℂ → ℂ := fun z => OpenPartialHomeomorph.univUnitBall z
  have hu : ∀ z : ℂ, u z = (√(1 + ‖z‖ ^ 2))⁻¹ • z := fun z => rfl
  have hnu : ∀ z : ℂ, ‖R • u z‖ = R * ‖z‖ / √(1 + ‖z‖ ^ 2) := fun z => by
    rw [norm_smul, hu, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    ring
  have hus : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univUnitBall
  set v : ℂ → ℂ := fun z => R • u z
  have hvs : ContDiff ℝ ∞ v := hus.const_smul R
  have hvo : IsOpenEmbedding v :=
    ((Homeomorph.smulOfNeZero R (by linarith)).isOpenEmbedding).comp
      (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl)
  have hvi : ∀ z, Injective (fderiv ℝ v z) := fun z => by
    have hsymm : DifferentiableAt ℝ (OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm (u z) :=
      ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).differentiableOn
        (by simp)).differentiableAt (isOpen_ball.mem_nhds
          (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z)))
    have hid : (fderiv ℝ (OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm (u z)).comp
        (fderiv ℝ u z) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp z hsymm (hus.differentiable (by simp) z),
        show (OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm ∘ u = id from
          funext fun y => OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ y), fderiv_id]
    rw [show fderiv ℝ v z = R • fderiv ℝ u z from
      fderiv_fun_const_smul (hus.differentiable (by simp) z) R]
    exact (smul_right_injective ℂ (by linarith : R ≠ 0)).comp
      (LeftInverse.injective (g := fderiv ℝ _ (u z)) fun y => congrArg (fun φ => φ y) hid)
  have hvr : range v ⊆ closedBall 0 R := by
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff, hnu, div_le_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by linarith)
    linarith
  have hball : closedBall (0 : ℂ) 1 ⊆ range v := fun w hw => by
    refine ⟨(OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm (R⁻¹ • w), ?_⟩
    have hm : R⁻¹ • w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith),
        inv_mul_lt_iff₀ (by linarith), mul_one]
      exact (mem_closedBall_zero_iff.1 hw).trans_lt hR
    change R • u _ = w
    rw [show u _ = R⁻¹ • w from OpenPartialHomeomorph.univUnitBall.right_inv hm, smul_smul,
      mul_inv_cancel₀ (by linarith), one_smul]
  set ρ := 1 / √(R ^ 2 - 1)
  have hR2 : 0 < R ^ 2 - 1 := by nlinarith
  have hρ : 0 < ρ := by positivity
  have hρ2 : ρ ^ 2 = 1 / (R ^ 2 - 1) := by rw [div_pow, Real.sq_sqrt hR2.le, one_pow]
  have hle : ∀ z, ‖v z‖ ≤ 1 ↔ ‖z‖ ≤ ρ := fun z => by
    rw [hnu, div_le_one (by positivity), Real.le_sqrt (by positivity) (by positivity),
      ← sq_le_sq₀ (norm_nonneg z) hρ.le, hρ2, le_div_iff₀ hR2]
    constructor <;> intro h <;> linarith
  have heq : ∀ z, ‖v z‖ = 1 ↔ ‖z‖ = ρ := fun z => by
    rw [hnu, div_eq_one_iff_eq (by positivity), eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity)
      (by positivity), ← sq_eq_sq₀ (norm_nonneg z) hρ.le, hρ2, eq_div_iff hR2.ne']
    constructor <;> intro h <;> linarith
  have himage : ∀ (h : ℂ → X), h = g ∘ v → h '' closedBall 0 ρ = f '' closedBall 0 1 ∧
      h '' sphere 0 ρ = f '' sphere 0 1 ∧ Disjoint K (closure (range h)) := by
    rintro _ rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [show closedBall (0 : ℂ) ρ = v ⁻¹' closedBall 0 1 from
          Set.ext fun z => by simp [(hle z)],
        image_comp, image_preimage_eq_of_subset hball, hgd]
    · rw [show sphere (0 : ℂ) ρ = v ⁻¹' sphere 0 1 from Set.ext fun z => by simp [(heq z)],
        image_comp, image_preimage_eq_of_subset (sphere_subset_closedBall.trans hball), hgc, hfγ]
    · rw [range_comp]
      refine Set.disjoint_left.2 fun x hxK hx => ?_
      obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono hvr)
        ((isCompact_closedBall _ _).image hg.continuous).isClosed hx
      exact hδsub hz hxK
  obtain ⟨hd1, hs1, hK1⟩ := himage _ rfl
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (g ∘ v) := hgs.comp hvs.contMDiff
  have hi : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (g ∘ v) z) := fun z => by
    rw [mfderiv_comp z (hgs.mdifferentiableAt (by simp))
      (hvs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (hgi (v z)).comp (hvi z)
  rcases isOrientationPreserving_circleTube_or_conj (o := o) hs hi with ho | ho
  · exact ⟨g ∘ v, ρ, hρ, hg.comp hvo, hs, ho, hd1, hs1, hK1⟩
  · refine ⟨(g ∘ v) ∘ Complex.conjCLE, ρ, hρ,
      (hg.comp hvo).comp Complex.conjCLE.toHomeomorph.isOpenEmbedding,
      hs.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff, ho, ?_, ?_, ?_⟩
    · rw [image_comp (g ∘ v), ContinuousLinearEquiv.image_eq_preimage_symm,
        show (Complex.conjCLE.symm : ℂ → ℂ) ⁻¹' closedBall 0 ρ = closedBall 0 ρ from
          Set.ext fun z => by simp [show ‖Complex.conjCLE.symm z‖ = ‖z‖ from Complex.norm_conj z],
            hd1]
    · rw [image_comp (g ∘ v), ContinuousLinearEquiv.image_eq_preimage_symm,
        show (Complex.conjCLE.symm : ℂ → ℂ) ⁻¹' sphere 0 ρ = sphere 0 ρ from
          Set.ext fun z => by simp [show ‖Complex.conjCLE.symm z‖ = ‖z‖ from Complex.norm_conj z],
            hs1]
    · rwa [Complex.conjCLE.surjective.range_comp]

namespace CurveSystem

variable [T2Space X] {A : ℂˣ}

open SolidTorus in
/-- A circle bounding a disc round one fibre is left out by transforming the polynomial of that
fibre. -/
theorem pointsValue_circle [DecidableEq X]
    (Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ)
    {C C' : CurveSystem X} {h : ℂ → X} {ρ : ℝ} (hρ : 0 < ρ) (ho : IsOpenEmbedding h)
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ h)
    (hp : IsOrientationPreserving SolidTorus.orientation (o.prod TQFT.circleOrientation)
      (circleTube h))
    (hC : C.support = C'.support ∪ h '' sphere 0 ρ) {S : Finset X}
    (hd : Disjoint (C'.support ∪ ↑S) (closure (range h))) (hS : ↑S ⊆ C'.supportᶜ) (c : X → ℂ[X])
    {P P' : ℂ[X]}
    (hP : ∀ {ρ η : ℝ} {u : ℂ} (hρ : 0 < ρ) (hu : u ≠ 0) (hη : η ≠ 0),
      SkeinModule.threadEach SolidTorus.orientation A
          (coverLink (isCoverLink_movedCoreMeridian (θ := 0) (w := 0) hρ hu (.inl hη)))
          ![P, Polynomial.X] =
        SkeinModule.threadEach SolidTorus.orientation A
          (coverLink (isCoverLink_parallel 0 (r := fun _ : Fin 1 => (0 : ℝ))
            (fun _ _ _ => Subsingleton.elim _ _) (w := fun _ => u) fun _ => hu)) fun _ => P') :
    pointsValue Ψ C 0 (insert (h 0) S) (update c (h 0) P) =
      pointsValue Ψ C' 0 (insert (h 0) S) (update c (h 0) P') := by
  set p := h 0
  have hoff : ∀ x ∈ range h, x ∉ C'.support ∧ x ∉ S := fun x hx =>
    ⟨fun hx' => hd.notMem_of_mem_left (.inl hx') (subset_closure hx),
      fun hx' => hd.notMem_of_mem_left (.inr hx') (subset_closure hx)⟩
  obtain ⟨hpC', hpS⟩ := hoff p (mem_range_self 0)
  have hpC : p ∉ C.support := by
    rw [hC]
    rintro (hx | ⟨z, hz, hzp⟩)
    · exact hpC' hx
    · rw [ho.injective hzp, mem_sphere_zero_iff_norm, norm_zero] at hz
      exact hρ.ne hz
  have hSC : ∀ x ∈ S, x ∉ C.support := fun x hx hxC => by
    rw [hC] at hxC
    rcases hxC with hx' | ⟨z, -, rfl⟩
    · exact hS hx hx'
    · exact (hoff _ (mem_range_self z)).2 hx
  have hSC' : ∀ x ∈ S, x ∉ C'.support := fun x hx => hS hx
  -- the two sides of the tube
  have hT := contMDiff_circleTube hs
  have hTi := injective_circleTube ho.injective
  have hTb : ∀ q, Bijective
      (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod (𝓡 1)) (circleTube h) q) :=
        fun q => (hp q).bijective
  let V : TopologicalSpace.Opens (X × Circle) :=
    ⟨(closure (range h))ᶜ ×ˢ univ, isClosed_closure.isOpen_compl.prod isOpen_univ⟩
  have hVo := (o.prod TQFT.circleOrientation).isOrientationPreserving_restrict V
  have hTV : Disjoint (range (circleTube h)) (range (Subtype.val : V → X × Circle)) := by
    rw [Subtype.range_coe]
    rintro _ hs₁ hs₂ q hq
    obtain ⟨y, rfl⟩ := hs₁ hq
    exact (hs₂ hq).1 (subset_closure (mem_range_self y.2))
  set m' := fibreMarksOf C'.support S
  set Ks := C'.markedLink 0 m'
  have hKs : Ks.image ⊆ range (Subtype.val : V → X × Circle) := by
    rw [Subtype.range_coe, show Ks.image = _ from FramedLink.image_union _ _ _]
    rintro q (hq | hq)
    · exact ⟨fun hq' => hd.notMem_of_mem_left (.inl (fst_mem_support_of_mem_image hq)) hq', trivial⟩
    · obtain ⟨j, hj⟩ := m'.fst_mem_of_mem_image hq
      exact ⟨fun hq' => hd.notMem_of_mem_left (.inr (hj ▸ proj_fibreMarksOf_mem j)) hq', trivial⟩
  obtain ⟨K₀, hK₀⟩ := FramedLink.exists_map_eq (f := (Subtype.val : V → X × Circle))
    contMDiff_subtype_val Subtype.val_injective (ManifoldOrientation.bijective_differential_val V)
    Ks hKs
  set K := K₀.map contMDiff_subtype_val Subtype.val_injective hVo.injective_mfderiv
  let R : Fin K₀.numComponents → ℂ[X] := fun j => C'.liftColour c (K.curve j 0).1
  let F : SkeinModule SolidTorus.orientation ℂ A →ₗ[ℂ] ℂ :=
    Ψ ∘ₗ (SkeinModule.union₂ ℂ A hT hTi hp contMDiff_subtype_val Subtype.val_injective hVo
      hTV).flip (SkeinModule.threadEach ((o.prod TQFT.circleOrientation).restrict V) A K₀ R)
  have hdis : ∀ L : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
      Disjoint (L.map hT hTi hp.injective_mfderiv).image K.image := fun L =>
    L.disjoint_image_map _ _ _ (hTV.symm.mono_left (by rw [hK₀]; exact hKs))
  -- the framing of the fibre
  obtain ⟨u, hu⟩ : ∃ u : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) h 0 u = markVector := by
    obtain ⟨⟨a, u⟩, hau⟩ := (hTb (1, 0)).surjective
      ((markVector, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
    exact ⟨u, congrArg Prod.fst ((mfderiv_circleTube_apply hs (1, 0) (a, u)).symm.trans hau)⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact markVector_ne_zero (hu.symm.trans (map_zero _))
  have hcore : ∀ t : ℝ, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod (𝓡 1)) (circleTube h)
      (coverPoint (windingCurve 1 0 0 t) (windingFraming 0 0 u t)) =
      FibreMarks.fibreBand (⟨p, markVector⟩ : TangentBundle (𝓡 2) X) t := fun t => by
    rw [tangentMap_circleTube_coverPoint hs, FibreMarks.fibreBand,
      show windingCurve 1 0 0 t = (2 * π * t, (0 : ℂ)) by simp [windingCurve],
      show windingFraming 0 0 u t = ((0 : ℝ), u) by simp [windingFraming, SolidTorus.turn]]
    refine congrArg (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm (Prod.ext ?_ ?_)
    · exact Bundle.TotalSpace.ext rfl (heq_of_eq hu)
    · exact Bundle.TotalSpace.ext rfl (heq_of_eq (map_zero _))
  have hcircle : ∀ t : ℝ, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod (𝓡 1)) (circleTube h)
      (coverPoint (((0 : ℝ), (0 : ℂ)) + windingCurve 0 1 ρ t)
        (windingFraming 1 (2 * π) ((0 : ℝ) : ℂ) t)) =
      circleTangentPoint (h ((ρ : ℂ) * SolidTorus.turn 1 t)) := fun t => by
    rw [tangentMap_circleTube_coverPoint hs, circleTangentPoint, circlePush_eq,
      show (((0 : ℝ), (0 : ℂ)) + windingCurve 0 1 ρ t : ℝ × ℂ) =
        ((0 : ℝ), (ρ : ℂ) * SolidTorus.turn 1 t) by simp [windingCurve],
      show windingFraming 1 (2 * π) ((0 : ℝ) : ℂ) t = (2 * π, (0 : ℂ)) by simp [windingFraming],
      mul_zero]
    refine congrArg (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm (Prod.ext ?_ rfl)
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (map_zero _))
  have hsphere : range (fun t : ℝ => (ρ : ℂ) * SolidTorus.turn 1 t) = sphere 0 ρ := by
    refine subset_antisymm (range_subset_iff.2 fun t => ?_) fun z hz => ?_
    · simp [SolidTorus.turn, Complex.norm_exp, abs_of_pos hρ]
    · obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Complex.exp (θ * Complex.I) = z / ρ :=
        (Complex.norm_eq_one_iff _).1 (by
          rw [norm_div, mem_sphere_zero_iff_norm.1 hz, Complex.norm_real,
            Real.norm_of_nonneg hρ.le, div_self hρ.ne'])
      refine ⟨θ / (2 * π), ?_⟩
      change (ρ : ℂ) * SolidTorus.turn 1 (θ / (2 * π)) = z
      have e : ((1 : ℤ) * (2 * π) * Complex.I : ℂ) * ((θ / (2 * π) : ℝ) : ℂ) = θ * Complex.I := by
        push_cast
        field_simp
      rw [SolidTorus.turn, e, hθ, mul_div_cancel₀ _ (by exact_mod_cast hρ.ne')]
  -- a tube link beside the rest is a marked link
  have key : ∀ (C₁ : CurveSystem X) (c₁ : X → ℂ[X])
      (L : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (Q : Fin L.numComponents → ℂ[X]),
      (C₁.markedLink 0 (fibreMarksOf C₁.support (insert p S))).support =
        (L.map hT hTi hp.injective_mfderiv).support ∪ K.support →
      (∀ i, C₁.liftColour c₁ ((L.map hT hTi hp.injective_mfderiv).curve i 0).1 = Q i) →
      (∀ x ∈ C'.support ∪ ↑S, C₁.liftColour c₁ x = C'.liftColour c x) →
      F (SkeinModule.threadEach SolidTorus.orientation A L Q) =
        pointsValue Ψ C₁ 0 (insert p S) c₁ := by
    intro C₁ c₁ L Q hsupp hQ hR
    refine (congrArg Ψ (SkeinModule.threadEach_union_map L K₀ Q R hT hTi hp
      contMDiff_subtype_val Subtype.val_injective hVo hTV (hdis L)).symm).trans ?_
    refine Eq.trans ?_ (projValue_eq_markedValue
      (L := (L.map hT hTi hp.injective_mfderiv).union K (hdis L))
      (fibreMarksOf C₁.support (insert p S)) ?_ c₁)
    · refine congrArg Ψ (congrArg (SkeinModule.threadEach _ A _) (funext fun i => ?_))
      change (Fin.append Q R i : ℂ[X]) = C₁.liftColour c₁
        (Fin.append (L.map hT hTi hp.injective_mfderiv).band K.band i 0).proj.1
      induction i using Fin.addCases with
      | left i => erw [Fin.append_left, Fin.append_left]; exact (hQ i).symm
      | right j =>
        erw [Fin.append_right, Fin.append_right]
        refine (hR _ ?_).symm
        have hj : (K.band j 0).proj ∈ Ks.image := hK₀ ▸ FramedLink.mem_image.2 ⟨j, 0, rfl⟩
        rw [show Ks.image = _ from FramedLink.image_union _ _ _] at hj
        rcases hj with hj | hj
        · exact .inl (fst_mem_support_of_mem_image hj)
        · obtain ⟨i, hi⟩ := m'.fst_mem_of_mem_image hj
          exact .inr (hi ▸ proj_fibreMarksOf_mem i)
    · rw [FramedLink.support_union, hsupp]
  have hKsupp : K.support = circleTangentPoint '' C'.support ∪
      ⋃ v ∈ (fun x => (⟨x, markVector⟩ : TangentBundle (𝓡 2) X)) '' ↑S,
        range (FibreMarks.fibreBand v) := by
    rw [hK₀, show Ks.support = _ from FramedLink.support_union _ _ _, C'.support_windLift_zero,
      m'.support_link_eq, range_frame_fibreMarksOf,
      sdiff_eq_left.2 (Set.disjoint_left.2 fun x hx hx' => hSC' x hx hx')]
  have hmarks : ∀ C₁ : CurveSystem X, (∀ x ∈ insert p S, x ∉ C₁.support) →
      (C₁.markedLink 0 (fibreMarksOf C₁.support (insert p S))).support = circleTangentPoint '' C₁.support ∪
        (range (FibreMarks.fibreBand (⟨p, markVector⟩ : TangentBundle (𝓡 2) X)) ∪
          ⋃ v ∈ (fun x => (⟨x, markVector⟩ : TangentBundle (𝓡 2) X)) '' ↑S,
            range (FibreMarks.fibreBand v)) := fun C₁ h₁ => by
    rw [markedLink, FramedLink.support_union, C₁.support_windLift_zero,
      FibreMarks.support_link_eq, range_frame_fibreMarksOf,
      sdiff_eq_left.2 (Set.disjoint_left.2 fun x hx hx' => h₁ x (Finset.mem_coe.1 hx) hx'),
      Finset.coe_insert, image_insert_eq, biUnion_insert]
  have hfix : ∀ (C₁ : CurveSystem X) (Q : ℂ[X]), (∀ x ∈ S, x ∉ C₁.support) →
      C'.support ⊆ C₁.support → ∀ x ∈ C'.support ∪ ↑S,
        C₁.liftColour (update c p Q) x = C'.liftColour c x := fun C₁ Q h₁ h₂ x hx => by
    rcases hx with hx | hx
    · rw [liftColour_of_mem _ (h₂ hx), liftColour_of_mem _ hx]
    · rw [liftColour_of_notMem _ (h₁ x hx), liftColour_of_notMem _ (hSC' x hx),
        update_of_ne (by rintro rfl; exact hpS hx)]
  set M := coverLink (isCoverLink_movedCoreMeridian (θ := 0) (w := 0) hρ hu0
    (.inl (by positivity : (2 * π : ℝ) ≠ 0)))
  set M₀ := coverLink (isCoverLink_parallel 0 (r := fun _ : Fin 1 => (0 : ℝ))
    (fun _ _ _ => Subsingleton.elim _ _) (w := fun _ => u) fun _ => hu0)
  have e1 : F (SkeinModule.threadEach SolidTorus.orientation A M ![P, Polynomial.X]) =
      pointsValue Ψ C 0 (insert p S) (update c p P) := by
    refine key C _ M _ ?_ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      (hfix C P hSC (hC ▸ subset_union_left))
    · rw [hmarks C (by simpa [hpC] using hSC), hKsupp, FramedLink.support_map,
        support_coverLink, show (⋃ i : Fin 2, range fun t => coverPoint
          (![windingCurve 1 0 0, fun t => (((0 : ℝ), (0 : ℂ)) : ℝ × ℂ) + windingCurve 0 1 ρ t] i t)
          (![windingFraming 0 0 u, windingFraming 1 (2 * π) ((0 : ℝ) : ℂ)] i t)) =
        (range fun t => coverPoint (windingCurve 1 0 0 t) (windingFraming 0 0 u t)) ∪
          range fun t => coverPoint (((0 : ℝ), (0 : ℂ)) + windingCurve 0 1 ρ t)
            (windingFraming 1 (2 * π) ((0 : ℝ) : ℂ) t) by
          ext z; simp [Fin.exists_fin_two],
        image_union, ← range_comp, ← range_comp,
        show (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod (𝓡 1)) (circleTube h) ∘
          fun t => coverPoint (windingCurve 1 0 0 t) (windingFraming 0 0 u t)) = _
            from funext hcore,
        show (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod (𝓡 1)) (circleTube h) ∘
          fun t => coverPoint (((0 : ℝ), (0 : ℂ)) + windingCurve 0 1 ρ t)
            (windingFraming 1 (2 * π) ((0 : ℝ) : ℂ) t)) = _ from funext hcircle,
        show (fun t : ℝ => circleTangentPoint (h ((ρ : ℂ) * SolidTorus.turn 1 t))) =
          circleTangentPoint ∘ h ∘ fun t => (ρ : ℂ) * SolidTorus.turn 1 t from rfl,
        range_comp, range_comp, hsphere, hC, image_union]
      ac_rfl
    · change C.liftColour (update c p P) (tangentMap _ _ (circleTube h)
        (coverPoint (windingCurve 1 0 0 0) (windingFraming 0 0 u 0))).proj.1 = P
      rw [hcore]
      exact (liftColour_of_notMem _ hpC).trans (update_self _ _ _)
    · change C.liftColour (update c p P) (tangentMap _ _ (circleTube h)
        (coverPoint (((0 : ℝ), (0 : ℂ)) + windingCurve 0 1 ρ 0)
          (windingFraming 1 (2 * π) ((0 : ℝ) : ℂ) 0))).proj.1 = Polynomial.X
      rw [hcircle]
      exact liftColour_of_mem _ (hC ▸ .inr ⟨_, hsphere ▸ ⟨0, rfl⟩, rfl⟩)
  have e2 : F (SkeinModule.threadEach SolidTorus.orientation A M₀ fun _ => P') =
      pointsValue Ψ C' 0 (insert p S) (update c p P') := by
    refine key C' _ M₀ _ ?_ (fun i => ?_) (hfix C' P' hSC' subset_rfl)
    · rw [hmarks C' (by simpa [hpC'] using hSC'), hKsupp, FramedLink.support_map,
        support_coverLink, iUnion_const, ← range_comp,
        show (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod (𝓡 1)) (circleTube h) ∘
          fun t => coverPoint (windingCurve 1 0 0 t) (windingFraming 0 0 u t)) = _
            from funext hcore]
      ac_rfl
    · change C'.liftColour (update c p P') (tangentMap _ _ (circleTube h)
        (coverPoint (windingCurve 1 0 0 0) (windingFraming 0 0 u 0))).proj.1 = P'
      rw [hcore]
      exact (liftColour_of_notMem _ hpC').trans (update_self _ _ _)
  rw [← e1, ← e2]
  exact congrArg F (hP hρ hu0 (by positivity))

end CurveSystem

end Canon

end
