/-
A map exchanging the sides of a curve reverses it.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappingNormalForm
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.Sides

/-!
# Exchanging the sides

An orientation-preserving diffeomorphism which carries a curve to itself and the side below the
first new point to the side below the second reverses the direction of the curve: in the coordinates
of a band it would otherwise be a reflection.

## Main results

* `BordismPresentation.Separating.exists_strictAnti_of_exchange`.
-/

noncomputable section

open Set Function Filter Canon
open scoped Topology ContDiff Manifold

namespace BordismPresentation.Separating

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier} {C : γ.CutAndCap}

/-- **The reversal.** -/
theorem exists_strictAnti_of_exchange (hsep : C.disc₂ 0 ∉ connectedComponent (C.disc₁ 0))
    {r : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (hr : (r : S.carrier ≃ₜ S.carrier) '' γ.range = γ.range)
    (hside : MapsTo (r : S.carrier ≃ₜ S.carrier) (sideSet C (C.disc₁ 0))
      (sideSet C (C.disc₂ 0))) :
    ∃ v : ℝ → ℝ, StrictAnti v ∧ ∀ t, (r : S.carrier ≃ₜ S.carrier) (γ t) = γ (v t) := by
  obtain ⟨u, huc, hu, hru, -⟩ := SimpleClosedCurve.exists_strictMono_or_strictAnti (γ := γ)
    (f := r) fun t => hr ▸ mem_image_of_mem _ ⟨t, rfl⟩
  rcases hu with hu | hu
  swap
  · exact ⟨u, hu, hru⟩
  exfalso
  set R : S.carrier ≃ₜ S.carrier := (r : S.carrier ≃ₜ S.carrier)
  set e := C.band with he_def
  have he := C.isAnnularBand_band
  have he' := he.comp_diffeomorphism r.2.1
  obtain ⟨σ, τ, hσ, hτ, f, δ, hδ, hfs, hef, hfp, hf0, hapos, hbpos⟩ :=
    he.exists_oriented_transition he' (by
      show range (fun x : ℝ => e (x, 0)) = range fun x : ℝ => R (e (x, 0))
      simp only [he_def, C.band_core]
      rw [show (fun x : ℝ => R (γ x)) = R ∘ γ.toFun from rfl, range_comp]
      exact hr.symm)
  have hop : IsOpen {q : ℝ × ℝ | |q.2| < δ} := isOpen_lt continuous_snd.abs continuous_const
  have hmem : ∀ x : ℝ, ((x, 0) : ℝ × ℝ) ∈ {q : ℝ × ℝ | |q.2| < δ} := fun x => by simp [hδ]
  have hfd : ∀ x : ℝ, HasFDerivAt f (fderiv ℝ f (x, 0)) (x, 0) := fun x =>
    ((hfs.contDiffAt (hop.mem_nhds (hmem x))).differentiableAt (by simp)).hasFDerivAt
  have hax : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ((y, 0) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) x := fun x =>
    HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x (0 : ℝ))
  -- the direction
  set a : ℝ → ℝ := fun x => (f (x, 0)).1
  have had : ∀ x, HasDerivAt a (fderiv ℝ f (x, 0) (1, 0)).1 x := fun x =>
    hasFDerivAt_fst.comp_hasDerivAt (f := fun y => f (y, 0)) x
      ((hfd x).comp_hasDerivAt (f := fun y : ℝ => ((y, 0) : ℝ × ℝ)) x (hax x))
  have hmono : StrictMono a := strictMono_of_hasDerivAt_pos had hapos
  have hint : ∀ x, ∃ m : ℤ, u (a x) - σ * x = m := fun x => by
    have h := hef (x, 0) (hmem x)
    simp only [mul_zero, comp_apply, show f (x, 0) = (a x, 0) from Prod.ext rfl (hf0 x),
      C.band_core] at h
    rw [show (r : S.carrier ≃ₜ S.carrier) (γ (a x)) = γ (u (a x)) from hru _] at h
    obtain ⟨m, hm⟩ := γ.injective_mod _ _ h
    exact ⟨-m, by push_cast; linarith⟩
  have hconst : u (a 1) - σ * 1 = u (a 0) - σ * 0 :=
    isPreconnected_univ.constant_of_mapsTo
      Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
      ((huc.comp (continuous_iff_continuousAt.2 fun x => (had x).continuousAt)).sub
        (continuous_const.mul continuous_id)).continuousOn
      (fun x _ => (hint x).imp fun m h => h.symm) (mem_univ (1 : ℝ)) (mem_univ (0 : ℝ))
  obtain rfl : σ = 1 := hσ.resolve_right fun h => by
    rw [h] at hconst
    linarith [hu (hmono zero_lt_one)]
  -- the sides
  have hb : HasDerivAt (fun s => (f (0, s)).2) (fderiv ℝ f (0, 0) (0, 1)).2 0 :=
    hasFDerivAt_snd.comp_hasDerivAt (f := fun s => f (0, s)) (0 : ℝ)
      ((hfd 0).comp_hasDerivAt (f := fun s : ℝ => (((0 : ℝ), s) : ℝ × ℝ)) (0 : ℝ)
        (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (hasDerivAt_id 0)))
  have hslope := ((hasDerivAt_iff_tendsto_slope.1 hb).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun s hs => ne_of_gt hs))).eventually
      (lt_mem_nhds (hbpos 0))
  obtain ⟨s, hs, hs0, hsδ⟩ := (hslope.and (Ioo_mem_nhdsGT hδ)).exists
  have hf2 : 0 < (f (0, s)).2 := by
    rw [slope_def_field, hf0, sub_zero, sub_zero] at hs
    exact (div_pos_iff_of_pos_right hs0).1 hs
  obtain rfl : τ = -1 := hτ.resolve_left fun h => by
    subst h
    have h1 := hef (0, s) (by rwa [abs_of_pos hs0])
    refine Set.disjoint_right.1 (disjoint_sideSet hsep) (hside (band_mem_sideSet_pos hf2)) ?_
    rw [show R (C.band (f (0, s))) = _ from h1]
    exact band_mem_sideSet_pos (show (0 : ℝ) < 1 * s by linarith)
  -- the orientation
  have hA : fderiv ℝ f (0, 0) (1, 0) = ((fderiv ℝ f (0, 0) (1, 0)).1, 0) := by
    refine Prod.ext rfl ?_
    have h : HasDerivAt (fun y => (f (y, 0)).2) (fderiv ℝ f (0, 0) (1, 0)).2 0 :=
      hasFDerivAt_snd.comp_hasDerivAt (f := fun y => f (y, 0)) (0 : ℝ)
        ((hfd 0).comp_hasDerivAt (f := fun y : ℝ => ((y, 0) : ℝ × ℝ)) (0 : ℝ) (hax 0))
    simp only [hf0] at h
    exact h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have key : ∀ P : Orientation ℝ (ℝ × ℝ) (Fin (Module.finrank ℝ (ℝ × ℝ))),
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace P) S.orientation e 0 → False := by
    intro P hP
    have hall : ∀ q, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace P)
        S.orientation e q := fun q => hP.of_isPreconnected isPreconnected_univ
      (fun y _ => he.contMDiff.contMDiffAt.of_le (by simp))
      (fun y _ => he.bijective_mfderiv y) (mem_univ _) (mem_univ q)
    have hed := he.contMDiff.mdifferentiable (n := ∞) (by simp)
    have hfP : PreservesOrientationAt (ManifoldOrientation.ofVectorSpace P)
        (ManifoldOrientation.ofVectorSpace P) f (0, 0) := by
      show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (0, 0)).toLinearMap P P
      rw [preservesOrientation_self_iff_det_pos]
      unfold differential
      rw [mfderiv_eq_fderiv, det_of_apply_fst hA]
      exact mul_pos (hapos 0) (hbpos 0)
    have hRe : PreservesOrientationAt (ManifoldOrientation.ofVectorSpace P) S.orientation
        (R ∘ e) (f (0, 0)) :=
      PreservesOrientationAt.comp (r.2.2.1 _) (hall _) (r.2.1.1.mdifferentiableAt (by simp))
        (hed _)
    have hcomp : PreservesOrientationAt (ManifoldOrientation.ofVectorSpace P) S.orientation
        ((R ∘ e) ∘ f) (0, 0) :=
      PreservesOrientationAt.comp hRe hfP
        ((r.2.1.1.mdifferentiableAt (by simp)).comp _ (hed _))
        (hfd 0).differentiableAt.mdifferentiableAt
    set G : ℝ × ℝ → ℝ × ℝ := fun q => (1 * q.1, -1 * q.2)
    have hnear : e ∘ G =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] (R ∘ e) ∘ f := by
      filter_upwards [hop.mem_nhds (hmem 0)] with q hq
      exact (hef q hq).symm
    have hG : HasFDerivAt G (((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
      (hasFDerivAt_fst.const_mul 1).prodMk (hasFDerivAt_snd.const_mul (-1))
    have hGP := (hall (G (0, 0))).of_comp_left (hcomp.congr hnear) (hed _)
      hG.differentiableAt.mdifferentiableAt
    have hdet : 0 < LinearMap.det (fderiv ℝ G (0, 0)).toLinearMap := by
      have h' : PreservesOrientation
          (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) G (0, 0)).toLinearMap P P := hGP
      rw [preservesOrientation_self_iff_det_pos] at h'
      unfold differential at h'
      rwa [mfderiv_eq_fderiv] at h'
    rw [hG.fderiv, det_of_apply_fst (a := 1) (by simp)] at hdet
    simp at hdet
    linarith
  rcases preservesOrientationAt_or_neg (o := ManifoldOrientation.ofVectorSpace
    Skein.Torus.planeOrientation) (o' := S.orientation) (f := e) (x := 0)
    (he.bijective_mfderiv 0) with h | h
  · exact key _ h
  · exact key (-Skein.Torus.planeOrientation) (preservesOrientationAt_neg_left_iff.2 h)

end BordismPresentation.Separating
