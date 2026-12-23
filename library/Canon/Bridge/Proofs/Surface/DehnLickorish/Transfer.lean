/-
Dehn twists of a closed oriented surface as twist classes of bands on a model surface.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.PairBand
import Canon.Bridge.Proofs.Surface.DehnLickorish.IsAnnularBandComp
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Bridge.Proofs.Surface.InnerTrivial
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Bridge.Proofs.Surface.ModelOther
import Canon.Lemmas.Surface.IntervalCircle
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Surface.DehnTwist

/-!
# Dehn twists on a model surface of the other part of the library

A closed oriented surface of genus `g` is diffeomorphic, preserving orientation, to a closed
oriented surface of the other part of the library.  This carries mapping classes to mapping classes, the Dehn
twist about a curve to the twist class of a positive band about the image curve, and every twist
class back to a Dehn twist.

## Main results

* `Surface.exists_annulus_of_band`: a positive band gives an annulus.
* `Surface.exists_isDehnTwist_of_band`: a positive band gives a Dehn twist about its core.
* `Surface.exists_twistClass_of_isDehnTwist`, `Surface.exists_isDehnTwist_of_twistClass`: twists.
-/

open Set Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- A band read on the circle: the first coordinate is taken in turns, the second is the height
minus one half, three times. -/
private def bandAnnulus (e : ℝ × ℝ → S) (p : Circle × ℝ) : S :=
  e (Complex.arg (p.1 : ℂ) / (2 * Real.pi), 3 * (p.2 - 1 / 2))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- On angles the band read on the circle is the band. -/
private theorem bandAnnulus_exp {e : ℝ × ℝ → S} (he : Canon.IsAnnularBand I e) (u v : ℝ) :
    bandAnnulus e (Circle.exp (2 * Real.pi * u), v) = e (u, 3 * (v - 1 / 2)) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (Circle.exp_arg (Circle.exp (2 * Real.pi * u)))
  rw [bandAnnulus, hm]
  convert he.apply_add_int u _ m using 3
  field_simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- The orientation of the plane is the product of those of two lines. -/
private theorem preserves_id_prod :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) Canon.Skein.Torus.planeOrientation).Preserves
      (Manifold.lineOrientation.prod Manifold.lineOrientation)
      (fun q : ℝ × ℝ => (q.1, q.2)) := by
  intro q
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (q.1, q.2)) q
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    hasFDerivAt_fst.hasMFDerivAt.prodMk hasFDerivAt_snd.hasMFDerivAt
  refine ⟨LinearEquiv.refl ℝ (ℝ × ℝ), fun w => (congrArg (· w) hd.mfderiv).symm, ?_⟩
  have h := _root_.Orientation.prod_basis_orientation
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm))
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm))
  refine Eq.trans ?_ h.symm
  refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
  obtain ⟨j, rfl⟩ := (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp)).surjective i
  fin_cases j
  · have hj : (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp)) 0 =
        _root_.Orientation.finSumFinrankEquiv ℝ ℝ ℝ (Sum.inl ⟨0, by simp⟩) :=
      Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv])
    change ((Basis.finTwoProd ℝ).reindex _) ((finCongr _) 0) = Basis.reindex _ _ ((finCongr _) 0)
    conv_rhs => rw [hj]
    simp [Basis.finTwoProd_zero]
  · have hj : (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp)) 1 =
        _root_.Orientation.finSumFinrankEquiv ℝ ℝ ℝ (Sum.inr ⟨0, by simp⟩) :=
      Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv])
    change ((Basis.finTwoProd ℝ).reindex _) ((finCongr _) 1) = Basis.reindex _ _ ((finCongr _) 1)
    conv_rhs => rw [hj]
    simp [Basis.finTwoProd_one]

omit [T2Space S] in
/-- A band which preserves orientation carries an annulus, read on the circle. -/
theorem exists_annulus_of_band (o : Manifold.Orientation I S) {e : ℝ × ℝ → S}
    (he : Canon.IsAnnularBand I e)
    (hpos : Canon.IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o.toOther e) :
    ∃ k : Circle × Icc (0 : ℝ) 1 → S, Injective k ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ k ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o k ∧
      ∀ (x : ℝ) (t : Icc (0 : ℝ) 1),
        k (Circle.exp (2 * Real.pi * x), t) = e (x, 3 * ((t : ℝ) - 1 / 2)) := by
  let k : Circle × Icc (0 : ℝ) 1 → S := fun p => bandAnnulus e (p.1, p.2)
  let c : ℝ × ℝ → Circle × ℝ := fun q => (Circle.exp (2 * Real.pi * q.1), q.2 / 3 + 1 / 2)
  have hc : bandAnnulus e ∘ c = e := funext fun q => by
    rw [comp_apply, bandAnnulus_exp he]
    congr 1
    exact Prod.ext rfl (by ring)
  have hcsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ c :=
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk
      ((contDiff_snd.div_const 3).add contDiff_const).contMDiff
  have hcsur : Surjective c := fun p => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
    refine ⟨(t / (2 * Real.pi), 3 * (p.2 - 1 / 2)), Prod.ext ?_ ?_⟩
    · change Circle.exp (2 * Real.pi * (t / (2 * Real.pi))) = p.1
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ht]
    · change 3 * (p.2 - 1 / 2) / 3 + 1 / 2 = p.2
      ring
  have hbsm : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) I ∞ (bandAnnulus e) := fun p => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
    let θ : Circle → ℝ := fun z => Complex.arg ((z : ℂ) * (Circle.exp t : ℂ)⁻¹) + t
    have hθ : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ θ p.1 := by
      refine (Manifold.contMDiffOn_arg_mul_inv_add t).contMDiffAt
        ((Complex.isOpen_slitPlane.preimage (by fun_prop)).mem_nhds ?_)
      show (p.1 : ℂ) * (Circle.exp t : ℂ)⁻¹ ∈ Complex.slitPlane
      rw [← ht]
      exact Manifold.circleExp_mul_inv_mem_slitPlane
        ⟨sub_lt_self _ Real.pi_pos, lt_add_of_pos_right _ Real.pi_pos⟩
    have heq : bandAnnulus e =
        fun q : Circle × ℝ => e (θ q.1 / (2 * Real.pi), 3 * (q.2 - 1 / 2)) := funext fun q => by
      rw [← bandAnnulus_exp he, mul_div_cancel₀ _ Real.two_pi_pos.ne',
        Manifold.circleExp_arg_mul_inv_add]
    rw [heq]
    exact he.contMDiff.contMDiffAt.comp p
      ((((contDiff_id.div_const (2 * Real.pi)).contMDiff.contMDiffAt.comp p
        (hθ.comp p contMDiffAt_fst))).prodMk_space
        (((contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt).comp p
          contMDiffAt_snd))
  have hcp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
      Canon.Skein.Torus.planeOrientation).Preserves
      (circleOrientation.prod Manifold.lineOrientation) c := fun q => by
    have hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun u : ℝ => Circle.exp (2 * Real.pi * u) :=
      contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
    have hv : ContDiff ℝ ∞ fun v : ℝ => v / 3 + 1 / 2 :=
      (contDiff_id.div_const 3).add contDiff_const
    have hu' : Manifold.lineOrientation.Preserves circleOrientation
        fun u : ℝ => Circle.exp (2 * Real.pi * u) := fun u => by
      refine Manifold.Orientation.PreservesAt.comp (g := Circle.exp) (preserves_circleExp _) ?_
        ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
        ((contDiff_const.mul contDiff_id).contMDiff.mdifferentiableAt (n := ∞) (by simp))
      refine Manifold.Orientation.preservesAt_real_of_deriv_pos rfl rfl ?_
      simp [Real.pi_pos]
    have hv' : Manifold.lineOrientation.Preserves Manifold.lineOrientation
        fun v : ℝ => v / 3 + 1 / 2 := fun v =>
      Manifold.Orientation.preservesAt_real_of_deriv_pos rfl rfl (by simp)
    exact Manifold.Orientation.PreservesAt.comp (f := fun r : ℝ × ℝ => (r.1, r.2)) (x := q)
      (Manifold.Orientation.Preserves.prodMap hu' hv' (hu.mdifferentiable (by simp))
        (hv.contMDiff.mdifferentiable (by simp)) (q.1, q.2))
      (preserves_id_prod q)
      (((hu.mdifferentiable (by simp)) _).prodMap ((hv.contMDiff.mdifferentiable (by simp)) _))
      (hasFDerivAt_fst.hasMFDerivAt.prodMk hasFDerivAt_snd.hasMFDerivAt).mdifferentiableAt
  have hbp : (circleOrientation.prod Manifold.lineOrientation).Preserves o (bandAnnulus e) :=
    fun p => by
    obtain ⟨q, rfl⟩ := hcsur p
    refine (hcp q).of_comp_right ?_ (hbsm.mdifferentiableAt (by simp))
      (hcsm.mdifferentiableAt (by simp))
    rw [hc]
    refine ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
      Canon.Skein.Torus.planeOrientation).preserves_toOther_iff o e).1 ?_ q
    rwa [Manifold.Orientation.toOther_ofModel]
  have hksm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ k :=
    hbsm.comp (contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  have hkp : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o k := fun p =>
    Manifold.Orientation.PreservesAt.comp (g := bandAnnulus e)
      (f := fun p : Circle × Icc (0 : ℝ) 1 => (p.1, (p.2 : ℝ))) (hbp _)
      (Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _)
        Manifold.Orientation.preserves_subtypeVal_Icc mdifferentiable_id
        (contMDiff_subtypeVal_Icc.mdifferentiable (n := ∞) (by simp)) p)
      (hbsm.mdifferentiableAt (by simp))
      ((contMDiff_fst.prodMk
        (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).mdifferentiableAt (n := ∞) (by simp))
  have hkinj : Injective k := fun p p' h => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
    obtain ⟨t', ht'⟩ := Circle.exp_surjective p'.1
    obtain ⟨h2, m, hm⟩ := he.injective_mod _ _ h
    refine Prod.ext ?_ (Subtype.ext (by linarith [h2]))
    rw [← Circle.exp_arg p.1, ← Circle.exp_arg p'.1]
    refine Circle.exp_eq_exp.2 ⟨-m, ?_⟩
    push_cast
    field_simp at hm ⊢
    linarith
  exact ⟨k, hkinj, hksm, hkp, fun x t => bandAnnulus_exp he x t⟩

/-- A band which preserves orientation and misses the marked points carries a Dehn twist about
its core. -/
theorem exists_isDehnTwist_of_band (o : Manifold.Orientation I S) {P : Set S} {e : ℝ × ℝ → S}
    (he : Canon.IsAnnularBand I e)
    (hpos : Canon.IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o.toOther e)
    (hP : Disjoint (range e) P) :
    ∃ φ : Mod o P, IsDehnTwist o P (range fun x : ℝ => e (x, 0)) φ := by
  obtain ⟨k, hkinj, hksm, hkp, hk⟩ := exists_annulus_of_band o he hpos
  have hsurj : ∀ p : Circle × Icc (0 : ℝ) 1, ∃ x : ℝ, p = (Circle.exp (2 * Real.pi * x), p.2) :=
    fun p => by
      obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
      exact ⟨t / (2 * Real.pi), Prod.ext (by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ht]) rfl⟩
  have hkP : Disjoint (range k) P := hP.mono_left (by
    rintro _ ⟨p, rfl⟩
    obtain ⟨x, hx⟩ := hsurj p
    exact ⟨_, (hk x p.2).symm.trans (congrArg k hx.symm)⟩)
  obtain ⟨f, hfe, hfo⟩ := AnnulusExtension.exists_twist o hkinj hksm
    (AnnulusExtension.bijective_mfderiv_of_preserves hkp) hkP
  obtain ⟨φ, hφ⟩ : ∃ φ, IsDehnTwist o P (k '' {p | (p.2 : ℝ) = 1 / 2}) φ :=
    ⟨_, k, f, (hksm.continuous.isClosedEmbedding hkinj).isEmbedding, hksm, hkp, hkP, rfl, hfe,
      hfo, rfl⟩
  refine ⟨φ, ?_⟩
  convert hφ using 1
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(Circle.exp (2 * Real.pi * x), ⟨1 / 2, by norm_num⟩), rfl, by simp [hk]⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, hx⟩ := hsurj p
    refine ⟨x, ?_⟩
    rw [hx, hk, show (p.2 : ℝ) = 1 / 2 from hp, sub_self, mul_zero]

end Surface

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

variable {o : Manifold.Orientation (𝓡 2) S} {T : Canon.ClosedOrientedManifold 2}
  (Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier)
  (hΦ : o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ)

omit [T2Space S] in
include hΦ in
/-- An orientation preserving diffeomorphism carries positive bands to positive bands. -/
theorem isOrientationPreserving_comp_band {e : ℝ × ℝ → S} (he : Canon.IsAnnularBand (𝓡 2) e)
    (hpos : Canon.IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o.toOther e) :
    Canon.IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation T.orientation
      (Φ ∘ e) := by
  have h := (o.preserves_toOther_iff (Manifold.Orientation.ofOther T.orientation) Φ).2 hΦ
  rw [Manifold.Orientation.toOther_ofOther] at h
  exact h.comp hpos (Φ.mdifferentiable (by simp))
    (he.contMDiff.mdifferentiable (by simp))

/-- A Dehn twist becomes the twist class of a positive band about the image curve. -/
theorem exists_twistClass_of_isDehnTwist {c : Set S} {φ : Mod o (∅ : Set S)}
    (h : IsDehnTwist o ∅ c φ) :
    ∃ (e : ℝ × ℝ → T.carrier) (he : Canon.IsAnnularBand (𝓡 2) e),
      Canon.IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation T.orientation e ∧
      range (fun x : ℝ => e (x, 0)) = Φ '' c ∧
      modEquivOtherOfDiffeomorph Φ hΦ φ = Canon.Band.twistClass T.orientation he 1 := by
  obtain ⟨e, he, hpos, -, -, hcore, f, hf, rfl⟩ :=
    exists_band_of_isDehnTwist h isOpen_univ (subset_univ c)
  have he' := isAnnularBand_comp Φ he
  refine ⟨Φ ∘ e, he', isOrientationPreserving_comp_band Φ hΦ he hpos,
    by rw [← hcore, ← range_comp]; rfl, ?_⟩
  refine congrArg (Canon.MappingClassGroup.mk T.orientation ∅) (Subtype.ext (Homeomorph.ext
    fun y => ?_))
  change Φ ((f : S ≃ₜ S) (Φ.symm y)) = Canon.Band.twist (Φ ∘ e) 1 y
  rw [hf]
  exact (Canon.Band.comp_twist Φ.bijective he he' 1 (Φ.symm y)).trans
    (congrArg _ (Φ.apply_symm_apply y))

include hΦ in
/-- The twist class of a positive band is a Dehn twist about the preimage of its core. -/
theorem exists_isDehnTwist_of_twistClass {e : ℝ × ℝ → T.carrier}
    (he : Canon.IsAnnularBand (𝓡 2) e)
    (hpos : Canon.IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation T.orientation
      e) :
    ∃ φ : Mod o (∅ : Set S), IsDehnTwist o ∅ (Φ ⁻¹' range fun x : ℝ => e (x, 0)) φ := by
  have he' := isAnnularBand_comp Φ.symm he
  have hs : Canon.IsOrientationPreserving T.orientation o.toOther Φ.symm := by
    have h := ((Manifold.Orientation.ofOther T.orientation).preserves_toOther_iff o Φ.symm).2
      (preserves_diffeomorph_symm Φ hΦ)
    rwa [Manifold.Orientation.toOther_ofOther] at h
  obtain ⟨φ, hφ⟩ := exists_isDehnTwist_of_band o (P := (∅ : Set S)) he'
    (hs.comp hpos (Φ.symm.mdifferentiable (by simp)) (he.contMDiff.mdifferentiable (by simp)))
    (disjoint_empty _)
  refine ⟨φ, ?_⟩
  convert hφ using 1
  ext x
  refine ⟨fun ⟨t, ht⟩ => ⟨t, ?_⟩, fun ⟨t, ht⟩ => ⟨t, ?_⟩⟩
  · exact (congrArg Φ.symm ht).trans (Φ.symm_apply_apply x)
  · exact (Φ.apply_symm_apply _).symm.trans (congrArg Φ ht)

end Surface
