/-
Tubes about a framed link with its framing as longitudes.
-/
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreTube
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.StraightCores

/-!
# The tubes of a framed link

A framed link in an oriented 3-manifold is, up to a positive scaling of its framing, the link of
the straight cores of disjoint oriented tubes: surgery may be done along every framed link, and
threading along its cores is threading along the link.

## Main results

* `Canon.FramedLink.exists_isFramedLinkTubes_band`
* `Canon.FramedLink.exists_isFramedLinkTubes`
-/

noncomputable section

open Set Function Module
open Canon.SolidTorus (toPlane tubeFactor)
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

/-- A link with the components of another and their framings multiplied by one positive number
has the same threaded skeins. -/
theorem threadEach_eq_of_band_eq_smul {R : Type*} [CommRing R] {A : Rˣ}
    {K C : FramedLink (𝓡 3) M} (e : Fin K.numComponents ≃ Fin C.numComponents) {c : ℝ} (hc : 0 < c)
    (h : ∀ j t, C.band (e j) t = ⟨(K.band j t).proj, c • (K.band j t).2⟩)
    (P : Fin K.numComponents → Polynomial R) :
    SkeinModule.threadEach o A C (P ∘ e.symm) = SkeinModule.threadEach o A K P := by
  set χ := Real.smoothTransition
  have hρ : ∀ s, 0 < 1 - χ s + χ s * c := fun s => by
    rcases (Real.smoothTransition.le_one s).eq_or_lt with h | h
    · rw [show χ s = 1 from h]; linarith
    · nlinarith [Real.smoothTransition.nonneg s, sub_pos.2 h,
        mul_nonneg (Real.smoothTransition.nonneg s) hc.le]
  let Φ : Fin K.numComponents → ℝ × ℝ → TangentBundle (𝓡 3) M := fun j p =>
    ⟨(K.band j p.2).proj, (1 - χ p.1 + χ p.1 * c) • (K.band j p.2).2⟩
  have hΦ : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (Φ j) := fun j =>
    Skein.contMDiff_smul_field (F := fun p : ℝ × ℝ => K.band j p.2)
      ((K.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff)
      (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst))).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const))
  have hb : ∀ s, IsFramedLinkBand fun j t => Φ j (s, t) := fun s => by
    refine ⟨fun j => (hΦ j).comp (f := fun t => (s, t))
        (contDiff_const.prodMk contDiff_id).contMDiff,
      fun j t => ?_, fun i j u t hut => K.isFramedLinkBand.injective i j u t hut, fun j t => ?_⟩
    · exact congrArg (fun b : TangentBundle (𝓡 3) M =>
        (⟨b.proj, (1 - χ s + χ s * c) • b.2⟩ : TangentBundle (𝓡 3) M))
        (K.isFramedLinkBand.periodic j t)
    · have hi := K.isFramedLinkBand.independent j t
      rw [LinearIndependent.pair_iff] at hi ⊢
      intro u v huv
      obtain ⟨h1, h2⟩ := hi u (v * (1 - χ s + χ s * c)) (by rw [← huv, mul_smul])
      exact ⟨h1, (mul_eq_zero.1 h2).resolve_right (hρ s).ne'⟩
  refine ((SkeinModule.threadEach_eq_of_family e (fun _ => false) hΦ hb (fun j t => ?_)
    (fun j t => ?_) (P ∘ e.symm)).symm).trans ?_
  · simp [Φ, χ, Real.smoothTransition.zero]
  · simp [Φ, χ, Real.smoothTransition.one, h j t]
  · simp [Function.comp_assoc]

/-- Every framed link has disjoint oriented tubes whose straight cores are its components, with
the framing multiplied by one positive number. -/
theorem exists_isFramedLinkTubes_band (o : ManifoldOrientation (𝓡 3) M) (K : FramedLink (𝓡 3) M) :
    ∃ (θ : Fin K.numComponents → Circle × ℂ → M) (c : ℝ), 0 < c ∧ IsFramedLinkTubes o θ ∧
      ∀ j t, tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j ∘ Link.tubeCover)
          ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ =
        ⟨(K.band j t).proj, c • (K.band j t).2⟩ := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨ψ, hψ, hper, hmid, hdir, ε, hε, himm, hinj⟩ := Skein.exists_tubes hE o K
  set δ := ε / 2 with hδε
  have hδ : 0 < δ := half_pos hε
  let l : ℝ × ℂ → ℝ × (Fin 2 → ℝ) := fun v => (v.1, δ • toPlane (tubeFactor v.2))
  have hl : ContDiff ℝ ∞ l := contDiff_fst.prodMk
    ((toPlane.contDiff.comp (SolidTorus.contDiff_tubeFactor.comp contDiff_snd)).const_smul δ)
  have hln : ∀ v, ‖(l v).2‖ ≤ ε := fun v => by
    show ‖δ • toPlane (tubeFactor v.2)‖ ≤ ε
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    nlinarith [SolidTorus.norm_toPlane_le (tubeFactor v.2),
      SolidTorus.norm_tubeFactor_lt_one v.2, norm_nonneg (toPlane (tubeFactor v.2))]
  have hli : ∀ a b : ℂ, δ • toPlane (tubeFactor a) = δ • toPlane (tubeFactor b) → a = b :=
    fun a b e => SolidTorus.tubeFactor_injective (SolidTorus.toPlane_injective
      (smul_right_injective _ hδ.ne' e))
  have hdl : ∀ v, HasFDerivAt l ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((δ • toPlane).comp ((fderiv ℝ tubeFactor v.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) v :=
    fun v => hasFDerivAt_fst.prodMk ((δ • toPlane).hasFDerivAt.comp v
      ((SolidTorus.contDiff_tubeFactor.differentiable (by simp) v.2).hasFDerivAt.comp v
        hasFDerivAt_snd))
  have hT : ∀ c : Fin K.numComponents, ∃ θ : Circle × ℂ → M,
      IsOrientedTube o (coreCircle θ) θ ∧ (∀ q, ∃ v, θ q = ψ c (l v)) ∧
        ∀ t, tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ ∘ Link.tubeCover) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ =
          ⟨(K.band c t).proj, (δ * (√2)⁻¹) • (K.band c t).2⟩ := by
    intro c
    let P : ℝ × ℂ → M := ψ c ∘ l
    have hP : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ P := (hψ c).comp hl.contMDiff
    have hPper : ∀ t z, P (t + 1, z) = P (t, z) := fun t z => hper c t _
    have hPd : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P v =
        (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) (ψ c) (l v)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            ((δ • toPlane).comp
              ((fderiv ℝ tubeFactor v.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) := fun v =>
      (((hψ c).mdifferentiableAt (by simp)).hasMFDerivAt.comp v (hdl v).hasMFDerivAt).mfderiv
    have hPb : ∀ v, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P v) := fun v => by
      rw [hPd]
      let D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) (ψ c) (l v)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((δ • toPlane).comp
            ((fderiv ℝ tubeFactor v.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))))
      have hf : Injective (fderiv ℝ tubeFactor v.2) := by
        intro a b e
        have hu := (LinearMap.isUnit_iff_isUnit_det _).2
          (SolidTorus.det_fderiv_tubeFactor_pos v.2).ne'.isUnit
        exact ((Module.End.isUnit_iff _).1 hu).1 e
      have hD : Injective D := (himm c v.1 _ (hln v)).2.comp fun a b e =>
        Prod.ext (congrArg Prod.fst e :) (hf (SolidTorus.toPlane_injective
          (smul_right_injective _ hδ.ne' (congrArg Prod.snd e :))))
      exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
        (by simp [Complex.finrank_real_complex])).1 hD⟩
    have hPi : ∀ v v' : ℝ × ℂ, P v = P v' → v.2 = v'.2 ∧ ∃ k : ℤ, v'.1 = v.1 + k :=
      fun v v' e => by
        obtain ⟨-, h2, h3⟩ := hinj c c _ _ _ _ (hln v) (hln v') e
        exact ⟨hli _ _ h2, h3⟩
    have hPl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ P := fun v => by
      refine isLocalDiffeomorphAt_of_injOn
        ((isOpen_Ioo (a := v.1 - 1 / 2) (b := v.1 + 1 / 2)).prod isOpen_univ) hP.contMDiffOn
        (fun a ha a' ha' e => ?_) (fun a _ => hPb a)
        ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
      obtain ⟨h2, k, hk⟩ := hPi a a' e
      have hk0 : k = 0 := by
        have h1 : -1 < (k : ℝ) ∧ (k : ℝ) < 1 := by
          constructor <;> linarith [ha.1.1, ha.1.2, ha'.1.1, ha'.1.2]
        have h1' : -1 < k ∧ k < 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
        omega
      exact Prod.ext (by simp [hk, hk0]) h2
    let T : Circle × ℂ → M := Link.onSolidTorus P
    have hTP : T ∘ Link.tubeCover = P := funext (Link.onSolidTorus_tubeCover hPper)
    have hTl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T := fun v => by
      obtain ⟨v, rfl⟩ := Link.surjective_tubeCover v
      exact (CircleSurgery.isLocalDiffeomorph_tubeCover v).of_comp_right (hTP ▸ hPl v)
    have hTv : ∀ q, ∃ v, T q = ψ c (l v) := fun q => by
      obtain ⟨v, rfl⟩ := Link.surjective_tubeCover q
      exact ⟨v, congrFun hTP v⟩
    have hTi : Injective T := fun v v' e => by
      obtain ⟨v, rfl⟩ := Link.surjective_tubeCover v
      obtain ⟨v', rfl⟩ := Link.surjective_tubeCover v'
      rw [show T (Link.tubeCover v) = P v from congrFun hTP v,
        show T (Link.tubeCover v') = P v' from congrFun hTP v'] at e
      obtain ⟨h2, k, hk⟩ := hPi v v' e
      refine Prod.ext (Circle.exp_eq_exp.2 ⟨-k, ?_⟩) h2
      rw [hk]; push_cast; ring
    have h0 : fderiv ℝ tubeFactor (0 : ℂ) = (√2)⁻¹ • ContinuousLinearMap.id ℝ ℂ := by
      have h1 : DifferentiableAt ℝ (fun z : ℂ => (√(‖z‖ ^ 2 + 2))⁻¹) 0 :=
        (((contDiff_norm_sq ℝ (E := ℂ) (n := ∞)).add contDiff_const).sqrt
          fun z => by positivity).inv (fun z => by positivity) |>.differentiable (by simp) 0
      exact ((h1.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv (by simp)).fderiv
    have hl0 : ∀ t, l (t, 0) = (t, 0) := fun t => by simp [l, tubeFactor]
    -- the straight core of `T`
    have hband : ∀ t, tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ =
        ⟨(K.band c t).proj, (δ * (√2)⁻¹) • (K.band c t).2⟩ := fun t => by
      refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
      · show ψ c (l (t, 0)) = _
        rw [hl0]
        exact hmid c t
      · show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P (t, 0) ((0 : ℝ), (1 : ℂ)) = _
        rw [hPd, hl0, h0]
        have hs : differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) (ψ c) (t, 0) ((0 : ℝ), ![1, 0]) =
            ((K.band c t).2 : EuclideanSpace ℝ (Fin 3)) := by
          have h := Skein.differential_member_middle (G := fun z : (ℝ × ℝ) × (Fin 2 → ℝ) =>
            ψ c (z.1.2, z.2))
            ((hψ c).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contMDiff)
            0 t ((0 : ℝ), ![1, 0])
          rw [← hdir c t]
          simpa using h
        have e : ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((δ • toPlane).comp
            (((√2)⁻¹ • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))))
              ((0 : ℝ), (1 : ℂ)) = (δ * (√2)⁻¹) • ((0 : ℝ), ![(1 : ℝ), 0]) := by
          refine Prod.ext (by simp) ?_
          funext k
          fin_cases k <;> simp [SolidTorus.toPlane_apply]
          ring
        refine Eq.trans (congrArg (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) (ψ c) (t, 0)) e) ?_
        rw [map_smul, hs]
        rfl
    rcases isOrientedTube_or_discConj (o := o) (K := coreCircle T)
      (hTl.isLocalHomeomorph.isOpenEmbedding_of_injective hTi) hTl rfl with h | h
    · exact ⟨T, h, hTv, fun t => hTP.symm ▸ hband t⟩
    · have hcore : coreCircle (T ∘ discConj) = coreCircle T :=
        congrArg range (funext fun z => congrArg T (Prod.ext rfl (map_zero (starRingEnd ℂ))))
      refine ⟨T ∘ discConj, hcore.symm ▸ h, fun q => hTv _, fun t => ?_⟩
      let J : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
      have hJ : (T ∘ discConj) ∘ Link.tubeCover = P ∘ J := by
        rw [← hTP]; rfl
      rw [hJ, tangentMap_comp_at _ (hP.mdifferentiableAt (by simp))
        J.differentiableAt.mdifferentiableAt]
      refine Eq.trans (congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P) ?_) (hband t)
      refine Bundle.TotalSpace.ext (by simp [J, tangentMap]) (heq_of_eq ?_)
      show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) J (t, 0) ((0 : ℝ), (1 : ℂ)) = ((0 : ℝ), (1 : ℂ))
      rw [mfderiv_eq_fderiv, J.fderiv]
      exact Prod.ext rfl (map_one (starRingEnd ℂ))
  choose θ hθ hθv hθb using hT
  refine ⟨θ, δ * (√2)⁻¹, by positivity, ⟨hθ, fun c c' hcc' => disjoint_left.2 ?_, inferInstance⟩,
    hθb⟩
  rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
  obtain ⟨v, hv⟩ := hθv c q
  obtain ⟨v', hv'⟩ := hθv c' q'
  exact hcc' (hinj c c' _ _ _ _ (hln v) (hln v') (hv.symm.trans (hq'.symm.trans hv'))).1

/-- Every framed link has disjoint oriented tubes on whose straight cores threading is threading
along the link. -/
theorem exists_isFramedLinkTubes (o : ManifoldOrientation (𝓡 3) M) (K : FramedLink (𝓡 3) M) :
    ∃ θ : Fin K.numComponents → Circle × ℂ → M, IsFramedLinkTubes o θ ∧
      ∀ (C : FramedLink (𝓡 3) M) (e : Fin K.numComponents ≃ Fin C.numComponents),
        (∀ j t, C.band (e j) t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j ∘ Link.tubeCover)
          ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩) →
        ∀ (R : Type) [CommRing R] (A : Rˣ) (P : Fin K.numComponents → Polynomial R),
          SkeinModule.threadEach o A C (P ∘ e.symm) = SkeinModule.threadEach o A K P := by
  obtain ⟨θ, c, hc, hθ, hband⟩ := K.exists_isFramedLinkTubes_band o
  exact ⟨θ, hθ, fun C e hC R _ A P =>
    threadEach_eq_of_band_eq_smul e hc (fun j t => (hC j t).trans (hband j t)) P⟩

end Canon.FramedLink

end
