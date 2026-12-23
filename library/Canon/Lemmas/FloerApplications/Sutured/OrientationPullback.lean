/-
Coherent systems of orientations pulled back by a diffeomorphism of the target.
-/
import Canon.Lemmas.FloerApplications.Sutured.RepPushforwardOperations
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismHomology
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FrameConjugation
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace

/-!
# Orientations pulled back by a diffeomorphism

Let `Φ` carry `Tα`, `Tβ` to `Tα'`, `Tβ'` and each path in `𝒥` to one in `𝒥'`, continuously.  A
coherent system for the image gives one for the source: the sign of a framing is the sign at the
carried representative.  Rigid discs keep their signs, so the two signed complexes are isomorphic.

## Main definitions and results

* `FarFloer.Sutured.pullbackOrientation`: the system.
* `FarFloer.Sutured.hasDiskSign_pullback_iff`: discs keep their signs.
* `FarFloer.Sutured.nonempty_signedHomology_pullback`: the homologies are isomorphic.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured

open HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis SingularInstanton

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')}
  {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
  (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ') (hP : MapsTo P 𝒥 𝒥') (hPc : ContinuousOn P 𝒥)
  (hPi : ∀ J ∈ 𝒥, Intertwines Φ J (P J)) (o' : CoherentOrientation 𝒥' Tα' Tβ')

/-- **The pulled back system.** -/
def pullbackOrientation : CoherentOrientation 𝒥 Tα Tβ where
  sign x y φ J r b :=
    o'.sign (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y)
      (classImage hα hβ rfl rfl φ) (P J) (pushRep Φ r) b
  sign_eq_one_or x y φ J r b hJ hr hb :=
    o'.sign_eq_one_or (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y) _ _ _ b
      (hP hJ) (isOver_pushRep hα hβ rfl rfl hr)
      ((operator_pushRep (hPi J hJ) r).symm ▸ hb)
  sign_mul_relSign x y φ J r b b' hJ hr hb hb' := by
    rw [← operator_pushRep (hPi J hJ) r] at hb hb' ⊢
    exact o'.sign_mul_relSign (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y)
      _ _ _ b b' (hP hJ) (isOver_pushRep hα hβ rfl rfl hr) hb hb'
  sign_transport x y φ J r b b' σ hJr hJ hr hb hb' hσ := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    refine o'.sign_transport (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y)
      (classImage hα hβ rfl rfl φ) (fun τ => P (J τ)) (fun τ => pushRep Φ (r τ)) b b' σ
      (fun τ hτ => ⟨hP (hJr τ hτ).1, isOver_pushRep hα hβ rfl rfl (hJr τ hτ).2⟩)
      (hPc.comp hJ fun τ hτ => (hJr τ hτ).1)
      (isContinuousFamily_pushRep hr fun τ hτ => (hJr τ hτ).2)
      ((operator_pushRep (hPi _ (hJr 0 h0).1) _).symm ▸ hb)
      ((operator_pushRep (hPi _ (hJr 1 h1).1) _).symm ▸ hb') ?_
    obtain ⟨hlin, N, t, g, ht0, ht1, htm, hfr, hcont, hprod⟩ := hσ
    have e : ∀ τ ∈ Icc (0 : ℝ) 1,
        (pushRep Φ (r τ)).operator (P (J τ)) = (r τ).operator (J τ) :=
      fun τ hτ => operator_pushRep (hPi _ (hJr τ hτ).1) _
    have hsub : ∀ i : Fin (N + 1), ∀ τ ∈ Icc (t i.castSucc) (t i.succ), τ ∈ Icc (0 : ℝ) 1 :=
      fun i τ hτ => ⟨ht0 ▸ (htm.monotone (Fin.zero_le _)).trans hτ.1,
        hτ.2.trans (ht1 ▸ htm.monotone (Fin.le_last _))⟩
    refine ⟨fun τ hτ => by simpa only [e τ hτ] using hlin τ hτ, N, t, g, ht0, ht1, htm,
      fun i τ hτ => by simpa only [e τ (hsub i τ hτ)] using hfr i τ hτ, fun i f hf w => ?_, ?_⟩
    · obtain ⟨h2, h3⟩ := hcont i f hf w
      refine ⟨h2.congr fun τ hτ => ?_, fun q hq => (h3 q hq).congr fun τ hτ => ?_⟩ <;>
        simp only [e τ (hsub i τ hτ)]
    · rw [Finset.prod_congr rfl fun i _ => congrArg
        (fun D => relSign D (stripSections d) (stripTargets d) (stripForms d) (g i.castSucc)
          (g i.succ)) (e (t i.succ.castSucc)
            ⟨ht0 ▸ htm.monotone (Fin.zero_le _), ht1 ▸ htm.monotone (Fin.le_last _)⟩)]
      simp only [e 0 h0, e 1 h1]
      exact hprod
  sign_reframe x y φ J r q b hJ hr hq hmap hop hb := by
    have h := o'.sign_reframe (x := intersectionImage hα hβ x)
      (y := intersectionImage hα hβ y) (classImage hα hβ rfl rfl φ) (P J) (pushRep Φ r)
      (pushRep Φ q.1, q.2) b (hP hJ) (isOver_pushRep hα hβ rfl rfl hr)
      (isOver_pushRep hα hβ rfl rfl hq) (fun p hp => congrArg Φ (hmap p hp))
      (fun ξ hξ p hp => by
        rw [operator_pushRep (hPi J hJ), operator_pushRep (hPi J hJ)]
        have hcongr : ∀ p' ∈ strip, (pushRep Φ r).reframe (pushRep Φ q.1) q.2 ξ p' =
            r.reframe q.1 q.2 ξ p' := fun p' hp' => reframe_pushRep (hmap p' hp') ξ
        rw [reframe_pushRep (hmap p hp), ← hop ξ hξ p hp]
        simp only [StripRep.operator, if_pos hp]
        rw [fderivWithin_congr hcongr (hcongr p hp), hcongr p hp])
      ((operator_pushRep (hPi J hJ) r).symm ▸ hb)
    rw [transport_reframe_pushRep (Φ := Φ) hmap hb]
    exact h
  sign_glue x y z φ φ' J r r' b b' R hJ hr hr' hst hst' hseam hb hb' := by
    obtain ⟨T₀, hT₀⟩ := o'.sign_glue (x := intersectionImage hα hβ x)
      (y := intersectionImage hα hβ y) (z := intersectionImage hα hβ z)
      (classImage hα hβ rfl rfl φ) (classImage hα hβ rfl rfl φ') (P J) (pushRep Φ r)
      (pushRep Φ r') b b' R (hP hJ) (isOver_pushRep hα hβ rfl rfl hr)
      (isOver_pushRep hα hβ rfl rfl hr') (isStaticBeyond_pushRep hst)
      (isStaticBeyond_pushRep hst') (fun s hs => frame_pushRep_seam hr hr' hst hst' hseam hs)
      ((operator_pushRep (hPi J hJ) r).symm ▸ hb) ((operator_pushRep (hPi J hJ) r').symm ▸ hb')
    refine ⟨T₀, fun T hT ψ hψ => ?_⟩
    rw [pushRep_glue]
    exact hT₀ T hT _ (pushRep_glue (Φ := Φ) r r' T ▸ isOver_pushRep hα hβ rfl rfl hψ)
  sign_sphereSum x y φ φ' J r r' b n M p v Q hJ hr hr' hS hQ hb hb' :=
    o'.sign_sphereSum (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y)
      (classImage hα hβ rfl rfl φ) (classImage hα hβ rfl rfl φ') (P J) (pushRep Φ r)
      (pushRep Φ r') b n M p v Q (hP hJ) (isOver_pushRep hα hβ rfl rfl hr)
      (isOver_pushRep hα hβ rfl rfl hr') (isSphereSum_pushRep (hPi J hJ) hS) hQ
      ((operator_pushRep (hPi J hJ) r).symm ▸ hb)
      ((operator_pushRep (hPi J hJ) r').symm ▸ hb')

variable {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- A translate of a disc of a moduli space lies in it. -/
theorem mem_moduliSpace_of_isTranslate {a b : X} {ψ : WhitneyClass Tα Tβ a b}
    {u v : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ a b ψ) (h : IsTranslate u v) :
    v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ a b ψ := by
  obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq h
  exact translate_mem_moduliSpace hu τ

/-- The classes of discs and their images under composition correspond. -/
theorem unparametrizedModuli_classImage {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
    (h : Intertwines Φ J J') {a b : X} (ψ : WhitneyClass Tα Tβ a b) :
    unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J' Tα' Tβ' (Φ a) (Φ b)
        (classImage hα hβ rfl rfl ψ) =
      (fun O => compEquiv Φ '' O) '' unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ a b ψ := by
  refine unparametrizedModuli_eq_image h (fun u => ⟨fun h' => ?_,
    MaslovTransport.isWhitneyDisk_comp (Φ.toHomeomorph : C(X, X'))
      (mapsTo_iff_image_subset.2 hα.le) (mapsTo_iff_image_subset.2 hβ.le) rfl rfl⟩)
    fun u hu hu' => (classImage hα hβ rfl rfl).apply_eq_iff_eq (x := Quot.mk _ ⟨u, hu⟩) (y := ψ)
  have h2 := MaslovTransport.isWhitneyDisk_comp (Φ.symm.toHomeomorph : C(X', X))
    (mapsTo_iff_image_subset.2 (image_symm_eq hα).le)
    (mapsTo_iff_image_subset.2 (image_symm_eq hβ).le) (Φ.symm_apply_apply a)
    (Φ.symm_apply_apply b) h'
  rwa [show (Φ.symm.toHomeomorph : C(X', X)).comp (compEquiv Φ u) = u from
    (compEquiv Φ).symm_apply_apply u] at h2

/-- **Discs keep their signs.** -/
theorem hasDiskSign_pullback_iff (hJ : J ∈ 𝒥) {O : Set C(closedBall (0 : ℂ) 1, X)} {ε : ℤ} :
    (pullbackOrientation hα hβ hP hPc hPi o').HasDiskSign J φ O ε ↔
      o'.HasDiskSign (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y) (P J)
        (classImage hα hβ rfl rfl φ) (compEquiv Φ '' O) ε := by
  have hmod := unparametrizedModuli_classImage hα hβ (hPi J hJ) φ
  constructor
  · rintro ⟨-, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, ⟨v, hv, hvel, hpos⟩, hε⟩
    obtain ⟨u₀, hu₀, rfl⟩ := id hO
    have huM := mem_moduliSpace_of_isTranslate hu₀ hu
    refine ⟨hP hJ, hmod.ge (mem_image_of_mem _ hO), compEquiv Φ u, mem_image_of_mem _ hu,
      pushRep Φ r, b, Orientation.isSmoothlyOver_of_isOver (isOver_pushRep hα hβ rfl rfl hr.1),
      fun p hp => ?_, isLinearization_pushRep (hPi J hJ) huM.1 huM hr.1 hmap hlin, hm, hn,
      (operator_pushRep (hPi J hJ) r).symm ▸ hb,
      ⟨v, hv, isTranslationVelocity_pushRep (hPi J hJ) hr.1 hvel, hpos⟩, hε⟩
    show Φ (r.map p) = _
    rw [hmap p hp]
    exact (MaslovTransport.diskExtension_comp (Φ.toHomeomorph : C(X, X')) u _).symm
  · rintro ⟨-, hO', u', hu', r', b, hr', hmap, hlin, hm, hn, hb, ⟨v, hv, hvel, hpos⟩, hε⟩
    obtain ⟨u, hu, rfl⟩ := hu'
    obtain ⟨O₁, hO, hOO⟩ := hmod.le hO'
    obtain rfl := Set.image_injective.2 (compEquiv Φ).injective hOO
    obtain ⟨u₀, hu₀, rfl⟩ := id hO
    have hJac := (mem_moduliSpace_of_isTranslate hu₀ hu).1
    obtain ⟨u₀', hu₀', heq⟩ := id hO'
    have huM' := mem_moduliSpace_of_isTranslate hu₀' (heq.le (mem_image_of_mem _ hu))
    have hback : classImage (image_symm_eq hα) (image_symm_eq hβ) (Φ.symm_apply_apply x.1)
        (Φ.symm_apply_apply y.1) (classImage hα hβ rfl rfl φ) = φ := by
      induction φ using Quot.ind with
      | _ w =>
        show Quot.mk _ _ = Quot.mk _ w
        exact congrArg _ (Subtype.ext (ContinuousMap.ext fun z => Φ.symm_apply_apply (w.1 z)))
    have hover : (pushRep Φ.symm r').IsOver φ :=
      hback ▸ isOver_pushRep (image_symm_eq hα) (image_symm_eq hβ) (Φ.symm_apply_apply x.1)
        (Φ.symm_apply_apply y.1) hr'.1
    refine ⟨hJ, hO, u, hu, pushRep Φ.symm r', b, Orientation.isSmoothlyOver_of_isOver hover,
      fun p hp => ?_,
      isLinearization_pushRep (hPi J hJ).symm huM'.1 huM' hr'.1 hmap hlin, hm, hn,
      (operator_pushRep (hPi J hJ).symm r').symm ▸ hb,
      ⟨v, hv, isTranslationVelocity_pushRep (hPi J hJ).symm hr'.1 hvel, hpos⟩, ?_⟩
    · show Φ.symm (r'.map p) = _
      rw [hmap p hp, show diskExtension (compEquiv Φ u) (stripPoint p) =
        Φ (diskExtension u (stripPoint p)) from
          MaslovTransport.diskExtension_comp (Φ.toHomeomorph : C(X, X')) u _]
      exact Φ.symm_apply_apply _
    · show o'.sign _ (P J) (pushRep Φ (pushRep Φ.symm r')) b = ε
      rw [pushRep_pushRep_symm]
      exact hε

/-- **Signed counts of corresponding classes agree.** -/
theorem signedCount_pullback (hJ : J ∈ 𝒥)
    {C : WhitneyClass Tα Tβ (x : X) y → Prop}
    {C' : WhitneyClass Tα' Tβ' (Φ x) (Φ y) → Prop}
    (hC : ∀ φ, C' (classImage hα hβ rfl rfl φ) ↔ C φ) :
    o'.signedCount (P J) (intersectionImage hα hβ x) (intersectionImage hα hβ y) C' =
      (pullbackOrientation hα hβ hP hPc hPi o').signedCount J x y C := by
  classical
  unfold CoherentOrientation.signedCount
  refine (finsum_comp_equiv (classImage hα hβ rfl rfl)).symm.trans (finsum_congr fun φ => ?_)
  refine if_congr (hC φ) ?_ rfl
  refine (finsum_mem_congr (unparametrizedModuli_classImage hα hβ (hPi J hJ) φ)
    fun _ _ => rfl).trans ?_
  rw [finsum_mem_image (Set.image_injective.2 (compEquiv Φ).injective).injOn]
  refine finsum_mem_congr rfl fun O _ => ?_
  simp only [CoherentOrientation.diskSign, hasDiskSign_pullback_iff hα hβ hP hPc hPi o' hJ]

/-- Conjugate endomorphisms have isomorphic homology. -/
theorem nonempty_cyclesModBoundaries_equiv {R V W : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (L : V ≃ₗ[R] W) {δ : V →ₗ[R] V} {ε : W →ₗ[R] W}
    (h : ∀ v, ε (L v) = L (δ v)) :
    Nonempty (CyclesModBoundaries δ ≃+ CyclesModBoundaries ε) := by
  have h' : ∀ w, δ (L.symm w) = L.symm (ε w) := fun w =>
    L.injective (by rw [← h, L.apply_symm_apply, L.apply_symm_apply])
  refine ⟨(LinearEquiv.ofLinearMap (cyclesMap (L : V →ₗ[R] W) fun v => (h v).symm)
    (cyclesMap (L.symm : W →ₗ[R] V) fun w => (h' w).symm) ?_ ?_).toAddEquiv⟩ <;>
  · refine LinearMap.ext fun a => ?_
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective _ a
    simp [Submodule.mkQ_apply, cyclesMap_mk]

/-- **The signed homologies are isomorphic**, for corresponding classes and sets of generators. -/
theorem nonempty_signedHomology_pullback (hJ : J ∈ 𝒥)
    {C : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
    {C' : ∀ x y : ↥(Tα' ∩ Tβ'), WhitneyClass Tα' Tβ' (x : X') y → Prop}
    (hC : ∀ x y φ, C' (intersectionImage hα hβ x) (intersectionImage hα hβ y)
      (classImage hα hβ rfl rfl φ) ↔ C x y φ) (G : Set ↥(Tα ∩ Tβ)) :
    Nonempty ((pullbackOrientation hα hβ hP hPc hPi o').signedHomology J C G ≃+
      o'.signedHomology (P J) C' (intersectionImage hα hβ '' G)) := by
  set e := Equiv.Set.image (intersectionImage hα hβ) G (intersectionImage hα hβ).injective
  exact nonempty_cyclesModBoundaries_equiv
    (Finsupp.domLCongr (R := ℤ) (M := ℤ) e)
    (ComplexTransport.linearCombination_domLCongr e fun a b =>
      signedCount_pullback hα hβ hP hPc hPi o' hJ (hC a b))

end FarFloer.Sutured
