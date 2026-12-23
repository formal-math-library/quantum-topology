/-
Existence of a representation that uniformises two complex structures.
-/
import Canon.Hyperbolic.SimultaneousUniformisation.Proofs.Solutions
import Canon.Hyperbolic.SimultaneousUniformisation.Proofs.Uniformised
import Canon.Lemmas.Kleinian.Deformation.Invariance
import Canon.Lemmas.Kleinian.Uniformisation.DeckLifts
import Canon.Lemmas.Kleinian.Uniformisation.LimitSetCurve

/-!
# Existence in simultaneous uniformisation

Let `q` be a covering of a closed surface by the upper half-plane, holomorphic for `X`, with
Möbius deck transformations, and `Y` positive along its mirror.  The solution `h` of the glued
coefficient conjugates the deck group to a representation in `PSL(2, ℂ)`.  Its limit set is the
image of the completed real line, and the images of the two half-planes cover the surface,
holomorphically for `X` and for `Y`.

## Main results

* `Kleinian.Uniformisation.isUniformisingCovering_image`: the covering by one disc.
* `Kleinian.Uniformisation.exists_uniformises`: existence.
-/

open Set Filter Topology Hyperbolic Complex MeasureTheory
open UpperHalfPlane (ofComplex ofComplex_apply ofComplex_apply_of_im_pos)
open scoped Manifold ContDiff MatrixGroups ComplexConjugate unitInterval UpperHalfPlane

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

namespace Kleinian.Uniformisation

/-! ### The halves of the sphere -/

/-- The upper half of the sphere is a disc. -/
theorem nonempty_upperSphere_homeomorph_ball :
    Nonempty (upperSphere ≃ₜ Metric.ball (0 : ℂ) 1) :=
  ⟨((sphereMoebius cayley).image upperSphere).trans ((Homeomorph.setCongr image_cayley_upper).trans
    (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (Metric.ball 0 1)).symm)⟩

/-- The lower half of the sphere is the reflection of the upper one. -/
theorem conjSphere_image_upperSphere : conjSphere '' upperSphere = lowerSphere :=
  Subset.antisymm mapsTo_conjSphere_upper.image_subset fun p hp =>
    ⟨conjSphere p, mapsTo_conjSphere_lower hp, conjSphere_conjSphere p⟩

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {s₀ : S}
  {X Y : Surface.ComplexStructure ℂ S}

/-! ### The covering by one disc -/

/-- **The covering by one disc.**  A covering `Q` by an open set `U` off the line, moved by a
homeomorphism `h` of the plane with the dilatation of `X` along `Q`, is a uniformising covering for
a representation into which `h` conjugates the deck transformations of `Q`. -/
theorem isUniformisingCovering_image {ρ : FundamentalGroup S s₀ →* PSL(2, ℂ)} {Q : ℂ → S}
    {U : Set ℂ} (hU : IsOpen U) (hQ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q U)
    (hQb : ∀ z ∈ U, Function.Bijective (planeDeriv Q z))
    (hpos : ∀ z ∈ U, 0 < (pullTensor X Q z 1).im) (hQc : IsCoveringMap (U.domRestrict Q))
    (hQs : SurjOn Q U univ) {h : ℂ ≃ₜ ℂ} (hs : ContDiffOn ℝ ∞ h U)
    (hd : IsDilatationOn (fun z => tensorDilatation (pullTensor X Q z)) h U)
    {A : FundamentalGroup S s₀ → SL(2, ℂ)}
    (hρ : ∀ γ (g : SL(2, ℂ)), (g : PSL(2, ℂ)) = ρ γ → ∀ x,
      h.onePointCongr (moebiusAtInfinity (A γ) x) = moebiusAtInfinity g (h.onePointCongr x))
    (hfib : ∀ y ∈ U, ∀ z ∈ U, Q y = Q z ↔
      ∃ γ, moebiusAtInfinity (A γ) (y : OnePoint ℂ) = (z : OnePoint ℂ))
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hQz : Q z₀ = s₀)
    (hmark : ∀ γ, ∃ (lp : Path s₀ s₀) (Λ : I → ℂ), Continuous Λ ∧ (∀ t, Λ t ∈ U) ∧
      (∀ t, Q (Λ t) = lp t) ∧ Λ 1 = z₀ ∧
        moebiusAtInfinity (A γ) (z₀ : OnePoint ℂ) = (Λ 0 : OnePoint ℂ) ∧
          FundamentalGroup.fromPath ⟦lp⟧ = γ)
    (hinv : ∀ g : SL(2, ℂ), (g : PSL(2, ℂ)) ∈ ρ.range → moebiusAtInfinity g ''
      (h.onePointCongr '' ((↑) '' U)) = h.onePointCongr '' ((↑) '' U)) :
    ∃ p, IsUniformisingCovering X ρ (h.onePointCongr '' ((↑) '' U)) p := by
  set H := h.onePointCongr
  set p : OnePoint ℂ → S := fun y => Option.elim (H.symm y) s₀ Q
  have hpH : ∀ z : ℂ, p (H z) = Q z := fun z => by
    show Option.elim (H.symm (H z)) s₀ Q = _
    rw [H.symm_apply_apply]; rfl
  refine ⟨p, H.isOpenMap _ (OnePoint.isOpen_image_coe.2 hU), fibre_eq_orbit_of_image_eq hinv ?_,
    ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hpH, hpH, hfib y hy z hz]
    constructor
    · rintro ⟨γ, hγ⟩
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (ρ γ)
      exact ⟨g, ⟨γ, hg.symm⟩, by rw [← hρ γ g hg, hγ]⟩
    · rintro ⟨g, ⟨γ, hγ⟩, hg⟩
      exact ⟨γ, H.injective (by rw [hρ γ g hγ.symm]; exact hg)⟩
  · set e : H '' (((↑) : ℂ → OnePoint ℂ) '' U) ≃ₜ U := (H.image _).symm.trans
      (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage U).symm
    convert hQc.comp_homeomorph e using 1
    funext a
    obtain ⟨b, rfl⟩ := e.symm.surjective a
    rw [Function.comp_apply, e.apply_symm_apply]
    exact hpH b
  · intro s hs'
    obtain ⟨z, hz, rfl⟩ := hQs hs'
    exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hz), hpH z⟩
  · intro g z hz
    obtain ⟨_, ⟨u, hu, rfl⟩, hgz⟩ := hz
    have hden : g 1 0 * z + g 1 1 ≠ 0 := fun e =>
      OnePoint.coe_ne_infty (h u) (hgz.trans (moebiusAtInfinity_coe_pole e))
    set m : ℂ → ℂ := Deformation.moebiusMap g
    have hmz : m z = h u := OnePoint.coe_injective
      ((Deformation.moebiusAtInfinity_coe_of_ne hden).symm.trans hgz.symm)
    have hm := Deformation.hasDerivAt_moebiusMap hden
    set P : ℂ → S := Q ∘ h.symm
    have hP : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P (m z) := by
      rw [hmz]
      exact (hQ.contMDiffAt (hU.mem_nhds (by rwa [h.symm_apply_apply]))).comp (h u)
        (contDiffAt_symm_of_isDilatationOn hU hd hs hu).contMDiffAt
    have hev : (fun w : ℂ => p (moebiusAtInfinity g w)) =ᶠ[𝓝 z] P ∘ m := by
      filter_upwards [(isOpen_ne.preimage (by fun_prop :
        Continuous fun w : ℂ => g 1 0 * w + g 1 1)).mem_nhds hden] with w hw
      rw [Deformation.moebiusAtInfinity_coe_of_ne hw, ← h.apply_symm_apply (Deformation.moebiusMap g w)]
      refine (hpH _).trans ?_
      simp [P, m]
    have hmd : ∀ᶠ w in 𝓝 z, g 1 0 * w + g 1 1 ≠ 0 :=
      (isOpen_ne.preimage (by fun_prop :
        Continuous fun w : ℂ => g 1 0 * w + g 1 1)).mem_nhds hden
    have hms : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ m z := by
      have h' : ContDiffAt ℂ ∞ (fun w => (g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1)) z := by
        fun_prop (disch := exact hden)
      exact (h'.restrict_scalars ℝ).contMDiffAt
    refine ⟨(hP.comp z hms).congr_of_eventuallyEq hev, fun v => ?_⟩
    have hder : ∀ v : ℂ, fderiv ℝ m z v = Deformation.moebiusDeriv g z * v := fun v => by
      rw [(HasFDerivAt.restrictScalars ℝ (hm.hasFDerivAt : HasFDerivAt (𝕜 := ℂ) m _ z)).fderiv]
      simp [mul_comm]
    have hchain : ∀ v : ℂ, planeDeriv (fun w : ℂ => p (moebiusAtInfinity g w)) z v =
        planeDeriv P (h u) (Deformation.moebiusDeriv g z * v) := fun v => by
      have h1 := mfderiv_comp_apply z (hP.mdifferentiableAt (by simp))
        (hms.mdifferentiableAt (by simp)) v
      rw [mfderiv_eq_fderiv] at h1
      unfold planeDeriv
      rw [hev.mfderiv_eq, ← hmz, ← hder]
      exact h1
    have hhol := holomorphicAt_of_lift hU hu (hQb u hu) (hpos u hu) hd
      ((hmz ▸ hP).mdifferentiableAt (by simp)) (fun w hw => by simp [P])
      (Deformation.moebiusDeriv g z * v)
    show planeDeriv _ z (Complex.I * v) = structureAt X (p (moebiusAtInfinity g z)) (planeDeriv _ z v)
    rw [hchain, hchain, ← hgz, hpH, mul_left_comm]
    exact hhol
  · refine ⟨H z₀, mem_image_of_mem _ (mem_image_of_mem _ hz₀), by rw [hpH, hQz],
      fun γ g hg => ?_⟩
    obtain ⟨lp, Λ, hΛ, hΛU, hΛlp, hΛ1, hΛ0, hlp⟩ := hmark γ
    exact ⟨{ toFun := fun t => H (Λ t)
             continuous_toFun := H.continuous.comp (OnePoint.continuous_coe.comp hΛ)
             source' := by rw [← hρ γ g hg, hΛ0]
             target' := by rw [hΛ1] },
      lp, fun t => mem_image_of_mem _ (mem_image_of_mem _ (hΛU t)),
      fun t => (hpH _).trans (hΛlp t), hlp⟩

/-! ### Existence -/

variable {q : ℍ → S}

/-- **Existence in simultaneous uniformisation.**  A covering of the surface by the upper
half-plane which is holomorphic for `X` and has a cocompact group of Möbius deck transformations,
along whose mirror `Y` is positive, gives a representation uniformising `X` and `Y`. -/
theorem exists_uniformises (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q)
    (hqc : IsCoveringMap q) (hqs : Function.Surjective q) {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : ∀ z w, q z = q w ↔ ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z = w)
    {K : Set ℍ} (hK : IsCompact K)
    (hcov : ∀ z : ℍ, ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z ∈ K)
    (hX : ∀ w : ℂ, 0 < w.im → ∀ v, pullTensor X (planeMap q) w v = Complex.I * v)
    (hY : ∀ w : ℂ, w.im < 0 → 0 < (pullTensor Y (mirrorMap q) w 1).im) (s₀ : S) :
    ∃ ρ : FundamentalGroup S s₀ →* PSL(2, ℂ), UniformisesPair X Y ρ := by
  have hdeck : ∀ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ → ∀ u, q (M • u) = q u := fun M hM u =>
    ((hΓ u (M • u)).2 ⟨M, hM, rfl⟩).symm
  -- the coefficient and its solution
  set μ := gluedCoefficient Y q
  have hμs : ContDiffOn ℝ ∞ μ offLine := contDiffOn_gluedCoefficient hq hY
  obtain ⟨k, hk0, hk1, hk⟩ := exists_norm_gluedCoefficient_le (Y := Y) hq hY hK fun u =>
    let ⟨M, hM, hMu⟩ := hcov u; ⟨M, hdeck M hM, hMu⟩
  obtain ⟨h, h0, h1, hs, hd⟩ := exists_lineSolution hk1 hμs hk
  set H := h.onePointCongr
  -- the deck group of the covering
  obtain ⟨z₀, hz₀⟩ := hqs s₀
  have : SimplyConnectedSpace ℍ := by
    have := (convex_halfSpace_im_gt 0).contractibleSpace ⟨Complex.I, by simp⟩
    have := upperHomeomorph.symm.contractibleSpace
    exact SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace ℍ := ChartedSpace.locallyPathConnectedSpace ℂ ℍ
  obtain ⟨δ, -, hδq, hδfree, hδtrans, -, hδmon⟩ := hqc.exists_deckAction ⟨z₀, hz₀⟩
  have hα' : ∀ γ, ∃ M : SL(2, ℝ), (∀ u, δ γ u = M • u) ∧ ∀ u, q (M • u) = q u := fun γ => by
    obtain ⟨M, hM, hMz⟩ := (hΓ z₀ (δ γ z₀)).1 (hδq γ z₀).symm
    refine ⟨M, fun u => congrFun (hqc.eq_of_comp_eq (δ γ).continuous (continuous_const_smul M)
      (funext fun v => ?_) z₀ hMz.symm) u, hdeck M hM⟩
    simp only [Function.comp_apply, hδq, hdeck M hM]
  choose α hαδ hαq using hα'
  set A : FundamentalGroup S s₀ → SL(2, ℂ) := fun γ => complexMatrix (α γ)
  have hAu : ∀ γ (u : ℍ), moebiusAtInfinity (A γ) ((u : ℂ) : OnePoint ℂ) =
      (((δ γ u : ℍ) : ℂ) : OnePoint ℂ) := fun γ u => by
    rw [hαδ]; exact moebiusAtInfinity_complexMatrix (α γ) u
  have hAmul : ∀ a b x, moebiusAtInfinity (A (a * b)) x =
      moebiusAtInfinity (A a) (moebiusAtInfinity (A b) x) := fun a b x => by
    rw [← moebiusAtInfinity_mul, ← map_mul]
    refine moebiusAtInfinity_complexMatrix_congr (fun u => ?_) x
    rw [mul_smul, ← hαδ, ← hαδ, ← hαδ, map_mul]
    rfl
  -- the representation
  have hμm : AEStronglyMeasurable μ volume := by
    have h := hμs.continuousOn.aestronglyMeasurable isOpen_offLine.measurableSet (μ := volume)
    rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_offLine] at h
  have hM' : ∀ γ, ∃ M : SL(2, ℂ), ∀ x, H (moebiusAtInfinity (A γ) x) =
      moebiusAtInfinity M (H x) := fun γ => by
    refine Deformation.exists_moebius_conj_of_invariant hk0 hk1 hμm (ae_of_all _ hk) (A γ) ?_ h0 h1
      (hasWeakWirtinger_of_isDilatationOn h.continuous h.injective hd hk1 fun z _ => hk z)
      (ae_mem_offLine.mono fun z hz => hd.equation z hz)
    filter_upwards [ae_mem_offLine] with z hz
    have hmap : Deformation.moebiusMap (A γ) = deckMap (α γ) := by
      funext w
      simp [A, Deformation.moebiusMap, deckMap, UpperHalfPlane.num, UpperHalfPlane.denom,
        complexMatrix]
    obtain ⟨hd', hd0⟩ := hasDerivAt_deckMap (α γ) (show z.im ≠ 0 from hz)
    have hden : (A γ) 1 0 * z + (A γ) 1 1 ≠ 0 := by
      simpa [A, complexMatrix, UpperHalfPlane.denom] using
        UpperHalfPlane.denom_ne_zero_of_im (α γ : GL (Fin 2) ℝ) (show z.im ≠ 0 from hz)
    have hder : Deformation.moebiusDeriv (A γ) z = deriv (deckMap (α γ)) z := by
      rw [← (Deformation.hasDerivAt_moebiusMap hden).deriv, hmap]
    rw [Deformation.beltramiPullback, hmap, hder, mul_div_assoc',
      gluedCoefficient_deck hq (hαq γ) hz, mul_div_cancel_right₀]
    rw [hd'.deriv]; exact hd0
  choose M hM using hM'
  let ρ : FundamentalGroup S s₀ →* PSL(2, ℂ) :=
    MonoidHom.mk' (fun γ => (M γ : PSL(2, ℂ))) fun a b => by
      rw [← QuotientGroup.mk_mul]
      refine mk_eq_mk_of_moebiusAtInfinity_eq fun p => ?_
      obtain ⟨x, rfl⟩ := H.surjective p
      rw [moebiusAtInfinity_mul, ← hM, ← hM, ← hM, hAmul]
  have hρ : ∀ γ (g : SL(2, ℂ)), (g : PSL(2, ℂ)) = ρ γ → ∀ x,
      H (moebiusAtInfinity (A γ) x) = moebiusAtInfinity g (H x) := fun γ g hg x => by
    rw [hM, moebiusAtInfinity_eq_of_coe_eq (show (g : PSL(2, ℂ)) = M γ from hg)]
  -- injectivity and discreteness
  have hfix : ∀ γ (g : SL(2, ℂ)), (g : PSL(2, ℂ)) = ρ γ → ∀ u : ℍ,
      moebiusAtInfinity g (H (u : ℂ)) = H (((δ γ u : ℍ) : ℂ) : OnePoint ℂ) := fun γ g hg u => by
    rw [← hρ γ g hg, hAu]
  have hinj : Function.Injective ρ := (injective_iff_map_eq_one ρ).2 fun γ hγ => by
    refine hδfree γ z₀ (UpperHalfPlane.ext (OnePoint.coe_injective (H.injective ?_)))
    rw [← hfix γ 1 ((QuotientGroup.mk_one _).trans hγ.symm), moebiusAtInfinity_one]
  have hdisc : DiscreteTopology ρ.range := by
    obtain ⟨e, hze, hqe⟩ := hqc.isLocalHomeomorph z₀
    refine discreteTopology_of_isOpen_singleton_one (isOpen_induced_iff.2
      ⟨(QuotientGroup.mk : SL(2, ℂ) → _) '' {g | moebiusAtInfinity g (H (z₀ : ℂ)) ∈
        H '' (((↑) : ℂ → OnePoint ℂ) '' (UpperHalfPlane.coe '' e.source))}, ?_, ?_⟩)
    · exact QuotientGroup.isOpenMap_coe _ ((H.isOpenMap _ (OnePoint.isOpen_image_coe.2
        (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ e.open_source))).preimage
          (OnePoint.continuous_sl_smul_left _))
    · ext ⟨y, γ, rfl⟩
      simp only [mem_preimage, mem_image, mem_singleton_iff, Subtype.ext_iff, OneMemClass.coe_one]
      constructor
      · rintro ⟨g, hg, he⟩
        obtain ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hH⟩ := hg
        rw [hfix γ g he] at hH
        have hu' : u = δ γ z₀ := UpperHalfPlane.ext (OnePoint.coe_injective (H.injective hH))
        have heq : e u = e z₀ := by rw [← hqe, hu', hδq]
        have huz : u = z₀ := e.injOn hu hze heq
        rw [hδfree γ z₀ (hu'.symm.trans huz), map_one]
      · intro he
        refine ⟨1, ?_, (QuotientGroup.mk_one _).trans he.symm⟩
        exact ⟨_, ⟨_, ⟨z₀, hze, rfl⟩, rfl⟩, (moebiusAtInfinity_one _).symm⟩
  -- the two discs
  set D : Fin 2 → Set (OnePoint ℂ) := ![H '' upperSphere, H '' lowerSphere]
  have hinvD : ∀ i (g : SL(2, ℂ)), (g : PSL(2, ℂ)) ∈ ρ.range →
      moebiusAtInfinity g '' D i = D i := by
    rintro i g ⟨γ, hγ⟩
    have key : ∀ V, moebiusAtInfinity (A γ) '' V = V →
        moebiusAtInfinity g '' (H '' V) = H '' V := fun V hV => by
      conv_rhs => rw [← hV]
      rw [image_image, image_image]
      exact image_congr fun x _ => (hρ γ g hγ.symm x).symm
    fin_cases i
    · exact key _ (image_complexMatrix_half (α γ)).1
    · exact key _ (image_complexMatrix_half (α γ)).2
  -- the limit set
  obtain ⟨hlim, hlimc⟩ : pslLimitSet ρ.range = H '' realCircle ∧
      (pslLimitSet ρ.range)ᶜ = D 0 ∪ D 1 := by
    have hinv : ∀ i, ∀ g : SL(2, ℂ), (g : PSL(2, ℂ)) ∈ ρ.range → ∀ x,
        moebiusAtInfinity g x ∈ D i ↔ x ∈ D i := fun i g hg x => by
      conv_lhs => rw [← hinvD i g hg]
      exact (moebiusHomeomorph g).injective.mem_set_image
    exact pslLimitSet_eq_image_realCircle hdisc H (hinv 0) (hinv 1)
      (K := H '' (((↑) : ℂ → OnePoint ℂ) '' (UpperHalfPlane.coe '' K)))
      (((hK.image UpperHalfPlane.continuous_coe).image OnePoint.continuous_coe).image H.continuous)
      (image_mono (image_mono (image_subset_iff.2 fun u _ => u.im_pos)))
      (by
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        obtain ⟨N, hN, hNK⟩ := hcov ⟨z, hz⟩
        obtain ⟨γ, hγ⟩ := hδtrans (N • ⟨z, hz⟩) ⟨z, hz⟩ (hdeck N hN _)
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (ρ γ)
        exact ⟨g, ⟨γ, hg.symm⟩, _, mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ hNK)),
          by rw [hfix γ g hg, hγ]⟩)
  -- the fibres and the marking
  have hfib : ∀ y : ℂ, 0 < y.im → ∀ z : ℂ, 0 < z.im → (planeMap q y = planeMap q z ↔
      ∃ γ, moebiusAtInfinity (A γ) (y : OnePoint ℂ) = (z : OnePoint ℂ)) := fun y hy z hz => by
    rw [planeMap, planeMap, ofComplex_apply_of_im_pos hy, ofComplex_apply_of_im_pos hz]
    constructor
    · intro he
      obtain ⟨γ, hγ⟩ := hδtrans _ _ he
      exact ⟨γ, by rw [hAu γ ⟨y, hy⟩, hγ]⟩
    · rintro ⟨γ, hγ⟩
      rw [hAu γ ⟨y, hy⟩] at hγ
      have hz' : δ γ ⟨y, hy⟩ = ⟨z, hz⟩ := UpperHalfPlane.ext (OnePoint.coe_injective hγ)
      rw [← hz', hδq]
  have hmark : ∀ γ, ∃ (lp : Path s₀ s₀) (Λ : I → ℍ), Continuous Λ ∧ (∀ t, q (Λ t) = lp t) ∧
      Λ 1 = z₀ ∧ moebiusAtInfinity (A γ) ((z₀ : ℂ) : OnePoint ℂ) = ((Λ 0 : ℂ) : OnePoint ℂ) ∧
        FundamentalGroup.fromPath ⟦lp⟧ = γ := by
    intro γ
    obtain ⟨lp, hlp⟩ := Quotient.exists_rep (FundamentalGroup.toPath γ)
    obtain rfl : FundamentalGroup.fromPath ⟦lp⟧ = γ := by rw [hlp]
    set Λ : I → ℍ := fun t =>
      hqc.liftPath lp.symm.toContinuousMap z₀ (by simpa using hz₀.symm) (unitInterval.symm t)
    have hΛc : Continuous Λ := (ContinuousMap.continuous _).comp unitInterval.continuous_symm
    have hΛ : ∀ t, q (Λ t) = lp t := fun t =>
      (congrFun (hqc.liftPath_lifts _ _ _) _).trans (by simp)
    have hΛ1 : Λ 1 = z₀ := by simp [Λ, hqc.liftPath_zero]
    refine ⟨lp, Λ, hΛc, hΛ, hΛ1, ?_, rfl⟩
    rw [hAu, hδmon]
    congr 2
    have h := hqc.monodromy_mk_eq_of_lift lp.symm ⟨z₀, hz₀⟩ (Γ := Λ ∘ unitInterval.symm)
      (hΛc.comp unitInterval.continuous_symm) (fun t => by simp [hΛ]) (by simpa using hΛ1)
    refine Eq.trans ?_ (h.trans (by simp))
    rfl
  -- the two coverings
  obtain ⟨hc, hc'⟩ := isCoveringMap_planeMap hqc
  obtain ⟨hQ, hQb⟩ := planeMap_facts hq
  obtain ⟨hQ', hQb'⟩ := mirrorMap_facts hq
  obtain ⟨p, hp⟩ := isUniformisingCovering_image (X := X) (ρ := ρ) (U := {z : ℂ | 0 < z.im})
    (isOpen_lt continuous_const continuous_im) hQ hQb (fun z hz => by simp [hX z hz]) hc
    (fun s _ => by obtain ⟨u, rfl⟩ := hqs s; exact ⟨u, u.im_pos, by simp [planeMap]⟩)
    (hs.mono fun z (hz : 0 < z.im) => hz.ne')
    ((hd.mono fun z (hz : 0 < z.im) => hz.ne').congr fun z (hz : 0 < z.im) => by
      simp only [μ, gluedCoefficient_of_nonneg hz.le,
        tensorDilatation_eq_zero_of_eq_I_mul (hX z hz)])
    hρ hfib (z₀ := z₀) z₀.im_pos (by simp [planeMap, hz₀]) (fun γ => by
      obtain ⟨lp, Λ, hΛc, hΛ, hΛ1, hΛ0, hlp⟩ := hmark γ
      exact ⟨lp, fun t => Λ t, UpperHalfPlane.continuous_coe.comp hΛc, fun t => (Λ t).im_pos,
        fun t => by simp [planeMap, hΛ], congrArg _ hΛ1, hΛ0, hlp⟩) (hinvD 0)
  have hconj : ∀ γ (y z : ℂ), moebiusAtInfinity (A γ) ((conj y : ℂ) : OnePoint ℂ) = ((conj z : ℂ) : OnePoint ℂ) ↔
      moebiusAtInfinity (A γ) (y : OnePoint ℂ) = (z : OnePoint ℂ) := fun γ y z => by
    rw [← conjSphere_coe, ← conjSphere_coe, ← conjSphere_moebiusAtInfinity (conj_complexMatrix _),
      conjSphere.injective.eq_iff]
  obtain ⟨p', hp'⟩ := isUniformisingCovering_image (X := Y) (ρ := ρ) (U := {z : ℂ | z.im < 0})
    (isOpen_lt continuous_im continuous_const) hQ' hQb' hY hc'
    (fun s _ => by
      obtain ⟨u, rfl⟩ := hqs s
      exact ⟨conj (u : ℂ), by simpa using u.im_pos, by simp [mirrorMap, planeMap]⟩)
    (hs.mono fun z (hz : z.im < 0) => hz.ne)
    ((hd.mono fun z (hz : z.im < 0) => hz.ne).congr fun _ hz => gluedCoefficient_of_neg hz)
    hρ (fun y hy z hz => (hfib _ (by simpa using hy) _ (by simpa using hz)).trans
      (exists_congr fun γ => hconj γ y z))
    (z₀ := conj (z₀ : ℂ)) (by simpa using z₀.im_pos) (by simp [mirrorMap, planeMap, hz₀])
    (fun γ => by
      obtain ⟨lp, Λ, hΛc, hΛ, hΛ1, hΛ0, hlp⟩ := hmark γ
      exact ⟨lp, fun t => conj (Λ t : ℂ),
        Complex.continuous_conj.comp (UpperHalfPlane.continuous_coe.comp hΛc),
        fun t => by simpa using (Λ t).im_pos, fun t => by simp [mirrorMap, planeMap, hΛ],
        by simp [hΛ1], (hconj γ _ _).2 hΛ0, hlp⟩) (hinvD 1)
  refine ⟨ρ, hinj, hdisc, hlim ▸ isSimpleClosedCurve_image_realCircle H, D, ?_, hlimc.symm,
    fun i => ⟨?_, ?_⟩⟩
  · exact (disjoint_image_iff H.injective).2 disjoint_upperSphere_lowerSphere
  · obtain ⟨φ⟩ := nonempty_upperSphere_homeomorph_ball
    fin_cases i
    · exact ⟨(H.image _).symm.trans φ⟩
    · exact ⟨(H.image _).symm.trans ((Homeomorph.setCongr conjSphere_image_upperSphere.symm).trans
        ((conjSphere.image _).symm.trans φ))⟩
  · fin_cases i
    exacts [⟨p, hp⟩, ⟨p', hp'⟩]

end Kleinian.Uniformisation

end
