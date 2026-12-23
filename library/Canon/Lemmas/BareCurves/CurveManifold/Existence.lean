/-
The free curves are an oriented manifold.
-/
import Canon.Lemmas.BareCurves.CurveManifold.FreeCharts
import Canon.Lemmas.BareCurves.Index
import Canon.Lemmas.Manifold.SignedZeros.Glue

/-!
# The manifold of free curves

## Main result

* `BareCurves.exists_isCurveManifold`: **the free curves are an oriented manifold**.
-/

open Filter Function Manifold Metric Module Set SignedZeros SkeinCount Topology TopologicalSpace
open BorderedRiemannSurface (IsBiholomorphism)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Isomorphic maps are near the same maps. -/
theorem isCloseOff_trans {X : Type} [TopologicalSpace X] {L : Set X} {u v w : BareMap L}
    {W : Set u.carrier} {U : Set (u.carrier × X)} {ψ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier}
    (h : BareMap.IsExactOff W U ψ) {e : v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ w.carrier}
    (he : IsBiholomorphism e) (hev : w.toFun ∘ e = v.toFun) :
    BareMap.IsExactOff W U (ψ.trans e) := by
  obtain ⟨⟨O, hWO, -, hO⟩, h1, h2⟩ := h
  refine ⟨⟨O, hWO, (ψ.trans e).toHomeomorph.isOpenEmbedding.comp
    O.isOpen.isOpenEmbedding_subtypeVal, ?_⟩, fun p hp => ?_, fun q hq => ?_⟩
  · obtain ⟨O, rfl⟩ : ∃ O' : Opens v.carrier, O'.comap ⟨ψ, ψ.continuous⟩ = O :=
      ⟨O.comap ⟨ψ.symm, ψ.symm.continuous⟩, by ext p; simp⟩
    have := borderedRiemannSurface_opens O
    have := borderedRiemannSurface_opens (O.comap ⟨ψ, ψ.continuous⟩)
    exact (isHolomorphic_comp_coe he.1 O).comp_diffeomorph (e := restrictOpens ψ O)
      (isHolomorphic_of_coe hO)
  · have h3 := h1 p hp
    rwa [← hev] at h3
  · obtain ⟨p, hp, hpq⟩ := h2 (e.symm q) fun ⟨p, hp, hpq⟩ => hq ⟨p, hp, by
      rw [Diffeomorph.coe_trans, comp_apply, hpq, e.apply_symm_apply]⟩
    refine ⟨p, hp, ?_⟩
    rwa [← hev, comp_apply, e.apply_symm_apply] at hpq

/-- Jacobian determinants in coordinates. -/
private theorem det_equiv_comp {d : ℕ} {V V' P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [AddCommGroup P] [Module ℝ P] (γ : Basis (Fin d) ℝ P)
    (β : Basis (Fin d) ℝ V) (β' : Basis (Fin d) ℝ V') (T : V →ₗ[ℝ] V') :
    LinearMap.det ((γ.equiv β' (.refl _)).symm.toLinearMap ∘ₗ T ∘ₗ
      (γ.equiv β (.refl _)).toLinearMap) = (LinearMap.toMatrix β β' T).det := by
  rw [← LinearMap.det_toMatrix γ]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply, Basis.equiv]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Nontrivial P] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {w : X → F} {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {J' : P → EndoField E X} {O : Set P}

/-- **The free curves are an oriented manifold.** -/
theorem exists_isCurveManifold (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w)
    (hcl : IsSpinTest closes) (hc : IsClosed (range i)) (hO : IsOpen O)
    (hJ : ∀ e ∈ O, IsSmoothFamily J' e)
    (hσ : ∀ e ∈ O, ∃ σ : SymplecticForm 𝓘(ℝ, E) X, σ.IsLagrangianEmbedding (𝓡 3) i ∧
      σ.IsTamed (J' e)) (hΩ : ∀ e ∈ O, ∃ Ω, IsRealVolumeForm (J' e) i Ω) :
    ∃ (𝓜 : Type) (_ : TopologicalSpace 𝓜) (_ : T2Space 𝓜) (κ : 𝓜 → OpenPartialHomeomorph 𝓜 P)
      (c : 𝓜 → P) (v : 𝓜 → BareMap (range i)), IsCurveManifold i closes J' O κ c v := by
  let γ := finBasis ℝ P
  have : Nonempty (Fin (finrank ℝ P)) := Fin.pos_iff_nonempty.1 finrank_pos
  have hiso {e : P} (he : e ∈ O) {u₁ u₂ : BareMap (range i)} (h₁ : IsFreeCurve i J' e u₁)
      (h₂ : IsFreeCurve i J' e u₂) (h : range u₁.toFun = range u₂.toFun) : u₁.IsIsomorphic u₂ :=
    isIsomorphic_of_range_eq (hJ e he).isAlmostComplexStructure h₁.isHolomorphic h₂.isHolomorphic
      h₁.isClean h₂.isClean h
  have hran {u₁ u₂ : BareMap (range i)} (h : u₁.IsIsomorphic u₂) :
      range u₁.toFun = range u₂.toFun := by
    obtain ⟨e, -, he⟩ := h
    rw [← he]
    exact e.surjective.range_comp u₂.toFun
  -- the points are the images of the curves, with their parameters
  let 𝓜 := {x : P × Set X // x.1 ∈ O ∧ ∃ u, IsFreeCurve i J' x.1 u ∧ range u.toFun = x.2}
  choose u hu hux using fun x : 𝓜 => x.2.2
  choose β r y v θ h using fun x : 𝓜 => exists_isFreeChart hcl hc hJ hσ hΩ γ hO x.2.1 (hu x)
  have h0 (x) := mem_ball_self (x := (0 : Fin (finrank ℝ P) → ℝ)) (h x).isChart.pos
  -- the charts in coordinates of the parameters
  let L (x : 𝓜) := (γ.equiv (β x) (.refl _)).toContinuousLinearEquiv
  have hL (x : 𝓜) : ∃ R > 0, ∀ a ∈ ball (0 : P) R, L x a ∈ ball 0 (r x) :=
    Metric.eventually_nhds_iff_ball.1 (((L x).continuous.tendsto' 0 0 (map_zero _)).eventually
      (ball_mem_nhds 0 (h x).isChart.pos))
  choose R hR hRr using hL
  have hex (x : 𝓜) (a : P) : ∃ x' : 𝓜, a ∈ ball 0 (R x) →
      x'.1 = (x.1.1 + y x (L x a), range (v x (L x a)).toFun) := by
    by_cases ha : a ∈ ball 0 (R x)
    · obtain ⟨h1, h2⟩ := (h x).isFreeCurve _ (hRr x a ha)
      exact ⟨⟨_, h1, _, h2, rfl⟩, fun _ => rfl⟩
    · exact ⟨x, fun h => (ha h).elim⟩
  choose g hg using hex
  have hgc (x : 𝓜) {a : P} (ha : a ∈ ball 0 (R x)) : (g x a).1.1 = x.1.1 + y x (L x a) :=
    congrArg Prod.fst (hg x a ha)
  have hgu (x : 𝓜) {a : P} (ha : a ∈ ball 0 (R x)) : (v x (L x a)).IsIsomorphic (u (g x a)) := by
    obtain ⟨h1, h2⟩ := (h x).isFreeCurve _ (hRr x a ha)
    exact hiso h1 h2 (hgc x ha ▸ hu (g x a))
      ((hux (g x a)).trans (congrArg Prod.snd (hg x a ha))).symm
  have hv0 (x : 𝓜) : ((v x 0).toFun ∘ θ x 0 : (u x).carrier → X) = (u x).toFun :=
    (h x).isChart.apply_zero.2.2
  have hg0 (x) : g x 0 = x := by
    refine Subtype.ext ((hg x 0 (mem_ball_self (hR x))).trans (Prod.ext ?_ ?_))
    · rw [map_zero, (h x).isChart.apply_zero.1, add_zero]
    · rw [map_zero, ← hux x, ← hv0]
      exact ((θ x 0).surjective.range_comp (v x 0).toFun).symm
  have hgi (x) : InjOn (g x) (ball 0 (R x)) := fun a ha b hb hab => (L x).injective <|
    (h x).eq_of_isIsomorphic _ (hRr x a ha) _ (hRr x b hb)
      (add_left_cancel ((hgc x ha).symm.trans ((congrArg (fun x => x.1.1) hab).trans (hgc x hb))))
        ((hgu x ha).trans (hab ▸ (hgu x hb).symm))
  have hgg (x x' : 𝓜) (a) (ha : a ∈ ball 0 (R x)) (b) (hb : b ∈ ball 0 (R x'))
      (hab : g x a = g x' b) : ∃ φ : P → P, φ a = b ∧ ContDiffAt ℝ ∞ φ a ∧
        0 < (fderiv ℝ φ a).det ∧ ∀ᶠ z in 𝓝 a, g x' (φ z) = g x z := by
    obtain ⟨φ, h1, h2, h3, h4⟩ := (h x).exists_change hcl hc hJ hσ hΩ γ hw (h x') (hRr x a ha)
      (hRr x' b hb) (by rw [← hgc x ha, hab, hgc x' hb]) ((hgu x ha).trans (hab ▸ (hgu x' hb).symm))
    have h5 : (L x').symm (φ (L x a)) = b := by rw [h1, (L x').symm_apply_apply]
    have h6 : HasFDerivAt (fun z => (L x').symm (φ (L x z)))
        (((L x').symm : _ →L[ℝ] P).comp ((fderiv ℝ φ (L x a)).comp (L x : P →L[ℝ] _))) a :=
      (L x').symm.hasFDerivAt.comp a
        ((h2.differentiableAt (by simp)).hasFDerivAt.comp a (L x).hasFDerivAt)
    refine ⟨fun z => (L x').symm (φ (L x z)), h5,
      (L x').symm.contDiff.contDiffAt.comp a (h2.comp a (L x).contDiff.contDiffAt), ?_, ?_⟩
    · rw [h6.fderiv]
      exact h3.trans_eq (det_equiv_comp γ (β x) (β x') _).symm
    · filter_upwards [(L x).continuous.continuousAt.eventually h4, h6.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (h5.symm ▸ hb)), isOpen_ball.mem_nhds ha] with z ⟨_, h7, h8⟩ h9 h10
      refine Subtype.ext ((hg x' _ h9).trans (.trans ?_ (hg x z h10).symm))
      rw [(L x').apply_symm_apply, h7, hran h8]
  obtain ⟨τ, κ, hκ, hκg⟩ := exists_isOrientedAtlas hR hg0 hgi hgg
  have hL0 (x : 𝓜) : Tendsto (L x) (𝓝 0) (𝓝 0) := (L x).continuous.tendsto' 0 0 (map_zero _)
  have hvu (x : 𝓜) : (u x).toFun ∘ (θ x 0).symm = (v x 0).toFun := by
    rw [← hv0]
    exact funext fun p => congrArg (v x 0).toFun ((θ x 0).apply_symm_apply p)
  -- the parameters are smooth
  have hcx (x : 𝓜) : (fun x : 𝓜 => x.1.1) ∘ (κ x).symm =ᶠ[𝓝 0] fun a => x.1.1 + y x (L x a) := by
    filter_upwards [(hκg x).2.1, ball_mem_nhds 0 (hR x)] with a h1 h2
    rw [comp_apply, h1, hgc x h2]
  have hy (x : 𝓜) : ContDiffAt ℝ ∞ (y x) (L x 0) := by
    rw [map_zero]
    exact (h x).isChart.contDiffOn.contDiffAt (ball_mem_nhds 0 (h x).isChart.pos)
  have hsm (x : 𝓜) : SmoothAt κ (fun x : 𝓜 => x.1.1) x := by
    rw [SmoothAt, (hκg x).1]
    exact (contDiffAt_const.add ((hy x).comp 0 (L x).contDiff.contDiffAt)).congr_of_eventuallyEq
      (hcx x)
  -- the curves are continuous
  have htend (x : 𝓜) : ∃ A, Tendsto u (𝓝 x) (((u x).exactApproach A).map Sigma.fst) := by
    obtain ⟨A, hA⟩ := (h x).isChart.exists_forall_eventually_exists_diffeomorph (h0 x)
    refine ⟨A.map (θ x 0).symm.toEquiv.toEmbedding, fun T hT => ?_⟩
    obtain ⟨⟨W, U⟩, hWU, hT'⟩ := (hasBasis_approach (v x 0) A).mem_iff.1
      (BareMap.tendsto_exactApproach (h x).isChart.apply_zero.2.1.symm (hvu x) A (mem_map.1 hT))
    rw [(hκg x).2.2, mem_map, mem_map]
    filter_upwards [(hL0 x).eventually (hA _ ((hasBasis_approach (v x 0) A).mem_of_mem hWU) univ
      univ_mem), ball_mem_nhds 0 (hR x)] with a ⟨ψ, hψ, _⟩ ha
    obtain ⟨e, he, hev⟩ := hgu x ha
    exact hT' (a := ⟨_, ψ.trans e⟩) (isCloseOff_trans hψ he hev)
  have hT2 : T2Space 𝓜 := by
    refine .of_injective_continuous
      (f := fun x : 𝓜 => (x.1.1, image hw.contMDiff.continuous (u x))) (fun x x' hx => ?_)
      (continuous_iff_continuousAt.2 fun x => ?_)
    · have h1 : range (w ∘ (u x).toFun) = range (w ∘ (u x').toFun) :=
        congrArg (fun z : P × Closeds F => (z.2 : Set F)) hx
      rw [range_comp, range_comp, hux, hux] at h1
      exact Subtype.ext (Prod.ext (congrArg (fun z : P × Closeds F => z.1) hx)
        (hw.isEmbedding.injective.image_injective h1))
    · obtain ⟨A, hA⟩ := htend x
      have h1 : Tendsto (image hw.contMDiff.continuous) (((u x).exactApproach A).map Sigma.fst)
          (𝓝 (image hw.contMDiff.continuous (u x))) := tendsto_map'_iff.2 (tendsto_image _ (u x) A)
      exact (hκ.continuousAt (hsm x)).prodMk (h1.comp hA)
  refine ⟨𝓜, τ, hT2, κ, fun x => x.1.1, u, hκ, hsm, fun x => ⟨x.2.1, hu x⟩, fun e he u' hu' =>
    let x : 𝓜 := ⟨(e, range u'.toFun), he, u', hu', rfl⟩
    ⟨x, rfl, hiso he hu' (hu x) (hux x).symm⟩, fun x x' hxx hxu => Subtype.ext (Prod.ext hxx (by
      rw [← hux, ← hux, hran hxu])), htend, fun x U hU A => ?_, fun x s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := (h x).isFreeCurve 0 (h0 x)
    obtain ⟨σ, hi, hσ⟩ := hσ _ h1
    rw [(hκg x).2.2] at hU
    have h3 := (h x).isChart.eventually_exists_of_approach hw hc (h0 x)
      ((hJ _ h1).comp univ_mem (contDiff_const.add contDiff_id).contDiffOn) hσ hi h2.isClean
      ((L x).symm.continuous.tendsto' 0 0 (map_zero _) (inter_mem hU (ball_mem_nhds 0 (hR x))))
      (A.map (θ x 0).toEquiv.toEmbedding)
    have h4 : Tendsto (fun e => e - x.1.1) (𝓝 x.1.1) (𝓝 (y x 0)) := by
      rw [(h x).isChart.apply_zero.1, ← sub_self x.1.1]
      exact tendsto_id.sub_const _
    filter_upwards [(h4.prodMap (BareMap.tendsto_exactApproach (h x).isChart.apply_zero.2.1 (hv0 x)
      A)).eventually h3] with q hq hol
    obtain ⟨z, ⟨hz, hzR⟩, hyz, hqz⟩ := hq (by simpa using hol)
    refine ⟨g x ((L x).symm z), hz, ?_, hqz.trans ?_⟩
    · rw [hgc x hzR, (L x).apply_symm_apply, hyz]
      exact add_sub_cancel _ _
    · have h5 := hgu x hzR
      rwa [(L x).apply_symm_apply] at h5
  · have := (hu x).nonempty
    obtain ⟨h1, h2⟩ := (h x).isFreeCurve 0 (h0 x)
    have hb := h2.isBorderedCurve hJ hσ h1
    obtain ⟨Ω, hΩ⟩ := hΩ _ h1
    have hc0 : x.1.1 + y x 0 = x.1.1 := by rw [(h x).isChart.apply_zero.1, add_zero]
    have hs' : HasSignFor (J' (x.1.1 + y x 0)) i closes (v x 0).toFun s := by
      rw [hc0, ← hvu]
      exact hs.comp (h x).isChart.apply_zero.2.1.symm
    have h3 := ((h x).hasCoordinateSign 0 (h0 x)).eq_mul_sign_det _ γ (h x).isChart (h0 x) hcl hb
      (hΩ.isRealVolume hb.contMDiff) hs'
    have h4 : HasFDerivAt (fun a => x.1.1 + y x (L x a))
        ((fderiv ℝ (y x) (L x 0)).comp (L x : P →L[ℝ] _)) 0 :=
      (((hy x).differentiableAt (by simp)).hasFDerivAt.comp 0 (L x).hasFDerivAt).const_add _
    have h5 : ((fderiv ℝ (y x) 0).comp (L x : P →L[ℝ] _)).det =
        (LinearMap.toMatrix (β x) γ (fderiv ℝ (y x) 0).toLinearMap).det := by
      rw [← det_equiv_comp γ, γ.equiv_refl]
      rfl
    rw [jacobianSign, (hκg x).1, (hcx x).fderiv_eq, h4.fderiv, map_zero, h5]
    rcases Int.units_eq_one_or s with rfl | rfl <;> push_cast at h3 ⊢ <;> linarith

end BareCurves
