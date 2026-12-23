/-
Charts of the free curves near a given one.
-/
import Canon.Lemmas.BareCurves.ChartSign
import Canon.Lemmas.BareCurves.ChartTransfer
import Canon.Lemmas.BareCurves.CleanSurfaces
import Canon.Lemmas.BareCurves.CurveManifold.Basic
import Canon.Lemmas.BareCurves.CurveManifold.Change
import Canon.Lemmas.BareCurves.CurveManifold.ChartCurves
import Canon.Lemmas.BareCurves.MapFamily.ChartExists
import Canon.Lemmas.BareCurves.RealVolumes

/-!
# Charts of free curves

The free curves near a given one form a smooth family, with oriented coordinates.  Two such families
overlap smoothly, and the change of the coordinates keeps the orientation.

## Main definition

* `BareCurves.IsFreeChart`: these families.

## Main results

* `BareCurves.exists_isFreeChart`
* `BareCurves.IsFreeChart.exists_change`

This file contains a definition for lemmas only.
-/

open Filter Function Manifold Metric Module Set SkeinCount Topology
open BorderedRiemannSurface (isBiholomorphism_refl)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {d : ℕ}

/-- **A chart of the free curves** near `u`, with parameters near `c` and oriented coordinates
`β`. -/
structure IsFreeChart (i : M → X) {o : Manifold.Orientation (𝓡 3) M}
    (closes : C(Circle, OrientedFrameBundle o) → Prop) (J' : P → EndoField E X) (O : Set P)
    (γ : Basis (Fin d) ℝ P) (β : Basis (Fin d) ℝ V) (c : P) (u : BareMap (range i)) (r : ℝ)
    (y : V → P) (v : V → BareMap (range i))
    (θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier) : Prop where
  isChart : IsChart i u (fun e _ => J' (c + e)) r y v θ
  isFreeCurve : ∀ z ∈ ball (0 : V) r, c + y z ∈ O ∧ IsFreeCurve i J' (c + y z) (v z)
  eq_of_isIsomorphic : ∀ z ∈ ball (0 : V) r, ∀ z' ∈ ball (0 : V) r, y z = y z' →
    (v z).IsIsomorphic (v z') → z = z'
  hasCoordinateSign : ∀ z ∈ ball (0 : V) r,
    HasCoordinateSign i closes (fun e => J' (c + e)) y v θ β γ z 1

variable [FiniteDimensional ℝ E] [T2Space X] {i : M → X} {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {J' : P → EndoField E X} {O : Set P}
  (hcl : IsSpinTest closes) (hc : IsClosed (range i)) (hJ : ∀ e ∈ O, IsSmoothFamily J' e)
  (hσ : ∀ e ∈ O, ∃ σ : SymplecticForm 𝓘(ℝ, E) X, σ.IsLagrangianEmbedding (𝓡 3) i ∧
    σ.IsTamed (J' e)) (hΩ : ∀ e ∈ O, ∃ Ω, IsRealVolumeForm (J' e) i Ω) (γ : Basis (Fin d) ℝ P)

include hJ hσ in
omit [T2Space X] in
/-- Free curves are immersed holomorphic curves. -/
theorem IsFreeCurve.isBorderedCurve {e : P} (he : e ∈ O) {u : BareMap (range i)}
    (hu : IsFreeCurve i J' e u) : IsBorderedCurve (J' e) i u.toFun :=
  let ⟨_, hi, hσ⟩ := hσ e he
  isBorderedCurve_of_isHolomorphic hi (hJ e he).isAlmostComplexStructure hσ hu.isHolomorphic
    hu.isClean.2.2.1

include hcl hc hJ hσ hΩ

/-- **The free curves near a given one** have a chart. -/
theorem exists_isFreeChart [FiniteDimensional ℝ P] [Nonempty (Fin d)] (hO : IsOpen O) {c : P}
    (hcO : c ∈ O) {u : BareMap (range i)} (hu : IsFreeCurve i J' c u) :
    ∃ (β : Basis (Fin d) ℝ (Fin d → ℝ)) (r : ℝ) (y : (Fin d → ℝ) → P)
      (v : (Fin d → ℝ) → BareMap (range i))
      (θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier),
      IsFreeChart i closes J' O γ β c u r y v θ := by
  obtain ⟨σ, hi, hσc⟩ := hσ c hcO
  have hn := hu.nonempty
  have hJs {e : P} (he : c + e ∈ O) : IsSmoothFamily (fun e => J' (c + e)) e :=
    (hJ _ he).comp univ_mem (contDiff_const.add contDiff_id).contDiffOn
  have h0 : c + 0 ∈ O := by rwa [add_zero]
  have hadd : Tendsto (c + ·) (𝓝 0) (𝓝 c) := by simpa using (continuous_const_add c).tendsto 0
  obtain ⟨d', r, y, v, θ, h⟩ := exists_isChart (J' := fun e _ => J' (c + e)) (u := u) hi
    ((hadd.eventually (hO.mem_nhds hcO)).mono fun e he _ => hJs he)
    ⟨fun _ => hJs h0, fun _ => .of_forall fun _ => rfl⟩ (fun _ => by rwa [add_zero])
    (by simpa using hu.isHolomorphic) (hu.isOntoFor.transfer (g := .refl _ _ _) (f := .id ℝ P)
      isBiholomorphism_refl rfl (fun _ => hJs h0) fun p => .of_forall fun q => by simp)
  -- the curves near `u` are free
  have hb := ball_mem_nhds (0 : Fin d' → ℝ) h.pos
  have hy : Tendsto (fun z => c + y z) (𝓝 0) (𝓝 c) := by
    have h1 := (h.contDiffOn.continuousOn.continuousAt hb).tendsto
    rw [h.apply_zero.1] at h1
    exact hadd.comp h1
  have h1 := tendsto_nearTangent (w := fun z p => (v z).toFun (θ z p)) hb h.contMDiffOn
  rw [show (fun p => (v 0).toFun (θ 0 p)) = u.toFun from h.apply_zero.2.2] at h1
  obtain ⟨N, hN, h2⟩ := eventually_prod_self_iff'.1 (h.eventually_eq hu.isClean.2.1)
  have h3 : ∀ᶠ z in 𝓝 (0 : Fin d' → ℝ), c + y z ∈ O ∧ z ∈ N ∧ z ∈ ball 0 r :=
    (hy.eventually (hO.mem_nhds hcO)).and (inter_mem hN hb)
  obtain ⟨r', hr', hr⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and (h1.eventually
    (hu.isClean.eventually_isClean hi hc (hJ c hcO).isAlmostComplexStructure hσc hu.isHolomorphic)))
  have hle : ball (0 : Fin d' → ℝ) (min r r') ⊆ ball 0 r' := ball_subset_ball (min_le_right _ _)
  have h' := h.of_le (lt_min h.pos hr') (min_le_left r r')
  have hfree (z) (hz : z ∈ ball (0 : Fin d' → ℝ) (min r r')) :
      IsFreeCurve i J' (c + y z) (v z) := by
    obtain ⟨⟨h3, -, h5⟩, h4⟩ := hr z (hle hz)
    refine ⟨⟨θ z (Classical.arbitrary _)⟩, h4 (v z) (θ z) ?_ rfl, h.isHolomorphic z h5,
      (h.isOntoFor z h5).transfer (g := .refl _ _ _) (f := .id ℝ P) isBiholomorphism_refl rfl
        (fun _ => hJ _ h3) fun p => .of_forall fun q => by simp [add_assoc]⟩
    exact (h.isHolomorphic z h5).1
  have hbord (z) (hz : z ∈ ball (0 : Fin d' → ℝ) (min r r')) :
      IsBorderedCurve (J' (c + y z)) i (v z).toFun :=
    (hfree z hz).isBorderedCurve hJ hσ (hr z (hle hz)).1.1
  have hvol (z) (hz : z ∈ ball (0 : Fin d' → ℝ) (min r r')) :
      ∃ Ω, IsRealVolume (J' (c + y z)) i (v z).toFun Ω := by
    obtain ⟨Ω, hΩ⟩ := hΩ _ (hr z (hle hz)).1.1
    exact ⟨_, hΩ.isRealVolume (hbord z hz).contMDiff⟩
  obtain rfl : d' = d := by
    obtain ⟨Ω, hΩ⟩ := hvol 0 (mem_ball_self h'.pos)
    have h3 := h'.finrank_eq (mem_ball_self h'.pos) (fun q => .of_forall fun _ => rfl)
      (hbord 0 (mem_ball_self h'.pos)) hΩ
    rwa [finrank_fin_fun, finrank_eq_card_basis γ, Fintype.card_fin] at h3
  obtain ⟨β, hβ⟩ := h'.exists_forall_hasCoordinateSign (Pi.basisFun ℝ _) γ hcl hbord hvol
  exact ⟨β, _, y, v, θ, h', fun z hz => ⟨(hr z (hle hz)).1.1, hfree z hz⟩, fun z hz z' hz' =>
    h2 z (hr z (hle hz)).1.2.1 z' (hr z' (hle hz')).1.2.1, hβ⟩

omit hcl hc hJ hσ hΩ γ [T2Space X] in
/-- A tangent vector of a chart that does not move the curve is zero. -/
private theorem IsChart.eq_zero_of_forall_mem_range {u : BareMap (range i)} {r : ℝ} {y : V → P}
    {v : V → BareMap (range i)} {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}
    (h : IsChart i u (fun e _ => J' e) r y v θ) {z : V} (hz : z ∈ ball 0 r)
    (hv : IsBorderedCurve (J' (y z)) i (v z).toFun) {a : V} (ha : fderiv ℝ y z a = 0)
    (ha' : ∀ p, (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z' => (v z').toFun (θ z' p)) z : V →L[ℝ] E) a ∈
      range (curveDeriv (E := E) (fun p => (v z).toFun (θ z p)) p)) : a = 0 := by
  have h1 := h.field_mem hz (J := J' (y z)) (fun q => .of_forall fun _ => rfl) hv a
  refine (h.existsUnique_field hz (J := J' (y z)) (fun q => .of_forall fun _ => rfl) hv 0 h1.1
    (ha ▸ h1.2)).unique ⟨ha, fun q => ⟨0, (map_zero _).trans (sub_self _).symm⟩⟩
      ⟨map_zero _, fun q => ?_⟩
  intro D
  have h2 := range_curveDeriv_comp (E := E) (u := (v z).toFun) (e := θ z) ((θ z).symm q)
  rw [(θ z).apply_symm_apply] at h2
  have h3 (e : E) : e - D 0 = e := by rw [map_zero, sub_zero]
  exact (congrArg (· ∈ _) (h3 _)).mpr (h2 ▸ ha' ((θ z).symm q))

/-- **Two charts of free curves** overlap smoothly, and the change of the coordinates keeps the
orientation. -/
theorem IsFreeChart.exists_change {F V' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {w : X → F} (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w)
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {β : Basis (Fin d) ℝ V} {β' : Basis (Fin d) ℝ V'}
    {c c' : P} {u u' : BareMap (range i)} {r r' : ℝ} {y : V → P} {y' : V' → P}
    {v : V → BareMap (range i)} {v' : V' → BareMap (range i)}
    {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}
    {θ' : ∀ z, u'.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v' z).carrier}
    (h : IsFreeChart i closes J' O γ β c u r y v θ)
    (h' : IsFreeChart i closes J' O γ β' c' u' r' y' v' θ') {z : V} (hz : z ∈ ball 0 r) {z' : V'}
    (hz' : z' ∈ ball 0 r') (hy : c + y z = c' + y' z') (hv : (v z).IsIsomorphic (v' z')) :
    ∃ φ : V → V', φ z = z' ∧ ContDiffAt ℝ ∞ φ z ∧
      0 < (LinearMap.toMatrix β β' (fderiv ℝ φ z).toLinearMap).det ∧
      ∀ᶠ x in 𝓝 z, φ x ∈ ball 0 r' ∧ c' + y' (φ x) = c + y x ∧ (v x).IsIsomorphic (v' (φ x)) := by
  have := β.finiteDimensional_of_finite
  have := β'.finiteDimensional_of_finite
  have := FiniteDimensional.complete ℝ V
  let R (x : V) (x' : V') : Prop :=
    x' ∈ ball 0 r' ∧ c' + y' x' = c + y x ∧ (v x).IsIsomorphic (v' x')
  have hR {x x₁ x₂} (h₁ : R x x₁) (h₂ : R x x₂) : x₁ = x₂ :=
    h'.eq_of_isIsomorphic x₁ h₁.1 x₂ h₂.1 (add_left_cancel (h₁.2.1.trans h₂.2.1.symm))
      (h₁.2.2.symm.trans h₂.2.2)
  have hex (x) : ∃ x', ∀ x₁, R x x₁ → x' = x₁ := by
    by_cases h1 : ∃ x₁, R x x₁
    · exact ⟨h1.choose, fun x₁ => hR h1.choose_spec⟩
    · exact ⟨0, fun x₁ hx => (h1 ⟨x₁, hx⟩).elim⟩
  choose φ hφ using hex
  obtain rfl := hφ z z' ⟨hz', hy.symm, hv⟩
  obtain ⟨hO, hv'⟩ := h'.isFreeCurve _ hz'
  obtain ⟨hO₁, hv₁⟩ := h.isFreeCurve z hz
  have hyz := (h.isChart.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz))
  have hyz' := (h'.isChart.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz'))
  -- the curves near `v z` are in the second chart
  have key (U) (hU : U ∈ 𝓝 (φ z)) : ∀ᶠ x in 𝓝 z, ∃ x' ∈ U, R x x' := by
    obtain ⟨σ, hi, hσ⟩ := hσ _ hO
    obtain ⟨e, he, hev⟩ := hv
    obtain ⟨A, hA⟩ := h.isChart.exists_forall_eventually_exists_diffeomorph hz
    obtain ⟨N, hN, B, hB, hNB⟩ := mem_prod_iff.1 (h'.isChart.eventually_exists_of_approach hw hc
      hz' ((hJ _ hO).comp univ_mem (contDiff_const.add contDiff_id).contDiffOn) hσ hi hv'.isClean
        (inter_mem hU (isOpen_ball.mem_nhds hz')) (A.map e.toEquiv.toEmbedding))
    have h1 : Tendsto (fun x => c + y x - c') (𝓝 z) (𝓝 (y' (φ z))) := by
      rw [← add_sub_cancel_left c' (y' (φ z)), ← hy]
      exact (hyz.continuousAt.const_add c).sub_const c'
    filter_upwards [h1 hN, hA _ (BareMap.tendsto_exactApproach he hev A hB) univ univ_mem,
      isOpen_ball.mem_nhds hz] with x h2 ⟨ψ, hψ, _⟩ h3
    obtain ⟨x', hx', h4, h5⟩ := hNB (a := (c + y x - c', ⟨v x, fun p => ψ (e.symm p)⟩)) ⟨h2, hψ⟩
      (by simpa using (h.isFreeCurve x h3).2.isHolomorphic)
    exact ⟨x', hx'.1, hx'.2, by rw [h4, add_sub_cancel], h5⟩
  have h1 : ∀ᶠ x in 𝓝 z, R x (φ x) := (key univ univ_mem).mono fun x ⟨x', _, hx⟩ => hφ x x' hx ▸ hx
  have h2 : ContinuousAt φ z := fun U hU => (key U hU).mono fun x ⟨x', hx', hx⟩ =>
    (hφ x x' hx).symm ▸ hx'
  have hr {u₁ u₂ : BareMap (range i)} (g : u₁.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u₂.carrier) :
      range (fun p => u₂.toFun (g p)) = range u₂.toFun := g.surjective.range_comp u₂.toFun
  have hd {u₁ u₂ : BareMap (range i)} {e : P} (hu : IsFreeCurve i J' e u₂)
      (g : u₁.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u₂.carrier) (p) :
      Injective (curveDeriv (E := E) (fun p => u₂.toFun (g p)) p) := by
    rw [show (fun p => u₂.toFun (g p)) = u₂.toFun ∘ g from rfl, curveDeriv_comp]
    exact (hu.isClean.2.2.1 (g p)).comp (g.mfderivToContinuousLinearEquiv (by simp) p).injective
  have hb := hv₁.isBorderedCurve hJ hσ hO₁
  have hb' := hv'.isBorderedCurve hJ hσ hO
  obtain ⟨h3, h4⟩ := contDiffAt_of_range_eq (F := fun x p => (v x).toFun (θ x p))
    (F' := fun x p => (v' x).toFun (θ' x p)) (y := fun x => c + y x) (y' := fun x => c' + y' x)
    (fun p => h.isChart.contMDiffOn.contMDiffAt (prod_mem_nhds (isOpen_ball.mem_nhds hz) univ_mem))
    (fun p => h'.isChart.contMDiffOn.contMDiffAt
      (prod_mem_nhds (isOpen_ball.mem_nhds hz') univ_mem)) (contDiffAt_const.add hyz)
    (contDiffAt_const.add hyz') (hv₁.isClean.2.1.comp (θ z).injective) (hd hv₁ _)
    (hv'.isClean.2.1.comp (θ' (φ z)).injective) (hd hv' _) h2
    (h1.mono fun x ⟨_, hx, e, _, he⟩ => ⟨hx, by rw [hr, hr, ← he]; exact (hr e).symm⟩)
    fun a ha ha' => h'.isChart.eq_zero_of_forall_mem_range hz' hb' (by
      rwa [fderiv_const_add] at ha) ha'
  obtain ⟨e, he, hev⟩ := hv
  obtain ⟨Ω, hΩ⟩ := hΩ _ hO
  have h5 := (h.hasCoordinateSign z hz).eq_mul_sign_det_of_change γ (h'.hasCoordinateSign _ hz')
    h.isChart hz (.of_forall fun e => by rw [← add_assoc, hy, add_assoc]) hcl hb hb'
    (hΩ.isRealVolume hb'.contMDiff) he hev (T := fderiv ℝ φ z) (by
      have h5 : (fun x => c + y x) =ᶠ[𝓝 z] fun x => c' + y' (φ x) := h1.mono fun x hx => hx.2.1.symm
      have h6 := h5.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_const_add, fderiv_const_add] at h6
      rw [h6]
      exact fderiv_comp z (hyz'.differentiableAt (by simp)) (h3.differentiableAt (by simp))) h4
  refine ⟨φ, rfl, h3, not_le.1 fun h6 => ?_, h1⟩
  rcases h6.lt_or_eq with h6 | h6 <;> simp [h6] at h5

end BareCurves
