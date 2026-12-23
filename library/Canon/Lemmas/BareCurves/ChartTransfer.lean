/-
Charts of curves at each of their curves, and with more parameters.
-/
import Canon.Lemmas.BareCurves.ApproachGraph
import Canon.Lemmas.BareCurves.ChartVelocities

/-!
# Charts in another parametrisation

The linearised equation of a curve depends on the structures near the curve only.  If it is onto, it
is so for isomorphic curves, and with more parameters.  A chart of curves is a chart at each of its
curves.

## Main results

* `BareCurves.sheetEquation_eq`: the linearised equation depends on the structures near the curve.
* `BareCurves.IsOntoFor.transfer`, `BareCurves.MovesFreely.transfer`: isomorphic curves.
* `BareCurves.IsChart.exists_translate`: **a chart at each of its curves**.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open BorderedRiemannSurface (IsBiholomorphism)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

section Surfaces

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {T : Type}
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] {e : P} {e' : P'} {f : P →L[ℝ] P'}

/-- **The linearised equation** depends on the structures near the curve only; there may be more
parameters. -/
theorem sheetEquation_eq {J' : P → S → EndoField E X} {J₁ : P' → S → EndoField E X} {u : S → X}
    {p : S} (hJ₁ : IsSmoothFamily (fun e => J₁ e p) e')
    (hJ : ∀ᶠ q in 𝓝 ((0 : P), u p), J₁ (e' + f q.1) p q.2 = J' (e + q.1) p q.2) (c : P)
    (ξ : S → E) (b : EuclideanSpace ℝ (Fin 2)) :
    sheetEquation J₁ e' u (f c) ξ p b = sheetEquation J' e u c ξ p b := by
  have h1 : ∀ᶠ x in 𝓝 (u p), J₁ e' p x = J' e p x := by
    filter_upwards [((Continuous.prodMk_right (0 : P)).tendsto (u p)).eventually hJ] with x hx
    simpa using hx
  let F (J : EndoField E X) : E := structureAt J (u p) (curveDeriv u p (turn b))
  have h2 : HasFDerivAt (fun ε => F (J₁ (e' + f ε) p)) _ 0 :=
    HasFDerivAt.comp (0 : P) (g := fun ε => F (J₁ ε p)) (by
      simpa using ((hJ₁.differentiableAt_structureAt (u p)).clm_apply
        (differentiableAt_const _)).hasFDerivAt) (f.hasFDerivAt.const_add e')
  have h3 := (hasFDerivAt_comp_add_left (f := fun ε => F (J' ε p)) e).1
    (h2.congr_of_eventuallyEq (by
      filter_upwards [((Continuous.prodMk_left (u p)).tendsto (0 : P)).eventually hJ] with ε hε
      exact congrArg (fun A : E →L[ℝ] E => A (curveDeriv u p (turn b))) hε.symm))
  rw [add_zero] at h3
  rw [sheetEquation, sheetEquation, linearisedEquation_congr_structure h1]
  exact congrArg (_ + ·) (congrArg (fun L : P →L[ℝ] E => L c) h3.fderiv).symm

variable [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ T] {J' : P → S → EndoField E X}
  {J₁ : P' → T → EndoField E X} {g : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T} (hg : IsBiholomorphism g) {u : S → X}
  {u' : T → X} (hu : u' ∘ g = u) (hJ₁ : ∀ p, IsSmoothFamily (fun e => J₁ e p) e')
  (hJ : ∀ p, ∀ᶠ q in 𝓝 ((0 : P), u p), J₁ (e' + f q.1) (g p) q.2 = J' (e + q.1) p q.2)

include hg hu hJ₁ hJ

/-- If the linearised equation is onto, then it is so in another parametrisation, and with more
parameters. -/
theorem IsOntoFor.transfer (h : IsOntoFor i J' e u) : IsOntoFor i J₁ e' u' := by
  subst hu
  intro k hk hk'
  obtain ⟨c, ξ, hξ, h1⟩ := h (fun p => (k (g p)).comp (surfaceDeriv g p))
    (hk.comp (g.contMDiff.contMDiff_tangentMap le_rfl)) fun p b => by
      have h1 : J₁ e' (g p) (u' (g p)) = J' e p (u' (g p)) := by simpa using (hJ p).self_of_nhds
      rw [ContinuousLinearMap.comp_apply, surfaceDeriv_turn hg, hk', ContinuousLinearMap.comp_apply]
      exact congrArg (fun A : E →L[ℝ] E => -A (k (g p) (surfaceDeriv g p b))) h1
  obtain ⟨ξ, rfl⟩ : ∃ ξ' : T → E, ξ = ξ' ∘ g := ⟨ξ ∘ g.symm, funext fun p => by simp⟩
  refine ⟨f c, ξ, comp_mem_bundleSections_iff.1 hξ, fun q b => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, g p = q := g.surjective q
  have h2 := (sheetEquation_eq (J₁ := fun e p => J₁ e (g p)) (u := u' ∘ g) (hJ₁ (g p)) (hJ p) c
    (ξ ∘ g) (surfaceDeriv g.symm (g p) b)).trans (h1 p _)
  have h3 : surfaceDeriv g p (surfaceDeriv g.symm (g p) b) = b := by
    have h4 := DFunLike.congr_fun (surfaceDeriv_symm_comp g.symm (g p)) b
    rwa [ContinuousLinearMap.comp_apply, g.symm_apply_apply] at h4
  rw [sheetEquation, show ξ ∘ g = fun p => ξ (g p) from rfl] at h2
  simp only [linearisedEquation_comp hg, curveDeriv_comp, ContinuousLinearMap.comp_apply,
    surfaceDeriv_turn hg, h3] at h2
  exact h2

/-- A curve that moves freely does so in another parametrisation, and with more parameters. -/
theorem MovesFreely.transfer {Q : Set S} (h : MovesFreely i J' e u Q) :
    MovesFreely i J₁ e' u' (g '' Q) := by
  subst hu
  refine MovesFreely.of_comp hg fun ξ hξ k hk => ?_
  obtain ⟨c, ζ, hζ, ⟨β, hβ, h1⟩, h2⟩ := h ξ hξ k hk
  exact ⟨f c, ζ, hζ, ⟨β, hβ, fun p b => (sheetEquation_eq (J₁ := fun e p => J₁ e (g p))
    (u := u' ∘ g) (hJ₁ (g p)) (hJ p) c ζ b).trans (h1 p b)⟩, h2⟩

end Surfaces

variable [T2Space X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u u' : BareMap (range i)}
  {J' : P → u.carrier → EndoField E X} {r : ℝ} {y : V → P} {v : V → BareMap (range i)}
  {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}

/-- **A chart at each of its curves**, also in another parametrisation and with other structures
that agree near the curves. -/
theorem IsChart.exists_translate (h : IsChart i u J' r y v θ) {z₀ : V} (hz₀ : z₀ ∈ ball 0 r)
    {g : (v z₀).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u'.carrier} (hg : IsBiholomorphism g)
    (hu : u'.toFun ∘ g = (v z₀).toFun) {J₂ : P → u'.carrier → EndoField E X}
    (hJ₂ : ∀ᶠ e in 𝓝 0, ∀ p, IsSmoothFamily (fun e => J₂ e p) e)
    (hJ : ∀ p, ∀ᶠ q in 𝓝 ((0 : P), p, (v z₀).toFun (θ z₀ p)),
      J₂ q.1 (g (θ z₀ q.2.1)) q.2.2 = J' (y z₀ + q.1) q.2.1 q.2.2) :
    ∃ (r' : ℝ) (θ' : ∀ z, u'.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v (z₀ + z)).carrier),
      IsChart i u' J₂ r' (fun z => y (z₀ + z) - y z₀) (fun z => v (z₀ + z)) θ' ∧
        ∀ z p, θ' z (g (θ z₀ p)) = θ (z₀ + z) p := by
  let φ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u'.carrier := (θ z₀).trans g
  have hO : ball (0 : V) r ∈ 𝓝 z₀ := isOpen_ball.mem_nhds hz₀
  have hadd : Tendsto (fun z => z₀ + z) (𝓝 0) (𝓝 z₀) := by
    simpa using (continuous_const_add z₀).tendsto 0
  have hy : Tendsto (fun z => y (z₀ + z) - y z₀) (𝓝 0) (𝓝 0) := by
    simpa using ((h.contDiffOn.continuousOn.continuousAt hO).tendsto.comp hadd).sub_const (y z₀)
  -- the structures agree near the curves
  let W (q : P × u.carrier × X) : Prop := J₂ q.1 (φ q.2.1) q.2.2 = J' (y z₀ + q.1) q.2.1 q.2.2
  have hW : ∀ᶠ z in 𝓝 (0 : V), ∀ p ∈ (univ : Set u.carrier),
      ∀ᶠ q in 𝓝 (y (z₀ + z) - y z₀, p, (v (z₀ + z)).toFun (θ (z₀ + z) p)), W q := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
    have h2 := h.contMDiffOn.continuousOn.continuousAt (x := (z₀, p)) (prod_mem_nhds hO univ_mem)
    have h3 : Tendsto (fun x : V × u.carrier => (z₀ + x.1, x.2)) (𝓝 (0, p)) (𝓝 (z₀, p)) :=
      (hadd.comp (continuous_fst.tendsto ((0 : V), p))).prodMk_nhds (continuous_snd.tendsto _)
    exact ((hy.comp (continuous_fst.tendsto ((0 : V), p))).prodMk_nhds
      ((continuous_snd.tendsto ((0 : V), p)).prodMk_nhds (h2.tendsto.comp h3))).eventually
        (eventually_eventually_nhds.2 (hJ p))
  obtain ⟨r', hr', hall⟩ := Metric.eventually_nhds_iff_ball.1
    ((hadd.eventually hO).and (hW.and (hy.eventually hJ₂)))
  let θ' (z : V) : u'.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v (z₀ + z)).carrier := φ.symm.trans (θ (z₀ + z))
  have hball {z : V} (hz : z ∈ ball 0 r') : z₀ + z ∈ ball 0 r := (hall z hz).1
  have hyz (z : V) : y z₀ + (y (z₀ + z) - y z₀) = y (z₀ + z) := add_sub_cancel _ _
  have hfd (z : V) : fderiv ℝ (fun z => y (z₀ + z) - y z₀) z = fderiv ℝ y (z₀ + z) := by
    rw [fderiv_sub_const]
    exact fderiv_comp_add_left z₀
  -- the structures agree near each curve
  have hJz {z : V} (hz : z ∈ ball 0 r') (q : (v (z₀ + z)).carrier) :
      ∀ᶠ x in 𝓝 ((0 : P), (v (z₀ + z)).toFun q),
        J₂ (y (z₀ + z) - y z₀ + ContinuousLinearMap.id ℝ P x.1) ((θ' z).symm q) x.2 =
          J' (y (z₀ + z) + x.1) ((θ (z₀ + z)).symm q) x.2 := by
    have h1 : Tendsto (fun x : P × X => (y (z₀ + z) - y z₀ + x.1, (θ (z₀ + z)).symm q, x.2))
        (𝓝 ((0 : P), (v (z₀ + z)).toFun q)) (𝓝 (y (z₀ + z) - y z₀, (θ (z₀ + z)).symm q,
          (v (z₀ + z)).toFun (θ (z₀ + z) ((θ (z₀ + z)).symm q)))) := by
      have h2 : Continuous fun x : P × X =>
        (y (z₀ + z) - y z₀ + x.1, (θ (z₀ + z)).symm q, x.2) := by fun_prop
      simpa using h2.tendsto ((0 : P), (v (z₀ + z)).toFun q)
    filter_upwards [h1.eventually ((hall z hz).2.1 _ (mem_univ _))] with x hx
    have h3 := hx
    simp only [W, ← add_assoc, hyz] at h3
    exact h3
  have hsheet {z : V} (hz : z ∈ ball 0 r') (c : P) (ξ : (v (z₀ + z)).carrier → E) (q)
      (b : EuclideanSpace ℝ (Fin 2)) :
      sheetEquation (fun e q => J₂ e ((θ' z).symm q)) (y (z₀ + z) - y z₀) (v (z₀ + z)).toFun c ξ q
        b = sheetEquation (fun e q => J' e ((θ (z₀ + z)).symm q)) (y (z₀ + z)) (v (z₀ + z)).toFun c
          ξ q b :=
    sheetEquation_eq (J₁ := fun e q => J₂ e ((θ' z).symm q)) (f := .id ℝ P) ((hall z hz).2.2 _)
      (hJz hz q) c ξ b
  have hD {D : Set (u.carrier × u.carrier)} (hD : D ∈ 𝓝ˢ (diagonal u.carrier)) :
      Prod.map φ.symm φ.symm ⁻¹' D ∈ 𝓝ˢ (diagonal u'.carrier) :=
    (φ.symm.continuous.prodMap φ.symm.continuous).tendsto_nhdsSet
      (fun q hq => congrArg φ.symm hq) hD
  refine ⟨r', θ', ?_, fun z p => congrArg (θ (z₀ + z)) (φ.symm_apply_apply p)⟩
  constructor
  · exact hr'
  · have key (z₁ : V) (hz₁ : z₁ = z₀) : IsBiholomorphism (φ.symm.trans (θ z₁)) ∧
        (v z₁).toFun ∘ φ.symm.trans (θ z₁) = u'.toFun := by
      subst hz₁
      have h1 : φ.symm.trans (θ z₁) = g.symm := Diffeomorph.ext fun x =>
        (θ z₁).apply_symm_apply (g.symm x)
      rw [h1, ← hu]
      exact ⟨hg.symm, funext fun x => congrArg u'.toFun (g.apply_symm_apply x)⟩
    exact ⟨by simp, key _ (add_zero z₀)⟩
  · exact (h.contDiffOn.comp (contDiff_const.add contDiff_id).contDiffOn
      fun z hz => hball hz).sub contDiffOn_const
  · exact h.contMDiffOn.comp (t := ball 0 r ×ˢ univ) (f := fun x : V × u'.carrier =>
      (z₀ + x.1, φ.symm x.2)) (((contMDiff_const.add contMDiff_fst).prodMk
        (φ.symm.contMDiff.comp contMDiff_snd)).contMDiffOn) fun x hx => ⟨hball hx.1, mem_univ _⟩
  · obtain ⟨j, hj, hjθ⟩ := h.exists_surface
    refine ⟨fun z x => (surfaceDeriv φ (φ.symm x)).comp
      ((j (z₀ + z) (φ.symm x)).comp (surfaceDeriv φ.symm x)), ?_, fun z hz x b => ?_⟩
    · have h1 := (φ.contMDiff.contMDiff_tangentMap le_rfl).comp_contMDiffOn
        (hj.comp (t := ball 0 r ×ˢ univ) (f := fun x : V × TangentBundle (𝓡∂ 2) u'.carrier =>
          (z₀ + x.1, tangentMap (𝓡∂ 2) (𝓡∂ 2) φ.symm x.2)) (((contMDiff_const.add
            contMDiff_fst).prodMk ((φ.symm.contMDiff.contMDiff_tangentMap le_rfl).comp
              contMDiff_snd)).contMDiffOn) fun x (hx : x ∈ ball 0 r' ×ˢ univ) =>
                ⟨hball hx.1, mem_univ _⟩)
      refine h1.congr fun x _ => ?_
      exact congrArg (fun q => (⟨q, surfaceDeriv φ (φ.symm x.2.1) (j (z₀ + x.1) (φ.symm x.2.1)
        (surfaceDeriv φ.symm x.2.1 x.2.2))⟩ : TangentBundle (𝓡∂ 2) u'.carrier))
          (φ.apply_symm_apply x.2.1).symm
    · have h1 : surfaceDeriv (θ' z) x =
          (surfaceDeriv (θ (z₀ + z)) (φ.symm x)).comp (surfaceDeriv φ.symm x) :=
        mfderiv_comp x ((θ (z₀ + z)).mdifferentiable (by simp) _)
          (φ.symm.mdifferentiable (by simp) x)
      have h2 (w : EuclideanSpace ℝ (Fin 2)) :
          surfaceDeriv φ.symm x (surfaceDeriv φ (φ.symm x) w) = w := by
        have h3 := DFunLike.congr_fun (surfaceDeriv_symm_comp φ (φ.symm x)) w
        rwa [ContinuousLinearMap.comp_apply, φ.apply_symm_apply] at h3
      show surfaceDeriv (θ' z) x _ = turn (surfaceDeriv (θ' z) x b)
      rw [h1]
      simp only [ContinuousLinearMap.comp_apply, h2]
      exact hjθ (z₀ + z) (hball hz) (φ.symm x) _
  · intro z hz
    refine ⟨(hall z hz).2.2, fun x => ?_⟩
    have h1 : Continuous fun q : P × u'.carrier × X => (q.1, φ.symm q.2.1, q.2.2) :=
      continuous_fst.prodMk ((φ.symm.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
    have h2 : Continuous fun q : P × u'.carrier × X => (q.1, φ.symm x, q.2.2) := by fun_prop
    have h3 : Continuous fun q : P × u.carrier × X => (y z₀ + q.1, q.2) := by fun_prop
    have h4 := (h3.comp h1).tendsto
      (y (z₀ + z) - y z₀, x, (v (z₀ + z)).toFun (θ (z₀ + z) (φ.symm x)))
    rw [comp_apply, hyz] at h4
    have h5 := (hall z hz).2.1 (φ.symm x) (mem_univ _)
    filter_upwards [(h1.tendsto _).eventually h5, (h2.tendsto _).eventually h5,
      h4.eventually ((h.isSheetFamily (z₀ + z) (hball hz)).2 (φ.symm x))] with q h6 h7 h8
    simp only [W, φ.apply_symm_apply] at h6 h7
    exact h6.trans (h8.trans h7.symm)
  · intro z hz
    refine (isHolomorphic_congr fun q => ?_).1 (h.isHolomorphic (z₀ + z) (hball hz))
    simpa using (hJz hz q).self_of_nhds.symm
  · intro z hz
    exact (h.isOntoFor (z₀ + z) (hball hz)).transfer (g := .refl _ _ _)
      BorderedRiemannSurface.isBiholomorphism_refl rfl (fun q => (hall z hz).2.2 _) (hJz hz)
  · intro z hz c ξ hξ β hβ h1
    have h2 := h.existsUnique_tangent (z₀ + z) (hball hz) c ξ hξ β hβ fun q b =>
      (hsheet hz c ξ q b).symm.trans (h1 q b)
    have hd (p : u.carrier) :
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => (v (z₀ + z)).toFun (θ (z₀ + z) p)) z =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => (v z).toFun (θ z p)) (z₀ + z) := by
      have h3 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => (v z).toFun (θ z p)) (z₀ + z) :=
        ((h.contMDiffOn.contMDiffAt (x := (z₀ + z, p)) (prod_mem_nhds (isOpen_ball.mem_nhds
          (hball hz)) univ_mem)).comp (z₀ + z) (f := fun z => (z, p))
            (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
      have h4 : HasFDerivAt (fun z => z₀ + z) (.id ℝ V) z := (hasFDerivAt_id z).const_add z₀
      exact (h3.hasMFDerivAt.comp z h4.hasMFDerivAt).mfderiv.trans (ContinuousLinearMap.comp_id _)
    refine (existsUnique_congr fun a => and_congr (by rw [hfd]) (exists_congr fun η =>
      and_congr_right' (and_congr_right' ?_))).1 h2
    rw [φ.symm.surjective.forall]
    exact forall_congr' fun x => iff_of_eq (congrArg (fun d : V →L[ℝ] E => ξ (θ' z x) =
      d a + curveDeriv (v (z₀ + z)).toFun (θ' z x) (η (θ' z x))) (hd (φ.symm x)).symm)
  · obtain ⟨D, hD', h1⟩ := h.exists_unique
    refine ⟨_, hD hD', fun D₁ hD₁ z₁ hz₁ O hO A => ?_⟩
    have hD₂ : Prod.map φ φ ⁻¹' D₁ ∈ 𝓝ˢ (diagonal u.carrier) :=
      (φ.continuous.prodMap φ.continuous).tendsto_nhdsSet (fun q hq => congrArg φ hq) hD₁
    have hO' : (fun z => z - z₀) ⁻¹' O ∈ 𝓝 (z₀ + z₁) :=
      (continuous_sub_right z₀).continuousAt.preimage_mem_nhds (by simpa using hO)
    have hy' : Tendsto (fun e => y z₀ + e) (𝓝 (y (z₀ + z₁) - y z₀)) (𝓝 (y (z₀ + z₁))) := by
      simpa using (continuous_const_add (y z₀)).tendsto (y (z₀ + z₁) - y z₀)
    obtain ⟨N, U, hN, hU, hyN, hvU, hNU⟩ := generalized_tube_lemma (isCompact_singleton
      (x := y (z₀ + z₁) - y z₀)) (isCompact_range (f := fun q => (q, (v (z₀ + z₁)).toFun q))
        (continuous_id.prodMk (v (z₀ + z₁)).continuous_toFun)) (n := interior {q |
          J₂ q.1 ((θ' z₁).symm q.2.1) q.2.2 = J' (y z₀ + q.1) ((θ (z₀ + z₁)).symm q.2.1) q.2.2})
      isOpen_interior (by
        rintro ⟨_, _⟩ ⟨rfl, q, rfl⟩
        have h2 : Continuous fun x : P × (v (z₀ + z₁)).carrier × X =>
            (x.1, (θ (z₀ + z₁)).symm x.2.1, x.2.2) :=
          continuous_fst.prodMk (((θ (z₀ + z₁)).symm.continuous.comp
            (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
        have h3 := (hall z₁ hz₁).2.1 ((θ (z₀ + z₁)).symm q) (mem_univ _)
        rw [(θ (z₀ + z₁)).apply_symm_apply] at h3
        exact mem_interior_iff_mem_nhds.2 ((h2.tendsto
          (y (z₀ + z₁) - y z₀, q, (v (z₀ + z₁)).toFun q)).eventually h3))
    filter_upwards [(hy'.prodMap tendsto_id).eventually (h1 _ hD₂ (z₀ + z₁) (hball hz₁) _ hO' A),
      prod_mem_prod (hN.mem_nhds (hyN rfl)) (eventually_forall_mem_of_approach (v (z₀ + z₁)) A hU
        fun p => hvU ⟨p, rfl⟩)] with q h2 h3 θ'' hθ'' hq
    obtain ⟨z, hz, hR, huniq⟩ := h2 θ'' hθ'' ((isHolomorphic_congr fun x => by
      have h4 := h3.2 θ''.toHomeomorph hθ'' (θ''.symm x)
      rw [show θ''.toHomeomorph (θ''.symm x) = x from θ''.apply_symm_apply x] at h4
      have h5 := interior_subset (hNU (mk_mem_prod h3.1 h4))
      exact h5).1 hq)
    obtain ⟨z, rfl⟩ : ∃ z', z₀ + z' = z := ⟨z - z₀, by simp⟩
    intro R
    have hR' {B : Set (u.carrier × u.carrier)} {B' : Set (u'.carrier × u'.carrier)}
        (hB : ∀ a b, (a, b) ∈ B ↔ (φ a, φ b) ∈ B') (z : V) : R B' z ↔ y (z₀ + z) = y z₀ + q.1 ∧
        ∃ e : (v (z₀ + z)).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.1.carrier, IsBiholomorphism e ∧
          q.2.1.toFun ∘ e = (v (z₀ + z)).toFun ∧
            ∀ p, (p, (θ (z₀ + z₁)).symm (θ''.symm (e (θ (z₀ + z) p)))) ∈ B := by
      refine and_congr sub_eq_iff_eq_add' (exists_congr fun e =>
        and_congr_right' (and_congr_right' ?_))
      rw [φ.symm.surjective.forall]
      refine forall_congr' fun x => ((hB _ _).trans ?_).symm
      exact iff_of_eq (congrArg (fun p => (p, _) ∈ B') (φ.apply_symm_apply x))
    exact ⟨z, by simpa using hz, (hR' (fun _ _ => .rfl) z).2 hR, fun z' hz' h4 =>
      add_left_cancel (huniq _ (hball hz') ((hR' (fun a b => by simp) z').1 h4))⟩
  · obtain ⟨D, hD', h1⟩ := h.comp_eq
    refine ⟨_, hD hD', fun z hz z' hz' e he hev hx => ?_⟩
    have h2 := h1 (z₀ + z) (hball hz) (z₀ + z') (hball hz') e he hev fun p => by
      have h3 : (φ.symm (φ p), φ.symm (φ ((θ (z₀ + z')).symm
        (e (θ (z₀ + z) (φ.symm (φ p))))))) ∈ D := hx (φ p)
      rwa [φ.symm_apply_apply, φ.symm_apply_apply] at h3
    exact funext fun x => congrFun h2 (φ.symm x)

end BareCurves
