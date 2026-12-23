/-
Lemmas only: the curves with a band or a hole off the node.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Node.Gluing
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Manifold.BoundaryInverse

/-!
# The curves with a band or a hole off the node

Off small discs at the node the domain of the limit curve is a part of the domains of the curves
with a band or a hole.

## Main results

* `BareCurves.Band.exists_inverse`, `BareCurves.Hole.exists_inverse`: smooth inverses of these
  inclusions.
* `BareCurves.Band.eventually_isBorderedCurve`, `BareCurves.Hole.eventually_isBorderedCurve`: the
  curves near the node are immersed holomorphic curves with boundary on the threefold.
-/

open Filter Function Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A local diffeomorphism on an open part of a surface has smooth local inverses. -/
private theorem exists_contMDiffOn_section {S T : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T] {F : S → T} {O : Set S}
    (hO : IsOpen O) (hF : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ F O)
    (hd : ∀ x ∈ O, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) F x))
    (hb : ∀ x ∈ O, x ∈ (𝓡∂ 2).boundary S → F x ∈ (𝓡∂ 2).boundary T) {x : S} (hx : x ∈ O) :
    ∃ (N : Set T) (τ : T → S), N ∈ 𝓝 (F x) ∧ ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ τ N ∧ τ (F x) = x ∧
      ∀ y ∈ N, τ y ∈ O ∧ F (τ y) = y := by
  let O' : Opens S := ⟨O, hO⟩
  have hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun p : O' => F p :=
    hF.comp_contMDiff contMDiff_subtype_val fun p => p.2
  have hfd : mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun p : O' => F p) ⟨x, hx⟩ = mfderiv (𝓡∂ 2) (𝓡∂ 2) F x := by
    refine (mfderiv_comp _ ((hF.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)).trans ?_
    rw [mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.comp_id _
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hf
    (x := (⟨x, hx⟩ : O')) (hfd ▸ hd x hx) (.of_forall fun p => hb p p.2)
  have hFx : F x = Φ ⟨x, hx⟩ := hΦ hxΦ
  refine ⟨Φ.target, fun y => Φ.symm y, Φ.open_target.mem_nhds (hFx ▸ Φ.map_source hxΦ),
    contMDiff_subtype_val.comp_contMDiffOn Φ.contMDiffOn_invFun, ?_, fun y hy => ⟨(Φ.symm y).2, ?_⟩⟩
  · rw [hFx]
    exact congrArg Subtype.val (Φ.left_inv hxΦ)
  · exact (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)

/-- An injective local diffeomorphism on an open part of a surface has **a smooth inverse**. -/
theorem exists_contMDiffAt_inverse {S T : Type*} [TopologicalSpace S] [Nonempty S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T] {F : S → T} {O : Set S}
    (hO : IsOpen O) (hF : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ F O)
    (hd : ∀ x ∈ O, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) F x))
    (hb : ∀ x ∈ O, x ∈ (𝓡∂ 2).boundary S → F x ∈ (𝓡∂ 2).boundary T) (hi : InjOn F O) :
    ∃ g : T → S, ∀ x ∈ O, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ g (F x) ∧ g (F x) = x ∧
      ∀ᶠ y in 𝓝 (F x), F (g y) = y := by
  refine ⟨invFunOn F O, fun x hx => ?_⟩
  obtain ⟨N, τ, hN, hτ, hτx, h⟩ := exists_contMDiffOn_section hO hF hd hb hx
  have h1 : invFunOn F O =ᶠ[𝓝 (F x)] τ := by
    filter_upwards [hN] with y hy
    conv_lhs => rw [← (h y hy).2]
    exact hi.leftInvOn_invFunOn (h y hy).1
  refine ⟨(hτ.contMDiffAt hN).congr_of_eventuallyEq h1, hi.leftInvOn_invFunOn hx, ?_⟩
  filter_upwards [h1, hN] with y hy hy'
  rw [hy]
  exact (h y hy').2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J₀ : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)}

/-- The domain of `u` without small half discs at the node is a part of the domain of a curve with a
**band**, with a smooth inverse. -/
theorem Band.exists_inverse (B : Band J₀ i t₀ u) {δ : ℝ} (hδ : δ ∈ Ioo 0 B.radius) :
    ∃ ψ : ∀ r, (B.curve r).carrier → u.carrier, ∀ r ∈ Ioo 0 (δ ^ 2),
      ∀ p ∈ offDiscs B.radius (B.radius * δ) B.left B.right,
        ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (B.map r) p ∧
        ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (ψ r) (B.map r p) ∧
        (∀ᶠ q in 𝓝 p, ψ r (B.map r q) = q ∧ (B.curve r).toFun (B.map r q) = B.path r q ∧
          (B.map r q ∈ (𝓡∂ 2).boundary (B.curve r).carrier ↔ q ∈ (𝓡∂ 2).boundary u.carrier)) ∧
        ∀ᶠ q in 𝓝 (B.map r p), B.map r (ψ r q) = q := by
  have := u.borderedRiemannSurface.toT2Space
  have hne : Nonempty u.carrier := ⟨B.left 0⟩
  have hρ := B.radius_pos
  have hO : IsOpen (offDiscs B.radius (B.radius * δ) B.left B.right) :=
    isOpen_offDiscs hρ B.isEdgeDisc_left B.isEdgeDisc_right (by
      rw [sq]
      exact mul_lt_mul_of_pos_left hδ.2 hρ)
  have key (r : ℝ) : ∃ g : (B.curve r).carrier → u.carrier, r ∈ Ioo 0 (δ ^ 2) →
      ∀ x ∈ offDiscs B.radius (B.radius * δ) B.left B.right,
        ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ g (B.map r x) ∧ g (B.map r x) = x ∧
          ∀ᶠ y in 𝓝 (B.map r x), B.map r (g y) = y := by
    by_cases hr : r ∈ Ioo 0 (δ ^ 2)
    · have hr' : r ∈ Ioo 0 (B.radius ^ 2) := ⟨hr.1, hr.2.trans (by nlinarith [hδ.1, hδ.2])⟩
      have hsub : offDiscs B.radius (B.radius * δ) B.left B.right ⊆
          offDiscs B.radius r B.left B.right := offDiscs_anti (by nlinarith [hδ.1, hδ.2, hr.2])
      obtain ⟨g, hg⟩ := exists_contMDiffAt_inverse hO ((B.contMDiffOn_map r hr').mono hsub)
        (fun x hx => (B.preservesAt_map r hr' x (hsub hx)).bijective_mfderiv)
        (fun x hx h => (B.map_mem_boundary_iff r hr' x (hsub hx)).2 h) fun x hx y hy h => by
          refine ((B.map_eq_map_iff r hr' x (hsub hx) y (hsub hy)).1 h).resolve_right ?_
          rintro ⟨a, ha, b, hb, hab, h1⟩
          have h2 : ‖a‖ * ‖b‖ = r := by
            rw [← norm_mul, hab, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
          have h3 : δ < ‖a‖ ∧ δ < ‖b‖ := by
            have h4 {c : ℂ} (hc : c ∈ halfDisc B.radius) {z : u.carrier}
                (hz : z ∈ offDiscs B.radius (B.radius * δ) B.left B.right)
                (h : z = B.left c ∨ z = B.right c) : δ < ‖c‖ := by
              by_contra h5
              have h6 := hz c hc (mul_le_mul_of_nonneg_left (not_lt.1 h5) hρ.le)
              exact h.elim h6.1 h6.2
            rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [⟨h4 ha hx (.inl rfl), h4 hb hy (.inr rfl)⟩,
              ⟨h4 ha hy (.inl rfl), h4 hb hx (.inr rfl)⟩]
          nlinarith [hδ.1, hr.2, h3.1, h3.2]
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => B.left 0, fun h => absurd h hr⟩
  choose ψ hψ using key
  refine ⟨ψ, fun r hr p hp => ?_⟩
  have hr' : r ∈ Ioo 0 (B.radius ^ 2) := ⟨hr.1, hr.2.trans (by nlinarith [hδ.1, hδ.2])⟩
  have hsub : offDiscs B.radius (B.radius * δ) B.left B.right ⊆
      offDiscs B.radius r B.left B.right := offDiscs_anti (by nlinarith [hδ.1, hδ.2, hr.2])
  refine ⟨((B.contMDiffOn_map r hr').mono hsub).contMDiffAt (hO.mem_nhds hp),
    (hψ r hr p hp).1, ?_, (hψ r hr p hp).2.2⟩
  filter_upwards [hO.mem_nhds hp] with q hq
  exact ⟨(hψ r hr q hq).2.1, B.curve_map r hr' q (hsub hq),
    B.map_mem_boundary_iff r hr' q (hsub hq)⟩

/-- The domain of `u` without a small disc at the node is a part of the domain of a curve with a
**hole**, with a smooth inverse. -/
theorem Hole.exists_inverse (B : Hole J₀ i t₀ u) {δ : ℝ} (hδ : δ ∈ Ioo 0 B.radius) :
    ∃ ψ : ∀ r, (B.curve r).carrier → u.carrier, ∀ r ∈ Ioo 0 (δ ^ 2),
      ∀ p ∉ B.disc '' closedBall 0 δ,
        ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (B.map r) p ∧
        ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (ψ r) (B.map r p) ∧
        (∀ᶠ q in 𝓝 p, ψ r (B.map r q) = q ∧ (B.curve r).toFun (B.map r q) = B.path r q ∧
          (B.map r q ∈ (𝓡∂ 2).boundary (B.curve r).carrier ↔ q ∈ (𝓡∂ 2).boundary u.carrier)) ∧
        ∀ᶠ q in 𝓝 (B.map r p), B.map r (ψ r q) = q := by
  have := u.borderedRiemannSurface.toT2Space
  have hne : Nonempty u.carrier := ⟨B.disc 0⟩
  have hO : IsOpen (B.disc '' closedBall 0 δ)ᶜ :=
    ((isCompact_closedBall 0 δ).image_of_continuousOn
      (B.contMDiffOn_disc.continuousOn.mono (closedBall_subset_ball hδ.2))).isClosed.isOpen_compl
  have hle {r : ℝ} (hr : r ∈ Ioo 0 (δ ^ 2)) :
      {a : ℂ | ‖a‖ ^ 2 ≤ r} ⊆ closedBall 0 δ := fun a ha =>
    mem_closedBall_zero_iff.2 ((sq_le_sq₀ (norm_nonneg a) hδ.1.le).1 (le_trans ha hr.2.le))
  have hlt {r : ℝ} : {a : ℂ | ‖a‖ ^ 2 < r} ⊆ {a : ℂ | ‖a‖ ^ 2 ≤ r} :=
    fun a (ha : ‖a‖ ^ 2 < r) => ha.le
  have hr' {r : ℝ} (hr : r ∈ Ioo 0 (δ ^ 2)) : r ∈ Ioo 0 (B.radius ^ 2) :=
    ⟨hr.1, hr.2.trans (by nlinarith [hδ.1, hδ.2])⟩
  have hb {r : ℝ} (hr : r ∈ Ioo 0 (δ ^ 2)) {x : u.carrier} (hx : x ∈ (B.disc '' closedBall 0 δ)ᶜ) :
      B.map r x ∈ (𝓡∂ 2).boundary (B.curve r).carrier ↔ x ∈ (𝓡∂ 2).boundary u.carrier := by
    rw [B.map_mem_boundary_iff r (hr' hr) x fun h => hx (image_mono (hlt.trans (hle hr)) h)]
    exact or_iff_left fun h => hx (image_mono (fun a (ha : ‖a‖ ^ 2 = r) => hle hr ha.le) h)
  have key (r : ℝ) : ∃ g : (B.curve r).carrier → u.carrier, r ∈ Ioo 0 (δ ^ 2) →
      ∀ x ∈ (B.disc '' closedBall 0 δ)ᶜ,
        ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ g (B.map r x) ∧ g (B.map r x) = x ∧
          ∀ᶠ y in 𝓝 (B.map r x), B.map r (g y) = y := by
    by_cases hr : r ∈ Ioo 0 (δ ^ 2)
    · have hsub := compl_subset_compl.2 (image_mono (f := B.disc) (hle hr))
      have hsub' := compl_subset_compl.2 (image_mono (f := B.disc) (hlt.trans (hle hr)))
      obtain ⟨g, hg⟩ := exists_contMDiffAt_inverse hO
        ((B.contMDiffOn_map r (hr' hr)).mono hsub')
        (fun x hx => (B.preservesAt_map r (hr' hr) x (hsub hx)).bijective_mfderiv)
        (fun x hx h => (hb hr hx).2 h) ((B.bijOn_map r (hr' hr)).injOn.mono hsub')
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => B.disc 0, fun h => absurd h hr⟩
  choose ψ hψ using key
  refine ⟨ψ, fun r hr p hp => ?_⟩
  have hsub' := compl_subset_compl.2 (image_mono (f := B.disc) (hlt.trans (hle hr)))
  refine ⟨((B.contMDiffOn_map r (hr' hr)).mono hsub').contMDiffAt (hO.mem_nhds hp),
    (hψ r hr p hp).1, ?_, (hψ r hr p hp).2.2⟩
  filter_upwards [hO.mem_nhds hp] with q hq
  exact ⟨(hψ r hr q hq).2.1, B.curve_map r (hr' hr) q (hsub' hq), hb hr hq⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Clean holomorphic curves with boundary on the threefold, for almost complex structures that tend
to the one of such a curve, are immersed curves **with boundary on a totally real threefold**. -/
theorem IsBorderedCurve.eventually_of_isHolomorphic {J' : ℝ → EndoField E X} {l : Filter ℝ}
    {v : ℝ → BareMap (range i)} {τ : ℝ → ℝ} (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hJ : IsSmoothFamily J' t₀)
    (hr : ∀ᶠ t in 𝓝 t₀, ∀ m v w,
      threefoldDeriv (E := E) i m v = structureAt (J' t) (i m) (threefoldDeriv i m w) → v = 0)
    (hτ : Tendsto τ l (𝓝 t₀)) (hv : ∀ᶠ r in l, (v r).IsHolomorphic fun _ => J' (τ r))
    (hc : ∀ᶠ r in l, IsClean E (v r)) : ∀ᶠ r in l, IsBorderedCurve (J' (τ r)) i (v r).toFun := by
  obtain ⟨O, hO, hJO, -⟩ := hJ
  filter_upwards [hτ hO, hτ.eventually hr, hv, hc] with r h1 h2 h3 h4
  exact
    { isAlmostComplexStructure := hJO _ h1
      finrank_eq := hu.finrank_eq
      isSmoothEmbedding := hu.isSmoothEmbedding
      isTotallyReal := h2
      contMDiff := h3.1
      isHolomorphic := FurtherProofs.OoguriVafa.curveDeriv_turn_of_isHolomorphic (hJO _ h1) h3
      injective := h4.2.2.1
      mapsTo := (v r).mapsTo_boundary }

/-- The squares of small positive numbers are small positive numbers. -/
theorem tendsto_sq_nhdsGT : Tendsto (fun e : ℝ => e ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun e he => ?_⟩
  · have h : Tendsto (fun e : ℝ => e ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · exact mem_Ioi.2 (pow_pos (mem_Ioi.1 he) 2)

/-- The curves with a **band** are immersed holomorphic curves with boundary on the threefold. -/
theorem Band.eventually_isBorderedCurve {J' : ℝ → EndoField E X} (B : Band J' i t₀ u)
    (hJ : IsSmoothFamily J' t₀) (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hr : ∀ᶠ t in 𝓝 t₀, ∀ m v w,
      threefoldDeriv (E := E) i m v = structureAt (J' t) (i m) (threefoldDeriv i m w) → v = 0)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (e ^ 2))) i (B.curve (e ^ 2)).toFun := by
  refine tendsto_sq_nhdsGT.eventually
    (hu.eventually_of_isHolomorphic hJ hr ?_ hB ?_)
  · have h := (B.contDiffOn_time.continuousOn.continuousAt
      (ball_mem_nhds 0 (sq_pos_of_pos B.radius_pos))).tendsto
    rw [B.time_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (sq_pos_of_pos B.radius_pos)] with r hr
    exact B.isClean r hr

/-- The curves with a **hole** are immersed holomorphic curves with boundary on the threefold. -/
theorem Hole.eventually_isBorderedCurve {J' : ℝ → EndoField E X} (B : Hole J' i t₀ u)
    (hJ : IsSmoothFamily J' t₀) (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hr : ∀ᶠ t in 𝓝 t₀, ∀ m v w,
      threefoldDeriv (E := E) i m v = structureAt (J' t) (i m) (threefoldDeriv i m w) → v = 0)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (e ^ 2))) i (B.curve (e ^ 2)).toFun := by
  refine tendsto_sq_nhdsGT.eventually
    (hu.eventually_of_isHolomorphic hJ hr ?_ hB ?_)
  · have h := (B.contDiffOn_time.continuousOn.continuousAt
      (ball_mem_nhds 0 (sq_pos_of_pos B.radius_pos))).tendsto
    rw [B.time_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (sq_pos_of_pos B.radius_pos)] with r hr
    exact B.isClean r hr

end BareCurves
