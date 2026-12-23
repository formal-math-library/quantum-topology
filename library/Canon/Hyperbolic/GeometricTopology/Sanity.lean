/-
Tests for the geometric topology on the set of the complete hyperbolic 3-manifolds of finite
volume up to isometry.
-/
import Canon.Hyperbolic.GeometricTopology
import Canon.Hyperbolic.ManifoldSpace.Sanity
import Canon.Lemmas.Hyperbolic.Displacement
import Canon.Lemmas.Hyperbolic.GeodesicLine
import Canon.Lemmas.Hyperbolic.HausdorffVolumeOn
import Canon.Lemmas.Hyperbolic.IsometryLift
import Canon.Lemmas.Hyperbolic.IsometrySmoothCoords
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for the geometric topology on the set of finite-volume hyperbolic 3-manifolds

* Smooth maps of hyperbolic 3-space (`Hyperbolic.ManifoldSpace.geometricTopology.SmoothAt`): the
  identity and all isometries are smooth, composites of smooth maps are smooth, smooth maps are
  continuous, the
  notion is infinite differentiability in the coordinates of the upper half-space, and the map
  `(z, t) ↦ (|re z|, t)` is not smooth.
* The injectivity radius and the thick part: a point is in the `ε`-thick part exactly when the
  loops at it that are not contractible have length at least `2 ε`, and exactly when a ball of
  radius `ε` of hyperbolic 3-space embeds around it; the injectivity radius is positive, it is
  infinite exactly for hyperbolic 3-space itself, and it is invariant under isometries; the thick
  parts are closed, they shrink as `ε` grows and exhaust the manifold, and in a manifold of finite
  volume they are empty for large `ε`; in the rank one cusp of the translation by `1` the
  injectivity radius at height `t` is `arsinh (1 / (2 t))`.
* Smooth maps and diffeomorphisms between subsets of manifolds: the identity and the maps covered
  by isometries of hyperbolic 3-space are smooth, smooth maps compose, restrict and are
  continuous, for hyperbolic 3-space itself the notion is smoothness of maps of hyperbolic
  3-space, and a map with a corner is not smooth; diffeomorphisms have inverses, compose,
  restrict, and are homeomorphisms, and a smooth injection whose inverse is not smooth, such as
  `(x + i y, t) ↦ (x ^ 3 + i y, t)`, is no diffeomorphism.
* Bilipschitz maps: isometries are `1`-bilipschitz, the factor may be increased and is at least
  `1`, bilipschitz maps are injective and compose, constant maps are not bilipschitz, the
  identity of the rank one cusp is `K`-bilipschitz exactly when `K ≥ 1`, and a map that doubles
  the distances along a line is `K`-bilipschitz exactly when `K ≥ 2`.
* Nearness: it holds only for `δ > 0`, it is reflexive and symmetric, it depends only on the
  isometry classes, manifolds with empty thick parts are near, so that two manifolds of finite
  volume are `δ`-near for all large `δ`, and a manifold of finite volume is never near hyperbolic
  3-space.
* Nearness and the volume: the volume of a manifold is the three-dimensional Hausdorff measure
  of its distance function, a `K`-bilipschitz map multiplies volumes by at most `K ^ 3`, so that
  the thick parts of near manifolds have approximately equal volumes, and the volume is lower
  semicontinuous: the manifolds near enough to `N` have volume more than any given number below
  the volume of `N`. Two manifolds of different volumes, such as the two examples, are not
  `δ`-near for the small `δ`.
* The sets `U(N, δ)` and the topology: membership of a class does not depend on the manifold that
  represents it, the class of `N` is in `U(N, δ)`, every neighbourhood of the class of `N`
  contains some `U(N, δ)`, sequences that are eventually `δ`-near `N` for all `δ` converge to
  the class of `N`, and the class of `N` is an open point exactly when the manifolds near enough
  to `N` are isometric to it; the classes of the manifolds of volume more than `c` form an open
  set, an open set contains the class of the first example and not the class of the second, and
  the topology is not the one with the two open sets `∅` and `H`; the first example and the orbit
  space of a conjugate of its group, which is another group, are one point of `H`.
-/

namespace Hyperbolic

open scoped ENNReal ContDiff Topology

universe u

open Filter

namespace ManifoldSpace.geometricTopology

open UpperHalfSpace

/-! ### Smooth maps of hyperbolic 3-space -/

/-- The identity of hyperbolic 3-space is smooth at every point. -/
theorem smoothAt_id (p : UpperHalfSpace) : SmoothAt id p :=
  ⟨id, contDiffAt_id, Eventually.of_forall fun _ => rfl⟩

/-- Every isometry of hyperbolic 3-space is smooth at every point. -/
theorem smoothAt_isometryEquiv (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    SmoothAt γ p := by
  obtain ⟨G, hG, h⟩ := exists_contDiffAt_isometry γ
  exact ⟨G, hG _ p.t_pos, Eventually.of_forall h⟩

/-- A map that is smooth at a point is continuous there. -/
theorem SmoothAt.continuousAt {F : UpperHalfSpace → UpperHalfSpace} {p : UpperHalfSpace}
    (h : SmoothAt F p) : ContinuousAt F p := by
  obtain ⟨G, hG, hFG⟩ := h
  rw [isOpenEmbedding_coords.isInducing.continuousAt_iff]
  have h1 : ContinuousAt (G ∘ coords) p :=
    ContinuousAt.comp (f := coords) (g := G) hG.continuousAt continuous_coords.continuousAt
  exact h1.congr (hFG.mono fun q hq => hq.symm)

/-- Smoothness at a point depends only on the values of the map near the point. -/
theorem SmoothAt.congr {F F' : UpperHalfSpace → UpperHalfSpace} {p : UpperHalfSpace}
    (h : SmoothAt F p) (hF : ∀ᶠ q in 𝓝 p, F' q = F q) : SmoothAt F' p := by
  obtain ⟨G, hG, hFG⟩ := h
  exact ⟨G, hG, (hFG.and hF).mono fun q hq => by rw [hq.2]; exact hq.1⟩

/-- A composite of smooth maps is smooth. -/
theorem SmoothAt.comp {F F' : UpperHalfSpace → UpperHalfSpace} {p : UpperHalfSpace}
    (h' : SmoothAt F' (F p)) (h : SmoothAt F p) : SmoothAt (F' ∘ F) p := by
  have hc := h.continuousAt
  obtain ⟨G, hG, hFG⟩ := h
  obtain ⟨G', hG', hFG'⟩ := h'
  have e : G (p.z, p.t) = ((F p).z, (F p).t) := hFG.self_of_nhds.symm
  refine ⟨G' ∘ G, ContDiffAt.comp _ (by rw [e]; exact hG') hG, ?_⟩
  filter_upwards [hFG, hc.eventually hFG'] with q hq hq'
  rw [Function.comp_apply, Function.comp_apply, ← hq]
  exact hq'

/-- Smoothness in the coordinates of the upper half-space: a map `F` of hyperbolic 3-space is
smooth at `p` exactly when the map of `ℂ × ℝ` that is `F` at the points of positive height, and
zero elsewhere, is infinitely differentiable at the coordinates of `p`. -/
theorem smoothAt_iff_contDiffAt (F : UpperHalfSpace → UpperHalfSpace) (p : UpperHalfSpace) :
    SmoothAt F p ↔ ContDiffAt ℝ ∞ (fun v : ℂ × ℝ =>
      if h : 0 < v.2 then
        ((F (UpperHalfSpace.mk v.1 v.2 h)).z, (F (UpperHalfSpace.mk v.1 v.2 h)).t)
      else 0) (p.z, p.t) := by
  have key : ∀ q : UpperHalfSpace, (fun v : ℂ × ℝ =>
      if h : 0 < v.2 then
        ((F (UpperHalfSpace.mk v.1 v.2 h)).z, (F (UpperHalfSpace.mk v.1 v.2 h)).t)
      else 0) (q.z, q.t) =
        ((F q).z, (F q).t) := by
    intro q
    have e : UpperHalfSpace.mk q.z q.t q.t_pos = q := ext rfl rfl
    simp only [dif_pos q.t_pos, e]
  constructor
  · rintro ⟨G, hG, hFG⟩
    refine hG.congr_of_eventuallyEq ?_
    have hn : 𝓝 (p.z, p.t) = map coords (𝓝 p) := (isOpenEmbedding_coords.map_nhds_eq p).symm
    rw [EventuallyEq, hn, eventually_map]
    exact hFG.mono fun q hq => (key q).trans hq
  · intro h
    exact ⟨_, h, Eventually.of_forall fun q => (key q).symm⟩

/-- A map with a corner is not smooth: the map `(z, t) ↦ (|re z|, t)` is not smooth at the point
`(0, 1)`. -/
theorem not_smoothAt_abs :
    ¬ SmoothAt (fun q : UpperHalfSpace => UpperHalfSpace.mk (|q.z.re| : ℝ) q.t q.t_pos)
      (UpperHalfSpace.mk 0 1 one_pos) := by
  rintro ⟨G, hG, hFG⟩
  have hGd : DifferentiableAt ℝ G ((0 : ℂ), (1 : ℝ)) := hG.differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fun s : ℝ => (((s : ℝ) : ℂ), (1 : ℝ))) 0 :=
    (Complex.ofRealCLM.differentiableAt).prodMk (differentiableAt_const _)
  have hφ : DifferentiableAt ℝ (fun v : ℂ × ℝ => v.1.re) (G ((0 : ℂ), (1 : ℝ))) :=
    Complex.reCLM.differentiableAt.comp _ differentiableAt_fst
  have hcomp : DifferentiableAt ℝ (fun s : ℝ => (G (((s : ℝ) : ℂ), (1 : ℝ))).1.re) 0 := by
    have h1 : DifferentiableAt ℝ (fun s : ℝ => G (((s : ℝ) : ℂ), (1 : ℝ))) 0 :=
      DifferentiableAt.comp (g := G) (f := fun s : ℝ => (((s : ℝ) : ℂ), (1 : ℝ))) (0 : ℝ)
        (by simp only [Complex.ofReal_zero]; exact hGd) hc
    exact DifferentiableAt.comp (g := fun v : ℂ × ℝ => v.1.re)
      (f := fun s : ℝ => G (((s : ℝ) : ℂ), (1 : ℝ))) (0 : ℝ)
      (by simp only [Complex.ofReal_zero]; exact hφ) h1
  have hcont : Tendsto (fun s : ℝ => UpperHalfSpace.mk (s : ℂ) 1 one_pos) (𝓝 0)
      (𝓝 (UpperHalfSpace.mk 0 1 one_pos)) := by
    rw [isOpenEmbedding_coords.isInducing.tendsto_nhds_iff]
    have h0 : Continuous fun s : ℝ => (((s : ℝ) : ℂ), (1 : ℝ)) :=
      Complex.continuous_ofReal.prodMk continuous_const
    have h1 := h0.tendsto 0
    rw [Complex.ofReal_zero] at h1
    exact h1
  have hev : ∀ᶠ s : ℝ in 𝓝 0, |s| = (G (((s : ℝ) : ℂ), (1 : ℝ))).1.re := by
    filter_upwards [hcont.eventually hFG] with s hs
    have h1 := congrArg (fun v : ℂ × ℝ => v.1.re) hs
    simpa using h1
  exact not_differentiableAt_abs_zero (hcomp.congr_of_eventuallyEq hev)

end ManifoldSpace.geometricTopology

namespace CompleteStructure

open ManifoldSpace.geometricTopology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! ### The injectivity radius and the thick part -/

/-- A point `x` is in the `ε`-thick part exactly when any two distinct points of hyperbolic
3-space over `x` are at distance at least `2 ε`. -/
theorem mem_thickPart_iff (S : CompleteStructure X) (x : X) (ε : ℝ) :
    x ∈ thickPart S ε ↔
      ∀ a b : UpperHalfSpace, S.proj a = x → S.proj b = x → a ≠ b → 2 * ε ≤ dist a b := by
  change ENNReal.ofReal ε ≤ injectivityRadius S x ↔ _
  unfold injectivityRadius
  rw [le_iInf_iff]
  constructor
  · intro h a b ha hb hab
    have h1 := h ⟨(a, b), ha, hb, hab⟩
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    linarith
  · rintro h ⟨⟨a, b⟩, ha, hb, hab⟩
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)]
    have := h a b ha hb hab
    show ε ≤ dist a b / 2
    linarith

/-- The image of a point `p` of hyperbolic 3-space is in the `ε`-thick part exactly when every
nontrivial element of the group moves `p` by at least `2 ε`: the loops at the point that are not
contractible have length at least `2 ε`. -/
theorem proj_mem_thickPart_iff (S : CompleteStructure X) (p : UpperHalfSpace) (ε : ℝ) :
    S.proj p ∈ thickPart S ε ↔ ∀ γ ∈ S.Γ, γ ≠ 1 → 2 * ε ≤ dist p (γ p) := by
  rw [mem_thickPart_iff]
  exact S.forall_proj_eq_le_dist_iff p (2 * ε)

/-- The injectivity radius as the largest radius of an embedded ball: the image of `p` is in the
`ε`-thick part exactly when the projection is injective on the open ball of radius `ε` about
`p`. -/
theorem proj_mem_thickPart_iff_injOn_ball (S : CompleteStructure X) (p : UpperHalfSpace) (ε : ℝ) :
    S.proj p ∈ thickPart S ε ↔ Set.InjOn S.proj (Metric.ball p ε) := by
  rw [proj_mem_thickPart_iff]
  exact S.forall_two_mul_le_dist_iff_injOn_ball p ε

/-- The injectivity radius at the image of `p` is at most half the distance by which an element
of the group other than the identity moves `p`. -/
theorem injectivityRadius_proj_le (S : CompleteStructure X) (p : UpperHalfSpace)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) (hγ1 : γ ≠ 1) :
    injectivityRadius S (S.proj p) ≤ ENNReal.ofReal (dist p (γ p) / 2) :=
  iInf_le (fun a : {a : UpperHalfSpace × UpperHalfSpace //
      S.proj a.1 = S.proj p ∧ S.proj a.2 = S.proj p ∧ a.1 ≠ a.2} =>
        ENNReal.ofReal (dist a.1.1 a.1.2 / 2))
    ⟨(p, γ p), rfl, S.proj_apply_of_mem hγ p, fun h => hγ1 (S.free γ hγ p h.symm)⟩

/-- The injectivity radius is infinite at some point only if the group is trivial, and then it
is infinite at every point: hyperbolic 3-space itself. -/
theorem injectivityRadius_eq_top_iff (S : CompleteStructure X) (x : X) :
    injectivityRadius S x = ⊤ ↔ S.Γ = ⊥ := by
  obtain ⟨p, rfl⟩ := S.proj_surj x
  constructor
  · intro h
    rw [Subgroup.eq_bot_iff_forall]
    intro γ hγ
    by_contra hγ1
    have := S.injectivityRadius_proj_le p hγ hγ1
    rw [h, top_le_iff] at this
    exact ENNReal.ofReal_ne_top this
  · intro h
    unfold injectivityRadius
    rw [iInf_eq_top]
    rintro ⟨⟨a, b⟩, ha, hb, hab⟩
    exfalso
    obtain ⟨γ, hγ, hγb⟩ := S.proj_eq_iff_exists_mem.1 (ha.trans hb.symm)
    rw [h, Subgroup.mem_bot] at hγ
    subst hγ
    exact hab hγb

/-- The injectivity radius is positive at every point. -/
theorem injectivityRadius_pos (S : CompleteStructure X) (x : X) : 0 < injectivityRadius S x := by
  obtain ⟨p, rfl⟩ := S.proj_surj x
  obtain ⟨ρ, hρ, h⟩ := S.exists_pos_forall_two_mul_le_dist p
  have h1 : S.proj p ∈ thickPart S ρ := (S.proj_mem_thickPart_iff p ρ).2 h
  exact (ENNReal.ofReal_pos.2 hρ).trans_le h1

/-- The thick parts exhaust the manifold: every point is in the `ε`-thick part for some
`ε > 0`. -/
theorem exists_pos_mem_thickPart (S : CompleteStructure X) (x : X) :
    ∃ ε : ℝ, 0 < ε ∧ x ∈ thickPart S ε := by
  obtain ⟨p, rfl⟩ := S.proj_surj x
  obtain ⟨ρ, hρ, h⟩ := S.exists_pos_forall_two_mul_le_dist p
  exact ⟨ρ, hρ, (S.proj_mem_thickPart_iff p ρ).2 h⟩

/-- The thick parts shrink as `ε` grows. -/
theorem thickPart_anti (S : CompleteStructure X) {ε ε' : ℝ} (h : ε ≤ ε') :
    thickPart S ε' ⊆ thickPart S ε := fun _ hx =>
  (ENNReal.ofReal_le_ofReal h).trans hx

/-- For `ε ≤ 0` the `ε`-thick part is the whole manifold. -/
theorem thickPart_of_nonpos (S : CompleteStructure X) {ε : ℝ} (h : ε ≤ 0) :
    thickPart S ε = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  show ENNReal.ofReal ε ≤ _
  rw [ENNReal.ofReal_of_nonpos h]
  exact zero_le

/-- In hyperbolic 3-space itself, the manifold of a trivial group, every thick part is the whole
manifold. -/
theorem thickPart_of_Γ_eq_bot (S : CompleteStructure X) (h : S.Γ = ⊥) (ε : ℝ) :
    thickPart S ε = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  show ENNReal.ofReal ε ≤ _
  rw [(S.injectivityRadius_eq_top_iff x).2 h]
  exact le_top

/-- The thick part is closed. -/
theorem isClosed_thickPart (S : CompleteStructure X) (ε : ℝ) : IsClosed (thickPart S ε) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨p, rfl⟩ := S.proj_surj x
  rw [Set.mem_compl_iff, proj_mem_thickPart_iff] at hx
  push Not at hx
  obtain ⟨γ, hγ, hγ1, hlt⟩ := hx
  refine ⟨S.proj '' Metric.ball p ((2 * ε - dist p (γ p)) / 2), ?_,
    S.proj_isOpenMap _ Metric.isOpen_ball, ⟨p, Metric.mem_ball_self (by linarith), rfl⟩⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [Set.mem_compl_iff, proj_mem_thickPart_iff]
  intro h
  have h1 := h γ hγ hγ1
  have h2 : dist q (γ q) ≤ dist q p + dist p (γ p) + dist (γ p) (γ q) := dist_triangle4 _ _ _ _
  rw [γ.dist_eq, dist_comm p q] at h2
  rw [Metric.mem_ball] at hq
  linarith

/-- In a manifold of finite volume the injectivity radius is bounded: a ball of hyperbolic
3-space whose volume exceeds the volume of the manifold does not embed, so that the `ε`-thick
part is empty when `ε` is the radius of such a ball. -/
theorem thickPart_eq_empty_of_volume_lt (S : CompleteStructure X) {ε : ℝ}
    (h : S.volume < MeasureTheory.volume (Metric.ball (UpperHalfSpace.mk 0 1 one_pos) ε)) :
    thickPart S ε = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨p, rfl⟩ := S.proj_surj x
  have h1 := S.volume_ball_le_volume ((S.proj_mem_thickPart_iff p ε).1 hx)
  rw [UpperHalfSpace.volume_ball_eq p (UpperHalfSpace.mk 0 1 one_pos) ε] at h1
  exact absurd h1 (not_le.2 h)

/-- In a manifold of finite volume the thick parts are empty from some `ε` on. -/
theorem exists_forall_thickPart_eq_empty (S : CompleteStructure X) (h : S.volume < ⊤) :
    ∃ ε₀ : ℝ, ∀ ε : ℝ, ε₀ ≤ ε → thickPart S ε = ∅ := by
  obtain ⟨r, hr⟩ := UpperHalfSpace.exists_lt_volume_ball (UpperHalfSpace.mk 0 1 one_pos) h
  refine ⟨r, fun ε hε => ?_⟩
  have h1 := S.thickPart_anti hε
  rw [S.thickPart_eq_empty_of_volume_lt hr] at h1
  exact Set.subset_empty_iff.1 h1

/-- The thick part of a rank one cusp: in the orbit space of the translation by `1`, the image of
a point of height `t` is in the `ε`-thick part exactly when `t sinh ε ≤ 1 / 2`. The thick part
is the part below the horosphere of height `1 / (2 sinh ε)`. -/
theorem proj_mem_thickPart_rankOneModel_iff (p : UpperHalfSpace) (ε : ℝ) :
    rankOneModel.proj p ∈ thickPart rankOneModel ε ↔ p.t * Real.sinh ε ≤ 1 / 2 := by
  rw [proj_mem_thickPart_iff]
  exact forall_mem_zpowers_translation_two_mul_le_dist_iff p ε

/-- The injectivity radius of a rank one cusp: in the orbit space of the translation by `1`, the
injectivity radius at the image of a point of height `t` is `arsinh (1 / (2 t))`. -/
theorem injectivityRadius_rankOneModel (p : UpperHalfSpace) :
    injectivityRadius rankOneModel (rankOneModel.proj p) =
      ENNReal.ofReal (Real.arsinh (1 / (2 * p.t))) := by
  have ht := p.t_pos
  have key : ∀ ε : ℝ, ENNReal.ofReal ε ≤ injectivityRadius rankOneModel (rankOneModel.proj p) ↔
      ε ≤ Real.arsinh (1 / (2 * p.t)) := by
    intro ε
    have h1 := proj_mem_thickPart_rankOneModel_iff p ε
    rw [show (rankOneModel.proj p ∈ thickPart rankOneModel ε) =
      (ENNReal.ofReal ε ≤ injectivityRadius rankOneModel (rankOneModel.proj p)) from rfl] at h1
    rw [h1]
    constructor
    · intro h
      rw [← Real.sinh_le_sinh, Real.sinh_arsinh, le_div_iff₀ (by positivity)]
      linarith
    · intro h
      have h2 := Real.sinh_le_sinh.2 h
      rw [Real.sinh_arsinh, le_div_iff₀ (by positivity)] at h2
      linarith
  have hne : injectivityRadius rankOneModel (rankOneModel.proj p) ≠ ⊤ := by
    rw [Ne, injectivityRadius_eq_top_iff]
    intro h
    have h1 : translation 1 ∈ (⊥ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) := by
      rw [← h]
      exact Subgroup.mem_zpowers _
    rw [Subgroup.mem_bot] at h1
    have h2 := congrArg (fun γ : UpperHalfSpace ≃ᵢ UpperHalfSpace => (γ p).z) h1
    simp only [translation_apply_z] at h2
    have h3 : p.z + 1 = p.z := h2
    simp at h3
  refine le_antisymm ?_ ((key _).2 le_rfl)
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal ((key _).1 (by rw [ENNReal.ofReal_toReal hne]))

/-- The injectivity radius is invariant under isometries: a bijection between two complete
hyperbolic manifolds that preserves their distance functions preserves the injectivity radius. -/
theorem injectivityRadius_eq_of_isometry (S : CompleteStructure X) (T : CompleteStructure Y)
    (e : X ≃ Y) (he : ∀ x y, T.manifoldDist (e x) (e y) = S.manifoldDist x y) (x : X) :
    injectivityRadius T (e x) = injectivityRadius S x := by
  obtain ⟨g, hg⟩ := S.exists_isometryEquiv_proj_comp_eq T he e.surjective
  have hiff : ∀ q, T.proj (g q) = e x ↔ S.proj q = x := fun q => by
    rw [hg, e.injective.eq_iff]
  unfold injectivityRadius
  refine (Equiv.iInf_congr (?_ : {a : UpperHalfSpace × UpperHalfSpace //
      S.proj a.1 = x ∧ S.proj a.2 = x ∧ a.1 ≠ a.2} ≃ {a : UpperHalfSpace × UpperHalfSpace //
      T.proj a.1 = e x ∧ T.proj a.2 = e x ∧ a.1 ≠ a.2}) ?_).symm
  · exact
      { toFun := fun a => ⟨(g a.1.1, g a.1.2), (hiff _).2 a.2.1, (hiff _).2 a.2.2.1,
          fun h => a.2.2.2 (g.injective h)⟩
        invFun := fun a => ⟨(g⁻¹ a.1.1, g⁻¹ a.1.2),
          (hiff _).1 (by rw [IsometryEquiv.apply_inv_self]; exact a.2.1),
          (hiff _).1 (by rw [IsometryEquiv.apply_inv_self]; exact a.2.2.1),
          fun h => a.2.2.2 (g⁻¹.injective h)⟩
        left_inv := fun a => by
          ext <;> exact IsometryEquiv.inv_apply_self g _
        right_inv := fun a => by
          ext <;> exact IsometryEquiv.apply_inv_self g _ }
  · intro a
    show ENNReal.ofReal (dist (g a.1.1) (g a.1.2) / 2) = ENNReal.ofReal (dist a.1.1 a.1.2 / 2)
    rw [g.dist_eq]

/-- An isometry maps the thick part onto the thick part. -/
theorem image_thickPart_of_isometry (S : CompleteStructure X) (T : CompleteStructure Y)
    (e : X ≃ Y) (he : ∀ x y, T.manifoldDist (e x) (e y) = S.manifoldDist x y) (ε : ℝ) :
    e '' thickPart S ε = thickPart T ε := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show ENNReal.ofReal ε ≤ _
    rw [S.injectivityRadius_eq_of_isometry T e he]
    exact hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    show ENNReal.ofReal ε ≤ _
    rw [← S.injectivityRadius_eq_of_isometry T e he, e.apply_symm_apply]
    exact hy

/-! ### Smooth maps between complete hyperbolic manifolds -/

/-- A map that is covered by a map of hyperbolic 3-space which is smooth at every point is
smooth on every set. -/
theorem smoothOn_of_forall_smoothAt (S : CompleteStructure X) (T : CompleteStructure Y)
    {f : X → Y} {F : UpperHalfSpace → UpperHalfSpace} (hF : ∀ q, SmoothAt F q)
    (h : ∀ q, T.proj (F q) = f (S.proj q)) (A : Set X) : SmoothOn S T f A := fun _ _ =>
  ⟨F, Eventually.of_forall hF, Eventually.of_forall fun q _ => h q⟩

/-- The identity of a complete hyperbolic manifold is smooth on every set. -/
theorem smoothOn_id (S : CompleteStructure X) (A : Set X) : SmoothOn S S id A :=
  S.smoothOn_of_forall_smoothAt S smoothAt_id (fun _ => rfl) A

/-- A map that is covered by an isometry of hyperbolic 3-space is smooth on every set. -/
theorem smoothOn_of_isometryEquiv (S : CompleteStructure X) (T : CompleteStructure Y) {f : X → Y}
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (h : ∀ q, T.proj (g q) = f (S.proj q)) (A : Set X) :
    SmoothOn S T f A :=
  S.smoothOn_of_forall_smoothAt T (smoothAt_isometryEquiv g) h A

/-- A map that is smooth on a set is smooth on its subsets. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.SmoothOn.mono
    {S : CompleteStructure X} {T : CompleteStructure Y} {f : X → Y}
    {A B : Set X} (h : SmoothOn S T f B) (hAB : A ⊆ B) : SmoothOn S T f A := fun p hp => by
  obtain ⟨F, hF, hcov⟩ := h p (hAB hp)
  exact ⟨F, hF, hcov.mono fun q hq hqA => hq (hAB hqA)⟩

/-- Smoothness on a set depends only on the values of the map on the set. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.SmoothOn.congr
    {S : CompleteStructure X} {T : CompleteStructure Y} {f f' : X → Y}
    {A : Set X} (h : SmoothOn S T f A) (hf : Set.EqOn f' f A) : SmoothOn S T f' A := fun p hp => by
  obtain ⟨F, hF, hcov⟩ := h p hp
  exact ⟨F, hF, hcov.mono fun q hq hqA => (hq hqA).trans (hf hqA).symm⟩

/-- A composite of smooth maps is smooth: if `f` is smooth on `A` and maps it into `B`, and `f'`
is smooth on `B`, then `f' ∘ f` is smooth on `A`. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.SmoothOn.comp
    {S : CompleteStructure X} {T : CompleteStructure Y}
    {R : CompleteStructure Z} {f : X → Y} {f' : Y → Z} {A : Set X} {B : Set Y}
    (h' : SmoothOn T R f' B) (h : SmoothOn S T f A) (hAB : Set.MapsTo f A B) :
    SmoothOn S R (f' ∘ f) A := fun p hp => by
  obtain ⟨F, hF, hcov⟩ := h p hp
  have hFp : T.proj (F p) = f (S.proj p) := hcov.self_of_nhds hp
  obtain ⟨F', hF', hcov'⟩ := h' (F p) (by rw [hFp]; exact hAB hp)
  have hc : ContinuousAt F p := hF.self_of_nhds.continuousAt
  refine ⟨F' ∘ F, ?_, ?_⟩
  · filter_upwards [hF, hc.eventually hF'] with q hq hq'
    exact hq'.comp hq
  · filter_upwards [hcov, hc.eventually hcov'] with q hq hq' hqA
    have e := hq hqA
    rw [Function.comp_apply, Function.comp_apply, ← e]
    exact hq' (by rw [e]; exact hAB hqA)

/-- A map that is smooth on a set is continuous on the set. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.SmoothOn.continuousOn
    {S : CompleteStructure X} {T : CompleteStructure Y} {f : X → Y}
    {A : Set X} (h : SmoothOn S T f A) : ContinuousOn f A := by
  intro x hx
  obtain ⟨p, rfl⟩ := S.proj_surj x
  obtain ⟨F, hF, hcov⟩ := h p hx
  have hc : ContinuousAt (fun q => T.proj (F q)) p :=
    ContinuousAt.comp (g := T.proj) T.proj_continuous.continuousAt hF.self_of_nhds.continuousAt
  have hmap : 𝓝 (S.proj p) = map S.proj (𝓝 p) :=
    (S.proj_isOpenMap.map_nhds_eq S.proj_continuous.continuousAt).symm
  rw [ContinuousWithinAt, nhdsWithin, hmap]
  intro U hU
  rw [← hcov.self_of_nhds hx] at hU
  have h1 : ∀ᶠ q in 𝓝 p, T.proj (F q) ∈ U := hc hU
  have h2 : ∀ᶠ y in map S.proj (𝓝 p), y ∈ A → f y ∈ U := by
    rw [eventually_map]
    filter_upwards [h1, hcov] with q hq hq' hqA
    rw [← hq' hqA]
    exact hq
  rw [mem_map, mem_inf_principal]
  exact h2

/-- Smooth maps of hyperbolic 3-space itself: between two manifolds with trivial groups, a map
is smooth on an open set exactly when the map of hyperbolic 3-space that covers it is smooth at
the points over the set. -/
theorem smoothOn_iff_of_Γ_eq_bot (S : CompleteStructure X) (T : CompleteStructure Y)
    (hT : T.Γ = ⊥) {f : X → Y} {F : UpperHalfSpace → UpperHalfSpace}
    (h : ∀ q, T.proj (F q) = f (S.proj q)) {U : Set X} (hU : IsOpen U) :
    SmoothOn S T f U ↔ ∀ p, S.proj p ∈ U → SmoothAt F p := by
  have hinj : Function.Injective T.proj := fun a b hab => by
    obtain ⟨γ, hγ, rfl⟩ := T.proj_eq_iff_exists_mem.1 hab
    rw [hT, Subgroup.mem_bot] at hγ
    rw [hγ]
    rfl
  have hUp : ∀ p, S.proj p ∈ U → ∀ᶠ q in 𝓝 p, S.proj q ∈ U := fun p hp =>
    S.proj_continuous.continuousAt (hU.mem_nhds hp)
  constructor
  · intro hs p hp
    obtain ⟨F', hF', hcov⟩ := hs p hp
    refine hF'.self_of_nhds.congr ?_
    filter_upwards [hcov, hUp p hp] with q hq hqU
    exact hinj ((h q).trans (hq hqU).symm)
  · intro hs p hp
    refine ⟨F, ?_, Eventually.of_forall fun q _ => h q⟩
    filter_upwards [hUp p hp] with q hq
    exact hs q hq

/-- A map with a corner is not smooth: between two manifolds with trivial groups, a map covered
by `(z, t) ↦ (|re z|, t)` is not smooth on the whole manifold. -/
theorem not_smoothOn_abs (S : CompleteStructure X) (T : CompleteStructure Y) (hT : T.Γ = ⊥)
    {f : X → Y} (h : ∀ q : UpperHalfSpace,
      T.proj (UpperHalfSpace.mk (|q.z.re| : ℝ) q.t q.t_pos) = f (S.proj q)) :
    ¬ SmoothOn S T f Set.univ := fun hs =>
  not_smoothAt_abs
    ((S.smoothOn_iff_of_Γ_eq_bot T hT h isOpen_univ).1 hs _ (Set.mem_univ _))

/-! ### Diffeomorphisms between subsets -/

/-- The identity restricts to a diffeomorphism of every subset onto itself. -/
theorem isDiffeomorphOn_id (S : CompleteStructure X) (A : Set X) : IsDiffeomorphOn S S id A A :=
  ⟨Set.bijOn_id A, S.smoothOn_id A, id, fun _ _ => rfl, S.smoothOn_id A⟩

/-- A bijection between two manifolds that is covered by an isometry of hyperbolic 3-space
restricts to a diffeomorphism from every subset onto its image. -/
theorem isDiffeomorphOn_of_isometryEquiv (S : CompleteStructure X) (T : CompleteStructure Y)
    (e : X ≃ Y) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (h : ∀ q, T.proj (g q) = e (S.proj q))
    (A : Set X) : IsDiffeomorphOn S T e A (e '' A) := by
  refine ⟨e.injective.injOn.bijOn_image, S.smoothOn_of_isometryEquiv T g h A, e.symm,
    fun x _ => e.symm_apply_apply x, T.smoothOn_of_isometryEquiv S g⁻¹ (fun q => ?_) _⟩
  rw [Equiv.eq_symm_apply, ← h, IsometryEquiv.apply_inv_self]

/-- The inverse of a diffeomorphism between subsets is a diffeomorphism. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.IsDiffeomorphOn.symm
    {S : CompleteStructure X} {T : CompleteStructure Y} {f : X → Y}
    {A : Set X} {B : Set Y} (h : IsDiffeomorphOn S T f A B) :
    ∃ g : Y → X, IsDiffeomorphOn T S g B A ∧ Set.LeftInvOn g f A ∧ Set.RightInvOn g f B := by
  obtain ⟨hbij, hf, g, hg, hgs⟩ := h
  have hr : Set.RightInvOn g f B := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
    rw [hg hx]
  have hmaps : Set.MapsTo g B A := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
    rw [hg hx]
    exact hx
  exact ⟨g, ⟨⟨hmaps, hr.injOn, fun x hx => ⟨f x, hbij.mapsTo hx, hg hx⟩⟩, hgs, f, hr, hf⟩, hg, hr⟩

/-- A composite of diffeomorphisms between subsets is a diffeomorphism. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.IsDiffeomorphOn.comp
    {S : CompleteStructure X} {T : CompleteStructure Y}
    {R : CompleteStructure Z} {f : X → Y} {f' : Y → Z} {A : Set X} {B : Set Y} {C : Set Z}
    (h' : IsDiffeomorphOn T R f' B C) (h : IsDiffeomorphOn S T f A B) :
    IsDiffeomorphOn S R (f' ∘ f) A C := by
  obtain ⟨hbij, hf, g, hg, hgs⟩ := h
  obtain ⟨hbij', hf', g', hg', hgs'⟩ := h'
  refine ⟨hbij'.comp hbij, hf'.comp hf hbij.mapsTo, g ∘ g', fun x hx => ?_,
    hgs.comp hgs' fun z hz => ?_⟩
  · show g (g' (f' (f x))) = x
    rw [hg' (hbij.mapsTo hx), hg hx]
  · obtain ⟨y, hy, rfl⟩ := hbij'.surjOn hz
    rw [hg' hy]
    exact hy

/-- A diffeomorphism between subsets restricts to a diffeomorphism from each smaller subset onto
its image. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.IsDiffeomorphOn.mono
    {S : CompleteStructure X} {T : CompleteStructure Y} {f : X → Y}
    {A A' : Set X} {B : Set Y} (h : IsDiffeomorphOn S T f A B) (hA : A' ⊆ A) :
    IsDiffeomorphOn S T f A' (f '' A') := by
  obtain ⟨hbij, hf, g, hg, hgs⟩ := h
  exact ⟨(hbij.injOn.mono hA).bijOn_image, hf.mono hA, g, hg.mono hA,
    hgs.mono ((Set.image_mono hA).trans hbij.image_eq.subset)⟩

/-- A diffeomorphism between subsets is a homeomorphism between them. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.IsDiffeomorphOn.nonempty_homeomorph
    {S : CompleteStructure X} {T : CompleteStructure Y}
    {f : X → Y} {A : Set X} {B : Set Y} (h : IsDiffeomorphOn S T f A B) : Nonempty (A ≃ₜ B) := by
  obtain ⟨g, hg, hl, hr⟩ := h.symm
  exact ⟨{ toFun := fun x => ⟨f x, h.1.mapsTo x.2⟩
           invFun := fun y => ⟨g y, hg.1.mapsTo y.2⟩
           left_inv := fun x => Subtype.ext (hl x.2)
           right_inv := fun y => Subtype.ext (hr y.2)
           continuous_toFun := (h.2.1.continuousOn.domRestrict).subtype_mk _
           continuous_invFun := (hg.2.1.continuousOn.domRestrict).subtype_mk _ }⟩

/-- A smooth injection whose inverse is not smooth is no diffeomorphism: between two manifolds
with trivial groups, a map covered by `(x + i y, t) ↦ (x ^ 3 + i y, t)` is smooth on the whole
manifold and injective, and it is not a diffeomorphism from the whole manifold onto any set. -/
theorem not_isDiffeomorphOn_cube (S : CompleteStructure X) (T : CompleteStructure Y)
    (hS : S.Γ = ⊥) (hT : T.Γ = ⊥) {f : X → Y}
    (h : ∀ q : UpperHalfSpace,
      T.proj (UpperHalfSpace.mk ⟨q.z.re ^ 3, q.z.im⟩ q.t q.t_pos) = f (S.proj q)) :
    SmoothOn S T f Set.univ ∧ Function.Injective f ∧
      ∀ B : Set Y, ¬ IsDiffeomorphOn S T f Set.univ B := by
  have hSinj : Function.Injective S.proj := fun a b hab => by
    obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hab
    rw [hS, Subgroup.mem_bot] at hγ
    rw [hγ]
    rfl
  have hTinj : Function.Injective T.proj := fun a b hab => by
    obtain ⟨γ, hγ, rfl⟩ := T.proj_eq_iff_exists_mem.1 hab
    rw [hT, Subgroup.mem_bot] at hγ
    rw [hγ]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · refine S.smoothOn_of_forall_smoothAt T (fun q => ?_) h Set.univ
    refine ⟨fun v : ℂ × ℝ => (Complex.equivRealProdCLM.symm (v.1.re ^ 3, v.1.im), v.2), ?_,
      Eventually.of_forall fun u => rfl⟩
    exact ContDiff.contDiffAt ((Complex.equivRealProdCLM.symm.contDiff.comp
      (((Complex.reCLM.contDiff.comp contDiff_fst).pow 3).prodMk
        (Complex.imCLM.contDiff.comp contDiff_fst))).prodMk contDiff_snd)
  · intro x y hxy
    obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨q, rfl⟩ := S.proj_surj y
    rw [← h, ← h] at hxy
    have h1 := hTinj hxy
    have hz := congrArg UpperHalfSpace.z h1
    have ht := congrArg UpperHalfSpace.t h1
    simp only [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t] at hz ht
    have hre : p.z.re ^ 3 = q.z.re ^ 3 := (Complex.ext_iff.1 hz).1
    have him : p.z.im = q.z.im := (Complex.ext_iff.1 hz).2
    have hre' : p.z.re = q.z.re := (Odd.strictMono_pow (by decide : Odd 3)).injective hre
    rw [UpperHalfSpace.ext (Complex.ext hre' him) ht]
  · rintro B ⟨hbij, -, g, hg, hgs⟩
    have hc : ∀ s : ℝ, T.proj (UpperHalfSpace.mk ((s ^ 3 : ℝ) : ℂ) 1 one_pos) =
        f (S.proj (UpperHalfSpace.mk (s : ℂ) 1 one_pos)) := fun s => by
      rw [← h]
      rfl
    have hp0 : T.proj (UpperHalfSpace.mk 0 1 one_pos) ∈ B := by
      have h0 := hc 0
      rw [show ((((0 : ℝ) ^ 3 : ℝ) : ℂ)) = 0 by norm_num, Complex.ofReal_zero] at h0
      rw [h0]
      exact hbij.mapsTo (Set.mem_univ _)
    obtain ⟨F', hF', hcov'⟩ := hgs _ hp0
    obtain ⟨G', hG', hFG'⟩ := hF'.self_of_nhds
    have hcont : Tendsto (fun s : ℝ => UpperHalfSpace.mk ((s ^ 3 : ℝ) : ℂ) 1 one_pos) (𝓝 0)
        (𝓝 (UpperHalfSpace.mk 0 1 one_pos)) := by
      rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.tendsto_nhds_iff]
      have h0 : Continuous fun s : ℝ => ((((s ^ 3 : ℝ) : ℂ)), (1 : ℝ)) :=
        (Complex.continuous_ofReal.comp (continuous_pow 3)).prodMk continuous_const
      have h1 := h0.tendsto 0
      rw [show ((((0 : ℝ) ^ 3 : ℝ) : ℂ)) = 0 by norm_num] at h1
      exact h1
    have hev : ∀ᶠ s : ℝ in 𝓝 0, G' ((((s ^ 3 : ℝ) : ℂ)), (1 : ℝ)) = ((s : ℂ), (1 : ℝ)) := by
      filter_upwards [hcont.eventually hcov', hcont.eventually hFG'] with s hs hs'
      have h1 := hs (by rw [hc s]; exact hbij.mapsTo (Set.mem_univ _))
      rw [hc s, hg (Set.mem_univ _)] at h1
      have h2 := hSinj h1
      rw [h2] at hs'
      exact hs'.symm
    have hGd : DifferentiableAt ℝ G' ((0 : ℂ), (1 : ℝ)) := hG'.differentiableAt (by simp)
    have hcurve : DifferentiableAt ℝ (fun r : ℝ => (((r : ℝ) : ℂ), (1 : ℝ))) 0 :=
      (Complex.ofRealCLM.differentiableAt).prodMk (differentiableAt_const _)
    have hφ : DifferentiableAt ℝ (fun v : ℂ × ℝ => v.1.re) (G' ((0 : ℂ), (1 : ℝ))) :=
      Complex.reCLM.differentiableAt.comp _ differentiableAt_fst
    have hdiff : DifferentiableAt ℝ (fun r : ℝ => (G' (((r : ℝ) : ℂ), (1 : ℝ))).1.re) 0 := by
      have h1 : DifferentiableAt ℝ (fun r : ℝ => G' (((r : ℝ) : ℂ), (1 : ℝ))) 0 :=
        DifferentiableAt.comp (g := G') (f := fun r : ℝ => (((r : ℝ) : ℂ), (1 : ℝ))) (0 : ℝ)
          (by simp only [Complex.ofReal_zero]; exact hGd) hcurve
      exact DifferentiableAt.comp (g := fun v : ℂ × ℝ => v.1.re)
        (f := fun r : ℝ => G' (((r : ℝ) : ℂ), (1 : ℝ))) (0 : ℝ)
        (by simp only [Complex.ofReal_zero]; exact hφ) h1
    have hh := hdiff.hasDerivAt
    have hpow : HasDerivAt (fun s : ℝ => s ^ 3) 0 0 := by
      have h3 := hasDerivAt_pow 3 (0 : ℝ)
      simpa using h3
    have hcomp : HasDerivAt
        ((fun r : ℝ => (G' (((r : ℝ) : ℂ), (1 : ℝ))).1.re) ∘ fun s : ℝ => s ^ 3)
        (deriv (fun r : ℝ => (G' (((r : ℝ) : ℂ), (1 : ℝ))).1.re) 0 * 0) 0 :=
      HasDerivAt.comp (0 : ℝ) (by simpa using hh) hpow
    have hid : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
    have hev' : (fun s : ℝ => s) =ᶠ[𝓝 0]
        ((fun r : ℝ => (G' (((r : ℝ) : ℂ), (1 : ℝ))).1.re) ∘ fun s : ℝ => s ^ 3) := by
      filter_upwards [hev] with s hs
      simp only [Function.comp_apply]
      rw [hs]
      simp
    have h1 := (hcomp.congr_of_eventuallyEq hev').unique hid
    simp at h1

/-! ### Bilipschitz maps -/

/-- A map that preserves the distance functions is `1`-bilipschitz on every set. -/
theorem isBilipschitzOn_of_isometry (S : CompleteStructure X) (T : CompleteStructure Y)
    {f : X → Y} (hf : ∀ x y, T.manifoldDist (f x) (f y) = S.manifoldDist x y) (A : Set X) :
    IsBilipschitzOn S T 1 f A := fun x _ y _ => by
  rw [hf, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- A `K`-bilipschitz map is `K'`-bilipschitz for every `K' ≥ K`. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.IsBilipschitzOn.mono_const
    {S : CompleteStructure X} {T : CompleteStructure Y} {K K' : ℝ}
    {f : X → Y} {A : Set X} (h : IsBilipschitzOn S T K f A) (hK : K ≤ K') :
    IsBilipschitzOn S T K' f A := fun x hx y hy =>
  ⟨(h x hx y hy).1.trans (mul_le_mul_of_nonneg_right hK (S.manifoldDist_nonneg x y)),
    (h x hx y hy).2.trans (mul_le_mul_of_nonneg_right hK (T.manifoldDist_nonneg _ _))⟩

/-- A bilipschitz map is injective on the set. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.IsBilipschitzOn.injOn
    {S : CompleteStructure X} {T : CompleteStructure Y} {K : ℝ}
    {f : X → Y} {A : Set X} (h : IsBilipschitzOn S T K f A) : Set.InjOn f A := by
  intro x hx y hy hxy
  have h1 := (h x hx y hy).2
  rw [hxy, T.manifoldDist_eq_zero.2 rfl, mul_zero] at h1
  exact S.manifoldDist_eq_zero.1 (le_antisymm h1 (S.manifoldDist_nonneg x y))

/-- The factor of a bilipschitz map is at least `1`, unless the set has at most one point. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.IsBilipschitzOn.one_le
    {S : CompleteStructure X} {T : CompleteStructure Y} {K : ℝ}
    {f : X → Y} {A : Set X} (h : IsBilipschitzOn S T K f A) {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) : 1 ≤ K := by
  by_contra hK
  rw [not_le] at hK
  obtain ⟨h1, h2⟩ := h x hx y hy
  have hS := S.manifoldDist_nonneg x y
  have hT := T.manifoldDist_nonneg (f x) (f y)
  have h0 : S.manifoldDist x y = 0 := by
    rcases le_or_gt K 0 with hK0 | hK0
    · nlinarith
    · nlinarith
  exact hxy (S.manifoldDist_eq_zero.1 h0)

/-- The composite of a `K`-bilipschitz map and a `K'`-bilipschitz map is
`K' K`-bilipschitz. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.IsBilipschitzOn.comp
    {S : CompleteStructure X} {T : CompleteStructure Y}
    {R : CompleteStructure Z} {K K' : ℝ} {f : X → Y} {f' : Y → Z} {A : Set X} {B : Set Y}
    (h' : IsBilipschitzOn T R K' f' B) (h : IsBilipschitzOn S T K f A) (hAB : Set.MapsTo f A B)
    (hK : 0 ≤ K) (hK' : 0 ≤ K') : IsBilipschitzOn S R (K' * K) (f' ∘ f) A := by
  intro x hx y hy
  obtain ⟨h1, h2⟩ := h x hx y hy
  obtain ⟨h3, h4⟩ := h' (f x) (hAB hx) (f y) (hAB hy)
  constructor
  · calc R.manifoldDist (f' (f x)) (f' (f y)) ≤ K' * T.manifoldDist (f x) (f y) := h3
      _ ≤ K' * (K * S.manifoldDist x y) := mul_le_mul_of_nonneg_left h1 hK'
      _ = K' * K * S.manifoldDist x y := (mul_assoc _ _ _).symm
  · calc S.manifoldDist x y ≤ K * T.manifoldDist (f x) (f y) := h2
      _ ≤ K * (K' * R.manifoldDist (f' (f x)) (f' (f y))) := mul_le_mul_of_nonneg_left h4 hK
      _ = K' * K * R.manifoldDist (f' (f x)) (f' (f y)) := by ring

/-- A constant map is not bilipschitz: no constant map of the rank one cusp of the translation by
`1` to itself is `K`-bilipschitz on the whole manifold, whatever `K` is. -/
theorem not_isBilipschitzOn_const (K : ℝ)
    (y : MulAction.orbitRel.Quotient (Subgroup.zpowers (translation 1)) UpperHalfSpace) :
    ¬ IsBilipschitzOn rankOneModel rankOneModel K (fun _ => y) Set.univ := by
  intro h
  have h1 := h.injOn (Set.mem_univ (rankOneModel.proj (UpperHalfSpace.mk 0 1 one_pos)))
    (Set.mem_univ (rankOneModel.proj (UpperHalfSpace.mk 0 2 two_pos))) rfl
  obtain ⟨γ, hγ, hγp⟩ := rankOneModel.proj_eq_iff_exists_mem.1 h1
  obtain ⟨n, hn⟩ := mem_zpowers_translation_iff.1 hγ
  rw [hn] at hγp
  have h2 := congrArg UpperHalfSpace.t hγp
  simp only [UpperHalfSpace.mk_t] at h2
  norm_num at h2

/-- Two points of different heights have different images in the rank one cusp of the
translation by `1`. -/
theorem proj_rankOneModel_ne {p q : UpperHalfSpace} (h : p.t ≠ q.t) :
    rankOneModel.proj p ≠ rankOneModel.proj q := by
  intro heq
  obtain ⟨γ, hγ, hγp⟩ := rankOneModel.proj_eq_iff_exists_mem.1 heq
  obtain ⟨n, hn⟩ := mem_zpowers_translation_iff.1 hγ
  rw [hn] at hγp
  exact h (by rw [← hγp, UpperHalfSpace.mk_t])

/-- The identity of the rank one cusp of the translation by `1` is `K`-bilipschitz on the whole
manifold exactly when `K ≥ 1`. -/
theorem isBilipschitzOn_id_rankOneModel_iff (K : ℝ) :
    IsBilipschitzOn rankOneModel rankOneModel K id Set.univ ↔ 1 ≤ K := by
  constructor
  · intro h
    exact h.one_le (Set.mem_univ (rankOneModel.proj (UpperHalfSpace.mk 0 1 one_pos)))
      (Set.mem_univ (rankOneModel.proj (UpperHalfSpace.mk 0 2 two_pos)))
      (proj_rankOneModel_ne (by rw [UpperHalfSpace.mk_t, UpperHalfSpace.mk_t]; norm_num))
  · intro h
    exact (rankOneModel.isBilipschitzOn_of_isometry rankOneModel (f := id) (fun _ _ => rfl)
      Set.univ).mono_const h

/-- The factor of a bilipschitz map, in an example: a map that sends the point at height `e ^ s`
of the vertical line over `0` in hyperbolic 3-space to the point at height `e ^ (2 s)` doubles
the distances along the line, and it is `K`-bilipschitz on the line exactly when `K ≥ 2`. -/
theorem isBilipschitzOn_axis_iff (S : CompleteStructure X) (T : CompleteStructure Y)
    (hS : S.Γ = ⊥) (hT : T.Γ = ⊥) {f : X → Y}
    (hf : ∀ s : ℝ, f (S.proj (Geodesic.axisPoint s)) = T.proj (Geodesic.axisPoint (2 * s)))
    (K : ℝ) :
    IsBilipschitzOn S T K f (S.proj '' Set.range Geodesic.axisPoint) ↔ 2 ≤ K := by
  have hd : ∀ s s' : ℝ, S.manifoldDist (S.proj (Geodesic.axisPoint s))
      (S.proj (Geodesic.axisPoint s')) = |s - s'| := fun s s' => by
    rw [S.manifoldDist_proj_proj_of_eq_bot hS, Geodesic.dist_axisPoint]
  have hd' : ∀ s s' : ℝ, T.manifoldDist (f (S.proj (Geodesic.axisPoint s)))
      (f (S.proj (Geodesic.axisPoint s'))) = 2 * |s - s'| := fun s s' => by
    rw [hf, hf, T.manifoldDist_proj_proj_of_eq_bot hT, Geodesic.dist_axisPoint, ← mul_sub,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  constructor
  · intro h
    have h1 := (h _ ⟨_, ⟨1, rfl⟩, rfl⟩ _ ⟨_, ⟨0, rfl⟩, rfl⟩).1
    rw [hd, hd'] at h1
    norm_num at h1
    linarith
  · rintro hK _ ⟨_, ⟨s, rfl⟩, rfl⟩ _ ⟨_, ⟨s', rfl⟩, rfl⟩
    rw [hd, hd']
    have := abs_nonneg (s - s')
    constructor <;> nlinarith

/-! ### Nearness of complete hyperbolic manifolds -/

/-- Nearness holds only for positive `δ`. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.IsNear.pos
    {S : CompleteStructure X} {T : CompleteStructure Y} {δ : ℝ}
    (h : IsNear S T δ) : 0 < δ := by
  obtain ⟨ε, hε, hεδ, -⟩ := h
  linarith

/-- Every manifold is `δ`-near itself, for every `δ > 0`. -/
theorem isNear_refl (S : CompleteStructure X) {δ : ℝ} (hδ : 0 < δ) : IsNear S S δ :=
  ⟨δ, hδ, le_rfl, id, S.isDiffeomorphOn_id _,
    (S.isBilipschitzOn_of_isometry S (fun _ _ => rfl) _).mono_const (by linarith)⟩

/-- The rank one cusp of the translation by `1` is `δ`-near itself exactly when `δ > 0`. -/
theorem isNear_rankOneModel_self_iff (δ : ℝ) : IsNear rankOneModel rankOneModel δ ↔ 0 < δ :=
  ⟨IsNear.pos, rankOneModel.isNear_refl⟩

/-- Isometric manifolds are `δ`-near each other, for every `δ > 0`. -/
theorem isNear_of_isometry (S : CompleteStructure X) (T : CompleteStructure Y) (e : X ≃ Y)
    (he : ∀ x y, T.manifoldDist (e x) (e y) = S.manifoldDist x y) {δ : ℝ} (hδ : 0 < δ) :
    IsNear S T δ := by
  obtain ⟨g, hg⟩ := S.exists_isometryEquiv_proj_comp_eq T he e.surjective
  refine ⟨δ, hδ, le_rfl, e, ?_,
    (S.isBilipschitzOn_of_isometry T he _).mono_const (by linarith)⟩
  have h := S.isDiffeomorphOn_of_isometryEquiv T e g hg (thickPart S δ)
  rwa [S.image_thickPart_of_isometry T e he] at h

/-- Nearness is symmetric. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.IsNear.symm
    {S : CompleteStructure X} {T : CompleteStructure Y} {δ : ℝ}
    (h : IsNear S T δ) : IsNear T S δ := by
  obtain ⟨ε, hε, hεδ, f, hf, hK⟩ := h
  obtain ⟨g, hg, hl, hr⟩ := hf.symm
  refine ⟨ε, hε, hεδ, g, hg, fun y hy y' hy' => ?_⟩
  have h1 := hK (g y) (hg.1.mapsTo hy) (g y') (hg.1.mapsTo hy')
  rw [hr hy, hr hy'] at h1
  exact ⟨h1.2, h1.1⟩

/-- Nearness depends only on the isometry class of the first manifold. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.IsNear.of_isometry_left
    {S : CompleteStructure X} {T : CompleteStructure Y}
    {S' : CompleteStructure Z} {δ : ℝ} (h : IsNear S T δ) (e : Z ≃ X)
    (he : ∀ x y, S.manifoldDist (e x) (e y) = S'.manifoldDist x y) : IsNear S' T δ := by
  obtain ⟨ε, hε, hεδ, f, hf, hK⟩ := h
  obtain ⟨g, hg⟩ := S'.exists_isometryEquiv_proj_comp_eq S he e.surjective
  have h1 := S'.isDiffeomorphOn_of_isometryEquiv S e g hg (thickPart S' ε)
  rw [S'.image_thickPart_of_isometry S e he] at h1
  refine ⟨ε, hε, hεδ, f ∘ e, hf.comp h1, fun x hx y hy => ?_⟩
  have h2 := hK (e x) (h1.1.mapsTo hx) (e y) (h1.1.mapsTo hy)
  rw [he] at h2
  exact h2

/-- Nearness depends only on the isometry class of the second manifold. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.IsNear.of_isometry_right
    {S : CompleteStructure X} {T : CompleteStructure Y}
    {T' : CompleteStructure Z} {δ : ℝ} (h : IsNear S T δ) (e : Z ≃ Y)
    (he : ∀ x y, T.manifoldDist (e x) (e y) = T'.manifoldDist x y) : IsNear S T' δ :=
  (h.symm.of_isometry_left e he).symm

/-- Two manifolds whose `ε`-thick parts are both empty are `δ`-near for every `δ ≥ ε`: nearness
compares the manifolds only for small `δ`. -/
theorem isNear_of_thickPart_eq_empty (S : CompleteStructure X) (T : CompleteStructure Y)
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) (hS : thickPart S ε = ∅) (hT : thickPart T ε = ∅) :
    IsNear S T δ := by
  refine ⟨ε, hε, hεδ, fun _ => T.proj (UpperHalfSpace.mk 0 1 one_pos), ?_, ?_⟩
  · rw [hS, hT]
    exact ⟨Set.bijOn_empty_iff_left.2 rfl, fun p hp => absurd hp (Set.notMem_empty _),
      fun _ => S.proj (UpperHalfSpace.mk 0 1 one_pos), fun x hx => absurd hx (Set.notMem_empty _),
      fun p hp => absurd hp (Set.notMem_empty _)⟩
  · rw [hS]
    exact fun x hx => absurd hx (Set.notMem_empty _)

/-- Any two manifolds of finite volume are `δ`-near for all large `δ`. -/
theorem exists_forall_isNear_of_volume_lt_top (S : CompleteStructure X) (T : CompleteStructure Y)
    (hS : S.volume < ⊤) (hT : T.volume < ⊤) : ∃ δ₀ : ℝ, ∀ δ : ℝ, δ₀ ≤ δ → IsNear S T δ := by
  obtain ⟨ε₁, h₁⟩ := S.exists_forall_thickPart_eq_empty hS
  obtain ⟨ε₂, h₂⟩ := T.exists_forall_thickPart_eq_empty hT
  refine ⟨max (max ε₁ ε₂) 1, fun δ hδ => ?_⟩
  have h1 : (1 : ℝ) ≤ δ := (le_max_right _ _).trans hδ
  have h2 : ε₁ ≤ δ := ((le_max_left _ _).trans (le_max_left _ _)).trans hδ
  have h3 : ε₂ ≤ δ := ((le_max_right _ _).trans (le_max_left _ _)).trans hδ
  exact S.isNear_of_thickPart_eq_empty T (by linarith) le_rfl (h₁ δ h2) (h₂ δ h3)

/-- A manifold of finite volume is not near hyperbolic 3-space itself, for any `δ`: points of the
thick part of the first whose distances from each other are at least `2 ε` are centres of
disjoint embedded balls of radius `ε`, so that there are only finitely many of them, while
hyperbolic 3-space has infinitely many points that a bilipschitz bijection would pull back to
such points. -/
theorem not_isNear_of_volume_lt_top_of_Γ_eq_bot (S : CompleteStructure X)
    (T : CompleteStructure Y) (hS : S.volume < ⊤) (hT : T.Γ = ⊥) (δ : ℝ) : ¬ IsNear S T δ := by
  rintro ⟨ε, hε, hεδ, f, hf, hK⟩
  have hK1 : 0 < 1 + δ := by linarith
  have hpos : MeasureTheory.volume (Metric.ball (UpperHalfSpace.mk 0 1 one_pos) ε) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos _ ⟨_, Metric.mem_ball_self hε⟩).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hpos hS.ne
  have hsurj := hf.1.surjOn
  rw [T.thickPart_of_Γ_eq_bot hT] at hsurj
  choose x hx hfx using fun n : ℕ =>
    hsurj (Set.mem_univ (T.proj (Geodesic.axisPoint (n * (2 * (1 + δ) * ε)))))
  choose p hp using fun n : ℕ => S.proj_surj (x n)
  have hsep : ∀ n m : ℕ, n ≠ m → 2 * ε ≤ S.manifoldDist (x n) (x m) := by
    intro n m hnm
    have h1 := (hK (x n) (hx n) (x m) (hx m)).1
    rw [hfx, hfx, T.manifoldDist_proj_proj_of_eq_bot hT, Geodesic.dist_axisPoint] at h1
    have h2 : (1 : ℝ) ≤ |(n : ℝ) - m| := by
      have h0 : (n : ℤ) - m ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hnm)
      have := Int.one_le_abs h0
      exact_mod_cast this
    have h3 : |(n : ℝ) * (2 * (1 + δ) * ε) - m * (2 * (1 + δ) * ε)| =
        |(n : ℝ) - m| * (2 * (1 + δ) * ε) := by
      rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * (1 + δ) * ε)]
    rw [h3] at h1
    have h4 : 2 * (1 + δ) * ε ≤ |(n : ℝ) - m| * (2 * (1 + δ) * ε) :=
      le_mul_of_one_le_left (by positivity) h2
    have h5 : (1 + δ) * (2 * ε) ≤ (1 + δ) * S.manifoldDist (x n) (x m) := by linarith
    exact le_of_mul_le_mul_left h5 hK1
  have hthick : ∀ n, ∀ γ ∈ S.Γ, γ ≠ 1 → 2 * ε ≤ dist (p n) (γ (p n)) := fun n => by
    have h1 := hx n
    rw [← hp n] at h1
    exact (S.proj_mem_thickPart_iff (p n) ε).1 h1
  have hcross : ∀ n m : ℕ, ∀ γ ∈ S.Γ, ∀ a, a ∈ Metric.ball (p n) ε →
      γ a ∈ Metric.ball (p m) ε → n = m ∧ γ = 1 := by
    intro n m γ hγ a ha hγa
    rw [Metric.mem_ball] at ha hγa
    have hnm : n = m := by
      by_contra hnm
      have h1 := hsep n m hnm
      rw [← hp n, ← hp m] at h1
      have h2 := S.manifoldDist_proj_proj_le_of_mem (S.Γ.inv_mem hγ) (p n) (p m)
      have h3 : dist (p n) (γ⁻¹ (p m)) ≤ dist (p n) a + dist a (γ⁻¹ (p m)) := dist_triangle _ _ _
      have h4 : dist a (γ⁻¹ (p m)) = dist (γ a) (p m) := by
        rw [← γ.dist_eq a]
        exact congrArg _ (γ.apply_symm_apply _)
      rw [dist_comm] at ha
      linarith
    subst hnm
    refine ⟨rfl, ?_⟩
    by_contra hγ1
    have h1 := hthick n γ hγ hγ1
    have h2 : dist (p n) (γ (p n)) ≤ dist (p n) (γ a) + dist (γ a) (γ (p n)) :=
      dist_triangle _ _ _
    rw [γ.dist_eq] at h2
    rw [dist_comm] at hγa
    linarith
  have hB : MeasureTheory.volume (⋃ n ∈ Finset.range N, Metric.ball (p n) ε) ≤ S.volume := by
    refine le_iSup₂ (f := fun B _ => MeasureTheory.volume B) _
      ⟨Finset.measurableSet_biUnion _ fun n _ => measurableSet_ball,
        fun g hg hg1 => Set.disjoint_left.2 ?_⟩
    rintro _ ⟨a, ha, rfl⟩ hga
    simp only [Set.mem_iUnion, exists_prop] at ha hga
    obtain ⟨n, -, ha⟩ := ha
    obtain ⟨m, -, hga⟩ := hga
    exact hg1 (hcross n m g hg a ha hga).2
  have hBvol : MeasureTheory.volume (⋃ n ∈ Finset.range N, Metric.ball (p n) ε) =
      N * MeasureTheory.volume (Metric.ball (UpperHalfSpace.mk 0 1 one_pos) ε) := by
    rw [MeasureTheory.measure_biUnion_finset ?_ (fun n _ => measurableSet_ball)]
    · simp only [UpperHalfSpace.volume_ball_eq _ (UpperHalfSpace.mk 0 1 one_pos) ε]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · intro n _ m _ hnm
      exact Set.disjoint_left.2 fun a ha ha' => hnm (hcross n m 1 S.Γ.one_mem a ha ha').1
  rw [hBvol] at hB
  exact absurd hB (not_le.2 hN)

/-! ### Nearness and the volume -/

/-- The volume of a complete hyperbolic structure is the three-dimensional Hausdorff measure of
the manifold for the distance function of the structure. -/
theorem volume_eq_hausdorffVolume (S : CompleteStructure X) :
    S.volume = @hausdorffVolume 3 X S.metricSpace.toEMetricSpace := by
  have := S.isIsometricSMul
  obtain ⟨F, hFm, hF⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem
    (G := S.Γ) (E := UpperHalfSpace) S.isQuotientCoveringMap_proj.disjoint
  have hinj : Set.InjOn S.proj F := by
    intro p hp q hq hpq
    obtain ⟨g, hg, hgq⟩ := S.proj_eq_proj_iff.1 hpq
    obtain ⟨g₀, -, huniq⟩ := hF q
    have h1 : (⟨g, hg⟩ : S.Γ) = g₀ :=
      huniq ⟨g, hg⟩ (show (⟨g, hg⟩ : S.Γ) • q ∈ F by rw [S.smul_def]; exact hgq ▸ hp)
    have h2 : (1 : S.Γ) = g₀ := huniq 1 (show (1 : S.Γ) • q ∈ F by rw [one_smul]; exact hq)
    have h3 : g = 1 := congrArg Subtype.val (h1.trans h2.symm)
    rw [← hgq, h3]
    rfl
  have hsurj : S.proj '' F = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨p, rfl⟩ := S.proj_surjective y
    obtain ⟨g, hg, -⟩ := hF p
    exact ⟨g • p, hg, S.proj_eq_proj_iff.2 ⟨g, g.2, rfl⟩⟩
  rw [S.volume_eq_of_isFundamentalDomain hFm
    (MeasureTheory.IsFundamentalDomain.mk' hFm.nullMeasurableSet hF),
    UpperHalfSpace.volume_eq_euclideanHausdorffMeasure]
  exact (@hausdorffVolume_eq_of_locally_isometric UpperHalfSpace X _ _ _ _ S.metricSpace 3 S.proj
    (fun p => S.locIsoOn_proj p (Set.mem_univ p)) F hFm hinj hsurj).symm

/-- A bilipschitz map with factor `K` multiplies the volume of a subset, its three-dimensional
Hausdorff measure for the distance functions of the structures, by at most `K ^ 3`. -/
theorem _root_.Hyperbolic.ManifoldSpace.geometricTopology.IsBilipschitzOn.hausdorffVolumeOn_le
    {S : CompleteStructure X}
    {T : CompleteStructure Y} {K : ℝ} {f : X → Y} {A : Set X} (h : IsBilipschitzOn S T K f A) :
    @hausdorffVolumeOn 3 Y T.metricSpace.toEMetricSpace (f '' A) ≤
      ENNReal.ofReal K ^ 3 * @hausdorffVolumeOn 3 X S.metricSpace.toEMetricSpace A := by
  let _ := S.metricSpace
  let _ := T.metricSpace
  refine Hyperbolic.hausdorffVolumeOn_image_le 3 (K := K.toNNReal) (f := f) (A := A) ?_
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  refine (h x hx y hy).1.trans ?_
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (S.manifoldDist_nonneg x y)

/-- The volumes of the thick parts of near manifolds are approximately equal, as in the source:
if `f` is a bijection from the `ε`-thick part of `S` onto the `ε`-thick part of `T` that is
`K`-bilipschitz, then the volume of the thick part of `T` is at most `K ^ 3` times the volume of
the thick part of `S`. -/
theorem hausdorffVolumeOn_thickPart_le {S : CompleteStructure X} {T : CompleteStructure Y}
    {K ε : ℝ} {f : X → Y} (hf : Set.BijOn f (thickPart S ε) (thickPart T ε))
    (h : IsBilipschitzOn S T K f (thickPart S ε)) :
    @hausdorffVolumeOn 3 Y T.metricSpace.toEMetricSpace (thickPart T ε) ≤
      ENNReal.ofReal K ^ 3 *
        @hausdorffVolumeOn 3 X S.metricSpace.toEMetricSpace (thickPart S ε) := by
  rw [← hf.image_eq]
  exact h.hausdorffVolumeOn_le

/-- The volumes of the thick parts of a manifold tend to its volume: every number below the
volume of the manifold is below the volume of its `ε`-thick part for some `ε > 0`. -/
theorem exists_lt_hausdorffVolumeOn_thickPart (T : CompleteStructure Y) {c : ℝ≥0∞}
    (hc : c < T.volume) :
    ∃ ε : ℝ, 0 < ε ∧
      c < @hausdorffVolumeOn 3 Y T.metricSpace.toEMetricSpace (thickPart T ε) := by
  let _ := T.metricSpace
  have hmono : Monotone fun n : ℕ => thickPart T (1 / ((n : ℝ) + 1)) := fun m n hmn =>
    T.thickPart_anti (one_div_le_one_div_of_le (by positivity)
      (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
          linarith))
  have hunion : ⋃ n : ℕ, thickPart T (1 / ((n : ℝ) + 1)) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨ε, hε, hy⟩ := T.exists_pos_mem_thickPart y
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact Set.mem_iUnion.2 ⟨n, T.thickPart_anti hn.le hy⟩
  have h1 := hausdorffVolumeOn_iUnion_of_monotone 3 hmono
  rw [hunion, hausdorffVolumeOn_univ, ← T.volume_eq_hausdorffVolume] at h1
  rw [h1] at hc
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hc
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

/-- The volume is lower semicontinuous for nearness: for every number `c` below the volume of a
manifold `T` there is `δ > 0` such that every manifold that is `δ`-near `T` has volume more than
`c`. -/
theorem exists_forall_isNear_lt_volume (T : CompleteStructure Y) {c : ℝ≥0∞} (hc : c < T.volume) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (X : Type u) [TopologicalSpace X] (S : CompleteStructure X),
      IsNear S T δ → c < S.volume := by
  obtain ⟨ε₀, hε₀, hlt⟩ := T.exists_lt_hausdorffVolumeOn_thickPart hc
  have hcont : Tendsto (fun δ : ℝ => ENNReal.ofReal (1 + δ) ^ 3 * c) (𝓝 0) (𝓝 c) := by
    have h1 : Continuous fun δ : ℝ => ENNReal.ofReal (1 + δ) ^ 3 * c :=
      (ENNReal.continuous_mul_const hc.ne_top).comp
        ((ENNReal.continuous_pow 3).comp
          (ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)))
    have h2 := h1.tendsto 0
    simpa using h2
  have hev := hcont.eventually_lt_const hlt
  obtain ⟨δ, hδlt, hδ⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT hε₀)).exists
  refine ⟨δ, hδ.1, fun X _ S hS => ?_⟩
  obtain ⟨ε, hε, hεδ, f, hdiff, hbil⟩ := hS
  have h1 := hausdorffVolumeOn_thickPart_le hdiff.1 hbil
  have h2 : @hausdorffVolumeOn 3 Y T.metricSpace.toEMetricSpace (thickPart T ε₀) ≤
      @hausdorffVolumeOn 3 Y T.metricSpace.toEMetricSpace (thickPart T ε) :=
    @hausdorffVolumeOn_mono 3 Y T.metricSpace.toEMetricSpace _ _
      (T.thickPart_anti (hεδ.trans hδ.2))
  have h3 : @hausdorffVolumeOn 3 X S.metricSpace.toEMetricSpace (thickPart S ε) ≤ S.volume := by
    rw [S.volume_eq_hausdorffVolume, ← @hausdorffVolumeOn_univ 3 X S.metricSpace.toEMetricSpace]
    exact @hausdorffVolumeOn_mono 3 X S.metricSpace.toEMetricSpace _ _ (Set.subset_univ _)
  refine not_le.1 fun hle => ?_
  have h4 : ENNReal.ofReal (1 + δ) ^ 3 *
      @hausdorffVolumeOn 3 X S.metricSpace.toEMetricSpace (thickPart S ε) ≤
        ENNReal.ofReal (1 + δ) ^ 3 * c := by
    gcongr
    exact h3.trans hle
  exact absurd (hδlt.trans_le (h2.trans (h1.trans h4))) (lt_irrefl _)

end CompleteStructure

namespace FiniteVolumeManifold

/-! ### Nearness of manifolds of finite volume -/

/-- Nearness holds only for positive `δ`. -/
theorem IsNear.pos {M N : FiniteVolumeManifold} {δ : ℝ} (h : M.IsNear N δ) : 0 < δ :=
  ManifoldSpace.geometricTopology.IsNear.pos h

/-- Every manifold is `δ`-near itself, for every `δ > 0`. -/
theorem isNear_refl (M : FiniteVolumeManifold) {δ : ℝ} (hδ : 0 < δ) : M.IsNear M δ :=
  M.hyperbolicStructure.isNear_refl hδ

/-- Nearness is symmetric. -/
theorem IsNear.symm {M N : FiniteVolumeManifold} {δ : ℝ} (h : M.IsNear N δ) : N.IsNear M δ :=
  ManifoldSpace.geometricTopology.IsNear.symm h

/-- A manifold that is `δ`-near another is `δ'`-near it for every `δ' ≥ δ`. -/
theorem IsNear.mono {M N : FiniteVolumeManifold} {δ δ' : ℝ} (h : M.IsNear N δ) (hδ : δ ≤ δ') :
    M.IsNear N δ' :=
  ManifoldSpace.geometricTopology.IsNear.mono h hδ

/-- Isometric manifolds are `δ`-near each other, for every `δ > 0`. -/
theorem Isometric.isNear {M N : FiniteVolumeManifold} (h : M.Isometric N) {δ : ℝ} (hδ : 0 < δ) :
    M.IsNear N δ := by
  obtain ⟨e, he⟩ := h
  exact M.hyperbolicStructure.isNear_of_isometry N.hyperbolicStructure e he hδ

/-- Nearness depends only on the isometry classes of the two manifolds. -/
theorem isNear_congr {M M' N N' : FiniteVolumeManifold} (hM : M.Isometric M')
    (hN : N.Isometric N') (δ : ℝ) : M.IsNear N δ ↔ M'.IsNear N' δ := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := hM.symm
    obtain ⟨e', he'⟩ := hN.symm
    exact (ManifoldSpace.geometricTopology.IsNear.of_isometry_left h e he).of_isometry_right e' he'
  · intro h
    obtain ⟨e, he⟩ := hM
    obtain ⟨e', he'⟩ := hN
    exact (ManifoldSpace.geometricTopology.IsNear.of_isometry_left h e he).of_isometry_right e' he'

/-- Any two manifolds of finite volume are `δ`-near for all large `δ`, when their `δ`-thick parts
are empty: nearness compares the manifolds only for small `δ`. -/
theorem exists_forall_isNear (M N : FiniteVolumeManifold) :
    ∃ δ₀ : ℝ, ∀ δ : ℝ, δ₀ ≤ δ → M.IsNear N δ :=
  M.hyperbolicStructure.exists_forall_isNear_of_volume_lt_top N.hyperbolicStructure
    M.volume_lt_top N.volume_lt_top

/-- The two examples, which are not isometric, are `δ`-near for all large `δ`. -/
theorem exists_forall_isNear_picard_borromean :
    ∃ δ₀ : ℝ, ∀ δ : ℝ, δ₀ ≤ δ → picard.IsNear borromean δ :=
  exists_forall_isNear picard borromean

/-- The volume is lower semicontinuous for nearness: for every number `c` below the volume of a
manifold `N` there is `δ > 0` such that all the manifolds that are `δ`-near `N` have volume more
than `c`. -/
theorem exists_forall_isNear_lt_volume (N : FiniteVolumeManifold) {c : ℝ≥0∞}
    (hc : c < N.hyperbolicStructure.volume) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ M : FiniteVolumeManifold, M.IsNear N δ → c < M.hyperbolicStructure.volume := by
  obtain ⟨δ, hδ, h⟩ := N.hyperbolicStructure.exists_forall_isNear_lt_volume hc
  exact ⟨δ, hδ, fun M hM => h M.Carrier M.hyperbolicStructure hM⟩

/-- Manifolds that are not near: two manifolds of different volumes are not `δ`-near for the
small `δ`. -/
theorem exists_forall_not_isNear_of_volume_lt {M N : FiniteVolumeManifold}
    (h : M.hyperbolicStructure.volume < N.hyperbolicStructure.volume) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ ≤ δ₀ → ¬ M.IsNear N δ ∧ ¬ N.IsNear M δ := by
  obtain ⟨δ₀, hδ₀, hN⟩ := N.exists_forall_isNear_lt_volume h
  exact ⟨δ₀, hδ₀, fun δ hδ => ⟨fun hM => lt_irrefl _ (hN M (hM.mono hδ)),
    fun hM => lt_irrefl _ (hN M (hM.symm.mono hδ))⟩⟩

/-- The volume `16 Λ(π/4)` of the second example is less than the volume `40 Λ(π/4)` of the
first. -/
theorem volume_borromean_lt_volume_picard :
    borromean.hyperbolicStructure.volume < picard.hyperbolicStructure.volume := by
  rw [volume_borromean, volume_picard]
  exact (ENNReal.ofReal_lt_ofReal_iff
    (by linarith [forty_mul_lobachevsky_pi_div_four_bounds.1])).2
    (by linarith [forty_mul_lobachevsky_pi_div_four_bounds.1,
      Borromean.sixteen_mul_lobachevsky_pi_div_four_bounds.2])

/-- The two examples, which are `δ`-near for all large `δ`, are not `δ`-near for the small
`δ`. -/
theorem exists_forall_not_isNear_picard_borromean :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ ≤ δ₀ →
      ¬ borromean.IsNear picard δ ∧ ¬ picard.IsNear borromean δ :=
  exists_forall_not_isNear_of_volume_lt volume_borromean_lt_volume_picard

end FiniteVolumeManifold

namespace ManifoldSpace

/-! ### The sets `U(N, δ)` -/

/-- The class of `M` is in `U(N, δ)` exactly when `M` is `δ`-near `N`: the condition does not
depend on the manifold that represents the class. -/
theorem mk_mem_nearSet_iff (M N : FiniteVolumeManifold) (δ : ℝ) :
    mk M ∈ nearSet N δ ↔ M.IsNear N δ := by
  constructor
  · rintro ⟨M', hM', h⟩
    exact (FiniteVolumeManifold.isNear_congr ((mk_eq_mk_iff M' M).1 hM')
      (FiniteVolumeManifold.Isometric.refl N) δ).1 h
  · exact fun h => ⟨M, rfl, h⟩

/-- The set `U(N, δ)` depends only on the isometry class of `N`. -/
theorem nearSet_congr {N N' : FiniteVolumeManifold} (h : N.Isometric N') (δ : ℝ) :
    nearSet N δ = nearSet N' δ := by
  ext x
  obtain ⟨M, rfl⟩ := mk_surjective x
  rw [mk_mem_nearSet_iff, mk_mem_nearSet_iff,
    FiniteVolumeManifold.isNear_congr (FiniteVolumeManifold.Isometric.refl M) h]

/-- The class of `N` is in `U(N, δ)` for every `δ > 0`. -/
theorem mk_mem_nearSet_self (N : FiniteVolumeManifold) {δ : ℝ} (hδ : 0 < δ) :
    mk N ∈ nearSet N δ :=
  ⟨N, rfl, N.isNear_refl hδ⟩

/-- The set `U(N, δ)` is empty for `δ ≤ 0`. -/
theorem nearSet_of_nonpos (N : FiniteVolumeManifold) {δ : ℝ} (hδ : δ ≤ 0) : nearSet N δ = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro x ⟨M, -, h⟩
  exact absurd h.pos (not_lt.2 hδ)

/-- The class of `M` is in `U(N, δ)` exactly when the class of `N` is in `U(M, δ)`. -/
theorem mk_mem_nearSet_comm (M N : FiniteVolumeManifold) (δ : ℝ) :
    mk M ∈ nearSet N δ ↔ mk N ∈ nearSet M δ := by
  rw [mk_mem_nearSet_iff, mk_mem_nearSet_iff]
  exact ⟨FiniteVolumeManifold.IsNear.symm, FiniteVolumeManifold.IsNear.symm⟩

/-- For large `δ` the set `U(N, δ)` contains a given class. -/
theorem exists_forall_mem_nearSet (x : ManifoldSpace) (N : FiniteVolumeManifold) :
    ∃ δ₀ : ℝ, ∀ δ : ℝ, δ₀ ≤ δ → x ∈ nearSet N δ := by
  obtain ⟨M, rfl⟩ := mk_surjective x
  obtain ⟨δ₀, h⟩ := M.exists_forall_isNear N
  exact ⟨δ₀, fun δ hδ => (mk_mem_nearSet_iff M N δ).2 (h δ hδ)⟩

/-! ### The geometric topology -/

/-- Every neighbourhood of the class of `N` contains `U(N, δ)` for some `δ > 0`. -/
theorem exists_nearSet_subset_of_mem_nhds {N : FiniteVolumeManifold} {W : Set ManifoldSpace}
    (hW : W ∈ 𝓝 (mk N)) : ∃ δ : ℝ, 0 < δ ∧ nearSet N δ ⊆ W := by
  obtain ⟨O, hOW, hO, hN⟩ := mem_nhds_iff.1 hW
  obtain ⟨δ, hδ, h⟩ := hO N hN
  exact ⟨δ, hδ, h.trans hOW⟩

/-- A set is open exactly when with the class of each manifold `N` it contains the classes of all
the manifolds that are `δ`-near `N`, for some `δ > 0` that may depend on `N`. -/
theorem isOpen_iff_forall_isNear (W : Set ManifoldSpace) :
    IsOpen W ↔ ∀ N : FiniteVolumeManifold, mk N ∈ W →
      ∃ δ : ℝ, 0 < δ ∧ ∀ M : FiniteVolumeManifold, M.IsNear N δ → mk M ∈ W := by
  refine forall_congr' fun N => imp_congr_right fun _ => exists_congr fun δ =>
    and_congr_right fun _ => ?_
  constructor
  · exact fun h M hM => h ⟨M, rfl, hM⟩
  · rintro h x ⟨M, rfl, hM⟩
    exact h M hM

/-- Convergence in the geometric topology: if for every `δ > 0` the manifolds `M i` are
eventually `δ`-near `N`, then their classes converge to the class of `N`. -/
theorem tendsto_mk_of_forall_eventually_isNear {ι : Type*} {l : Filter ι}
    {M : ι → FiniteVolumeManifold} {N : FiniteVolumeManifold}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, (M i).IsNear N δ) :
    Tendsto (fun i => mk (M i)) l (𝓝 (mk N)) := by
  intro W hW
  obtain ⟨δ, hδ, hsub⟩ := exists_nearSet_subset_of_mem_nhds hW
  exact (h δ hδ).mono fun i hi => hsub ⟨M i, rfl, hi⟩

/-- A sequence of manifolds isometric to `N` converges to the class of `N`. -/
theorem tendsto_mk_of_isometric {M : ℕ → FiniteVolumeManifold} {N : FiniteVolumeManifold}
    (h : ∀ i, (M i).Isometric N) : Tendsto (fun i => mk (M i)) atTop (𝓝 (mk N)) :=
  tendsto_mk_of_forall_eventually_isNear fun _ hδ => Eventually.of_forall fun i => (h i).isNear hδ

/-- Limit points: the class of `N` is in the closure of a set `A` as soon as every `U(N, δ)` with
`δ > 0` meets `A`. -/
theorem mk_mem_closure_of_forall_nearSet {N : FiniteVolumeManifold} {A : Set ManifoldSpace}
    (h : ∀ δ : ℝ, 0 < δ → (nearSet N δ ∩ A).Nonempty) : mk N ∈ closure A := by
  rw [mem_closure_iff_nhds]
  intro W hW
  obtain ⟨δ, hδ, hsub⟩ := exists_nearSet_subset_of_mem_nhds hW
  obtain ⟨x, hx, hxA⟩ := h δ hδ
  exact ⟨x, hsub hx, hxA⟩

/-- Isolated points: the class of `N` is an open point of `H` exactly when, for some `δ > 0`,
every manifold that is `δ`-near `N` is isometric to `N`. -/
theorem isOpen_singleton_mk_iff (N : FiniteVolumeManifold) :
    IsOpen ({mk N} : Set ManifoldSpace) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ M : FiniteVolumeManifold, M.IsNear N δ → M.Isometric N := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hsub⟩ := h N rfl
    exact ⟨δ, hδ, fun M hM => (mk_eq_mk_iff M N).1 (hsub ⟨M, rfl, hM⟩)⟩
  · rintro ⟨δ, hδ, h⟩ N' hN'
    have hiso : N'.Isometric N := (mk_eq_mk_iff N' N).1 hN'
    refine ⟨δ, hδ, ?_⟩
    rw [nearSet_congr hiso]
    rintro x ⟨M, rfl, hM⟩
    exact (mk_eq_mk_iff M N).2 (h M hM)

/-- The volume is lower semicontinuous on `H`: the classes of the manifolds of volume more than
`c` form an open set. -/
theorem isOpen_setOf_lt_hyperbolicStructure_volume (c : ℝ≥0∞) :
    IsOpen {x : ManifoldSpace |
      ∃ M : FiniteVolumeManifold, mk M = x ∧ c < M.hyperbolicStructure.volume} := by
  rintro N ⟨M, hMN, hM⟩
  have hN : c < N.hyperbolicStructure.volume := by
    rwa [← FiniteVolumeManifold.Isometric.volume_eq ((mk_eq_mk_iff M N).1 hMN)]
  obtain ⟨δ, hδ, h⟩ := N.exists_forall_isNear_lt_volume hN
  exact ⟨δ, hδ, fun x ⟨M', hM'x, hM'⟩ => ⟨M', hM'x, h M' hM'⟩⟩

/-- Classes that converge to the class of `N` have in the limit at least the volume of `N`: the
volumes are eventually more than any number below the volume of `N`. -/
theorem eventually_lt_hyperbolicStructure_volume_of_tendsto {ι : Type*} {l : Filter ι}
    {M : ι → FiniteVolumeManifold} {N : FiniteVolumeManifold}
    (h : Tendsto (fun i => mk (M i)) l (𝓝 (mk N))) {c : ℝ≥0∞}
    (hc : c < N.hyperbolicStructure.volume) :
    ∀ᶠ i in l, c < (M i).hyperbolicStructure.volume := by
  have hmem : {x : ManifoldSpace |
      ∃ M' : FiniteVolumeManifold, mk M' = x ∧ c < M'.hyperbolicStructure.volume} ∈ 𝓝 (mk N) :=
    (isOpen_setOf_lt_hyperbolicStructure_volume c).mem_nhds ⟨N, rfl, hc⟩
  refine (h.eventually_mem hmem).mono fun i hi => ?_
  obtain ⟨M', hM'i, hM'⟩ := hi
  rwa [← FiniteVolumeManifold.Isometric.volume_eq ((mk_eq_mk_iff M' (M i)).1 hM'i)]

/-- The topology separates: the class of a manifold `N` has an open neighbourhood that does not
contain the class of a manifold `M` of smaller volume. -/
theorem exists_isOpen_mk_mem_mk_notMem_of_volume_lt {M N : FiniteVolumeManifold}
    (h : M.hyperbolicStructure.volume < N.hyperbolicStructure.volume) :
    ∃ W : Set ManifoldSpace, IsOpen W ∧ mk N ∈ W ∧ mk M ∉ W := by
  refine ⟨_, isOpen_setOf_lt_hyperbolicStructure_volume M.hyperbolicStructure.volume,
    ⟨N, rfl, h⟩, ?_⟩
  rintro ⟨M', hM'M, hM'⟩
  rw [FiniteVolumeManifold.Isometric.volume_eq ((mk_eq_mk_iff M' M).1 hM'M)] at hM'
  exact lt_irrefl _ hM'

/-- The class of a manifold is not a limit of the class of a manifold of smaller volume. -/
theorem mk_notMem_closure_singleton_of_volume_lt {M N : FiniteVolumeManifold}
    (h : M.hyperbolicStructure.volume < N.hyperbolicStructure.volume) :
    mk N ∉ closure ({mk M} : Set ManifoldSpace) := by
  obtain ⟨W, hW, hN, hM⟩ := exists_isOpen_mk_mem_mk_notMem_of_volume_lt h
  intro hcl
  obtain ⟨x, hxW, hx⟩ := mem_closure_iff.1 hcl W hW hN
  rw [Set.mem_singleton_iff] at hx
  exact hM (hx ▸ hxW)

/-- An open set that tells the two examples apart: it contains the class of the first example,
of volume `40 Λ(π/4)`, and not the class of the second, of volume `16 Λ(π/4)`. -/
theorem exists_isOpen_mk_picard_mem_mk_borromean_notMem :
    ∃ W : Set ManifoldSpace, IsOpen W ∧ mk FiniteVolumeManifold.picard ∈ W ∧
      mk FiniteVolumeManifold.borromean ∉ W :=
  exists_isOpen_mk_mem_mk_notMem_of_volume_lt
    FiniteVolumeManifold.volume_borromean_lt_volume_picard

/-- The class of the first example is not a limit of the class of the second. -/
theorem mk_picard_notMem_closure_singleton_mk_borromean :
    mk FiniteVolumeManifold.picard ∉
      closure ({mk FiniteVolumeManifold.borromean} : Set ManifoldSpace) :=
  mk_notMem_closure_singleton_of_volume_lt FiniteVolumeManifold.volume_borromean_lt_volume_picard

/-- The points of `H` are classes up to isometry: the first example and the orbit space of the
conjugate of its group by the dilation `(z, t) ↦ (z / 2, t / 2)`, manifolds with different
groups, are one point of `H`, with the same neighbourhoods, and the class of the one is in
`U(N, δ)` for the other as `N` and every `δ > 0`. -/
theorem nhds_mk_picardConj :
    FiniteVolumeManifold.picardConj.hyperbolicStructure.Γ ≠
        FiniteVolumeManifold.picard.hyperbolicStructure.Γ ∧
      𝓝 (mk FiniteVolumeManifold.picardConj) = 𝓝 (mk FiniteVolumeManifold.picard) ∧
        ∀ δ : ℝ, 0 < δ →
          mk FiniteVolumeManifold.picardConj ∈ nearSet FiniteVolumeManifold.picard δ := by
  refine ⟨FiniteVolumeManifold.picardConj_Γ_ne, by rw [mk_picardConj], fun δ hδ => ?_⟩
  rw [mk_picardConj]
  exact mk_mem_nearSet_self _ hδ

/-- The geometric topology is not the topology whose only open sets are the empty set and the
whole of `H`. -/
theorem exists_isOpen_ne_empty_ne_univ :
    ∃ W : Set ManifoldSpace, IsOpen W ∧ W ≠ ∅ ∧ W ≠ Set.univ := by
  obtain ⟨W, hW, h1, h2⟩ := exists_isOpen_mk_picard_mem_mk_borromean_notMem
  exact ⟨W, hW, fun h => by simp [h] at h1, fun h => h2 (h ▸ Set.mem_univ _)⟩

end ManifoldSpace

end Hyperbolic
