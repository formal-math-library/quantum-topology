import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Segment
import Canon.Other.Proofs.Manifold.Oriented

/-!
# Two spheres in two fillings along a null-homologous slope

Two closed oriented manifolds with tubes about a knot in each, and a diffeomorphism of the
complements of the two cores that turns the tubes into each other by `(z, r u) ↦ (z u⁻ⁿ, r u)`.
This is the picture of two Dehn fillings of one manifold bounded by a torus along slopes with one
meridional coordinate equal to one.  In each manifold a collared sphere, which need not separate,
meets the tube in meridian discs.

## Main definitions

* `Canon.SpherePair.Gluing`, with its inverse `Canon.SpherePair.Gluing.symm`
* `Canon.SpherePair.SphereLevel`, with its height `Canon.SpherePair.SphereLevel.side`
* `Canon.SpherePair.SphereLevel.IsTrivialArc`, `Canon.SpherePair.Gluing.GoodLevels`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.SpherePair

/-- Two closed oriented manifolds with a diffeomorphism of the complements of the cores of a tube
in each, which winds the meridians of the first `framing` times along the second core. -/
structure Gluing where
  /-- The manifold with the first knot. -/
  source : ClosedOrientedManifold 3
  /-- The manifold with the dual knot. -/
  target : ClosedOrientedManifold 3
  /-- The winding number of a meridian along the dual core, with a sign. -/
  framing : ℤ
  framing_ne_zero : framing ≠ 0
  /-- The tube about the knot. -/
  tube : Circle × ℂ → source.carrier
  /-- The tube about the dual knot. -/
  dualTube : Circle × ℂ → target.carrier
  tube_isOpenEmbedding : IsOpenEmbedding tube
  tube_isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tube
  dualTube_isOpenEmbedding : IsOpenEmbedding dualTube
  dualTube_isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ dualTube
  /-- The map of the complement of the knot onto that of the dual knot. -/
  map : source.carrier → target.carrier
  isLocalDiffeomorphAt_map :
    ∀ p ∉ coreCircle tube, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ map p
  injOn_map : InjOn map (coreCircle tube)ᶜ
  image_map : map '' (coreCircle tube)ᶜ = (coreCircle dualTube)ᶜ
  map_tube : ∀ (z : Circle) (w : ℂ), w ≠ 0 →
    map (tube (z, w)) = dualTube (z * Circle.exp w.arg ^ (-framing), w)

namespace Gluing

variable (S : Gluing)

/-- The complement of the knot is open. -/
theorem isOpen_compl_coreCircle : IsOpen (coreCircle S.tube)ᶜ :=
  (isCompact_range (S.tube_isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl

/-- The map is smooth off the knot. -/
theorem contMDiffOn_map : ContMDiffOn (𝓡 3) (𝓡 3) ∞ S.map (coreCircle S.tube)ᶜ := fun p hp =>
  (S.isLocalDiffeomorphAt_map p hp).contMDiffAt.contMDiffWithinAt

/-- A point of the tube off its axis is off the knot. -/
theorem tube_notMem_coreCircle (z u : Circle) {r : ℝ} (hr : 0 < r) :
    S.tube (z, (r : ℂ) * u) ∉ coreCircle S.tube := by
  rintro ⟨w, hw⟩
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero u)
    (congrArg Prod.snd (S.tube_isOpenEmbedding.injective hw)).symm

/-- The map on a circle about the knot. -/
theorem map_tube_exp (z : Circle) (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    S.map (S.tube (z, (r : ℂ) * Circle.exp θ)) =
      S.dualTube (z * Circle.exp θ ^ (-S.framing), (r : ℂ) * Circle.exp θ) := by
  rw [S.map_tube _ _ (mul_ne_zero (mod_cast hr.ne') (Circle.coe_ne_zero _)),
    Complex.arg_real_mul _ hr, Circle.exp_arg]

/-- The inverse of the map of the complements. -/
def invMap : S.target.carrier → S.source.carrier :=
  haveI : Nonempty S.source.carrier := ⟨S.tube (1, 0)⟩
  invFunOn S.map (coreCircle S.tube)ᶜ

/-- The inverse undoes the map off the knot. -/
theorem invMap_map {p : S.source.carrier} (hp : p ∉ coreCircle S.tube) :
    S.invMap (S.map p) = p := by
  have : Nonempty S.source.carrier := ⟨S.tube (1, 0)⟩
  exact S.injOn_map.leftInvOn_invFunOn hp

/-- Every point off the dual knot is the image of a point off the knot. -/
theorem exists_map_eq {q : S.target.carrier} (hq : q ∉ coreCircle S.dualTube) :
    ∃ p ∉ coreCircle S.tube, S.map p = q :=
  S.image_map.superset hq

/-- The map undoes the inverse off the dual knot. -/
theorem map_invMap {q : S.target.carrier} (hq : q ∉ coreCircle S.dualTube) :
    S.map (S.invMap q) = q := by
  obtain ⟨p, hp, rfl⟩ := S.exists_map_eq hq
  rw [S.invMap_map hp]

/-- The inverse takes the complement of the dual knot into that of the knot. -/
theorem invMap_notMem {q : S.target.carrier} (hq : q ∉ coreCircle S.dualTube) :
    S.invMap q ∉ coreCircle S.tube := by
  obtain ⟨p, hp, rfl⟩ := S.exists_map_eq hq
  rwa [S.invMap_map hp]

/-- The inverse is a local diffeomorphism off the dual knot. -/
theorem isLocalDiffeomorphAt_invMap {q : S.target.carrier} (hq : q ∉ coreCircle S.dualTube) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ S.invMap q := by
  obtain ⟨p, hp, rfl⟩ := S.exists_map_eq hq
  have h := S.isLocalDiffeomorphAt_map p hp
  refine h.localInverse_isLocalDiffeomorphAt.congr_of_eventuallyEq ?_
  have hp' : h.localInverse (S.map p) ∈ (coreCircle S.tube)ᶜ := by
    rw [h.localInverse_left_inv h.localInverse_mem_target]; exact hp
  filter_upwards [h.localInverse_eventuallyEq_right,
    h.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
      (S.isOpen_compl_coreCircle.mem_nhds hp')] with y hy hy'
  conv_lhs => rw [← show S.map (h.localInverse y) = y from hy]
  exact S.invMap_map hy'

/-- The inverse is smooth off the dual knot. -/
theorem contMDiffAt_invMap {q : S.target.carrier} (hq : q ∉ coreCircle S.dualTube) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ S.invMap q :=
  (S.isLocalDiffeomorphAt_invMap hq).contMDiffAt

/-- The inverse gluing, with the two manifolds exchanged. -/
def symm : Gluing where
  source := S.target
  target := S.source
  framing := -S.framing
  framing_ne_zero := neg_ne_zero.2 S.framing_ne_zero
  tube := S.dualTube
  dualTube := S.tube
  tube_isOpenEmbedding := S.dualTube_isOpenEmbedding
  tube_isLocalDiffeomorph := S.dualTube_isLocalDiffeomorph
  dualTube_isOpenEmbedding := S.tube_isOpenEmbedding
  dualTube_isLocalDiffeomorph := S.tube_isLocalDiffeomorph
  map := S.invMap
  isLocalDiffeomorphAt_map := fun _ hq => S.isLocalDiffeomorphAt_invMap hq
  injOn_map := fun q hq q' hq' e => by
    rw [← S.map_invMap hq, ← S.map_invMap hq', e]
  image_map := by
    refine Subset.antisymm (image_subset_iff.2 fun q hq => S.invMap_notMem hq) fun p hp => ?_
    exact ⟨S.map p, S.image_map.subset (mem_image_of_mem _ hp), S.invMap_map hp⟩
  map_tube := fun z w hw => by
    have hp : S.tube (z * Circle.exp w.arg ^ S.framing, w) ∉ coreCircle S.tube := fun ⟨u, hu⟩ =>
      hw (congrArg Prod.snd (S.tube_isOpenEmbedding.injective hu)).symm
    have h := S.invMap_map hp
    rw [S.map_tube _ _ hw, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one] at h
    rw [h, neg_neg]

end Gluing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A collared sphere that meets a tube exactly in the meridian discs over finitely many points of
its core, at least two. -/
structure SphereLevel (f : Circle × ℂ → M) where
  /-- The sphere, with a collar. -/
  collar : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M
  collar_isOpenEmbedding : IsOpenEmbedding collar
  collar_isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ collar
  /-- The points of the core on the sphere, in the parameter of the tube. -/
  points : Finset Circle
  one_lt_card_points : 1 < points.card
  tube_mem_middle_iff : ∀ z, ∀ w : ℂ, ‖w‖ ≤ 1 →
    (f (z, w) ∈ range (fun y => collar (y, 0)) ↔ z ∈ points)

namespace SphereLevel

variable {f : Circle × ℂ → M} (L : SphereLevel f)

/-- The height over the sphere in its collar, and `1` off the collar. -/
def side : M → ℝ := Function.extend L.collar Prod.snd fun _ => 1

/-- On the collar the height is the collar's coordinate. -/
@[simp] theorem side_collar (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    L.side (L.collar q) = q.2 :=
  L.collar_isOpenEmbedding.injective.extend_apply _ _ q

/-- The sphere is where the height vanishes. -/
theorem side_eq_zero_iff (x : M) : L.side x = 0 ↔ x ∈ range fun y => L.collar (y, 0) := by
  constructor
  · intro h
    by_cases hx : x ∈ range L.collar
    · obtain ⟨⟨y, t⟩, rfl⟩ := hx
      rw [side_collar] at h
      exact ⟨y, by rw [show t = 0 from h]⟩
    · rw [side, Function.extend_apply' _ _ _ hx] at h
      exact absurd h one_ne_zero
  · rintro ⟨y, rfl⟩
    exact L.side_collar (y, 0)

/-- A zero of the height is in the collar. -/
theorem mem_range_of_side_eq_zero {x : M} (h : L.side x = 0) : x ∈ range L.collar :=
  let ⟨y, hy⟩ := (L.side_eq_zero_iff x).1 h
  ⟨(y, 0), hy⟩

/-- The closed unit tube meets the sphere over the points. -/
theorem tube_mem_iff (z : Circle) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    L.side (f (z, w)) = 0 ↔ z ∈ L.points :=
  (L.side_eq_zero_iff _).trans (L.tube_mem_middle_iff z w hw)

/-- The sphere is closed. -/
theorem isClosed_middle [T2Space M] : IsClosed (range fun y => L.collar (y, 0)) :=
  (isCompact_range (L.collar_isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed

/-- The height is smooth on the collar. -/
theorem contMDiffAt_side {x : M} (hx : x ∈ range L.collar) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ L.side x := by
  obtain ⟨q, rfl⟩ := hx
  refine (L.collar_isLocalDiffeomorph q).contMDiffAt_comp_iff_o.1 ?_
  exact contMDiffAt_snd.congr_of_eventuallyEq (.of_forall L.side_collar)

/-- A disc in the sphere that meets the tube of radius one half exactly in its lower half circle,
has its open upper half circle in `A` and its open lower half circle off `A`: an arc of `A` cuts it
off. -/
structure IsTrivialArc (A : Set M) (D : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Prop where
  continuousOn : ContinuousOn D (closedBall 0 1)
  injOn : InjOn D (closedBall 0 1)
  mem_tube_iff : ∀ w ∈ closedBall (0 : ℂ) 1,
    L.collar (D w, 0) ∈ f '' (univ ×ˢ closedBall 0 (1 / 2)) ↔ ‖w‖ = 1 ∧ w.im ≤ 0
  upper : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → L.collar (D w, 0) ∈ A
  lower : ∀ w : ℂ, ‖w‖ = 1 → w.im < 0 → L.collar (D w, 0) ∉ A

end SphereLevel

/-- Good levels of a gluing: one sphere in each manifold, with transverse traces, such that no arc
of intersection is trivial on either sphere. -/
structure Gluing.GoodLevels (S : Gluing) where
  /-- The sphere in the source. -/
  level : SphereLevel S.tube
  /-- The sphere in the target. -/
  dualLevel : SphereLevel S.dualTube
  transverse : ∀ x ∉ coreCircle S.tube, level.side x = 0 → dualLevel.side (S.map x) = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (level.side y, dualLevel.side (S.map y))) x)
  no_trivialArc : ∀ D, ¬ level.IsTrivialArc
    ((coreCircle S.tube)ᶜ ∩ {x | dualLevel.side (S.map x) = 0}) D
  no_dual_trivialArc : ∀ D, ¬ dualLevel.IsTrivialArc
    (S.map '' ((coreCircle S.tube)ᶜ ∩ {x | level.side x = 0})) D

end Canon.SpherePair

end
