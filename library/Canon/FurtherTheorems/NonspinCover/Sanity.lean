/-
Tests for spin structures on universal covers, images of fundamental classes and classifying maps.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Covering.PullbackAlong
import Canon.Lemmas.Covering.PullbackConnected
import Canon.Lemmas.FurtherTheory.CraneYetter.ProjectivePlaneSquares
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.HomotopyGroup.Contractible
import Canon.Lemmas.Manifold.FramePush
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.SpinTransport
import Canon.Lemmas.FurtherNotions.SpinReduction.ProjectivePlane
import Canon.Manifold.Models.BoundaryFrame
import Canon.Manifold.Models.ClosedBallSpin
import Canon.Manifold.Models.MoebiusThickening
import Canon.Manifold.Orientation.Sanity
import Canon.FurtherTheorems.NonspinCover
import Canon.Topology.ClassifyingMap
import Canon.Topology.EilenbergMacLane.Sanity
import Canon.Topology.UniversalPrincipalBundle.Sanity

/-!
# Tests for spin structures on universal covers and for images of fundamental classes

* Every connected manifold has a universal covering by a manifold, and the universal cover has a
  spin structure exactly when the total space of any universal covering by a local diffeomorphism
  has one, for any orientation and base frame.  The condition is the same at two points that a path
  joins.
* The universal cover of the open Möbius strip has a spin structure, though the strip is not even
  orientable, and so has that of the three-sphere.  That of the complex projective plane has none.
* Whether two maps carry the fundamental classes to one class does not depend on the fundamental
  cycles nor on the maps up to homotopy.  Constant maps carry them to zero, and the fundamental
  class is not zero.  A diffeomorphism is an orientation preserving homotopy equivalence when it
  preserves the orientations, and not when it reverses them.
* The pull-back of a universal covering along a classifying map is a universal covering, and the
  classifying maps of the universal cover as a principal bundle are classifying maps.  The identity
  is a classifying map exactly for spaces of type `K(G, 1)`, the map to a point exactly for simply
  connected spaces, and a constant map of the circle to itself is none.
-/

namespace FurtherTheorems.NonspinCover.Sanity

open AlgebraicTopology CategoryTheory ContinuousMap Manifold MonoidalCategory Module
open scoped ContDiff Topology

universe u v

section Covers

variable {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- Every connected manifold has a universal covering by a manifold. -/
theorem exists_isUniversalCovering [IsManifold I ∞ M] [ConnectedSpace M] (x : M) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : ChartedSpace H X) (_ : IsManifold I ∞ X)
      (_ : ConnectedSpace X) (p : X → M) (e : X),
      IsUniversalCovering p e x ∧ IsLocalDiffeomorph I I ∞ p := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace M›
  have hM := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners I M
  obtain ⟨X, _, p, hp, hs, hX⟩ := hM.exists_isCoveringMap_simplyConnectedSpace
  obtain ⟨e, he⟩ := hs x
  exact ⟨X, _, hp.isLocalHomeomorph.pullbackChartedSpace,
    hp.isLocalHomeomorph.isManifold_pullbackChartedSpace I ∞, inferInstance, p, e, ⟨hp, hX, he⟩,
    hp.isLocalHomeomorph.isLocalDiffeomorph_pullbackChartedSpace I ∞⟩

/-- The condition is the same at two points that a path joins. -/
theorem hasSpinUniversalCover_of_joined {x y : M} (h : Joined x y)
    (hx : HasSpinUniversalCover I x) : HasSpinUniversalCover I y := by
  obtain ⟨X, _, _, _, _, p, e, o, b, hp, hp', hb⟩ := hx
  obtain ⟨γ⟩ := h
  exact ⟨X, _, _, ‹_›, ‹_›, p, hp.1.liftPath γ e (γ.source.trans hp.2.2.symm) 1, o, b,
    ⟨hp.1, hp.2.1, (congrFun (hp.1.liftPath_lifts γ e _) 1).trans γ.target⟩, hp', hb⟩

variable [FiniteDimensional ℝ E]

/-- In positive dimension every point of an oriented manifold carries a frame. -/
theorem nonempty_orientedFrameBundle (k : Fin (finrank ℝ E)) [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (x : M) : Nonempty (OrientedFrameBundle o) :=
  have : Nonempty (Fin (finrank ℝ E)) := ⟨k⟩
  let b := (finBasis ℝ E).adjustToOrientation (o.toFun x)
  ⟨⟨(x, fun i => ⟨x, b i⟩), b, Basis.orientation_adjustToOrientation _ _, fun _ => rfl⟩⟩

open SpinStructureB OrientedFrameBundle in
/-- The universal cover has a spin structure exactly when the total space of any given universal
covering by a local diffeomorphism has one, for any orientation and any base frame. -/
theorem hasSpinUniversalCover_iff (k : Fin (finrank ℝ E)) {X : Type u} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [ConnectedSpace X] {p : X → M} {e : X} {x : M}
    (hp : IsUniversalCovering p e x) (hp' : IsLocalDiffeomorph I I ∞ p)
    (o : Manifold.Orientation I X) (b : OrientedFrameBundle o) :
    HasSpinUniversalCover I x ↔ Nonempty (SpinStructureB o b) := by
  refine ⟨?_, fun h => ⟨X, _, _, ‹_›, ‹_›, p, e, o, b, hp, hp', h⟩⟩
  rintro ⟨Y, _, _, _, _, q, f, oY, c, hq, hq', ⟨τ⟩⟩
  have := hp.2.1
  have := hq.2.1
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I X
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I Y
  obtain ⟨φ, hφ, -⟩ := hp.1.exists_homeomorph_of_simplyConnected hq.1 e f (hp.2.2.trans hq.2.2.symm)
  have hφ' : IsLocalDiffeomorph I I ∞ φ := fun y =>
    IsLocalDiffeomorphAt.of_comp_left φ.continuous.continuousAt (hq' (φ y)) (hφ ▸ hp' y)
  have hc : ContMDiff I I 1 φ := hφ'.contMDiff.of_le (by norm_num)
  have hb : ∀ y, Function.Bijective (mfderiv I I φ y) := fun y =>
    ((hφ' y).mfderivToContinuousLinearEquiv (by simp)).bijective
  have ho : (oY.comap φ hc hb).Preserves oY φ := Manifold.Orientation.preserves_comap _ _ _ _
  have key : ∀ b' : OrientedFrameBundle (oY.comap φ hc hb), Nonempty (SpinStructureB _ b') :=
    fun b' => ⟨pullMap ho hc rfl (τ.transport (joined c (pushMap ho hc rfl b')).somePath)⟩
  rcases Manifold.Orientation.eq_or_eq_neg o (oY.comap φ hc hb) with rfl | rfl
  · exact key b
  · obtain ⟨b', rfl⟩ := negVec_surjective k b
    exact (nonempty_neg_iff k b').2 (key b')

/-- A simply connected manifold is its own universal cover. -/
theorem hasSpinUniversalCover_iff_of_simplyConnectedSpace (k : Fin (finrank ℝ E))
    [IsManifold I ∞ M] [SimplyConnectedSpace M] (x : M) (o : Manifold.Orientation I M)
    (b : OrientedFrameBundle o) : HasSpinUniversalCover I x ↔ Nonempty (SpinStructureB o b) :=
  hasSpinUniversalCover_iff k (p := id) ⟨(Homeomorph.refl M).isCoveringMap, ‹_›, rfl⟩
    (Diffeomorph.refl I M ∞).isLocalDiffeomorph o b

end Covers

/-- The universal cover of the complex projective plane, the plane itself, has no spin structure. -/
theorem not_hasSpinUniversalCover_projectivePlane (x : Kirby.ProjectivePlane) :
    ¬ HasSpinUniversalCover (𝓡 4) x := by
  have := FurtherTheory.ProjectivePlaneSquare.simplyConnectedSpace
  rw [hasSpinUniversalCover_iff_of_simplyConnectedSpace (FurtherNotions.ProjectivePlaneSpin.idx 0) x _
    FurtherNotions.ProjectivePlaneSpin.base, not_nonempty_iff]
  exact FurtherNotions.ProjectivePlaneSpin.isEmpty_spinStructureB _ _

/-- The universal cover of the three-sphere has a spin structure. -/
theorem hasSpinUniversalCover_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    HasSpinUniversalCover (𝓡 3) x := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨0, by simp⟩
  obtain ⟨b⟩ := nonempty_orientedFrameBundle k (sphereOrientation 3) x
  obtain ⟨τ⟩ := ClosedBall.nonempty_spinStructure_four (ClosedBall.boundaryFrame 3 b)
  exact (hasSpinUniversalCover_iff_of_simplyConnectedSpace k x _ b).2 ⟨ClosedBall.boundarySpin τ⟩

/-- The projection of the plane onto the open Möbius strip is a covering map. -/
theorem isCoveringMap_moebiusStrip : IsCoveringMap MoebiusStrip.proj := by
  let : AddAction ℤ (ℝ × ℝ) :=
    { vadd n q := (q.1 + n, (-1 : ℝ) ^ n * q.2)
      zero_vadd q := by
        show (q.1 + ((0 : ℤ) : ℝ), (-1 : ℝ) ^ (0 : ℤ) * q.2) = q
        simp
      add_vadd m n q := by
        show (q.1 + ((m + n : ℤ) : ℝ), (-1 : ℝ) ^ (m + n) * q.2) =
          (q.1 + n + m, (-1 : ℝ) ^ m * ((-1 : ℝ) ^ n * q.2))
        rw [zpow_add₀ (by norm_num), mul_assoc, Int.cast_add, add_assoc, add_comm (m : ℝ)] }
  have h : IsAddQuotientCoveringMap MoebiusStrip.proj ℤ :=
    { toIsQuotientMap := MoebiusStrip.isQuotientMap_proj
      continuous_const_vadd n := by
        show Continuous fun q : ℝ × ℝ => (q.1 + n, (-1 : ℝ) ^ n * q.2)
        fun_prop
      apply_eq_iff_mem_orbit {p q} := by
        rw [eq_comm, MoebiusStrip.proj_eq_proj_iff]
        exact exists_congr fun n => eq_comm
      disjoint q := by
        refine ⟨{p | |p.1 - q.1| < 1 / 2}, (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds
          (by simp), ?_⟩
        rintro n ⟨_, ⟨p, hp, rfl⟩, hp'⟩
        have hp' : |p.1 + n - q.1| < 1 / 2 := hp'
        have hp : |p.1 - q.1| < 1 / 2 := hp
        rw [abs_lt] at hp hp'
        have h1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
        have h2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
        have h1 := Int.cast_lt.1 h1
        have h2 := Int.cast_lt.1 h2
        omega }
  exact h.isCoveringMap

/-- The plane is a universal covering of the open Möbius strip. -/
theorem isUniversalCovering_moebiusStrip (q : ℝ × ℝ) :
    IsUniversalCovering MoebiusStrip.proj q (MoebiusStrip.proj q) :=
  ⟨isCoveringMap_moebiusStrip, SimplyConnectedSpace.ofContractible _, rfl⟩

/-- The open Möbius strip has no spin structure, since it is not orientable, but its universal
cover, the plane, has one. -/
theorem hasSpinUniversalCover_moebiusStrip (x : MoebiusStrip) :
    HasSpinUniversalCover 𝓘(ℝ, ℝ × ℝ) x ∧
      IsEmpty (Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) MoebiusStrip) := by
  refine ⟨?_, isEmpty_orientation_moebiusStrip⟩
  obtain ⟨q, rfl⟩ := MoebiusStrip.proj_surjective x
  have hr : finrank ℝ (ℝ × ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  let L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq hr
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 L := L.contDiff.contMDiff
  have hb : ∀ y, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) L y) := fun y => by
    rw [mfderiv_eq_fderiv, L.fderiv]
    exact L.bijective
  let o := (Orientation.euclidean 2).comap L hc hb
  have ho : o.Preserves (Orientation.euclidean 2) L := Orientation.preserves_comap _ _ _ _
  obtain ⟨b⟩ := nonempty_orientedFrameBundle ⟨0, by simp⟩ o q
  exact ⟨ℝ × ℝ, _, _, inferInstance, inferInstance, MoebiusStrip.proj, q, o, b,
    isUniversalCovering_moebiusStrip q, MoebiusStrip.isLocalDiffeomorph_proj,
    ⟨SpinStructureB.pullMap ho hc hr (OrientedFrameBundle.planeSpin _ _)⟩⟩

section Classes

variable {m : ℕ} (M N P : BordismB (𝟙_ (BordismB.ClosedOrientedManifold m))
  (𝟙_ (BordismB.ClosedOrientedManifold m)))

/-- A bordism from the empty manifold to itself has no boundary. -/
theorem boundarylessManifold : BoundarylessManifold (𝓡∂ (m + 1)) M.carrier := by
  have h : IsEmpty (𝟙_ (BordismB.ClosedOrientedManifold m)).carrier :=
    inferInstanceAs (IsEmpty Empty)
  refine ModelWithCorners.Boundaryless.of_boundary_eq_empty ?_
  rw [M.boundary_eq]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2

variable {M N P}

/-- The condition does not depend on the fundamental cycles. -/
theorem sameImageClass_iff_forall {K : Type} [TopologicalSpace K] {f : C(M.carrier, K)}
    {g : C(N.carrier, K)} : SameImageClass M N f g ↔
      ∀ y z, IsFundamentalCycle M.orientation (n := m + 1) y →
        IsFundamentalCycle N.orientation (n := m + 1) z → ∃ w, singularChainBoundary K (m + 2) w =
          singularChainPush (m + 1) f y - singularChainPush (m + 1) g z := by
  have := boundarylessManifold M
  have := boundarylessManifold N
  constructor
  · rintro ⟨y', z', w, hy', hz', hw⟩ y z hy hz
    obtain ⟨u, hu⟩ := hy'.exists_boundary_eq_sub hy
    obtain ⟨v, hv⟩ := hz'.exists_boundary_eq_sub hz
    refine ⟨w + singularChainPush (m + 2) f u - singularChainPush (m + 2) g v, ?_⟩
    rw [map_sub, map_add, hw, singularChainBoundary_singularChainPush,
      singularChainBoundary_singularChainPush]
    show _ + singularChainPush (m + 1) f (singularChainBoundary M.carrier (m + 1 + 1) u) -
      singularChainPush (m + 1) g (singularChainBoundary N.carrier (m + 1 + 1) v) = _
    rw [hu, hv, map_sub, map_sub]
    abel
  · intro h
    obtain ⟨y, hy⟩ := exists_isFundamentalCycle_of_compactSpace M.orientation (n := m + 1) (by simp)
    obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_compactSpace N.orientation (n := m + 1) (by simp)
    obtain ⟨w, hw⟩ := h y z hy hz
    exact ⟨y, z, w, hy, hz, hw⟩

theorem sameImageClass_of_homotopic {K : Type} [TopologicalSpace K] {f g : C(M.carrier, K)}
    (h : f.Homotopic g) : SameImageClass M M f g := by
  have := boundarylessManifold M
  obtain ⟨y, hy⟩ := exists_isFundamentalCycle_of_compactSpace M.orientation (n := m + 1) (by simp)
  obtain ⟨G⟩ := h.symm
  refine ⟨y, y, prismOperator G.toContinuousMap (m + 1) y, hy, hy, ?_⟩
  rw [singularChainBoundary_prismOperator_succ, hy.boundary_eq_zero, map_zero, sub_zero]
  congr 2 <;> congr 1 <;> ext x
  · exact (G.apply_one x)
  · exact (G.apply_zero x)

theorem isOrientationPreserving_of_preserves (ψ : M.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ N.carrier)
    (hψ : M.orientation.Preserves N.orientation ψ) :
    IsOrientationPreserving M N ψ.toHomeomorph.toHomotopyEquiv := by
  have := boundarylessManifold M
  obtain ⟨y, hy⟩ := exists_isFundamentalCycle_of_compactSpace M.orientation (n := m + 1) (by simp)
  refine ⟨y, _, 0, hy, hy.push_diffeomorph ψ hψ, ?_⟩
  rw [map_zero, ← singularChainPush_comp]
  exact (sub_self _).symm

theorem not_isOrientationPreserving_of_reverses [Nonempty N.carrier]
    (ψ : M.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ N.carrier)
    (hψ : M.orientation.Reverses N.orientation ψ) :
    ¬ IsOrientationPreserving M N ψ.toHomeomorph.toHomotopyEquiv := by
  have := boundarylessManifold N
  rintro ⟨y, z, w, hy, hz, hw⟩
  obtain ⟨x⟩ := ‹Nonempty N.carrier›
  refine hz.not_neg_orientation (x := x) BoundarylessManifold.isInteriorPoint ?_
  have h := (hy.push_diffeomorph (o' := -N.orientation) ψ hψ).add_singularChainBoundary (-w) rfl
  rw [map_neg, hw, singularChainPush_id] at h
  have e : ∀ a b : singularChain N.carrier (m + 1), a + -(a - b) = b := fun a b => by abel
  exact e _ z ▸ h

/-- The image of a cycle of positive degree under a constant map is a boundary. -/
theorem exists_boundary_eq_push_const {K : Type} [TopologicalSpace K] (a : K)
    {y : singularChain M.carrier (m + 1)} (hy : IsFundamentalCycle M.orientation y) :
    ∃ w, singularChainBoundary K (m + 2) w = singularChainPush (m + 1) (.const M.carrier a) y := by
  have := boundarylessManifold M
  obtain ⟨w, -, hw⟩ := exists_boundary_eq_of_contractibleSpace (S := {a})
    (singularChainPush_mem_singularChainsIn_of_forall (m + 1) (.const M.carrier a)
      (fun _ => rfl) y)
    (by rw [singularChainBoundary_singularChainPush, hy.boundary_eq_zero, map_zero])
  exact ⟨w, hw⟩

/-- The images of the fundamental classes under constant maps are zero. -/
theorem sameImageClass_const {K : Type} [TopologicalSpace K] (a b : K) :
    SameImageClass M N (.const _ a) (.const _ b) := by
  have := boundarylessManifold M
  have := boundarylessManifold N
  obtain ⟨y, hy⟩ := exists_isFundamentalCycle_of_compactSpace M.orientation (n := m + 1) (by simp)
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_compactSpace N.orientation (n := m + 1) (by simp)
  obtain ⟨u, hu⟩ := exists_boundary_eq_push_const a hy
  obtain ⟨v, hv⟩ := exists_boundary_eq_push_const b hz
  exact ⟨y, z, u - v, hy, hz, by rw [map_sub, hu, hv]⟩

/-- The fundamental class of a manifold with a point is not zero. -/
theorem not_sameImageClass_id_const [Nonempty M.carrier] (a : M.carrier) :
    ¬ SameImageClass M M (.id _) (.const _ a) := by
  have := boundarylessManifold M
  rintro ⟨y, z, w, hy, hz, hw⟩
  obtain ⟨v, hv⟩ := exists_boundary_eq_push_const a hz
  refine hy.ne_boundary (w + v) ?_
  rw [map_add]
  exact (congrArg₂ (· + ·) hw hv).trans (by rw [singularChainPush_id, sub_add_cancel])

end Classes

section Classifying

variable {X K E : Type*} [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace E]

/-- A classifying map classifies the universal cover: the pull-back of a universal covering of the
target along it is a universal covering. -/
theorem isUniversalCovering_pullback {c : C(X, K)} (hc : IsClassifyingMap c) {p : E → K} {e : E}
    {x : X} (hp : IsUniversalCovering p e (c x)) :
    IsUniversalCovering (fun z : {z : X × E // c z.1 = p z.2} => z.1.1)
      ⟨(x, e), hp.2.2.symm⟩ x := by
  obtain ⟨hp, hE, he⟩ := hp
  have := hc.1
  have hq := hp.pullback_fst c.continuous
  have hj : ∀ z : {z : X × E // c z.1 = p z.2}, Joined z ⟨(x, e), he.symm⟩ := by
    intro z
    let γ : Path z.1.1 x := PathConnectedSpace.somePath _ _
    have h1 : Joined z (hq.liftPath γ z γ.source 1) := ⟨⟨_, hq.liftPath_zero _ _ _, rfl⟩⟩
    have h2 : (hq.liftPath γ z γ.source 1).1.1 = x :=
      (congrFun (hq.liftPath_lifts γ z γ.source) 1).trans γ.target
    refine h1.trans ?_
    generalize hq.liftPath γ z γ.source 1 = w at h2
    obtain ⟨⟨y, f⟩, hf⟩ := w
    obtain rfl : y = x := h2
    obtain ⟨g, hg⟩ := hp.monodromy_surjective_of_pathConnected ⟨f, hf.symm⟩ ⟨e, he⟩
    obtain ⟨α, rfl⟩ := (hc.2 y).2.2 g
    induction α using Path.Homotopic.Quotient.ind with | mk α =>
    have hs := (α.map c.continuous).source.trans hf
    refine joined_pullback_of_forall_eq α (hp.liftPath (α.map c.continuous) f hs)
      (fun t => (congrFun (hp.liftPath_lifts (α.map c.continuous) f hs) t).symm) _ _ ?_ ?_
    · rw [hp.liftPath_zero]
    · exact congrArg (y, ·) (congrArg Subtype.val hg).symm
  refine ⟨hq, simply_connected_iff_loops_nullhomotopic.2 ⟨⟨⟨⟨(x, e), he.symm⟩⟩, fun z z' =>
    (hj z).trans (hj z').symm⟩, fun z Γ => ?_⟩, rfl⟩
  let α : Path z.1.1 z.1.1 := Γ.map (continuous_fst.comp continuous_subtype_val)
  obtain ⟨B⟩ := (simply_connected_iff_loops_nullhomotopic.1 hE).2 z.1.2
    (Γ.map (continuous_snd.comp continuous_subtype_val))
  have hα : (α.map c.continuous).Homotopic (Path.refl (c z.1.1)) :=
    ⟨(ContinuousMap.HomotopyRel.compContinuousMap B ⟨p, hp.continuous⟩).cast
      (ContinuousMap.ext fun t => (Γ t).2.symm) (ContinuousMap.ext fun _ => z.2.symm)⟩
  have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl z.1.1)) :=
    (hc.2 z.1.1).2.1 (Quotient.sound hα)
  exact Quotient.exact (hq.injective_path_homotopic_map z z
    (a₁ := Path.Homotopic.Quotient.mk Γ) (a₂ := Path.Homotopic.Quotient.mk (Path.refl z)) h1)

/-- For a discrete group, a classifying map of a principal bundle with simply connected total space
is a classifying map of the universal cover. -/
theorem isClassifyingMap_of_isPrincipalBundle {G P : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [TopologicalSpace P] [SimplyConnectedSpace P]
    [MulAction G E] [MulAction G P] {π : E → K} {p : P → X} {c : C(X, K)}
    (h : IsPrincipalBundle.IsClassifyingMap G π p c) : IsClassifyingMap c := by
  obtain ⟨hπ, hp, f, hf, hc⟩ := h
  have := hπ.contractibleSpace
  have hπ := hπ.isPrincipalBundle
  have q := hp.isQuotientCoveringMap.isCoveringMap
  have q' := hπ.isQuotientCoveringMap.isCoveringMap
  have := hπ.surjective.pathConnectedSpace hπ.continuous
  refine ⟨hp.surjective.pathConnectedSpace hp.continuous, fun x => ?_⟩
  obtain ⟨e, rfl⟩ := hp.surjective x
  have key : ∀ α : FundamentalGroup X (p e), (q'.monodromy (FundamentalGroup.map c (p e) α)
      ⟨f e, hc e⟩ : E) = f (q.monodromy α ⟨e, rfl⟩) := by
    intro α
    induction α using Quotient.inductionOn with | _ a =>
    exact q'.monodromy_mk_eq_of_lift (a.map c.continuous) ⟨f e, hc e⟩
      (Γ := f ∘ q.liftPath a e a.source) (f.continuous.comp (q.liftPath a e a.source).continuous)
      (fun t => (hc _).trans (congrArg c (congrFun (q.liftPath_lifts a e a.source) t)))
      (congrArg f (q.liftPath_zero a e a.source))
  have hb : Function.Bijective (FundamentalGroup.map c (p e)) := by
    refine ⟨fun α β h => q.monodromy_injective_of_simplyConnected ⟨e, rfl⟩ (Subtype.ext ?_),
      fun β => ?_⟩
    · obtain ⟨g, hg⟩ := hp.exists_smul_eq ((q.monodromy α ⟨e, rfl⟩).2.trans
        (q.monodromy β ⟨e, rfl⟩).2.symm)
      have h₁ := (key α).symm.trans ((congrArg (fun γ => (q'.monodromy γ ⟨f e, hc e⟩ : E)) h).trans
        (key β))
      rw [← hg, hf] at h₁
      rw [hπ.eq_one_of_smul_eq h₁.symm, one_smul] at hg
      exact hg
    · obtain ⟨g, hg⟩ := hπ.exists_smul_eq ((hc e).trans (q'.monodromy β ⟨f e, hc e⟩).2.symm)
      obtain ⟨α, hα⟩ := q.monodromy_surjective_of_pathConnected ⟨e, rfl⟩ ⟨g • e, hp.map_smul g e⟩
      refine ⟨α, q'.monodromy_injective_of_simplyConnected ⟨f e, hc e⟩ (Subtype.ext ?_)⟩
      exact (key α).trans ((congrArg (fun z => f z.1) hα).trans ((hf g e).trans hg))
  exact ⟨(IsEilenbergMacLaneOneB.of_isUniversalCovering ⟨q', inferInstance, hc e⟩
    fun z n hn => have : Nonempty (Fin n) := ⟨0, by omega⟩
      HomotopyGroup.subsingleton_of_contractibleSpace z).congr_mulEquiv
        (MulEquiv.ofBijective _ hb).symm, hb⟩

/-- The identity is a classifying map exactly when the space is of type `K(G, 1)`. -/
theorem isClassifyingMap_id_iff (x : X) :
    IsClassifyingMap (.id X) ↔ IsEilenbergMacLaneOneB (FundamentalGroup X x) X := by
  refine ⟨fun h => (h.2 x).1, fun h => ?_⟩
  have := h.1
  refine ⟨this, fun y => ⟨h.congr_mulEquiv
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y), ?_⟩⟩
  have hid : ⇑(FundamentalGroup.map (.id X) y) = id :=
    funext fun g => FundamentalGroup.map_id_apply y g
  rw [hid]
  exact Function.bijective_id

/-- The identity of the circle is a classifying map. -/
theorem isClassifyingMap_id_circle : IsClassifyingMap (.id Circle) :=
  (isClassifyingMap_id_iff 1).2
    (IsEilenbergMacLaneOneB.circle.congr_mulEquiv (Circle.fundamentalGroupEquiv 1).symm)

/-- The identity of the two-sphere is an isomorphism of fundamental groups, but it is not a
classifying map: the target is not of type `K(G, 1)`. -/
theorem not_isClassifyingMap_id_sphere :
    ¬ IsClassifyingMap (.id (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := fun h =>
  have := h.1
  have ⟨x⟩ := PathConnectedSpace.nonempty (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  IsEilenbergMacLaneOneB.not_sphere_two _ ((isClassifyingMap_id_iff x).1 h)

/-- The constant map to a point is a classifying map exactly for simply connected spaces. -/
theorem isClassifyingMap_const_iff :
    IsClassifyingMap (.const X ()) ↔ SimplyConnectedSpace X := by
  constructor
  · intro h
    refine simply_connected_iff_loops_nullhomotopic.2 ⟨h.1, fun x γ => ?_⟩
    have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) :=
      (h.2 x).2.1 (Subsingleton.elim _ _)
    exact Quotient.exact h1
  · intro h
    refine ⟨inferInstance, fun x => ⟨?_, fun a b _ => Subsingleton.elim a b, fun b =>
      ⟨1, Subsingleton.elim _ _⟩⟩⟩
    have := uniqueOfSubsingleton (1 : FundamentalGroup X x)
    exact (IsEilenbergMacLaneOneB.of_module Unit).congr_mulEquiv MulEquiv.ofUnique

/-- A constant map of the circle to itself is not a classifying map, although the circle is of type
`K(π₁(S¹), 1)`. -/
theorem not_isClassifyingMap_const_circle (z : Circle) :
    ¬ IsClassifyingMap (.const Circle z) := by
  intro h
  have h1 : ∀ g : FundamentalGroup Circle 1, FundamentalGroup.map (.const Circle z) 1 g = 1 :=
    fun g => by induction g using Quotient.inductionOn with | _ l => rfl
  have h2 : Subsingleton (FundamentalGroup Circle 1) :=
    ⟨fun a b => (h.2 1).2.1 ((h1 a).trans (h1 b).symm)⟩
  exact not_subsingleton (Multiplicative ℤ) (Circle.fundamentalGroupEquiv 1).symm.subsingleton

end Classifying

end FurtherTheorems.NonspinCover.Sanity
