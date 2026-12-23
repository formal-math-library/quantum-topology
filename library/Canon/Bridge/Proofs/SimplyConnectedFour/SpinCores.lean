/-
Spin and the removal of the core of a circle tube.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Link
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.TubesWithin
import Canon.Lemmas.Topology.ConvexPuncture
import Canon.Other.Proofs.Lemmas.Topology.CircleHom

/-!
# Spin and the removal of cores

An open set is spin as soon as it is spin off the core of a circle tube in it, and on a simply
connected set the class is unique, so it takes equal values on a tube and on its image under a
supported diffeomorphism.

## Main results

* `SimplyConnectedFour.isSpinOn_of_compl_core`: spin off a core gives spin.
* `SimplyConnectedFour.eq_of_simplyConnected`: uniqueness.
* `SimplyConnectedFour.apply_frameLoop_map`: invariance under supported diffeomorphisms.
-/

open Set Function Filter Topology Canon Module HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- Space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {Z : ClosedFour} {O : Set Z.carrier} {T U : CircleModel → Z.carrier}

/-- The tangent spaces have dimension four. -/
private theorem hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin

/-- A frame at a point of a set. -/
theorem nonempty_framesOn {x : Z.carrier} (hx : x ∈ O) :
    Nonempty ↥(framesOn Z.orientation O) := by
  obtain ⟨p, hp⟩ := Manifold.OrientedFrameBundle.exists_proj_eq Z.orientation
    (by rw [hE]; norm_num) x
  refine ⟨⟨Manifold.OrientedFrameBundle.otherHomeomorph hE p, ?_⟩⟩
  show Canon.PositiveFrames.foot Z.orientation.toOther 4 _ ∈ O
  rw [← proj_otherHomeomorph_symm hE, Homeomorph.symm_apply_apply]
  rwa [show Manifold.OrientedFrameBundle.proj p = x from hp]

/-- A simply connected set has at most one class which is one on all turns. -/
theorem eq_of_simplyConnected [SimplyConnectedSpace ↥O]
    {u v : singularHomology 1 ↥(framesOn Z.orientation O) →+ ZMod 2} (hu : IsTurnOdd u)
    (hv : IsTurnOdd v) : u = v := by
  obtain ⟨x, hx⟩ := (inferInstance : Nonempty ↥O)
  obtain ⟨p₀⟩ := nonempty_framesOn hx
  refine hu.eq_of_subsingleton hE p₀ (fun δ => addMonoidHom_ext_closedCurveClass fun γ => ?_) hv
  rw [closedCurveClass_eq_zero, map_zero, map_zero]

/-- A supported diffeomorphism carries the set into itself. -/
theorem IsSupportedIn.mapsTo {φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier}
    (hφ : IsSupportedIn φ O) : MapsTo φ O O := fun x hx => by
  obtain ⟨-, C, -, hCO, hfix⟩ := hφ
  by_contra hn
  have h := φ.injective (hfix (φ x) fun h => hn (hCO h))
  rw [h] at hn
  exact hn hx

/-- A positive diffeomorphism carries a tube to a tube. -/
theorem IsSupportedIn.circleTube {φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier}
    (hφ : IsSupportedIn φ O) (hU : IsCircleTube Z U) : IsCircleTube Z (φ ∘ U) :=
  ⟨fun p => IsLocalDiffeomorphAt.comp _ _ (hU.isLocalDiffeomorph p) (φ.isLocalDiffeomorph _),
    φ.injective.comp hU.injective, fun p =>
      Manifold.Orientation.PreservesAt.comp (hφ.1 _) (hU.preserves p)
        (φ.mdifferentiable (by simp) _)
        (hU.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))⟩

/-- **Supported diffeomorphisms keep the values** of the class of a simply connected open set. -/
theorem apply_frameLoop_map (hO : IsOpen O) [SimplyConnectedSpace ↥O]
    {u : singularHomology 1 ↥(framesOn Z.orientation O) →+ ZMod 2} (hu : IsTurnOdd u)
    {φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier} (hφ : IsSupportedIn φ O) (hU : IsCircleTube Z U)
    (hUO : ∀ θ, U (0, θ) ∈ O) :
    u (closedCurveClass ((hφ.circleTube hU).frameLoop fun θ => hφ.mapsTo (hUO θ))) =
      u (closedCurveClass (hU.frameLoop hUO)) := by
  have hd : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 φ O := (φ.contMDiff.of_le (by simp)).contMDiffOn
  let push := pushOn φ hO hd (fun x _ => hφ.1 x) hφ.mapsTo
  have h := eq_of_simplyConnected hu (hu.pull hO hd (fun x _ => hφ.1 x) hφ.mapsTo)
  conv_rhs => rw [h, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  refine congrArg (u ∘ closedCurveClass) (ContinuousMap.ext fun θ => ?_)
  exact (hU.pushOn_frameLoop (hφ.circleTube hU) hO φ.contMDiff (fun x _ => hφ.1 x) hφ.mapsTo hUO
    (fun θ => hφ.mapsTo (hUO θ)) rfl θ).symm

/-- The range of a tube is spin. -/
theorem isSpinOn_range_tube (hT : IsCircleTube Z T) : IsSpinOn Z.orientation (range T) := by
  obtain ⟨T₀, B, hT₀, -, -, -, hB, hT₀B⟩ :=
    exists_circleTube_spin (Z := Z) isOpen_univ ⟨T (0, 1), trivial⟩
  have : Nonempty CircleModel := ⟨(0, 1)⟩
  have hinv : invFun T ∘ T = id := invFun_comp hT.injective
  have hd : ∀ q, IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 3).prod (𝓡 1)) ∞ (invFun T) (T q) := fun q =>
    Manifold.isLocalDiffeomorphAt_of_comp_right (hT.isLocalDiffeomorph q) (hinv ▸
      (Diffeomorph.refl ((𝓡 3).prod (𝓡 1)) CircleModel ∞).isLocalDiffeomorph q)
  refine hB.pull hT.isOpen_range (g := T₀ ∘ invFun T) ?_ ?_ fun x _ => hT₀B _
  · rintro _ ⟨q, rfl⟩
    exact ((hT₀.isLocalDiffeomorph.contMDiff.contMDiffAt.comp _ (hd q).contMDiffAt).of_le
      (by simp)).contMDiffWithinAt
  · rintro _ ⟨q, rfl⟩
    refine Manifold.Orientation.PreservesAt.of_comp_right (hT.preserves q) ?_
      ((hT₀.isLocalDiffeomorph.contMDiff.contMDiffAt.comp _ (hd q).contMDiffAt).mdifferentiableAt
        (by simp)) (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    rw [comp_assoc, hinv]
    exact hT₀.preserves q

/-- Two open spin sets with path connected overlap have spin union when every class of the
overlap is the restriction of one of the second set. -/
theorem isSpinOn_union_of_factor {A B : Set Z.carrier} (hA : IsOpen A) (hB : IsOpen B)
    [PathConnectedSpace ↥(A ∩ B : Set Z.carrier)] (p₀ : ↥(framesOn Z.orientation (A ∩ B)))
    {u : singularHomology 1 ↥(framesOn Z.orientation A) →+ ZMod 2}
    {v : singularHomology 1 ↥(framesOn Z.orientation B) →+ ZMod 2} (hu : IsTurnOdd u)
    (hv : IsTurnOdd v)
    (hfac : ∀ δ : singularHomology 1 ↥(A ∩ B) →+ ZMod 2,
      ∃ δB : singularHomology 1 ↥B →+ ZMod 2, ∀ c : C(Circle, ↥(A ∩ B)),
        δB (closedCurveClass ((ContinuousMap.inclusion inter_subset_right).comp c)) =
          δ (closedCurveClass c)) :
    IsSpinOn Z.orientation (A ∪ B) := by
  obtain ⟨δ, hδ⟩ := (hu.restrictHom inter_subset_left).exists_sub hE p₀
    (hv.restrictHom inter_subset_right)
  obtain ⟨δB, hδB⟩ := hfac δ
  have key : ∀ a b c : ZMod 2, b = a + c → a = b + c := by decide
  have hfoot : ∀ γ : C(Circle, ↥(framesOn Z.orientation (A ∩ B))),
      (footOn Z.orientation B).comp ((ContinuousMap.inclusion
          (preimage_mono inter_subset_right :
            framesOn Z.orientation (A ∩ B) ⊆ framesOn Z.orientation B)).comp γ) =
        (ContinuousMap.inclusion inter_subset_right).comp
          ((footOn Z.orientation (A ∩ B)).comp γ) := fun γ =>
    ContinuousMap.ext fun θ => Subtype.ext rfl
  obtain ⟨w, hw, -, -⟩ := exists_isTurnOdd_union hE hA hB p₀ hu (hv.twist δB) fun γ => by
    have h1 := hδ γ
    rw [restrictHom_closedCurveClass, restrictHom_closedCurveClass] at h1
    refine key _ _ _ h1 |>.trans (congrArg (_ + ·) ?_)
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass, hfoot γ, hδB]
  exact ⟨w, hw⟩

/-- A tube is an embedding. -/
theorem isEmbedding_tube (hT : IsCircleTube Z T) : IsEmbedding T :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap hT.isLocalDiffeomorph.contMDiff.continuous
    hT.injective hT.isLocalDiffeomorph.isOpenMap).isEmbedding

/-- A tube off its core. -/
theorem offCore_eq (hT : IsCircleTube Z T) (hTO : range T ⊆ O) :
    (O \ circleCore T) ∩ range T = T '' (((univ : Set R3) \ {0}) ×ˢ univ) := by
  ext z
  constructor
  · rintro ⟨⟨-, hz⟩, p, rfl⟩
    exact ⟨p, ⟨⟨trivial, mt hT.mem_core_iff.2 hz⟩, trivial⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨hTO (mem_range_self p), mt hT.mem_core_iff.1 hp.1.2⟩, mem_range_self p⟩

/-- A point of a tube with nonzero normal part. -/
theorem mem_offCore (hT : IsCircleTube Z T) (hTO : range T ⊆ O) {a : R3} (ha : a ≠ 0)
    (θ : Circle) : T (a, θ) ∈ (O \ circleCore T) ∩ range T :=
  ⟨⟨hTO (mem_range_self _), mt hT.mem_core_iff.1 ha⟩, mem_range_self _⟩

/-- A parallel of the core, off the core. -/
def parallelMap (hT : IsCircleTube Z T) (hTO : range T ⊆ O) :
    C(Circle, ↥((O \ circleCore T) ∩ range T)) :=
  ⟨fun θ => ⟨T (parallelPoint, θ), mem_offCore hT hTO parallelPoint_ne_zero θ⟩,
    ((isEmbedding_tube hT).continuous.comp (Continuous.prodMk_right parallelPoint)).subtype_mk _⟩

/-- The angle along a tube. -/
def angleMap (hT : IsCircleTube Z T) : C(↥(range T), Circle) :=
  ⟨fun y => ((isEmbedding_tube hT).toHomeomorph.symm y).2,
    continuous_snd.comp (isEmbedding_tube hT).toHomeomorph.symm.continuous⟩

/-- Off the core every closed curve of a tube is homotopic to one on the parallel. -/
theorem homotopic_parallel (hT : IsCircleTube Z T) (hTO : range T ⊆ O)
    (c : C(Circle, ↥((O \ circleCore T) ∩ range T))) :
    c.Homotopic (((parallelMap hT hTO).comp
      ((angleMap hT).comp (ContinuousMap.inclusion inter_subset_right))).comp c) := by
  let e := (isEmbedding_tube hT).toHomeomorph
  have hT' : ∀ y, T (e.symm y) = (y : Z.carrier) := fun y =>
    congrArg Subtype.val (e.apply_symm_apply y)
  let σ : C(↥((O \ circleCore T) ∩ range T), ↥((univ : Set R3) \ {0})) :=
    ⟨fun y => ⟨(e.symm ⟨y, y.2.2⟩).1, trivial, fun h0 =>
      y.2.1.2 (hT' ⟨y, y.2.2⟩ ▸ hT.mem_core_iff.2 h0)⟩,
      (continuous_fst.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun y => y.2.2))).subtype_mk _⟩
  have : SimplyConnectedSpace ↥((univ : Set R3) \ {0}) :=
    convex_univ.isSimplyConnected_diff_singleton
      (by rw [finrank_euclideanSpace_fin]; norm_num) isOpen_univ (mem_univ _)
  obtain ⟨H⟩ := homotopic_of_simplyConnected (σ.comp c)
    (ContinuousMap.const Circle ⟨parallelPoint, trivial, parallelPoint_ne_zero⟩)
  let fc : C(Circle, Circle) := (angleMap hT).comp
    ((ContinuousMap.inclusion inter_subset_right).comp c)
  refine ⟨⟨⟨fun x => ⟨T ((H x).1, fc x.2), mem_offCore hT hTO (H x).2.2 _⟩,
    ((isEmbedding_tube hT).continuous.comp ((continuous_subtype_val.comp H.continuous).prodMk
      (fc.continuous.comp continuous_snd))).subtype_mk _⟩, fun θ => ?_, fun θ => ?_⟩⟩
  · refine Subtype.ext ?_
    show T ((H (0, θ)).1, fc θ) = _
    rw [H.apply_zero]
    exact hT' ⟨c θ, (c θ).2.2⟩
  · refine Subtype.ext ?_
    show T ((H (1, θ)).1, fc θ) = _
    rw [H.apply_one]
    rfl

/-- **Spin off a core gives spin.** -/
theorem isSpinOn_of_compl_core (hO : IsOpen O) (hT : IsCircleTube Z T) (hTO : range T ⊆ O)
    (hsp : IsSpinOn Z.orientation (O \ circleCore T)) : IsSpinOn Z.orientation O := by
  obtain ⟨u, hu⟩ := hsp
  obtain ⟨v, hv⟩ := isSpinOn_range_tube hT
  set A : Set Z.carrier := O \ circleCore T
  have hAo : IsOpen A := hO.sdiff hT.isClosed_core
  have hset := offCore_eq hT hTO
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hemb := isEmbedding_tube hT
  have hP : IsSimplyConnected ((univ : Set R3) \ {0}) :=
    convex_univ.isSimplyConnected_diff_singleton
      (by rw [finrank_euclideanSpace_fin]; norm_num) isOpen_univ (mem_univ _)
  have : PathConnectedSpace ↥(A ∩ range T) := isPathConnected_iff_pathConnectedSpace.1 (hset ▸
    (hP.isPathConnected.prod isPathConnected_univ).image
      hemb.continuous)
  let μ := parallelMap hT hTO
  let f := angleMap hT
  let r : C(↥(A ∩ range T), ↥(A ∩ range T)) :=
    μ.comp (f.comp (ContinuousMap.inclusion inter_subset_right))
  obtain ⟨p₀⟩ := nonempty_framesOn (μ 1).2
  have hAB : IsSpinOn Z.orientation (A ∪ range T) :=
    isSpinOn_union_of_factor hAo hT.isOpen_range p₀ hu hv fun δ =>
      ⟨δ.comp ((singularHomologyMap 1 μ).comp (singularHomologyMap 1 f)), fun c => by
        rw [closedCurveClass_eq_of_homotopic (homotopic_parallel hT hTO c)]
        show δ (singularHomologyMap 1 μ (singularHomologyMap 1 f _)) = _
        rw [singularHomologyMap_closedCurveClass, singularHomologyMap_closedCurveClass]
        rfl⟩
  have hunion : A ∪ range T = O := by
    ext z
    refine ⟨fun h => h.elim And.left (fun h => hTO h), fun h => ?_⟩
    by_cases hz : z ∈ circleCore T
    · exact Or.inr (image_subset_range _ _ hz)
    · exact Or.inl ⟨h, hz⟩
  exact hunion ▸ hAB

end SimplyConnectedFour

end
