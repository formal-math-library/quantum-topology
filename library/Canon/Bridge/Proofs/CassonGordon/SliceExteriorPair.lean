/-
A manifold bounded by the zero surgery with an extended character is a bounding pair.
-/
import Canon.Bridge.Proofs.CassonGordon.SmoothBoundary
import Canon.Knot.CassonGordonSignature
import Canon.Lemmas.AlgebraicTopology.BocksteinReduction
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.CassonGordon.Acyclicity.SurgeryCover
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.SignatureNeg

/-!
# Bounding pairs from a single boundary

If the boundary of a compact oriented 4-manifold is parametrised, continuously and injectively, by
the zero surgery of the lift of a knot, and a cocycle on the manifold restricts to the character
and a degree, then the manifold, with its orientation or the opposite one, is a bounding pair of
one copy.  The parametrisation is first made smooth inside the boundary; a collar of it then
gives a bordism with the surgery, whose fundamental cycle has the boundary required.

## Main results

* `Manifold.exists_isFundamentalCycle_boundary_eq_push`: a fundamental cycle with the given
  boundary.
* `Manifold.exists_isFundamentalCycle_boundary_eq_push_add`: for a continuous parametrisation,
  up to the boundary of a chain in the boundary.
* `Knot.IsSmoothCyclicBranchedCover.exists_boundingPair_of_boundary`.
-/

open CategoryTheory Simplicial AlgebraicTopology Metric Topology
open scoped Manifold ContDiff
open Set Function Knot.IsZeroSurgeryOfLift Knot.CassonGordon SingularHomology

noncomputable section

namespace Manifold

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {N : Type} [TopologicalSpace N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- **A fundamental cycle bounded by the parametrising manifold.**  When a closed connected
oriented 3-manifold is embedded onto the boundary of a compact oriented 4-manifold, some
orientation of the latter has a fundamental cycle whose boundary is the image of one of the
former. -/
theorem exists_isFundamentalCycle_boundary_eq_push (oW : Orientation (𝓡∂ 4) W)
    (oN : Orientation (𝓡 3) N) {g : C(N, W)} (hgi : Injective g)
    (hgr : range g = (𝓡∂ 4).boundary W) (hgs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ g)
    (hgd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) g x)) :
    ∃ (o' : Orientation (𝓡∂ 4) W) (z : singularChain W 4) (zN : singularChain N 3),
      IsFundamentalCycle o' z ∧ IsFundamentalCycle oN zN ∧
      singularChainBoundary W 4 z = singularChainPush 3 g zN := by
  let N₀ : BordismB.ClosedOrientedManifold 3 := { carrier := N, orientation := oN }
  obtain ⟨c, hc, hci, hc0⟩ :=
    exists_collar_of_embedding (m := 3) hgs hgi (fun x => hgr.le (mem_range_self x)) hgd
  have hbij : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c p) :=
    fun p => (hc p).bijective_mfderiv (by simp)
  have hpc := Orientation.preserves_comap oW c (hc.contMDiff.of_le (by simp)) hbij
  have : PreconnectedSpace (EuclideanHalfSpace 1) :=
    (Function.Surjective.connectedSpace (fun t => ⟨halfLineCoord t, halfLineMk_coord t⟩)
      continuous_halfLineMk).toPreconnectedSpace
  obtain ⟨o', ho'⟩ : ∃ o' : Orientation (𝓡∂ 4) W, (BordismB.halfLine.prod oN).Preserves o' c := by
    rcases Orientation.eq_or_eq_neg
      (oW.comap c (hc.contMDiff.of_le (by simp)) hbij) (BordismB.halfLine.prod oN) with h' | h'
    · exact ⟨oW, h' ▸ hpc⟩
    · rw [h'] at hpc
      exact ⟨-oW, Orientation.neg_preserves_iff.1 hpc⟩
  have hset : c '' {p | p.1.1 0 = 0} = range g := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, (hc0 p.2).symm.trans (congrArg c (Prod.ext (halfLine_ext
        ((halfLineCoord_mk_of_nonneg le_rfl).trans
          (show p.1.1 0 = 0 from hp).symm)) rfl))⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(halfLineMk 0, x), halfLineCoord_mk_of_nonneg le_rfl, hc0 x⟩
  let B : BordismB N₀ (BordismB.ClosedOrientedManifold.empty 3) :=
    { carrier := W
      orientation := o'
      inCollar := c
      outCollar := fun p => isEmptyElim p.2
      isLocalDiffeomorph_inCollar := hc
      injective_inCollar := hci
      preserves_inCollar := ho'
      isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
      injective_outCollar := fun p => isEmptyElim p.2
      reverses_outCollar := fun p => isEmptyElim p.2
      disjoint_range := disjoint_left.2 fun _ _ ⟨p, _⟩ => isEmptyElim p.2
      boundary_eq := by
        rw [← hgr, ← hset, eq_empty_of_forall_notMem fun x (hx : x ∈ (fun p :
            EuclideanHalfSpace 1 × (BordismB.ClosedOrientedManifold.empty 3).carrier =>
              (isEmptyElim p.2 : W)) '' {p | p.1.1 0 = 0}) =>
            hx.elim fun p _ => isEmptyElim p.2, union_empty] }
  obtain ⟨zN, hzN⟩ := N₀.exists_isFundamentalCycle
  obtain ⟨zE, hzE⟩ := (BordismB.ClosedOrientedManifold.empty 3).exists_isFundamentalCycle
  obtain ⟨z, hz, hdz⟩ := BordismB.exists_isFundamentalCycle_boundary_eq B hzN hzE
  have hend : B.inEnd = g := ContinuousMap.ext fun x => hc0 x
  rw [show zE = 0 from Finsupp.ext fun σ =>
    isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0)), map_zero, zero_sub, hend] at hdz
  exact ⟨-o', -z, zN, IsFundamentalCycle.neg_orientation (M := W) hz, hzN,
    by rw [map_neg]; exact neg_eq_iff_eq_neg.2 hdz⟩

/-- **A fundamental cycle bounded by a continuous parametrisation of the boundary**, up to the
boundary of a chain in the boundary. -/
theorem exists_isFundamentalCycle_boundary_eq_push_add (oW : Orientation (𝓡∂ 4) W)
    (oN : Orientation (𝓡 3) N) {g : C(N, W)} (hgi : Injective g)
    (hgr : range g = (𝓡∂ 4).boundary W) :
    ∃ (o' : Orientation (𝓡∂ 4) W) (z : singularChain W 4) (zN : singularChain N 3)
      (b : singularChain W 4), IsFundamentalCycle o' z ∧ IsFundamentalCycle oN zN ∧
      b ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4 ∧
      singularChainBoundary W 4 z = singularChainPush 3 g zN + singularChainBoundary W 4 b := by
  obtain ⟨g', hgi', hgr', hgs', hgd', H, hH⟩ := exists_homotopic_smooth_boundaryParam g hgi hgr
  obtain ⟨o', z, zN, hz, hzN, hdz⟩ :=
    exists_isFundamentalCycle_boundary_eq_push oW oN hgi' hgr' hgs' hgd'
  have hP := singularChainBoundary_prismOperator_succ H.toContinuousMap 2 zN
  rw [hzN.boundary_eq_zero, map_zero, sub_zero,
    show homotopySlice H.toContinuousMap 1 = g' from ContinuousMap.ext fun x => H.apply_one x,
    show homotopySlice H.toContinuousMap 0 = g from ContinuousMap.ext fun x => H.apply_zero x]
    at hP
  refine ⟨o', z, zN, prismOperator H.toContinuousMap 3 zN, hz, hzN,
    prismOperator_mem_singularChainsIn H.toContinuousMap 3 (fun x _ t => hH (t, x))
      (S := univ) ((mem_singularChainsIn_iff zN).2 fun _ _ _ => mem_univ _), ?_⟩
  · rw [hdz, hP, add_sub_cancel]

end Manifold

namespace Knot.IsSmoothCyclicBranchedCover

variable {n m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
  {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N} {χ : integralH1 M →+ ZMod m}

/-- **A manifold bounded by the surgery, over which the character extends, is a bounding pair**,
with one of its orientations. -/
theorem exists_boundingPair_of_boundary (hm : 0 < m) (h : IsSmoothCyclicBranchedCover n K o p)
    (hN : IsLiftMeridian K o p oN f μ) {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W]
    (oW : Manifold.Orientation (𝓡∂ 4) W) (g : C(N, W)) (hgi : Injective g)
    (hgr : range g = (𝓡∂ 4).boundary W) {a : singularCochain W (ZMod m × ℤ) 1}
    (ha : a ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1) (d : integralH1 N →+ ℤ) (hd : d μ = 1)
    (hval : ∀ c : singularChain ↥((p ⁻¹' K.carrier)ᶜ) 1, singularChainBoundary _ 1 c = 0 →
      Finsupp.linearCombination ℤ a (chainImage (g.comp f) c) =
        (χ (chainClass (chainImage ⟨Subtype.val, continuous_subtype_val⟩ c)),
          d (chainClass (chainImage f c)))) :
    ∃ (oW' : Manifold.Orientation (𝓡∂ 4) W) (z : singularChain W 4),
      IsCassonGordonBoundingPair K o p χ oW' 1 z a := by
  obtain ⟨-, _, ψ, _, -, hψ, -⟩ := id hN
  have : T2Space N := hψ.1
  have : CompactSpace N := hψ.2.1
  have : PathConnectedSpace N := (hN.exists_surjective_fundamentalGroup h).1
  obtain ⟨g', hgi', hgr', hgs', hgd', H, hH⟩ :=
    Manifold.exists_homotopic_smooth_boundaryParam g hgi hgr
  obtain ⟨oW', z, zN, hz, hzN, hdz⟩ :=
    Manifold.exists_isFundamentalCycle_boundary_eq_push oW oN hgi' hgr' hgs' hgd'
  refine ⟨oW', z, hm, one_pos, inferInstance, inferInstance, ha, N, inferInstance, inferInstance,
    inferInstance, oN, f, μ, d, fun _ => g', zN, 0, hN, hd, ?_, ?_, fun _ => ⟨hgs', hgd'⟩, hz, hzN,
    Submodule.zero_mem _, ?_, fun _ c hc => ?_⟩
  · intro x y he
    exact Prod.ext (Subsingleton.elim _ _) (hgi' he)
  · rw [← hgr']
    exact range_comp g' Prod.snd |>.trans (by rw [Prod.range_snd, image_univ])
  · rw [map_zero, add_zero, Fin.sum_univ_one]
    exact hdz
  · have hfc : singularChainBoundary N 1 (singularChainPush 1 f c) = 0 := by
      rw [singularChainBoundary_singularChainPush, hc, map_zero]
    have hP := singularChainBoundary_prismOperator_succ H.toContinuousMap 0
      (singularChainPush 1 f c)
    rw [hfc, map_zero, sub_zero,
      show homotopySlice H.toContinuousMap 1 = g' from ContinuousMap.ext fun x => H.apply_one x,
      show homotopySlice H.toContinuousMap 0 = g from ContinuousMap.ext fun x => H.apply_zero x,
      ← singularChainPush_comp, ← singularChainPush_comp] at hP
    exact (linearCombination_eq_of_singularChainBoundary_eq_sub ha _ hP).trans (hval c hc)

end Knot.IsSmoothCyclicBranchedCover
