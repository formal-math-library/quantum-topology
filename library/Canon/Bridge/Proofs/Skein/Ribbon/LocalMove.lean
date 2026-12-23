import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Moving a closed ribbon graph by maps given near it

A closed ribbon graph may be moved by one smooth family of maps near its strands and a second one
near its coupons, as long as at every time the maps are injective and immersive on the graph and
agree at the places of the coupons, with tangent maps that agree there up to positive factors on
the side and on the normal of the side. The maps need not extend to the manifold and need not be
the same on the strands and on the coupons, so that a displacement depending only on the height may
straighten strands next to a coupon that is moved affinely.

## Main definitions

* `RibbonSkein.OtherBridge.GraphMove`: such a pair of families of maps.

## Main results

* `RibbonSkein.OtherBridge.GraphMove.exists_isIsotopic`: the moved graph is isotopic, and its
  picture is the moved picture.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph EmbeddedRibbonGraph RibbonPieces differential
  arcEnd_mem_Icc)

universe u v w

/-- A smooth function that is the identity on the unit interval and stays near it. -/
theorem exists_squash {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ∈ Icc (0 : ℝ) 1, f =ᶠ[𝓝 x] id) ∧
      ∀ x, f x ∈ Icc (-ε) (1 + ε) := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 + ε / 2, 1 / 2 + ε, by linarith, by linarith⟩
  refine ⟨fun x => b x * x, b.contDiff.mul contDiff_id, fun x hx => ?_, fun x => ?_⟩
  · have hb : ∀ᶠ y in 𝓝 x, b y = 1 := by
      filter_upwards [(Metric.isOpen_ball (x := (1 / 2 : ℝ)) (ε := b.rIn)).mem_nhds
        (show x ∈ _ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          show -(1 / 2 + ε / 2) < x - 1 / 2 ∧ x - 1 / 2 < 1 / 2 + ε / 2
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)] with y hy
      exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    filter_upwards [hb] with y hy
    simp [hy]
  · rcases le_or_gt (dist x (1 / 2)) (1 / 2 + ε) with hx | hx
    · rw [Real.dist_eq, abs_le] at hx
      have h0 := b.nonneg (x := x)
      have h1 := b.le_one (x := x)
      constructor <;> rcases le_total 0 x with h | h <;> nlinarith
    · have h0 : b x = 0 := b.zero_of_le_dist hx.le
      simp only [h0, zero_mul, mem_Icc]
      constructor <;> linarith

/-- A square has a smooth map of the plane into any neighbourhood that fixes it. -/
theorem exists_squash_plane {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h : Icc (0 : ℝ × ℝ) 1 ⊆ U) :
    ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧ (∀ p ∈ Icc (0 : ℝ × ℝ) 1, ρ =ᶠ[𝓝 p] id) ∧
      ∀ p, ρ p ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ := isCompact_Icc.exists_thickening_subset_open hU h
  obtain ⟨f, hf, hfid, hfmem⟩ := exists_squash (half_pos hδ)
  refine ⟨Prod.map f f, (hf.comp contDiff_fst).prodMk (hf.comp contDiff_snd), fun p hp => ?_,
    fun p => hδU ?_⟩
  · exact Filter.EventuallyEq.prodMap (hfid p.1 ⟨hp.1.1, hp.2.1⟩) (hfid p.2 ⟨hp.1.2, hp.2.2⟩)
      |>.trans (Filter.Eventually.of_forall fun _ => rfl) |>.filter_mono (nhds_prod_eq.le)
  · rw [Metric.mem_thickening_iff]
    refine ⟨(max 0 (min 1 (f p.1)), max 0 (min 1 (f p.2))), ⟨⟨le_max_left _ _, le_max_left _ _⟩,
      ⟨max_le zero_le_one (min_le_left _ _), max_le zero_le_one (min_le_left _ _)⟩⟩, ?_⟩
    have key : ∀ y ∈ Icc (-(δ / 2)) (1 + δ / 2), dist y (max 0 (min 1 y)) < δ := fun y hy => by
      rw [Real.dist_eq, abs_lt]
      rcases le_total y 0 with h0 | h0
      · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]
        constructor <;> linarith [hy.1]
      · rcases le_total y 1 with h1 | h1
        · rw [min_eq_right h1, max_eq_right h0]
          constructor <;> linarith
        · rw [min_eq_left h1, max_eq_right zero_le_one]
          constructor <;> linarith [hy.2]
    exact max_lt (key _ (hfmem p.1)) (key _ (hfmem p.2))

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The tangent maps of a family of maps that is smooth over an open set form a smooth family
over it. -/
theorem contMDiffOn_tangentMap_family {g : ℝ → M → M} {U : Set M} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => g p.1 p.2) (univ ×ˢ U)) :
    ContMDiffOn (𝓘(ℝ).prod I.tangent) I.tangent ∞
      (fun p : ℝ × TangentBundle I M => tangentMap I I (g p.1) p.2)
      (univ ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) := by
  have hO : IsOpen (univ ×ˢ U : Set (ℝ × M)) := isOpen_univ.prod hU
  have h := hg.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hO.uniqueMDiffOn
  have e := contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (I' := I) (M := ℝ) (M' := M)
    (n := ∞)
  have hi := e.comp (((Bundle.contMDiff_zeroSection ℝ _).comp
    (contMDiff_fst (I := 𝓘(ℝ)) (J := I.tangent) (M := ℝ) (N := TangentBundle I M) (n := ∞))).prodMk
      contMDiff_snd)
  refine (h.comp hi.contMDiffOn fun p hp => ⟨trivial, hp.2⟩).congr fun p hp => ?_
  obtain ⟨s, ⟨x, v⟩⟩ := p
  have hmem : ((s, x) : ℝ × M) ∈ (univ ×ˢ U : Set (ℝ × M)) := ⟨trivial, hp.2⟩
  have hd : MDifferentiableAt (𝓘(ℝ).prod I) I (fun p : ℝ × M => g p.1 p.2) (s, x) :=
    ((hg _ hmem).contMDiffAt (hO.mem_nhds hmem)).mdifferentiableAt (by simp)
  simp only [Function.comp_apply, equivTangentBundleProd, tangentMap, tangentMapWithin]
  congr 1
  show mfderiv I I (g s) x v =
    mfderivWithin (𝓘(ℝ).prod I) I (fun p : ℝ × M => g p.1 p.2) (univ ×ˢ U) (s, x) ((0 : ℝ), v)
  rw [mfderivWithin_of_mem_nhds (hO.mem_nhds hmem)]
  refine ((mfderiv_prod_eq_add_apply hd).trans ?_).symm
  show mfderiv 𝓘(ℝ) I (fun z : ℝ => g z x) s (0 : ℝ) + mfderiv I I (g s) x v = _
  exact (congrArg (· + _) (map_zero _)).trans (zero_add _)

/-- Two families of maps, one near the strands and one near the coupons of a closed graph, that
keep it a closed graph at the times of the unit interval and start with the identity. -/
structure GraphMove (T : ClosedEmbeddedRibbonGraph κ Coupon I M) where
  /-- The maps near the strands. -/
  strandMap : ℝ → M → M
  /-- The maps near the coupons. -/
  couponMap : ℝ → M → M
  /-- Where the first maps are smooth. -/
  strandNhd : Set M
  /-- Where the second maps are smooth. -/
  couponNhd : Set M
  isOpen_strandNhd : IsOpen strandNhd
  isOpen_couponNhd : IsOpen couponNhd
  curve_mem : ∀ e, ∀ t ∈ T.1.domain e, T.1.curve e t ∈ strandNhd
  coupon_mem : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ couponNhd
  smooth_strandMap :
    ContMDiffOn (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => strandMap p.1 p.2) (univ ×ˢ strandNhd)
  smooth_couponMap :
    ContMDiffOn (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => couponMap p.1 p.2) (univ ×ˢ couponNhd)
  strandMap_zero : ∀ x ∈ strandNhd, strandMap 0 x = x
  couponMap_zero : ∀ x ∈ couponNhd, couponMap 0 x = x
  immersed_strandMap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ e, ∀ t ∈ T.1.domain e,
    Injective (mfderiv I I (strandMap s) (T.1.curve e t))
  immersed_couponMap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
    Injective (mfderiv I I (couponMap s) (T.1.coupon c p))
  injOn_strandMap : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (strandMap s) (⋃ e, T.1.curve e '' T.1.domain e)
  injOn_couponMap : ∀ s ∈ Icc (0 : ℝ) 1,
    InjOn (couponMap s) (⋃ c, T.1.coupon c '' Icc (0 : ℝ × ℝ) 1)
  eq_of_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ e, ∀ t ∈ T.1.domain e, ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
    strandMap s (T.1.curve e t) = couponMap s (T.1.coupon c p) → T.1.curve e t = T.1.coupon c p
  agree : ∀ s ∈ Icc (0 : ℝ) 1, ∀ c (q : (T.1.label c).Port),
    strandMap s (T.1.coupon c ((T.1.label c).portPoint q)) =
      couponMap s (T.1.coupon c ((T.1.label c).portPoint q)) ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (mfderiv I I (strandMap s) (T.1.coupon c ((T.1.label c).portPoint q))
          (differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c) ((T.1.label c).portPoint q) (0, 1)) : E) =
        a • (mfderiv I I (couponMap s) (T.1.coupon c ((T.1.label c).portPoint q))
          (differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c) ((T.1.label c).portPoint q) (0, 1)) : E) ∧
      (mfderiv I I (strandMap s) (T.1.coupon c ((T.1.label c).portPoint q))
          (differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c) ((T.1.label c).portPoint q) (1, 0)) : E) =
        b • (mfderiv I I (couponMap s) (T.1.coupon c ((T.1.label c).portPoint q))
          (differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c) ((T.1.label c).portPoint q) (1, 0)) : E)

namespace GraphMove

variable {T : ClosedEmbeddedRibbonGraph κ Coupon I M} (m : GraphMove T)

/-- The picture moved by the final maps. -/
def movedPicture : Canon.Skein.RibbonPicture κ Coupon I M :=
  ((fun d => (tangentMap I I (m.strandMap 1) d.framed, tangentMap I I (m.strandMap 1) d.direction,
      d.colour)) '' (Canon.Skein.RibbonPicture.ofGraph T.1).ribbons,
    (fun c => (m.couponMap 1 ∘ c.1, c.2)) '' (Canon.Skein.RibbonPicture.ofGraph T.1).coupons)

/-- The pieces at a time, the coupons read through a squashing of the plane. -/
def pieces (ρ : Fin T.1.numCoupons → ℝ × ℝ → ℝ × ℝ) (s : ℝ) : RibbonPieces κ Coupon I M where
  numLoops := T.1.numLoops
  numEdges := T.1.numEdges
  numCoupons := T.1.numCoupons
  loop i t := tangentMap I I (m.strandMap s) (T.1.loop i t)
  edge i t := tangentMap I I (m.strandMap s) (T.1.edge i t)
  coupon c p := m.couponMap s (T.1.coupon c (ρ c p))
  loopColour := T.1.loopColour
  edgeColour := T.1.edgeColour
  label := T.1.label

include m in
/-- At a time the map near the strands is differentiable at their points. -/
theorem mdifferentiableAt_strandMap (s : ℝ) {x : M} (hx : x ∈ m.strandNhd) :
    MDifferentiableAt I I (m.strandMap s) x := by
  have := (m.smooth_strandMap.comp ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn
    (s := m.strandNhd) fun y hy => ⟨trivial, hy⟩)
  exact (this.contMDiffAt (m.isOpen_strandNhd.mem_nhds hx)).mdifferentiableAt (by simp)

include m in
/-- At a time the map near the coupons is differentiable at their points. -/
theorem mdifferentiableAt_couponMap (s : ℝ) {x : M} (hx : x ∈ m.couponNhd) :
    MDifferentiableAt I I (m.couponMap s) x := by
  have := (m.smooth_couponMap.comp ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn
    (s := m.couponNhd) fun y hy => ⟨trivial, hy⟩)
  exact (this.contMDiffAt (m.isOpen_couponNhd.mem_nhds hx)).mdifferentiableAt (by simp)

/-- The velocity of an arc of the moved pieces. -/
theorem velocity_edge (s : ℝ) (i : Fin T.1.numEdges) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) I (fun u => (tangentMap I I (m.strandMap s) (T.1.edge i u)).proj)
        (Icc 0 1) t (1 : ℝ) : E) =
      mfderiv I I (m.strandMap s) (T.1.edge i t).proj
        (mfderivWithin 𝓘(ℝ) I (fun u => (T.1.edge i u).proj) (Icc 0 1) t (1 : ℝ)) := by
  have h := mfderiv_comp_mfderivWithin t
    (m.mdifferentiableAt_strandMap s (m.curve_mem (Sum.inr i) t ht))
    (T.1.mdifferentiableWithinAt_edge i ht) ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
  exact DFunLike.congr_fun h (1 : ℝ)

/-- The velocity of a circle of the moved pieces. -/
theorem velocity_loop (s : ℝ) (i : Fin T.1.numLoops) (t : ℝ) :
    (mfderiv 𝓘(ℝ) I (fun u => (tangentMap I I (m.strandMap s) (T.1.loop i u)).proj) t (1 : ℝ) : E) =
      mfderiv I I (m.strandMap s) (T.1.loop i t).proj
        (mfderiv 𝓘(ℝ) I (fun u => (T.1.loop i u).proj) t (1 : ℝ)) := by
  have h := mfderiv_comp t (m.mdifferentiableAt_strandMap s (m.curve_mem (Sum.inl i) t trivial))
    ((T.1.isFramedLinkBand.contMDiff_proj i).mdifferentiable (by simp) t)
  exact DFunLike.congr_fun h (1 : ℝ)

/-- An injective linear map keeps two vectors independent. -/
theorem linearIndependent_pair_map {L : E →L[ℝ] E} (hL : Injective L)
    {v f : E} (h : LinearIndependent ℝ ![v, f]) : LinearIndependent ℝ ![L v, L f] := by
  have h' := LinearIndependent.pair_iff.1 h
  refine LinearIndependent.pair_iff.2 fun a b hab => h' a b (hL ?_)
  rw [map_add, map_smul, map_smul, map_zero]
  exact hab

/-- The derivative of a moved coupon. -/
theorem differential_coupon {ρ : Fin T.1.numCoupons → ℝ × ℝ → ℝ × ℝ}
    (hρ : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ρ c =ᶠ[𝓝 p] id) (s : ℝ) (c : Fin T.1.numCoupons)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (w : ℝ × ℝ) :
    (differential 𝓘(ℝ, ℝ × ℝ) I ((m.pieces ρ s).coupon c) p w : E) =
      mfderiv I I (m.couponMap s) (T.1.coupon c p)
          (differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c) p w) := by
  have hev : (m.pieces ρ s).coupon c =ᶠ[𝓝 p] m.couponMap s ∘ T.1.coupon c := by
    filter_upwards [hρ c p hp] with q hq
    show m.couponMap s (T.1.coupon c (ρ c q)) = _
    rw [hq]
    rfl
  rw [differential, hev.mfderiv_eq, mfderiv_comp p
    (m.mdifferentiableAt_couponMap s (m.coupon_mem c p hp))
    ((T.1.smooth_coupon c).mdifferentiable (by simp) p)]
  rfl

/-- The pieces at a time of the unit interval are those of a graph. -/
theorem isValid_pieces [FiniteDimensional ℝ E] {ρ : Fin T.1.numCoupons → ℝ × ℝ → ℝ × ℝ}
    (hρs : ∀ c, ContDiff ℝ ∞ (ρ c)) (hρ : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ρ c =ᶠ[𝓝 p] id)
    (hρm : ∀ c p, T.1.coupon c (ρ c p) ∈ m.couponNhd) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (m.pieces ρ s).IsValid := by
  have hρp : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ρ c p = p := fun c p hp => (hρ c p hp).eq_of_nhds
  have hcp : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      (m.pieces ρ s).coupon c p = m.couponMap s (T.1.coupon c p) := fun c p hp => by
    show m.couponMap s (T.1.coupon c (ρ c p)) = _
    rw [hρp c p hp]
  have hsn : ContMDiffOn I I ∞ (m.strandMap s) m.strandNhd :=
    m.smooth_strandMap.comp ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn
      fun y hy => ⟨trivial, hy⟩
  have htm : ContMDiffOn I.tangent I.tangent ∞ (tangentMap I I (m.strandMap s))
      (Bundle.TotalSpace.proj ⁻¹' m.strandNhd) :=
    (contMDiffOn_tangentMap_family m.isOpen_strandNhd m.smooth_strandMap).comp
      ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn fun y hy => ⟨trivial, hy⟩
  have hmemS : ∀ e, ∀ t ∈ T.1.domain e, T.1.curve e t ∈ ⋃ e, T.1.curve e '' T.1.domain e :=
    fun e t ht => mem_iUnion.2 ⟨e, t, ht, rfl⟩
  have hmemC : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      T.1.coupon c p ∈ ⋃ c, T.1.coupon c '' Icc (0 : ℝ × ℝ) 1 :=
    fun c p hp => mem_iUnion.2 ⟨c, p, hp, rfl⟩
  have hT := T.1.isValid_pieces (P := ⟨T.1.numLoops, T.1.numEdges, T.1.numCoupons, T.1.loop,
      T.1.edge, T.1.coupon, T.1.loopColour, T.1.edgeColour, T.1.label⟩)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) T.1.smooth_coupon (fun _ => rfl)
  refine {
    isFramedLinkBand := ⟨fun i => ?_, fun i t => ?_, fun i j u t h => ?_, fun i t => ?_⟩
    smooth_edge := fun i => htm.comp (T.1.smooth_edge i) fun t ht => m.curve_mem (Sum.inr i) t ht
    independent_edge := fun i t ht => ?_
    smooth_coupon := fun c => ?_
    immersed_coupon := fun c p hp => ?_
    injOn_edge := fun x hx y hy h => ?_
    injOn_coupon := fun x hx y hy h => ?_
    loop_ne_edge := fun i j u t ht h => ?_
    loop_notMem_coupon := ?_
    edge_notMem_coupon := ?_
    free_notMem := ?_
    port_used := ?_
    attached := ?_ }
  · exact htm.comp_contMDiff (T.1.isFramedLinkBand.smooth i) fun t =>
      m.curve_mem (Sum.inl i) t trivial
  · show tangentMap I I (m.strandMap s) (T.1.loop i (t + 1)) = _
    rw [T.1.isFramedLinkBand.periodic i t]
    rfl
  · exact T.1.isFramedLinkBand.injective i j u t (m.injOn_strandMap s hs
      (hmemS (Sum.inl i) u trivial) (hmemS (Sum.inl j) t trivial) h)
  · show LinearIndependent ℝ ![(mfderiv 𝓘(ℝ) I
        (fun u => (tangentMap I I (m.strandMap s) (T.1.loop i u)).proj) t (1 : ℝ) : E),
      (mfderiv I I (m.strandMap s) (T.1.loop i t).proj (T.1.loop i t).2 : E)]
    refine (congrArg (fun v : E => LinearIndependent ℝ ![v, _]) (m.velocity_loop s i t)).mpr ?_
    exact linearIndependent_pair_map (E := E)
        (L := (mfderiv I I (m.strandMap s) (T.1.loop i t).proj : E →L[ℝ] E))
      (m.immersed_strandMap s hs (Sum.inl i) t trivial)
      (T.1.isFramedLinkBand.independent i t)
  · show LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) I
        (fun u => (tangentMap I I (m.strandMap s) (T.1.edge i u)).proj) (Icc 0 1) t (1 : ℝ) : E),
      (mfderiv I I (m.strandMap s) (T.1.edge i t).proj (T.1.edge i t).2 : E)]
    refine (congrArg (fun v : E => LinearIndependent ℝ ![v, _]) (m.velocity_edge s i ht)).mpr ?_
    exact linearIndependent_pair_map (E := E)
        (L := (mfderiv I I (m.strandMap s) (T.1.edge i t).proj : E →L[ℝ] E))
      (m.immersed_strandMap s hs (Sum.inr i) t ht)
      (T.1.independent_edge i t ht)
  · exact (m.smooth_couponMap.comp ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn
      fun y hy => ⟨trivial, hy⟩).comp_contMDiff ((T.1.smooth_coupon c).comp (hρs c).contMDiff)
        (hρm c)
  · intro v w h
    rw [m.differential_coupon hρ s c hp, m.differential_coupon hρ s c hp] at h
    exact T.1.immersed_coupon c p hp (m.immersed_couponMap s hs c p hp h)
  · exact T.1.injOn_edge hx hy (m.injOn_strandMap s hs (hmemS (Sum.inr x.1) x.2 hx)
      (hmemS (Sum.inr y.1) y.2 hy) h)
  · simp only [hcp _ _ hx, hcp _ _ hy] at h
    exact T.1.injOn_coupon hx hy (m.injOn_couponMap s hs (hmemC _ _ hx) (hmemC _ _ hy) h)
  · exact T.1.loop_ne_edge i j u t ht (m.injOn_strandMap s hs (hmemS (Sum.inl i) u trivial)
      (hmemS (Sum.inr j) t ht) h)
  · rintro i u c ⟨p, hp, h⟩
    rw [hcp c p hp] at h
    exact T.1.loop_notMem_coupon i u c
      ⟨p, hp, (m.eq_of_eq s hs (Sum.inl i) u trivial c p hp h.symm).symm⟩
  · rintro i t ht c ⟨p, hp, h⟩
    rw [hcp c p hp] at h
    exact T.1.edge_notMem_coupon i t ht c
      ⟨p, hp, (m.eq_of_eq s hs (Sum.inr i) t (Ioo_subset_Icc_self ht) c p hp h.symm).symm⟩
  · rintro ⟨i, b⟩ h c ⟨p, hp, he⟩
    rcases hx : T.1.endpoint (i, b) with ⟨c', q⟩ | k
    · obtain ⟨-, -, hat, -⟩ := T.1.attached i b c' q hx
      refine h ⟨⟨c', q⟩, ?_⟩
      show m.strandMap s (T.1.edge i ((b : ℕ) : ℝ)).proj = (m.pieces ρ s).coupon c' _
      exact (congrArg (m.strandMap s) hat).trans ((m.agree s hs c' q).1.trans
        (hcp c' _ ((T.1.label c').portPoint_mem q)).symm)
    · exact (T.2 ▸ k).elim0
  · rintro ⟨c, q⟩
    obtain ⟨⟨i, b⟩, hq⟩ := T.1.endpoint.surjective (Sum.inl ⟨c, q⟩)
    obtain ⟨-, -, hat, -⟩ := T.1.attached i b c q hq
    refine ⟨(i, b), ?_⟩
    show m.strandMap s (T.1.edge i ((b : ℕ) : ℝ)).proj = (m.pieces ρ s).coupon c _
    exact (congrArg (m.strandMap s) hat).trans ((m.agree s hs c q).1.trans
      (hcp c _ ((T.1.label c).portPoint_mem q)).symm)
  · intro i b c q h
    have hmem := (T.1.label c).portPoint_mem q
    have h' : m.strandMap s (T.1.edge i ((b : ℕ) : ℝ)).proj =
        m.couponMap s (T.1.coupon c ((T.1.label c).portPoint q)) := (hcp c _ hmem) ▸ h
    have heq := m.eq_of_eq s hs (Sum.inr i) _ (arcEnd_mem_Icc b) c _ hmem h'
    obtain ⟨hcol, hdir, a, e, hsgn, hae, hv, hf⟩ := hT.attached i b c q heq
    obtain ⟨-, a', b', ha', hb', hda, hdb⟩ := m.agree s hs c q
    refine ⟨hcol, hdir, a * a', e * b', ?_, ?_, ?_, ?_⟩
    · show 0 < if ((T.1.label c).portEnd q).2 then a * a' else -(a * a')
      change 0 < if ((T.1.label c).portEnd q).2 then a else -a at hsgn
      split_ifs at hsgn ⊢ <;> nlinarith
    · nlinarith [mul_pos ha' hb']
    · refine (m.velocity_edge s i (arcEnd_mem_Icc b)).trans ((?_ : _ = _).trans
        (congrArg ((a * a') • ·) (m.differential_coupon hρ s c hmem (0, 1))).symm)
      refine Eq.trans ?_ ((congrArg (fun v : E => a • v) hda).trans (mul_smul a a' _).symm)
      refine (congrArg (mfderiv I I (m.strandMap s) _) hv).trans ((map_smul _ _ _).trans ?_)
      exact congrArg (fun x : M => a • (mfderiv I I (m.strandMap s) x (differential 𝓘(ℝ, ℝ × ℝ) I
        (T.1.coupon c) ((T.1.label c).portPoint q) (0, 1)) : E)) heq
    · refine (?_ : _ = _).trans
        (congrArg ((e * b') • ·) (m.differential_coupon hρ s c hmem (1, 0))).symm
      refine Eq.trans ?_ ((congrArg (fun v : E => e • v) hdb).trans (mul_smul e b' _).symm)
      refine (congrArg (mfderiv I I (m.strandMap s) _) hf).trans ((map_smul _ _ _).trans ?_)
      exact congrArg (fun x : M => e • (mfderiv I I (m.strandMap s) x (differential 𝓘(ℝ, ℝ × ℝ) I
        (T.1.coupon c) ((T.1.label c).portPoint q) (1, 0)) : E)) heq

/-- **Moving by maps given near the graph**: the moved graph is isotopic to the graph and its
picture is the moved picture. -/
theorem exists_isIsotopic [FiniteDimensional ℝ E] :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon I M, T.IsIsotopic T' ∧
      Canon.Skein.RibbonPicture.ofGraph T'.1 = m.movedPicture := by
  have hsq : ∀ c, ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, ρ =ᶠ[𝓝 p] id) ∧ ∀ p, T.1.coupon c (ρ p) ∈ m.couponNhd :=
    fun c => exists_squash_plane (m.isOpen_couponNhd.preimage (T.1.smooth_coupon c).continuous)
      fun p hp => m.coupon_mem c p hp
  choose ρ hρs hρ hρm using hsq
  have hst : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hρp : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ρ c p = p := fun c p hp => (hρ c p hp).eq_of_nhds
  have hV : ∀ s : ℝ, (m.pieces ρ (Real.smoothTransition s)).IsValid := fun s =>
    m.isValid_pieces hρs hρ hρm (hst s)
  have hatt : ∀ s : ℝ, ∀ q, (m.pieces ρ (Real.smoothTransition s)).IsAttached q := by
    rintro s ⟨i, b⟩
    rcases hx : T.1.endpoint (i, b) with ⟨c', q⟩ | k
    · obtain ⟨-, -, hat, -⟩ := T.1.attached i b c' q hx
      refine ⟨⟨c', q⟩, ?_⟩
      show m.strandMap _ (T.1.edge i ((b : ℕ) : ℝ)).proj = m.couponMap _ (T.1.coupon c' (ρ c' _))
      exact (congrArg (m.strandMap _) hat).trans ((m.agree _ (hst s) c' q).1.trans
        (congrArg (fun p => m.couponMap _ (T.1.coupon c' p))
          (hρp c' _ ((T.1.label c').portPoint_mem q))).symm)
    · exact (T.2 ▸ k).elim0
  have hid : ∀ b : TangentBundle I M, b.proj ∈ m.strandNhd →
      tangentMap I I (m.strandMap 0) b = b := fun b hb => by
    have hev : m.strandMap 0 =ᶠ[𝓝 b.proj] id := by
      filter_upwards [m.isOpen_strandNhd.mem_nhds hb] with y hy using m.strandMap_zero y hy
    refine Bundle.TotalSpace.ext (m.strandMap_zero _ hb) (heq_of_eq ?_)
    show (mfderiv I I (m.strandMap 0) b.proj b.2 : E) = b.2
    rw [hev.mfderiv_eq, mfderiv_id]
    rfl
  have hsT : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).contMDiff
  refine ⟨(hV 1).toClosed (hatt 1), .rel _ _ ⟨
    fun i p => tangentMap I I (m.strandMap (Real.smoothTransition p.1)) (T.1.loop i p.2),
    fun i p => tangentMap I I (m.strandMap (Real.smoothTransition p.1)) (T.1.edge i p.2),
    fun c p => m.couponMap (Real.smoothTransition p.1) (T.1.coupon c (ρ c p.2)),
    fun i => ?_, fun i => ?_, fun c => ?_,
    fun s => ⟨(hV s).toClosed (hatt s), Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun i t => ?_, fun i t ht => ?_, fun c p hp => ?_,
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩, ?_⟩
  · exact (contMDiffOn_tangentMap_family m.isOpen_strandNhd m.smooth_strandMap).comp_contMDiff
      (hsT.prodMk ((T.1.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff))
      fun p => ⟨trivial, m.curve_mem (Sum.inl i) p.2 trivial⟩
  · exact (contMDiffOn_tangentMap_family m.isOpen_strandNhd m.smooth_strandMap).comp
      (hsT.contMDiffOn.prodMk ((T.1.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn
        fun p hp => hp.2)) fun p hp => ⟨trivial, m.curve_mem (Sum.inr i) p.2 hp.2⟩
  · exact m.smooth_couponMap.comp_contMDiff
      (((Real.smoothTransition.contDiff.comp contDiff_fst).contMDiff).prodMk
        ((T.1.smooth_coupon c).comp ((hρs c).comp contDiff_snd).contMDiff))
      fun p => ⟨trivial, hρm c p.2⟩
  · simp only [Real.smoothTransition.zero]
    exact hid _ (m.curve_mem (Sum.inl i) t trivial)
  · simp only [Real.smoothTransition.zero]
    exact hid _ (m.curve_mem (Sum.inr i) t ht)
  · simp only [Real.smoothTransition.zero, hρp c p hp]
    exact m.couponMap_zero _ (m.coupon_mem c p hp)
  · have h1 : Real.smoothTransition (1 : ℝ) = 1 := Real.smoothTransition.one
    set T' := (hV 1).toClosed (hatt 1) with hT'
    have hband : ∀ (e : T.1.Strand) t,
        T'.1.band e t = tangentMap I I (m.strandMap 1) (T.1.band e t) := fun e t => by
      rcases e with i | i <;>
        exact congrArg (fun r => tangentMap I I (m.strandMap r) _) h1
    have hdom : ∀ e : T.1.Strand, T'.1.domain e = T.1.domain e := fun e => by
      rcases e with i | i <;> rfl
    have hcol : ∀ e : T.1.Strand, T'.1.strandColour e = T.1.strandColour e := fun e => by
      rcases e with i | i <;> rfl
    have hvel : ∀ (e : T.1.Strand), ∀ t ∈ T.1.domain e, (T'.1.velocity e t : E) =
        mfderiv I I (m.strandMap 1) (T.1.curve e t) (T.1.velocity e t) := fun e t ht => by
      show (mfderivWithin 𝓘(ℝ) I (T'.1.curve e) (T'.1.domain e) t (1 : ℝ) : E) = _
      have hc : T'.1.curve e = fun u => (tangentMap I I (m.strandMap 1) (T.1.band e u)).proj :=
        funext fun u => congrArg Bundle.TotalSpace.proj (hband e u)
      rw [hc, hdom]
      rcases e with i | i
      · show (mfderivWithin 𝓘(ℝ) I _ univ t (1 : ℝ) : E) =
          mfderiv I I (m.strandMap 1) (T.1.loop i t).proj
            (mfderivWithin 𝓘(ℝ) I (fun u => (T.1.loop i u).proj) univ t (1 : ℝ))
        rw [mfderivWithin_univ, mfderivWithin_univ]
        exact m.velocity_loop 1 i t
      · exact m.velocity_edge 1 i ht
    refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) ?_
    · rintro ⟨e, t, ht, r, hr, rfl⟩
      change T.1.Strand at e
      rw [hdom] at ht
      refine ⟨_, ⟨e, t, ht, r, hr, rfl⟩, ?_⟩
      refine Prod.ext (hband e t).symm (Prod.ext ?_ (hcol e).symm)
      refine Bundle.TotalSpace.ext (congrArg Bundle.TotalSpace.proj (hband e t)).symm (heq_of_eq ?_)
      show (mfderiv I I (m.strandMap 1) (T.1.curve e t) (r • T.1.velocity e t) : E) =
        r • (T'.1.velocity e t : E)
      rw [hvel e t ht]
      exact map_smul _ _ _
    · rintro ⟨_, ⟨e, t, ht, r, hr, rfl⟩, rfl⟩
      refine ⟨e, t, (hdom e).symm ▸ ht, r, hr, ?_⟩
      refine Prod.ext (hband e t).symm (Prod.ext ?_ (hcol e).symm)
      refine Bundle.TotalSpace.ext (congrArg Bundle.TotalSpace.proj (hband e t)).symm (heq_of_eq ?_)
      show (mfderiv I I (m.strandMap 1) (T.1.curve e t) (r • T.1.velocity e t) : E) =
        r • (T'.1.velocity e t : E)
      rw [hvel e t ht]
      exact map_smul _ _ _
    · refine Eq.trans ?_ (range_comp
        (fun c : (Icc (0 : ℝ × ℝ) 1 → M) × Canon.CouponLabel κ Coupon =>
          (m.couponMap 1 ∘ c.1, c.2))
        fun c : Fin T.1.numCoupons => ((fun p : Icc (0 : ℝ × ℝ) 1 => T.1.coupon c p), T.1.label c))
      show (range fun c : Fin T.1.numCoupons => ((fun p : Icc (0 : ℝ × ℝ) 1 =>
        m.couponMap (Real.smoothTransition 1) (T.1.coupon c (ρ c p))), T.1.label c)) = _
      congr 1
      funext c
      refine Prod.ext (funext fun p => ?_) rfl
      show m.couponMap (Real.smoothTransition 1) (T.1.coupon c (ρ c p)) = _
      rw [h1, hρp c p p.2]
      rfl

end GraphMove

end RibbonSkein.OtherBridge
