import Canon.Bridge.Proofs.Skein.Ribbon.SpaceLift
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces

/-!
# The graphs of a step of isotopy

A step of isotopy of closed graphs given by curves and squares runs through closed graphs which
are numbered in any way.  Ends of arcs stay at their places, as these are isolated among all
places, so at every time the pieces of the step form a graph with the numbering, the colours and
the attachments of the first one.  For a chart of space the times at which this graph is upright
in the chart form an open set.

## Main definitions and results

* `RibbonSkein.OtherBridge.StepFamily`: smooth families of pieces forming closed graphs.
* `RibbonSkein.OtherBridge.StepFamily.member`: the graph at a time.
* `RibbonSkein.OtherBridge.StepFamily.isOpen_setOf_isUprightIn`.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour RibbonPieces arcEnd_mem_Icc differential)
open RibbonGraphB (unitSquare)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- For a map continuous on the product of the line with a compact set, the times at which it
carries the whole compact set into an open set form an open set. -/
theorem isOpen_setOf_forall_mem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : ℝ × X → Y} {K : Set X} (hK : IsCompact K) (hg : ContinuousOn g (univ ×ˢ K)) {U : Set Y}
    (hU : IsOpen U) : IsOpen {t : ℝ | ∀ x ∈ K, g (t, x) ∈ U} := by
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hg U hU
  refine isOpen_iff_mem_nhds.2 fun t ht => ?_
  have hsub : ({t} : Set ℝ) ×ˢ K ⊆ O := by
    rintro ⟨s, x⟩ ⟨rfl : s = t, hx⟩
    have : (s, x) ∈ g ⁻¹' U ∩ univ ×ˢ K := ⟨ht x hx, mem_univ _, hx⟩
    rw [hOeq] at this
    exact this.1
  obtain ⟨A, B, hA, -, htA, hKB, hAB⟩ := generalized_tube_lemma isCompact_singleton hK hO hsub
  refine Filter.mem_of_superset (hA.mem_nhds (htA rfl)) fun s hs x hx => ?_
  have : (s, x) ∈ O ∩ univ ×ˢ K := ⟨hAB ⟨hs, hKB hx⟩, mem_univ _, hx⟩
  rw [← hOeq] at this
  exact this.1

/-- Smooth families of circles, arcs and squares which begin with those of `T` and form a closed
graph, numbered in some way, at every time. -/
structure StepFamily (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) where
  /-- The circles. -/
  loop : Fin T.1.numLoops → ℝ × ℝ → TangentBundle (𝓡 3) M
  /-- The arcs. -/
  edge : Fin T.1.numEdges → ℝ × ℝ → TangentBundle (𝓡 3) M
  /-- The squares. -/
  coupon : Fin T.1.numCoupons → ℝ × (ℝ × ℝ) → M
  smooth_loop : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (loop i)
  smooth_edge : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (edge i) (univ ×ˢ Icc (0 : ℝ) 1)
  smooth_coupon : ∀ c, ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 3) ∞ (coupon c)
  exists_graph : ∀ s, ∃ S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M,
    S.1.HasPieces T.1 (fun i t => loop i (s, t)) (fun i t => edge i (s, t))
      fun c p => coupon c (s, p)
  loop_zero : ∀ i t, loop i (0, t) = T.1.loop i t
  edge_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, edge i (0, t) = T.1.edge i t
  coupon_zero : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, coupon c (0, p) = T.1.coupon c p

namespace StepFamily

variable {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} (F : StepFamily T)

/-- The pieces at a time. -/
abbrev pieces (s : ℝ) : RibbonPieces V (CouponColour V) (𝓡 3) M :=
  ⟨T.1.numLoops, T.1.numEdges, T.1.numCoupons, fun i t => F.loop i (s, t),
    fun i t => F.edge i (s, t), fun c p => F.coupon c (s, p), T.1.loopColour, T.1.edgeColour,
    T.1.label⟩

theorem contMDiff_coupon_at (s : ℝ) (c : Fin T.1.numCoupons) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p => F.coupon c (s, p) :=
  (F.smooth_coupon c).comp (contDiff_prodMk_right s).contMDiff

theorem isValid (s : ℝ) : (F.pieces s).IsValid := by
  obtain ⟨S, eL, eE, eC, -, he, hc, hL, hE, hC⟩ := F.exists_graph s
  exact S.1.isValid_pieces eL eE eC hc hL hE hC (F.contMDiff_coupon_at s) he

theorem isAttached (s : ℝ) (q : Fin T.1.numEdges × Fin 2) : (F.pieces s).IsAttached q := by
  obtain ⟨S, eL, eE, eC, -, -, hc, -, hE, hC⟩ := F.exists_graph s
  by_contra h
  obtain ⟨k, -⟩ := (S.1.not_isAttached_iff (P := F.pieces s) eE eC hc hE hC q.1 q.2).1 h
  exact (Fin.cast S.2 k).elim0

theorem continuous_endPoint (q : Fin T.1.numEdges × Fin 2) :
    Continuous fun s => (F.pieces s).endPoint q := by
  have h : ContinuousOn (fun p : ℝ × ℝ => (F.edge q.1 p).proj) (univ ×ˢ Icc (0 : ℝ) 1) :=
    ((Bundle.contMDiff_proj _).comp_contMDiffOn (F.smooth_edge q.1)).continuousOn
  exact h.comp_continuous (f := fun s : ℝ => (s, ((q.2 : ℕ) : ℝ)))
    (continuous_id.prodMk continuous_const)
    fun s => ⟨mem_univ _, arcEnd_mem_Icc q.2⟩

theorem continuous_portAt (x : Σ c, (T.1.label c).Port) :
    Continuous fun s => (F.pieces s).portAt x :=
  (F.smooth_coupon x.1).continuous.comp
    ((continuous_id.prodMk continuous_const) :
      Continuous fun s : ℝ => (s, (T.1.label x.1).portPoint x.2))

variable [T2Space M]

/-- **Attachments are kept**: an end stays at the place where it begins. -/
theorem endPoint_eq (s : ℝ) {i : Fin T.1.numEdges} {b : Fin 2} {x : Σ c, (T.1.label c).Port}
    (h : T.1.endpoint (i, b) = Sum.inl x) : (F.pieces s).endPoint (i, b)
    = (F.pieces s).portAt x := by
  set A : (Σ c, (T.1.label c).Port) → Set ℝ := fun y =>
    {s | (F.pieces s).endPoint (i, b) = (F.pieces s).portAt y} with hA
  have hclosed : ∀ y, IsClosed (A y) := fun y =>
    isClosed_eq (F.continuous_endPoint (i, b)) (F.continuous_portAt y)
  have hcompl : (A x)ᶜ = ⋃ y ∈ {y | y ≠ x}, A y := by
    ext t
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, hA, exists_prop]
    constructor
    · intro ht
      obtain ⟨y, hy⟩ := F.isAttached t (i, b)
      exact ⟨y, fun e => ht (e ▸ hy), hy⟩
    · rintro ⟨y, hy, hty⟩ ht
      exact hy ((F.isValid t).portAt_injective (hty.symm.trans ht))
  have hopen : IsOpen (A x) := by
    rw [← isClosed_compl_iff, hcompl]
    exact (toFinite _).isClosed_biUnion fun y _ => hclosed y
  have h0 : (0 : ℝ) ∈ A x := by
    obtain ⟨c, p⟩ := x
    obtain ⟨-, -, hproj, -⟩ := T.1.attached i b c p h
    show (F.edge i (0, _)).proj = F.coupon c (0, _)
    rw [F.edge_zero i _ (arcEnd_mem_Icc b), F.coupon_zero c _ ((T.1.label c).portPoint_mem p)]
    exact hproj
  exact eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed x, hopen⟩ ⟨0, h0⟩) s

/-- The graph at a time, numbered, coloured and attached as the first one. -/
def member (s : ℝ) : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M :=
  ⟨{ T.1 with
    loop := fun i t => F.loop i (s, t)
    edge := fun i t => F.edge i (s, t)
    coupon := fun c p => F.coupon c (s, p)
    isFramedLinkBand := (F.isValid s).isFramedLinkBand
    smooth_edge := (F.isValid s).smooth_edge
    independent_edge := (F.isValid s).independent_edge
    smooth_coupon := (F.isValid s).smooth_coupon
    immersed_coupon := (F.isValid s).immersed_coupon
    injOn_edge := (F.isValid s).injOn_edge
    injOn_coupon := (F.isValid s).injOn_coupon
    loop_ne_edge := (F.isValid s).loop_ne_edge
    loop_notMem_coupon := (F.isValid s).loop_notMem_coupon
    edge_notMem_coupon := (F.isValid s).edge_notMem_coupon
    end_notMem_coupon := fun _ _ e _ => (Fin.cast T.2 e).elim0
    attached := fun i b c p h =>
      let hP := F.endPoint_eq s h
      let ⟨h1, h2, h3⟩ := (F.isValid s).attached i b c p hP
      ⟨h1, h2, hP, h3⟩ }, T.2⟩

/-- The member at the time `0` has the pieces of the first graph. -/
theorem hasPieces_member_zero : (F.member 0).1.HasPieces T.1 T.1.loop T.1.edge T.1.coupon :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    F.loop_zero, F.edge_zero, F.coupon_zero⟩

/-- A graph with the pieces of a time has the pieces of the member at that time. -/
theorem hasPieces_of_time {s : ℝ} {S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
    (h : S.1.HasPieces T.1 (fun i t => F.loop i (s, t)) (fun i t => F.edge i (s, t))
      fun c p => F.coupon c (s, p)) :
    S.1.HasPieces (F.member s).1 (F.member s).1.loop (F.member s).1.edge (F.member s).1.coupon :=
  h

omit [T2Space M] in
theorem contDiffAt_inv_coupon {o : Manifold.Orientation (𝓡 3) M} (φ : SpaceChart o)
    (c : Fin T.1.numCoupons) {p : ℝ × (ℝ × ℝ)} (hp : F.coupon c p ∈ φ.image) :
    ContDiffAt ℝ ∞ (φ.inv ∘ F.coupon c) p :=
  contMDiffAt_iff_contDiffAt.1 ((φ.contMDiffOn_inv.contMDiffAt
    (φ.isOpen_image.mem_nhds hp)).comp p (F.smooth_coupon c p))

omit [T2Space M] in
/-- The upward part of the differential of a square read in space. -/
theorem pull_differential_coupon {o : Manifold.Orientation (𝓡 3) M} (φ : SpaceChart o) (s : ℝ)
    (c : Fin T.1.numCoupons) {q : ℝ × ℝ} (hq : F.coupon c (s, q) ∈ φ.image) (w : ℝ × ℝ) :
    φ.pull (F.coupon c (s, q)) (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => F.coupon c (s, p)) q w) =
      fderiv ℝ (φ.inv ∘ F.coupon c) (s, q) (0, w) := by
  have h := mfderiv_comp q (φ.mdifferentiableAt_inv hq)
    ((F.contMDiff_coupon_at s c q).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  refine (DFunLike.congr_fun h w).symm.trans ?_
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => φ.inv (F.coupon c (s, p)))
      ((fderiv ℝ (φ.inv ∘ F.coupon c) (s, q)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) q :=
    (((F.contDiffAt_inv_coupon φ c hq).differentiableAt (by simp)).hasFDerivAt).comp q
      (hasFDerivAt_prodMk_right s q)
  exact DFunLike.congr_fun h2.fderiv w

/-- The times at which the graph is upright in a chart form an open set. -/
theorem isOpen_setOf_isUprightIn {o : Manifold.Orientation (𝓡 3) M} (φ : SpaceChart o) :
    IsOpen {s | IsUprightIn φ (F.member s)} := by
  set U : Set M := φ.image ∩ φ.inv ⁻¹' RibbonGraphB.openCube with hUdef
  have hU : IsOpen U :=
    φ.contMDiffOn_inv.continuousOn.isOpen_inter_preimage φ.isOpen_image
      (((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
        (isOpen_Ioo.preimage continuous_snd.snd))
  set W : Fin T.1.numCoupons → Set (ℝ × (ℝ × ℝ)) := fun c =>
    F.coupon c ⁻¹' φ.image ∩ {p | 0 < (fderiv ℝ (φ.inv ∘ F.coupon c) p (0, ((0 : ℝ), (1 : ℝ)))).2.2}
    with hWdef
  have hW : ∀ c, IsOpen (W c) := by
    intro c
    have hO : IsOpen (F.coupon c ⁻¹' φ.image) :=
      φ.isOpen_image.preimage (F.smooth_coupon c).continuous
    have hd : ContDiffOn ℝ ∞ (φ.inv ∘ F.coupon c) (F.coupon c ⁻¹' φ.image) :=
      fun p hp => (F.contDiffAt_inv_coupon φ c hp).contDiffWithinAt
    have hc : ContinuousOn
        (fun p => (fderiv ℝ (φ.inv ∘ F.coupon c) p (0, ((0 : ℝ), (1 : ℝ)))).2.2)
        (F.coupon c ⁻¹' φ.image) :=
      ((hd.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const).snd.snd
    exact hc.isOpen_inter_preimage hO isOpen_Ioi
  have key : {s | IsUprightIn φ (F.member s)} =
      (⋂ i, {s | ∀ t ∈ Icc (0 : ℝ) 1, (F.loop i (s, t)).proj ∈ U}) ∩
      (⋂ i, {s | ∀ t ∈ Icc (0 : ℝ) 1, (F.edge i (s, t)).proj ∈ U}) ∩
      (⋂ c, {s | ∀ q ∈ unitSquare, F.coupon c (s, q) ∈ U}) ∩
      ⋂ c, {s | ∀ q ∈ unitSquare, (s, q) ∈ W c} := by
    ext s
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨⟨⟨fun i t ht => ?_, fun i t ht => ?_⟩, fun c q hq => ?_⟩, fun c q hq => ?_⟩
      · have := curve_mem_image (T := F.member s) (Sum.inl i) (mem_univ t)
        exact ⟨h.subset_image this, h.mem_openCube _ this⟩
      · have := curve_mem_image (T := F.member s) (Sum.inr i) ht
        exact ⟨h.subset_image this, h.mem_openCube _ this⟩
      · have := coupon_mem_image (T := F.member s) c hq
        exact ⟨h.subset_image this, h.mem_openCube _ this⟩
      · have him : F.coupon c (s, q) ∈ φ.image :=
          h.subset_image (coupon_mem_image (T := F.member s) c hq)
        refine ⟨him, ?_⟩
        rw [mem_ofPred_eq, ← F.pull_differential_coupon φ s c him]
        exact h.upward c q hq
    · rintro ⟨⟨⟨hl, he⟩, hc⟩, hw⟩
      have hmem : ∀ x ∈ (F.member s).1.image, x ∈ U := by
        rintro x (hx | hx)
        · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
          rcases e with i | i
          · have hper := (F.member s).1.isFramedLinkBand.periodic i
            have hfr : (F.member s).1.loop i t = (F.member s).1.loop i (Int.fract t) := by
              rw [← Int.self_sub_floor, ← mul_one ((⌊t⌋ : ℤ) : ℝ)]
              exact (hper.sub_int_mul_eq ⌊t⌋).symm
            show ((F.member s).1.loop i t).proj ∈ U
            rw [hfr]
            exact hl i _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
          · exact he i t ht
        · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
          exact hc c q (unitSquare_eq ▸ hq)
      refine ⟨fun x hx => (hmem x hx).1, fun x hx => (hmem x hx).2, fun c q hq => ?_⟩
      obtain ⟨him, hpos⟩ := hw c q hq
      rw [mem_ofPred_eq, ← F.pull_differential_coupon φ s c him] at hpos
      exact hpos
  rw [key]
  have hsq : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  refine (((isOpen_iInter_of_finite fun i => ?_).inter (isOpen_iInter_of_finite fun i => ?_)).inter
    (isOpen_iInter_of_finite fun c => ?_)).inter (isOpen_iInter_of_finite fun c => ?_)
  · exact isOpen_setOf_forall_mem isCompact_Icc
      ((Bundle.contMDiff_proj _).comp (F.smooth_loop i)).continuous.continuousOn hU
  · exact isOpen_setOf_forall_mem isCompact_Icc
      ((Bundle.contMDiff_proj _).comp_contMDiffOn (F.smooth_edge i)).continuousOn hU
  · exact isOpen_setOf_forall_mem hsq (F.smooth_coupon c).continuous.continuousOn hU
  · exact isOpen_setOf_forall_mem hsq continuousOn_id (hW c)

end StepFamily

end RibbonSkein.OtherBridge
