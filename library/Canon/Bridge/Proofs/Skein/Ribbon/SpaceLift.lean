import Canon.Bridge.Proofs.Skein.Ribbon.SpaceFrame
import Canon.Lemmas.RibbonGraph.Tail.Cont
import Canon.Lemmas.RibbonGraph.Tail.Cross
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension

/-!
# Reading a closed graph in space

A closed graph in the image of an orientation preserving embedding of an open set of space is read
there by smooth curves with normals and smooth squares.  The normals are those for which velocity,
band vector and normal have a positive determinant; the vector product of velocity and band vector
is one.

## Main definitions and results

* `RibbonSkein.OtherBridge.IsUprightIn`: the graph lies over the open cube with upward coupons.
* `RibbonSkein.OtherBridge.Lift`: the graph read in space.
* `RibbonSkein.OtherBridge.exists_lift`: every graph in the image can be read so.
-/

universe v u

open CategoryTheory MonoidalCategory Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour differential)
open RibbonGraphB (det3 unitSquare)

theorem unitSquare_eq : unitSquare = Icc (0 : ℝ × ℝ) 1 :=
  Icc_prod_Icc _ _ _ _

theorem uniqueDiffOn_unitSquare : UniqueDiffOn ℝ unitSquare :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)

/-- Two vectors and the third of a triple of nonzero determinant are independent. -/
theorem linearIndependent_of_det3_ne_zero {a b c : ℝ × ℝ × ℝ} (h : det3 a b c ≠ 0) :
    LinearIndependent ℝ ![a, c] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e := congrArg (RibbonGraphB.det3Last a b) hst
  simp only [map_add, map_smul, RibbonGraphB.det3Last_apply, RibbonGraphB.det3_self_outer,
    smul_eq_mul, mul_zero, zero_add, map_zero] at e
  have ht : t = 0 := (mul_eq_zero.1 e).resolve_right h
  rw [ht, zero_smul, add_zero] at hst
  refine ⟨(smul_eq_zero.1 hst).resolve_right fun ha => h ?_, ht⟩
  rw [ha, RibbonGraphB.det3_zero_left]

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (φ : SpaceChart o)
  (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M)

/-- The graph lies, in the embedding, over the open cube, and its coupons point upwards there. -/
structure IsUprightIn : Prop where
  subset_image : T.1.image ⊆ φ.image
  mem_openCube : ∀ x ∈ T.1.image, φ.inv x ∈ RibbonGraphB.openCube
  upward : ∀ c, ∀ q ∈ unitSquare, 0 < (φ.pull (T.1.coupon c q)
    (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (T.1.coupon c) q (0, 1))).2.2

/-- A closed graph read in space: smooth curves with normals and smooth squares. -/
structure Lift where
  /-- The curves. -/
  strand : T.1.Strand → ℝ → ℝ × ℝ × ℝ
  /-- The normals. -/
  framing : T.1.Strand → ℝ → ℝ × ℝ × ℝ
  /-- The squares. -/
  plaque : Fin T.1.numCoupons → ℝ × ℝ → ℝ × ℝ × ℝ
  strand_contDiff : ∀ e, ContDiff ℝ ∞ (strand e)
  framing_contDiff : ∀ e, ContDiff ℝ ∞ (framing e)
  plaque_contDiff : ∀ c, ContDiff ℝ ∞ (plaque c)
  periodic : ∀ i, Function.Periodic (strand (Sum.inl i)) 1 ∧
    Function.Periodic (framing (Sum.inl i)) 1
  strand_eq : ∀ e, ∀ t ∈ T.1.domain e, strand e t = φ.inv (T.1.curve e t)
  positive : ∀ e, ∀ t ∈ T.1.domain e,
    0 < det3 (deriv (strand e) t) (φ.pull (T.1.curve e t) (T.1.band e t).2) (framing e t)
  plaque_eq : ∀ c, ∀ q ∈ unitSquare, plaque c q = φ.inv (T.1.coupon c q)

variable {φ T}

theorem uniqueDiffOn_domain (e : T.1.Strand) : UniqueDiffOn ℝ (T.1.domain e) := by
  rcases e with i | i
  exacts [uniqueDiffOn_univ, uniqueDiffOn_Icc zero_lt_one]

theorem contMDiffOn_band (e : T.1.Strand) :
    ContMDiffOn 𝓘(ℝ) (𝓡 3).tangent ∞ (T.1.band e) (T.1.domain e) := by
  rcases e with i | i
  exacts [(T.1.isFramedLinkBand.smooth i).contMDiffOn, T.1.smooth_edge i]

theorem contMDiffOn_curve (e : T.1.Strand) :
    ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (T.1.curve e) (T.1.domain e) :=
  (Bundle.contMDiff_proj _).comp_contMDiffOn (contMDiffOn_band e)

theorem curve_mem_image (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e) :
    T.1.curve e t ∈ T.1.image :=
  Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)

theorem coupon_mem_image (c : Fin T.1.numCoupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    T.1.coupon c q ∈ T.1.image :=
  Or.inr (mem_iUnion.2 ⟨c, q, unitSquare_eq ▸ hq, rfl⟩)

/-- The velocity of a curve read in space. -/
theorem derivWithin_inv_curve (hT : T.1.image ⊆ φ.image) (e : T.1.Strand) {t : ℝ}
    (ht : t ∈ T.1.domain e) :
    derivWithin (φ.inv ∘ T.1.curve e) (T.1.domain e) t =
      φ.pull (T.1.curve e t) (T.1.velocity e t) := by
  have hs : UniqueMDiffWithinAt 𝓘(ℝ) (T.1.domain e) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_domain e t ht)
  have h := mfderiv_comp_mfderivWithin t (φ.mdifferentiableAt_inv (hT (curve_mem_image e ht)))
    (((contMDiffOn_curve e) t ht).mdifferentiableWithinAt (by simp)) hs
  rw [mfderivWithin_eq_fderivWithin] at h
  exact (DFunLike.congr_fun h (1 : ℝ))

/-- The differential of a coupon read in space. -/
theorem fderiv_inv_coupon (hT : T.1.image ⊆ φ.image) (c : Fin T.1.numCoupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (w : ℝ × ℝ) :
    fderiv ℝ (φ.inv ∘ T.1.coupon c) q w =
      φ.pull (T.1.coupon c q) (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (T.1.coupon c) q w) := by
  have h := mfderiv_comp q (φ.mdifferentiableAt_inv (hT (coupon_mem_image c hq)))
    ((T.1.smooth_coupon c q).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h w

namespace Lift

variable (L : Lift φ T)

theorem deriv_strand (hT : T.1.image ⊆ φ.image) (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e) :
    deriv (L.strand e) t = φ.pull (T.1.curve e t) (T.1.velocity e t) := by
  rw [← derivWithin_inv_curve hT e ht,
    ← ((L.strand_contDiff e).differentiable (by simp) t).derivWithin (uniqueDiffOn_domain e t ht)]
  exact derivWithin_congr (fun s hs => L.strand_eq e s hs) (L.strand_eq e t ht)

theorem fderiv_plaque (hT : T.1.image ⊆ φ.image) (c : Fin T.1.numCoupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (w : ℝ × ℝ) :
    fderiv ℝ (L.plaque c) q w =
      φ.pull (T.1.coupon c q) (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (T.1.coupon c) q w) := by
  have hd : DifferentiableAt ℝ (φ.inv ∘ T.1.coupon c) q :=
    mdifferentiableAt_iff_differentiableAt.1 ((φ.mdifferentiableAt_inv
      (hT (coupon_mem_image c hq))).comp q ((T.1.smooth_coupon c q).mdifferentiableAt (by simp)))
  rw [← fderiv_inv_coupon hT c hq w,
    ← ((L.plaque_contDiff c).differentiable
        (by simp) q).fderivWithin (uniqueDiffOn_unitSquare q hq),
    ← hd.fderivWithin (uniqueDiffOn_unitSquare q hq),
    fderivWithin_congr (fun p hp => L.plaque_eq c p hp) (L.plaque_eq c q hq)]
  rfl

end Lift

/-- The band vector read in space, extended to a smooth field. -/
theorem exists_read_extension (hT : T.1.image ⊆ φ.image) (e : T.1.Strand) :
    ∃ γ β : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ β ∧
      (e.isLeft = true → Function.Periodic γ 1 ∧ Function.Periodic β 1) ∧
      ∀ t ∈ T.1.domain e, γ t = φ.inv (T.1.curve e t) ∧
        β t = φ.pull (T.1.curve e t) (T.1.band e t).2 := by
  have hs : ContDiffOn ℝ ∞ (φ.read ∘ T.1.band e) (T.1.domain e) :=
    contMDiffOn_iff_contDiffOn.1 (φ.contMDiffOn_read.comp (contMDiffOn_band e)
      fun t ht => hT (curve_mem_image e ht))
  rcases e with i | i
  · have hs' : ContDiff ℝ ∞ (φ.read ∘ T.1.band (Sum.inl i)) := contDiffOn_univ.1 hs
    refine ⟨fun t => (φ.read (T.1.loop i t)).1, fun t => (φ.read (T.1.loop i t)).2,
      contDiff_fst.comp hs', contDiff_snd.comp hs', fun _ => ⟨fun t => ?_, fun t => ?_⟩,
      fun t _ => ⟨rfl, rfl⟩⟩ <;> simp only [T.1.isFramedLinkBand.periodic i t]
  · obtain ⟨g, hg, hge⟩ := Canon.exists_contDiff_eqOn_Icc zero_lt_one hs
    refine ⟨fun t => (g t).1, fun t => (g t).2, contDiff_fst.comp hg, contDiff_snd.comp hg,
      fun h => by simp at h, fun t ht => ?_⟩
    exact ⟨congrArg Prod.fst (hge ht), congrArg Prod.snd (hge ht)⟩

/-- A smooth map which carries a compact set into the image of a chart is read there by a smooth
map of the whole space. -/
theorem SpaceChart.exists_contDiff_inv_comp (φ : SpaceChart o) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {g : X → M} (hg : ContMDiff 𝓘(ℝ, X) (𝓡 3) ∞ g)
    {K : Set X} (hK : IsCompact K) (hgK : MapsTo g K φ.image) :
    ∃ f : X → ℝ × ℝ × ℝ, ContDiff ℝ ∞ f ∧ ∀ q ∈ K, f q = φ.inv (g q) := by
  have hO : IsOpen (g ⁻¹' φ.image) := φ.isOpen_image.preimage hg.continuous
  have hf : ∀ q ∈ g ⁻¹' φ.image, ContDiffAt ℝ ∞ (φ.inv ∘ g) q :=
    fun q hq => contMDiffAt_iff_contDiffAt.1 ((φ.contMDiffOn_inv.contMDiffAt
      (φ.isOpen_image.mem_nhds hq)).comp q (hg q))
  obtain ⟨W, hW, hKW, hWO⟩ := exists_open_between_and_isCompact_closure hK hO hgK
  obtain ⟨χ, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, X)
    (isClosed_compl_iff.2 hW) hK.isClosed (disjoint_compl_left_iff_subset.2 hKW)
  refine ⟨fun q => χ q • (φ.inv ∘ g) q, contDiff_iff_contDiffAt.2 fun q => ?_,
    fun q hq => by simp [show χ q = 1 from hχ.2.1 hq]⟩
  by_cases hq : q ∈ g ⁻¹' φ.image
  · exact χ.contMDiff.contDiff.contDiffAt.smul (hf q hq)
  · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hq (hWO.1 h)] with p hp
    simp [show χ p = 0 from hχ.1 fun h => hp (subset_closure h)]

/-- Velocity and band vector read in space are independent. -/
theorem linearIndependent_pull (hT : T.1.image ⊆ φ.image) (e : T.1.Strand) {t : ℝ}
    (ht : t ∈ T.1.domain e) :
    LinearIndependent ℝ ![φ.pull (T.1.curve e t) (T.1.velocity e t),
      φ.pull (T.1.curve e t) (T.1.band e t).2] := by
  have hind : LinearIndependent ℝ
      (![T.1.velocity e t, (T.1.band e t).2] : Fin 2 → EuclideanSpace ℝ (Fin 3)) := by
    rcases e with i | i
    · rw [Canon.EmbeddedRibbonGraph.velocity, Canon.EmbeddedRibbonGraph.domain, Sum.elim_inl,
        mfderivWithin_univ]
      exact T.1.isFramedLinkBand.independent i t
    · exact T.1.independent_edge i t ht
  rw [LinearIndependent.pair_iff]
  intro s r hsr
  refine LinearIndependent.pair_iff.1 hind s r
    (φ.injective_pull (hT (curve_mem_image e ht)) ?_)
  exact ((φ.pull _).map_add _ _).trans ((congrArg₂ (· + ·) ((φ.pull _).map_smul s _)
    ((φ.pull _).map_smul r _)).trans (hsr.trans (φ.pull _).map_zero.symm))

/-- **Reading a graph in space.** -/
theorem exists_lift (hT : T.1.image ⊆ φ.image) : Nonempty (Lift φ T) := by
  choose γ β hγ hω hper heq using fun e => exists_read_extension (φ := φ) hT e
  choose K hK hKeq using fun c => φ.exists_contDiff_inv_comp (T.1.smooth_coupon c)
    (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare)
    fun q hq => hT (coupon_mem_image c hq)
  refine ⟨{
    strand := γ
    framing := fun e t => RibbonGraphB.cross3 (deriv (γ e) t) (β e t)
    plaque := K
    strand_contDiff := hγ
    framing_contDiff := fun e => ?_
    plaque_contDiff := hK
    periodic := fun i => ⟨(hper (Sum.inl i) rfl).1, fun t => ?_⟩
    strand_eq := fun e t ht => (heq e t ht).1
    positive := fun e t ht => ?_
    plaque_eq := hKeq }⟩
  · exact RibbonGraphB.ContDiff.cross3 ((contDiff_infty_iff_deriv.1 (hγ e)).2) (hω e)
  · simp only [(hper (Sum.inl i) rfl).2 t]
    have h : deriv (γ (Sum.inl i)) (t + 1) = deriv (γ (Sum.inl i)) t := by
      rw [← deriv_comp_add_const (γ (Sum.inl i)) 1 t]
      exact congrArg (deriv · t) (funext (hper (Sum.inl i) rfl).1)
    rw [h]
  · rw [← (heq e t ht).2]
    refine RibbonGraphB.det3_cross3_pos ?_
    have hd : deriv (γ e) t = φ.pull (T.1.curve e t) (T.1.velocity e t) := by
      rw [← derivWithin_inv_curve hT e ht,
        ← ((hγ e).differentiable (by simp) t).derivWithin (uniqueDiffOn_domain e t ht)]
      exact derivWithin_congr (fun s hs => (heq e s hs).1) (heq e t ht).1
    rw [hd, (heq e t ht).2]
    exact linearIndependent_pull hT e ht

end RibbonSkein.OtherBridge
