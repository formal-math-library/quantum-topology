import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Bridge.Proofs.Skein.Ribbon.Combinatorics
import Canon.Bridge.Proofs.Skein.Ribbon.SpaceFrame

/-!
# Every ribbon graph is a picture

A ribbon graph of a 3-manifold is drawn by a diagram of the cube and an embedding. The diagram in
normal form, with side vectors as framings and with its coupons relabelled by their lines of
ends, gives a graph by curves and squares in the manifold, of which the ribbon graph is a picture.

## Main definitions

* `RibbonGraphB.Diagram.colourLabelling`: the colours of a diagram as labels for the lines of
  ends of its coupons.

## Main results

* `RibbonSkein.OtherBridge.isPictureOf_embedded`: the graph of a drawing is a picture of its
  embedded normal form.
* `RibbonSkein.OtherBridge.exists_graph_isPictureOf`: every ribbon graph is a picture.
-/

universe v u

open CategoryTheory MonoidalCategory Set Module
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB.Diagram

open RibbonSkein.OtherBridge (lineObj lineObjIso labelArrow labelColour)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The line of ends at a base of a coupon. -/
def ends (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool) : List (Canon.TangleEnd C) :=
  (D.graph.legs c top).map fun b => (D.colouring.ribbon b.1, D.graph.upward b !top)

/-- The object of a line of ends is the object carried by the base. -/
theorem lineObj_ends (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool) :
    lineObj (D.ends c top) = D.graph.baseColour D.colouring.ribbon c top := by
  rw [lineObj, ends, baseColour, List.map_map]
  refine congrArg tensorList (List.map_congr_left fun b _ => ?_)
  simp only [Function.comp_apply, legColour]
  cases D.graph.upward b !top <;> rfl

/-- The colour of a coupon, between the products of its lines of ends. -/
def endsColour (D : Diagram A B) (c : Fin D.graph.coupons) :
    Canon.CouponColour C (D.ends c false) (D.ends c true) :=
  (lineObjIso _).inv ≫ eqToHom (D.lineObj_ends c false) ≫ D.colouring.coupon c ≫
    eqToHom (D.lineObj_ends c true).symm ≫ (lineObjIso _).hom

/-- The colours of a diagram, as labels for the lines of ends of its coupons. -/
def colourLabelling (D : Diagram A B) : D.graph.Labelling C (Canon.CouponColour C) where
  col := D.colouring.ribbon
  lab c := Canon.CouponLabel.mk (D.ends c false) (D.ends c true) (D.endsColour c)
  bottom_eq _ := rfl
  top_eq _ := rfl

/-- The colour of a relabelled coupon is the colour of the coupon. -/
theorem labelArrow_colourLabelling (D : Diagram A B) (c : Fin D.graph.coupons) :
    labelArrow (D.colourLabelling.lab c) = Arrow.mk (D.colouring.coupon c) := by
  have e : labelColour (D.colourLabelling.lab c) =
      eqToHom (D.lineObj_ends c false) ≫ D.colouring.coupon c ≫
        eqToHom (D.lineObj_ends c true).symm := by
    simp [labelColour, colourLabelling, endsColour]
  exact (congrArg Arrow.mk e).trans (RibbonSkein.OtherBridge.arrow_mk_eqToHom_comp _ _ _)

/-- A square and its reparametrisation along the horizontal lines are the same coupon. -/
theorem isSameCoupon_shear {X : Type*} {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h01 : ∀ v, g (0, v) = 0 ∧ g (1, v) = 1)
    (hpos : ∀ p ∈ unitSquare, 0 < fderiv ℝ g p (1, 0)) (w : ℝ × ℝ → X) :
    IsSameCoupon (fun q : unitSquare => w q) fun q : unitSquare => w (shear g q) := by
  have hb := bijOn_shear hg h01 hpos
  have : CompactSpace unitSquare :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let ρ : unitSquare ≃ₜ unitSquare :=
    Continuous.homeoOfEquivCompactToT2 (f := hb.equiv)
      (((contDiff_shear hg).continuous.comp continuous_subtype_val).subtype_mk _)
  refine ⟨ρ, fun q => rfl, fun q => ⟨Iff.rfl, Iff.rfl⟩, fun q q' hqq _ hle => ?_⟩
  show g q ≤ g q'
  have hmono : MonotoneOn (fun u => g (u, (q : ℝ × ℝ).2)) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hg.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      ((hg.differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const _))).differentiableOn fun t ht => ?_
    have hc : HasDerivAt (fun t : ℝ => (t, (q : ℝ × ℝ).2)) ((1 : ℝ), (0 : ℝ)) t :=
      HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t _)
    have e : HasDerivAt (fun u => g (u, (q : ℝ × ℝ).2))
        (fderiv ℝ g (t, (q : ℝ × ℝ).2) (1, 0)) t :=
      HasFDerivAt.comp_hasDerivAt (l := g) t ((hg.differentiable (by simp)) _).hasFDerivAt hc
    rw [e.deriv]
    exact (hpos (t, (q : ℝ × ℝ).2) ⟨interior_subset ht, q.2.2⟩).le
  have h := hmono q.2.1 q'.2.1 hle
  simp only [Prod.mk.eta] at h
  rwa [hqq, Prod.mk.eta] at h

end RibbonGraphB.Diagram

namespace RibbonSkein.OtherBridge

open RibbonGraphB (det3 dirParam outward)
open RibbonGraphB.Diagram.Realisation (loopIndex edgeIndex)
open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The graph of a drawing is a picture of the diagram in normal form, moved by the embedding. -/
theorem isPictureOf_embedded (P : RibbonGraphB.InManifold.Drawing V o)
    (R : P.diagram.Realisation) (hψ : RibbonGraphB.IsEmbeddingOn (𝓡 3) P.chart P.nhd) :
    IsPictureOf (R.embedded P.diagram.colourLabelling hψ P.support_subset_nhd
      P.diagram.not_isFree_empty) P.graph := by
  have himage := RibbonGraphB.Diagram.Realisation.image_embedded R P.diagram.colourLabelling hψ
    P.support_subset_nhd P.diagram.not_isFree_empty
  refine ⟨himage.symm, ?_, ?_, ?_⟩
  · -- coupons
    have key : ∀ c, RibbonGraphB.IsSameCoupon
        (P.chart ∘ RibbonGraphB.unitSquare.domRestrict (P.diagram.plaque c))
        (fun q : RibbonGraphB.unitSquare => R.coupon hψ P.support_subset_nhd c q) := fun c => by
      have h := (RibbonGraphB.Diagram.isSameCoupon_shear (R.isSquareShear.contDiff c)
        (R.isSquareShear.side c) (R.isSquareShear.pos c) fun q => P.chart (P.diagram.plaque c q))
      refine Eq.mp ?_ h
      refine congrArg₂ RibbonGraphB.IsSameCoupon rfl (funext fun q => ?_)
      exact (R.coupon_eq hψ P.support_subset_nhd c q.2).symm
    ext w
    constructor
    · rintro ⟨w₀, ⟨c, rfl⟩, hw, hs⟩
      exact ⟨c, hw.trans (P.diagram.labelArrow_colourLabelling c).symm, (key c).symm.trans hs⟩
    · rintro ⟨c, hw, hs⟩
      exact ⟨_, ⟨c, rfl⟩, hw.trans (P.diagram.labelArrow_colourLabelling c),
        (key c).trans hs⟩
  · -- every point of the ribbons comes from a strand
    rintro z ⟨z₀, ⟨r, s, hs, a, ha, b, hb, k, rfl⟩, rfl⟩
    set σ := outward (P.diagram.graph.dir r) with hσ
    have hU : P.diagram.strand r s ∈ P.nhd := P.support_subset_nhd
      (P.diagram.strand_mem_support_or r (Or.inr hs))
    have hframe : 0 < det3 ((a * σ) • deriv (P.diagram.strand r) s) (R.side r s)
        (b • P.diagram.framing r s + k • deriv (P.diagram.strand r) s) := by
      have h : det3 ((a * σ) • deriv (P.diagram.strand r) s) (R.side r s)
          (b • P.diagram.framing r s + k • deriv (P.diagram.strand r) s) =
          a * b * det3 (P.diagram.dirVel r s) (R.side r s) (P.diagram.framing r s) := by
        simp only [det3, RibbonGraphB.Diagram.dirVel, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
          Prod.snd_add, smul_eq_mul, ← hσ]
        ring
      rw [h]
      exact mul_pos (mul_pos ha hb) (R.side_pos r s hs)
    have hvel : ∀ J, UniqueMDiffWithinAt 𝓘(ℝ) J (dirParam (P.diagram.graph.dir r) s) →
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (P.diagram.strand r s)
          ((a * σ) • deriv (P.diagram.strand r) s) : EuclideanSpace ℝ (Fin 3)) =
        a • (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (R.band (𝓡 3) P.chart r u).proj) J
          (dirParam (P.diagram.graph.dir r) s) (1 : ℝ) :
            EuclideanSpace ℝ (Fin 3)) := fun J hJ => by
      rw [R.velocity_band hψ r (by rwa [RibbonGraphB.dirParam_dirParam]) hJ,
        RibbonGraphB.dirParam_dirParam, mul_smul]
      exact map_smul _ a _
    cases hr : P.diagram.graph.annular r
    · obtain ⟨i, hi⟩ : ∃ i, (edgeIndex P.diagram i).1 = r :=
        ⟨(edgeIndex P.diagram).symm ⟨r, hr⟩, by simp⟩
      subst hi
      have ht := RibbonGraphB.dirParam_mem_Icc (d := P.diagram.graph.dir
        (edgeIndex P.diagram i).1) hs
      refine ⟨Sum.inr i, _, ht, a, ha, ?_, hvel _
        (uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt, rfl, ?_⟩
      · exact (congrArg (fun t => P.chart (P.diagram.strand _ t))
          (RibbonGraphB.dirParam_dirParam _ s)).symm
      · have hf := ((SpaceChart.mk P.nhd P.chart P.isOpen_nhd P.contMDiffOn_chart P.injOn_chart
          P.preservesAt_chart).isPositiveFrame_push_iff hU _ _ _).2 hframe
        refine Eq.mp (congrArg (fun u => IsPositiveFrame _ (frame3 _ u _)) ?_) hf
        show _ = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart
          (P.diagram.strand _ (dirParam _ (dirParam _ s))) (R.side _ (dirParam _ (dirParam _ s)))
        rw [RibbonGraphB.dirParam_dirParam]
        rfl
    · obtain ⟨i, hi⟩ : ∃ i, (loopIndex P.diagram i).1 = r :=
        ⟨(loopIndex P.diagram).symm ⟨r, hr⟩, by simp⟩
      subst hi
      refine ⟨Sum.inl i, dirParam (P.diagram.graph.dir _) s, mem_univ _, a, ha, ?_, hvel _
        (uniqueMDiffWithinAt_univ _), rfl, ?_⟩
      · exact (congrArg (fun t => P.chart (P.diagram.strand _ t))
          (RibbonGraphB.dirParam_dirParam _ s)).symm
      · have hf := ((SpaceChart.mk P.nhd P.chart P.isOpen_nhd P.contMDiffOn_chart P.injOn_chart
          P.preservesAt_chart).isPositiveFrame_push_iff hU _ _ _).2 hframe
        refine Eq.mp (congrArg (fun u => IsPositiveFrame _ (frame3 _ u _)) ?_) hf
        show _ = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart
          (P.diagram.strand _ (dirParam _ (dirParam _ s))) (R.side _ (dirParam _ (dirParam _ s)))
        rw [RibbonGraphB.dirParam_dirParam]
        rfl
  · -- every point of a strand carries a coloured vector
    have main : ∀ r (u : ℝ), (P.diagram.graph.annular r = true ∨ u ∈ Icc (0 : ℝ) 1) → ∀ a : ℝ,
        0 < a →
        ∃ n : EuclideanSpace ℝ (Fin 3), (⟨P.chart (P.diagram.strand r u),
          a • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (P.diagram.strand r u)
            (P.diagram.dirVel r u) : EuclideanSpace ℝ (Fin 3)), n, P.diagram.colouring.ribbon r⟩ :
          Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ P.graph.strands := by
      intro r u hu a ha
      obtain ⟨s, hs, h1, h2⟩ : ∃ s ∈ Icc (0 : ℝ) 1, P.diagram.strand r s = P.diagram.strand r u ∧
          P.diagram.dirVel r s = P.diagram.dirVel r u := by
        by_cases hI : u ∈ Icc (0 : ℝ) 1
        · exact ⟨u, hI, rfl, rfl⟩
        · have hr := hu.resolve_right hI
          refine ⟨Int.fract u, ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩,
            P.diagram.strand_fract hr u, ?_⟩
          have hp : Function.Periodic (deriv (P.diagram.strand r)) 1 := fun x =>
            RibbonGraphB.deriv_add_one_of_periodic (P.diagram.annular_periodic r hr).1 x
          rw [RibbonGraphB.Diagram.dirVel, RibbonGraphB.Diagram.dirVel, Int.fract]
          exact congrArg _ (by simpa using (hp.int_mul ⌊u⌋).sub_eq (x := u))
      refine ⟨mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (P.diagram.strand r s)
          (P.diagram.framing r s),
        ⟨_, ⟨r, s, hs, a, ha, 1, one_pos, 0, rfl⟩, ?_⟩⟩
      refine RibbonGraphB.sigma_tangent_ext (congrArg P.chart h1) ?_
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (P.diagram.strand r s) _ = _
        rw [mul_smul, ← h1, ← h2]
        exact map_smul _ a _
      · show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (P.diagram.strand r s) _ = _
        rw [one_smul, zero_smul, add_zero]
    rintro (i | i) t ht a ha
    · obtain ⟨n, hn⟩ := main (loopIndex P.diagram i).1 (dirParam _ t)
        (Or.inl (loopIndex P.diagram i).2) a ha
      refine ⟨n, ?_⟩
      rw [← R.velocity_band hψ _ (P.support_subset_nhd (P.diagram.strand_mem_support_or _
        (Or.inl (loopIndex P.diagram i).2)))
        (uniqueMDiffWithinAt_univ 𝓘(ℝ))] at hn
      exact hn
    · obtain ⟨n, hn⟩ := main (edgeIndex P.diagram i).1 (dirParam _ t)
        (Or.inr (RibbonGraphB.dirParam_mem_Icc ht)) a ha
      refine ⟨n, ?_⟩
      rw [← R.velocity_band hψ _ (P.support_subset_nhd (P.diagram.strand_mem_support_or _
        (Or.inr (RibbonGraphB.dirParam_mem_Icc ht))))
        ((uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt)] at hn
      exact hn

/-- **Every ribbon graph is a picture.** -/
theorem exists_graph_isPictureOf (T' : RibbonGraphB.InManifold V o) :
    ∃ T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M, IsPictureOf T T' := by
  obtain rfl | ⟨P, rfl⟩ := T'.eq_void_or_exists_graph_eq
  · refine ⟨ClosedEmbeddedRibbonGraph.empty V (CouponColour V) (𝓡 3) M, ⟨?_, ?_, ?_, ?_⟩⟩
    · refine (eq_empty_of_forall_notMem ?_).symm
      rintro x (hx | hx)
      · obtain ⟨e, -⟩ := mem_iUnion.1 hx
        exact e.elim (fun i => i.elim0) fun i => i.elim0
      · obtain ⟨c, -⟩ := mem_iUnion.1 hx
        exact c.elim0
    · refine (eq_empty_of_forall_notMem ?_).symm
      rintro w ⟨c, -⟩
      exact c.elim0
    · rintro z ⟨⟩
    · rintro (i | i)
      · exact i.elim0
      · exact i.elim0
  · obtain ⟨R⟩ := P.diagram.exists_realisation
    exact ⟨_, isPictureOf_embedded P R
      ⟨P.isOpen_nhd, P.contMDiffOn_chart, P.injOn_chart, fun p hp => by
        obtain ⟨e, he, -⟩ := P.preservesAt_chart p hp
        exact fun u w h => e.injective (by rw [he, he]; exact h)⟩⟩

end RibbonSkein.OtherBridge
