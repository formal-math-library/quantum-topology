/-
The graph of the pants on the turned and recoloured net.
-/
import Canon.Bridge.Proofs.CGP.State.Followed
import Canon.Bridge.Proofs.CGP.State.Pants.RowRelabelling
import Canon.Bridge.Proofs.CGP.State.Pants.SourceFigure
import Canon.Bridge.Proofs.CGP.State.Recolour.Composite
import Canon.Bridge.Proofs.CGP.State.Reflect.Sum
import Canon.Bridge.Proofs.CGP.State.SurfaceSum
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedMap
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion

/-!
# The graph of the pants after the move and the mirror

A reading of the pants, carried into the round pants by the move and the
mirror `y ↦ -y`, has the turned net of the image, recoloured, as its graph.

## Main results

* `CGP.PantsMoves.IsPantsMove.isCarriedBy_netGraph`: the move and the mirror carry the graph of a
  reading of the pants onto the turned recoloured net.
-/

noncomputable section

open Set Function Complex
open scoped Manifold ContDiff
open Canon (collarModel differential slicePoint EmbeddedRibbonGraph)
open Canon.RoundPants (slots slot slotPort netGraph endpoint label colour domain bordism source
  target)
open Skein (ofCoords3)

namespace CGP.PantsMoves

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {k l : ℤ}
  {M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r (k + l))}
  {W : Canon.DecoratedCobordism ((sphere r k).sum (sphere r l)).toOther
    (sphere r (k + l)).toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ W.Carrier}
  {ι : M.toBordismB.carrier → ℝ × ℝ × ℝ} {F : E3 ≃ₘ[ℝ] E3}
  {φ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ domain.Space} {hF : IsPantsMove F}
  {hpos : ∀ i b p, endpoint k l r (i, b) = Sum.inl ⟨0, p⟩ →
    imagePlace k l (slot k l i) = (label k l r).portPoint p}

private theorem injective_mfderiv (φ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ domain.Space)
    (p : W.Carrier) : Injective (mfderiv (collarModel 2) (collarModel 2) φ p) :=
  (φ.mfderivToContinuousLinearEquiv (by simp) p).injective

/-- The graph of the reading, moved into the round pants. -/
private abbrev movedGraph (W : Canon.DecoratedCobordism ((sphere r k).sum (sphere r l)).toOther
      (sphere r (k + l)).toOther)
    (φ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ domain.Space) :
    EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (collarModel 2) domain.Space :=
  W.graph.map φ.contMDiff φ.injective (injective_mfderiv φ)

/-- The free ends are those of the recoloured reflection. -/
private theorem freeEndsLie_moved
    {N : Canon.DecoratedCobordism (source k l r) (target k l r)}
    {φN : N.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ domain.Space}
    (hNo : Canon.IsOrientationPreserving N.bordism.orientation bordism.orientation φN)
    (hNin : ∀ x, φN (N.bordism.inFace x) = bordism.inFace x)
    (hNout : ∀ y, φN (N.bordism.outFace y) = bordism.outFace y)
    (hN : EmbeddedRibbonGraph.IsCarriedBy φN N.graph
      (netGraph (r := r) (hF.isPlaneNet k l) (imageSquare_mem_slice k l) hpos))
    (hin : ∀ x, φ (W.bordism.inFace x) = bordism.inFace (Sum.map rowTurn rowTurn x))
    (hout : ∀ y, φ (W.bordism.outFace y) = bordism.outFace (rowTurn y)) :
    CobordismGraph.FreeEndsLie (movedGraph W φ) (turnedNet hF hpos) ∧
      CobordismGraph.FreeEndsLie (turnedNet hF hpos) (movedGraph W φ) := by
  let θ := sigmaRecolouring r
  let L : ∀ n : ℤ, Canon.DecoratedSurface.Relabelling (sphere r n).toOther
      ((Canon.DecoratedSurface.gradingSphere r n).reflect.recolour θ) := fun n ↦
    rowRelabelling r n θ (sigmaRecolouring_colour_highestWeightModule 0)
      fun _ ↦ sigmaRecolouring_colour_periodicity n
  let Lin := ((sphere r k).toOtherSum (sphere r l)).trans (((L k).sum (L l)).trans
    ((Canon.DecoratedSurface.Relabelling.recolourUnion _ _ θ).symm.trans
      ((Canon.DecoratedSurface.reflectSum _ _).recolour θ)))
  refine freeEndsLie_map ((W.relabelIn Lin.symm).relabel (L (k + l)))
    ((N.transport hNo hNin hNout hN).reflect.recolour θ) φ (fun x ↦ ?_) (fun y ↦ ?_)
    (injective_mfderiv φ)
  · refine (hin (Lin.toDiffeomorph.symm x)).trans (congrArg bordism.inFace ?_)
    rcases x with x | x
    · exact congrArg Sum.inl (rowTurn.apply_symm_apply x)
    · exact congrArg Sum.inr (rowTurn.apply_symm_apply x)
  · exact (hout (rowTurn.symm y)).trans (congrArg bordism.outFace (rowTurn.apply_symm_apply y))

/-- A strand of the moved graph is free or lies over the figure. -/
private theorem exists_of_strand_moved (hW : M.IsReading W J) {e : (movedGraph W φ).Strand} {t : ℝ}
    (ht : t ∈ (movedGraph W φ).domain e) :
    (∃ i, ∃ b : Fin 2, ∃ n, e = Sum.inr i ∧ t = ((b : ℕ) : ℝ) ∧
      (movedGraph W φ).endpoint (i, b) = Sum.inr n) ∨
    ∃ z ∈ M.graph.figure.1, ∃ w, ∃ a : ℝ, 0 < a ∧ (movedGraph W φ).curve e t = φ (J z.1) ∧
      (movedGraph W φ).strandColour e = Bridge.toOtherObj z.2.2.2 ∧
      ((movedGraph W φ).velocity e t : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        a • (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (collarModel 2) (collarModel 2) φ (J z.1)
            (mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J z.1 z.2.1)) ∧
      (((movedGraph W φ).band e t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        mfderiv (collarModel 2) (collarModel 2) φ (J z.1)
          (mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J z.1 w) ∧
      BandAt M.toBordismB.orientation z.1
        (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.1) w
        (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.2.1) := by
  have himm := injective_mfderiv φ
  rcases hW.strand e t ht with h | ⟨z, hz, w, a, ha, hc, hcol, hv, hb, hB⟩
  · exact Or.inl h
  refine Or.inr ⟨z, hz, w, a, ha, ?_, ?_, ?_, ?_, hB⟩
  · exact (W.graph.curve_map _ _ _ e t).trans (congrArg φ hc)
  · rcases e with i | i <;> exact hcol
  · refine (W.graph.velocity_map φ.contMDiff φ.injective himm e ht).trans ?_
    rw [hv, hc]
    exact map_smul _ _ _
  · refine (congrArg (fun p : TangentBundle (collarModel 2) domain.Space ↦
      (p.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
      (W.graph.band_map φ.contMDiff φ.injective himm e t)).trans ?_
    show mfderiv (collarModel 2) (collarModel 2) φ (W.graph.curve e t) (W.graph.band e t).2 = _
    rw [hc, hb]

/-- The free ends of a graph. -/
private def freeEnds (P : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (collarModel 2) domain.Space) :
    Set domain.Space :=
  {y | ∃ i b n, P.endpoint (i, b) = Sum.inr n ∧ (P.edge i ((b : ℕ) : ℝ)).proj = y}

omit [NeZero r] in
private theorem finite_freeEnds (P : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (collarModel 2) domain.Space) :
    (freeEnds P).Finite :=
  (finite_range fun p : Fin P.numEdges × Fin 2 ↦ (P.edge p.1 ((p.2 : ℕ) : ℝ)).proj).subset
    fun _ ⟨i, b, _, _, e⟩ ↦ ⟨(i, b), e⟩

omit [NeZero r] in
private theorem freeEnds_spec {P Q : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (collarModel 2) domain.Space}
    (h : CobordismGraph.FreeEndsLie P Q) {y : domain.Space} (hy : y ∈ freeEnds P) :
    y ∈ freeEnds Q ∧ y ∈ Q.image ∧ ∀ c, y ∉ Q.coupon c '' Icc (0 : ℝ × ℝ) 1 := by
  obtain ⟨i, b, n, hn, rfl⟩ := hy
  obtain ⟨j, b', n', hn', hp, -⟩ := h i b n hn
  refine ⟨⟨j, b', n', hn', hp⟩,
    .inl (mem_iUnion.2 ⟨Sum.inr j, _, Canon.arcEnd_mem_Icc b', hp⟩), fun c ↦ ?_⟩
  rw [← hp]
  exact Q.end_notMem_coupon j b' n' hn' c

/-- A point of the turned net that is not a free end lies over the figure. -/
private theorem exists_mem_figure_of_curve
    (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    (hφ : ∀ x, domain.val (φ (J x)) = secondMirror (F (ofCoords3 (ι x))))
    (j : Fin (slots k l).length) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hoff : (turnedNet hF hpos).curve (.inr j) t ∉ freeEnds (turnedNet hF hpos)) :
    ∃ z ∈ M.graph.figure.1, (turnedNet hF hpos).curve (.inr j) t = φ (J z.1) := by
  obtain ⟨z, hz, e⟩ := exists_mem_figure hfig j ht (by
    by_contra hcon
    push Not at hcon
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
      rcases ht.1.eq_or_lt with h | h
      · exact ⟨0, by simp [← h]⟩
      rcases ht.2.eq_or_lt with h' | h'
      · exact ⟨1, by simp [h']⟩
      exact absurd ⟨h, h'⟩ hcon.1
    have hb' : slotPort (slot k l j) ≠ some b.rev := hcon.2 b.rev (by fin_cases b <;> simp)
    rcases he : endpoint k l r (j, b.rev) with x | n
    · exact hb' (Canon.RoundPants.slotPort_of_endpoint_inl he)
    · refine hoff ⟨j, b, n, ?_, rfl⟩
      simp [turnedNet, netGraph, EmbeddedRibbonGraph.recolourAlong, EmbeddedRibbonGraph.turnAround,
        EmbeddedRibbonGraph.recolour]
      change Equiv.sumCongr _ _ (Equiv.sumCongr _ _ (endpoint k l r (j, b.rev))) = _
      rw [he]
      rfl)
  obtain ⟨j', s', hs', hc, e'⟩ := exists_curve_turnedNet hF hfig hφ (hpos := hpos) hz
  refine ⟨z, hz, ?_⟩
  have h := injOn_sourceArc (x₁ := (slot k l j, 1 - t)) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    (x₂ := (slot k l j', 1 - s')) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ (e.symm.trans e')
  simp only [Prod.mk.injEq, sub_right_inj] at h
  obtain rfl := (Canon.RoundPants.nodup_slots k l).injective_get h.1
  obtain rfl := h.2
  exact hc

/-- The cores of the moved graph lie on the turned net. -/
private theorem coresLie_moved (hW : M.IsReading W J) (hι : IsSpaceModel M.toBordismB ι pantsRegion)
    (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    (hφ : ∀ x, domain.val (φ (J x)) = secondMirror (F (ofCoords3 (ι x))))
    (hf : CobordismGraph.FreeEndsLie (movedGraph W φ) (turnedNet hF hpos)) :
    (movedGraph W φ).CoresLie (turnedNet hF hpos) := by
  refine Canon.EmbeddedRibbonGraph.coresLie_of_off_finite (fun e t ht ↦ ?_) (finite_freeEnds _)
    (fun y hy ↦ (freeEnds_spec hf hy).2.2) fun e t ht hoff ↦ ?_
  · rcases exists_of_strand_moved hW ht with ⟨i, b, n, rfl, rfl, hn⟩ | ⟨z, hz, w, a, -, hc, -⟩
    · exact (freeEnds_spec hf ⟨i, b, n, hn, rfl⟩).2.1
    · obtain ⟨j, s, hs, hc', -⟩ := exists_curve_turnedNet hF hfig hφ (hpos := hpos) hz
      exact .inl (mem_iUnion.2 ⟨Sum.inr j, s, hs, hc'.trans hc.symm⟩)
  rcases exists_of_strand_moved hW ht with
    ⟨i, b, n, rfl, rfl, hn⟩ | ⟨z, hz, w, a, ha, hc, hcol, hv, -⟩
  · exact absurd ⟨i, b, n, hn, rfl⟩ hoff
  obtain ⟨j, s, hs, hc', -⟩ := exists_curve_turnedNet hF hfig hφ (hpos := hpos) hz
  obtain ⟨hcol', a', ha', hv'⟩ := velocity_turnedNet hF hι hfig hφ hz hs hc'
  refine ⟨Sum.inr j, s, hs, hc'.trans hc.symm, hcol'.trans hcol.symm, a * a', mul_pos ha ha',
    hv.trans ?_⟩
  exact (congrArg (a • ·) hv').trans (smul_smul a a' _)

/-- The cores of the turned net lie on the moved graph. -/
private theorem coresLie_turnedNet (hW : M.IsReading W J)
    (hι : IsSpaceModel M.toBordismB ι pantsRegion)
    (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    (hφ : ∀ x, domain.val (φ (J x)) = secondMirror (F (ofCoords3 (ι x))))
    (hf : CobordismGraph.FreeEndsLie (movedGraph W φ) (turnedNet hF hpos))
    (hf' : CobordismGraph.FreeEndsLie (turnedNet hF hpos) (movedGraph W φ)) :
    (turnedNet hF hpos).CoresLie (movedGraph W φ) := by
  refine Canon.EmbeddedRibbonGraph.coresLie_of_off_finite (fun e t ht ↦ ?_) (finite_freeEnds _)
    (fun y hy ↦ (freeEnds_spec hf' hy).2.2) fun e t ht hoff ↦ ?_
  all_goals
    rcases e with i | j
    · exact i.elim0
  · by_cases h : (turnedNet hF hpos).curve (.inr j) t ∈ freeEnds (turnedNet hF hpos)
    · exact (freeEnds_spec hf' h).2.1
    · obtain ⟨z, hz, e⟩ := exists_mem_figure_of_curve hfig hφ j ht h
      obtain ⟨e', t', ht', hc'⟩ := hW.strand_surj z hz
      exact .inl (mem_iUnion.2 ⟨e', t', ht', ((W.graph.curve_map _ _ _ e' t').trans
        (congrArg φ hc')).trans e.symm⟩)
  obtain ⟨z, hz, e⟩ := exists_mem_figure_of_curve hfig hφ j ht hoff
  obtain ⟨e', t', ht', hc'⟩ := hW.strand_surj z hz
  have hc₂ : (movedGraph W φ).curve e' t' = φ (J z.1) :=
    (W.graph.curve_map _ _ _ e' t').trans (congrArg φ hc')
  rcases exists_of_strand_moved (φ := φ) hW (e := e') ht' with ⟨i, b, n, rfl, rfl, hn⟩ |
    ⟨z', hz', w, a, ha, hc, hcol, hv, -⟩
  · exact absurd (freeEnds_spec hf ⟨i, b, n, hn, rfl⟩).1
      (fun h ↦ hoff (e.trans hc₂.symm ▸ h))
  have hc₃ : (turnedNet hF hpos).curve (.inr j) t = φ (J z'.1) := e.trans (hc₂.symm.trans hc)
  obtain ⟨hcol', a', ha', hv'⟩ := velocity_turnedNet hF hι hfig hφ hz' ht hc₃
  refine ⟨e', t', ht', hc.trans hc₃.symm, hcol.trans hcol'.symm, (a * a')⁻¹,
    inv_pos.2 (mul_pos ha ha'), ?_⟩
  rw [hv]
  refine (inv_smul_smul₀ (mul_pos ha ha').ne' _).symm.trans (congrArg _ ?_)
  exact (smul_smul a a' _).symm.trans (congrArg (a • ·) hv'.symm)

/-- The coupons of the moved graph are the square of the net, up to changes of level. -/
private theorem exists_level_change (hW : M.IsReading W J)
    (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    (hφ : ∀ x, domain.val (φ (J x)) = secondMirror (F (ofCoords3 (ι x))))
    (c : Fin (movedGraph W φ).numCoupons) :
    ∃ σ, IsLevelChange σ ∧ ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      (movedGraph W φ).coupon c q = (turnedNet hF hpos).coupon (0 : Fin 1) (σ q) := by
  have hsq : RibbonGraphB.unitSquare = Icc (0 : ℝ × ℝ) 1 := (Icc_prod_eq (0 : ℝ × ℝ) 1).symm
  obtain ⟨w, hwT, ⟨ρ, hρ, he⟩, -⟩ := hW.coupon c
  have hP := isLevelChange_portChange (isPortWeight k l)
  obtain ⟨σ, hσ, hσe⟩ := hρ.exists_comp_inverse hP
  refine ⟨σ, hσ, fun q hq ↦ domain.val_injective ?_⟩
  have hm : Canon.rectTurn (σ q) ∈ Icc (0 : ℝ × ℝ) 1 :=
    Canon.mapsTo_rectTurn (hσ.bijOn.mapsTo hq)
  show domain.val (φ (W.graph.coupon c q)) =
    domain.val (domain.retract (slicePoint (imageSquare k l (Canon.rectTurn (σ q)))))
  rw [he q hq (hsq.superset (hρ.bijOn.mapsTo hq)), hφ, (square_of_mem_figure hfig hwT).1,
    domain.val_retract (interior_subset (Canon.RoundPants.slicePoint_mem_interior
      (imageSquare_mem_slice k l _)).1),
    hF.apply_square (hρ.bijOn.mapsTo hq), secondMirror_of_apply_one (Canon.slicePoint_one _),
    imageSquare_eq k l hm]
  refine congrArg (fun p ↦ slicePoint (squarePoint p)) ?_
  simp only [Canon.rectTurn, sub_sub_cancel, Prod.mk.eta]
  exact (hσe q hq).symm

/-- The band at a free end of the net is a positive multiple of that of the moved graph. -/
private theorem exists_band_smul
    (hf : CobordismGraph.FreeEndsLie (movedGraph W φ) (turnedNet hF hpos))
    {i : Fin (movedGraph W φ).numEdges} {b : Fin 2} {n}
    (hn : (movedGraph W φ).endpoint (i, b) = Sum.inr n) {j : Fin (slots k l).length} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hc : (turnedNet hF hpos).curve (Sum.inr j) t =
      ((movedGraph W φ).edge i ((b : ℕ) : ℝ)).proj) :
    ∃ d : ℝ, 0 < d ∧ (((turnedNet hF hpos).band (Sum.inr j) t).2 :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      d • (((movedGraph W φ).edge i ((b : ℕ) : ℝ)).2 :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
  obtain ⟨j', b', n', -, hp, d, hd, hd'⟩ := hf i b n hn
  refine ⟨d, hd, Eq.trans ?_ hd'⟩
  exact congrArg (fun p : TangentBundle (collarModel 2) domain.Space ↦
    (p.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
    ((turnedNet hF hpos).band_eq_of_curve_eq (e := Sum.inr j) (e' := Sum.inr j') ht
      (Canon.arcEnd_mem_Icc b') (hc.trans hp.symm))

/-- Bands of the moved graph and of the net over one point are joined off the velocity. -/
private theorem linearIndependent_segment_moved (hW : M.IsReading W J)
    (hι : IsSpaceModel M.toBordismB ι pantsRegion)
    (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    (hφ : ∀ x, domain.val (φ (J x)) = secondMirror (F (ofCoords3 (ι x))))
    (hf : CobordismGraph.FreeEndsLie (movedGraph W φ) (turnedNet hF hpos))
    {e : (movedGraph W φ).Strand} {t : ℝ} {j : Fin (slots k l).length} {t' : ℝ}
    (ht : t ∈ (movedGraph W φ).domain e) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (hc : (turnedNet hF hpos).curve (Sum.inr j) t' = (movedGraph W φ).curve e t)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![((turnedNet hF hpos).velocity (Sum.inr j) t' :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      (1 - u) • (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from
          ((movedGraph W φ).band e t).2) +
        u • (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from
          ((turnedNet hF hpos).band (Sum.inr j) t').2)] := by
  rcases exists_of_strand_moved hW ht with ⟨i, b, n, rfl, rfl, hn⟩ |
    ⟨z, hz, w, a, -, hc₀, -, -, hb, hB⟩
  · obtain ⟨d, hd, hl⟩ := exists_band_smul hf hn ht' hc
    have key : ∀ B B' V : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1), B' = d • B →
        LinearIndependent ℝ ![V, B'] → LinearIndependent ℝ ![V, (1 - u) • B + u • B'] := by
      intro B B' V e hi
      refine LinearIndependent.pair_iff.2 fun x y h ↦ ?_
      have hpos' : 0 < (1 - u) * d⁻¹ + u := by
        rcases hu.2.lt_or_eq with h1 | h1
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) (inv_pos.2 hd)) hu.1
        · simp [h1]
      rw [show B = d⁻¹ • B' by rw [e, inv_smul_smul₀ hd.ne'], smul_smul, ← add_smul,
        smul_smul] at h
      obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hi _ _ h
      exact ⟨hx, (mul_eq_zero.1 hy).resolve_right hpos'.ne'⟩
    exact key _ _ _ hl ((turnedNet hF hpos).linearIndependent_band (Sum.inr j) ht')
  rw [hb]
  exact linearIndependent_segment_turnedNet hF hι hfig hφ hz ht' (hc.trans hc₀) hB hu

/-- The label of a coupon of the reading is that of the net once the ports agree. -/
private theorem label_moved (hW : M.IsReading W J)
    (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    (c : Fin (movedGraph W φ).numCoupons)
    (hb : ((turnedNet hF hpos).label (0 : Fin 1)).bottom = ((movedGraph W φ).label c).bottom)
    (ht : ((turnedNet hF hpos).label (0 : Fin 1)).top = ((movedGraph W φ).label c).top) :
    (turnedNet hF hpos).label (0 : Fin 1) = (movedGraph W φ).label c := by
  obtain ⟨w, hwT, -, s, t, hX, hY, hl⟩ := hW.coupon c
  have hlabel : (turnedNet hF hpos).label (0 : Fin 1) = imageLabel r ([k, l].filter (· ≠ 0))
      ([k + l].filter (· ≠ 0)) (sum_lineIndices_pants k l (k + l) rfl) := label_turned
  have hl' : (movedGraph W φ).label c = _ := hl
  have hobj : Injective (Prod.map (Bridge.toOtherModule r).obj (id : Bool → Bool)) :=
    Injective.prodMap (Bridge.moduleEquiv r).injective injective_id
  rw [hlabel, hl'] at hb ht ⊢
  obtain rfl : sigmaLine r ([k, l].filter (· ≠ 0)) = s :=
    List.map_injective_iff.2 hobj (Eq.trans (List.map_map.trans rfl) hb)
  obtain rfl : sigmaLine r ([k + l].filter (· ≠ 0)) = t :=
    List.map_injective_iff.2 hobj (Eq.trans (List.map_map.trans rfl) ht)
  exact (boxLabel_pantsCoupon k l (k + l) rfl hX hY (square_of_mem_figure hfig hwT).2).symm

/-- **The move and the mirror carry the graph of a reading of the pants onto the turned recoloured
net.** -/
theorem IsPantsMove.isCarriedBy_netGraph (hF : IsPantsMove F) (hW : M.IsReading W J)
    (hι : IsSpaceModel M.toBordismB ι pantsRegion)
    (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    {N : Canon.DecoratedCobordism (source k l r) (target k l r)}
    {φN : N.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ domain.Space}
    (hNo : Canon.IsOrientationPreserving N.bordism.orientation bordism.orientation φN)
    (hNin : ∀ x, φN (N.bordism.inFace x) = bordism.inFace x)
    (hNout : ∀ y, φN (N.bordism.outFace y) = bordism.outFace y)
    (hN : EmbeddedRibbonGraph.IsCarriedBy φN N.graph
      (netGraph (r := r) (hF.isPlaneNet k l) (imageSquare_mem_slice k l) hpos))
    (hφ : ∀ x, domain.val (φ (J x)) = secondMirror (F (ofCoords3 (ι x))))
    (hin : ∀ x, φ (W.bordism.inFace x) = bordism.inFace (Sum.map rowTurn rowTurn x))
    (hout : ∀ y, φ (W.bordism.outFace y) = bordism.outFace (rowTurn y)) :
    EmbeddedRibbonGraph.IsCarriedBy φ W.graph
      ((netGraph (r := r) (hF.isPlaneNet k l) (imageSquare_mem_slice k l)
        hpos).turnAround.recolourAlong (sigmaRecolouring r)) := by
  obtain ⟨hf, hf'⟩ := freeEndsLie_moved hNo hNin hNout hN hin hout
  choose σ hσ hσe using exists_level_change hW hfig hφ (hF := hF) (hpos := hpos)
  obtain ⟨v, hv, -⟩ := (congrArg Prod.snd hfig).symm.subset (mem_singleton _)
  obtain ⟨c₀, -⟩ := hW.coupon_surj v hv
  have : Subsingleton (Fin (movedGraph W φ).numCoupons) := ⟨fun c c' ↦ by
    obtain ⟨q, hq, e⟩ := (hσ c').bijOn.surjOn
      ((hσ c).bijOn.mapsTo (left_mem_Icc.2 (zero_le_one (α := ℝ × ℝ))))
    exact congrArg Prod.fst ((movedGraph W φ).injOn_coupon (x₁ := (c, 0))
      (left_mem_Icc.2 (zero_le_one (α := ℝ × ℝ))) (x₂ := (c', q)) hq
      ((hσe c 0 (left_mem_Icc.2 zero_le_one)).trans
        ((congrArg _ e.symm).trans (hσe c' q hq).symm)))⟩
  let eC : Fin (movedGraph W φ).numCoupons ≃ Fin (turnedNet hF hpos).numCoupons :=
    ⟨fun _ ↦ (0 : Fin 1), fun _ ↦ c₀, fun c ↦ Subsingleton.elim _ _,
      fun c ↦ Subsingleton.elim (α := Fin 1) _ _⟩
  have hid : EmbeddedRibbonGraph.IsCarriedBy id (movedGraph W φ) (turnedNet hF hpos) :=
    isCarriedBy_id_of_segments (coresLie_moved hW hι hfig hφ hf)
      (coresLie_turnedNet hW hι hfig hφ hf hf') eC σ (fun c ↦ (hσ c).isBaseChange) hσe
      (fun c ↦ label_moved hW hfig c)
      (fun e t e' t' ht ht' hc u hu ↦ by
        rcases e' with i | j
        · exact i.elim0
        · exact linearIndependent_segment_moved hW hι hfig hφ hf ht ht' hc hu)
      fun i b n hn j b' hp ↦ exists_band_smul hf hn (Canon.arcEnd_mem_Icc b') hp
  have hmap : EmbeddedRibbonGraph.IsCarriedBy φ W.graph (movedGraph W φ) :=
    .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
  exact EmbeddedRibbonGraph.IsCarriedBy.trans (g := id) φ.contMDiff contMDiff_id
    (fun x ↦ by
      rw [differential, mfderiv_id]
      exact fun a b hab ↦ hab) hmap hid

end CGP.PantsMoves

end
