/-
An isotopy step between frames is a relabelling of the records with the regions of the frames.
-/
import Canon.Bridge.Proofs.Knot.Movie.IsotopyPlane
import Canon.Lemmas.BarNatan.FrameRecord
import Canon.Lemmas.BarNatan.RelabelOfMap
import Canon.Lemmas.Diagram.Raw.Drawing.RegionMap

/-!
# Isotopy steps between records

An isotopy of the plane that carries the diagram of one frame to that of another carries regions
to regions, so an isotopy step between frames is the step of codes of a relabelling of the two
records with the regions of the frames.

## Main results

* `BarNatan.OrientedTangleDiagram.exists_relabel_of_isIsotopyStep`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter Set Function

namespace BarNatan.OrientedTangleDiagram

open TangleDiagram (relabel)
open ComplexCurve (cross)

/-- The plane as the complex plane, a continuous linear equivalence. -/
private def planeComplexEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

private theorem planeComplexEquiv_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planeComplexEquiv v = Diagram.planeToComplex v := by
  apply Complex.ext <;>
    simp [planeComplexEquiv, Diagram.planeToComplex_re, Diagram.planeToComplex_im,
      Complex.orthonormalBasisOneI_repr_symm_apply]

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  {E : Knot.LinkCobordism F.link G.link}

/-- **An isotopy step between frames is a relabelling of the records of the frames.** -/
theorem exists_relabel_of_isIsotopyStep {s : Knot.MovieStep X.toCode Y.toCode}
    (hk : s.kind = .isotopy) (hs : Knot.IsIsotopyStep F G E s) :
    ∃ (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
      (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
      (h : (X.ofFrame F).IsRelabelling (Y.ofFrame G) e r π),
      (MovieStep.relabel (X := X.ofFrame F) (Y := Y.ofFrame G) e r π h).toKnot = s := by
  classical
  obtain ⟨M, eC, ψ, φ, hdet, hφ, hψ, hd, hl, hsd, hsl, hsld, hsdl⟩ := hs.exists_planeMap
  set P := toPD X
  set P' := toPD Y
  let sl : Fin X.numCrossings × Fin 4 ≃ P.Dart := P.slotDart (toOrientation X)
  let sl' : Fin Y.numCrossings × Fin 4 ≃ P'.Dart := P'.slotDart (toOrientation Y)
  let e : Fin X.numCrossings ≃ Fin Y.numCrossings := M.crossing
  let π : Fin X.arcs.loops ≃ Fin Y.arcs.loops := M.circle
  let μ : P.Dart → P'.Dart := fun d => sl' (Prod.map e id (sl.symm d))
  let r' : Fin X.numCrossings → ZMod 4 := fun c =>
    P'.underInPos (toOrientation Y) (e c) - P.underInPos (toOrientation X) c
  let r : Fin X.numCrossings → Fin 4 := r'
  have hμ' : ∀ (c : P.Crossing) (p : ZMod 4), μ (c, p) = (e c, p + r' c) := by
    intro c p
    refine Prod.ext rfl ?_
    show P'.underInPos (toOrientation Y) (e c) + (ZMod.finEquiv 4)
        ((ZMod.finEquiv 4).symm (p - P.underInPos (toOrientation X) c)) =
      p + (P'.underInPos (toOrientation Y) (e c) - P.underInPos (toOrientation X) c)
    rw [RingEquiv.apply_symm_apply]
    ring
  have hμ : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0,
      dartOf (relabel e r x) = μ (dartOf x) := by
    rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · exact (hμ' c p).symm
  have hslot : ∀ d : P.Dart, μ d = sl' (Prod.map e id (sl.symm d)) := fun _ => rfl
  have hout : ∀ d, (toOrientation Y).out (μ d) = (toOrientation X).out d := fun d => by
    conv_rhs => rw [← sl.apply_symm_apply d]
    show (toOrientation Y).out (P'.slotDart _ _) = (toOrientation X).out (P.slotDart _ _)
    refine (Diagram.PD.out_slotDart _ _ _).trans (Eq.trans ?_ (Diagram.PD.out_slotDart _ _ _).symm)
    have hpos : P'.isPositiveAt (toOrientation Y) (e (sl.symm d).1) =
      P.isPositiveAt (toOrientation X) (sl.symm d).1 := M.isPositive_eq (sl.symm d).1
    exact congrArg (fun b : Bool => ![false, b, true, !b] (sl.symm d).2) hpos
  have hedge : ∀ d, P'.edge (μ d) = μ (P.edge d) := fun d => by
    have h := M.edge_eq (sl.symm d)
    change Prod.map e id (sl.symm (P.edge (sl (sl.symm d)))) =
      sl'.symm (P'.edge (sl' (Prod.map e id (sl.symm d)))) at h
    rw [Equiv.apply_symm_apply] at h
    exact (sl'.apply_symm_apply _).symm.trans (congrArg sl' h.symm)
  have hsurj : Surjective μ := fun d' =>
    ⟨sl ((e.symm (sl'.symm d').1), (sl'.symm d').2), by
      show sl' (Prod.map e id (sl.symm (sl _))) = d'
      rw [Equiv.symm_apply_apply]
      simp only [Prod.map_apply, Equiv.apply_symm_apply, id_eq]
      exact sl'.apply_symm_apply d'⟩
  have hisOver : ∀ d, P'.isOver (μ d) = P.isOver d := fun d => by
    conv_rhs => rw [← sl.apply_symm_apply d]
    show P'.isOver (P'.slotDart _ _) = P.isOver (P.slotDart _ _)
    refine (Diagram.PD.isOver_slotDart _ _ _).trans
        (Eq.trans ?_ (Diagram.PD.isOver_slotDart _ _ _).symm)
    rfl
  -- the map of the complex plane
  let L := planeComplexEquiv
  let h : ℂ ≃ₜ ℂ := (L.symm.toHomeomorph.trans ψ.toHomeomorph).trans L.toHomeomorph
  have hh : ∀ v, h (Diagram.planeToComplex v) = Diagram.planeToComplex (ψ v) := fun v => by
    show L (ψ (L.symm _)) = _
    rw [← planeComplexEquiv_apply, ← planeComplexEquiv_apply, L.symm_apply_apply]
  let A := F.complexDrawing
  let B := G.complexDrawing
  have H : A.IsCarriedBy B h eC φ (fun i => deriv (φ i)) μ := by
    refine ⟨fun p => ?_, fun i t => ?_, fun i t =>
        ⟨((hφ i).1.differentiable (by simp) t).hasDerivAt,
      (hφ i).2.2 t⟩, fun i => (hφ i).surjective, fun d => ?_, hout, hedge, hsurj⟩
    · refine ⟨(L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp ((fderiv ℝ ψ (L.symm p)).comp
        (L.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))), ?_, fun v w hvw => ?_⟩
      · exact L.hasFDerivAt.comp p
          (((contMDiff_iff_contDiff.1 ψ.contMDiff).differentiable (by simp)
            _).hasFDerivAt.comp p L.symm.hasFDerivAt)
      · show 0 < cross (L (fderiv ℝ ψ (L.symm p) (L.symm v))) (L (fderiv ℝ ψ (L.symm p) (L.symm w)))
        rw [planeComplexEquiv_apply, planeComplexEquiv_apply, Diagram.cross_planeToComplex,
          Diagram.planeDet_map]
        refine mul_pos (hdet _) ?_
        rw [← Diagram.cross_planeToComplex, ← planeComplexEquiv_apply, ← planeComplexEquiv_apply,
          L.apply_symm_apply, L.apply_symm_apply]
        exact hvw
    · simp only [A, B, Knot.Frame.complexDrawing_curve, hh, hψ]
    · obtain ⟨x, rfl⟩ := sl.surjective d
      have hA : A.comp = F.comp ∧ A.par = F.par := ⟨F.complexDrawing_comp, F.complexDrawing_par⟩
      have hB : B.comp = G.comp ∧ B.par = G.par := ⟨G.complexDrawing_comp, G.complexDrawing_par⟩
      show Diagram.SameParam (B.comp (sl' (Prod.map e id (sl.symm (sl x))))) (eC (A.comp (sl x)))
        (B.par (sl' (Prod.map e id (sl.symm (sl x))))) (φ (A.comp (sl x)) (A.par (sl x)))
      rw [hA.1, hA.2, hB.1, hB.2, Equiv.symm_apply_apply]
      exact (hd x).2
  obtain ⟨g, hg0, hgd, hgs, hgl⟩ := H.exists_regionMap (M := F.partData) (M' := G.partData)
    (π := π) π.surjective hl
  have hmem : ∀ v ∈ F.partData.values, g v ∈ G.partData.values := by
    rintro v (rfl | (⟨d, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [hg0]; exact .inl rfl
    · rw [hgd]; exact G.partData.sideValue_mem _
    all_goals
      rcases Sym2.eq_iff.1 (hgs j) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first
        | (rw [h1]; first | exact G.partData.innerValue_mem _ | exact G.partData.outerValue_mem _)
        | (rw [h2]; first | exact G.partData.innerValue_mem _ | exact G.partData.outerValue_mem _)
  let gR : Fin (X.ofFrame F).regions → Fin (Y.ofFrame G).regions := fun a =>
    Y.frameRegion G (hmem _ ((X.frameRegionEquiv F).symm a).2)
  have hgR : ∀ {v} (hv : v ∈ F.partData.values) {v'} (hv' : v' ∈ G.partData.values), g v = v' →
      gR (X.frameRegion F hv) = Y.frameRegion G hv' := fun {v} hv {v'} hv' he => by
    simp only [gR, frameRegion, Equiv.symm_apply_apply]
    exact congrArg (Y.frameRegionEquiv G) (Subtype.ext he)
  have hpair : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0,
      Y.arcs.pair (relabel e r x) = relabel e r (X.arcs.pair x) := fun x => by
    have h := hedge (dartOf x)
    rw [← hμ x] at h
    change dartOf (Y.arcs.pair (Sum.inr ⟨(dartOf (relabel e r x)).1, (dartOf (relabel e r x)).2⟩)) =
      μ (dartOf (X.arcs.pair (Sum.inr ⟨(dartOf x).1, (dartOf x).2⟩))) at h
    rw [inr_dartOf, inr_dartOf, ← hμ (X.arcs.pair x)] at h
    rw [← inr_dartOf (Y.arcs.pair (relabel e r x)), ← inr_dartOf (relabel e r (X.arcs.pair x)), h]
  have hover : ∀ c : Fin X.numCrossings,
      Y.oddOver (e c) = (X.oddOver c != decide (r c = 1 ∨ r c = 3)) := fun c => by
    have h : P'.isOver (e c, (0 : ZMod 4) + r' c) = P.isOver (c, 0) :=
      (congrArg P'.isOver (hμ' c 0)).symm.trans (hisOver (c, 0))
    change Diagram.PD.overOfOdd Y.oddOver (e c, (0 : ZMod 4) + r' c) =
      Diagram.PD.overOfOdd X.oddOver (c, (0 : ZMod 4)) at h
    have key : ∀ (a b : Bool) (u : ZMod 4),
        (decide ((0 : ZMod 4) + u = 1 ∨ (0 : ZMod 4) + u = 3) == b) =
          (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == a) →
        b = (a != decide (u = 1 ∨ u = 3)) := by decide
    exact (key _ _ (r' c) h).trans (congrArg _ (decide_eq_decide.2 Iff.rfl))
  have hstart : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0,
      Y.start (relabel e r x) = X.start x := fun x => by
    have h := hout (dartOf x)
    rw [← hμ x] at h
    change Y.start (Sum.inr ⟨(dartOf (relabel e r x)).1, (dartOf (relabel e r x)).2⟩) =
      X.start (Sum.inr ⟨(dartOf x).1, (dartOf x).2⟩) at h
    rwa [inr_dartOf, inr_dartOf] at h
  have hregion : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0,
      Y.frameRegion G (G.partData.sideValue_mem (dartOf (relabel e r x))) =
        gR (X.frameRegion F (F.partData.sideValue_mem (dartOf x))) := fun x =>
    (hgR _ _ ((hgd (dartOf x)).trans (congrArg G.partData.sideValue (hμ x).symm))).symm
  have hsides : ∀ l : Fin X.arcs.loops,
      s(Y.frameRegion G (G.partData.innerValue_mem (π l)),
          Y.frameRegion G (G.partData.outerValue_mem (π l))) =
        Sym2.map gR s(X.frameRegion F (F.partData.innerValue_mem l),
          X.frameRegion F (F.partData.outerValue_mem l)) := fun l => by
    refine Eq.trans ?_ (Sym2.map_mk gR _ _).symm
    rcases Sym2.eq_iff.1 (hgs l) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hgR _ (G.partData.innerValue_mem _) h1, hgR _ (G.partData.outerValue_mem _) h2]
      rfl
    · rw [hgR _ (G.partData.outerValue_mem _) h1, hgR _ (G.partData.innerValue_mem _) h2,
        Sym2.eq_swap]
      rfl
  have hw : ∀ (n : ℕ) (P₀ : Diagram.RawPD) (o₀ : P₀.Orientation) (C : P₀.ComplexDrawing o₀ n)
      (i : Fin n), 0 < cross (C.velocity i 0) (C.velocity i 0 * Complex.I) := fun n P₀ o₀ C i => by
    rw [ComplexCurve.cross_mul_self_left, Complex.I_im, mul_one]
    exact Complex.normSq_pos.2 (C.velocity_ne_zero i 0)
  have hleft : ∀ l : Fin X.arcs.loops, (Y.ofFrame G).left (π l) = gR ((X.ofFrame F).left l) :=
    fun l => by
    have h := hgl l _ _ (hw _ _ _ A _) (hw _ _ _ B _)
    simp only [ofFrame]
    split_ifs at h ⊢
    all_goals exact (hgR _ _ h).symm
  refine ⟨e, r, π, isRelabelling_of_map hpair hover hstart gR hregion (hgR _ _ hg0).symm hsides
    hleft, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact hk.symm
  · funext d d'
    refine propext ?_
    show d' = dartOf (relabel e r (Sum.inr ⟨d.1, d.2⟩)) ↔ _
    rw [hμ]
    have key : ∀ z z', s.dart (sl z) (sl' z') ↔ z' = Prod.map e id z := hsd
    obtain ⟨z, rfl⟩ := sl.surjective d
    obtain ⟨z', rfl⟩ := sl'.surjective d'
    refine Iff.trans ?_ (key z z').symm
    exact ⟨fun he => sl'.injective (he.trans (congrArg (fun w => sl' (Prod.map e id w))
        (sl.symm_apply_apply z))),
      fun he => (congrArg sl' he).trans (congrArg (fun w => sl' (Prod.map e id w))
        (sl.symm_apply_apply z).symm)⟩
  · funext j j'; exact propext (hsl j j').symm
  · funext j d'; exact propext ⟨False.elim, hsld j d'⟩
  · funext d j'; exact propext ⟨False.elim, hsdl d j'⟩

end BarNatan.OrientedTangleDiagram

end
