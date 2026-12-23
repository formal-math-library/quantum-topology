/-
Diagrams that smooth to a face of theirs.
-/
import Canon.Lemmas.Diagram.CrossingChanges
import Canon.Lemmas.Diagram.FaceExtension.Pinch
import Canon.Lemmas.Diagram.PartialResolution
import Canon.Lemmas.Diagram.Resolve

/-!
# Smoothing the crossings off a face

A diagram `E` smooths to `D` when smoothing its crossings off those of `D`, one after the other
and each as a base state prescribes, leaves the code `D` itself.  A pinch and a curl on a free
circle, smoothed at the new crossing as they undo, leave the diagram they came from.  Forgetting
the places of the crossings, this is a resolution in the sense of
`Diagram.PD.IsResolution`.

## Main definitions

* `Diagram.PD.SmoothsTo E D cr base`.

## Main results

* `Diagram.PD.SmoothsTo.trans`: smoothings compose.
* `Diagram.PD.SmoothsTo.isResolution`: the resolution.
* `Diagram.PD.smoothsTo_pinch`, `Diagram.PD.smoothsTo_curlTop`: the extensions by one crossing.
* `Diagram.PD.smoothsTo_pinch_crossingChange`: a changed crossing is smoothed the other way.
-/

namespace Diagram

namespace PD

/-- Smoothing the crossings of `E` outside the range of `cr`, one after the other and each as
`base` prescribes, leaves the code `D`, with the crossing `c` at the place of `cr c`. -/
inductive SmoothsTo : ∀ E D : PD, (D.Crossing → E.Crossing) → E.State → Prop
  /-- Nothing is left to smooth. -/
  | refl (D : PD) (base : D.State) : SmoothsTo D D id base
  /-- A crossing off the range is smoothed first. -/
  | resolve {E D : PD} {cr : D.Crossing → E.Crossing} {base : E.State} (c : E.Crossing) (b : Bool)
      (hc : ∀ d, cr d ≠ c) (hb : base c = b)
      (h : SmoothsTo (E.resolve c b) D (fun d => unskip c (cr d) (hc d))
        fun i => base (skip c i)) : SmoothsTo E D cr base

namespace SmoothsTo

variable {D E F : PD} {cr : D.Crossing → E.Crossing} {base : E.State}

/-- Only the base state off the range matters. -/
theorem congr_base (h : SmoothsTo E D cr base) :
    ∀ {base' : E.State}, (∀ e, e ∉ Set.range cr → base' e = base e) →
      SmoothsTo E D cr base' := by
  induction h with
  | refl D base => exact fun _ => SmoothsTo.refl D _
  | @resolve E D cr base c b hc hb _ ih =>
    exact fun {base'} he => SmoothsTo.resolve c b hc
      ((he c fun ⟨d, hd⟩ => hc d hd).trans hb)
      (ih fun i hi => he _ fun ⟨d, hd⟩ => hi ⟨d, skip_injective c
        ((skip_unskip c _ (hc d)).trans hd)⟩)

/-- **Smoothings compose.** -/
theorem trans {g : E.Crossing → F.Crossing} {baseF : F.State} (h : SmoothsTo F E g baseF)
    (h' : SmoothsTo E D cr base) (hbase : ∀ e, e ∉ Set.range cr → baseF (g e) = base e) :
    SmoothsTo F D (g ∘ cr) baseF := by
  induction h with
  | refl E baseF => exact h'.congr_base hbase
  | @resolve F E g baseF c b hc hb _ ih =>
    refine SmoothsTo.resolve c b (fun d => hc (cr d)) hb (ih h' fun e he => ?_)
    exact (congrArg baseF (skip_unskip c _ (hc e))).trans (hbase e he)

/-- A diagram equal to the smoothed one smooths to it by places. -/
theorem of_eq (h : E = D) (hcr : ∀ d, (cr d).val = d.val) (base : E.State) :
    SmoothsTo E D cr base := by
  subst h
  obtain rfl : cr = id := funext fun d => Fin.ext (hcr d)
  exact SmoothsTo.refl E base

/-- **Smoothing off a face is a resolution** of the partial state that is undecided on the face
and agrees with the base off it. -/
theorem isResolution (h : SmoothsTo E D cr base) :
    ∀ {s : E.Crossing → Option Bool}, (∀ d, s (cr d) = none) →
      (∀ e, e ∉ Set.range cr → s e = some (base e)) → IsResolution E s D := by
  induction h with
  | refl D base =>
    intro s hon _
    rw [show s = fun _ => none from funext hon]
    exact IsResolution.done D
  | @resolve E D cr base c b hc hb _ ih =>
    intro s hon hoff
    exact IsResolution.step c b ((hoff c fun ⟨d, hd⟩ => hc d hd).trans (congrArg some hb))
      (ih (fun d => (congrArg s (skip_unskip c _ (hc d))).trans (hon d))
        fun i hi => hoff _ fun ⟨d, hd⟩ => hi ⟨d, skip_injective c
          ((skip_unskip c _ (hc d)).trans hd)⟩)

/-- One crossing is smoothed. -/
theorem of_resolve_eq (c : E.Crossing) (h : E.resolve c (base c) = D) (hc : ∀ d, cr d ≠ c)
    (hcr : ∀ d, (unskip c (cr d) (hc d)).val = d.val) : SmoothsTo E D cr base :=
  SmoothsTo.resolve c (base c) hc rfl (SmoothsTo.of_eq h hcr _)

end SmoothsTo

/-- The crossing before the last has the place it had. -/
theorem skip_last_val {n : ℕ} (i : Fin (n + 1 - 1)) : (skip (Fin.last n) i).val = i.val := by
  rw [skip_val, if_pos]
  exact i.2

/-- The place of an old crossing after the last is smoothed. -/
theorem unskip_last_castSucc_val {n : ℕ} (c : Fin n) (h : c.castSucc ≠ Fin.last n) :
    (unskip (Fin.last n) c.castSucc h).val = c.val := by
  rw [unskip_val, if_pos (show c.castSucc.val < (Fin.last n).val from c.2)]
  rfl

variable {D : PD}

/-- **Smoothing a pinch where it pulls the arcs apart** leaves the diagram. -/
theorem resolve_pinch {x y : D.Dart} (hp : IsPlanarPairing (insEdge D.edge x y)) (hxy : x ≠ y) :
    (D.pinch x y hp).resolve (Fin.last D.numCrossings) false = D := by
  set E := D.pinch x y hp
  obtain ⟨v0, v1, -, -, -, -, -⟩ := insEdge_values D.edge_edge D.edge_ne hxy
  have hs : ∀ i, E.smooth (fun _ => false) (Fin.last D.numCrossings, i) =
      (Fin.last D.numCrossings, 3 - i) := fun i => pinch_smooth_last rfl i
  have hR : E.resolveEdge (Fin.last D.numCrossings) false = insBase D.edge := by
    rw [resolveEdge_eq_detach, hs 0, hs 2, show (3 : ZMod 4) - 0 = 3 by decide,
      show (3 : ZMod 4) - 2 = 1 by decide]
    exact detach_detach_insEdge D.edge_edge D.edge_ne hxy
  have hdart : ∀ z : (E.resolve (Fin.last D.numCrossings) false).Dart,
      E.resolveDart (Fin.last D.numCrossings) false z =
        liftDart ((⟨z.1.val, z.1.2⟩ : D.Crossing), z.2) := fun z =>
    Prod.ext (Fin.ext (skip_last_val z.1)) rfl
  refine ext' (Nat.add_sub_cancel D.numCrossings 1) (fun d => ?_) (fun d => ?_) ?_
  · have h := E.resolveDart_edge (Fin.last D.numCrossings) false d
    rw [hdart, hR, hdart, insBase_liftDart] at h
    exact (liftDart_injective h).symm
  · show D.isOver _ = E.isOver (E.resolveDart (Fin.last D.numCrossings) false d)
    rw [hdart]
    show _ = Fin.lastCases (motive := fun _ => Bool) _ _ (Fin.castSucc _)
    rw [Fin.lastCases_castSucc]
    rfl
  · show D.loops + E.resolveLoops (Fin.last D.numCrossings) false = D.loops
    have e1 : E.edge (Fin.last D.numCrossings, 1) = liftDart y := v1
    have h1 : E.edge (Fin.last D.numCrossings, 0) ≠
        E.smooth (fun _ => false) (Fin.last D.numCrossings, 0) := by
      rw [hs, show E.edge (Fin.last D.numCrossings, 0) = liftDart x from v0]
      exact liftDart_ne_last x _
    have h2 : E.edge (Fin.last D.numCrossings, 2) ≠
        E.smooth (fun _ => false) (Fin.last D.numCrossings, 2) := by
      rw [hs, show (3 : ZMod 4) - 2 = 1 by decide]
      intro h
      have h' := congrArg E.edge h
      rw [E.edge_edge, e1] at h'
      exact liftDart_ne_last y 2 h'.symm
    unfold resolveLoops
    rw [if_neg h1, if_neg h2, if_neg fun h => liftDart_fst_ne_last x
      ((congrArg Prod.fst (v0 : E.edge (Fin.last D.numCrossings, 0) = _)).symm.trans h.1)]
    rfl

/-- **Smoothing a curl on a free circle where it undoes** leaves the diagram. -/
theorem resolve_curlTop (hl : 0 < D.loops) :
    (D.curlTop hl).resolve (Fin.last D.numCrossings) false = D := by
  set E := D.curlTop hl
  have he : ∀ i, E.edge (Fin.last D.numCrossings, i) = (Fin.last D.numCrossings, 3 - i) :=
    fun i => curlEdge_none_last i
  have hs : ∀ i, E.smooth (fun _ => false) (Fin.last D.numCrossings, i) =
      (Fin.last D.numCrossings, 1 - i) := fun i => D.curlTop_smooth_last hl rfl i
  have hdart : ∀ z : (E.resolve (Fin.last D.numCrossings) false).Dart,
      E.resolveDart (Fin.last D.numCrossings) false z =
        liftDart ((⟨z.1.val, z.1.2⟩ : D.Crossing), z.2) := fun z =>
    Prod.ext (Fin.ext (skip_last_val z.1)) rfl
  have hR : ∀ d : D.Dart, E.resolveEdge (Fin.last D.numCrossings) false (liftDart d) =
      liftDart (D.edge d) := fun d => by
    have e : E.edge (liftDart d) = liftDart (D.edge d) := curlEdge_none_liftDart d
    rw [E.resolveEdge_of_ne _ _ _ (liftDart_fst_ne_last d)
      (by rw [e]; exact liftDart_fst_ne_last _), e]
  refine ext' (Nat.add_sub_cancel D.numCrossings 1) (fun d => ?_) (fun d => ?_) ?_
  · have h := E.resolveDart_edge (Fin.last D.numCrossings) false d
    rw [hdart, hdart, hR] at h
    exact (liftDart_injective h).symm
  · show D.isOver _ = E.isOver (E.resolveDart (Fin.last D.numCrossings) false d)
    rw [hdart]
    show _ = Fin.lastCases (motive := fun _ => Bool) _ _ (Fin.castSucc _)
    rw [Fin.lastCases_castSucc]
    rfl
  · show (D.loops - 1) + E.resolveLoops (Fin.last D.numCrossings) false = D.loops
    unfold resolveLoops
    simp only [he, hs]
    have k : ∀ {i j : ZMod 4}, i ≠ j → ((Fin.last D.numCrossings, i) : E.Dart) ≠
        (Fin.last D.numCrossings, j) := fun h e => h (congrArg Prod.snd e)
    rw [if_neg (k (by decide)), if_neg (k (by decide)), if_pos ⟨trivial, trivial, k (by decide)⟩]
    omega

/-- The pinched diagram smooths to the diagram. -/
theorem smoothsTo_pinch {x y : D.Dart} (hp : IsPlanarPairing (insEdge D.edge x y)) (hxy : x ≠ y) :
    SmoothsTo (D.pinch x y hp) D Fin.castSucc fun _ => false :=
  SmoothsTo.of_resolve_eq _ (D.resolve_pinch hp hxy) (fun c => Fin.castSucc_ne_last c)
    fun c => unskip_last_castSucc_val c _

/-- The diagram with a curl on a free circle smooths to the diagram. -/
theorem smoothsTo_curlTop (hl : 0 < D.loops) :
    SmoothsTo (D.curlTop hl) D Fin.castSucc fun _ => false :=
  SmoothsTo.of_resolve_eq _ (D.resolve_curlTop hl) (fun c => Fin.castSucc_ne_last c)
    fun c => unskip_last_castSucc_val c _

/-- **A changed pinch is smoothed the other way.** -/
theorem smoothsTo_pinch_crossingChange {x y : D.Dart}
    (hp : IsPlanarPairing (insEdge D.edge x y)) (hxy : x ≠ y) :
    SmoothsTo ((D.pinch x y hp).crossingChange (Fin.last D.numCrossings)) D Fin.castSucc
      fun _ => true :=
  SmoothsTo.of_resolve_eq _
    (((D.pinch x y hp).resolve_crossingChange _ _).trans (D.resolve_pinch hp hxy))
    (fun c => Fin.castSucc_ne_last c) fun c => unskip_last_castSucc_val c _

end PD

end Diagram
