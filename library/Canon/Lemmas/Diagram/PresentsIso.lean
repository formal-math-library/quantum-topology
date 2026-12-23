/-
The code of a plane diagram is determined up to relabelling, and every relabelling of it is again
a code of the diagram.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsUnique

/-!
# The codes of one plane diagram are the relabellings of one code

Let `D` be a plane diagram.  The oriented codes `(P, o)` with `Diagram.PD.Presents P o D` are read
off `D` after the crossings of `D` have been numbered and one of the four ends at each crossing
has been called the dart `0`.  This file shows that these choices are the only freedom:

* `Diagram.PD.Presents.iso`: two codes of the same plane diagram are related by `Diagram.PD.Iso`;
* `Diagram.PD.Presents.exists_isIsoVia`: more precisely some relabelling carries the first code to
  the second and the directions of the darts of the first to those of the second;
* `Diagram.PD.IsIsoVia.isMarking`, `Diagram.PD.IsIsoVia.presents`: conversely a relabelling of a
  code of `D` is a code of `D`, with the transported orientation;
* `Diagram.PD.Presents.of_iso`, `Diagram.PD.Presents.exists_presents_iff_iso`: hence the codes of
  `D` are exactly the codes related by `Diagram.PD.Iso` to a given one.
-/

namespace Diagram

namespace PD

variable {k : ℕ} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {D : PlaneDiagram k}

/-- **The code of a plane diagram is unique up to relabelling.**  Two codes of the same plane
diagram differ by a relabelling of the crossings and a rotation of the four darts at each
crossing. -/
theorem Presents.iso (h : P.Presents o D) (h' : P'.Presents o' D) : P.Iso P' := by
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨comp', par', hm'⟩ := h'
  exact iso_of_marking hm hm'

/-- Two oriented codes of the same plane diagram differ by a relabelling that carries the
direction of every dart of the first code to the direction of its image. -/
theorem Presents.exists_isIsoVia (h : P.Presents o D) (h' : P'.Presents o' D) :
    ∃ (e : P.Crossing ≃ P'.Crossing) (r : P.Crossing → ZMod 4) (hv : P.IsIsoVia P' e r),
      ∀ d, o'.out (hv.dartEquiv d) = o.out d := by
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨comp', par', hm'⟩ := h'
  obtain ⟨hl, e, r, he, hov, hout⟩ := exists_relabelling_of_marking hm hm'
  exact ⟨e, r, ⟨hl, he, hov⟩, fun d => hout d.1 d.2⟩

/-- Two oriented codes of the same plane diagram have the same writhe. -/
theorem Presents.writhe_eq_writhe (h : P.Presents o D) (h' : P'.Presents o' D) :
    P.writhe o = P'.writhe o' := by
  rw [h.writhe_eq, h'.writhe_eq]

namespace IsIsoVia

variable {e : P.Crossing ≃ P'.Crossing} {r : P.Crossing → ZMod 4}

/-- The preimage of the dart `(c', j)` under a relabelling. -/
theorem dartEquiv_symm_apply (h : P.IsIsoVia P' e r) (c' : P'.Crossing) (j : ZMod 4) :
    h.dartEquiv.symm (c', j) = (e.symm c', j - r (e.symm c')) := rfl

/-- The transported orientation, read on the original code. -/
theorem mapOrientation_out_apply (h : P.IsIsoVia P' e r) (o : P.Orientation) (d' : P'.Dart) :
    (h.mapOrientation o).out d' = o.out (h.dartEquiv.symm d') := rfl

/-- The preimage of the opposite dart is the opposite of the preimage. -/
theorem dartEquiv_symm_opp (h : P.IsIsoVia P' e r) (d' : P'.Dart) :
    h.dartEquiv.symm (P'.opp d') = P.opp (h.dartEquiv.symm d') := by
  rw [Equiv.symm_apply_eq, ← h.opp_dartEquiv, Equiv.apply_symm_apply]

/-- The preimage of the other end of an arc is the other end of the arc of the preimage. -/
theorem dartEquiv_symm_edge (h : P.IsIsoVia P' e r) (d' : P'.Dart) :
    h.dartEquiv.symm (P'.edge d') = P.edge (h.dartEquiv.symm d') := by
  rw [Equiv.symm_apply_eq, ← h.edge_dartEquiv, Equiv.apply_symm_apply]

/-- The preimage of a dart carries the same over or under label. -/
theorem isOver_dartEquiv_symm (h : P.IsIsoVia P' e r) (d' : P'.Dart) :
    P.isOver (h.dartEquiv.symm d') = P'.isOver d' := by
  rw [← h.isOver_dartEquiv, Equiv.apply_symm_apply]

/-- **A relabelling of a code of a plane diagram is a code of the diagram.**  If `comp` and `par`
place the darts of `P` on the plane diagram `D`, and a relabelling carries `P` to `P'`, then the
darts of `P'` are placed on `D` by sending each dart to the place of its preimage, and the
directions are those of the transported orientation. -/
theorem isMarking (h : P.IsIsoVia P' e r) {comp : P.Dart → Fin k} {par : P.Dart → ℝ}
    (hm : P.IsMarking o D comp par) :
    P'.IsMarking (h.mapOrientation o) D (fun d' => comp (h.dartEquiv.symm d'))
      (fun d' => par (h.dartEquiv.symm d')) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm
  have hsucc : ∀ (c' : P'.Crossing) (j : ZMod 4),
      h.dartEquiv.symm (c', j + 1) =
        ((h.dartEquiv.symm (c', j)).1, (h.dartEquiv.symm (c', j)).2 + 1) := by
    intro c' j
    rw [dartEquiv_symm_apply, dartEquiv_symm_apply]
    exact Prod.ext rfl (by ring)
  have h01 : ∀ c' : P'.Crossing, h.dartEquiv.symm (c', 1) =
      ((h.dartEquiv.symm (c', 0)).1, (h.dartEquiv.symm (c', 0)).2 + 1) := by
    intro c'
    have := hsucc c' 0
    rwa [zero_add] at this
  refine ⟨fun d' => ?_, fun c' => ?_, fun c' => ?_, fun c' => ?_, ?_, fun d' hd' => ?_, ?_⟩
  · -- the two darts of a strand sit at the same parameter point
    show comp (h.dartEquiv.symm (P'.opp d')) = comp (h.dartEquiv.symm d') ∧
      par (h.dartEquiv.symm (P'.opp d')) = par (h.dartEquiv.symm d')
    rw [h.dartEquiv_symm_opp]
    exact h1 _
  · -- the darts `0` and `1` sit at the two parameter points of one crossing
    show D (comp (h.dartEquiv.symm (c', 0))) (par (h.dartEquiv.symm (c', 0))) =
        D (comp (h.dartEquiv.symm (c', 1))) (par (h.dartEquiv.symm (c', 1))) ∧
      ¬ SameParam (comp (h.dartEquiv.symm (c', 0))) (comp (h.dartEquiv.symm (c', 1)))
        (par (h.dartEquiv.symm (c', 0))) (par (h.dartEquiv.symm (c', 1)))
    rw [h01 c']
    refine ⟨?_, marking_not_sameParam h1 h2 _ _⟩
    rw [marking_point h1 h2, marking_point h1 h2 _ ((h.dartEquiv.symm (c', 0)).2 + 1)]
  · -- the overcrossing strand is the chosen branch
    show P'.oddOver c' = true ↔
      D.IsOver (comp (h.dartEquiv.symm (c', 1))) (par (h.dartEquiv.symm (c', 1)))
    rw [← marking_isOver_iff h1 h2 h3, h.isOver_dartEquiv_symm]
    rfl
  · -- the darts leave the crossing counterclockwise
    show (h.mapOrientation o).out (c', 0) = (h.mapOrientation o).out (c', 1) ↔
      0 < planeDet (deriv (D (comp (h.dartEquiv.symm (c', 0)))) (par (h.dartEquiv.symm (c', 0))))
        (deriv (D (comp (h.dartEquiv.symm (c', 1)))) (par (h.dartEquiv.symm (c', 1))))
    rw [mapOrientation_out_apply, mapOrientation_out_apply, h01 c']
    exact marking_out_eq_iff h1 h2 h4 _ _
  · -- the crossings correspond bijectively
    have hfun : (fun c' : P'.Crossing =>
        D (comp (h.dartEquiv.symm (c', 0))) (par (h.dartEquiv.symm (c', 0)))) =
        (fun c : P.Crossing => D (comp (c, 0)) (par (c, 0))) ∘ e.symm := by
      funext c'
      show D (comp (h.dartEquiv.symm (c', 0))) (par (h.dartEquiv.symm (c', 0))) =
        D (comp (e.symm c', 0)) (par (e.symm c', 0))
      rw [dartEquiv_symm_apply, marking_point h1 h2]
    show Set.BijOn (fun c' : P'.Crossing =>
      D (comp (h.dartEquiv.symm (c', 0))) (par (h.dartEquiv.symm (c', 0)))) Set.univ D.crossings
    rw [hfun]
    exact h5.comp (e.symm.bijective.bijOn_univ)
  · -- arcs run to the next crossing
    have hd : o.out (h.dartEquiv.symm d') = true := hd'
    obtain ⟨δ, hδ, hs, hfree⟩ := h6 _ hd
    refine ⟨δ, hδ, ?_, hfree⟩
    show SameParam (comp (h.dartEquiv.symm (P'.edge d'))) (comp (h.dartEquiv.symm d'))
      (par (h.dartEquiv.symm (P'.edge d'))) (par (h.dartEquiv.symm d') + δ)
    rw [h.dartEquiv_symm_edge]
    exact hs
  · -- loops
    exact h.loops_eq.symm.trans h7

/-- A relabelling of a code of a plane diagram, with the transported orientation, is a code of
the diagram. -/
theorem presents (h : P.IsIsoVia P' e r) (hp : P.Presents o D) :
    P'.Presents (h.mapOrientation o) D := by
  obtain ⟨comp, par, hm⟩ := hp
  exact ⟨_, _, h.isMarking hm⟩

end IsIsoVia

/-- A code related by `Diagram.PD.Iso` to a code of a plane diagram is a code of the diagram, for
a suitable orientation. -/
theorem Presents.of_iso (hp : P.Presents o D) (hi : P.Iso P') :
    ∃ o' : P'.Orientation, P'.Presents o' D := by
  obtain ⟨e, r, hv⟩ := (iso_iff P P').1 hi
  exact ⟨hv.mapOrientation o, hv.presents hp⟩

/-- **The codes of a plane diagram are the relabellings of one of them.**  If `(P, o)` is a code
of the plane diagram `D`, then a code `P'` is a code of `D`, for some orientation, exactly when it
is related to `P` by `Diagram.PD.Iso`. -/
theorem Presents.exists_presents_iff_iso (hp : P.Presents o D) :
    (∃ o' : P'.Orientation, P'.Presents o' D) ↔ P.Iso P' :=
  ⟨fun ⟨_, hp'⟩ => hp.iso hp', hp.of_iso⟩

end PD

end Diagram
