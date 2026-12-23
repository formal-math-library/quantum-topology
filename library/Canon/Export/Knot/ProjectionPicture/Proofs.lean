import Canon.Export.Knot.ProjectionPicture.Statements
import Canon.Lemmas.Export.Knot.ProjectionCode
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The projection of a tangle draws its code: proof
-/

open Set

namespace Export

/-- The projected image of a closed component without crossings is a simple closed curve. -/
theorem exists_injective_circleMap_freeLoop {k l : ℕ} (T : TangleB k l)
    (j : Fin l) (hj : ∀ t, TangleB.proj (T.circle j t) ∉ T.crossings) :
    ∃ γ : C(Circle, ℝ × ℝ), Function.Injective γ ∧
      (range fun t => TangleB.proj (T.circle j t)) = range γ := by
  have hc : Continuous fun t => TangleB.proj (T.circle j t) := by
    have h := (T.circle_contDiff j).continuous
    exact h.fst.prodMk h.snd.snd
  have hp : Function.Periodic (fun t => TangleB.proj (T.circle j t)) 1 := fun t => by
    simp only [T.circle_periodic j t]
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  refine ⟨⟨hp.lift ∘ e.symm, (continuous_quot_lift _ hc).comp e.symm.continuous⟩, ?_, ?_⟩
  · show Function.Injective (hp.lift ∘ e.symm)
    refine Function.Injective.comp ?_ e.symm.injective
    rintro ⟨s⟩ ⟨t⟩ h
    have h' := eq_of_proj_eq_of_notMem
      (TangleB.curve_mem_carrier_of_mem_familyDomain T (x := Sum.inr j) (t := s) (mem_univ _))
      (TangleB.curve_mem_carrier_of_mem_familyDomain T (x := Sum.inr j) (t := t) (mem_univ _))
      h (hj s)
    obtain ⟨-, n, hn⟩ := T.circle_eq_imp h'
    refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-n, ?_⟩)
    simp
    linarith
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨e t, (congrArg hp.lift (e.symm_apply_apply t)).trans rfl⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨t, ht⟩ := Quotient.mk''_surjective (e.symm z)
      exact ⟨t, by
        show _ = hp.lift (e.symm z)
        rw [← ht]
        rfl⟩

/-- If a code is read off a tangle, the projected image is a drawing of it and a family of loops.

Route: the theorem `Canon.VirtualTangleDiagram.IsProjectionOf.exists_picture`, proved again
in `Export.exists_drawing_of_presents`: the runs of the tangle between
marked points are the edges, and the closed components without crossings the loops. Departure:
that theorem is not imported, as the codes keep the marking that it builds. -/
theorem exists_picture_of_presents_proved {a b k l : ℕ} {P : TangleB.PD a b} {o : P.Orientation}
    {T : TangleB k l} (hT : T.HasGenericProjection) (h : P.Presents o T) :
    ∃ (A : Set (ℝ × ℝ)) (pos : (Fin P.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b) → ℝ × ℝ) (f : Fin P.loops → Set (ℝ × ℝ)),
      IsPlaneDrawing P 0 T.height A T.crossings (T.planeDiagram hT).2 pos ∧
      IsLoopFamily A T.crossings f ∧
      A ∪ (⋃ i, f i) = (T.planeDiagram hT).1 ∧
      ∀ q : ℝ × ℝ, (∃ p, pos (Sum.inr p) = q) ↔
        ∃ (i : Fin k) (t : ℝ), (t = 0 ∨ t = 1) ∧ ((T.arc i t).1, (T.arc i t).2.2) = q := by
  obtain ⟨pos, dir, path, loop, hpos, hbij, -, hend, hcont, hzero, hrev, hoff, hsep, hgerm,
    hcross, hloop, hloops, hcover, hbot, htop, hmono, hmono', hends, hall⟩ :=
    exists_drawing_of_presents h
  have hend_arc : ∀ (i : Fin k) (t : ℝ), (t = 0 ∨ t = 1) →
      ∃ p, pos (Sum.inr p) = TangleB.proj (T.arc i t) := fun i t ht => by
    obtain ⟨s, hs⟩ : ∃ s : Bool, t = if s then 1 else 0 := by
      rcases ht with rfl | rfl
      exacts [⟨false, by simp⟩, ⟨true, by simp⟩]
    obtain ⟨p, hp⟩ := hall (i, s)
    exact ⟨p, hp.trans (by rw [hs]; rfl)⟩
  refine ⟨⋃ d, path d '' Icc (0 : ℝ) 1, pos, loop,
    ⟨fun x => dir (Sum.inl x), path, hpos, hbij, ⟨T.height_pos, hbot, htop, hmono, hmono'⟩, hend,
      fun d => (hcont d).continuousOn, hzero, fun d s _ => hrev d s, hoff, hsep,
      fun x => hgerm (Sum.inl x),
      fun x => ⟨(hcross x).1, (hcross x).2.1,
        isOver_of_mem_planeDiagram hT hpos hcross, (hcross x).2.2⟩, rfl,
      fun q hq => (proj_mem_Ioo_or_end T (hcover.le (Or.inl hq))).imp id ?_⟩,
    ⟨fun i => ?_, hloops, fun i => ⟨(hloop i).2.2.2.2, (hloop i).2.2.1⟩⟩,
    hcover, fun q => ⟨?_, ?_⟩⟩
  · rintro ⟨i, t, ht, rfl⟩
    exact hend_arc i t ht
  · obtain ⟨j, hj⟩ := (hloop i).2.2.2.1
    have hfree : ∀ t, TangleB.proj (T.circle j t) ∉ T.crossings := fun t ht =>
      disjoint_left.1 (hloop i).2.2.1 (hj ▸ ⟨t, rfl⟩) ht
    obtain ⟨γ, hγ, hr⟩ := exists_injective_circleMap_freeLoop T j hfree
    exact ⟨γ, hγ, hj.trans hr⟩
  · rintro ⟨p, rfl⟩
    obtain ⟨⟨i, s⟩, he, -⟩ := hends p
    exact ⟨i, if s then 1 else 0, by cases s <;> simp, he.symm⟩
  · rintro ⟨i, t, ht, rfl⟩
    exact hend_arc i t ht

end Export
