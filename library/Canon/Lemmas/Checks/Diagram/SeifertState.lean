/-
The states of a diagram that follow an orientation of the link.
-/
import Canon.Diagram.StateGraph
import Canon.Diagram.TuraevGenus.RibbonGraph
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Khovanov.LadybugPlanar
import Canon.Lemmas.LinkPoly.SmoothingComponents

/-!
# States that follow an orientation

The first examples of state surfaces in Futer, Kalfagianni and Purcell (page 2) are the Seifert
surfaces: their state follows an orientation of the link.  A surface made of discs and half-twisted
bands is orientable exactly when the discs can be coloured with two colours, their upper sides, so
that every band joins discs of different colours.  On the diagram codes of the library this
describes the states of the page: the state graph `Diagram.PD.stateGraph` has such a colouring
exactly when the state is the oriented one for some orientation.

## Main statements

* `Checks.StateGraph.orientedState_eq_iff`: the oriented state is the only one whose arcs respect
  the directions of the strands.
* `Checks.StateGraph.exists_orientedState_eq_iff`: the states that follow an orientation are those
  with a bipartite state graph.
-/

namespace Checks.StateGraph

open Diagram

variable (D : PD) (s : D.State)

/-- A state whose smoothing arcs run from ends where a strand arrives to ends where a strand leaves
is the oriented state. -/
theorem orientedState_eq {o : D.Orientation} (h : ∀ d, o.out (D.smooth s d) = !o.out d) :
    D.orientedState o = s := by
  funext c
  have h1 : o.out (D.smooth (fun _ => s c) (c, 0)) = !o.out (c, 0) := h (c, 0)
  by_contra hne
  have h2 := D.out_smooth_orientedState c o 0
  rw [Bool.eq_not_of_ne hne, LinkPoly.Descent.smooth_not, o.out_opp, h1] at h2
  simp at h2

/-- **The oriented resolution.** The oriented state is the only state whose smoothing arcs respect
the directions of the strands: each runs from an end where a strand arrives to an end where a strand
leaves. -/
theorem orientedState_eq_iff {o : D.Orientation} :
    D.orientedState o = s ↔ ∀ d, o.out (D.smooth s d) = !o.out d := by
  refine ⟨?_, orientedState_eq D s⟩
  rintro rfl d
  exact D.out_smooth_orientedState d.1 o d.2

/-- **States that follow an orientation.** A state is the oriented state of some orientation of the
link exactly when its circles can be coloured with two colours so that every crossing joins circles
of different colours. -/
theorem exists_orientedState_eq_iff :
    (∃ o, D.orientedState o = s) ↔
      ∃ f : D.Circle s → Bool, ∀ c u v, (D.stateGraph s).IsLink c u v → f u ≠ f v := by
  obtain ⟨χ, hχ⟩ : ∃ χ, D.IsCheckerboardColouring χ := D.isPlanar.exists_checkerboard
  have h2 := hχ.2
  have ho := hχ.apply_opp
  have hs := hχ.apply_smooth
  constructor
  · rintro ⟨o, rfl⟩
    have key : ∀ d d', StateCircles.circleSetoid D.edge (D.smooth (D.orientedState o)) d d' →
        (o.out d ^^ χ d) = (o.out d' ^^ χ d') := by
      intro d d' h
      induction h with
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · simp [o.out_edge, h2]
        · have hx := D.out_smooth_orientedState x.1 o x.2
          rw [hs, show o.out (D.smooth (D.orientedState o) x) = !o.out x from hx]
          simp
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'
    obtain ⟨f, hf⟩ : ∃ f : D.Circle (D.orientedState o) → Bool,
        ∀ d, f (D.dartCircle _ d) = (o.out d ^^ χ d) :=
      ⟨Sum.elim (fun r => o.out r.1 ^^ χ r.1) fun _ => true,
        fun d => (key d _ (D.circleSetoid_circleRoot _ d)).symm⟩
    have hne (c : D.Crossing) :
        f (D.dartCircle (D.orientedState o) (c, 0)) ≠ f (D.dartCircle _ (c, 2)) := by
      rw [hf, hf, show ((c, 2) : D.Dart) = D.opp (c, 0) by simp [PD.opp], o.out_opp, ho]
      simp
    refine ⟨f, fun c u v huv => ?_⟩
    rcases Sym2.eq_iff.1 (show s(u, v) = s(_, _) from huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne c
    · exact (hne c).symm
  · rintro ⟨f, hf⟩
    refine ⟨⟨fun d => f (D.dartCircle s d) ^^ χ d, fun d => ?_, fun d => ?_, fun _ => true⟩,
      orientedState_eq D s fun d => ?_⟩
    · simp only [D.dartCircle_edge, h2, Bool.xor_not]
    · have h : f (D.dartCircle s (D.opp d)) = !f (D.dartCircle s d) := by
        have h0 := Bool.eq_not_of_ne (hf d.1 _ _ rfl)
        change f (D.dartCircle s (d.1, d.2 + 2)) = !f (D.dartCircle s (d.1, d.2))
        rcases D.dartCircle_pair_zero s d.1 d.2 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e', h0]
        rw [Bool.not_not]
      simp only [ho, h, Bool.not_xor]
    · simp only [D.dartCircle_smooth, hs, Bool.xor_not]

end Checks.StateGraph
