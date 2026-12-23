/-
The codes of sublinks, read off a marking.
-/
import Canon.Lemmas.Diagram.ErasePlanar
import Canon.Lemmas.Diagram.Layout.Course
import Canon.Lemmas.Diagram.PresentsCurls
import Canon.Lemmas.Diagram.SublinkCode

/-!
# Markings of sublinks

Let a code be marked on a plane diagram, and let a second code have the crossings at which only
some of the components meet.  If the places of its darts form a course, they mark the diagram of
these components.

## Main results

* `Checks.CodeMoves.isMarking_subdiagram`: the marking of the sublink.
-/

open Set Diagram Diagram.PD

noncomputable section

namespace Checks.CodeMoves

variable {j k : ℕ} {Z X : PD} {o : Z.Orientation} {o' : X.Orientation} {D : PlaneDiagram k}
  {comp : Z.Dart → Fin k} {par : Z.Dart → ℝ} {f : Fin j ↪ Fin k} {g : X.Dart → Z.Dart}
  {comp' : X.Dart → Fin j}

/-- The crossings of the diagram of a sublink are those at which only its components meet. -/
theorem subdiagram_mem_crossings_iff (hm : Z.IsMarking o D comp par)
    (hrot : ∀ d, g (X.rot d) = Z.rot (g d)) (hcomp : ∀ d, f (comp' d) = comp (g d))
    (hall : ∀ c, (∀ i, comp (c, i) ∈ range f) → ∃ d, (g d).1 = c) (i : Fin j) (t : ℝ) :
    (D.subdiagram f) i t ∈ (D.subdiagram f).crossings ↔
      ∃ d, SameParam (comp' d) i (par (g d)) t := by
  constructor
  · intro ht
    obtain ⟨e, he, -⟩ := hm.exists_dart (D.crossings_subdiagram_subset f ht) true
    obtain ⟨x, y, s, s', h1, h2, hne⟩ := ht
    have hne' := mt (sameParam_embedding_iff f).1 hne
    have hp : D (comp e) (par e) = D (f i) t := D.apply_eq_of_sameParam he
    have hxy : D (f x) s = D (f y) s' := Eq.trans (b := D (f i) t) h1 h2.symm
    obtain ⟨d, hd⟩ := hall e.1 fun m => by
      have h3 : D (comp (e.1, m)) (par (e.1, m)) = D (f x) s :=
        (hm.apply_eq_of_fst_eq (d := (e.1, m)) (e := e) rfl).trans (hp.trans h1.symm)
      rcases D.sameParam_or_sameParam hxy h3 hne' with h4 | h4
      · exact ⟨x, h4.1.symm⟩
      · exact ⟨y, h4.1.symm⟩
    have hg : ∃ d', g d' = e := by
      rcases Z.eq_or_rot_of_fst_eq hd.symm with h3 | h3 | h3 | h3
      · exact ⟨d, h3.symm⟩
      · exact ⟨X.rot d, by rw [hrot, h3]⟩
      · exact ⟨X.rot (X.rot d), by rw [hrot, hrot, h3]⟩
      · exact ⟨X.rot (X.rot (X.rot d)), by rw [hrot, hrot, hrot, h3]⟩
    obtain ⟨d', rfl⟩ := hg
    refine ⟨d', (sameParam_embedding_iff f).1 ?_⟩
    rw [hcomp]
    exact he
  · rintro ⟨d, hd⟩
    rw [(D.subdiagram f).apply_eq_of_sameParam hd.symm]
    refine ⟨comp' d, comp' (X.rot d), par (g d), par (g (X.rot d)), rfl, ?_, fun hs => ?_⟩
    · show D (f (comp' (X.rot d))) _ = D (f (comp' d)) _
      rw [hcomp, hcomp, hrot]
      exact hm.apply_eq_of_fst_eq rfl
    · refine hm.not_sameParam_rot (g d) ?_
      rw [← hrot, ← hcomp, ← hcomp]
      exact (sameParam_embedding_iff f).2 hs

/-- **The marking of a sublink.**  The places of the darts of `X` mark the diagram of the
components `f`, if they form a course and `X` has the crossings at which only these components
meet. -/
theorem isMarking_subdiagram (hm : Z.IsMarking o D comp par) (hg : Function.Injective g)
    (hrot : ∀ d, g (X.rot d) = Z.rot (g d)) (hover : ∀ d, Z.isOver (g d) = X.isOver d)
    (hout : ∀ d, o.out (g d) = o'.out d) (hcomp : ∀ d, f (comp' d) = comp (g d))
    (hcourse : IsCourse o' comp' fun d => par (g d))
    (hall : ∀ c, (∀ i, comp (c, i) ∈ range f) → ∃ d, (g d).1 = c)
    (hloops : X.loops = Nat.card {i : Fin j // ∀ d, comp' d ≠ i}) :
    X.IsMarking o' (D.subdiagram f) comp' fun d => par (g d) := by
  have hcr := subdiagram_mem_crossings_iff hm hrot hcomp hall
  have hsub : ∀ d t, (D.subdiagram f) (comp' d) t = D (comp (g d)) t := fun d t => by
    show D (f (comp' d)) t = _
    rw [hcomp]
  have hmeet : ∀ d, (D.subdiagram f) (comp' d) (par (g d)) =
      (D.subdiagram f) (comp' (X.rot d)) (par (g (X.rot d))) := fun d => by
    rw [hsub, hsub, hrot]
    exact hm.apply_eq_of_fst_eq rfl
  have hne : ∀ d, ¬ SameParam (comp' d) (comp' (X.rot d)) (par (g d)) (par (g (X.rot d))) :=
    fun d hs => by
    refine hm.not_sameParam_rot (g d) ?_
    rw [← hrot, ← hcomp, ← hcomp]
    exact (sameParam_embedding_iff f).2 hs
  refine ⟨hcourse.opp, fun c => ⟨hmeet (c, 0), hne (c, 0)⟩, fun c => ?_, fun c => ?_,
    ⟨fun c _ => (hcr _ _).2 ⟨(c, 0), rfl, 0, by simp⟩, fun c _ c' _ hcc => ?_, ?_⟩, fun d hd => ?_,
    ?_⟩
  · show X.isOver (c, 1) = true ↔ D.IsOver (f (comp' (c, 1))) _ ∧ _
    rw [← hover, hm.isOver_iff, hcomp]
    refine ⟨fun h => ⟨h, comp' (c, 0), par (g (c, 0)), ?_, fun hs => hne (c, 0) hs.symm⟩,
      fun h => h.1⟩
    have := (hmeet (c, 0)).symm
    rw [hsub] at this
    exact this
  · rw [← hout, ← hout]
    have h1 := hm.out_eq_rot_iff (g (c, 0))
    rw [← hrot] at h1
    have hd : ∀ d, deriv ((D.subdiagram f) (comp' d)) = deriv (D (comp (g d))) := fun d => by
      show deriv (D (f (comp' d))) = _
      rw [hcomp]
    rw [hd, hd]
    exact h1
  · simp only [hsub] at hcc
    have h1 := hm.fst_eq_of_apply_eq hcc
    rcases Z.eq_or_rot_of_fst_eq h1 with h2 | h2 | h2 | h2
    · exact congrArg (fun d : X.Dart => d.1) (hg h2)
    all_goals
      simp only [← hrot] at h2
      exact congrArg (fun d : X.Dart => d.1) (hg h2)
  · rintro p ⟨i, i', s, s', h1, h2, hs⟩
    obtain ⟨d, hd⟩ := (hcr i s).1 ⟨i, i', s, s', rfl, h2.trans h1.symm, hs⟩
    refine ⟨d.1, mem_univ _, ?_⟩
    show (D.subdiagram f) (comp' (d.1, 0)) (par (g (d.1, 0))) = p
    rw [← h1, (D.subdiagram f).apply_eq_of_sameParam hd.symm, hsub, hsub]
    refine hm.apply_eq_of_fst_eq ?_
    have h3 : ∀ d, (g (X.rot d)).1 = (g d).1 := fun d => by rw [hrot]; rfl
    rcases X.eq_or_rot_of_fst_eq (show d.1 = ((d.1, 0) : X.Dart).1 from rfl) with
      h4 | h4 | h4 | h4 <;> rw [h4] <;> simp only [h3] <;> rfl
  · obtain ⟨δ, hδ, hs, hfree⟩ := hcourse.step d hd
    exact ⟨δ, hδ, hs, fun θ hθ hc => by
      obtain ⟨e, he⟩ := (hcr _ _).1 hc
      exact hfree θ hθ e he⟩
  · rw [hloops]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ⟨fun h t ht => ?_, fun h d hd => ?_⟩)
    · obtain ⟨d, hd⟩ := (hcr _ _).1 ht
      exact h d hd.1
    · exact h (par (g d)) ((hcr _ _).2 ⟨d, hd, 0, by simp⟩)

end Checks.CodeMoves
