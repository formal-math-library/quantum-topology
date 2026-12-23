import Canon.Lemmas.Jacobi.StrandResolution.Bijective

/-!
# Jacobi diagrams on strands without trivalent vertices

A chord diagram on strands is stored as a set of chords between numbered points.  Up to the names
of its legs, a Jacobi diagram on the same strands all of whose vertices lie on them belongs to
exactly one such set.

## Main results

* `Checks.StrandChordTangles.existsUnique_iso_chordTangle`
-/

noncomputable section

namespace Checks.StrandChordTangles

open StrandChord FiniteTypeFoundations Jacobi

variable {X : Type} [DecidableEq X]

/-- The end points of a chord diagram are counted from the bottom of each strand. -/
theorem map_height_legs (D : StrandChord.Diagram X) (x : X) :
    ((chordTangle D).legs x).map (fun a => (a.1 : X × ℕ).2) =
      List.range ((chordTangle D).legs x).length := by
  let key : {z // z ∈ Raw.points D.chords} → X × ℕ := fun z => z.1
  have hkey : Function.Injective key := Subtype.val_injective
  change (sortByHeight key x).map (fun a => (key a).2) = List.range (sortByHeight key x).length
  have hlt : ∀ h : ℕ, (∃ a ∈ sortByHeight key x, (key a).2 = h) ↔ (x, h) ∈ Raw.points D.chords := by
    intro h
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [← (mem_sortByHeight key).mp ha]
      exact a.2
    · exact fun h' => ⟨⟨(x, h), h'⟩, (mem_sortByHeight key).mpr rfl, rfl⟩
  have hr : (sortByHeight key x).map (fun a => (key a).2) =
      List.range (D.count x) := by
    refine eq_of_increasing (key := fun h : ℕ => (x, h)) ?_ List.pairwise_lt_range fun h => ?_
    · exact List.pairwise_map.mpr (pairwise_sortByHeight hkey x)
    · rw [List.mem_map, hlt, List.mem_range]
      exact D.mem_points_iff x h
  have hl := congrArg List.length hr
  rw [List.length_map, List.length_range] at hl
  rw [hr, hl]

/-- The chords of a diagram are chords of every diagram with an isomorphic Jacobi diagram. -/
theorem chords_subset {D E : StrandChord.Diagram X}
    (h : TangleDiagram.Iso (fun _ => SiteKind.interval) (chordTangle D) (chordTangle E)) :
    D.chords ⊆ E.chords := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  have hg : ∀ a : (chordTangle D).L, ((g a).1 : X × ℕ) = a.1 := by
    intro a
    have ha : a ∈ (chordTangle D).legs (a.1 : X × ℕ).1 := (mem_sortByHeight _).mpr rfl
    have hmap : (chordTangle E).legs (a.1 : X × ℕ).1 =
      ((chordTangle D).legs (a.1 : X × ℕ).1).map g := hlegs _
    have h₁ := map_height_legs E (a.1 : X × ℕ).1
    rw [hmap, List.map_map, List.length_map, ← map_height_legs D] at h₁
    refine Prod.ext ?_ (List.map_inj_left.mp h₁ a ha)
    have : g a ∈ (chordTangle E).legs (a.1 : X × ℕ).1 := hmap ▸ List.mem_map_of_mem ha
    exact (mem_sortByHeight _).mp this
  intro c hc
  induction c using Sym2.ind with
  | _ p q =>
    let a : {z // z ∈ Raw.points D.chords} := ⟨p, Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_left p q⟩⟩
    let b : {z // z ∈ Raw.points D.chords} := ⟨q, Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_right p q⟩⟩
    have hab : partner a = b := partner_eq D.isValid_chords hc
    have hpair : partner (g a) = g (partner a) :=
      Sum.inr_injective (TangleDiagram.Iso.pair_eq hgraph (Sum.inr a))
    have hmem := mk_partner_mem (g a)
    rw [hpair, hab, hg a, hg b] at hmem
    exact hmem

/-- **A Jacobi diagram on strands all of whose vertices lie on them is the diagram of exactly one
set of chords.** -/
theorem existsUnique_iso_chordTangle (E : TangleDiagram X) [IsEmpty E.V] :
    ∃! D : StrandChord.Diagram X,
      TangleDiagram.Iso (fun _ => SiteKind.interval) (chordTangle D) E := by
  obtain ⟨D, -, hD⟩ := StrandResolution.exists_chordTangle_iso E fun _ => SiteKind.interval
  refine ⟨D, hD, fun D' hD' => Diagram.ext_chords (subset_antisymm ?_ ?_)⟩
  · exact chords_subset (hD'.trans hD.symm)
  · exact chords_subset (hD.trans hD'.symm)

end Checks.StrandChordTangles

end
