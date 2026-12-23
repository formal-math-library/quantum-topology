/-
The curl and the strand in their smoothings, with the surfaces of a first move between them.
-/
import Canon.BarNatan.ReidemeisterEntry
import Canon.Bridge.Proofs.BarNatan.ProductPiece

/-!
# The smoothings of a curl

The smoothing `b` of the curl `kink b` is the strand with one circle, which passes through the
darts `1` and `2`.  The surfaces of a first move between it and the strand are a curtain with a
disk or a punctured torus on the circle, and the curtain joined to the circle.

## Main results

* `BarNatan.TangleDiagram.mk_kink_loop`: the circle passes through the dart `1`;
* `BarNatan.kinkDisks_rel`, `BarNatan.kinkDisks_degree`, `BarNatan.kinkTube_degree` and their
  analogues upside down.
-/

namespace BarNatan

open ArcDiagram

namespace TangleDiagram

theorem card_kink_loop (b : Bool) : Fintype.card ((kink b).smoothing ![b]).Loop = 1 := by
  revert b; decide +kernel

theorem eq_of_kink_loop {b : Bool} (l l' : ((kink b).smoothing ![b]).Loop) : l = l' :=
  Fintype.card_le_one_iff.1 (card_kink_loop b).le l l'

theorem isEmpty_strand_loop (t : strand.State) : IsEmpty (strand.smoothing t).Loop := by
  obtain rfl : t = ![] := Subsingleton.elim (α := Fin 0 → Bool) _ _
  exact ⟨fun l => by revert l; decide +kernel⟩

theorem smoothing_kink_pair (b : Bool) (q : Fin 2) : ((kink b).smoothing ![b]).pair q = 1 - q := by
  revert q b; decide +kernel

theorem pair_strand (q : Fin 2) : strand.arcs.pair (Sum.inl q) = Sum.inl (1 - q) := by
  revert q; decide +kernel

/-- A dart of the curl is the dart `1`, or is next to it or to an end. -/
theorem kink_dart_cases (b : Bool) (p : Fin 4) :
    p = 1 ∨
      substArc (kink b).arcs
          (fun c => (crossingSmoothing ((kink b).oddOver c) (![b] c)).toArcDiagram)
          (Sum.inl (Sum.inr ⟨(0 : Fin 1), p⟩)) = Sum.inl (Sum.inr ⟨(0 : Fin 1), 1⟩) ∨
      ∃ q : Fin 2,
        substArc (kink b).arcs
          (fun c => (crossingSmoothing ((kink b).oddOver c) (![b] c)).toArcDiagram)
          (Sum.inl (Sum.inr ⟨(0 : Fin 1), p⟩)) = Sum.inl (Sum.inl q) := by
  revert p b; decide +kernel

/-- The circle of the curl passes through the dart `1`. -/
theorem mk_kink_loop {b : Bool} {s : (kink b).State} (hs : s = ![b])
    (l : ((kink b).smoothing s).Loop) :
    ∃ δ, l = Sum.inr (Sum.inr δ) ∧ Quotient.mk _ (Sum.inl (Sum.inr ⟨(0 : Fin 1), 1⟩)) = δ.1 := by
  subst hs
  rcases (kink b).loop_cases ![b] l with ⟨j, -⟩ | ⟨δ, rfl, c, p, hδ⟩
  · exact j.elim0
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
  refine ⟨δ, rfl, ?_⟩
  rcases kink_dart_cases b p with rfl | h | ⟨q, h⟩
  · exact hδ
  · exact (Quotient.sound
      ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl h.symm)))).symm.trans hδ
  · exact absurd rfl (δ.2 (Sum.inl (Sum.inl q)) ((Quotient.sound
      ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl h.symm)))).symm.trans hδ))

end TangleDiagram

open TangleDiagram (kink strand)

variable {b : Bool} {s : (kink b).State} (hs : s = ![b]) (t : strand.State)
include hs

/-- Ports on one component of curtains and disks are equal or both ends of the curtain. -/
theorem kinkDisks_rel (g : ℕ) {x y : Port (strand.smoothing t) ((kink b).smoothing s)}
    (h : (Cobordism.disksOfGenus _ _ g).rel.r x y) : x = y ∨ ∃ q q', x = .inl q ∧ y = .inl q' := by
  rcases x with q | l <;> rcases y with q' | l'
  · exact .inr ⟨q, q', rfl, rfl⟩
  · exact absurd h (by intro h; cases h)
  · exact absurd h (by intro h; cases h)
  · rcases l with l | l
    · exact ((TangleDiagram.isEmpty_strand_loop t).false l).elim
    rcases l' with l' | l'
    · exact ((TangleDiagram.isEmpty_strand_loop t).false l').elim
    subst hs
    exact .inl (by rw [TangleDiagram.eq_of_kink_loop l l'])

/-- The same upside down. -/
theorem kinkDisks_rel' (g : ℕ) {x y : Port ((kink b).smoothing s) (strand.smoothing t)}
    (h : (Cobordism.disksOfGenus _ _ g).rel.r x y) : x = y ∨ ∃ q q', x = .inl q ∧ y = .inl q' := by
  rcases x with q | l <;> rcases y with q' | l'
  · exact .inr ⟨q, q', rfl, rfl⟩
  · exact absurd h (by intro h; cases h)
  · exact absurd h (by intro h; cases h)
  · rcases l with l | l
    swap
    · exact ((TangleDiagram.isEmpty_strand_loop t).false l).elim
    rcases l' with l' | l'
    swap
    · exact ((TangleDiagram.isEmpty_strand_loop t).false l').elim
    subst hs
    exact .inl (by rw [TangleDiagram.eq_of_kink_loop l l'])

theorem kinkDisks_degree :
    (Cobordism.disks (strand.smoothing t) ((kink b).smoothing s)).degree = 1 ∧
      (Cobordism.disks ((kink b).smoothing s) (strand.smoothing t)).degree = 1 ∧
      (Cobordism.disksOfGenus (strand.smoothing t) ((kink b).smoothing s) 1).degree = -1 ∧
      (Cobordism.disksOfGenus ((kink b).smoothing s) (strand.smoothing t) 1).degree = -1 := by
  subst hs
  obtain rfl : t = ![] := Subsingleton.elim (α := Fin 0 → Bool) _ _
  have h : ∀ b, (Cobordism.disks strandSmoothing (kinkLoop b)).degree = 1 ∧
      (Cobordism.disks (kinkLoop b) strandSmoothing).degree = 1 ∧
      (Cobordism.disksOfGenus strandSmoothing (kinkLoop b) 1).degree = -1 ∧
      (Cobordism.disksOfGenus (kinkLoop b) strandSmoothing 1).degree = -1 := by decide +kernel
  exact h b

theorem kinkTube_degree :
    (Cobordism.ofLabel (O := strand.smoothing t) (O' := (kink b).smoothing s)
        (fun _ => ()) (fun _ => rfl) (fun _ => rfl)).degree = -1 ∧
      (Cobordism.ofLabel (O := (kink b).smoothing s) (O' := strand.smoothing t)
        (fun _ => ()) (fun _ => rfl) (fun _ => rfl)).degree = -1 := by
  subst hs
  obtain rfl : t = ![] := Subsingleton.elim (α := Fin 0 → Bool) _ _
  have h : ∀ b, (Cobordism.ofLabel (O := strandSmoothing) (O' := kinkLoop b)
        (fun _ => ()) (fun _ => rfl) (fun _ => rfl)).degree = -1 ∧
      (Cobordism.ofLabel (O := kinkLoop b) (O' := strandSmoothing)
        (fun _ => ()) (fun _ => rfl) (fun _ => rfl)).degree = -1 := by decide +kernel
  exact h b

end BarNatan
