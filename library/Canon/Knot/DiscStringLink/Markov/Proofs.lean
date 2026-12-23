/-
The Habegger–Lin Markov-type theorem: proof.
-/
import Canon.Knot.DiscStringLink.Markov.Statements
import Canon.Lemmas.LinkHomotopy.Markov.Invariance
import Canon.Lemmas.LinkHomotopy.Markov.Systems

/-!
# The Markov-type theorem for link homotopy, proved

* `DiscStringLink.habeggerLin_markov_proved`: closures are link-homotopic exactly when
  conjugations and partial conjugations relate the string links.
-/

open unitInterval

namespace DiscStringLink

open LinkHomotopy

/-- **Habegger–Lin Markov-type theorem for link homotopy.**  Let `p` be `n + 1` points of the open
disc and `α i` an escape arc of each.  Then `H(n + 1)` is a group, every class factors uniquely
along every arc, and the closures of two string links are link-homotopic exactly when finitely
many moves lead from the class of one to that of the other.

Route: the group structure is `LinkHomotopy.isUnit_homotopyClass`.  The split exact sequence of
deleting a string is `LinkHomotopy.exists_insertionHom`, with kernel represented by strings beside
straight ones, `LinkHomotopy.exists_isStraight_mk_eq_of_sublinkHom_eq_one`; it gives
`LinkHomotopy.existsUnique_factor`.  Classes of string links are classes of configurations of
paths, `LinkHomotopy.classEquiv`; each is that of a based system,
`LinkHomotopy.Star.exists_baseConfig`.  A link homotopy of closures descends to a small cylinder,
`LinkHomotopy.Star.linkHomotopic_small_of_toSphere`, and becomes a chain of based systems there;
changing one edge is a conjugation, a partial conjugation and a conjugation,
`LinkHomotopy.Star.moves_update`, whence `LinkHomotopy.Star.moves_of_linkHomotopic`.  Conversely
the closure is kept by conjugation, `LinkHomotopy.linkHomotopic_closure_conj`, and by partial
conjugation, `LinkHomotopy.linkHomotopic_closure_partialConj`, which forgets the conjugation of
one loop beside fixed strands.
Departure: Habegger and Lin get the moves from their classification of links, the orbits of an
action of the group of string links with twice as many strands and its stabiliser of the trivial
link; here they are got directly from link homotopies and that action is not used.  Strings are
paths in the cylinder, not smooth curves, up to the identification above. -/
theorem habeggerLin_markov_proved {n : ℕ} (p : Fin (n + 1) ↪ openDisc)
    (α : Fin (n + 1) → C(I, ℂ)) (hα : ∀ i, IsEscapeArc p i (α i)) :
    (∀ x : HomotopyClass p, IsUnit x) ∧
    (∀ (i : Fin (n + 1)) (x : HomotopyClass p), ∃! k : HomotopyClass p,
      HomotopyClass.sublinkHom i.succAboveEmb k = 1 ∧ ∃ u, x = k * u ∧
        HomotopyClass.IsStraightInsertion i (α i)
          (HomotopyClass.sublinkHom i.succAboveEmb x) u) ∧
    ∀ γ γ' : DiscStringLink p, Knot.LinkHomotopic γ.closure γ'.closure ↔
      Relation.ReflTransGen (HomotopyClass.IsMove α) (.mk γ) (.mk γ') := by
  refine ⟨isUnit_homotopyClass, fun i x => existsUnique_factor (hα i) x, fun γ γ' => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · have h' : Moves α (classEquiv p (.mk γ)) (classEquiv p (.mk γ')) :=
      Star.moves_of_linkHomotopic hα (c := Config.ofDisc γ) (c' := Config.ofDisc γ')
        (by rwa [Config.closure_ofDisc, Config.closure_ofDisc])
    simpa [Moves] using h'
  · generalize hy : HomotopyClass.mk γ' = y at h
    induction h generalizing γ' with
    | refl =>
      rw [← Config.closure_ofDisc, ← Config.closure_ofDisc]
      exact Config.linkHomotopic_closure
        (Config.homotopic_ofDisc_iff.2 (HomotopyClass.mk_eq_mk_iff.1 hy.symm))
    | @tail z y _ hmove ih =>
      subst hy
      obtain ⟨δ, rfl⟩ := z.exists_mk_eq
      exact (ih δ rfl).trans (linkHomotopic_closure_of_isMove hα hmove)

end DiscStringLink
