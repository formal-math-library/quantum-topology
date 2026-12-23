import Canon.Grid.Moves.Statements
import Canon.Braid.Markov.Proofs
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Grid.ClosedBraid
import Canon.Lemmas.Grid.JumpMatrix
import Canon.Lemmas.Grid.MarkovMoves
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TameLinkSmooth

/-!
# Grid presentations and grid moves: proofs

The statements are `Grid.Diagram.exists_diagram_presents`: every tame oriented link in the
3-sphere with at least one component is presented by a planar grid diagram, and
`Grid.Diagram.reflTransGen_move_of_presents`, Cromwell's theorem: two planar grid diagrams that
present isotopic oriented links are joined by a finite sequence of grid moves.
-/

open scoped Manifold ContDiff

namespace Grid

namespace Diagram

/-- Every tame oriented link in the 3-sphere with at least one component has a grid presentation
(`Grid.Diagram.exists_diagram_presents`).

Route: a tame link is ambient isotopic, orientations included, to a smooth link `K`
(`Knot.IsTameLink.exists_link_orientedLinkAmbientIsotopic`): the corners of the polygonal link are
rounded by an ambient isotopy, one component after the other
(`Knot.IsPolygonalLink.exists_link_ambientIsotopic`), and the components of the smooth link are run
in the directions of the given curves (`Knot.exists_reorient_orientedLinkAmbientIsotopic`). The
smooth link `K` has a grid presentation by the smooth case `Grid.Diagram.exists_presents_of_smooth`,
which goes through closed braids: Alexander's theorem (`Knot.Link.exists_isotopic_braided`), a word
of generators followed by inverses of generators (`Braid.exists_positive_negative_word`), a loop of
configurations in grid position that reads it (`Braid.exists_isGridLoop_readsOn`), and the link in
grid position that it gives (`Braid.IsGridLoop.exists_isGridLink_isotopic`). Departure: the source
calls the statement easy and gives no proof; it mentions the arc presentations of Brunn, the square
bridge positions of Lyon and Legendrian realisations, none of which is used. The usual argument
approximates a diagram of the link by horizontal and vertical segments and turns the crossings at
which the horizontal segment is the overpass. Here the rectilinear picture is built from a braid
word, so that no statement about diagrams of links in general position is used. -/
theorem exists_diagram_presents_proved {l : ℕ} (hl : 1 ≤ l)
    (L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hL : Knot.IsTameLink L) :
    ∃ (n : ℕ) (G : Diagram n)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l),
      1 ≤ n ∧ G.Presents K ∧ Knot.OrientedLinkAmbientIsotopic K.toFun L := by
  obtain ⟨K, hK⟩ := hL.exists_link_orientedLinkAmbientIsotopic
  obtain ⟨n, G, hn, hG⟩ := exists_presents_of_smooth hl K
  exact ⟨n, G, K, hn, hG, hK⟩

/-- Cromwell's theorem: two planar grid diagrams that present isotopic oriented links are joined
by a finite sequence of grid moves (`Grid.Diagram.reflTransGen_move_of_presents`).

Route: through Markov's theorem. A link in grid position for a diagram is isotopic to a closed
braid of the braid word of the diagram (`Grid.Diagram.exists_isClosedBraid_isotopic`): the
diagram is bent onto a cylinder about an axis parallel to its columns, every row is run towards
the right, around the back of the cylinder if its `X` lies on the left of its `O`, and in every
column the strand in the row of the `X` jumps to the row of the `O` over the strands between.
The two links of `ℝ³` are equivalent because their images in the sphere are
(`Knot.Link.equivalent_toSphere_iff`), so the two braids are Markov equivalent
(`Braid.equivalent_closures_iff_markovEquiv_proved`), and two diagrams whose braids are Markov
equivalent are joined by grid moves (`Grid.Diagram.moveEquiv_of_markovEquiv`). This is the case
of a single label of the same statement for diagrams whose columns are labelled by the
components (`Grid.Diagram.lMoveEquiv_of_lMarkovEquiv`), which is proved as follows. A diagram
is recorded by the list of its columns, each with the heights of its `X` and of its `O`, the
heights being coloured by the labels, and the braid by the list of the jumps. Two lists with the
same jumps and the same colours differ by commutations of rows
(`Grid.Events.moveEquiv_of_jw_eq`); a jump without crossing may be inserted anywhere and a jump
over several strands split, by stabilizations and commutations, so that two lists with the same
number of strands, the same braid word and the same colours of the strands are joined
(`Grid.Events.moveEquiv_of_word_eq`); a crossing followed by its inverse, the commutation of
distant crossings, the braid relation, the rotation of the word and the Markov stabilisation are
each made on one list (`Grid.Events.moveEquiv_of_lMarkovEquiv`). Two diagrams of grid number
`0` are equal. Departure: Cromwell and Dynnikov compare rectangular diagrams through Reidemeister
moves; here the comparison goes through closed braids, so that Markov's theorem carries the
topology and no statement about diagrams of links in general position is used. -/
theorem reflTransGen_move_of_presents_proved {l n n' : ℕ}
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (G : Diagram n) (G' : Diagram n') (hG : G.Presents K) (hG' : G'.Presents K')
    (hK : K.Equivalent K') :
    Relation.ReflTransGen (fun D D' : (k : ℕ) × Diagram k => Move D.2 D'.2) ⟨n, G⟩ ⟨n', G'⟩ :=
  by
  -- a diagram has no component exactly if its grid number is `0`
  have hzero : ∀ {m : ℕ} (D : Diagram m), Fintype.card D.Component = 0 ↔ m = 0 := by
    intro m D
    constructor
    · intro h
      by_contra hm
      exact (Fintype.card_eq_zero_iff.1 h).elim (D.comp ⟨0, Nat.pos_of_ne_zero hm⟩)
    · rintro rfl
      exact Fintype.card_eq_zero_iff.2 ⟨fun c => (D.comp_surjective c).choose.elim0⟩
  -- the two diagrams have the same number of components, so both are empty or none is
  have hc := hG.card_eq
  have hc' := hG'.card_eq
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hl : l = 0 := by rw [← hc]; exact (hzero G).2 hn
    have hn' : n' = 0 := (hzero G').1 (hc'.trans hl)
    subst hn hn'
    have : G = G' := Diagram.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [this]
  have hn' : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h0 | h0
    · have hl : l = 0 := by rw [← hc']; exact (hzero G').2 h0
      exact absurd ((hzero G).1 (hc.trans hl)) hn.ne'
    · exact h0
  -- the two links of `ℝ³` in grid position are equivalent
  obtain ⟨start, L, hL, hiso⟩ := hG
  obtain ⟨start', L', hL', hiso'⟩ := hG'
  have hequiv : L.Equivalent L' :=
    Knot.Link.equivalent_toSphere_iff.1
      (hiso.equivalent.trans (hK.trans hiso'.symm.equivalent))
  -- each of them is a closure of the braid of its diagram
  obtain ⟨C, hC, hLC⟩ := G.exists_isClosedBraid_isotopic L start hL
  obtain ⟨C', hC', hLC'⟩ := G'.exists_isClosedBraid_isotopic L' start' hL'
  have hcl : Braid.IsClosure (Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord)) L :=
    ⟨G.braidWord, C, rfl, hC, hLC.symm⟩
  have hcl' : Braid.IsClosure (Braid.BraidGroup.mk _ (FreeGroup.mk G'.braidWord)) L' :=
    ⟨G'.braidWord, C', rfl, hC', hLC'.symm⟩
  -- Markov's theorem, and the grid moves that realise a Markov equivalence
  exact G.moveEquiv_of_markovEquiv G'
    ((Braid.equivalent_closures_iff_markovEquiv_proved (G.braidStrands_pos hn)
      (G'.braidStrands_pos hn') _ _ L L' hcl hcl').1 ⟨rfl, hequiv⟩)

end Diagram

end Grid
