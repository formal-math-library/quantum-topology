/-
Admissible diagrams placed at the sides of a knot are joined by admissible moves.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SameSideDiagrams
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedMove
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotBends
import Canon.Lemmas.FloerAnalysis.MOV.Assembly
import Canon.Lemmas.FloerAnalysis.Stab.Admissible

/-!
# Diagrams placed at the sides of a knot

A side is moved to the low side of a node that carries the knot, so two diagrams placed at one
side are placed at one node.  Sides joined by moves and by bends off the knot have joined
diagrams: bends exist, follow moves and have common bends, and a bend stabilises a diagram.

## Main results

* `FloerAnalysis.MOV.areJoined_of_isKnotPlaced`.
* `FloerAnalysis.MOV.areJoined_of_isKnotSide`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}

variable {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}

/-- Two admissible diagrams placed at one side of a knot are joined. -/
theorem areJoined_of_isKnotPlaced (hsame : HasJoinedSystems) (hK : Topology.IsEmbedding K)
    {U : Set M.carrier} (hU : IsKnotSide K U) {e : D.Surface → M.carrier}
    {e' : D'.Surface → M.carrier} (h : IsKnotPlaced D z K U e) (h' : IsKnotPlaced D' z' K U e')
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) : D.AreJoinedByAdmissibleMoves z D' z' := by
  obtain ⟨N, hc, hN⟩ := hU
  obtain ⟨e₁, h₁⟩ := h.move hK hN.symm
  obtain ⟨e₁', h₁'⟩ := h'.move hK hN.symm
  exact areJoined_of_isKnotPlaced_lowSide hsame N hc h₁ h₁' hD hD'

/-- Admissible diagrams with a set of further points. -/
abbrev AdmissibleDiagram : Type 1 :=
  {P : Σ E : PointedDiagram, Set E.Surface // P.1.IsAdmissible}

/-- Being joined by admissible moves is an equivalence of admissible diagrams. -/
theorem equivalence_areJoined :
    Equivalence fun P Q : AdmissibleDiagram =>
      P.1.1.AreJoinedByAdmissibleMoves P.1.2 Q.1.1 Q.1.2 :=
  ⟨fun P => areJoined_refl P.2, areJoined_symm, areJoined_trans⟩

/-- Admissible diagrams placed at two sides joined by moves and bends are joined, given joined
systems on nodes, that bends of sides are sides, that a bend stabilises every placed diagram and
that every bend has an admissible diagram. -/
theorem areJoined_of_isKnotSide (hsame : HasJoinedSystems) (hK : Topology.IsEmbedding K)
    (hbend : ∀ {U V : Set M.carrier}, IsKnotSide K U → IsBendOff (range K) U V → IsKnotSide K V)
    (hstab : ∀ {U V : Set M.carrier}, IsKnotSide K U → IsBendOff (range K) U V →
      ∀ (P : PointedDiagram) (y : Set P.Surface) (e : P.Surface → M.carrier),
        IsKnotPlaced P y K U e →
        ∃ (Q : PointedDiagram) (y' : Set Q.Surface) (e' : Q.Surface → M.carrier),
          IsKnotPlaced Q y' K V e' ∧ P.IsStabilisation y Q y')
    (hexists : ∀ {U V : Set M.carrier}, IsKnotSide K U → IsBendOff (range K) U V →
      ∃ (Q : PointedDiagram) (y : Set Q.Surface) (e : Q.Surface → M.carrier),
        IsKnotPlaced Q y K V e ∧ Q.IsAdmissible)
    {U U' : {U : Set M.carrier // IsKnotSide K U}}
    (hrel : Relation.EqvGen (fun A B : {U : Set M.carrier // IsKnotSide K U} =>
      IsFlowMovableKeeping (range K) A.1 B.1 ∨ IsBendOff (range K) A.1 B.1) U U')
    {e : D.Surface → M.carrier} {e' : D'.Surface → M.carrier} (h : IsKnotPlaced D z K U.1 e)
    (h' : IsKnotPlaced D' z' K U'.1 e') (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) :
    D.AreJoinedByAdmissibleMoves z D' z' := by
  let P : {U : Set M.carrier // IsKnotSide K U} → AdmissibleDiagram → Prop :=
    fun A Q => ∃ f, IsKnotPlaced Q.1.1 Q.1.2 K A.1 f
  refine rel_of_eqvGen (P := P) equivalence_areJoined ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrel
    ⟨⟨D, z⟩, hD⟩ ⟨⟨D', z'⟩, hD'⟩ ⟨e, h⟩ ⟨e', h'⟩
  · rintro A Q R ⟨f, hf⟩ ⟨g, hg⟩
    exact areJoined_of_isKnotPlaced hsame hK A.2 hf hg Q.2 R.2
  · rintro A B Q hm ⟨f, hf⟩
    exact hf.move hK hm
  · rintro A B hb ⟨Q, f, hf⟩
    obtain ⟨R, y, g, hg, hs⟩ := hstab A.2 hb Q.1.1 Q.1.2 f hf
    have hR : R.IsAdmissible := hs.isAdmissible Q.2
    exact ⟨Q, ⟨⟨R, y⟩, hR⟩, ⟨f, hf⟩, ⟨g, hg⟩,
      areJoined_of_isMove Q.2 hR (.inr (.inr (.inr (.inl hs))))⟩
  · intro A
    obtain ⟨V, hV⟩ := A.2.exists_bendOff hK.continuous
    exact ⟨⟨V, hbend A.2 hV⟩, hV⟩
  · intro A B hb
    obtain ⟨Q, y, f, hf, hQ⟩ := hexists A.2 hb
    exact ⟨⟨⟨Q, y⟩, hQ⟩, f, hf⟩
  · intro A B A' hb hm
    obtain ⟨V, hV, hV'⟩ := hb.follow hm
    exact ⟨⟨V, hbend A'.2 hV⟩, hV, hV'⟩
  · intro A B₁ B₂ hb₁ hb₂
    obtain ⟨V, W, hV, hW₁, hW⟩ := A.2.exists_common hK.continuous hb₁ hb₂
    exact ⟨⟨V, B₂.2.of_isFlowMovableKeeping hV⟩, ⟨W, hbend B₁.2 hW₁⟩, hV, hW₁, hW⟩

end FloerAnalysis.MOV

end
