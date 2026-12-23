/-
The cohomology of a closed marked graph lies in one parity, for every graph and every `n`.
-/
import Canon.Lemmas.Checks.KhovanovRozansky.ArcContraction
import Canon.Lemmas.Checks.KhovanovRozansky.GraphDiagram
import Canon.Lemmas.Checks.KhovanovRozansky.LinkParity
import Canon.Lemmas.Checks.KhovanovRozansky.VertexCohomology
import Canon.Lemmas.MatrixFactorization.SplittingSingle

/-!
# The single parity of the cohomology of a closed graph

For every closed marked graph `Γ` and every `n` the factorization `C(Γ)` has cohomology in the
parity `p(Γ)` only.

The proof is by induction on the number of wide edges.  Arcs can be removed, so let `Γ` have none.
Put a crossing in place of every wide edge.  In the cube of resolutions of the link diagram so
obtained `Γ` sits at one vertex, and the graphs at the other vertices have fewer wide edges and
the same parity.  So in the other parity all other summands of the complex of the diagram vanish,
and its homology is the cohomology of `Γ`.  But the complex of a link diagram has no homology in
that parity.
-/

open Diagram KhovanovRozansky MatrixFactorization

namespace Checks.KhovanovRozansky

variable {M : Type}

/-- The graph at the vertex of the cube of resolutions at which every crossing of the diagram of a
closed graph without arcs is replaced by a wide edge is the given graph. -/
theorem sameCohomology_vertexClosedGraph {Γ : ClosedGraph M} (h : Γ.arcs = []) :
    SameCohomology Γ (vertexClosedGraph (diagram h) (orientation h) fun c =>
      complex.isPositive (TangleB.PD.ofLinkCode (diagram h))
        (linkOrientation (diagram h) (orientation h)) c) := by
  obtain ⟨φ, hφ⟩ := exists_equiv_vertexMarks h
  have hW : (fun c => complex.isPositive (TangleB.PD.ofLinkCode (diagram h))
        (linkOrientation (diagram h) (orientation h)) c ==
      complex.isPositive (TangleB.PD.ofLinkCode (diagram h))
        (linkOrientation (diagram h) (orientation h)) c) = fun _ => true :=
    funext fun _ => beq_self_eq_true _
  refine sameCohomology_of_equiv φ ?_ ?_ rfl
  · show (vertexWide _ _).Perm _
    rw [hW, vertexWide, List.filter_true]
    refine List.Perm.of_eq ?_
    conv_rhs => rw [← List.map_get_finRange Γ.wide, List.map_map]
    exact List.map_congr_left fun c _ => hφ c
  · show (vertexArcs _ _).Perm _
    rw [hW, h, vertexArcs]
    simp

/-- **The single parity.**  For every closed marked graph `Γ` and every `n` the factorization
`C(Γ)` has no cohomology in the parity other than `p(Γ)`. -/
theorem subsingleton_cohomology_factorization (Γ : ClosedGraph M) (n : ℕ) {ε : ZMod 2}
    (hε : ε ≠ (Γ.parity : ZMod 2)) (j : ℤ) :
    Subsingleton ((Γ.factorization n).cohomology ε j) := by
  induction h : Γ.wide.length using Nat.strong_induction_on generalizing M j with
  | _ N ih =>
    obtain ⟨M', Γ', hΓ, hw, ha⟩ := exists_sameCohomology_arcs_eq_nil Γ
    set D := diagram ha
    set o := orientation ha
    set t₀ : Fin D.numCrossings → Bool := fun c =>
      complex.isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c with ht₀
    have hΓ₀ : SameCohomology Γ (vertexClosedGraph D o t₀) :=
      hΓ.trans (sameCohomology_vertexClosedGraph ha)
    rw [hΓ₀.1, parity_vertexClosedGraph] at hε
    obtain ⟨S, -, hS⟩ := exists_splitting_vertexClosedGraph n D o
    have hsub : ∀ t, t ≠ t₀ →
        Subsingleton ((linkSplitting n D o ε (j + vertexShift n D o t₀) S).obj t) := by
      intro t ht
      obtain ⟨e⟩ := hS ε (j + vertexShift n D o t₀) t
      have := ih (vertexClosedGraph D o t).wide.length ?_ (vertexClosedGraph D o t)
        (by rwa [parity_vertexClosedGraph]) (j + vertexShift n D o t₀ - vertexShift n D o t) rfl
      · exact e.toEquiv.subsingleton
      · obtain ⟨c, hc⟩ := Function.ne_iff.1 ht
        refine lt_of_lt_of_eq ?_ ((List.length_finRange (n := D.numCrossings)).trans (hw.trans h))
        refine lt_of_eq_of_lt (List.length_map _)
          (List.length_filter_lt_length_iff_exists.2 ⟨c, List.mem_finRange c, fun e => hc ?_⟩)
        exact (beq_iff_eq.1 e).symm
    obtain ⟨e⟩ := (linkSplitting n D o ε (j + vertexShift n D o t₀) S
      ).nonempty_homology_linearEquiv_of_subsingleton t₀ hsub
    have := subsingleton_homology_linkComplex n D o hε
      ((linkSplitting n D o ε (j + vertexShift n D o t₀) S).deg t₀) (j + vertexShift n D o t₀)
    obtain ⟨e₁⟩ := hΓ₀.2 n ε j
    obtain ⟨e₂⟩ := hS ε (j + vertexShift n D o t₀) t₀
    rw [add_sub_cancel_right] at e₂
    exact (e₁.trans (e₂.symm.trans e.symm)).toEquiv.subsingleton

/-- The cohomology `Hʲ(Γ)`, which is taken in the parity `p(Γ)` only, is the cohomology of `C(Γ)` in
both parities together. -/
theorem nonempty_cohomology_prod_linearEquiv (Γ : ClosedGraph M) (n : ℕ) (j : ℤ) :
    Nonempty (((Γ.factorization n).cohomology 0 j × (Γ.factorization n).cohomology 1 j) ≃ₗ[ℚ]
      Γ.cohomology n j) := by
  have h := fun ε (hε : ε ≠ (Γ.parity : ZMod 2)) =>
    subsingleton_cohomology_factorization Γ n hε j
  unfold ClosedGraph.cohomology
  generalize (Γ.parity : ZMod 2) = c at h ⊢
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
  · have := h 1 (by decide)
    let := uniqueOfSubsingleton (0 : (Γ.factorization n).cohomology 1 j)
    exact ⟨LinearEquiv.prodUnique⟩
  · have := h 0 (by decide)
    let := uniqueOfSubsingleton (0 : (Γ.factorization n).cohomology 0 j)
    exact ⟨LinearEquiv.uniqueProd⟩

end Checks.KhovanovRozansky
