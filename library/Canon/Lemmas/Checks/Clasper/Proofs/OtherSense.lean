/-
The relation of `C_k`-equivalence does not depend on the sense of the clasps.
-/
import Canon.Clasper.PureBraid.Proofs
import Canon.Lemmas.Checks.Clasper.MirrorTubes

/-!
# `C_k`-equivalence with the other sense of the clasps and of the Borromean rings

Surgery on a graph clasper `G` with the other sense of the clasps and of the Borromean rings is
surgery on `Checks.MirrorTubes.mirror G`, the same surface in the manifold with the opposite
orientation (`Checks.MirrorTubes.isSurgeryTube_mirror_iff`).  Surgery on one given clasper depends on
the sense.  The equivalence relation that the strict tree claspers of one degree generate does not:
by Habiro's Theorem 5.12 it is that of the pure braid commutators, where no orientation enters.

* `Checks.MirrorTubes.cEquivalent_neg_iff`: links are `C_k`-equivalent for one orientation of the
  manifold if and only if they are so for the other.
* `Checks.MirrorTubes.cEquivalent_iff_eqvGen_mirror`: the moves with the other sense generate
  `C_k`-equivalence.
-/

open Clasper Set
open scoped Manifold ContDiff

namespace Checks.MirrorTubes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Every graph clasper of the manifold with the opposite orientation is the mirror image of one of
the given manifold. -/
theorem exists_mirror_eq [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
    (T : GraphClasper (-o) γ) : ∃ G : GraphClasper o γ, mirror G = T := by
  refine ⟨⟨T.numLeaves, T.numDiskLeaves, T.numNodes, T.numEdges, T.leaf, T.diskLeaf, T.node, T.edge,
    ?_⟩, rfl⟩
  obtain ⟨ends, twist, χ, h⟩ := T.exists_atlas'
  have h' := isAtlas_mirror h
  rw [Manifold.Orientation.neg_neg] at h'
  exact ⟨ends, twist, _, h'⟩

variable [IsManifold I ∞ M] [Nonempty M] [ConnectedSpace M] {a c : ℕ} {P : Fin a × Bool → M}

/-- **`C_k`-equivalence does not depend on the orientation of the manifold.** -/
theorem cEquivalent_neg_iff (T : Manifold3.Oriented I M) (γ γ' : Link I M P c) {k : ℕ}
    (hk : 1 ≤ k) : γ.CEquivalent (-T.orientation) k γ' ↔ γ.CEquivalent T.orientation k γ' :=
  (Link.cEquivalent_iff_pEquivalent_proved { T with orientation := -T.orientation } γ γ' hk).trans
    (Link.cEquivalent_iff_pEquivalent_proved T γ γ' hk).symm

/-- **The sense of the clasps does not matter.**  Surgery on strict tree claspers of degree `k` with
the other sense of the clasps and of the Borromean rings generates the same equivalence relation of
links, `C_k`-equivalence. -/
theorem cEquivalent_iff_eqvGen_mirror (T : Manifold3.Oriented I M) (γ γ' : Link I M P c) {k : ℕ}
    (hk : 1 ≤ k) : γ.CEquivalent T.orientation k γ' ↔
      Relation.EqvGen (fun γ₁ γ₂ : Link I M P c =>
        (∃ (G : GraphClasper T.orientation γ₁.carrier) (γ₃ : Link I M P c), G.IsTree ∧
          G.IsStrict ∧ G.degree = k ∧ γ₁.IsSurgery (mirror G) γ₃ ∧ γ₃.Equivalent γ₂) ∨
        γ₁.Equivalent γ₂) γ γ' := by
  rw [← cEquivalent_neg_iff T γ γ' hk, Link.CEquivalent]
  have e : ∀ γ₁ γ₂ : Link I M P c, γ₁.IsCMove (-T.orientation) k γ₂ ↔
      ∃ (G : GraphClasper T.orientation γ₁.carrier) (γ₃ : Link I M P c), G.IsTree ∧
        G.IsStrict ∧ G.degree = k ∧ γ₁.IsSurgery (mirror G) γ₃ ∧ γ₃.Equivalent γ₂ := by
    intro γ₁ γ₂
    constructor
    · rintro ⟨T', γ₃, h⟩
      obtain ⟨G, rfl⟩ := exists_mirror_eq T'
      exact ⟨G, γ₃, h⟩
    · rintro ⟨G, γ₃, h⟩
      exact ⟨mirror G, γ₃, h⟩
  simp only [e]

end Checks.MirrorTubes
