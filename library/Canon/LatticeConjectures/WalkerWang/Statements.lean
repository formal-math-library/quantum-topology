/-
The ground state of the Walker–Wang model of a modular category: statements.
-/
import Canon.FusionTheory.Nondegenerate
import Canon.LatticeConjectures.Pointed
import Canon.LatticeConjectures.WalkerWang

/-!
# Unique ground state of the Walker–Wang model for modular input: statements

* `LatticeConjectures.walkerWang_groundSpace_finrank_eq_one`: for a modular category the ground
  space has dimension one on every cellulated closed three-manifold.
* `LatticeConjectures.walkerWang_groundSpace_finrank_eq_one_of_isPointed`: the same for a pointed
  modular category.
-/

namespace LatticeConjectures

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Unique ground state for modular input** (conjecture). Let `T` be a fusion theory with a
nondegenerate braiding `B`, a unitary modular tensor category in coordinates, and let `L` be the
curves of the two-cells of any cellulation of a closed oriented three-manifold, drawn on its
trivalent resolved and framed one-skeleton `Γ`; a two-cell may run along an edge several times.
Then vertex bases exist, and for each choice of them the `A_v` and `B_p` are commuting
orthogonal projections on the admissible vectors, those fixed by every `A_v`, and the ground
space, the vectors fixed by all `A_v` and all `B_p`, has dimension one.

Catalogue: qt-thm-w-unique-walkerwang-ground-state-for-modular-input
Convention: a cellulation is given by its resolved framed trivalent one-skeleton and the loops of its two-cells; labels are recorded in both directions of an edge, so every orientation gives this space; a branching b, which always exists, only fixes the bases at vertices.
First proved or stated (we believe): Walker, Wang (2011), (3+1)-TQFTs and topological insulators. -/
theorem walkerWang_groundSpace_finrank_eq_one (T : FusionTheory M) (B : T.Braiding)
    (hB : B.IsNondegenerate) (Γ : CombinatorialMapB D V E F) {P : Type*} [Fintype P]
    (L : PlaquetteCurves Γ P) (hL : L.IsCellulation) :
    (∃ dir : E → D, Γ.IsBranching dir) ∧
      ∀ b : {dir : E → D // Γ.IsBranching dir},
        ((∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
          (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
          (∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p)) ∧
          ∀ x y, (∀ v, T.vertexProj Γ b v x = x) → (∀ v, T.vertexProj Γ b v y = y) → ∀ p,
            inner ℂ (L.plaquetteOp T B b p x) y = inner ℂ x (L.plaquetteOp T B b p y) ∧
            L.plaquetteOp T B b p (L.plaquetteOp T B b p x) = L.plaquetteOp T B b p x ∧
            ∀ q, L.plaquetteOp T B b p (L.plaquetteOp T B b q x) =
              L.plaquetteOp T B b q (L.plaquetteOp T B b p x)) ∧
        Module.finrank ℂ (L.groundSpace T B b) = 1 :=
  sorry

/-- **Unique ground state for pointed modular input.** Let `T` be a pointed fusion theory with a
nondegenerate braiding `B`, a unitary modular tensor category in coordinates all of whose simple
objects are invertible, and let `L` be the curves of the two-cells of any cellulation of a closed
oriented three-manifold, drawn on its trivalent resolved and framed one-skeleton `Γ`. Then vertex
bases exist, every quantum dimension is one, so `B_p` is the average of the `B_p^s`, and for each
choice of the bases the `A_v` and `B_p` are commuting orthogonal projections
on the admissible vectors and the ground space has dimension one.

Catalogue: qt-thm-w-step-walker-wang-unique-ground-state-for-pointed-input
Convention: a cellulation is given by its resolved framed trivalent one-skeleton and the loops of its two-cells; labels are recorded in both directions of an edge, so every orientation gives this space; a branching b, which always exists, only fixes the bases at vertices. -/
theorem walkerWang_groundSpace_finrank_eq_one_of_isPointed (T : FusionTheory M) (B : T.Braiding)
    (hT : IsPointed T) (hB : B.IsNondegenerate) (Γ : CombinatorialMapB D V E F) {P : Type*}
    [Fintype P] (L : PlaquetteCurves Γ P) (hL : L.IsCellulation) :
    (∃ dir : E → D, Γ.IsBranching dir) ∧ (∀ a, T.qdim a = 1) ∧
      ∀ b : {dir : E → D // Γ.IsBranching dir},
        ((∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
          (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
          (∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p)) ∧
          ∀ x y, (∀ v, T.vertexProj Γ b v x = x) → (∀ v, T.vertexProj Γ b v y = y) → ∀ p,
            inner ℂ (L.plaquetteOp T B b p x) y = inner ℂ x (L.plaquetteOp T B b p y) ∧
            L.plaquetteOp T B b p (L.plaquetteOp T B b p x) = L.plaquetteOp T B b p x ∧
            ∀ q, L.plaquetteOp T B b p (L.plaquetteOp T B b q x) =
              L.plaquetteOp T B b q (L.plaquetteOp T B b p x)) ∧
        Module.finrank ℂ (L.groundSpace T B b) = 1 :=
  sorry

end LatticeConjectures
