import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.ZigzagChain
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.AdjointChain
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.PairPartner

/-!
# The left adjoint of an edge over a degenerate edge

Given left adjoints of edges with duals at both ends and squares over their evaluations, an edge
over a path-degenerate edge with an end on the diagonal moves along a path to an edge which is the
third side of a chain with a unit and a counit, the second side being the image of an edge below
whose restriction is degenerate up to a path with identity sides.

## Main results

* `HigherCat.PointedMorita.Ground.Reversal.exists_zigzagChain_pair`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.Ground

open SquareData

/-- In the cells, an edge with duals at its ends and squares over its evaluations has a left
adjoint: every composite below presenting it gives a chain with a unit and a counit. -/
def HasLeftAdjointChains (G : Ground.{u}) : Prop :=
  ∀ (A B : G.base.Ob 0) (DA : G.Duals A) (DB : G.Duals B) (M σM : G.base.Ob 1),
    G.base.res (vtx ![0]) M = A → G.base.res (vtx ![1]) M = B → HasSquares DA DB M σM →
    ∀ Z : G.base.Ob 3, G.base.res (vtx ![0, 1]) Z = G.base.ten (G.base.deg 1 B) DA.c₁ →
      G.base.res (vtx ![1, 2]) Z =
        G.base.ten (G.base.deg 1 B) (G.base.ten σM (G.base.deg 1 A)) →
      G.base.res (vtx ![2, 3]) Z = G.base.ten DB.e₁ (G.base.deg 1 A) →
      ∃ (ω : G.cells.Ob 4) (η ε : G.cells.Mor 1),
        G.cells.res (vtx ![1, 2]) ω = G.U.ob (G.base.res (vtx ![0, 3]) Z) ∧
        G.cells.res (vtx ![2, 3]) ω = G.U.ob M ∧
        G.cells.res (vtx ![2, 3, 4]) ω = G.cells.res (vtx ![0, 1, 2]) ω ∧
        G.cells.IsZigzagChain ω η ε

namespace Reversal

variable {G G' : Ground.{u}} {R : G.Reversal} {R' : G'.Reversal} {i : G.Hom G'}
  (hR : R.IsMap R' i) (hQ : G'.paths.HasLifts)
  (hdata : ∀ O : G.base.Ob 0, R.IsPoint O →
    ∃ L : G.Duals O, L.σB = R.σ.ob O ∧ L.duals.e = R.cap O)
  (hF : G.HasLeftAdjointChains) {j : G'.Hom G} {s : G.Hom G}

include hR hQ hdata hF

/-- An edge over a path-degenerate edge with an end on the diagonal moves to the third side of an
adjunction chain whose second side restricts to a degenerate edge up to a path. -/
theorem exists_zigzagChain_pair (hj : R'.IsMap R j) (hs : R.IsMap R s)
    (hob : ∀ {n : ℕ} {y : G'.base.Ob n}, i.base.ob (j.base.ob y) = y)
    (hmor : ∀ {n : ℕ} {f : G'.base.Mor n}, i.base.mor (j.base.mor f) = f)
    (hss : ∀ y : G.base.Ob 0, s.base.ob (s.base.ob y) = y) {v w : ⦋0⦌ ⟶ ⦋1⦌}
    (hvw : v = vtx ![0] ∧ w = vtx ![1] ∨ v = vtx ![1] ∧ w = vtx ![0])
    {X : G.base.Ob 1} (hX : R.IsPoint X) {a : G'.base.Ob 0} {k : G'.base.Mor 1}
    (hk : G'.paths.IsPath k) (ks : G'.base.src k = i.base.ob X)
    (kt : G'.base.tgt k = G'.base.deg 1 a) {p : G.base.Mor 0} (hp : G.paths.IsPath p)
    (ps : G.base.src p = G.base.res v X) (pt : G.base.tgt p = j.base.ob a)
    (hip : i.base.mor p = G'.base.resM v k) :
    ∃ (r : G.base.Mor 1) (y : G.base.Ob 1) (b : G'.base.Ob 0) (q : G'.base.Mor 1)
      (ω : G.cells.Ob 4) (η ε : G.cells.Mor 1), G.paths.IsPath r ∧ G.base.src r = X ∧
      G.cells.res (vtx ![2, 3]) ω = G.U.ob (G.base.tgt r) ∧
      G.cells.res (vtx ![1, 2]) ω = G.U.ob y ∧
      G'.paths.IsPath q ∧ G'.base.src q = i.base.ob y ∧ G'.base.tgt q = G'.base.deg 1 b ∧
      G.cells.res (vtx ![2, 3, 4]) ω = G.cells.res (vtx ![0, 1, 2]) ω ∧
      G.cells.IsZigzagChain ω η ε := by
  obtain ⟨r, A, B, DA, DB, hr, rs, M₀, M₁, hsq, hdeg⟩ :=
    exists_pair hR hQ hdata hj hs hob hmor hss hvw hX hk ks kt hp ps pt hip
  obtain ⟨Z, z₁, z₂, z₃⟩ := G.base.exists_adjointChain (B := B) DA.c₁₁ DB.e₁₀ hsq.1 hsq.2.1
  obtain ⟨q, hq, qs, qt, -, -⟩ := hdeg Z z₁ z₂ z₃
  obtain ⟨ω, η, ε, e₁₂, e₂₃, e, h⟩ := hF A B DA DB _ _ M₀ M₁ hsq Z z₁ z₂ z₃
  exact ⟨r, _, _, q, ω, η, ε, hr, rs, e₂₃, e₁₂, hq, qs, qt, e, h⟩

end Reversal

end HigherCat.PointedMorita.Ground
