import Canon.Bordism.Higher.ChiralValue
import Canon.Lemmas.Bordism.Higher.CircleBordism

/-!
# The pieces of the framed circle

The framed circle has the two intervals `[0, 1/4]` and `[3/4, 1]` and does not meet them.  A
piece over a box inside one of them is empty, and a piece over a box that reaches from the
first to the second is the whole circle.

## Main definitions and results

* `HigherBord.PBordFrGamma.framedCircle`: the framed circle as a vertex of the framed bordisms.
* `HigherBord.PBordFrGamma.nonempty_support_pieceGraph_framedCircle`: the piece over a set that
  contains the heights `[3/8, 5/8]` has a point.
* `HigherBord.PBordFrGamma.isEmpty_support_pieceGraph_framedCircle`: the piece over a set
  without these heights has none.
-/

open CategoryTheory Opposite Bundle FactorizationHomology
open scoped Simplicial

namespace HigherBord

namespace PBordFrGamma

/-- The framed circle, as a vertex of the level `[1]` of the framed bordisms of dimension one. -/
noncomputable def framedCircle :
    (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => ⦋1⦌)) _⦋0⦌ :=
  PBordStrGamma.circle

/-- The manifold of a piece of the framed circle consists of the points of the circle over the
set. -/
theorem mem_support_pieceGraph_framedCircle_iff (B : Set (Fin 1 → ℝ)) (p : Inf 1) :
    p ∈ (pieceGraph framedCircle B).support ↔
      ∃ x ∈ circleSet, p = (extendZero 1 x.1, x.2.1) ∧ x.2.1 ∈ B := by
  constructor
  · rintro ⟨u, v, z, ⟨q, rfl⟩, hB, hg⟩
    exact ⟨q.1.1, q.2.1, congrArg Prod.fst hg, hB⟩
  · rintro ⟨x, hx, rfl, hB⟩
    exact ⟨_, _, _, ⟨⟨(x, 0), hx, zero_mem _⟩, rfl⟩, hB, rfl⟩

/-- The piece of the framed circle over a set that contains the heights `[3/8, 5/8]` of the
circle has a point. -/
theorem nonempty_support_pieceGraph_framedCircle (B : Set (Fin 1 → ℝ))
    (hB : ∀ t : Fin 1 → ℝ, 3 / 8 ≤ t 0 → t 0 ≤ 5 / 8 → t ∈ B) :
    Nonempty (pieceGraph framedCircle B).support := by
  let x : Total 1 1 0 := (fun _ => 1 / 8, fun _ => 1 / 2, ExtSimplex.vertex 0)
  have hx : x ∈ circleSet := by
    show (1 / 8 : ℝ) ^ 2 + (1 / 2 - 1 / 2) ^ 2 = 1 / 64
    norm_num
  exact ⟨⟨_, (mem_support_pieceGraph_framedCircle_iff B _).2
    ⟨x, hx, rfl, hB _ (circleSet_height hx).1 (circleSet_height hx).2⟩⟩⟩

/-- The piece of the framed circle over a set without the heights `[3/8, 5/8]` has no point. -/
theorem isEmpty_support_pieceGraph_framedCircle (B : Set (Fin 1 → ℝ))
    (hB : ∀ t ∈ B, t 0 < 3 / 8 ∨ 5 / 8 < t 0) :
    IsEmpty (pieceGraph framedCircle B).support :=
  ⟨fun ⟨p, hp⟩ => by
    obtain ⟨x, hx, -, hxB⟩ := (mem_support_pieceGraph_framedCircle_iff B p).1 hp
    obtain ⟨h1, h2⟩ := circleSet_height hx
    rcases hB _ hxB with h | h <;> linarith⟩

end PBordFrGamma

end HigherBord
