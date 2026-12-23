/-
The move of a strand across a triangle as a move of oriented diagrams.
-/
import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.Diagram.OrientedMoves

/-!
# The third Reidemeister move with any directions on the strands

A triangle of a diagram whose three strands lie at three levels, with any directions on the
strands, is the triangle of a third Reidemeister move of one of the eight oriented forms: the
diagram with the strand moved across the triangle, with the same directions on the darts, is
obtained from the diagram by an oriented move.  The oriented forms name the corners of the
triangle so that the top strand ends at the first one; that the three corners can be named
starting from any of them is the fact that the exchange of passages at the triangle
(`Diagram.PD.trianglePerm`) does not depend on which corner comes first.

## Main results

* `Diagram.PD.trianglePerm_rotate`: the exchange of passages at a triangle, and so the diagram
  with the strand moved across it, does not depend on which corner is named first.
* `Diagram.PD.exists_isOrientedMove_flipTriangle`: moving a strand across a triangle whose
  strands lie at three levels is an oriented third move, whatever the directions.
-/

open Equiv

namespace Diagram

namespace PD

/-- Two transpositions of four different points commute; the two points of each transposition
may coincide. -/
theorem commute_swap_swap {α : Type*} [DecidableEq α] {p q r s : α} (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) : Commute (swap p q) (swap r s) := by
  by_cases hpq : p = q
  · rw [hpq, swap_self]
    exact Commute.one_left _
  by_cases hrs : r = s
  · rw [hrs, swap_self]
    exact Commute.one_right _
  refine (Perm.disjoint_swap_swap ?_).commute
  simp [hpq, hrs, hpr, hps, hqr, hqs]

/-- The exchange of passages at a triangle with corners at three different crossings does not
depend on which corner is named first. -/
theorem trianglePerm_rotate (D : PD) {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) : D.trianglePerm b c a = D.trianglePerm a b c := by
  have hx : ∀ {x y : D.Dart}, x.1 ≠ y.1 → x ≠ y := fun h e => h (congrArg Prod.fst e)
  have h12 : ∀ d : D.Dart, D.rot d ≠ D.opp d := fun d e =>
    (by decide : ∀ i : ZMod 4, i + 1 ≠ i + 2) d.2 (congrArg Prod.snd e)
  have h10 : ∀ d : D.Dart, D.rot d ≠ d := fun d e =>
    (by decide : ∀ i : ZMod 4, i + 1 ≠ i) d.2 (congrArg Prod.snd e)
  have h23 : ∀ d : D.Dart, D.opp d ≠ D.opp (D.rot d) := fun d e =>
    (by decide : ∀ i : ZMod 4, i + 2 ≠ i + 1 + 2) d.2 (congrArg Prod.snd e)
  have h03 : ∀ d : D.Dart, d ≠ D.opp (D.rot d) := fun d e =>
    (by decide : ∀ i : ZMod 4, i ≠ i + 1 + 2) d.2 (congrArg Prod.snd e)
  have hba : b.1 ≠ a.1 := Ne.symm hab
  have hcb : c.1 ≠ b.1 := Ne.symm hbc
  have hca : c.1 ≠ a.1 := Ne.symm hac
  have c13 : Commute (swap (D.rot a) (D.opp b)) (swap (D.rot b) (D.opp c)) :=
    commute_swap_swap (hx hab) (hx hac) (h12 b).symm (hx hbc)
  have c14 : Commute (swap (D.rot a) (D.opp b)) (swap (D.opp (D.rot b)) c) :=
    commute_swap_swap (hx hab) (hx hac) (h23 b) (hx hbc)
  have c15 : Commute (swap (D.rot a) (D.opp b)) (swap (D.rot c) (D.opp a)) :=
    commute_swap_swap (hx hac) (h12 a) (hx hbc) (hx hba)
  have c16 : Commute (swap (D.rot a) (D.opp b)) (swap (D.opp (D.rot c)) a) :=
    commute_swap_swap (hx hac) (h10 a) (hx hbc) (hx hba)
  have c23 : Commute (swap (D.opp (D.rot a)) b) (swap (D.rot b) (D.opp c)) :=
    commute_swap_swap (hx hab) (hx hac) (h10 b).symm (hx hbc)
  have c24 : Commute (swap (D.opp (D.rot a)) b) (swap (D.opp (D.rot b)) c) :=
    commute_swap_swap (hx hab) (hx hac) (h03 b) (hx hbc)
  have c25 : Commute (swap (D.opp (D.rot a)) b) (swap (D.rot c) (D.opp a)) :=
    commute_swap_swap (hx hac) (h23 a).symm (hx hbc) (hx hba)
  have c26 : Commute (swap (D.opp (D.rot a)) b) (swap (D.opp (D.rot c)) a) :=
    commute_swap_swap (hx hac) (h03 a).symm (hx hbc) (hx hba)
  have H := ((((c13.mul_right c14).mul_right c15).mul_right c16).mul_left
    (((c23.mul_right c24).mul_right c25).mul_right c26)).eq
  unfold trianglePerm
  rw [mul_assoc, ← H]
  simp only [mul_assoc]

/-- Moving a strand across a triangle with its three strands at three levels (not each of them
over the next around the triangle), in a diagram with any directions on its strands, is a third
Reidemeister move of one of the oriented forms: the diagram with the strand moved, with the same
directions on the darts, is obtained from the diagram by an oriented move. -/
theorem exists_isOrientedMove_flipTriangle {D : PD} {x y w : D.Dart} (hxy : x.1 ≠ y.1)
    (hyw : y.1 ≠ w.1) (hxw : x.1 ≠ w.1) (h1 : D.edge (D.rot x) = y) (h2 : D.edge (D.rot y) = w)
    (h3 : D.edge (D.rot w) = x) (hnc : ¬ (D.isOver x = D.isOver y ∧ D.isOver y = D.isOver w))
    (o : D.Orientation) :
    ∃ (o' : (D.flipTriangle x y w).Orientation)
      (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool),
      IsOrientedMove τ ⟨D, o⟩ ⟨D.flipTriangle x y w, o'⟩ := by
  have hcongr : ∀ ρ ρ' : Perm D.Dart, ρ = ρ' →
      IsoCarrying (D.conjEdge ρ) (D.conjEdge ρ') o.out o.out := by
    rintro ρ _ rfl
    exact IsoCarrying.refl _ _
  have key : ∀ {a b c : D.Dart}, a.1 ≠ b.1 → b.1 ≠ c.1 → a.1 ≠ c.1 → D.edge (D.rot a) = b →
      D.edge (D.rot b) = c → D.edge (D.rot c) = a → D.isOver a = true → D.isOver c = false →
      D.trianglePerm a b c = D.trianglePerm x y w →
      ∃ (o' : (D.flipTriangle x y w).Orientation)
        (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool),
        IsOrientedMove τ ⟨D, o⟩ ⟨D.flipTriangle x y w, o'⟩ := by
    intro a b c hab hbc hac e1 e2 e3 ha hc hperm
    have hiso : IsoCarrying (D.flipTriangle a b c) (D.flipTriangle x y w) o.out o.out :=
      hcongr _ _ hperm
    refine ⟨o.conjEdge (D.trianglePerm x y w) (o.out_trianglePerm h1 h2 h3),
      .inr (.inr (decide (D.sign o (if D.isOver b then a.1 else c.1) = 1),
        decide (D.sign o (if D.isOver b then c.1 else a.1) = 1), decide (D.sign o b.1 = 1))),
      flipsOrientedTriangle_iff.2 ⟨a, b, c, hab, hbc, hac, e1, e2, e3, ha, hc,
        decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, hiso⟩⟩
  cases hx : D.isOver x <;> cases hy : D.isOver y <;> cases hw : D.isOver w
  · exact absurd ⟨hx.trans hy.symm, hy.trans hw.symm⟩ hnc
  · exact key (Ne.symm hxw) hxy (Ne.symm hyw) h3 h1 h2 hw hy
      (D.trianglePerm_rotate (Ne.symm hxw) hxy (Ne.symm hyw)).symm
  · exact key hyw (Ne.symm hxw) (Ne.symm hxy) h2 h3 h1 hy hx
      (D.trianglePerm_rotate hxy hyw hxw)
  · exact key hyw (Ne.symm hxw) (Ne.symm hxy) h2 h3 h1 hy hx
      (D.trianglePerm_rotate hxy hyw hxw)
  · exact key hxy hyw hxw h1 h2 h3 hx hw rfl
  · exact key (Ne.symm hxw) hxy (Ne.symm hyw) h3 h1 h2 hw hy
      (D.trianglePerm_rotate (Ne.symm hxw) hxy (Ne.symm hyw)).symm
  · exact key hxy hyw hxw h1 h2 h3 hx hw rfl
  · exact absurd ⟨hx.trans hy.symm, hy.trans hw.symm⟩ hnc

end PD

end Diagram
