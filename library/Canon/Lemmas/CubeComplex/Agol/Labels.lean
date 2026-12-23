/-
Labels of edges that see which colours cross their hyperplane.
-/
import Canon.Lemmas.CubeComplex.Agol.CrossingWalls

/-!
# Colours refined by crossings

In a colouring, the label of a wall is its colour together with the colours of the walls that
cross it. When no wall both crosses and osculates another and walls with a common neighbour
hyperplane are adjacent, the label is kept along glued edges with adjacent wall, and two
hyperplanes at one block cross as soon as the label of one allows the colour of the other.
-/

open MulAction

universe u

namespace CubeComplex.Agol

variable {G V P W : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G W]
  (D : GluingSetting G V P W) {n j : ℕ}

/-- Crossing walls do not osculate, and a wall that crosses the wall of a hyperplane is adjacent
to the walls of the hyperplanes that meet that hyperplane. -/
structure GluingSetting.IsCrossingSeparated : Prop where
  /-- Hyperplanes at one vertex cross when their walls do. -/
  crosses : ∀ {v p q}, D.NextTo v p → D.NextTo v q → p ≠ q →
    D.WallsCross (D.wall q) (D.wall p) → D.X.Crosses p q
  /-- Walls with a common neighbour of this kind are adjacent. -/
  adj : ∀ {v p q U}, D.NextTo v p → D.NextTo v q → D.WallsCross (D.wall q) U → D.wall p ≠ U →
    D.Γ.Adj (D.wall p) U

/-- The colour of a wall with the colours of the walls crossing it. -/
def GluingSetting.crossLabel (c : W → Fin n) (U : W) : Fin n × Set (Fin n) :=
  (c U, c '' {U' | D.WallsCross U U'})

variable {D}

theorem GluingSetting.wallsCross_smul (g : G) {U U' : W} (h : D.WallsCross U U') :
    D.WallsCross (g • U) (g • U') := by
  obtain ⟨p, q, rfl, rfl, hpq⟩ := h
  exact ⟨g • p, g • q, D.wall_smul g p, D.wall_smul g q, hpq.smul D.smul_step g⟩

/-- At a vertex the colour of a crossing hyperplane belongs to the label. -/
theorem GluingSetting.mem_crossLabel (c : W → Fin n) {p q : P} (hpq : D.X.Crosses p q) :
    c (D.wall p) ∈ (D.crossLabel c (D.wall q)).2 :=
  ⟨D.wall p, ⟨q, p, rfl, rfl, hpq.symm⟩, rfl⟩

/-- Colourings that agree below the wall of `p` give one label to the hyperplanes that meet
`p`. -/
theorem GluingSetting.crossLabel_eq_of_lowerAgree (hD : D.IsCrossingSeparated) {v : V} {p q : P}
    (hp : D.NextTo v p) (hq : D.NextTo v q) {c c' : W → Fin n}
    (h : LowerAgree D.Γ (D.wall p) c c') :
    D.crossLabel c (D.wall q) = D.crossLabel c' (D.wall q) := by
  refine Prod.ext ?_ (Set.image_congr fun U hU => ?_)
  · rcases eq_or_ne p q with rfl | hpq
    · exact h.apply_eq D.Γ
    · exact h.eq_of_adj D.Γ (D.adj_of_nextTo hp hq hpq)
  · rcases eq_or_ne (D.wall p) U with rfl | hne
    · exact h.apply_eq D.Γ
    · exact h.eq_of_adj D.Γ (hD.adj hp hq hU hne)

variable {S : Type u} [MulAction G S] (A : Assembly D n j S)

/-- The label of the edge at a block dual to a hyperplane. -/
def Assembly.edgeLabel (s : S) (q : P) : Fin n × Set (Fin n) :=
  D.crossLabel (A.col s) (D.wall q)

theorem Assembly.edgeLabel_smul (g : G) (s : S) (q : P) :
    A.edgeLabel (g • s) (g • q) = A.edgeLabel s q := by
  refine Prod.ext ((congrArg _ (D.wall_smul g q)).trans (A.col_smul g s _)) (Set.ext fun a => ?_)
  simp only [edgeLabel, GluingSetting.crossLabel, D.wall_smul, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨g⁻¹ • U, by simpa using D.wallsCross_smul g⁻¹ hU, ?_⟩
    rw [← A.col_smul g s, smul_inv_smul]
  · rintro ⟨U, hU, rfl⟩
    exact ⟨g • U, D.wallsCross_smul g hU, A.col_smul g s U⟩

/-- Along a glued edge the labels of the hyperplanes that meet its own are kept. -/
theorem Assembly.edgeLabel_eq_of_next (hD : D.IsCrossingSeparated) {s t : S} {p q : P}
    (h : A.next s p t) (hq : D.NextTo (A.proj s) q) : A.edgeLabel s q = A.edgeLabel t q :=
  D.crossLabel_eq_of_lowerAgree hD (A.nextTo_of_next h) hq (A.agree h)

/-- Hyperplanes at one block with one label are equal. -/
theorem Assembly.eq_of_edgeLabel_eq {s : S} {p q : P} (hp : D.NextTo (A.proj s) p)
    (hq : D.NextTo (A.proj s) q) (h : (A.edgeLabel s p).1 = (A.edgeLabel s q).1) : p = q :=
  by_contra fun hne => A.col_ne s (D.adj_of_nextTo hp hq hne) h

/-- Two hyperplanes at one block cross when the label of the second has the colour of the
first. -/
theorem Assembly.crosses_of_mem_edgeLabel (hD : D.IsCrossingSeparated) {s : S} {p q : P}
    (hp : D.NextTo (A.proj s) p) (hq : D.NextTo (A.proj s) q) (hpq : p ≠ q)
    (h : (A.edgeLabel s p).1 ∈ (A.edgeLabel s q).2) : D.X.Crosses p q := by
  obtain ⟨U, hU, hcol⟩ := h
  rcases eq_or_ne (D.wall p) U with rfl | hne
  · exact hD.crosses hp hq hpq hU
  · exact absurd hcol.symm (A.col_ne s (hD.adj hp hq hU hne))

end CubeComplex.Agol
