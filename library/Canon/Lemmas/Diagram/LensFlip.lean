/-
A triangle with one strand pushed once more across another contains a lens; smoothing the lens
gives the triangle flipped.
-/
import Canon.Lemmas.Diagram.InsertBigon
import Canon.Lemmas.Diagram.LensMove
import Canon.Lemmas.Diagram.TriangleSmoothingIso
import Canon.Lemmas.Diagram.TriangleOriented

/-!
# From a triangle to a lens

Let `a`, `b`, `c` be the corners of a triangular face of a diagram `D`, at three different
crossings.  Beyond the corner `a` the two strands through the crossings of `b` and `c` leave the
triangle along one face.  Pushing one of them across the other there
(`Diagram.PD.lensOfTriangle`, a second Reidemeister move) gives a diagram in which the crossings
of `a`, `c`, `b` and the nearer of the two new crossings form a lens with a strand through it
(`Diagram.PD.IsLensAt`), and smoothing the two crossings of the lens as the braid prescribes
gives the diagram `D` with the triangle flipped.

## Main results

* `Diagram.PD.isLensAt_lensOfTriangle`: the lens.
* `Diagram.PD.isIsoVia_insertCrossing_flipTriangle`: the diagram with a single crossing put
  between the two strands through the corner `a` is a relabelling of the flipped diagram with a
  crossing put back at the corner; the comparison of the arcs
  (`Diagram.PD.insEdge_lensRelabel`) is an identity between permutations of sixteen darts,
  checked on the standard triangle with one more crossing (`Diagram.PD.lensModel_key`).
* `Diagram.PD.iso_lensSmoothed_lensOfTriangle`: smoothing the lens gives the flipped diagram.
* `Diagram.PD.FlipsOrientedTriangle.exists_isLensAt`: the third Reidemeister move, as a second
  move followed by the smoothing of a lens.
-/

open Equiv

namespace Diagram

namespace PD

variable {D : PD} {a b c : D.Dart}

/-- Beyond a side of a face, the two strands through its ends run along one face: for an arc from
the dart after `b` to the dart `c`, every function on the darts that is constant around the faces
takes the same value at the dart opposite to `b` and at the partner of the dart before `c`. -/
theorem face_of_edge_rot (h₂ : D.edge (D.rot b) = c) (g : D.Dart → ℚ)
    (hg : ∀ d, g (D.rot (D.edge d)) = g d) :
    g (D.opp b) = g (D.edge (D.opp (D.rot c))) := by
  have h4 : ∀ i : ZMod 4, i + 1 + 2 + 1 = i := by decide
  have hc : D.edge c = D.rot b := by rw [← h₂, D.edge_edge]
  have e1 := hg c
  rw [hc] at e1
  have e2 := hg (D.edge (D.opp (D.rot c)))
  rw [D.edge_edge] at e2
  have r1 : D.rot (D.rot b) = D.opp b := Prod.ext rfl (add_assoc b.2 1 1)
  have r2 : D.rot (D.opp (D.rot c)) = c := Prod.ext rfl (h4 c.2)
  rw [r1] at e1
  rw [r2] at e2
  rw [e1, e2]

/-- The dart opposite to `b` and the dart before `c` lie at different crossings. -/
theorem opp_ne_opp_rot (hbc : b.1 ≠ c.1) : D.opp b ≠ D.opp (D.rot c) :=
  fun h => by
    have h' : (D.opp b).1 = (D.opp (D.rot c)).1 := congrArg Prod.fst h
    exact hbc h'

/-- The diagram `D` with the strand that leaves the crossing of `b` opposite to `b` pushed across
the strand that arrives at the crossing of `c` at the dart before `c`, beyond a side of a face
that runs from the dart after `b` to the dart `c`.  For a triangle with corners `a`, `b`, `c`
these are the two strands through the corner `a`, pushed across each other beyond the side
opposite to `a`. -/
abbrev lensOfTriangle (D : PD) (b c : D.Dart) (m : Bool) (hbc : b.1 ≠ c.1)
    (h₂ : D.edge (D.rot b) = c) : PD :=
  D.insertBigon (D.opp b) (D.opp (D.rot c)) m (opp_ne_opp_rot hbc) (face_of_edge_rot h₂)

/-- **The lens of a triangle.**  Let `a`, `b`, `c` be the corners of a triangular face at three
different crossings, with `a` and `b` on over strands and `c` on an under strand, or the other
way round (`m = true`).  In the diagram with the two strands through the corner `a` pushed across
each other beyond the opposite side, the crossings of `a`, `c`, `b` and the last crossing form a
lens with a strand through it. -/
theorem isLensAt_lensOfTriangle (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    {m : Bool} (ha : D.isOver a = !m) (hb : D.isOver b = !m) (hc : D.isOver c = m) :
    (D.lensOfTriangle b c m hbc h₂).IsLensAt m
      ![liftDart (liftDart (D.opp a)), liftDart (liftDart (D.rot c)), liftDart (liftDart b),
        (Fin.last (D.numCrossings + 1), 0)] := by
  have hx : ∀ {p q : D.Dart}, p.1 ≠ q.1 → p ≠ q := fun h e => h (congrArg Prod.fst e)
  have hs : ∀ {p q : D.Dart}, p.2 ≠ q.2 → p ≠ q := fun h e => h (congrArg Prod.snd e)
  have k1 : ∀ i : ZMod 4, i + 2 + 2 + 1 = i + 1 := by decide
  have k2 : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  have k3 : ∀ i : ZMod 4, i + 1 + 2 + 1 = i := by decide
  have k4 : ∀ i : ZMod 4, i ≠ i + 2 := by decide
  have k5 : ∀ i : ZMod 4, i + 1 ≠ i + 1 + 2 := by decide
  have k6 : ∀ i : ZMod 4, i ≠ i + 1 + 2 := by decide
  have k7 : ∀ i : ZMod 4, i + 1 ≠ i + 2 := by decide
  have hea : D.edge a = D.rot c := by rw [← h₃, D.edge_edge]
  have hec : D.edge c = D.rot b := by rw [← h₂, D.edge_edge]
  have E := fun {d : D.Dart} => insertBigon_edge_liftDart_of_ne D (D.opp b) (D.opp (D.rot c)) m
    (opp_ne_opp_rot hbc) (face_of_edge_rot h₂) (d := d)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have ha' : ∀ z : D.Crossing, z.castSucc.castSucc ≠ Fin.last (D.numCrossings + 1) :=
      fun z => Fin.castSucc_ne_last _
    have hi : ∀ {z z' : D.Crossing}, z.castSucc.castSucc = z'.castSucc.castSucc → z = z' :=
      fun h => Fin.castSucc_injective _ (Fin.castSucc_injective _ h)
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (hi hij) hac
    · exact absurd (hi hij) hab
    · exact absurd hij (ha' _)
    · exact absurd (hi hij).symm hac
    · rfl
    · exact absurd (hi hij).symm hbc
    · exact absurd hij (ha' _)
    · exact absurd (hi hij).symm hab
    · exact absurd (hi hij) hbc
    · rfl
    · exact absurd hij (ha' _)
    · exact absurd hij.symm (ha' _)
    · exact absurd hij.symm (ha' _)
    · exact absurd hij.symm (ha' _)
    · rfl
  · change (D.lensOfTriangle b c m hbc h₂).edge
      (liftDart (liftDart (a.1, a.2 + 2 + 2 + 1))) = liftDart (liftDart b)
    rw [k1]
    exact (E (d := D.rot a) (hx hab) (hx hac)
      (by rw [h₁]; exact hs (k4 b.2)) (by rw [h₁]; exact hx hbc)).trans
      (congrArg (fun z => liftDart (liftDart z)) h₁)
  · change (D.lensOfTriangle b c m hbc h₂).edge
      (liftDart (liftDart (a.1, a.2 + 2 + 2))) = liftDart (liftDart (D.rot c))
    rw [k2]
    exact (E (d := a) (hx hab) (hx hac)
      (by rw [hea]; exact hx hbc.symm) (by rw [hea]; exact hs (k5 c.2))).trans
      (congrArg (fun z => liftDart (liftDart z)) hea)
  · change (D.lensOfTriangle b c m hbc h₂).edge
      (liftDart (liftDart (c.1, c.2 + 1 + 2 + 1))) = liftDart (liftDart (D.rot b))
    rw [k3]
    exact (E (d := c) (hx hbc.symm) (hs (k6 c.2))
      (by rw [hec]; exact hs (k7 b.2)) (by rw [hec]; exact hx hbc)).trans
      (congrArg (fun z => liftDart (liftDart z)) hec)
  · exact insertBigon_edge_right D (D.opp b) (D.opp (D.rot c)) m (opp_ne_opp_rot hbc)
      (face_of_edge_rot h₂)
  · exact insertBigon_edge_left D (D.opp b) (D.opp (D.rot c)) m (opp_ne_opp_rot hbc)
      (face_of_edge_rot h₂)
  · have key : ∀ (t : Bool) (j : ZMod 4), (decide (j + 2 = 1 ∨ j + 2 = 3) == t) =
        (decide (j = 1 ∨ j = 3) == t) := by decide
    intro i
    fin_cases i
    · change (D.lensOfTriangle b c m hbc h₂).isOver (liftDart (liftDart (D.opp a))) = _
      rw [insertBigon_isOver_liftDart]
      change D.isOver (a.1, a.2 + 2) = _
      rw [D.isOver_eq, key, ← D.isOver_eq, ha]
      cases m <;> rfl
    · change (D.lensOfTriangle b c m hbc h₂).isOver (liftDart (liftDart (D.rot c))) = _
      rw [insertBigon_isOver_liftDart]
      change D.isOver (c.1, c.2 + 1) = _
      rw [D.isOver_rot, hc]
      cases m <;> rfl
    · change (D.lensOfTriangle b c m hbc h₂).isOver (liftDart (liftDart b)) = _
      rw [insertBigon_isOver_liftDart, hb]
      cases m <;> rfl
    · change (D.lensOfTriangle b c m hbc h₂).isOver (Fin.last (D.numCrossings + 1), 0) = _
      rw [insertBigon_isOver_last]
      cases m <;> rfl

/-! ### The triangle flipped, with a crossing put back at the corner -/

open LinkPoly LinkPoly.Descent StateCircles

/-- In the diagram with the triangle flipped, the arc leaving the corner dart `b` and the arc
arriving at the dart after `c` run along one face. -/
theorem flipTriangle_face (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (g : (D.flipTriangle a b c).Dart → ℚ)
    (hg : ∀ d, g ((D.flipTriangle a b c).rot ((D.flipTriangle a b c).edge d)) = g d) :
    g b = g ((D.flipTriangle a b c).edge (D.rot c)) := by
  have hF := flipTriangle_edge hab hbc hac h₁ h₂ h₃
  have hτ : ∀ z, D.trianglePerm a b c (triDart D a b c z) = triDart D a b c (triSwap z) :=
    trianglePerm_triDart hab hbc hac
  have hτs : ∀ z, (D.trianglePerm a b c).symm (triDart D a b c z) =
      triDart D a b c (triSwap z) := by
    intro z
    rw [Equiv.symm_apply_eq, hτ, triSwap_invol]
  have s1 : triSwap (2, 1) = (1, 0) := by decide
  have s2 : triSwap (2, 3) = (1, 2) := by decide
  have c1 : triDart D a b c (2, 1) = D.opp c := cornerDart_one D c
  have c3 : triDart D a b c (2, 3) = c := cornerDart_three D c
  have b0 : triDart D a b c (1, 0) = D.rot b := cornerDart_zero D b
  have b2 : triDart D a b c (1, 2) = D.opp (D.rot b) := cornerDart_two D b
  have t1 : (D.trianglePerm a b c).symm (D.opp c) = D.rot b := by
    have h := hτs (2, 1)
    rwa [c1, s1, b0] at h
  have t2 : D.trianglePerm a b c c = D.opp (D.rot b) := by
    have h := hτ (2, 3)
    rwa [c3, s2, b2] at h
  have e1 : (D.flipTriangle a b c).edge (D.opp c) = D.opp (D.rot b) := by
    rw [hF, t1, h₂, t2]
  have h4 : ∀ i : ZMod 4, i + 1 + 2 + 1 = i := by decide
  have r1 : (D.flipTriangle a b c).rot (D.rot c) = D.opp c := Prod.ext rfl (add_assoc c.2 1 1)
  have r2 : (D.flipTriangle a b c).rot (D.opp (D.rot b)) = b := Prod.ext rfl (h4 b.2)
  have e2 := hg ((D.flipTriangle a b c).edge (D.rot c))
  rw [(D.flipTriangle a b c).edge_edge, r1] at e2
  have e3 := hg (D.opp c)
  rw [e1, r2] at e3
  rw [← e2, ← e3]

/-- The relabelling of the crossings which exchanges the crossing of `a` with the new crossing,
and the crossings of `b` and `c` with each other. -/
def lensCrossingPerm (D : PD) (a b c : D.Dart) : Perm (Fin (D.numCrossings + 1)) :=
  swap a.1.castSucc (Fin.last D.numCrossings) * swap b.1.castSucc c.1.castSucc

/-- The rotations of the labels of the darts that go with `Diagram.PD.lensCrossingPerm`. -/
def lensShift (D : PD) (a b c : D.Dart) (z : Fin (D.numCrossings + 1)) : ZMod 4 :=
  Fin.lastCases (motive := fun _ => ZMod 4) (a.2 + 2)
    (fun z' => if z' = a.1 then -a.2 else cornerShift D b c z') z

/-- The relabelling of the darts given by `Diagram.PD.lensCrossingPerm` and
`Diagram.PD.lensShift`. -/
def lensRelabel (D : PD) (a b c : D.Dart) (d : Fin (D.numCrossings + 1) × ZMod 4) :
    Fin (D.numCrossings + 1) × ZMod 4 :=
  (lensCrossingPerm D a b c d.1, d.2 + lensShift D a b c d.1)

/-- The relabelling carries the darts of the new crossing to the darts at the crossing of
`a`. -/
theorem lensRelabel_last (i : ZMod 4) :
    lensRelabel D a b c (Fin.last D.numCrossings, i) = liftDart (a.1, i + (a.2 + 2)) := by
  have h1 : lensCrossingPerm D a b c (Fin.last D.numCrossings) = a.1.castSucc := by
    unfold lensCrossingPerm
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
      (Fin.castSucc_ne_last _).symm, swap_apply_right]
  have h2 : lensShift D a b c (Fin.last D.numCrossings) = a.2 + 2 := by
    unfold lensShift
    rw [Fin.lastCases_last]
  unfold lensRelabel
  rw [h1, h2]
  rfl

/-- The relabelling carries the darts at the crossing of `a` to the darts of the new
crossing. -/
theorem lensRelabel_corner (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (j : ZMod 4) :
    lensRelabel D a b c (liftDart (a.1, j)) = (Fin.last D.numCrossings, j + -a.2) := by
  have h1 : lensCrossingPerm D a b c a.1.castSucc = Fin.last D.numCrossings := by
    unfold lensCrossingPerm
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun h => hab (Fin.castSucc_injective _ h))
      (fun h => hac (Fin.castSucc_injective _ h)), swap_apply_left]
  have h2 : lensShift D a b c a.1.castSucc = -a.2 := by
    unfold lensShift
    rw [Fin.lastCases_castSucc, if_pos rfl]
  change (lensCrossingPerm D a b c a.1.castSucc, j + lensShift D a b c a.1.castSucc) = _
  rw [h1, h2]

/-- On the darts at the other crossings, the relabelling is the exchange of the crossings of `b`
and `c`. -/
theorem lensRelabel_liftDart (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) {d : D.Dart} (hd : d.1 ≠ a.1) :
    lensRelabel D a b c (liftDart d) = liftDart (cornerExchange D b c d) := by
  have h0 : swap b.1 c.1 d.1 ≠ a.1 := by
    intro h
    have h' := congrArg (swap b.1 c.1) h
    rw [swap_apply_self, swap_apply_of_ne_of_ne hab hac] at h'
    exact hd h'
  have h1 : lensCrossingPerm D a b c d.1.castSucc = (swap b.1 c.1 d.1).castSucc := by
    unfold lensCrossingPerm
    rw [Perm.mul_apply, (Fin.castSucc_injective _).swap_apply,
      swap_apply_of_ne_of_ne (fun h => h0 (Fin.castSucc_injective _ h))
        (Fin.castSucc_ne_last _)]
  have h2 : lensShift D a b c d.1.castSucc = cornerShift D b c d.1 := by
    unfold lensShift
    rw [Fin.lastCases_castSucc, if_neg hd]
  change (lensCrossingPerm D a b c d.1.castSucc, d.2 + lensShift D a b c d.1.castSucc) = _
  rw [h1, h2]
  rfl

/-- The sixteen darts at the three corners of a triangle and at the new crossing, as a copy of
the standard triangle together with one more crossing. -/
def lensModelDart (D : PD) (a b c : D.Dart) :
    Fin 3 × ZMod 4 ⊕ ZMod 4 → Fin (D.numCrossings + 1) × ZMod 4 :=
  Sum.elim (fun z => liftDart (triDart D a b c z)) fun t => (Fin.last D.numCrossings, t)

/-- The sixteen darts are different. -/
theorem lensModelDart_injective (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) :
    Function.Injective (lensModelDart D a b c) := by
  rintro (z | t) (z' | t') h
  · exact congrArg Sum.inl (triDart_injective hab hbc hac (liftDart_injective h))
  · exact absurd h (liftDart_ne_last _ _)
  · exact absurd h.symm (liftDart_ne_last _ _)
  · exact congrArg Sum.inr (congrArg Prod.snd h)

/-- The relabelling of the darts, on the standard triangle with one more crossing. -/
def lensRelabelModel : Fin 3 × ZMod 4 ⊕ ZMod 4 → Fin 3 × ZMod 4 ⊕ ZMod 4
  | Sum.inl z => if z.1 = 0 then Sum.inr (z.2 + 1) else Sum.inl (exchangeModel z)
  | Sum.inr t => Sum.inl (0, t + 1)

/-- On the sixteen darts the relabelling is that of the standard triangle with one more
crossing. -/
theorem lensRelabel_lensModelDart (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (z : Fin 3 × ZMod 4 ⊕ ZMod 4) :
    lensRelabel D a b c (lensModelDart D a b c z) = lensModelDart D a b c (lensRelabelModel z) := by
  rcases z with ⟨k, t⟩ | t
  · fin_cases k
    · refine (lensRelabel_corner hab hac (t + a.2 + 1)).trans (Prod.ext rfl ?_)
      change t + a.2 + 1 + -a.2 = t + 1
      ring
    · refine (lensRelabel_liftDart hab hac (d := triDart D a b c (1, t)) hab.symm).trans ?_
      exact congrArg liftDart (cornerExchange_triDart hab hbc hac (1, t))
    · refine (lensRelabel_liftDart hab hac (d := triDart D a b c (2, t)) hac.symm).trans ?_
      exact congrArg liftDart (cornerExchange_triDart hab hbc hac (2, t))
  · refine (lensRelabel_last t).trans (congrArg liftDart (Prod.ext rfl ?_))
    change t + (a.2 + 2) = t + 1 + a.2 + 1
    ring

/-- An involution that exchanges `p` with `s` commutes with the exchange of `p` with `s`. -/
theorem apply_swap_comm_of_apply_eq {α : Type*} [DecidableEq α] {g : α → α}
    (hg : ∀ d, g (g d) = d) {p s : α} (hp : g p = s) (z : α) :
    g (swap p s z) = swap p s (g z) := by
  have hs : g s = p := by rw [← hp, hg]
  have inv : ∀ u v, g u = v → g v = u := fun u v h => by rw [← h, hg]
  simp only [Equiv.swap_apply_def]
  grind

/-- The identity between permutations of the sixteen darts behind
`Diagram.PD.insEdge_lensRelabel`, on the standard triangle with one more crossing. -/
theorem lensModel_key : ∀ z : Fin 3 × ZMod 4 ⊕ ZMod 4,
    Sum.map triSwap id
      (swap (Sum.inl ((2 : Fin 3), (0 : ZMod 4))) (Sum.inr 2)
        (swap (Sum.inl ((1 : Fin 3), (3 : ZMod 4))) (Sum.inr 3)
          (lensRelabelModel (swap (Sum.inl ((1 : Fin 3), (1 : ZMod 4))) (Sum.inr 3)
            (swap (Sum.inl ((2 : Fin 3), (2 : ZMod 4))) (Sum.inr 2) z))))) =
    swap (Sum.inl ((0 : Fin 3), (3 : ZMod 4))) (Sum.inl ((2 : Fin 3), (0 : ZMod 4)))
      (swap (Sum.inl ((0 : Fin 3), (3 : ZMod 4))) (Sum.inr 0)
        (swap (Sum.inr 3) (Sum.inl ((2 : Fin 3), (0 : ZMod 4)))
          (swap (Sum.inl ((0 : Fin 3), (0 : ZMod 4))) (Sum.inl ((1 : Fin 3), (3 : ZMod 4)))
            (swap (Sum.inl ((0 : Fin 3), (0 : ZMod 4))) (Sum.inr 1)
              (swap (Sum.inr 2) (Sum.inl ((1 : Fin 3), (3 : ZMod 4))) z))))) := by
  decide

/-- **The arcs of the two diagrams with a crossing put in.**  Let `a`, `b`, `c` be the corners
of a triangular face at three different crossings.  The relabelling which exchanges the crossing
of `a` with the new crossing, and the crossings of `b` and `c` with each other, carries the arcs
of the diagram with a crossing put between the two strands through the corner `a`, beyond the
opposite side, to the arcs of the flipped diagram with a crossing put between the strands at
`b` and at the dart after `c`. -/
theorem insEdge_lensRelabel (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (d : Fin (D.numCrossings + 1) × ZMod 4) :
    insEdge (D.flipTriangle a b c).edge b (D.rot c) (lensRelabel D a b c d) =
      lensRelabel D a b c (insEdge D.edge (D.opp b) (D.opp (D.rot c)) d) := by
  have hx : ∀ {p q : D.Dart}, p.1 ≠ q.1 → liftDart p ≠ liftDart q := fun h e =>
    h (congrArg Prod.fst (liftDart_injective e))
  have hF := flipTriangle_edge hab hbc hac h₁ h₂ h₃
  have hτ : ∀ z, D.trianglePerm a b c (triDart D a b c z) = triDart D a b c (triSwap z) :=
    trianglePerm_triDart hab hbc hac
  have hτs : ∀ z, (D.trianglePerm a b c).symm (triDart D a b c z) =
      triDart D a b c (triSwap z) := by
    intro z
    rw [Equiv.symm_apply_eq, hτ, triSwap_invol]
  have hea : D.edge a = D.rot c := by rw [← h₃, D.edge_edge]
  -- the arcs of the flipped diagram together with the arcs of the smoothing
  have hBF : ∀ d, insBase (D.flipTriangle a b c).edge d =
      liftMap (D.trianglePerm a b c) id (insBase D.edge
        (liftMap (D.trianglePerm a b c).symm id d)) := by
    intro d
    rcases exists_liftDart_or_last d with ⟨d', rfl⟩ | ⟨i, rfl⟩
    · rw [insBase_liftDart, liftMap_liftDart, insBase_liftDart, liftMap_liftDart, hF]
    · rw [insBase_last, liftMap_last, insBase_last, liftMap_last]
      rfl
  have hTT : ∀ d, liftMap (D.trianglePerm a b c) id
      (liftMap (D.trianglePerm a b c).symm id d) = d := by
    intro d
    rcases exists_liftDart_or_last d with ⟨d', rfl⟩ | ⟨i, rfl⟩
    · rw [liftMap_liftDart, liftMap_liftDart, Equiv.apply_symm_apply]
    · rw [liftMap_last, liftMap_last]
      rfl
  -- the sixteen darts
  have hμ := lensModelDart_injective hab hbc hac
  have du : liftDart (D.opp b) = lensModelDart D a b c (Sum.inl (1, 1)) :=
    congrArg liftDart (cornerDart_one D b).symm
  have dv : liftDart (D.opp (D.rot c)) = lensModelDart D a b c (Sum.inl (2, 2)) :=
    congrArg liftDart (cornerDart_two D c).symm
  have db : liftDart b = lensModelDart D a b c (Sum.inl (1, 3)) :=
    congrArg liftDart (cornerDart_three D b).symm
  have dc : liftDart (D.rot c) = lensModelDart D a b c (Sum.inl (2, 0)) :=
    congrArg liftDart (cornerDart_zero D c).symm
  have da : liftDart a = lensModelDart D a b c (Sum.inl (0, 3)) :=
    congrArg liftDart (cornerDart_three D a).symm
  have da' : liftDart (D.rot a) = lensModelDart D a b c (Sum.inl (0, 0)) :=
    congrArg liftDart (cornerDart_zero D a).symm
  have dq : ∀ i : ZMod 4, (Fin.last D.numCrossings, i) = lensModelDart D a b c (Sum.inr i) :=
    fun i => rfl
  have hTμ : ∀ z, liftMap (D.trianglePerm a b c).symm id (lensModelDart D a b c z) =
      lensModelDart D a b c (Sum.map triSwap id z) := by
    rintro (z | t)
    · change liftMap _ id (liftDart (triDart D a b c z)) = liftDart (triDart D a b c (triSwap z))
      rw [liftMap_liftDart, hτs]
    · change liftMap _ id (Fin.last D.numCrossings, t) = (Fin.last D.numCrossings, t)
      rw [liftMap_last]
      rfl
  -- the relabelling, between the exchanges of darts, is a product of two cycles of four darts
  have K : ∀ d, liftMap (D.trianglePerm a b c).symm id
      (swap (liftDart (D.rot c)) (Fin.last D.numCrossings, 2)
        (swap (liftDart b) (Fin.last D.numCrossings, 3)
          (lensRelabel D a b c (swap (liftDart (D.opp b)) (Fin.last D.numCrossings, 3)
            (swap (liftDart (D.opp (D.rot c))) (Fin.last D.numCrossings, 2) d))))) =
      swap (liftDart a) (liftDart (D.rot c)) (swap (liftDart a) (Fin.last D.numCrossings, 0)
        (swap (Fin.last D.numCrossings, 3) (liftDart (D.rot c))
          (swap (liftDart (D.rot a)) (liftDart b)
            (swap (liftDart (D.rot a)) (Fin.last D.numCrossings, 1)
              (swap (Fin.last D.numCrossings, 2) (liftDart b) d))))) := by
    intro d
    rw [du, dv, db, dc, da, da', dq 0, dq 1, dq 2, dq 3]
    by_cases hd : d ∈ Set.range (lensModelDart D a b c)
    · obtain ⟨z, rfl⟩ := hd
      simp only [hμ.swap_apply, lensRelabel_lensModelDart hab hbc hac, hTμ]
      exact congrArg (lensModelDart D a b c) (lensModel_key z)
    · have hsw : ∀ p q, swap (lensModelDart D a b c p) (lensModelDart D a b c q) d = d :=
        fun p q => swap_apply_of_ne_of_ne (fun h => hd ⟨p, h.symm⟩) (fun h => hd ⟨q, h.symm⟩)
      obtain ⟨d', rfl⟩ : ∃ d', liftDart d' = d := by
        rcases exists_liftDart_or_last d with ⟨d', rfl⟩ | ⟨i, rfl⟩
        · exact ⟨d', rfl⟩
        · exact absurd ⟨Sum.inr i, rfl⟩ hd
      have hd' : d' ∉ Set.range (triDart D a b c) := fun ⟨z, hz⟩ =>
        hd ⟨Sum.inl z, congrArg liftDart hz⟩
      have hd'' := mem_range_triDart.not.1 hd'
      have e1 : lensRelabel D a b c (liftDart d') = liftDart d' := by
        rw [lensRelabel_liftDart hab hac fun h => hd'' (Or.inl h),
          cornerExchange_of_ne (fun h => hd'' (Or.inr (Or.inl h)))
            fun h => hd'' (Or.inr (Or.inr h))]
      have e2 : liftMap (D.trianglePerm a b c).symm id (liftDart d') = liftDart d' := by
        rw [liftMap_liftDart, (Equiv.symm_apply_eq _).2 (trianglePerm_of_notMem d' hd').symm]
      rw [hsw, hsw, e1, hsw, hsw, e2, hsw, hsw, hsw, hsw, hsw, hsw]
  -- the arcs with the arcs of the smoothing commute with the two cycles
  have q03 : insBase D.edge (Fin.last D.numCrossings, 0) = (Fin.last D.numCrossings, 3) :=
    insBase_last D.edge 0
  have q12 : insBase D.edge (Fin.last D.numCrossings, 1) = (Fin.last D.numCrossings, 2) :=
    insBase_last D.edge 1
  have pa : insBase D.edge (liftDart a) = liftDart (D.rot c) := by rw [insBase_liftDart, hea]
  have pa' : insBase D.edge (liftDart (D.rot a)) = liftDart b := by rw [insBase_liftDart, h₁]
  have nac : liftDart a ≠ liftDart (D.rot c) := hx (q := D.rot c) hac
  have nab : liftDart (D.rot a) ≠ liftDart b := hx (p := D.rot a) hab
  have n03 : ((Fin.last D.numCrossings, 0) : Fin (D.numCrossings + 1) × ZMod 4) ≠
      (Fin.last D.numCrossings, 3) := last_ne_last (by decide)
  have n12 : ((Fin.last D.numCrossings, 1) : Fin (D.numCrossings + 1) × ZMod 4) ≠
      (Fin.last D.numCrossings, 2) := last_ne_last (by decide)
  have hBB := insBase_insBase D.edge_edge
  have C : ∀ d, insBase D.edge (swap (liftDart a) (liftDart (D.rot c))
      (swap (liftDart a) (Fin.last D.numCrossings, 0)
        (swap (Fin.last D.numCrossings, 3) (liftDart (D.rot c))
          (swap (liftDart (D.rot a)) (liftDart b)
            (swap (liftDart (D.rot a)) (Fin.last D.numCrossings, 1)
              (swap (Fin.last D.numCrossings, 2) (liftDart b) d)))))) =
      swap (liftDart a) (liftDart (D.rot c)) (swap (liftDart a) (Fin.last D.numCrossings, 0)
        (swap (Fin.last D.numCrossings, 3) (liftDart (D.rot c))
          (swap (liftDart (D.rot a)) (liftDart b)
            (swap (liftDart (D.rot a)) (Fin.last D.numCrossings, 1)
              (swap (Fin.last D.numCrossings, 2) (liftDart b) (insBase D.edge d)))))) := by
    intro d
    rw [apply_swap_comm_of_apply_eq hBB pa,
      apply_swap_swap_comm hBB pa q03 (liftDart_ne_last _ _) nac n03 (last_ne_liftDart _ _),
      apply_swap_comm_of_apply_eq hBB pa',
      apply_swap_swap_comm hBB pa' q12 (liftDart_ne_last _ _) nab n12 (last_ne_liftDart _ _)]
  -- the comparison of the arcs
  unfold insEdge rewire
  have hd₀ : d = swap (liftDart (D.opp b)) (Fin.last D.numCrossings, 3)
      (swap (liftDart (D.opp (D.rot c))) (Fin.last D.numCrossings, 2)
        (swap (liftDart (D.opp (D.rot c))) (Fin.last D.numCrossings, 2)
          (swap (liftDart (D.opp b)) (Fin.last D.numCrossings, 3) d))) := by
    rw [swap_apply_self, swap_apply_self]
  generalize swap (liftDart (D.opp (D.rot c))) (Fin.last D.numCrossings, 2)
    (swap (liftDart (D.opp b)) (Fin.last D.numCrossings, 3) d) = d₀ at hd₀ ⊢
  subst hd₀
  rw [hBF, K d₀, C, ← K (insBase D.edge d₀), hTT, swap_apply_self, swap_apply_self]

/-- The dart `b` and the dart after `c` lie at different crossings. -/
theorem ne_rot_of_fst_ne (hbc : b.1 ≠ c.1) : b ≠ D.rot c := fun h => by
  have h' : b.1 = (D.rot c).1 := congrArg Prod.fst h
  exact hbc h'

/-- **A crossing put in, before and after the move.**  Let `a`, `b`, `c` be the corners of a
triangular face at three different crossings, with `a` and `b` on over strands and `c` on an
under strand, or the other way round (`m = true`).  The diagram with a crossing put between the
two strands through the corner `a`, beyond the opposite side, is a relabelling of the flipped
diagram with a crossing put between the strands at `b` and at the dart after `c`: the new
crossing of one is the crossing of `a` of the other, and the crossings of `b` and `c` are
exchanged. -/
theorem isIsoVia_insertCrossing_flipTriangle (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) {m : Bool} (ha : D.isOver a = !m) (hb : D.isOver b = !m)
    (hc : D.isOver c = m) :
    (D.insertCrossing (D.opp b) (D.opp (D.rot c)) m (opp_ne_opp_rot hbc)
      (face_of_edge_rot h₂)).IsIsoVia
      ((D.flipTriangle a b c).insertCrossing b (D.rot c) m (ne_rot_of_fst_ne hbc)
        (flipTriangle_face hab hbc hac h₁ h₂ h₃))
      (lensCrossingPerm D a b c) (lensShift D a b c) := by
  have keyA : ∀ (i s : ZMod 4) (w m : Bool), (decide (s = 1 ∨ s = 3) == w) = !m →
      (decide (i + (s + 2) = 1 ∨ i + (s + 2) = 3) == w) = (decide (i = 1 ∨ i = 3) == m) := by
    decide
  have keyB : ∀ (j s : ZMod 4) (w m : Bool), (decide (s = 1 ∨ s = 3) == w) = !m →
      (decide (j + -s = 1 ∨ j + -s = 3) == m) = (decide (j = 1 ∨ j = 3) == w) := by
    decide
  have ha' : (decide (a.2 = 1 ∨ a.2 = 3) == D.oddOver a.1) = !m := by
    rw [← D.isOver_eq]
    exact ha
  have hov : D.isOver b ≠ D.isOver c := by
    rw [hb, hc]
    cases m <;> decide
  refine ⟨rfl, fun x i => insEdge_lensRelabel hab hbc hac h₁ h₂ h₃ (x, i), fun x i => ?_⟩
  change ((D.flipTriangle a b c).insertCrossing b (D.rot c) m (ne_rot_of_fst_ne hbc)
      (flipTriangle_face hab hbc hac h₁ h₂ h₃)).isOver (lensRelabel D a b c (x, i)) =
    (D.insertCrossing (D.opp b) (D.opp (D.rot c)) m (opp_ne_opp_rot hbc)
      (face_of_edge_rot h₂)).isOver (x, i)
  induction x using Fin.lastCases with
  | last =>
    rw [lensRelabel_last, insertCrossing_isOver_liftDart, insertCrossing_isOver_last]
    change D.isOver (a.1, i + (a.2 + 2)) = _
    rw [D.isOver_eq]
    exact keyA i a.2 _ m ha'
  | cast x =>
    by_cases hxa : x = a.1
    · subst hxa
      have e1 := lensRelabel_corner (D := D) hab hac i
      have e2 := insertCrossing_isOver_liftDart D (D.opp b) (D.opp (D.rot c)) m
        (opp_ne_opp_rot hbc) (face_of_edge_rot h₂) (a.1, i)
      rw [show ((a.1.castSucc, i) : Fin (D.numCrossings + 1) × ZMod 4) = liftDart (a.1, i) from rfl,
        e1, e2, insertCrossing_isOver_last, D.isOver_eq]
      exact keyB i a.2 _ m ha'
    · have e1 := lensRelabel_liftDart (D := D) hab hac (d := (x, i)) hxa
      have e2 := insertCrossing_isOver_liftDart D (D.opp b) (D.opp (D.rot c)) m
        (opp_ne_opp_rot hbc) (face_of_edge_rot h₂) (x, i)
      rw [show ((x.castSucc, i) : Fin (D.numCrossings + 1) × ZMod 4) = liftDart (x, i) from rfl,
        e1, e2, insertCrossing_isOver_liftDart]
      exact isOver_cornerExchange hbc hov (x, i)

/-- The relabelling of the crossings carries the crossing of `a` to the new crossing. -/
theorem lensCrossingPerm_corner (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) :
    lensCrossingPerm D a b c a.1.castSucc = Fin.last D.numCrossings := by
  unfold lensCrossingPerm
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun h => hab (Fin.castSucc_injective _ h))
    (fun h => hac (Fin.castSucc_injective _ h)), swap_apply_left]

/-- **Smoothing the lens of a triangle.**  Let `a`, `b`, `c` be the corners of a triangular face
at three different crossings, with `a` and `b` on over strands and `c` on an under strand, or the
other way round (`m = true`).  In the diagram with the two strands through the corner `a` pushed
across each other beyond the opposite side, smoothing the crossing of `a` and the last crossing
as the braid of the lens prescribes gives a relabelling of the diagram with the triangle
flipped. -/
theorem iso_lensSmoothed_lensOfTriangle (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    {m : Bool} (ha : D.isOver a = !m) (hb : D.isOver b = !m) (hc : D.isOver c = m)
    (hpq : Fin.last (D.numCrossings + 1) ≠ a.1.castSucc.castSucc) :
    (((D.lensOfTriangle b c m hbc h₂).resolve a.1.castSucc.castSucc m).resolve
      (unskip a.1.castSucc.castSucc (Fin.last (D.numCrossings + 1)) hpq) (!m)).Iso
      (D.flipTriangle a b c) := by
  rw [resolve_resolve_comm (D.lensOfTriangle b c m hbc h₂) hpq.symm m (!m)]
  have hI := insertCrossing_resolve_last
    (D.insertCrossing (D.opp b) (D.opp (D.rot c)) m (opp_ne_opp_rot hbc) (face_of_edge_rot h₂))
    (liftDart (D.opp b)) (liftDart (D.opp (D.rot c))) (!m)
    (fun h => opp_ne_opp_rot hbc (liftDart_inj.1 h))
    (D.insertCrossing_face (D.opp b) (D.opp (D.rot c)) m (opp_ne_opp_rot hbc)
      (face_of_edge_rot h₂))
  have iso2 := Iso.resolve hI (unskip (Fin.last (D.numCrossings + 1)) a.1.castSucc.castSucc
    hpq.symm) m
  have hp₁ : finCongr ((D.insertCrossing (D.opp b) (D.opp (D.rot c)) m (opp_ne_opp_rot hbc)
      (face_of_edge_rot h₂)).insertCrossing_resolve_numCrossings (liftDart (D.opp b))
      (liftDart (D.opp (D.rot c))) (!m) (fun h => opp_ne_opp_rot hbc (liftDart_inj.1 h))
      (D.insertCrossing_face (D.opp b) (D.opp (D.rot c)) m (opp_ne_opp_rot hbc)
        (face_of_edge_rot h₂)))
      (unskip (Fin.last (D.numCrossings + 1)) a.1.castSucc.castSucc hpq.symm) =
      a.1.castSucc := by
    apply Fin.ext
    exact (unskip_val (Fin.last (D.numCrossings + 1)) a.1.castSucc.castSucc hpq.symm).trans
      (if_pos a.1.castSucc.2)
  rw [hp₁] at iso2
  have hII := isIsoVia_insertCrossing_flipTriangle hab hbc hac h₁ h₂ h₃ ha hb hc
  have iso3 := Iso.resolve hII a.1.castSucc m
  rw [lensCrossingPerm_corner hab hac] at iso3
  have hIII := insertCrossing_resolve_last (D.flipTriangle a b c) b (D.rot c) m
    (ne_rot_of_fst_ne hbc) (flipTriangle_face hab hbc hac h₁ h₂ h₃)
  exact iso2.trans (iso3.trans ((iso_iff _ _).2 ⟨_, _, hIII⟩))

/-- **From a triangle to a lens.**  Let `a`, `b`, `c` be the corners of a triangular face of an
oriented diagram at three different crossings, with `a` and `b` on over strands and `c` on an
under strand, or the other way round (`m = true`).  A second Reidemeister move gives an oriented
diagram with a lens through which a strand passes, and smoothing the two crossings of the lens
as its braid prescribes gives a relabelling of the diagram with the triangle flipped. -/
theorem exists_isLensAt_of_triangle (o : D.Orientation) (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) {m : Bool} (ha : D.isOver a = !m) (hb : D.isOver b = !m)
    (hc : D.isOver c = m) :
    ∃ (B : Σ D : PD, D.Orientation) (τ : Bool × Bool) (a' : Fin 4 → B.1.Dart)
      (hpq : (a' 3).1 ≠ (a' 0).1),
      IsOrientedMove (.inr (.inl τ)) ⟨D, o⟩ B ∧ B.1.IsLensAt m a' ∧
      ((B.1.resolve (a' 0).1 m).resolve (unskip (a' 0).1 (a' 3).1 hpq) (!m)).Iso
        (D.flipTriangle a b c) := by
  obtain ⟨par, fp, hbig⟩ := exists_addsOrientedBigon_insertBigon (D := D) (x := D.opp b)
    (y := D.opp (D.rot c)) (ov := m) (hxy := opp_ne_opp_rot hbc) (hface := face_of_edge_rot h₂) o
  have hpq : Fin.last (D.numCrossings + 1) ≠ a.1.castSucc.castSucc :=
    (Fin.castSucc_ne_last _).symm
  exact ⟨⟨D.lensOfTriangle b c m hbc h₂, D.insertBigonOrientation (D.opp b) (D.opp (D.rot c)) m
      (opp_ne_opp_rot hbc) (face_of_edge_rot h₂) o⟩, (par, fp),
    ![liftDart (liftDart (D.opp a)), liftDart (liftDart (D.rot c)), liftDart (liftDart b),
      (Fin.last (D.numCrossings + 1), 0)], hpq, ⟨hbig, sameGenus _ _⟩,
    isLensAt_lensOfTriangle hab hbc hac h₁ h₂ h₃ ha hb hc,
    iso_lensSmoothed_lensOfTriangle hab hbc hac h₁ h₂ h₃ ha hb hc hpq⟩

/-- **The third Reidemeister move through a lens.**  If the oriented diagram `Y` is the oriented
diagram `X` with a strand moved across a crossing, then a second Reidemeister move on `X` gives
an oriented diagram `B` with a lens through which a strand passes (`Diagram.PD.IsLensAt`), and
smoothing the two crossings of the lens as its braid prescribes gives a relabelling of `Y`. -/
theorem FlipsOrientedTriangle.exists_isLensAt {tm tb mb : Bool} {X Y : Σ D : PD, D.Orientation}
    (h : FlipsOrientedTriangle tm tb mb X Y) :
    ∃ (B : Σ D : PD, D.Orientation) (τ : Bool × Bool) (mirror : Bool) (a : Fin 4 → B.1.Dart)
      (hpq : (a 3).1 ≠ (a 0).1),
      IsOrientedMove (.inr (.inl τ)) X B ∧ B.1.IsLensAt mirror a ∧
      ((B.1.resolve (a 0).1 mirror).resolve (unskip (a 0).1 (a 3).1 hpq) (!mirror)).Iso Y.1 := by
  obtain ⟨D, o⟩ := X
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, -, -, -, hl, e, r, he, ho, -⟩ := h
  have hiso : (D.flipTriangle a b c).Iso Y.1 :=
    (flipsAt_iff_iso hab hbc hac h₁ h₂ h₃).1 ⟨hl, e, r, he, ho⟩
  cases hb : D.isOver b
  · -- the strand at `b` is the bottom one: the triangle is named from `b`
    obtain ⟨B, τ, a', hpq, hmove, hlens, hsm⟩ := exists_isLensAt_of_triangle o hbc hac.symm
      hab.symm h₂ h₃ h₁ (m := true) hb hc ha
    have hrot : D.flipTriangle b c a = D.flipTriangle a b c := by
      change D.conjEdge (D.trianglePerm b c a) = D.conjEdge (D.trianglePerm a b c)
      rw [trianglePerm_rotate D hab hbc hac]
    rw [hrot] at hsm
    exact ⟨B, τ, true, a', hpq, hmove, hlens, hsm.trans hiso⟩
  · obtain ⟨B, τ, a', hpq, hmove, hlens, hsm⟩ := exists_isLensAt_of_triangle o hab hbc hac
      h₁ h₂ h₃ (m := false) ha hb hc
    exact ⟨B, τ, false, a', hpq, hmove, hlens, hsm.trans hiso⟩

end PD

end Diagram
