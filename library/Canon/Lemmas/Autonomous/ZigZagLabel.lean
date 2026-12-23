/-
A zig-zag of a wire with any label is pulled straight.
-/
import Canon.Lemmas.Autonomous.ZigZagStack

/-!
# A zig-zag of a wire with any label

A wire with any object variable and any winding number that turns back twice between the sides
`x = 0` and `x = 1` is planar isotopic to the straight wire with the same label.  For an odd
winding number the wire is directed from the right side to the left side: this is a zig-zag of
a wire of a dual object.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

/-- A zig-zag of a wire with any label is pulled straight.  Between the sides `x = 0` and
`x = 1`, let the points `p` and `q` lie on different sides of the height `0`, both less than one
unit away from it, with `q` to the left of `p`.  There are a diagram `Z` that consists of the
wire `w` through `(0, 0)`, `p`, `q` and `(1, 0)`, and a diagram `W` that consists of the straight
wire `w` between `(0, 0)` and `(1, 0)`, and the two are planar isotopic. -/
theorem exists_planarIsotopic_zz (w : S.Obj × ℤ) {p q : ℝ × ℝ} (hq₀ : 0 < q.1) (hqp : q.1 < p.1)
    (hp₁ : p.1 < 1) (hp : -1 < p.2) (hp' : p.2 < 1) (hq : -1 < q.2) (hq' : q.2 < 1)
    (hpq : (p.2 < 0 ∧ 0 < q.2) ∨ (q.2 < 0 ∧ 0 < p.2)) :
    ∃ Z W : Diagram S, Z.left = 0 ∧ Z.right = 1 ∧
      Z.edges = [mkEdge w (0, 0) p, zzMid w p q, mkEdge w q (1, 0)] ∧ Z.boxes = [] ∧
      Z.ins = [(0, w)] ∧ Z.outs = [(0, w)] ∧
      W.left = 0 ∧ W.right = 1 ∧ W.edges = [mkEdge w (0, 0) (1, 0)] ∧ W.boxes = [] ∧
      W.ins = [(0, w)] ∧ W.outs = [(0, w)] ∧ Z.PlanarIsotopic W := by
  have hc : canon 1 0 = 0 := by simp [canon]
  have hc' : canon 1 (([] : List (S.Obj × ℤ)).length) = 0 := hc
  have hh : hts ([w] : List (S.Obj × ℤ)) (canon 1) = [(0, w)] := by
    rw [hts, hc]
    rfl
  have h : ZZSOK 0 1 1 ([] : List (S.Obj × ℤ)).length p q := by
    refine ⟨⟨hq₀.trans hqp, hp₁, hq₀, hqp.trans hp₁, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> rw [hc']
    · exact hpq
    all_goals linarith
  -- the point to which `p` is moved: on its side of the wire, to the left of the other point
  obtain ⟨p', q', h', hlt, hside⟩ : ∃ p' q' : ℝ × ℝ,
      ZZSOK 0 1 1 ([] : List (S.Obj × ℤ)).length p' q' ∧ p'.1 < q'.1 ∧
        (p.2 < canon 1 ([] : List (S.Obj × ℤ)).length ↔
          p'.2 < canon 1 ([] : List (S.Obj × ℤ)).length) := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨(1 / 4, -1 / 2), (3 / 4, 1 / 2), ⟨⟨?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩,
        ?_, ?_⟩ <;> (try rw [hc']) <;> norm_num
      exact h1
    · refine ⟨(1 / 4, 1 / 2), (3 / 4, -1 / 2), ⟨⟨?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩,
        ?_, ?_⟩ <;> (try rw [hc']) <;> norm_num
      exact h2.le
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := h.data (S := S) w []
  have hS : StripOK 0 1 ([w] : List (S.Obj × ℤ)).length (canon 1) (canon 1) :=
    ⟨zero_lt_one, canon_decr 1 _, canon_decr 1 _⟩
  have e3 : (strip 0 1 ([] ++ w :: []) (canon 1) (canon 1) : Diagram S).edges =
      [mkEdge w (0, canon 1 0) (1, canon 1 0)] := strip_edges hS
  refine ⟨zzs 0 1 1 [] w [] p q, strip 0 1 ([] ++ w :: []) (canon 1) (canon 1), d1, d2,
    d3.trans ?_, d4, d5.trans hh, d6.trans hh, strip_left zero_lt_one, strip_right zero_lt_one,
    ?_, strip_boxes, (strip_ins hS).trans hh, (strip_outs hS).trans hh, ?_⟩
  · show [] ++ ([mkEdge w (0, canon 1 0) p, zzMid w p q, mkEdge w q (1, canon 1 0)] ++ []) = _
    rw [hc]
    rfl
  · rw [e3, hc]
  · -- the two points are moved until the first lies to the left of the second; then the wire
    -- does not turn back
    exact (IsoRel.trans (zzs_movesRel h h' hside w []).isoRel
      (zzs_isoRel_strip h' hlt w [])).planarIsotopic

end Diagram

end Autonomous
