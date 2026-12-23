/-
The relations of BMW for the values of Kauffman's invariant on the codes of closed networks.
-/
import Canon.Lemmas.BMWPlanar.ClosedValue
import Canon.Lemmas.BMWPlanar.Skein

/-!
# The relations of BMW for the values of closed networks

A closed network labelled by `R` and `Q` has a link diagram, read off by
`PlanarAlgebraB.BMW.diagramOfWord`, and the diagram has a value: the value
`LinkPoly.KauffmanDescent.value (-1) a x δ` of Kauffman's invariant of regular isotopy with the
parameters `a` and `x` of BMW and `δ = (a + a⁻¹) / x - 1`.  This file shows that these values
satisfy the relations (i) to (v) of BMW wherever the tangles of a relation are put between two
lists of slices that close them up: a half turn of a box relabels the diagram, `R` above or
beside `Q` is a second Reidemeister move, a box with two neighbouring end points joined is a
curl (for the two lower end points after a half turn of the box), relation (iv) is a third Reidemeister move, and relation (v) is Kauffman's relation
between the values at a crossing, at the changed crossing and at its two smoothings.

## Main results

* `PlanarAlgebraB.BMW.diagramOfWord_skein`: the four codes of relation (v).
* `PlanarAlgebraB.BMW.value_diagramOfWord_relation`: the values of the codes of closed networks
  satisfy every relation of BMW in every closed context.
-/

namespace PlanarAlgebraB

namespace BMW

open Diagram LinkPoly.KauffmanDescent Model

/-- **The four codes of Kauffman's relation** (relation (v)): the code of a closed network with
a box `R` has a crossing whose change gives the code of the network with the box `Q` in its
place, and whose two smoothings give the codes of the network without the box and of the network
with the cup above the cap in its place, up to relabellings. -/
theorem diagramOfWord_skein {s : Bool} {u v : List (Slice Label)} (i : ℕ)
    (h : Valid s 0 (u ++ [Slice.box i Label.R] ++ v) 0)
    (hQ : Valid s 0 (u ++ [Slice.box i Label.Q] ++ v) 0)
    (h0 : Valid s 0 (u ++ v) 0)
    (hinf : Valid s 0 (u ++ [Slice.cup i, Slice.cap i] ++ v) 0) :
    ∃ c : (diagramOfWord (u ++ [Slice.box i Label.R] ++ v)).Crossing,
      (switch (diagramOfWord (u ++ [Slice.box i Label.R] ++ v)) c).Iso
        (diagramOfWord (u ++ [Slice.box i Label.Q] ++ v)) ∧
      ((diagramOfWord (u ++ [Slice.box i Label.R] ++ v)).resolve c false).Iso
        (diagramOfWord (u ++ v)) ∧
      ((diagramOfWord (u ++ [Slice.box i Label.R] ++ v)).resolve c true).Iso
        (diagramOfWord (u ++ [Slice.cup i, Slice.cap i] ++ v)) := by
  obtain ⟨c, c', hu, hlv, hv⟩ := valid_middle h
  have hi : i + 2 ≤ c := hlv.1.1
  exact Presents.skein (ν := 1) (μ := 2)
    (admissible_inContext u v (nl := [(1, Slice.box i Label.R)]) (by simp) (by simp))
    (admissible_inContext u v (nl := [(0, Slice.cup i), (2, Slice.cap i)])
      (by simp [List.filterMap_cons]) (by simp))
    (by rw [length_row_nameFrom 16 hu]; exact hi)
    (presents_inContext u v (nl := [(1, Slice.box i Label.R)]) (by simp) (by simp) h)
    (presents_inContext u v (nl := [(1, Slice.box i Label.Q)]) (by simp) (by simp) hQ)
    (presents_append u v h0)
    (presents_inContext u v (nl := [(0, Slice.cup i), (2, Slice.cap i)])
      (by simp [List.filterMap_cons]) (by simp) hinf)

/-- A tangle put at its place between the two lists of slices of a context is a tangle. -/
theorem IsContext.valid {k c i j : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i j v)
    {t : List (Slice Label)} (ht : Valid false j t j) :
    Valid false k (u ++ t.map (Slice.shift i) ++ v) k :=
  (hc.1.append (valid_map_shift hc.2.2.1 hc.2.1 ht)).append hc.2.2.2

/-- The two lists of slices of a context make a tangle. -/
theorem IsContext.valid_append {k c i j : ℕ} {u v : List (Slice Label)}
    (hc : IsContext k u c i j v) : Valid false k (u ++ v) k :=
  hc.1.append hc.2.2.2

variable {K : Type*} [CommRing K] (a x : Kˣ)

/-- Relation (i), first half, for the values of closed networks: a half turn of a box. -/
theorem value_diagramOfWord_halfTurn (l : Label 2) {u v : List (Slice Label)} {c i : ℕ}
    (hc : IsContext 0 u c i 2 v) :
    value (-1) a (x : K) (BMWAlgebraB.delta a x) (diagramOfWord (u ++ [Slice.box i l] ++ v)) =
      value (-1) a (x : K) (BMWAlgebraB.delta a x)
        (diagramOfWord (u ++ (halfTurn l).map (Slice.shift i) ++ v)) := by
  have h : Valid false 0 (u ++ [Slice.box i l] ++ v) 0 :=
    hc.valid (t := [Slice.box 0 l]) (by cases l <;> decide)
  have h' := hc.valid (t := halfTurn l) (by cases l <;> decide)
  exact value_iso a x (isPlanar_diagramOfWord h) (diagramOfWord_halfTurn l i h h')

/-- Relation (i), second half, for the values of closed networks: two boxes with different
labels, one above the other, can be removed. -/
theorem value_diagramOfWord_box_box {l l' : Label 2} (hl : l ≠ l') {u v : List (Slice Label)}
    {c i : ℕ} (hc : IsContext 0 u c i 2 v) :
    value (-1) a (x : K) (BMWAlgebraB.delta a x)
        (diagramOfWord (u ++ [Slice.box i l, Slice.box i l'] ++ v)) =
      value (-1) a (x : K) (BMWAlgebraB.delta a x) (diagramOfWord (u ++ v)) := by
  have h : Valid false 0 (u ++ [Slice.box i l, Slice.box i l'] ++ v) 0 :=
    hc.valid (t := [Slice.box 0 l, Slice.box 0 l']) (by cases l <;> cases l' <;> decide)
  have h0 := hc.valid_append
  exact value_bigon a x (isPlanar_diagramOfWord h0) (isPlanar_diagramOfWord h)
    (diagramOfWord_box_box hl i h h0)

/-- Relation (ii) for the values of closed networks: two boxes with different labels side by
side, their inner end points joined, are the cup above the cap. -/
theorem value_diagramOfWord_beside {l l' : Label 2} (hl : l ≠ l') {u v : List (Slice Label)}
    {c i : ℕ} (hc : IsContext 0 u c i 2 v) :
    value (-1) a (x : K) (BMWAlgebraB.delta a x)
        (diagramOfWord (u ++ [Slice.cap (i + 1), Slice.box i l, Slice.box (i + 2) l',
          Slice.cup (i + 1)] ++ v)) =
      value (-1) a (x : K) (BMWAlgebraB.delta a x)
        (diagramOfWord (u ++ [Slice.cup i, Slice.cap i] ++ v)) := by
  have h : Valid false 0 (u ++ [Slice.cap (i + 1), Slice.box i l, Slice.box (i + 2) l',
      Slice.cup (i + 1)] ++ v) 0 :=
    hc.valid (t := [Slice.cap 1, Slice.box 0 l, Slice.box 2 l', Slice.cup 1])
      (by cases l <;> cases l' <;> decide)
  have h0 : Valid false 0 (u ++ [Slice.cup i, Slice.cap i] ++ v) 0 :=
    hc.valid (t := [Slice.cup 0, Slice.cap 0]) (by decide)
  exact value_bigon a x (isPlanar_diagramOfWord h0) (isPlanar_diagramOfWord h)
    (diagramOfWord_beside hl i h h0)

/-- Relation (iii) for the values of closed networks: a box with its two right end points
joined is `a` times a string for `R` and `a⁻¹` times a string for `Q`. -/
theorem value_diagramOfWord_curl_right (l : Label 2) {u v : List (Slice Label)} {c i : ℕ}
    (hc : IsContext 0 u c i 1 v) :
    value (-1) a (x : K) (BMWAlgebraB.delta a x)
        (diagramOfWord (u ++ [Slice.cap (i + 1), Slice.box i l, Slice.cup (i + 1)] ++ v)) =
      (if l = Label.R then (a : K) else ((a⁻¹ : Kˣ) : K)) *
        value (-1) a (x : K) (BMWAlgebraB.delta a x) (diagramOfWord (u ++ v)) := by
  have h : Valid false 0 (u ++ [Slice.cap (i + 1), Slice.box i l, Slice.cup (i + 1)] ++ v) 0 :=
    hc.valid (t := [Slice.cap 1, Slice.box 0 l, Slice.cup 1]) (by cases l <;> decide)
  have h0 := hc.valid_append
  rw [value_curl a x (isPlanar_diagramOfWord h0) (isPlanar_diagramOfWord h)
    (diagramOfWord_curl_right l i h h0)]
  cases l <;> rfl

/-- Relation (iii) for the values of closed networks: a box with its two upper end points
joined is `a` times a string for `Q` and `a⁻¹` times a string for `R`. -/
theorem value_diagramOfWord_curl_top (l : Label 2) {u v : List (Slice Label)} {c i : ℕ}
    (hc : IsContext 0 u c i 1 v) :
    value (-1) a (x : K) (BMWAlgebraB.delta a x)
        (diagramOfWord (u ++ [Slice.cap i, Slice.box i l, Slice.cup (i + 1)] ++ v)) =
      (if l = Label.Q then (a : K) else ((a⁻¹ : Kˣ) : K)) *
        value (-1) a (x : K) (BMWAlgebraB.delta a x) (diagramOfWord (u ++ v)) := by
  have h : Valid false 0 (u ++ [Slice.cap i, Slice.box i l, Slice.cup (i + 1)] ++ v) 0 :=
    hc.valid (t := [Slice.cap 0, Slice.box 0 l, Slice.cup 1]) (by cases l <;> decide)
  have h0 := hc.valid_append
  rw [value_curl a x (isPlanar_diagramOfWord h0) (isPlanar_diagramOfWord h)
    (diagramOfWord_curl_top l i h h0)]
  cases l <;> rfl

/-- Relation (iii) for the values of closed networks: a box with its two lower end points
joined is `a` times a string for `Q` and `a⁻¹` times a string for `R`.  A half turn of the box,
three height exchanges and a zigzag on each side turn it into the box with its two upper end
points joined. -/
theorem value_diagramOfWord_curl_bottom (l : Label 2) {u v : List (Slice Label)} {c i : ℕ}
    (hc : IsContext 0 u c i 1 v) :
    value (-1) a (x : K) (BMWAlgebraB.delta a x)
        (diagramOfWord (u ++ [Slice.cap (i + 1), Slice.box i l, Slice.cup i] ++ v)) =
      (if l = Label.Q then (a : K) else ((a⁻¹ : Kˣ) : K)) *
        value (-1) a (x : K) (BMWAlgebraB.delta a x) (diagramOfWord (u ++ v)) := by
  obtain ⟨hu, hi, hs, hv⟩ := hc
  have hc' : IsContext 0 (u ++ [Slice.cap (i + 1)]) (c + 2) i 2 (Slice.cup i :: v) :=
    ⟨hu.append ⟨hi, rfl⟩, Nat.add_le_add_right (Nat.le_of_succ_le hi) 2, hs,
      Nat.add_le_add_right (Nat.le_of_succ_le hi) 2, hv⟩
  have h1 := value_diagramOfWord_halfTurn a x l hc'
  have hm : IsotopicB false 0 0
      (u ++ [Slice.cap 1, Slice.cap 0, Slice.cap 1, Slice.box 2 l, Slice.cup 3, Slice.cup 2,
        Slice.cup 0].map (Slice.shift i) ++ v)
      (u ++ [Slice.cap 0, Slice.box 0 l, Slice.cup 1].map (Slice.shift i) ++ v) :=
    IsotopicB.context hu hi hs hv (isotopic_of_runMoves [Move.up 5, Move.up 4, Move.up 3,
      Move.del 2, Move.up 0, Move.up 1, Move.up 2, Move.del 3] (by cases l <;> decide)
      (by cases l <;> decide))
  have h2 := IsotopicB.eq_of_step
    (F := fun w => value (-1) a (x : K) (BMWAlgebraB.delta a x) (diagramOfWord w))
    (value_step a x) hm
  rw [← value_diagramOfWord_curl_top a x l ⟨hu, hi, hs, hv⟩]
  simp only [halfTurn, List.map_cons, List.map_nil, Slice.shift_cap, Slice.shift_cup,
    Slice.shift_box, Nat.add_zero, List.append_assoc, List.cons_append, List.nil_append]
    at h1 h2 ⊢
  exact h1.trans h2

/-- Relation (iv) for the values of closed networks. -/
theorem value_diagramOfWord_triangle {u v : List (Slice Label)} {c i : ℕ}
    (hc : IsContext 0 u c i 3 v) :
    value (-1) a (x : K) (BMWAlgebraB.delta a x)
        (diagramOfWord (u ++ (Slice.box 0 Label.Q :: (placeWord Label.Q 1 ++
          [Slice.box 0 Label.R])).map (Slice.shift i) ++ v)) =
      value (-1) a (x : K) (BMWAlgebraB.delta a x)
        (diagramOfWord (u ++ (placeWord Label.Q 1 ++
          Slice.box 0 Label.R :: placeWord Label.R 1).map (Slice.shift i) ++ v)) := by
  have h := hc.valid
    (t := Slice.box 0 Label.Q :: (placeWord Label.Q 1 ++ [Slice.box 0 Label.R])) (by decide)
  have h' := hc.valid
    (t := placeWord Label.Q 1 ++ Slice.box 0 Label.R :: placeWord Label.R 1) (by decide)
  exact value_omega3 a x (isPlanar_diagramOfWord h) (isPlanar_diagramOfWord h')
    (diagramOfWord_triangle i h h')

/-- Relation (v) for the values of closed networks: the values at `R` and at `Q` add up to `x`
times the sum of the values at the two straight strings and at the cup above the cap. -/
theorem value_diagramOfWord_skein {u v : List (Slice Label)} {c i : ℕ}
    (hc : IsContext 0 u c i 2 v) :
    value (-1) a (x : K) (BMWAlgebraB.delta a x)
          (diagramOfWord (u ++ [Slice.box i Label.R] ++ v)) +
        value (-1) a (x : K) (BMWAlgebraB.delta a x)
          (diagramOfWord (u ++ [Slice.box i Label.Q] ++ v)) =
      (x : K) * (value (-1) a (x : K) (BMWAlgebraB.delta a x) (diagramOfWord (u ++ v)) +
        value (-1) a (x : K) (BMWAlgebraB.delta a x)
          (diagramOfWord (u ++ [Slice.cup i, Slice.cap i] ++ v))) := by
  have h : Valid false 0 (u ++ [Slice.box i Label.R] ++ v) 0 :=
    hc.valid (t := [Slice.box 0 Label.R]) (by decide)
  have hQ : Valid false 0 (u ++ [Slice.box i Label.Q] ++ v) 0 :=
    hc.valid (t := [Slice.box 0 Label.Q]) (by decide)
  have h0 := hc.valid_append
  have hinf : Valid false 0 (u ++ [Slice.cup i, Slice.cap i] ++ v) 0 :=
    hc.valid (t := [Slice.cup 0, Slice.cap 0]) (by decide)
  have hD := isPlanar_diagramOfWord h
  obtain ⟨cr, h1, h2, h3⟩ := diagramOfWord_skein i h hQ h0 hinf
  rw [← value_iso a x (switch_isPlanar hD cr) h1, ← value_iso a x (hD.resolve cr false) h2,
    ← value_iso a x (hD.resolve cr true) h3]
  exact value_skein a x hD cr

variable {F : List (Slice Label) → K} {u v t t' : List (Slice Label)} {i : ℕ} {r : K}

/-- A relation with two tangles, in a context. -/
private theorem sum_eq_zero_of_eq
    (h : F (u ++ t.map (Slice.shift i) ++ v) = F (u ++ t'.map (Slice.shift i) ++ v)) :
    ([((1 : K), t), (-1, t')].map fun cw => cw.1 * F (u ++ cw.2.map (Slice.shift i) ++ v)).sum =
      0 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h]
  ring

/-- A relation between a tangle and a multiple of the straight strings, in a context. -/
private theorem sum_eq_zero_of_eq_mul (h : F (u ++ t.map (Slice.shift i) ++ v) = r * F (u ++ v)) :
    ([((1 : K), t), (-r, [])].map fun cw => cw.1 * F (u ++ cw.2.map (Slice.shift i) ++ v)).sum =
      0 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.append_nil]
  rw [h]
  ring

/-- A relation between the sum of two tangles and a multiple of the sum of the straight strings
and a third tangle, in a context. -/
private theorem sum_eq_zero_of_add_eq_mul {t'' : List (Slice Label)}
    (h : F (u ++ t.map (Slice.shift i) ++ v) + F (u ++ t'.map (Slice.shift i) ++ v) =
      r * (F (u ++ v) + F (u ++ t''.map (Slice.shift i) ++ v))) :
    ([((1 : K), t), (1, t'), (-r, []), (-r, t'')].map fun cw =>
      cw.1 * F (u ++ cw.2.map (Slice.shift i) ++ v)).sum = 0 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.append_nil]
  linear_combination h

/-- **The relations of BMW for the values of closed networks.**  For every relation of BMW, put
between two lists of slices that close it up, the values of the codes of the closed networks
satisfy the relation. -/
theorem value_diagramOfWord_relation :
    ∀ p ∈ relationList a x, ∀ (u v : List (Slice Label)) (i c : ℕ),
      IsContext 0 u c i p.1 v →
      (p.2.map fun cw => cw.1 *
        value (-1) a (x : K) (BMWAlgebraB.delta a x)
          (diagramOfWord (u ++ cw.2.map (Slice.shift i) ++ v))).sum = 0 := by
  intro p hp u v i c hc
  let F : List (Slice Label) → K := fun w =>
    value (-1) a (x : K) (BMWAlgebraB.delta a x) (diagramOfWord w)
  simp only [relationList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sum_eq_zero_of_eq (F := F) (value_diagramOfWord_halfTurn a x Label.R hc)
  · exact sum_eq_zero_of_eq (F := F) (value_diagramOfWord_halfTurn a x Label.Q hc)
  · exact sum_eq_zero_of_eq_mul (F := F) (r := 1) ((one_mul (F (u ++ v))).symm ▸
      value_diagramOfWord_box_box a x (l := Label.R) (l' := Label.Q) (by decide) hc)
  · exact sum_eq_zero_of_eq_mul (F := F) (r := 1) ((one_mul (F (u ++ v))).symm ▸
      value_diagramOfWord_box_box a x (l := Label.Q) (l' := Label.R) (by decide) hc)
  · exact sum_eq_zero_of_eq (F := F)
      (value_diagramOfWord_beside a x (l := Label.R) (l' := Label.Q) (by decide) hc)
  · exact sum_eq_zero_of_eq (F := F)
      (value_diagramOfWord_beside a x (l := Label.Q) (l' := Label.R) (by decide) hc)
  · exact sum_eq_zero_of_eq_mul (F := F) (value_diagramOfWord_curl_right a x Label.R hc)
  · exact sum_eq_zero_of_eq_mul (F := F) (value_diagramOfWord_curl_bottom a x Label.Q hc)
  · exact sum_eq_zero_of_eq_mul (F := F) (value_diagramOfWord_curl_right a x Label.Q hc)
  · exact sum_eq_zero_of_eq_mul (F := F) (value_diagramOfWord_curl_bottom a x Label.R hc)
  · exact sum_eq_zero_of_eq (F := F) (value_diagramOfWord_triangle a x hc)
  · exact sum_eq_zero_of_add_eq_mul (F := F) (value_diagramOfWord_skein a x hc)

end BMW

end PlanarAlgebraB
