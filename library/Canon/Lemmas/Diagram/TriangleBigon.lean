/-
A triangle moved by way of the triangle that a bigon beyond one of its sides makes.
-/
import Canon.Lemmas.Diagram.LensFlip
import Canon.Lemmas.Goeritz.Triangle

/-!
# A triangle and the triangle beyond one of its sides

Let `a`, `b`, `c` be the corners of a triangular face of an oriented diagram `D`.  Beyond the
side from the dart after `b` to `c` the two strands through the corner `a` are pushed across each
other, keeping their layers.  The diagram `B` so obtained has a triangular face on the other side
of that side of the first one: its corners lie at the crossings of `c` and `b` and at the nearer
new crossing, whose sign is opposite to that of the crossing of `a`.  Moving the third strand
across this triangle gives the diagram `D` with the triangle flipped and with a bigon put in
between the same two strands, on the other side of the third one.

## Main definitions

* `Diagram.PD.fiveDart`: the model of the twenty darts at the five crossings involved.
* `Diagram.PD.sideRelabel`: the relabelling between the two diagrams with five crossings.

## Main results

* `Diagram.PD.insEdge_sideRelabel`: the comparison of the arcs.
* `Diagram.PD.exists_sideTriangle`: the triangle beyond the side and the comparison of the
  oriented diagrams.
-/

open Equiv

namespace Diagram

/-- Lifting a rewired pairing to a code with one more crossing rewires the lifted pairing at the
lifted darts. -/
theorem insBase_rewire {n : ℕ} (B : Fin n × ZMod 4 → Fin n × ZMod 4)
    (x y q₂ q₃ : Fin n × ZMod 4) (d : Fin (n + 1) × ZMod 4) :
    insBase (rewire B x y q₂ q₃) d =
      rewire (insBase B) (liftDart x) (liftDart y) (liftDart q₂) (liftDart q₃) d := by
  rcases exists_liftDart_or_last d with ⟨d', rfl⟩ | ⟨i, rfl⟩
  · unfold rewire
    rw [insBase_liftDart]
    simp only [liftDart_injective.swap_apply, insBase_liftDart]
  · unfold rewire
    simp only [insBase_last, swap_apply_of_ne_of_ne (last_ne_liftDart _ _) (last_ne_liftDart _ _)]

namespace PD

open Goeritz

variable {D : PD} {a b c : D.Dart}

/-- The twenty darts at the corners `a`, `b`, `c` of a triangle and at two new crossings, the
last but one and the last: the position `(k, t)` with `k ≤ 2` stands for the dart `t` quarter
turns after the `k`-th corner, and `(3, t)`, `(4, t)` for the darts of the new crossings. -/
def fiveDart (D : PD) (a b c : D.Dart) (z : Fin 5 × ZMod 4) :
    Fin (D.numCrossings + 1 + 1) × ZMod 4 :=
  (![a.1.castSucc.castSucc, b.1.castSucc.castSucc, c.1.castSucc.castSucc,
      (Fin.last D.numCrossings).castSucc, Fin.last (D.numCrossings + 1)] z.1,
    ![a.2, b.2, c.2, 0, 0] z.1 + z.2)

/-- A position at a corner stands for a dart of the given diagram. -/
theorem fiveDart_castSucc (k : Fin 3) (t : ZMod 4) :
    fiveDart D a b c (k.castSucc.castSucc, t) = liftDart (liftDart (triDart D a b c (k, t))) := by
  fin_cases k <;> rfl

/-- The positions at the last crossing but one. -/
theorem fiveDart_three (t : ZMod 4) :
    fiveDart D a b c (3, t) = liftDart (Fin.last D.numCrossings, t) :=
  Prod.ext rfl (zero_add t)

/-- The positions at the last crossing. -/
theorem fiveDart_four (t : ZMod 4) :
    fiveDart D a b c (4, t) = (Fin.last (D.numCrossings + 1), t) :=
  Prod.ext rfl (zero_add t)

/-- A dart some quarter turns after a position. -/
theorem fiveDart_add (z : Fin 5 × ZMod 4) (t : ZMod 4) :
    ((fiveDart D a b c z).1, (fiveDart D a b c z).2 + t) =
      fiveDart D a b c (z.1, z.2 + t) :=
  Prod.ext rfl (add_assoc _ _ _)

/-- The twenty darts are different. -/
theorem fiveDart_injective (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) :
    Function.Injective (fiveDart D a b c) := by
  have h3 := triDart_injective (D := D) hab hbc hac
  have cases5 : ∀ k : Fin 5, (∃ j : Fin 3, k = j.castSucc.castSucc) ∨ k = 3 ∨ k = 4 := by decide
  rintro ⟨k, t⟩ ⟨k', t'⟩ h
  rcases cases5 k with ⟨j, rfl⟩ | rfl | rfl <;> rcases cases5 k' with ⟨j', rfl⟩ | rfl | rfl <;>
    simp only [fiveDart_castSucc, fiveDart_three, fiveDart_four] at h
  · have h' := h3 (liftDart_injective (liftDart_injective h))
    exact congrArg (fun p : Fin 3 × ZMod 4 => (p.1.castSucc.castSucc, p.2)) h'
  · exact absurd (liftDart_injective h) (liftDart_ne_last _ _)
  · exact absurd h (liftDart_ne_last _ _)
  · exact absurd (liftDart_injective h) (last_ne_liftDart _ _)
  · exact congrArg (fun p : Fin (D.numCrossings + 1) × ZMod 4 => ((3 : Fin 5), p.2))
      (liftDart_injective h)
  · exact absurd h (liftDart_ne_last _ _)
  · exact absurd h (last_ne_liftDart _ _)
  · exact absurd h (last_ne_liftDart _ _)
  · exact congrArg (fun p : Fin (D.numCrossings + 1 + 1) × ZMod 4 => ((4 : Fin 5), p.2)) h

/-- A dart that is none of the twenty comes from a dart of the given diagram at a crossing other
than the three corners. -/
theorem exists_of_notMem_range_fiveDart {d : Fin (D.numCrossings + 1 + 1) × ZMod 4}
    (hd : d ∉ Set.range (fiveDart D a b c)) :
    ∃ d' : D.Dart, d = liftDart (liftDart d') ∧ d' ∉ Set.range (triDart D a b c) := by
  rcases exists_liftDart_or_last d with ⟨d₁, rfl⟩ | ⟨i, rfl⟩
  · rcases exists_liftDart_or_last d₁ with ⟨d', rfl⟩ | ⟨i, rfl⟩
    · refine ⟨d', rfl, ?_⟩
      rintro ⟨⟨j, t⟩, rfl⟩
      exact hd ⟨_, fiveDart_castSucc j t⟩
    · exact absurd ⟨_, fiveDart_three i⟩ hd
  · exact absurd ⟨_, fiveDart_four i⟩ hd

/-- An involution `E` and a map `K` commute when `K` moves only model points, as `k` does on the
model, and there a set of inner points is paired by `E` as by `ι`, `k` commuting with `ι` on them
and fixing every other model point. -/
theorem apply_comm_of_model {α β : Type*} {μ : β → α} {E K : α → α}
    (hE : ∀ d, E (E d) = d) {k ι : β → β} {inner : β → Bool} (hK : ∀ z, K (μ z) = μ (k z))
    (hK' : ∀ d, d ∉ Set.range μ → K d = d) (hι : ∀ z, inner z = true → E (μ z) = μ (ι z))
    (hk : ∀ z, (inner z = true → inner (ι z) = true ∧ inner (k z) = true ∧ ι (k z) = k (ι z)) ∧
      (inner z = false → k z = z)) (d : α) : E (K d) = K (E d) := by
  have fix : ∀ u, (∀ z, inner z = true → u ≠ μ z) → K u = u := by
    intro u hu
    by_cases hmem : u ∈ Set.range μ
    · obtain ⟨z, rfl⟩ := hmem
      cases hz : inner z
      · rw [hK, (hk z).2 hz]
      · exact absurd rfl (hu z hz)
    · exact hK' u hmem
  by_cases hd : ∃ z, inner z = true ∧ d = μ z
  · obtain ⟨z, hz, rfl⟩ := hd
    rw [hK, hι _ ((hk z).1 hz).2.1, hι z hz, hK, ((hk z).1 hz).2.2]
  · simp only [not_exists, not_and] at hd
    rw [fix d hd]
    refine (fix _ fun z hz h => ?_).symm
    exact hd (ι z) ((hk z).1 hz).1 (by rw [← hι z hz, ← h, hE])

/-- The relabelling of the five crossings on the model: the crossing of the first corner and the
last crossing but one are exchanged, and the latter and the last crossing make a half turn. -/
def sideModelRelabel (z : Fin 5 × ZMod 4) : Fin 5 × ZMod 4 :=
  if z.1 = 0 then (3, z.2) else if z.1 = 3 then (0, z.2 + 2) else
    if z.1 = 4 then (4, z.2 + 2) else z

/-- The exchange of passages at the triangle beyond the side, on the model. -/
def sideModelSwap : Perm (Fin 5 × ZMod 4) :=
  swap (2, 0) (1, 3) * swap (2, 2) (1, 1) * swap (1, 2) (4, 2) * swap (1, 0) (4, 0) *
    swap (4, 1) (2, 1) * swap (4, 3) (2, 3)

/-- The exchange of passages at the given triangle, on the model. -/
def sideModelTriSwap : Perm (Fin 5 × ZMod 4) :=
  swap (0, 1) (1, 2) * swap (0, 3) (1, 0) * swap (1, 1) (2, 2) * swap (1, 3) (2, 0) *
    swap (2, 1) (0, 2) * swap (2, 3) (0, 0)

/-- The darts of the model that are paired inside it: the sides of the triangle and the arcs of
the smoothings of the two new crossings. -/
def sideModelInner (z : Fin 5 × ZMod 4) : Bool :=
  decide (z.1 = 3 ∨ z.1 = 4 ∨ z.2 = 0 ∨ z.2 = 1)

/-- The pairing of the inner darts of the model. -/
def sideModelPair (z : Fin 5 × ZMod 4) : Fin 5 × ZMod 4 :=
  if z.1 = 3 ∨ z.1 = 4 then (z.1, 3 - z.2)
  else if z.2 = 1 then (if z.1 = 0 then 1 else if z.1 = 1 then 2 else 0, 0)
  else (if z.1 = 0 then 2 else if z.1 = 1 then 0 else 1, 1)

/-- The map of the model behind `Diagram.PD.insEdge_sideRelabel`. -/
def sideModelKey (z : Fin 5 × ZMod 4) : Fin 5 × ZMod 4 :=
  sideModelTriSwap (swap (2, 1) (3, 2) (swap (1, 0) (3, 3) (swap (2, 1) (4, 2)
    (swap (1, 0) (4, 3) (sideModelRelabel (sideModelSwap (swap (1, 2) (4, 3)
      (swap (2, 3) (4, 2) (swap (1, 2) (3, 3) (swap (2, 3) (3, 2) z))))))))))

/-- The map of the model commutes with the pairing of the inner darts and fixes the others. -/
theorem sideModelKey_comm : ∀ z : Fin 5 × ZMod 4,
    (sideModelInner z = true → sideModelInner (sideModelPair z) = true ∧
      sideModelInner (sideModelKey z) = true ∧
        sideModelPair (sideModelKey z) = sideModelKey (sideModelPair z)) ∧
      (sideModelInner z = false → sideModelKey z = z) := by
  decide +kernel

/-- The relabelling of the crossings: the crossing of `a` and the last crossing but one are
exchanged. -/
def sidePerm (D : PD) (a : D.Dart) : Perm (Fin (D.numCrossings + 1 + 1)) :=
  swap a.1.castSucc.castSucc (Fin.last D.numCrossings).castSucc

/-- The rotations of the labels that go with `Diagram.PD.sidePerm`. -/
def sideShift (D : PD) (a : D.Dart) (x : Fin (D.numCrossings + 1 + 1)) : ZMod 4 :=
  if x = Fin.last (D.numCrossings + 1) then 2
  else if x = (Fin.last D.numCrossings).castSucc then a.2 + 2
  else if x = a.1.castSucc.castSucc then -a.2 else 0

/-- The relabelling of the darts given by `Diagram.PD.sidePerm` and `Diagram.PD.sideShift`. -/
def sideRelabel (D : PD) (a : D.Dart) (d : Fin (D.numCrossings + 1 + 1) × ZMod 4) :
    Fin (D.numCrossings + 1 + 1) × ZMod 4 :=
  (sidePerm D a d.1, d.2 + sideShift D a d.1)

/-- The relabelling on the darts of the given diagram away from the crossing of `a`. -/
theorem sideRelabel_liftDart {d : D.Dart} (h : d.1 ≠ a.1) :
    sideRelabel D a (liftDart (liftDart d)) = liftDart (liftDart d) := by
  have n1 : d.1.castSucc.castSucc ≠ a.1.castSucc.castSucc := fun e =>
    h (Fin.castSucc_injective _ (Fin.castSucc_injective _ e))
  have n2 : d.1.castSucc.castSucc ≠ (Fin.last D.numCrossings).castSucc := fun e =>
    Fin.castSucc_ne_last _ (Fin.castSucc_injective _ e)
  unfold sideRelabel sidePerm sideShift liftDart
  simp only [if_neg (Fin.castSucc_ne_last _), if_neg n2, if_neg n1,
    swap_apply_of_ne_of_ne n1 n2, add_zero]

/-- The relabelling on the twenty darts. -/
theorem sideRelabel_fiveDart (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (z : Fin 5 × ZMod 4) :
    sideRelabel D a (fiveDart D a b c z) = fiveDart D a b c (sideModelRelabel z) := by
  obtain ⟨k, t⟩ := z
  have n03 : a.1.castSucc.castSucc ≠ (Fin.last D.numCrossings).castSucc := fun e =>
    Fin.castSucc_ne_last _ (Fin.castSucc_injective _ e)
  fin_cases k
  · refine Prod.ext (swap_apply_left _ _) ?_
    change a.2 + t + sideShift D a a.1.castSucc.castSucc = 0 + t
    rw [sideShift, if_neg (Fin.castSucc_ne_last _), if_neg n03, if_pos rfl]
    ring
  · exact sideRelabel_liftDart (d := (b.1, b.2 + t)) hab.symm
  · exact sideRelabel_liftDart (d := (c.1, c.2 + t)) hac.symm
  · refine Prod.ext (swap_apply_right _ _) ?_
    change 0 + t + sideShift D a (Fin.last D.numCrossings).castSucc = a.2 + (t + 2)
    rw [sideShift, if_neg (Fin.castSucc_ne_last _), if_pos rfl]
    ring
  · refine Prod.ext (swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
      (Fin.castSucc_ne_last _).symm) ?_
    change 0 + t + sideShift D a (Fin.last (D.numCrossings + 1)) = 0 + (t + 2)
    rw [sideShift, if_pos rfl]
    exact add_assoc _ _ _

/-- A dart at the crossing of the first corner is among the twelve darts of the triangle. -/
theorem mem_range_triDart_of_fst {d : D.Dart} (h : d.1 = a.1) :
    d ∈ Set.range (triDart D a b c) :=
  ⟨(0, d.2 - a.2), Prod.ext h.symm (add_sub_cancel a.2 d.2)⟩

/-- The exchange of passages at the given triangle, on the codes with two more crossings. -/
abbrev liftTriangle (D : PD) (a b c : D.Dart) :
    Fin (D.numCrossings + 1 + 1) × ZMod 4 → Fin (D.numCrossings + 1 + 1) × ZMod 4 :=
  liftMap (liftMap (D.trianglePerm a b c) id) id

/-- Every position is at a corner or at one of the two new crossings. -/
theorem sideModel_cases :
    ∀ k : Fin 5, (∃ j : Fin 3, k = j.castSucc.castSucc) ∨ k = 3 ∨ k = 4 := by
  decide

/-- The exchange at the given triangle, on the twenty darts. -/
theorem liftTriangle_fiveDart (h : Function.Injective (triDart D a b c)) (z : Fin 5 × ZMod 4) :
    liftTriangle D a b c (fiveDart D a b c z) = fiveDart D a b c (sideModelTriSwap z) := by
  have e3 : ∀ t, sideModelTriSwap (3, t) = (3, t) := by decide +kernel
  have e4 : ∀ t, sideModelTriSwap (4, t) = (4, t) := by decide +kernel
  have e : ∀ (j : Fin 3) (t : ZMod 4), sideModelTriSwap (j.castSucc.castSucc, t) =
      ((triSwap (j, t)).1.castSucc.castSucc, (triSwap (j, t)).2) := by decide +kernel
  obtain ⟨k, t⟩ := z
  rcases sideModel_cases k with ⟨j, rfl⟩ | rfl | rfl
  · rw [e, fiveDart_castSucc, fiveDart_castSucc, liftTriangle, liftMap_liftDart, liftMap_liftDart,
      trianglePerm_triDart h]
  · rw [e3, fiveDart_three, liftTriangle, liftMap_liftDart, liftMap_last, id_eq]
  · rw [e4, fiveDart_four, liftTriangle, liftMap_last, id_eq]

/-- The exchange at the given triangle fixes every other dart. -/
theorem liftTriangle_of_notMem {d : Fin (D.numCrossings + 1 + 1) × ZMod 4}
    (hd : d ∉ Set.range (fiveDart D a b c)) : liftTriangle D a b c d = d := by
  obtain ⟨d', rfl, hd'⟩ := exists_of_notMem_range_fiveDart hd
  rw [liftTriangle, liftMap_liftDart, liftMap_liftDart, trianglePerm_of_notMem hd']

/-- The exchange at the given triangle is an involution. -/
theorem liftTriangle_liftTriangle (h : Function.Injective (triDart D a b c))
    (d : Fin (D.numCrossings + 1 + 1) × ZMod 4) :
    liftTriangle D a b c (liftTriangle D a b c d) = d := by
  unfold liftTriangle
  rcases exists_liftDart_or_last d with ⟨d₁, rfl⟩ | ⟨i, rfl⟩
  · rcases exists_liftDart_or_last d₁ with ⟨d', rfl⟩ | ⟨i, rfl⟩
    · simp only [liftMap_liftDart, trianglePerm_trianglePerm h]
    · simp only [liftMap_liftDart, liftMap_last, id_eq]
  · simp only [liftMap_last, id_eq]

/-- The arcs of the flipped diagram with two more crossings, before they are rewired. -/
theorem insBase_insBase_flipTriangle (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (d : Fin (D.numCrossings + 1 + 1) × ZMod 4) :
    insBase (insBase (D.flipTriangle a b c).edge) d =
      liftTriangle D a b c (insBase (insBase D.edge) (liftTriangle D a b c d)) := by
  have h := triDart_injective (D := D) hab hbc hac
  have hF : (D.flipTriangle a b c).edge =
      fun d => D.trianglePerm a b c (D.edge (D.trianglePerm a b c d)) := by
    funext d
    rw [flipTriangle_edge hab hbc hac h₁ h₂ h₃, trianglePerm_symm_apply h]
  rw [hF]
  unfold liftTriangle
  rcases exists_liftDart_or_last d with ⟨d₁, rfl⟩ | ⟨i, rfl⟩
  · rcases exists_liftDart_or_last d₁ with ⟨d', rfl⟩ | ⟨i, rfl⟩
    · simp only [liftMap_liftDart, insBase_liftDart]
    · simp only [liftMap_liftDart, insBase_liftDart, liftMap_last, insBase_last, id_eq]
  · simp only [liftMap_last, insBase_last, id_eq]

/-- The arcs along the sides and of the two smoothings, on the twenty darts. -/
theorem insBase_insBase_fiveDart (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) (z : Fin 5 × ZMod 4) (hz : sideModelInner z = true) :
    insBase (insBase D.edge) (fiveDart D a b c z) = fiveDart D a b c (sideModelPair z) := by
  have hin : ∀ (j : Fin 3) (t : ZMod 4), sideModelInner (j.castSucc.castSucc, t) = true →
      (t = 0 ∨ t = 1) := by decide +kernel
  have e : ∀ (j : Fin 3) (t : ZMod 4), t = 0 ∨ t = 1 → sideModelPair (j.castSucc.castSucc, t) =
      ((triEdge (j, t)).1.castSucc.castSucc, (triEdge (j, t)).2) := by decide +kernel
  have e3 : ∀ t, sideModelPair (3, t) = (3, 3 - t) := by decide +kernel
  have e4 : ∀ t, sideModelPair (4, t) = (4, 3 - t) := by decide +kernel
  obtain ⟨k, t⟩ := z
  rcases sideModel_cases k with ⟨j, rfl⟩ | rfl | rfl
  · rw [e j t (hin j t hz), fiveDart_castSucc, fiveDart_castSucc, insBase_liftDart,
      insBase_liftDart, pair_triDart D.edge_edge h₁ h₂ h₃ (j, t) (hin j t hz)]
  · rw [e3, fiveDart_three, fiveDart_three, insBase_liftDart, insBase_last]
  · rw [e4, fiveDart_four, fiveDart_four, insBase_last]

/-- The arcs with two crossings put in, as a pairing rewired twice. -/
theorem insEdge_insEdge_eq_rewire {n : ℕ} (e : Fin n × ZMod 4 → Fin n × ZMod 4)
    (x y : Fin n × ZMod 4) (d : Fin (n + 1 + 1) × ZMod 4) :
    insEdge (insEdge e x y) (liftDart x) (liftDart y) d =
      rewire (rewire (insBase (insBase e)) (liftDart (liftDart x)) (liftDart (liftDart y))
          (liftDart (Fin.last n, 2)) (liftDart (Fin.last n, 3)))
        (liftDart (liftDart x)) (liftDart (liftDart y)) (Fin.last (n + 1), 2) (Fin.last (n + 1), 3)
        d := by
  have h : insBase (insEdge e x y) = rewire (insBase (insBase e)) (liftDart (liftDart x))
      (liftDart (liftDart y)) (liftDart (Fin.last n, 2)) (liftDart (Fin.last n, 3)) :=
    funext fun d' => insBase_rewire _ _ _ _ _ _
  change rewire (insBase (insEdge e x y)) _ _ _ _ d = _
  rw [h]

/-- **The arcs on the two sides of the move.**  Let `T` exchange the darts of the twenty as the
triangle beyond the side does, and fix all other darts.  The relabelling after `T` carries the
arcs of `D` with the two strands through `a` pushed across each other beyond the opposite side
to the arcs of the flipped diagram with the same two strands pushed across each other on the
other side of the third one. -/
theorem insEdge_sideRelabel (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    {T : Fin (D.numCrossings + 1 + 1) × ZMod 4 → Fin (D.numCrossings + 1 + 1) × ZMod 4}
    (hT : ∀ z, T (fiveDart D a b c z) = fiveDart D a b c (sideModelSwap z))
    (hT' : ∀ d, d ∉ Set.range (fiveDart D a b c) → T d = d)
    (d : Fin (D.numCrossings + 1 + 1) × ZMod 4) :
    insEdge (insEdge (D.flipTriangle a b c).edge b (D.rot c)) (liftDart b) (liftDart (D.rot c))
        (sideRelabel D a (T d)) =
      sideRelabel D a
        (T (insEdge (insEdge D.edge (D.opp b) (D.opp (D.rot c))) (liftDart (D.opp b))
          (liftDart (D.opp (D.rot c))) d)) := by
  have hμ : Function.Injective (fiveDart D a b c) := fiveDart_injective hab hbc hac
  have h3 := triDart_injective (D := D) hab hbc hac
  have du : liftDart (liftDart (D.opp b)) = fiveDart D a b c (1, 2) := rfl
  have dv : liftDart (liftDart (D.opp (D.rot c))) = fiveDart D a b c (2, 3) := by
    have k3 : ∀ i : ZMod 4, i + 1 + 2 = i + 3 := by decide
    refine Eq.trans ?_ (fiveDart_castSucc (D := D) (a := a) (b := b) (c := c) 2 3).symm
    exact congrArg (fun z => liftDart (liftDart z)) (Prod.ext rfl (k3 c.2))
  have db : liftDart (liftDart b) = fiveDart D a b c (1, 0) :=
    (congrArg (fun z => liftDart (liftDart z)) (triDart_one D a b c).symm).trans
      (fiveDart_castSucc 1 0).symm
  have dc : liftDart (liftDart (D.rot c)) = fiveDart D a b c (2, 1) := rfl
  have dq : ∀ i, (Fin.last (D.numCrossings + 1), i) = fiveDart D a b c (4, i) :=
    fun i => (fiveDart_four i).symm
  have dr : ∀ i, liftDart (Fin.last D.numCrossings, i) = fiveDart D a b c (3, i) :=
    fun i => (fiveDart_three i).symm
  rw [insEdge_insEdge_eq_rewire, insEdge_insEdge_eq_rewire, du, dv, db, dc, dq 2, dq 3, dr 2,
    dr 3]
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = fiveDart D a b c := ⟨_, rfl⟩
  rw [← hμdef] at hμ hT hT' ⊢
  -- the composite of all the exchanges
  let K : Fin (D.numCrossings + 1 + 1) × ZMod 4 → Fin (D.numCrossings + 1 + 1) × ZMod 4 :=
    fun e => liftTriangle D a b c (swap (μ (2, 1)) (μ (3, 2)) (swap (μ (1, 0)) (μ (3, 3))
      (swap (μ (2, 1)) (μ (4, 2)) (swap (μ (1, 0)) (μ (4, 3)) (sideRelabel D a
        (T (swap (μ (1, 2)) (μ (4, 3)) (swap (μ (2, 3)) (μ (4, 2)) (swap (μ (1, 2)) (μ (3, 3))
          (swap (μ (2, 3)) (μ (3, 2)) e))))))))))
  have hK : ∀ z, K (μ z) = μ (sideModelKey z) := by
    intro z
    have hr : ∀ z, sideRelabel D a (μ z) = μ (sideModelRelabel z) := fun z => by
      rw [hμdef]
      exact sideRelabel_fiveDart hab hac z
    have hl : ∀ z, liftTriangle D a b c (μ z) = μ (sideModelTriSwap z) := fun z => by
      rw [hμdef]
      exact liftTriangle_fiveDart h3 z
    simp only [K, hμ.swap_apply, hT, hr, hl]
    rfl
  have hK' : ∀ d, d ∉ Set.range μ → K d = d := by
    intro d hd
    have hsw : ∀ p q, swap (μ p) (μ q) d = d := fun p q =>
      swap_apply_of_ne_of_ne (fun h => hd ⟨p, h.symm⟩) (fun h => hd ⟨q, h.symm⟩)
    have hd1 : d ∉ Set.range (fiveDart D a b c) := hμdef ▸ hd
    obtain ⟨d', hdd, hd'⟩ := exists_of_notMem_range_fiveDart hd1
    have hna : d'.1 ≠ a.1 := fun h => hd' (mem_range_triDart_of_fst h)
    have hr : sideRelabel D a d = d := by rw [hdd, sideRelabel_liftDart hna]
    simp only [K, hsw, hT' d hd, hr, liftTriangle_of_notMem hd1]
  have hι : ∀ z, sideModelInner z = true →
      insBase (insBase D.edge) (μ z) = μ (sideModelPair z) := fun z hz => by
    rw [hμdef]
    exact insBase_insBase_fiveDart h₁ h₂ h₃ z hz
  -- the arcs with the two bigons are the lifted arcs carried along by exchanges
  obtain ⟨e, rfl⟩ : ∃ e, d = swap (μ (1, 2)) (μ (4, 3)) (swap (μ (2, 3)) (μ (4, 2))
      (swap (μ (1, 2)) (μ (3, 3)) (swap (μ (2, 3)) (μ (3, 2)) e))) :=
    ⟨swap (μ (2, 3)) (μ (3, 2)) (swap (μ (1, 2)) (μ (3, 3))
      (swap (μ (2, 3)) (μ (4, 2)) (swap (μ (1, 2)) (μ (4, 3)) d))), by
      simp only [swap_apply_self]⟩
  have h := apply_comm_of_model (μ := μ) (insBase_insBase (insBase_insBase D.edge_edge)) hK hK' hι
    sideModelKey_comm e
  simp only [K] at h
  simp only [rewire, swap_apply_self, insBase_insBase_flipTriangle hab hbc hac h₁ h₂ h₃]
  rw [h, liftTriangle_liftTriangle h3]
  simp only [swap_apply_self]

/-! ### The triangle beyond the side -/

/-- The over strands on the model, `A`, `B`, `C` being the labels of the corners and `ov` the
flag of the two new crossings. -/
def sideModelOver (A B C ov : Bool) (z : Fin 5 × ZMod 4) : Bool :=
  if z.1 = 3 then decide (z.2 = 1 ∨ z.2 = 3) == ov
  else if z.1 = 4 then decide (z.2 = 1 ∨ z.2 = 3) == !ov
  else ![A, B, C, A, A] z.1 != decide (z.2 = 1 ∨ z.2 = 3)

/-- The directions on the model, `A`, `B`, `C` being those of the corners and `X`, `Y` those of
the two darts at which the crossings are put in. -/
def sideModelOut (A B C X Y : Bool) (z : Fin 5 × ZMod 4) : Bool :=
  if z.1 = 3 then bigonOut Y X z.2 else if z.1 = 4 then bigonOut X Y z.2
  else if z.2 = 0 then ![A, B, C, A, A] z.1 else if z.2 = 1 then !(![B, C, A, A, A] z.1)
  else if z.2 = 2 then !(![A, B, C, A, A] z.1) else ![B, C, A, A, A] z.1

/-- The over strands on the twenty darts of a diagram with two crossings put in. -/
theorem isOver_insertBigon_fiveDart (P : PD) (a b c x y : P.Dart) (ov : Bool) (hxy : x ≠ y)
    (hface : ∀ g : P.Dart → ℚ, (∀ d, g (P.rot (P.edge d)) = g d) → g x = g (P.edge y))
    (z : Fin 5 × ZMod 4) :
    (P.insertBigon x y ov hxy hface).isOver (fiveDart P a b c z) =
      sideModelOver (P.isOver a) (P.isOver b) (P.isOver c) ov z := by
  obtain ⟨k, t⟩ := z
  rcases sideModel_cases k with ⟨j, rfl⟩ | rfl | rfl
  · rw [fiveDart_castSucc, insertBigon_isOver_liftDart]
    have key : ∀ (w : Bool) (i t : ZMod 4), (decide (i + t = 1 ∨ i + t = 3) == w) =
        ((decide (i = 1 ∨ i = 3) == w) != decide (t = 1 ∨ t = 3)) := by decide
    fin_cases j <;>
    · refine ((P.isOver_eq _ _).trans (key _ _ t)).trans ?_
      rw [← P.isOver_eq]
      rfl
  · rw [fiveDart_three]
    exact insertBigon_isOver_inner P x y ov hxy hface t
  · rw [fiveDart_four]
    exact insertBigon_isOver_last P x y ov hxy hface t

/-- The directions on the twenty darts. -/
theorem insertBigonOut_fiveDart (o : D.Orientation) (h₁ : D.edge (D.rot a) = b)
    (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a) (x y : D.Dart) (z : Fin 5 × ZMod 4) :
    insertBigonOut D x y o.out (fiveDart D a b c z) =
      sideModelOut (o.out a) (o.out b) (o.out c) (o.out x) (o.out y) z := by
  obtain ⟨k, t⟩ := z
  rcases sideModel_cases k with ⟨j, rfl⟩ | rfl | rfl
  · rw [fiveDart_castSucc, insertBigonOut_liftDart]
    have hr : o.out (D.rot a) = !o.out b ∧ o.out (D.rot b) = !o.out c ∧
        o.out (D.rot c) = !o.out a := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← h₁, o.out_edge, Bool.not_not]
      · rw [← h₂, o.out_edge, Bool.not_not]
      · rw [← h₃, o.out_edge, Bool.not_not]
    have h0 : ∀ j, o.out (triDart D a b c (j, 0)) = ![o.out a, o.out b, o.out c] j := by
      intro j
      fin_cases j
      exacts [congrArg o.out (triDart_zero D a b c), congrArg o.out (triDart_one D a b c),
        congrArg o.out (triDart_two D a b c)]
    have h1 : ∀ j, o.out (triDart D a b c (j, 1)) = !(![o.out b, o.out c, o.out a] j) := by
      intro j
      fin_cases j
      exacts [hr.1, hr.2.1, hr.2.2]
    have h2 : ∀ j, o.out (triDart D a b c (j, 2)) = !(![o.out a, o.out b, o.out c] j) := by
      intro j
      rw [← h0 j, ← o.out_opp, opp_triDart]
      rfl
    have h3 : ∀ j, o.out (triDart D a b c (j, 3)) = ![o.out b, o.out c, o.out a] j := by
      intro j
      rw [← Bool.not_not (![o.out b, o.out c, o.out a] j), ← h1 j, ← o.out_opp, opp_triDart]
      rfl
    have h4 : ∀ t : ZMod 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
    rcases h4 t with rfl | rfl | rfl | rfl
    · rw [h0]; fin_cases j <;> rfl
    · rw [h1]; fin_cases j <;> rfl
    · rw [h2]; fin_cases j <;> rfl
    · rw [h3]; fin_cases j <;> rfl
  · rw [fiveDart_three]
    exact insertBigonOut_inner D x y o.out t
  · rw [fiveDart_four]
    exact insertBigonOut_last D x y o.out t

/-- The corners of the triangle beyond the side bound a face with three sides. -/
theorem edge_sideTriangle (m : Bool) (hbc : b.1 ≠ c.1) (h₂ : D.edge (D.rot b) = c) :
    (D.lensOfTriangle b c m hbc h₂).edge
        ((D.lensOfTriangle b c m hbc h₂).rot (fiveDart D a b c (2, 3))) =
      fiveDart D a b c (1, 1) ∧
    (D.lensOfTriangle b c m hbc h₂).edge
        ((D.lensOfTriangle b c m hbc h₂).rot (fiveDart D a b c (1, 1))) =
      fiveDart D a b c (4, 0) ∧
    (D.lensOfTriangle b c m hbc h₂).edge
        ((D.lensOfTriangle b c m hbc h₂).rot (fiveDart D a b c (4, 0))) =
      fiveDart D a b c (2, 3) := by
  have k3 : ∀ i : ZMod 4, i + 1 + 2 = i + 3 := by decide
  have k4 : ∀ i : ZMod 4, i + 3 + 1 = i := by decide
  have n4 : ∀ i : ZMod 4, i ≠ i + 1 + 2 ∧ i + 1 ≠ i + 2 := by decide
  have hc2 : D.edge c = D.rot b := by rw [← h₂, D.edge_edge]
  refine ⟨?_, ?_, ?_⟩
  · have hr : (D.lensOfTriangle b c m hbc h₂).rot (fiveDart D a b c (2, 3)) =
        liftDart (liftDart c) := Prod.ext rfl (k4 c.2)
    rw [hr]
    refine (insertBigon_edge_liftDart_of_ne D _ _ m (opp_ne_opp_rot hbc) (face_of_edge_rot h₂)
      (fun h => hbc ((congrArg Prod.fst h).symm : (D.opp b).1 = c.1))
      (fun h => (n4 c.2).1 (congrArg Prod.snd h)) ?_ ?_).trans
      (congrArg (fun z => liftDart (liftDart z)) hc2)
    · rw [hc2]
      exact fun h => (n4 b.2).2 (congrArg Prod.snd h)
    · rw [hc2]
      exact fun h => hbc (congrArg Prod.fst h : (D.rot b).1 = (D.opp (D.rot c)).1)
  · have hr : (D.lensOfTriangle b c m hbc h₂).rot (fiveDart D a b c (1, 1)) =
        liftDart (liftDart (D.opp b)) := Prod.ext rfl (add_assoc b.2 1 1)
    rw [hr]
    exact (insertBigon_edge_left D _ _ m _ _).trans (fiveDart_four (a := a) 0).symm
  · have hr : (D.lensOfTriangle b c m hbc h₂).rot (fiveDart D a b c (4, 0)) =
        (Fin.last (D.numCrossings + 1), 1) :=
      Prod.ext rfl (show (0 : ZMod 4) + 0 + 1 = 1 by decide)
    rw [hr]
    exact (insertBigon_edge_last_one D _ _ m _ _).trans
      (Prod.ext rfl (k3 c.2))

/-- The exchange of passages at the triangle beyond the side, on the twenty darts and off
them. -/
theorem trianglePerm_sideTriangle (m : Bool) (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₂ : D.edge (D.rot b) = c) :
    (∀ z, (D.lensOfTriangle b c m hbc h₂).trianglePerm (fiveDart D a b c (2, 3))
        (fiveDart D a b c (1, 1)) (fiveDart D a b c (4, 0)) (fiveDart D a b c z) =
      fiveDart D a b c (sideModelSwap z)) ∧
    ∀ d, d ∉ Set.range (fiveDart D a b c) →
      (D.lensOfTriangle b c m hbc h₂).trianglePerm (fiveDart D a b c (2, 3))
        (fiveDart D a b c (1, 1)) (fiveDart D a b c (4, 0)) d = d := by
  have hμ : Function.Injective (fiveDart D a b c) := fiveDart_injective hab hbc hac
  have htri : ∀ p, triDart (D.lensOfTriangle b c m hbc h₂) (fiveDart D a b c (2, 3))
      (fiveDart D a b c (1, 1)) (fiveDart D a b c (4, 0)) p =
      fiveDart D a b c (![2, 1, 4] p.1, ![3, 1, 0] p.1 + p.2) := by
    have h3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rintro ⟨j, t⟩
    rcases h3 j with rfl | rfl | rfl
    · exact fiveDart_add (2, 3) t
    · exact fiveDart_add (1, 1) t
    · exact fiveDart_add (4, 0) t
  refine ⟨fun z => ?_, fun d hd => trianglePerm_of_notMem fun ⟨p, hp⟩ =>
    hd ⟨_, (htri p).symm.trans hp⟩⟩
  rw [trianglePerm_eq]
  simp only [htri, Perm.mul_apply, hμ.swap_apply]
  refine congrArg _ ?_
  revert z
  decide +kernel

/-- The two models agree through the relabelling. -/
theorem sideModel_relabel : ∀ (A B C : Bool) (z : Fin 5 × ZMod 4),
    sideModelOut A B C B (!A) (sideModelRelabel z) = sideModelOut A B C (!B) A z ∧
      sideModelOver A B C (!A) (sideModelRelabel z) = sideModelOver A B C (!A) z := by
  decide +kernel

/-- **The triangle beyond a side.**  Let `a`, `b`, `c` be the corners of a triangular face of an
oriented diagram `D`, the three strands lying in three layers.  A second move gives an oriented
diagram `B` with a triangular face whose corners lie at crossings with the signs of those of `c`,
of `b`, and opposite to that of `a`, the three strands again in three layers; and moving a strand
across it gives a diagram that is obtained, up to relabelling, by a second move from `D` with a
strand moved across the first triangle. -/
theorem exists_sideTriangle (o : D.Orientation) (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a)
    (hnc : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) :
    ∃ (B : PD) (oB : B.Orientation) (a' b' c' : B.Dart) (_hab : a'.1 ≠ b'.1) (_hbc : b'.1 ≠ c'.1)
      (_hac : a'.1 ≠ c'.1) (_e₁ : B.edge (B.rot a') = b') (_e₂ : B.edge (B.rot b') = c')
      (_e₃ : B.edge (B.rot c') = a') (G : Σ P : PD, P.Orientation) (τ τ' : Bool × Bool),
      ¬ (B.isOver a' = B.isOver b' ∧ B.isOver b' = B.isOver c') ∧
      B.sign oB a'.1 = D.sign o c.1 ∧ B.sign oB b'.1 = D.sign o b.1 ∧
      B.sign oB c'.1 = -D.sign o a.1 ∧
      IsOrientedMove (.inr (.inl τ)) ⟨D, o⟩ ⟨B, oB⟩ ∧
      IsOrientedMove (.inr (.inl τ'))
        ⟨D.flipTriangle a b c, o.conjEdge _ (o.out_trianglePerm h₁ h₂ h₃)⟩ G ∧
      IsoCarrying (B.flipTriangle a' b' c') G.1 oB.out G.2.out := by
  obtain ⟨p, q, hbig⟩ := exists_addsOrientedBigon_insertBigon (D := D) (x := D.opp b)
    (y := D.opp (D.rot c)) (ov := !D.isOver a) (hxy := opp_ne_opp_rot hbc)
    (hface := face_of_edge_rot h₂) o
  obtain ⟨p', q', hbig'⟩ := exists_addsOrientedBigon_insertBigon (D := D.flipTriangle a b c)
    (x := b) (y := D.rot c) (ov := !D.isOver a) (hxy := ne_rot_of_fst_ne hbc)
    (hface := flipTriangle_face hab hbc hac h₁ h₂ h₃)
    (o.conjEdge _ (o.out_trianglePerm h₁ h₂ h₃))
  obtain ⟨e₁, e₂, e₃⟩ := edge_sideTriangle (a := a) (!D.isOver a) hbc h₂
  obtain ⟨hT, hT'⟩ := trianglePerm_sideTriangle (!D.isOver a) hab hbc hac h₂
  have hA : (fiveDart D a b c (2, 3)).1 ≠ (fiveDart D a b c (1, 1)).1 := fun h =>
    hbc (Fin.castSucc_injective _ (Fin.castSucc_injective _ h)).symm
  have hB : (fiveDart D a b c (1, 1)).1 ≠ (fiveDart D a b c (4, 0)).1 := Fin.castSucc_ne_last _
  have hC : (fiveDart D a b c (2, 3)).1 ≠ (fiveDart D a b c (4, 0)).1 := Fin.castSucc_ne_last _
  have hou : o.out (D.opp b) = !o.out b := o.out_opp b
  have hob : o.out (D.rot c) = !o.out a := by rw [← h₃, o.out_edge, Bool.not_not]
  have hov : o.out (D.opp (D.rot c)) = o.out a := by rw [o.out_opp, hob, Bool.not_not]
  have hoB := isOver_insertBigon_fiveDart D a b c _ _ (!D.isOver a) (opp_ne_opp_rot hbc)
    (face_of_edge_rot h₂)
  have hoG := isOver_insertBigon_fiveDart (D.flipTriangle a b c) a b c _ _ (!D.isOver a)
    (ne_rot_of_fst_ne hbc) (flipTriangle_face hab hbc hac h₁ h₂ h₃)
  have hdB := insertBigonOut_fiveDart o h₁ h₂ h₃ (D.opp b) (D.opp (D.rot c))
  have hdG := insertBigonOut_fiveDart o h₁ h₂ h₃ b (D.rot c)
  simp only [hou, hov] at hdB
  simp only [hob] at hdG
  refine ⟨D.lensOfTriangle b c (!D.isOver a) hbc h₂,
    D.insertBigonOrientation (D.opp b) (D.opp (D.rot c)) (!D.isOver a) (opp_ne_opp_rot hbc)
      (face_of_edge_rot h₂) o,
    fiveDart D a b c (2, 3), fiveDart D a b c (1, 1), fiveDart D a b c (4, 0), hA, hB, hC,
    e₁, e₂, e₃, ⟨_, _⟩, (p, q), (p', q'), ?_, ?_, ?_, ?_,
    ⟨hbig, sameGenus _ _⟩, ⟨hbig', sameGenus _ _⟩, ?_⟩
  · rw [hoB, hoB, hoB]
    revert hnc
    generalize D.isOver a = A, D.isOver b = B, D.isOver c = C
    revert A B C
    decide +kernel
  · refine sign_eq_of_dart_eq o _ c.1 _ 0 (fun i => ?_) fun i => ?_
    · rw [add_zero]
      exact insertBigon_isOver_liftDart D _ _ _ _ _ (c.1, i)
    · rw [add_zero]
      exact insertBigonOrientation_out o (c.1, i)
  · refine sign_eq_of_dart_eq o _ b.1 _ 0 (fun i => ?_) fun i => ?_
    · rw [add_zero]
      exact insertBigon_isOver_liftDart D _ _ _ _ _ (b.1, i)
    · rw [add_zero]
      exact insertBigonOrientation_out o (b.1, i)
  · have r0 : D.isOver (a.1, a.2 + 1) = !D.isOver a := D.isOver_rot a.1 a.2
    have r1 : o.out (a.1, a.2 + 1) = !o.out b := by
      change o.out (D.rot a) = _
      rw [← h₁, o.out_edge, Bool.not_not]
    rw [sign_eq_ite _ _ _ (0 : ZMod 4), D.sign_eq_ite o a.1 a.2]
    rw [r0, r1]
    change (if (insertBigonOut D _ _ o.out (fiveDart D a b c (4, 0)) ==
        insertBigonOut D _ _ o.out (fiveDart D a b c (4, 1))) !=
      (D.lensOfTriangle b c (!D.isOver a) hbc h₂).isOver (fiveDart D a b c (4, 1)) then _ else _)
      = _
    rw [hoB]
    rw [hdB, hdB]
    generalize o.out a = A, o.out b = B', o.out c = C', D.isOver a = X, D.isOver b = Y,
      D.isOver c = Z
    revert A B' C' X Y Z
    decide +kernel
  · refine (isoCarrying_flipTriangle_iff hA hB hC e₁ e₂ e₃ _ _).2
      ⟨rfl, sidePerm D a, sideShift D a, fun x i => ?_, fun x i => ?_, fun x i => ?_⟩
    · have h := insEdge_sideRelabel hab hbc hac h₁ h₂ h₃ hT hT'
        (((D.lensOfTriangle b c (!D.isOver a) hbc h₂).trianglePerm (fiveDart D a b c (2, 3))
          (fiveDart D a b c (1, 1)) (fiveDart D a b c (4, 0))).symm (x, i))
      rw [apply_symm_apply] at h
      exact h
    · change ((D.flipTriangle a b c).insertBigon b (D.rot c) (!D.isOver a)
        (ne_rot_of_fst_ne hbc) (flipTriangle_face hab hbc hac h₁ h₂ h₃)).isOver
          (sideRelabel D a (x, i)) = (D.lensOfTriangle b c (!D.isOver a) hbc h₂).isOver (x, i)
      by_cases hd : (x, i) ∈ Set.range (fiveDart D a b c)
      · obtain ⟨z, hz⟩ := hd
        rw [← hz, sideRelabel_fiveDart hab hac]
        exact ((hoG _).trans (sideModel_relabel _ _ _ z).2).trans (hoB z).symm
      · obtain ⟨d', hdd, hd'⟩ := exists_of_notMem_range_fiveDart hd
        rw [hdd, sideRelabel_liftDart fun h => hd' (mem_range_triDart_of_fst h)]
    · change insertBigonOut D b (D.rot c) o.out (sideRelabel D a (x, i)) =
        insertBigonOut D (D.opp b) (D.opp (D.rot c)) o.out (x, i)
      by_cases hd : (x, i) ∈ Set.range (fiveDart D a b c)
      · obtain ⟨z, hz⟩ := hd
        rw [← hz, sideRelabel_fiveDart hab hac, hdB, hdG, (sideModel_relabel _ _ _ z).1]
      · obtain ⟨d', hdd, hd'⟩ := exists_of_notMem_range_fiveDart hd
        rw [hdd, sideRelabel_liftDart fun h => hd' (mem_range_triDart_of_fst h),
          insertBigonOut_liftDart, insertBigonOut_liftDart]

end PD

end Diagram
