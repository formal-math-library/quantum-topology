/-
Drawings of Montesinos diagrams by the numbers of crossings on the two sides of each band.
-/
import Canon.Diagram.MontesinosDiagram
import Canon.Lemmas.Diagram.RationalFraction

/-!
# Drawings of Montesinos diagrams by numbers of crossings

In the proofs on Montesinos diagrams a band is a pair `(i, j)`: it has `i` crossings at the left of
what is inside it, or at the bottom, and `j` at the right, or on top.  The signs of the crossings are
given apart.  A band of `FurtherTheory.bandTangle` has crossings on one side only, so its pair has an
entry `0`.

## Main results

* `Diagram.exists_montesinosDrawing`: the drawing of a cyclic sum by pairs.
* `FurtherTheory.IsReducedMontesinos.exists_bands`, `FurtherTheory.IsReducedMontesinos.exists_drawing`:
  that of a reduced Montesinos diagram.
* `FurtherTheory.IsAdmissibleMontesinos.exists_bands`: that of an admissible one.
-/

namespace Diagram

open FurtherTheory

/-- The tangle diagram of a list of bands, read from the outermost band inwards, in which all
overcrossing strands have slope of the sign `pos`.  The flag tells whether the first band is
horizontal.  A band `(i, j)` has `i` crossings at the left, or at the bottom, of what is inside it
and `j` crossings at the right, or on top. -/
def bandDrawing (pos : Bool) : Bool → List (ℕ × ℕ) → TangleB.PD 2 2
  | true, [] => inftyTangle
  | false, [] => zeroTangle
  | true, (i, j) :: l => (leftTwist pos)^[i] ((hTwist pos)^[j] (bandDrawing pos false l))
  | false, (i, j) :: l => (bottomTwist pos)^[i] ((vTwist pos)^[j] (bandDrawing pos true l))

/-- The entries of the continued fraction of a list of bands in which all overcrossing strands
have slope of the sign `pos`. -/
def bandEntries (pos : Bool) (l : List (ℕ × ℕ)) : List ℤ :=
  l.map fun b => if pos then ((b.1 + b.2 : ℕ) : ℤ) else -((b.1 + b.2 : ℕ) : ℤ)

/-- The bands `l` are those of a constant-sign continued fraction of `q`: their entries, with the
sign of `q`, form a continued fraction of `q`, and only the outermost band may be empty. -/
def IsConstantSignBands (q : ℚ) (l : List (ℕ × ℕ)) : Prop :=
  (∀ b ∈ l.tail, 0 < b.1 + b.2) ∧ (fraction (bandEntries (decide (0 < q)) l)).2 ≠ 0 ∧
    ((fraction (bandEntries (decide (0 < q)) l)).1 : ℚ) /
      (fraction (bandEntries (decide (0 < q)) l)).2 = q

/-- All crossings of the vertical bands are on top, and all crossings of the horizontal bands are
at the right if `right` is true and at the left if it is false.  The flag tells whether the first
band is horizontal. -/
def IsPlaced (right : Bool) : Bool → List (ℕ × ℕ) → Prop
  | _, [] => True
  | true, b :: l => (if right then b.1 = 0 else b.2 = 0) ∧ IsPlaced right false l
  | false, b :: l => b.1 = 0 ∧ IsPlaced right true l

/-- The cyclic sum of the diagrams of the bands `bs` of tangles of slopes `r`: the numerator
closure of their row. -/
def montesinosDrawing (r : List ℚ) (bs : List (List (ℕ × ℕ))) : PD :=
  numerator
    ((List.zipWith (fun q l => bandDrawing (decide (0 < q)) true l) r bs).foldr tangleSum
      zeroTangle)

/-- The numbers of crossings on the two sides of a band `(a, s)`. -/
def bandPair (b : ℤ × Bool) : ℕ × ℕ :=
  if b.2 then (0, b.1.natAbs) else (b.1.natAbs, 0)

/-- A band has crossings on one side only. -/
theorem bandPair_fst_or_snd (b : ℤ × Bool) : (bandPair b).1 = 0 ∨ (bandPair b).2 = 0 := by
  unfold bandPair
  split <;> simp

/-- The number of crossings of a band. -/
theorem bandPair_add (b : ℤ × Bool) : (bandPair b).1 + (bandPair b).2 = b.1.natAbs := by
  unfold bandPair
  split <;> simp

/-- The diagram of bands whose crossings have one sign. -/
theorem bandTangle_eq {pos : Bool} : ∀ {h : Bool} {l : List (ℤ × Bool)},
    (∀ b ∈ l, b.1 ≠ 0 → decide (0 < b.1) = pos) →
      bandTangle h l = bandDrawing pos h (l.map bandPair)
  | true, [], _ => rfl
  | false, [], _ => rfl
  | h, (a, s) :: l, hl => by
    obtain ⟨ha, hl⟩ := List.forall_mem_cons.1 hl
    have ih := fun h => bandTangle_eq (h := h) hl
    rcases eq_or_ne a 0 with rfl | ha0
    · cases h <;> cases s <;> simp [bandTangle, bandDrawing, bandPair, ih]
    · have := ha ha0
      cases h <;> cases s <;> simp [bandTangle, bandDrawing, bandPair, ih, this]

/-- The entries of the continued fraction of bands of one sign. -/
theorem bandEntries_map_bandPair {q : ℚ} {l : List (ℤ × Bool)}
    (h : ∀ b ∈ l, b.1 ≠ 0 → (0 < b.1 ↔ 0 < q)) :
    bandEntries (decide (0 < q)) (l.map bandPair) = l.map Prod.fst := by
  rw [bandEntries, List.map_map]
  refine List.map_congr_left fun b hb => ?_
  have hb' := h b hb
  simp only [Function.comp_apply, bandPair_add, decide_eq_true_eq]
  split <;> rename_i hq <;> simp only [hq, iff_true, iff_false] at hb' <;> omega

/-- The pairs of a constant-sign continued fraction. -/
theorem isConstantSignBands_map_bandPair {q : ℚ} {l : List (ℤ × Bool)} (h : IsConstantSign q l) :
    IsConstantSignBands q (l.map bandPair) := by
  obtain ⟨ht, hs, hv⟩ := h
  have hd : (fraction (l.map Prod.fst)).2 ≠ 0 := fun h0 => by
    have := isCoprime_fraction (l.map Prod.fst)
    rw [h0, Int.cast_zero, mul_zero, Int.cast_eq_zero] at hv
    rw [h0, hv] at this
    exact not_isCoprime_zero_zero this
  unfold IsConstantSignBands
  rw [bandEntries_map_bandPair hs]
  refine ⟨?_, hd, by rw [hv, mul_div_cancel_right₀ _ (Int.cast_ne_zero.2 hd)]⟩
  rw [← List.map_tail, List.forall_mem_map]
  exact fun b hb => by rw [bandPair_add]; exact Int.natAbs_pos.2 (ht b hb)

/-- The prescribed sides, for pairs. -/
theorem isPlaced_map_bandPair {right : Bool} : ∀ {h : Bool} {l : List (ℤ × Bool)},
    HasAdmissibleSides right h l → IsPlaced right h (l.map bandPair)
  | _, [], _ => by simp [IsPlaced]
  | true, b :: l, ⟨hb, hl⟩ => by
    refine ⟨?_, isPlaced_map_bandPair hl⟩
    rw [bandPair, hb]
    cases right <;> rfl
  | false, b :: l, ⟨hb, hl⟩ => ⟨by rw [bandPair, hb]; rfl, isPlaced_map_bandPair hl⟩

/-- **The drawing of a cyclic sum by pairs.** -/
theorem exists_montesinosDrawing {R : ℚ → List (ℤ × Bool) → Prop} {R' : ℚ → List (ℕ × ℕ) → Prop}
    {P : PD} {r : List ℚ} (h : IsCyclicSum R P r) (hR : ∀ q l, R q l → IsConstantSign q l)
    (hR' : ∀ q l, R q l → R' q (l.map bandPair)) :
    ∃ bs, List.Forall₂ R' r bs ∧ (montesinosDrawing r bs).Iso P := by
  obtain ⟨bs, hbs, hiso⟩ := h
  refine ⟨bs.map (List.map bandPair), List.forall₂_map_right_iff.2 (hbs.imp hR'), ?_⟩
  suffices h : List.zipWith (fun q l => bandDrawing (decide (0 < q)) true l) r
      (bs.map (List.map bandPair)) = bs.map (bandTangle true) by
    rwa [montesinosDrawing, h]
  clear hiso
  induction hbs with
  | nil => rfl
  | @cons q l r bs hq _ ih =>
    rw [List.map_cons, List.zipWith_cons_cons, ih, List.map_cons,
      bandTangle_eq fun b hb h0 => decide_eq_decide.2 ((hR q l hq).2.1 b hb h0)]

end Diagram

namespace FurtherTheory

open Diagram

variable {P : PD} {r : List ℚ}

/-- **The drawing of a reduced Montesinos diagram by pairs.** -/
theorem IsReducedMontesinos.exists_bands (h : IsReducedMontesinos P r) :
    ∃ bs, List.Forall₂ (fun q l => IsConstantSignBands q l ∧ ∀ b ∈ l, b.1 = 0 ∨ b.2 = 0) r bs ∧
      (montesinosDrawing r bs).Iso P :=
  exists_montesinosDrawing h.isCyclicSum (fun _ _ => id) fun _ _ hl =>
    ⟨isConstantSignBands_map_bandPair hl, List.forall_mem_map.2 fun b _ => bandPair_fst_or_snd b⟩

/-- The drawing of a reduced Montesinos diagram, whatever the sides of the crossings. -/
theorem IsReducedMontesinos.exists_drawing (h : IsReducedMontesinos P r) :
    ∃ bs, List.Forall₂ IsConstantSignBands r bs ∧ (montesinosDrawing r bs).Iso P :=
  h.exists_bands.imp fun _ => .imp_left (.imp fun _ _ => And.left)

/-- **The drawing of an admissible Montesinos diagram by pairs.** -/
theorem IsAdmissibleMontesinos.exists_bands (h : IsAdmissibleMontesinos P r) :
    ∃ bs, List.Forall₂ (fun q l => IsConstantSignBands q l ∧
      (|q| < 1 → IsPlaced (decide (0 < q)) true l)) r bs ∧ (montesinosDrawing r bs).Iso P :=
  exists_montesinosDrawing h.hasAdmissibleSides (fun _ _ => And.left) fun _ _ hl =>
    ⟨isConstantSignBands_map_bandPair hl.1, fun hq => isPlaced_map_bandPair (hl.2 hq)⟩

end FurtherTheory
