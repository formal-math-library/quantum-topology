/-
The regular linearised chord diagrams span the spaces of chord diagrams on a circle.
-/
import Canon.Lemmas.FiniteTypeBound.FootMoves
import Canon.Topology.Knot.FiniteType.ChordDiagram.Adams
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Regular linearised chord diagrams span

A linearised chord diagram is regular if it has no two nested chords with neighbouring left feet
or neighbouring right feet (`LinearChordDiagram.IsRegular`).  The classes of the regular diagrams
with `n` chords span the part of degree `n` of the space of chord diagrams on a circle modulo the
four-term relations alone (`ChordDiagram.degree_eq_span_regular`).  Hence that part, and the
part of degree `n` of the space of unframed diagrams, has dimension at most the number `ξ_n` of
regular linearised diagrams (`ChordDiagram.finrank_reducedDegree_le_regularCount`).

The proof is an induction on the total length of the chords and, for one total length, on the sum
of the squares of the lengths.  At two nested chords with neighbouring left feet `i`, `i + 1` the
four-term relation expresses the diagram through the diagram with these two feet exchanged and
two diagrams in which the foot `i` is moved right.  If a right foot stands strictly between
`i + 1` and its partner, both moves shorten the chords and the exchange lowers the sum of squares;
if only left feet stand there, the shorter move reaches the exchanged diagram by exchanges that
do not matter up to shorter diagrams, so that the diagram itself is a combination of shorter
ones.  Nested right feet are the mirror image.
-/

noncomputable section

namespace LinearChordDiagram

open Finset

/-- The right feet of a linear chord diagram. -/
def rightFeet (D : LinearChordDiagram) : Finset ℕ :=
  (range (2 * D.degree)).filter fun j => D.pair j < j

/-- Membership in the set of right feet. -/
theorem mem_rightFeet {D : LinearChordDiagram} {j : ℕ} :
    j ∈ D.rightFeet ↔ j < 2 * D.degree ∧ D.pair j < j := by
  simp [rightFeet]

/-- The total length of the chords. -/
def totalLength (D : LinearChordDiagram) : ℕ :=
  ∑ j ∈ D.rightFeet, (j - D.pair j)

/-- The sum of the squares of the lengths of the chords. -/
def squareLength (D : LinearChordDiagram) : ℕ :=
  ∑ j ∈ D.rightFeet, (j - D.pair j) ^ 2

/-- The total length and the sum of all positions make twice the sum of the right feet. -/
theorem totalLength_add_sum_range (D : LinearChordDiagram) :
    D.totalLength + ∑ j ∈ range (2 * D.degree), j = 2 * ∑ j ∈ D.rightFeet, j := by
  have h1 : D.totalLength + ∑ j ∈ D.rightFeet, D.pair j = ∑ j ∈ D.rightFeet, j := by
    rw [totalLength, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := (mem_rightFeet.1 hj).2
    omega
  have h2 : ∑ j ∈ D.rightFeet, D.pair j =
      ∑ j ∈ (range (2 * D.degree)).filter (fun j => ¬ D.pair j < j), j := by
    refine Finset.sum_nbij' D.pair D.pair ?_ ?_ (fun a _ => D.pair_pair a)
      (fun a _ => D.pair_pair a) fun a _ => rfl
    · intro a ha
      obtain ⟨h, h'⟩ := mem_rightFeet.1 (Finset.mem_coe.1 ha)
      simp only [Finset.mem_filter, Finset.mem_range, D.pair_pair]
      exact ⟨D.pair_lt_numFeet h, by omega⟩
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      have := D.pair_ne_of_lt ha.1
      simp only [mem_rightFeet, D.pair_pair]
      exact ⟨D.pair_lt_numFeet ha.1, by omega⟩
  have h3 := Finset.sum_filter_add_sum_filter_not (range (2 * D.degree)) (fun j => D.pair j < j)
    (fun j => j)
  have h4 : ∑ j ∈ (range (2 * D.degree)).filter (fun j => D.pair j < j), j =
      ∑ j ∈ D.rightFeet, j := rfl
  omega

/-- Moving the left foot `i` of a chord to the right, before the right foot of its chord, carries
right feet to right feet. -/
theorem rightFeet_moveFoot (D : LinearChordDiagram) {i t : ℕ} (hit : i ≤ t)
    (ht : t < D.pair i) (hi : i < 2 * D.degree) :
    (D.moveFoot i t).rightFeet = D.rightFeet.image (moveFun i t) := by
  have htn : t < 2 * D.degree := lt_trans ht (D.pair_lt_numFeet hi)
  have key : ∀ x < 2 * D.degree, D.pair x < x → moveFun i t (D.pair x) < moveFun i t x := by
    intro x hx hlt
    by_cases hxi : D.pair x = i
    · have he : D.pair i = x := by rw [← hxi, D.pair_pair]
      rw [hxi]
      unfold moveFun
      split_ifs <;> omega
    · have : x ≠ i := by
        rintro rfl
        omega
      unfold moveFun
      split_ifs <;> omega
  have hb : ∀ x, x < 2 * D.degree → moveFun i t x < 2 * D.degree ∧
      moveFun t i x < 2 * D.degree := by
    intro x hx
    unfold moveFun
    constructor <;> split_ifs <;> omega
  ext j
  simp only [Finset.mem_image, mem_rightFeet, degree_moveFoot, pair_moveFoot D hi htn]
  constructor
  · rintro ⟨hj, hlt⟩
    refine ⟨moveFun t i j, ⟨(hb j hj).2, ?_⟩, moveFun_moveFun t i j⟩
    have hne := D.pair_ne_of_lt (hb j hj).2
    by_contra hc
    have h := key _ (D.pair_lt_numFeet (hb j hj).2) (by rw [D.pair_pair]; omega)
    rw [D.pair_pair, moveFun_moveFun] at h
    omega
  · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
    rw [moveFun_moveFun]
    exact ⟨(hb x hx).1, key x hx hlt⟩

/-- Moving a left foot to the right does not lengthen the chords in total, and shortens them if
it passes a right foot. -/
theorem totalLength_moveFoot (D : LinearChordDiagram) {i t : ℕ} (hit : i ≤ t)
    (ht : t < D.pair i) (hi : i < 2 * D.degree) :
    (D.moveFoot i t).totalLength ≤ D.totalLength ∧
      ((∃ c, i < c ∧ c ≤ t ∧ D.pair c < c) →
        (D.moveFoot i t).totalLength < D.totalLength) := by
  have htn : t < 2 * D.degree := lt_trans ht (D.pair_lt_numFeet hi)
  have h1 := totalLength_add_sum_range (D.moveFoot i t)
  have h2 := totalLength_add_sum_range D
  rw [degree_moveFoot, rightFeet_moveFoot D hit ht hi, Finset.sum_image
    fun x _ y _ h => by rw [← moveFun_moveFun i t x, h, moveFun_moveFun]] at h1
  have hle : ∀ x ∈ D.rightFeet, moveFun i t x ≤ x := by
    intro x hx
    obtain ⟨-, hlt⟩ := mem_rightFeet.1 hx
    have : x ≠ i := by
      rintro rfl
      omega
    unfold moveFun
    split_ifs <;> omega
  refine ⟨by have := Finset.sum_le_sum hle; omega, fun ⟨c, hc1, hc2, hc3⟩ => ?_⟩
  have : ∑ x ∈ D.rightFeet, moveFun i t x < ∑ x ∈ D.rightFeet, x :=
    Finset.sum_lt_sum hle ⟨c, mem_rightFeet.2 ⟨lt_of_le_of_lt hc2 htn, hc3⟩, by
      unfold moveFun
      split_ifs <;> omega⟩
  omega

/-- Exchanging the left feet of two nested chords with neighbouring left feet keeps the total
length and lowers the sum of squares. -/
theorem squareLength_moveFoot_succ (D : LinearChordDiagram) {i : ℕ}
    (h1 : i + 1 < D.pair (i + 1)) (h2 : D.pair (i + 1) < D.pair i) (hi : i < 2 * D.degree) :
    (D.moveFoot i (i + 1)).totalLength = D.totalLength ∧
      (D.moveFoot i (i + 1)).squareLength < D.squareLength := by
  have hi1 : i + 1 < 2 * D.degree := by
    have := D.pair_lt_numFeet hi
    omega
  have hfix : ∀ x ∈ D.rightFeet, moveFun i (i + 1) x = x := by
    intro x hx
    obtain ⟨-, hlt⟩ := mem_rightFeet.1 hx
    have : x ≠ i := by
      rintro rfl
      omega
    have : x ≠ i + 1 := by
      rintro rfl
      omega
    unfold moveFun
    split_ifs <;> omega
  have hR : (D.moveFoot i (i + 1)).rightFeet = D.rightFeet := by
    rw [rightFeet_moveFoot D (by omega) (by omega) hi, Finset.image_congr fun x hx => hfix x hx,
      Finset.image_id']
  refine ⟨?_, ?_⟩
  · have e1 := totalLength_add_sum_range (D.moveFoot i (i + 1))
    have e2 := totalLength_add_sum_range D
    rw [hR, degree_moveFoot] at e1
    omega
  · set k := D.pair (i + 1) with hk
    set l := D.pair i with hl
    have hkm : k ∈ D.rightFeet := mem_rightFeet.2
      ⟨D.pair_lt_numFeet hi1, by rw [hk, D.pair_pair]; omega⟩
    have hlm : l ∈ D.rightFeet := mem_rightFeet.2
      ⟨D.pair_lt_numFeet hi, by rw [hl, D.pair_pair]; omega⟩
    have hlm' : l ∈ D.rightFeet.erase k := Finset.mem_erase.2 ⟨by omega, hlm⟩
    have hval : ∀ x ∈ D.rightFeet, x - (D.moveFoot i (i + 1)).pair x =
        x - moveFun i (i + 1) (D.pair x) := by
      intro x hx
      rw [pair_moveFoot D hi hi1]
      congr 2
      have := hfix x hx
      rw [← this, moveFun_moveFun, this]
    have hrest : ∀ x ∈ (D.rightFeet.erase k).erase l,
        (x - moveFun i (i + 1) (D.pair x)) ^ 2 = (x - D.pair x) ^ 2 := by
      intro x hx
      simp only [Finset.mem_erase] at hx
      have : D.pair x ≠ i := fun h => hx.1 (by rw [hl, ← h, D.pair_pair])
      have : D.pair x ≠ i + 1 := fun h => hx.2.1 (by rw [hk, ← h, D.pair_pair])
      congr 2
      unfold moveFun
      split_ifs <;> omega
    unfold squareLength
    rw [hR, Finset.sum_congr rfl fun x hx => by rw [hval x hx],
      ← Finset.add_sum_erase _ _ hkm, ← Finset.add_sum_erase _ _ hlm',
      ← Finset.add_sum_erase _ (fun x => (x - D.pair x) ^ 2) hkm,
      ← Finset.add_sum_erase _ (fun x => (x - D.pair x) ^ 2) hlm', Finset.sum_congr rfl hrest]
    have ek : moveFun i (i + 1) (D.pair k) = i := by
      rw [hk, D.pair_pair]
      unfold moveFun
      split_ifs <;> omega
    have el : moveFun i (i + 1) (D.pair l) = i + 1 := by
      rw [hl, D.pair_pair]
      unfold moveFun
      split_ifs <;> omega
    rw [ek, el, show D.pair k = i + 1 by rw [hk, D.pair_pair],
      show D.pair l = i by rw [hl, D.pair_pair]]
    obtain ⟨u, hu⟩ : ∃ u, k = i + 1 + (u + 1) := ⟨k - (i + 1) - 1, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, l = k + (v + 1) := ⟨l - k - 1, by omega⟩
    have e1 : k - i = u + 2 := by omega
    have e2 : k - (i + 1) = u + 1 := by omega
    have e3 : l - i = u + v + 3 := by omega
    have e4 : l - (i + 1) = u + v + 2 := by omega
    rw [e1, e2, e3, e4]
    nlinarith

/-- The number of a foot among `n` feet after the line is read backwards. -/
def mirrorFun (n j : ℕ) : ℕ := if j < n then n - 1 - j else j

/-- Reading backwards twice gives the number back. -/
theorem mirrorFun_mirrorFun (n j : ℕ) : mirrorFun n (mirrorFun n j) = j := by
  unfold mirrorFun
  split_ifs <;> omega

/-- The mirror image of a linear chord diagram: the line is read backwards. -/
def mirrored (D : LinearChordDiagram) : LinearChordDiagram :=
  D.renumber
    { toFun := mirrorFun (2 * D.degree)
      invFun := mirrorFun (2 * D.degree)
      left_inv := mirrorFun_mirrorFun _
      right_inv := mirrorFun_mirrorFun _ }
    fun _ hj => if_neg (not_lt.2 hj)

/-- The mirror image has the same number of chords. -/
theorem degree_mirrored (D : LinearChordDiagram) : D.mirrored.degree = D.degree := rfl

/-- The partner of a foot in the mirror image. -/
theorem pair_mirrored (D : LinearChordDiagram) {j : ℕ} (hj : j < 2 * D.degree) :
    D.mirrored.pair j = 2 * D.degree - 1 - D.pair (2 * D.degree - 1 - j) := by
  show mirrorFun (2 * D.degree) (D.pair (mirrorFun (2 * D.degree) j)) = _
  unfold mirrorFun
  rw [if_pos hj, if_pos (D.pair_lt_numFeet (by omega))]

/-- The mirror image of the mirror image is the diagram. -/
theorem mirrored_mirrored (D : LinearChordDiagram) : D.mirrored.mirrored = D := by
  refine LinearChordDiagram.ext rfl (funext fun j => ?_)
  by_cases hj : j < 2 * D.degree
  · have hj' : j < 2 * D.mirrored.degree := hj
    rw [pair_mirrored _ hj', degree_mirrored, pair_mirrored D (by omega),
      show 2 * D.degree - 1 - (2 * D.degree - 1 - j) = j by omega]
    have := D.pair_lt_numFeet hj
    omega
  · rw [(D.mirrored.mirrored.pair_eq_self j).2 (not_lt.1 hj),
      (D.pair_eq_self j).2 (not_lt.1 hj)]

/-- Sums over the right feet of the mirror image of a function of the length of a chord. -/
theorem sum_rightFeet_mirrored (D : LinearChordDiagram) (φ : ℕ → ℕ) :
    ∑ j ∈ D.mirrored.rightFeet, φ (j - D.mirrored.pair j) =
      ∑ j ∈ D.rightFeet, φ (j - D.pair j) := by
  refine Finset.sum_nbij' (fun j => D.pair (2 * D.degree - 1 - j))
    (fun x => 2 * D.degree - 1 - D.pair x) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨h, h'⟩ := mem_rightFeet.1 (Finset.mem_coe.1 hj)
    rw [degree_mirrored] at h
    rw [pair_mirrored D h] at h'
    simp only [mem_rightFeet, D.pair_pair]
    have := D.pair_lt_numFeet (show 2 * D.degree - 1 - j < 2 * D.degree by omega)
    exact ⟨this, by omega⟩
  · intro x hx
    obtain ⟨h, h'⟩ := mem_rightFeet.1 (Finset.mem_coe.1 hx)
    have hp := D.pair_lt_numFeet h
    simp only [mem_rightFeet, degree_mirrored]
    refine ⟨by omega, ?_⟩
    rw [pair_mirrored D (by omega),
      show 2 * D.degree - 1 - (2 * D.degree - 1 - D.pair x) = D.pair x by omega, D.pair_pair]
    omega
  · intro j hj
    obtain ⟨h, -⟩ := mem_rightFeet.1 (Finset.mem_coe.1 hj)
    rw [degree_mirrored] at h
    simp only [D.pair_pair]
    omega
  · intro x hx
    obtain ⟨h, -⟩ := mem_rightFeet.1 (Finset.mem_coe.1 hx)
    have hp := D.pair_lt_numFeet h
    rw [show 2 * D.degree - 1 - (2 * D.degree - 1 - D.pair x) = D.pair x by omega, D.pair_pair]
  · intro j hj
    obtain ⟨h, h'⟩ := mem_rightFeet.1 hj
    rw [degree_mirrored] at h
    have hp := D.pair_lt_numFeet (show 2 * D.degree - 1 - j < 2 * D.degree by omega)
    rw [pair_mirrored D h] at h'
    simp only [pair_mirrored D h, D.pair_pair]
    congr 1
    omega

/-- The mirror image has the same total length. -/
theorem totalLength_mirrored (D : LinearChordDiagram) :
    D.mirrored.totalLength = D.totalLength :=
  sum_rightFeet_mirrored D id

/-- The mirror image has the same sum of squares of lengths. -/
theorem squareLength_mirrored (D : LinearChordDiagram) :
    D.mirrored.squareLength = D.squareLength :=
  sum_rightFeet_mirrored D (· ^ 2)

/-- Mirroring carries the move of a foot to the move of the mirrored foot. -/
theorem mirrored_moveFoot (D : LinearChordDiagram) {i t : ℕ} (hi : i < 2 * D.degree)
    (ht : t < 2 * D.degree) :
    (D.moveFoot i t).mirrored =
      D.mirrored.moveFoot (2 * D.degree - 1 - i) (2 * D.degree - 1 - t) := by
  refine LinearChordDiagram.ext rfl (funext fun j => ?_)
  have hi' : 2 * D.degree - 1 - i < 2 * D.mirrored.degree := by rw [degree_mirrored]; omega
  have ht' : 2 * D.degree - 1 - t < 2 * D.mirrored.degree := by rw [degree_mirrored]; omega
  by_cases hj : j < 2 * D.degree
  · rw [pair_mirrored _ (show j < 2 * (D.moveFoot i t).degree from hj), degree_moveFoot,
      pair_moveFoot D hi ht, pair_moveFoot _ hi' ht']
    have e : ∀ x < 2 * D.degree, ∀ a b : ℕ, a < 2 * D.degree → b < 2 * D.degree →
        moveFun (2 * D.degree - 1 - a) (2 * D.degree - 1 - b) (2 * D.degree - 1 - x) =
          2 * D.degree - 1 - moveFun a b x := by
      intro x hx a b ha hb
      unfold moveFun
      split_ifs <;> omega
    have hbd : moveFun t i (2 * D.degree - 1 - j) < 2 * D.degree := by
      unfold moveFun
      split_ifs <;> omega
    have h1 := e (2 * D.degree - 1 - j) (by omega) t i ht hi
    rw [show 2 * D.degree - 1 - (2 * D.degree - 1 - j) = j by omega] at h1
    rw [h1, pair_mirrored D (by omega),
      show 2 * D.degree - 1 - (2 * D.degree - 1 - moveFun t i (2 * D.degree - 1 - j)) =
        moveFun t i (2 * D.degree - 1 - j) by omega]
    exact (e _ (D.pair_lt_numFeet hbd) i t hi ht).symm
  · rw [((D.moveFoot i t).mirrored.pair_eq_self j).2 (not_lt.1 hj),
      ((D.mirrored.moveFoot _ _).pair_eq_self j).2 (not_lt.1 hj)]

section Span

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A function on linear chord diagrams that satisfies the four-term relation at every moved foot
and every fixed chord. -/
def SatisfiesFourTerm (V : LinearChordDiagram → M) : Prop :=
  ∀ (D : LinearChordDiagram) (i p : ℕ), i < 2 * D.degree → p < 2 * D.degree → p ≠ i →
    D.pair p ≠ i →
    V (D.moveFoot i (posWithout i p)) - V (D.moveFoot i (posWithout i p + 1))
      + V (D.moveFoot i (posWithout i (D.pair p)))
      - V (D.moveFoot i (posWithout i (D.pair p) + 1)) = 0

/-- The class of the closed diagram satisfies the four-term relation. -/
theorem satisfiesFourTerm_circleClass : SatisfiesFourTerm (circleClass R) :=
  fun D _ _ hi hp h1 h2 => circleClass_fourTerm D hi hp h1 h2

/-- The four-term relation is symmetric under mirroring. -/
theorem SatisfiesFourTerm.comp_mirrored {V : LinearChordDiagram → M} (hV : SatisfiesFourTerm V) :
    SatisfiesFourTerm fun D => V D.mirrored := by
  intro D i p hi hp h1 h2
  have hN : 2 * D.mirrored.degree = 2 * D.degree := rfl
  have hq := D.pair_lt_numFeet hp
  have hp' : 2 * D.degree - 1 - p < 2 * D.degree := by omega
  have hpp : D.mirrored.pair (2 * D.degree - 1 - p) = 2 * D.degree - 1 - D.pair p := by
    rw [pair_mirrored D hp', show 2 * D.degree - 1 - (2 * D.degree - 1 - p) = p by omega]
  have h := hV D.mirrored (2 * D.degree - 1 - i) (2 * D.degree - 1 - p) (by omega) (by omega)
    (by omega) (by omega)
  rw [hpp] at h
  have e : ∀ x < 2 * D.degree, x ≠ i →
      (D.moveFoot i (posWithout i x)).mirrored = D.mirrored.moveFoot (2 * D.degree - 1 - i)
          (posWithout (2 * D.degree - 1 - i) (2 * D.degree - 1 - x) + 1) ∧
      (D.moveFoot i (posWithout i x + 1)).mirrored = D.mirrored.moveFoot (2 * D.degree - 1 - i)
          (posWithout (2 * D.degree - 1 - i) (2 * D.degree - 1 - x)) := by
    intro x hx hxi
    constructor <;> rw [mirrored_moveFoot D hi] <;>
      (congr 1; unfold posWithout; split_ifs <;> omega)
  simp only
  rw [(e p hp h1).1, (e p hp h1).2, (e _ hq h2).1, (e _ hq h2).2, ← neg_eq_zero, ← h]
  abel

/-- Two neighbouring left feet with a right foot after them, before the partners of both, may be
exchanged up to shorter diagrams. -/
theorem sub_moveFoot_succ_mem {V : LinearChordDiagram → M} (hV : SatisfiesFourTerm V)
    (S : Submodule R M) {E : LinearChordDiagram} {s c : ℕ} (hs : s < 2 * E.degree)
    (h1 : s + 1 < c) (hc : E.pair c < c) (h2 : c < E.pair s) (h3 : c < E.pair (s + 1))
    (hlow : ∀ E', E'.degree = E.degree → E'.totalLength < E.totalLength → V E' ∈ S) :
    V E - V (E.moveFoot s (s + 1)) ∈ S := by
  have hps := E.pair_lt_numFeet hs
  have hs1 : s + 1 < 2 * E.degree := by omega
  have key : ∀ F : LinearChordDiagram, F.degree = E.degree → F.totalLength ≤ E.totalLength →
      F.pair c < c → c < F.pair (s + 1) → F.pair (s + 1) < F.pair s →
      V F - V (F.moveFoot s (s + 1)) ∈ S := by
    intro F hF hL hc' h3' hlt
    have hFs : s < 2 * F.degree := by omega
    have hFs1 : s + 1 < 2 * F.degree := by omega
    have hpq := F.pair_lt_numFeet hFs1
    have hps' := F.pair_lt_numFeet hFs
    set κ := F.pair (s + 1) with hκ
    have h := hV F s (s + 1) hFs hFs1 (by omega) (by omega)
    rw [show posWithout s (s + 1) = s by (unfold posWithout; split_ifs <;> omega), moveFoot_self,
      show posWithout s κ = κ - 1 by (unfold posWithout; split_ifs <;> omega),
      Nat.sub_add_cancel (by omega : 1 ≤ κ)] at h
    have m1 : V (F.moveFoot s (κ - 1)) ∈ S := hlow _ hF
      (lt_of_lt_of_le ((totalLength_moveFoot F (by omega) (by omega) hFs).2
        ⟨c, by omega, by omega, hc'⟩) hL)
    have m2 : V (F.moveFoot s κ) ∈ S := hlow _ hF
      (lt_of_lt_of_le ((totalLength_moveFoot F (by omega) (by omega) hFs).2
        ⟨c, by omega, by omega, hc'⟩) hL)
    have he : V F - V (F.moveFoot s (s + 1)) =
        V (F.moveFoot s κ) - V (F.moveFoot s (κ - 1)) := by
      rw [← sub_eq_zero, ← h]
      abel
    rw [he]
    exact S.sub_mem m2 m1
  rcases lt_trichotomy (E.pair (s + 1)) (E.pair s) with hlt | heq | hgt
  · exact key E rfl le_rfl hc h3 hlt
  · have := E.pair_inj.1 heq
    omega
  · set F := E.moveFoot s (s + 1) with hF
    have fix : ∀ x, x ≠ s → x ≠ s + 1 →
        moveFun s (s + 1) x = x ∧ moveFun (s + 1) s x = x := by
      intro x hx hx'
      unfold moveFun
      constructor <;> split_ifs <;> omega
    have ev : moveFun (s + 1) s s = s + 1 ∧ moveFun (s + 1) s (s + 1) = s := by
      unfold moveFun
      constructor <;> split_ifs <;> omega
    have ps : F.pair s = E.pair (s + 1) := by
      rw [hF, pair_moveFoot E hs hs1, ev.1, (fix _ (by omega) (by omega)).1]
    have ps1 : F.pair (s + 1) = E.pair s := by
      rw [hF, pair_moveFoot E hs hs1, ev.2, (fix _ (by omega) (by omega)).1]
    have pc : F.pair c < c := by
      rw [hF, pair_moveFoot E hs hs1, (fix c (by omega) (by omega)).2]
      rw [(fix _ (fun h => by rw [← h, E.pair_pair] at h2; omega)
        (fun h => by rw [← h, E.pair_pair] at h3; omega)).1]
      exact hc
    have h := key F rfl (totalLength_moveFoot E (by omega) (by omega) hs).1 pc
      (by omega) (by omega)
    have hFF : F.moveFoot s (s + 1) = E := by
      refine LinearChordDiagram.ext rfl (funext fun j => ?_)
      have e2 : ∀ x, moveFun s (s + 1) (moveFun s (s + 1) x) = x := fun x => by
        unfold moveFun
        split_ifs <;> omega
      have e3 : ∀ x, moveFun (s + 1) s (moveFun (s + 1) s x) = x := fun x => by
        unfold moveFun
        split_ifs <;> omega
      rw [pair_moveFoot F hs hs1, hF, pair_moveFoot E hs hs1, e2, e3]
    rw [hFF] at h
    exact (neg_sub (V F) (V E)) ▸ S.neg_mem h

/-- A diagram with two nested chords with neighbouring left feet is a combination of shorter
diagrams and of diagrams of its length with a smaller sum of squares. -/
theorem mem_of_nested_left {V : LinearChordDiagram → M} (hV : SatisfiesFourTerm V)
    (S : Submodule R M) {D : LinearChordDiagram} {i : ℕ} (hi : i < 2 * D.degree)
    (h1 : i + 1 < D.pair (i + 1)) (h2 : D.pair (i + 1) < D.pair i)
    (hlow : ∀ E, E.degree = D.degree → E.totalLength < D.totalLength → V E ∈ S)
    (hsq : ∀ E, E.degree = D.degree → E.totalLength = D.totalLength →
      E.squareLength < D.squareLength → V E ∈ S) : V D ∈ S := by
  have hpi := D.pair_lt_numFeet hi
  have hi1 : i + 1 < 2 * D.degree := by omega
  set k := D.pair (i + 1) with hk
  have hkp : D.pair k = i + 1 := by rw [hk, D.pair_pair]
  have h := hV D i (i + 1) hi hi1 (by omega) (by omega)
  rw [show posWithout i (i + 1) = i by (unfold posWithout; split_ifs <;> omega), moveFoot_self,
    show posWithout i k = k - 1 by (unfold posWithout; split_ifs <;> omega),
    Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  have mk : V (D.moveFoot i k) ∈ S :=
    hlow _ rfl ((totalLength_moveFoot D (by omega) (by omega) hi).2
      ⟨k, by omega, le_rfl, by omega⟩)
  by_cases hc : ∃ c, i + 1 < c ∧ c < k ∧ D.pair c < c
  · obtain ⟨c, hc1, hc2, hc3⟩ := hc
    have mk1 : V (D.moveFoot i (k - 1)) ∈ S :=
      hlow _ rfl ((totalLength_moveFoot D (by omega) (by omega) hi).2
        ⟨c, by omega, by omega, hc3⟩)
    obtain ⟨e1, e2⟩ := squareLength_moveFoot_succ D h1 h2 hi
    have ms : V (D.moveFoot i (i + 1)) ∈ S := hsq (D.moveFoot i (i + 1)) rfl e1 e2
    have he : V D = V (D.moveFoot i (i + 1)) - V (D.moveFoot i (k - 1))
        + V (D.moveFoot i k) := by
      rw [← sub_eq_zero, ← h]
      abel
    rw [he]
    exact S.add_mem (S.sub_mem ms mk1) mk
  · simp only [not_exists, not_and, not_lt] at hc
    have chain : ∀ d, i + 1 + d ≤ k - 1 →
        V (D.moveFoot i (i + 1)) - V (D.moveFoot i (i + 1 + d)) ∈ S := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have ih := ih (by omega)
        set t := i + 1 + d with ht
        have htn : t < 2 * D.degree := by omega
        have hfix : ∀ x, t < x → moveFun i t x = x ∧ moveFun t i x = x := by
          intro x hx
          unfold moveFun
          constructor <;> split_ifs <;> omega
        have hyL : t + 1 < 2 * D.degree := by omega
        have hy : k < D.pair (t + 1) := by
          have a1 := hc (t + 1) (by omega) (by omega)
          have a2 := D.pair_ne_of_lt hyL
          rcases lt_trichotomy (D.pair (t + 1)) k with h' | h' | h'
          · have := hc (D.pair (t + 1)) (by omega) h'
            rw [D.pair_pair] at this
            omega
          · rw [hk, D.pair_inj] at h'
            omega
          · exact h'
        have e1 : moveFun t i t = i := by
          unfold moveFun
          split_ifs <;> omega
        have pE1 : (D.moveFoot i t).pair t = D.pair i := by
          rw [pair_moveFoot D hi htn, e1, (hfix _ (by omega)).1]
        have pE2 : (D.moveFoot i t).pair (t + 1) = D.pair (t + 1) := by
          rw [pair_moveFoot D hi htn, (hfix _ (by omega)).2, (hfix _ (by omega)).1]
        have pE3 : (D.moveFoot i t).pair k < k := by
          rw [pair_moveFoot D hi htn, (hfix _ (by omega)).2, hkp]
          unfold moveFun
          split_ifs <;> omega
        have step := sub_moveFoot_succ_mem hV S (E := D.moveFoot i t) (s := t) (c := k) htn
          (by omega) pE3 (by omega) (by omega) fun E' hE hL => hlow E' hE
            (lt_of_lt_of_le hL (totalLength_moveFoot D (by omega) (by omega) hi).1)
        rw [moveFoot_moveFoot D hi htn hyL] at step
        have := S.add_mem ih step
        rw [sub_add_sub_cancel] at this
        exact this
    have hch := chain (k - 1 - (i + 1)) (by omega)
    rw [show i + 1 + (k - 1 - (i + 1)) = k - 1 by omega] at hch
    have he : V D = (V (D.moveFoot i (i + 1)) - V (D.moveFoot i (k - 1)))
        + V (D.moveFoot i k) := by
      rw [← sub_eq_zero, ← h]
      abel
    rw [he]
    exact S.add_mem hch mk

/-- A function with the four-term relation takes all its values in every submodule that contains
its values at the regular diagrams. -/
theorem mem_of_forall_isRegular {V : LinearChordDiagram → M} (hV : SatisfiesFourTerm V)
    (n : ℕ) (S : Submodule R M)
    (hS : ∀ D : LinearChordDiagram, D.degree = n → D.IsRegular → V D ∈ S)
    (D : LinearChordDiagram) (hD : D.degree = n) : V D ∈ S := by
  suffices H : ∀ L Q, ∀ D : LinearChordDiagram, D.degree = n → D.totalLength = L →
      D.squareLength = Q → V D ∈ S from H _ _ D hD rfl rfl
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ihL =>
  intro Q
  induction Q using Nat.strong_induction_on with
  | _ Q ihQ =>
  intro D hD hL hQ
  have hlow : ∀ E : LinearChordDiagram, E.degree = D.degree → E.totalLength < D.totalLength →
      V E ∈ S := fun E hE hlt => ihL E.totalLength (by omega) _ E (by omega) rfl rfl
  have hsq : ∀ E : LinearChordDiagram, E.degree = D.degree → E.totalLength = D.totalLength →
      E.squareLength < D.squareLength → V E ∈ S :=
    fun E hE he hlt => ihQ E.squareLength (by omega) E (by omega) (by omega) rfl
  by_cases hreg : D.IsRegular
  · exact hS D hD hreg
  · simp only [IsRegular, not_forall] at hreg
    obtain ⟨i, hi, hbad⟩ := hreg
    by_cases hA : i + 1 < D.pair (i + 1) ∧ D.pair (i + 1) < D.pair i
    · exact mem_of_nested_left hV S (by omega) hA.1 hA.2 hlow hsq
    · have hB : D.pair (i + 1) < D.pair i ∧ D.pair i < i := by
        by_contra hB
        exact hbad ⟨hA, hB⟩
      have hN : 2 * D.mirrored.degree = 2 * D.degree := rfl
      have p0 : D.mirrored.pair (2 * D.degree - 1 - (i + 1)) =
          2 * D.degree - 1 - D.pair (i + 1) := by
        rw [pair_mirrored D (by omega),
          show 2 * D.degree - 1 - (2 * D.degree - 1 - (i + 1)) = i + 1 by omega]
      have p1 : D.mirrored.pair (2 * D.degree - 1 - (i + 1) + 1) =
          2 * D.degree - 1 - D.pair i := by
        rw [pair_mirrored D (by omega),
          show 2 * D.degree - 1 - (2 * D.degree - 1 - (i + 1) + 1) = i by omega]
      have h := mem_of_nested_left hV.comp_mirrored S (D := D.mirrored)
        (i := 2 * D.degree - 1 - (i + 1)) (by omega) (by omega) (by omega)
        (fun E hE hlt => hlow _ hE (by rw [totalLength_mirrored]; rw [totalLength_mirrored] at hlt
                                       exact hlt))
        (fun E hE he hlt => by
          rw [totalLength_mirrored] at he
          rw [squareLength_mirrored] at hlt
          exact hsq _ hE (by rw [totalLength_mirrored]; exact he)
            (by rw [squareLength_mirrored]; exact hlt))
      simpa only [mirrored_mirrored] using h

end Span

/-- There are finitely many linear chord diagrams with a given number of chords. -/
theorem finite_degree_eq (n : ℕ) : Finite {D : LinearChordDiagram // D.degree = n} := by
  refine Finite.of_injective (fun D => fun j : Fin (2 * n) =>
    (⟨D.1.pair j, by
      have h := D.1.pair_lt_numFeet (i := (j : ℕ)) (by rw [D.2]; exact j.2)
      rw [D.2] at h
      exact h⟩ : Fin (2 * n))) ?_
  rintro ⟨D, hD⟩ ⟨E, hE⟩ h
  refine Subtype.ext (LinearChordDiagram.ext (hD.trans hE.symm) (funext fun j => ?_))
  by_cases hj : j < 2 * n
  · exact congrArg Fin.val (congrFun h ⟨j, hj⟩)
  · rw [(D.pair_eq_self j).2 (by omega), (E.pair_eq_self j).2 (by omega)]

end LinearChordDiagram

namespace ChordDiagram

open LinearChordDiagram

variable (R : Type*) [CommRing R]

/-- The classes of the regular linearised chord diagrams with `n` chords span the part of degree
`n` of the space of chord diagrams on a circle, over every commutative ring. -/
theorem degree_eq_span_regular (n : ℕ) :
    Space.degree R 1 n = Submodule.span R (Set.range fun D :
      {D : LinearChordDiagram // D.degree = n ∧ D.IsRegular} => D.1.circleClass R) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨E, hE, rfl⟩
    obtain ⟨D, hD, hDE⟩ := exists_circleClass_eq R E
    rw [SetLike.mem_coe, ← hDE]
    exact mem_of_forall_isRegular satisfiesFourTerm_circleClass n _
      (fun D' h h' => Submodule.subset_span (Set.mem_range.2
        ⟨(⟨D', h, h'⟩ : {D : LinearChordDiagram // D.degree = n ∧ D.IsRegular}), rfl⟩))
      D (hD.trans hE)
  · rintro _ ⟨⟨D, rfl, -⟩, rfl⟩
    exact D.circleClass_mem_degree

/-- The part of degree `n` of the space of unframed chord diagrams is the image of the part of
degree `n` of the space of chord diagrams. -/
theorem map_toReduced_degree (n : ℕ) :
    (Space.degree R 1 n).map (Space.toReduced R 1) = ReducedSpace.degree R 1 n := by
  rw [Space.degree, Submodule.map_span, ← Set.image_comp]
  rfl

/-- The part of degree `n` of the space of unframed chord diagrams is spanned by the images of the
regular linearised chord diagrams with `n` chords. -/
theorem reducedDegree_eq_span_regular (n : ℕ) :
    ReducedSpace.degree R 1 n = Submodule.span R (Set.range fun D :
      {D : LinearChordDiagram // D.degree = n ∧ D.IsRegular} =>
        Space.toReduced R 1 (D.1.circleClass R)) := by
  rw [← map_toReduced_degree R n, degree_eq_span_regular R n, Submodule.map_span,
    ← Set.range_comp]
  rfl

/-- The part of degree `n` of the space of unframed chord diagrams on a circle has dimension at
most the number of regular linearised chord diagrams with `n` chords. -/
theorem finrank_reducedDegree_le_regularCount (K : Type*) [Field K] (n : ℕ) :
    Module.Finite K (ReducedSpace.degree K 1 n) ∧
      Module.finrank K (ReducedSpace.degree K 1 n) ≤ regularCount n := by
  have := finite_degree_eq n
  have : Finite {D : LinearChordDiagram // D.degree = n ∧ D.IsRegular} :=
    Finite.of_injective
      (fun D : {D : LinearChordDiagram // D.degree = n ∧ D.IsRegular} =>
        (⟨D.1, D.2.1⟩ : {D : LinearChordDiagram // D.degree = n}))
      fun a b h => Subtype.ext (congrArg Subtype.val h :)
  have := Fintype.ofFinite {D : LinearChordDiagram // D.degree = n ∧ D.IsRegular}
  rw [reducedDegree_eq_span_regular K n]
  refine ⟨Module.Finite.span_of_finite K (Set.finite_range _), ?_⟩
  rw [regularCount, Nat.card_eq_fintype_card]
  exact finrank_range_le_card _

end ChordDiagram

end
