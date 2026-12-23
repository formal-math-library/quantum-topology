import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.FourTermSmall
import Canon.Lemmas.ChordDiagram.Order
import Canon.Lemmas.ChordDiagram.Product
import Canon.Lemmas.ChordDiagram.Splice
import Canon.Lemmas.ChordDiagram.DegreeFour
import Canon.Lemmas.ChordDiagram.ReducedDegreeFour
import Canon.Lemmas.ChordDiagram.Relabel
import Canon.Models.ChordSupport.Concat
import Canon.Models.ChordSupport.TwoLines
import Mathlib.Tactic

/-!
# Tests for the spaces of chord diagrams

Isolated chords of small diagrams are found by evaluation. The four-term relations of order three
of CDM p.98 are exhibited, and a four-term relation whose fixed chord joins two circles, with a
consequence on three circles (`fourTerm_two_circles`, `of_slide_three_circles`). Two linear
functionals on the free module on the chord diagrams vanish on the four-term relations: the sum
of the coefficients of the diagrams of a given order, and the coefficient of the diagram of two
crossing chords. They show which classes are not zero, and give the dimensions of the spaces of
chord diagrams of orders at most two (CDM p.106). The space of
unframed chord diagrams is the quotient of the space of chord diagrams by the classes of the
diagrams with an isolated chord, and equally by those of the diagrams with a chord joining two
neighbouring points (`ker_toReduced`, `ker_toReduced_eq_span_adjacent`); in terms of the
connected sum, this kernel consists of the multiples of the diagram with one chord
(`ker_toReduced_eq_range_connectedSum`, CDM 4.4.5). Both families of relations are homogeneous,
so that both spaces are the direct sums of their parts of degree `n` (`isInternal_degree`,
`isInternal_reduced_degree`). In order three there are five diagrams and every four-term
combination cancels in pairs or is one of the two relations of CDM p.98; the functions on the five
diagrams that satisfy these two relations give three independent functionals, so that the spaces
of order three have the dimensions three and one (CDM p.106). In order zero both spaces are
spanned by the circle without chords (`finrank_degree_zero`, `finrank_reduced_degree_zero`); a
sum of classes of two different orders lies in no part of degree `n`
(`of_one_chord_add_of_cross_not_mem_degree`, `reduced_of_empty_add_of_cross_not_mem_degree`); and
the projection onto the unframed space maps each part of degree `n` onto the part of degree `n`
(`map_toReduced_degree`).
-/

namespace ChordDiagram
namespace SpaceSanity

open Finsupp

variable {k : ℕ}

/-! ### Isolated chords -/

/-- The diagram with one chord has an isolated chord. -/
theorem isolated_one_chord : (OnCircles.mk ![[0, 0]] (by decide)).HasIsolatedChord := by decide

/-- Two chords that cross: neither is isolated. -/
theorem not_isolated_cross : ¬ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)).HasIsolatedChord := by
  decide

/-- Two chords that do not cross are both isolated. -/
theorem isolated_parallel : (OnCircles.mk ![[0, 1, 1, 0]] (by decide)).HasIsolatedChord := by
  decide

/-- An isolated chord need not have neighbouring feet: here the chord `0` is crossed by no chord
and separates the crossing chords `1`, `2` from the crossing chords `3`, `4`. -/
theorem isolated_separating :
    (OnCircles.mk ![[0, 1, 2, 1, 2, 0, 3, 4, 3, 4]] (by decide)).HasIsolatedChord := by decide

/-- Three chords that cross pairwise, and the three chords of which one crosses the two others:
no isolated chord. -/
theorem not_isolated_order_three :
    ¬ (OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide)).HasIsolatedChord ∧
      ¬ (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide)).HasIsolatedChord := by
  decide

/-- A chord that joins two circles is not isolated. -/
theorem not_isolated_joining : ¬ (OnCircles.mk ![[0], [0]] (by decide)).HasIsolatedChord := by
  decide

/-- A chord on one circle with a foot of a chord going to another circle on each side is not
isolated; with such feet on one side only, it is. -/
theorem not_isolated_two_circles :
    ¬ (OnCircles.mk ![[0, 1, 0, 2], [1, 2]] (by decide)).HasIsolatedChord ∧
      (OnCircles.mk ![[0, 0, 1, 2], [1, 2]] (by decide)).HasIsolatedChord := by
  decide

/-- On three circles, a chord of the first with a chord to the second circle on one side and a chord
to the third on the other is not isolated, although nothing joins its two sides. -/
theorem not_isolated_three_circles :
    ¬ (OnCircles.mk ![[0, 1, 0, 2], [1], [2]] (by decide)).HasIsolatedChord := by
  decide

/-- The circle without chords has no isolated chord. -/
theorem not_isolated_empty : ¬ (OnCircles.mk ![[]] (by decide)).HasIsolatedChord := by decide

/-- Of the two diagrams of order two on the circle, one has no isolated chord; of the five of
order three, two (CDM p.106: `A₂` and `A₃` are spanned by these). -/
theorem card_not_isolated :
    ((OnCircles.ofOrder 1 2).filter fun D => ¬ D.HasIsolatedChord).card = 1 ∧
      ((OnCircles.ofOrder 1 3).filter fun D => ¬ D.HasIsolatedChord).card = 2 := by
  decide

/-! ### Four-term relations -/

/-- Putting the letter `1` into the word `0 1 0` just after its first letter, and just after its
last letter. -/
theorem insertAfter_word :
    insertAfter ![[0, 1, 0]] 0 0 1 = ![[0, 1, 1, 0]] ∧
      insertAfter ![[0, 1, 0]] 0 2 1 = ![[0, 1, 0, 1]] := by
  decide

/-- Putting a letter into the second of two words, just after its first letter. -/
theorem insertAfter_two_circles : insertAfter ![[0], [0, 1]] 1 0 1 = ![[0], [0, 1, 1]] := by
  decide

/-- Three chords side by side, `0 0 1 1 2 2`: no two cross and none separates the two others. -/
abbrev threeApart : OnCircles 1 := OnCircles.mk ![[0, 0, 1, 1, 2, 2]] (by decide)

/-- Three parallel chords, `0 0 1 2 2 1`: no two cross and one separates the two others. -/
abbrev threeParallel : OnCircles 1 := OnCircles.mk ![[0, 0, 1, 2, 2, 1]] (by decide)

/-- Two crossing chords and a chord aside, `0 0 1 2 1 2`. -/
abbrev crossingApart : OnCircles 1 := OnCircles.mk ![[0, 0, 1, 2, 1, 2]] (by decide)

/-- One chord crossing the two others, which do not cross each other, `0 1 0 2 1 2`. -/
abbrev chain : OnCircles 1 := OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide)

/-- Three chords crossing pairwise, `0 1 2 0 1 2`. -/
abbrev triangle : OnCircles 1 := OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide)

/-- The first four-term relation of order three of CDM p.98: the two diagrams with three chords
that do not cross are equal modulo the four-term relations. -/
theorem fourTerm_order_three_parallel (R : Type*) [CommRing R] :
    single threeApart (1 : R) - single threeParallel 1 ∈ fourTerm R 1 := by
  have h₁ : IsCode (insertAt ![[0, 1, 1, 2, 0]] 0 0 2) := by decide
  have h₂ : IsCode (insertAfter ![[0, 1, 1, 2, 0]] 0 0 2) := by decide
  have h₃ : IsCode (insertAt ![[0, 1, 1, 2, 0]] 0 4 2) := by decide
  have h₄ : IsCode (insertAfter ![[0, 1, 1, 2, 0]] 0 4 2) := by decide
  have hmem : single (OnCircles.mk _ h₁) (1 : R) - single (OnCircles.mk _ h₂) 1
      + single (OnCircles.mk _ h₃) 1 - single (OnCircles.mk _ h₄) 1 ∈ fourTerm R 1 :=
    Submodule.subset_span
      ⟨_, 0, 2, 0, 0, 0, 4, h₁, h₂, h₃, h₄, by decide, by decide, by decide, rfl⟩
  have e0 : OnCircles.mk _ h₁ = crossingApart := Subtype.ext (show codes _ = codes _ by decide)
  have e1 : OnCircles.mk _ h₂ = threeParallel := Subtype.ext (show codes _ = codes _ by decide)
  have e2 : OnCircles.mk _ h₃ = threeApart := Subtype.ext (show codes _ = codes _ by decide)
  have e3 : OnCircles.mk _ h₄ = crossingApart := Subtype.ext (show codes _ = codes _ by decide)
  rw [e0, e1, e2, e3] at hmem
  convert hmem using 1
  abel

/-- The second four-term relation of order three of CDM p.98. -/
theorem fourTerm_order_three (R : Type*) [CommRing R] :
    single crossingApart (1 : R) - (2 : R) • single chain 1 + single triangle 1
      ∈ fourTerm R 1 := by
  have h₁ : IsCode (insertAt ![[1, 0, 1, 0, 2]] 0 0 2) := by decide
  have h₂ : IsCode (insertAfter ![[1, 0, 1, 0, 2]] 0 0 2) := by decide
  have h₃ : IsCode (insertAt ![[1, 0, 1, 0, 2]] 0 2 2) := by decide
  have h₄ : IsCode (insertAfter ![[1, 0, 1, 0, 2]] 0 2 2) := by decide
  have hmem : single (OnCircles.mk _ h₁) (1 : R) - single (OnCircles.mk _ h₂) 1
      + single (OnCircles.mk _ h₃) 1 - single (OnCircles.mk _ h₄) 1 ∈ fourTerm R 1 :=
    Submodule.subset_span
      ⟨_, 1, 2, 0, 0, 0, 2, h₁, h₂, h₃, h₄, by decide, by decide, by decide, rfl⟩
  have e0 : OnCircles.mk _ h₁ = crossingApart := Subtype.ext (show codes _ = codes _ by decide)
  have e1 : OnCircles.mk _ h₂ = chain := Subtype.ext (show codes _ = codes _ by decide)
  have e2 : OnCircles.mk _ h₃ = triangle := Subtype.ext (show codes _ = codes _ by decide)
  have e3 : OnCircles.mk _ h₄ = chain := Subtype.ext (show codes _ = codes _ by decide)
  rw [e0, e1, e2, e3] at hmem
  convert hmem using 1
  rw [two_smul]
  abel

/-- A four-term relation on two circles in which the fixed chord, the chord `1`, joins the two
circles: the free foot of the moving chord `2` stands before and after the foot of the fixed chord
on the first circle, and before and after its foot on the second circle. -/
theorem fourTerm_two_circles (R : Type*) [CommRing R] :
    single (OnCircles.mk ![[0, 2, 1, 2], [0, 1]] (by decide)) (1 : R)
      - single (OnCircles.mk ![[0, 1, 2, 2], [0, 1]] (by decide)) 1
      + single (OnCircles.mk ![[0, 1, 2], [0, 2, 1]] (by decide)) 1
      - single (OnCircles.mk ![[0, 1, 2], [0, 1, 2]] (by decide)) 1 ∈ fourTerm R 2 := by
  have h₁ : IsCode (insertAt ![[0, 1, 2], [0, 1]] 0 1 2) := by decide
  have h₂ : IsCode (insertAfter ![[0, 1, 2], [0, 1]] 0 1 2) := by decide
  have h₃ : IsCode (insertAt ![[0, 1, 2], [0, 1]] 1 1 2) := by decide
  have h₄ : IsCode (insertAfter ![[0, 1, 2], [0, 1]] 1 1 2) := by decide
  have hmem : single (OnCircles.mk _ h₁) (1 : R) - single (OnCircles.mk _ h₂) 1
      + single (OnCircles.mk _ h₃) 1 - single (OnCircles.mk _ h₄) 1 ∈ fourTerm R 2 :=
    Submodule.subset_span
      ⟨_, 1, 2, 0, 1, 1, 1, h₁, h₂, h₃, h₄, by decide, by decide, by decide, rfl⟩
  have e0 : OnCircles.mk _ h₁ = OnCircles.mk ![[0, 2, 1, 2], [0, 1]] (by decide) :=
    Subtype.ext (show codes _ = codes _ by decide)
  have e1 : OnCircles.mk _ h₂ = OnCircles.mk ![[0, 1, 2, 2], [0, 1]] (by decide) :=
    Subtype.ext (show codes _ = codes _ by decide)
  have e2 : OnCircles.mk _ h₃ = OnCircles.mk ![[0, 1, 2], [0, 2, 1]] (by decide) :=
    Subtype.ext (show codes _ = codes _ by decide)
  have e3 : OnCircles.mk _ h₄ = OnCircles.mk ![[0, 1, 2], [0, 1, 2]] (by decide) :=
    Subtype.ext (show codes _ = codes _ by decide)
  rw [e0, e1, e2, e3] at hmem
  exact hmem

/-- The four diagrams of `fourTerm_two_circles` are different from each other. -/
theorem fourTerm_two_circles_ne :
    [OnCircles.mk ![[0, 2, 1, 2], [0, 1]] (by decide),
      OnCircles.mk ![[0, 1, 2, 2], [0, 1]] (by decide),
      OnCircles.mk ![[0, 1, 2], [0, 2, 1]] (by decide),
      OnCircles.mk ![[0, 1, 2], [0, 1, 2]] (by decide)].Nodup := by
  decide +kernel

/-! ### The four-term relations are homogeneous -/

/-- The sum of the coefficients of the diagrams of order `n`, a linear functional on the free
module on the chord diagrams. -/
noncomputable def orderSum (R : Type*) [CommRing R] (k n : ℕ) : (OnCircles k →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun D : OnCircles k => if D.order = n then (1 : R) else 0

theorem orderSum_single (R : Type*) [CommRing R] (n : ℕ) (D : OnCircles k) (r : R) :
    orderSum R k n (single D r) = if D.order = n then r else 0 := by
  unfold orderSum
  rw [Finsupp.linearCombination_single]
  split_ifs <;> simp

/-- Putting one more letter into a family of words gives a diagram of order half the new number
of letters. -/
theorem order_mk_insertAt {w : Fin k → List ℕ} {c : Fin k} {i b : ℕ} (hi : i ≤ (w c).length)
    (h : IsCode (insertAt w c i b)) :
    (OnCircles.mk _ h).order = ((flat w).length + 1) / 2 := by
  rw [OnCircles.order_mk, ← length_flat, length_flat_insertAt w c hi b]

/-- The four-term relations are homogeneous: the sum of the coefficients of the diagrams of a
given order vanishes on them. -/
theorem orderSum_eq_zero_of_mem_fourTerm (R : Type*) [CommRing R] (n : ℕ) {x : OnCircles k →₀ R}
    (hx : x ∈ fourTerm R k) : orderSum R k n x = 0 := by
  have hle : fourTerm R k ≤ LinearMap.ker (orderSum R k n) := by
    apply Submodule.span_le.mpr
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, -, rfl⟩
    have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp ha₂).1
    have e₁ := order_mk_insertAt hi₁.le h₁
    have e₂ : (OnCircles.mk _ h₂).order = ((flat w).length + 1) / 2 :=
      order_mk_insertAt (Nat.succ_le_of_lt hi₁) h₂
    have e₃ := order_mk_insertAt hi₂.le h₃
    have e₄ : (OnCircles.mk _ h₄).order = ((flat w).length + 1) / 2 :=
      order_mk_insertAt (Nat.succ_le_of_lt hi₂) h₄
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_add, map_sub, orderSum_single, e₁, e₂, e₃, e₄]
    split_ifs <;> simp
  exact LinearMap.mem_ker.mp (hle hx)

/-- No chord diagram is a combination of four-term relations. -/
theorem single_not_mem_fourTerm (D : OnCircles k) : single D (1 : ℚ) ∉ fourTerm ℚ k := by
  intro h
  have := orderSum_eq_zero_of_mem_fourTerm ℚ D.order h
  rw [orderSum_single, if_pos rfl] at this
  exact one_ne_zero this

/-- The class of a chord diagram in the space of chord diagrams over the rationals is not
zero. -/
theorem of_ne_zero (D : OnCircles k) : Space.of ℚ D ≠ 0 := by
  intro h
  exact single_not_mem_fourTerm D ((Submodule.Quotient.mk_eq_zero (fourTerm ℚ k)).mp h)

/-! ### The diagram of two crossing chords -/

/-- Whether a word reads `x y x y` with two different letters. -/
def isCrossWord : List ℕ → Bool
  | [x, y, x', y'] => x == x' && y == y' && x != y
  | _ => false

theorem length_of_isCrossWord {l : List ℕ} (h : isCrossWord l = true) : l.length = 4 := by
  rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨s, _ | ⟨t, u⟩⟩⟩⟩⟩ <;> simp [isCrossWord] at h ⊢

/-- A Gauss code on one circle gives the diagram of two crossing chords exactly when its word
reads `x y x y`. -/
theorem mk_eq_cross_iff {v : Fin 1 → List ℕ} (hv : IsCode v) :
    OnCircles.mk v hv = OnCircles.mk ![[0, 1, 0, 1]] (by decide) ↔ isCrossWord (v 0) = true := by
  constructor
  · intro h
    obtain ⟨r, f, hf, hv'⟩ := (OnCircles.mk_eq_mk_iff (w := ![[0, 1, 0, 1]]) (by decide) hv).mp h
    have h01 : f 0 ≠ f 1 := fun h' => by
      have := hf 0 (by decide) 1 (by decide) h'
      omega
    have hv0 := hv' 0
    rw [← List.rotate_mod] at hv0
    have hlt : r 0 % 4 < 4 := Nat.mod_lt _ (by norm_num)
    simp only [Matrix.cons_val_zero, List.length_cons, List.length_nil] at hv0
    rw [hv0]
    interval_cases (r 0 % 4) <;> simp [isCrossWord, h01, Ne.symm h01]
  · intro h
    rcases hv0 : v 0 with _ | ⟨x, _ | ⟨y, _ | ⟨x', _ | ⟨y', _ | ⟨t, u⟩⟩⟩⟩⟩ <;>
      rw [hv0] at h <;> simp [isCrossWord] at h
    obtain ⟨⟨rfl, rfl⟩, hxy⟩ := h
    refine (OnCircles.mk_eq_mk_iff (w := ![[0, 1, 0, 1]]) (by decide) hv).mpr
      ⟨fun _ => 0, fun n => if n = 0 then x else y, ?_, ?_⟩
    · intro a ha b hb hab
      have ha' : a = 0 ∨ a = 1 := by
        have : a ∈ [0, 1, 0, 1] := ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        tauto
      have hb' : b = 0 ∨ b = 1 := by
        have : b ∈ [0, 1, 0, 1] := hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        tauto
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all
    · intro c
      obtain rfl : c = 0 := Subsingleton.elim _ _
      rw [hv0]
      simp

/-- The four words of a four-term relation on one circle: those that read `x y x y` come in
pairs of opposite signs. -/
theorem isCrossWord_fourTerm (l : List ℕ) (a b i₁ i₂ : ℕ) (h₁ : l[i₁]? = some a)
    (h₂ : l[i₂]? = some a) (hne : i₁ ≠ i₂) :
    (if isCrossWord (l.insertIdx i₁ b) = true then (1 : ℚ) else 0)
      - (if isCrossWord (l.insertIdx (i₁ + 1) b) = true then 1 else 0)
      + (if isCrossWord (l.insertIdx i₂ b) = true then 1 else 0)
      - (if isCrossWord (l.insertIdx (i₂ + 1) b) = true then 1 else 0) = 0 := by
  have hi₁ : i₁ < l.length := (List.getElem?_eq_some_iff.mp h₁).1
  have hi₂ : i₂ < l.length := (List.getElem?_eq_some_iff.mp h₂).1
  by_cases hlen : l.length = 3
  · obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.mp hlen
    simp only [List.length_cons, List.length_nil] at hi₁ hi₂
    interval_cases i₁ <;> interval_cases i₂ <;> simp at hne h₁ h₂ <;> subst_vars <;>
      simp [isCrossWord, List.insertIdx_succ_cons] <;>
      first
        | (intros; assumption)
        | (split_ifs <;> first | (exfalso; omega) | norm_num)
  · have hfalse : ∀ i, i ≤ l.length → isCrossWord (l.insertIdx i b) = false := by
      intro i hi
      by_contra hc
      have := length_of_isCrossWord (Bool.eq_true_of_not_eq_false hc)
      rw [List.length_insertIdx_of_le_length hi] at this
      omega
    rw [hfalse i₁ hi₁.le, hfalse (i₁ + 1) hi₁, hfalse i₂ hi₂.le, hfalse (i₂ + 1) hi₂]
    simp

/-- The coefficient of the diagram of two crossing chords vanishes on the four-term relations:
the only four-term relation among the diagrams of order two is trivial (CDM p.106). -/
theorem apply_cross_eq_zero_of_mem_fourTerm {x : OnCircles 1 →₀ ℚ} (hx : x ∈ fourTerm ℚ 1) :
    x (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) = 0 := by
  have hle : fourTerm ℚ 1
      ≤ LinearMap.ker (Finsupp.lapply (R := ℚ) (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) := by
    apply Submodule.span_le.mpr
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    obtain rfl : c₁ = 0 := Subsingleton.elim _ _
    obtain rfl : c₂ = 0 := Subsingleton.elim _ _
    have hne' : i₁ ≠ i₂ := fun h' => hne (by rw [h'])
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_add, map_sub, Finsupp.lapply_apply, Finsupp.single_apply, mk_eq_cross_iff]
    exact isCrossWord_fourTerm (w 0) a b i₁ i₂ ha₁ ha₂ hne'
  exact LinearMap.mem_ker.mp (hle hx)

/-- The difference of the two diagrams of order two is not a combination of four-term
relations. -/
theorem cross_sub_parallel_not_mem_fourTerm :
    single (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) (1 : ℚ)
      - single (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) 1 ∉ fourTerm ℚ 1 := by
  intro h
  have h0 := apply_cross_eq_zero_of_mem_fourTerm h
  have hne : OnCircles.mk ![[0, 0, 1, 1]] (by decide) ≠ OnCircles.mk ![[0, 1, 0, 1]] (by decide) := by
    decide
  rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm] at h0
  norm_num at h0

/-! ### One-term relations -/

/-- The coefficient of a diagram without isolated chord vanishes on the one-term relations. -/
theorem apply_eq_zero_of_mem_oneTerm {D : OnCircles k} (hD : ¬ D.HasIsolatedChord)
    {x : OnCircles k →₀ ℚ} (hx : x ∈ oneTerm ℚ k) : x D = 0 := by
  have hle : oneTerm ℚ k ≤ LinearMap.ker (Finsupp.lapply (R := ℚ) D) := by
    apply Submodule.span_le.mpr
    rintro x ⟨D', hD', rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.single_apply, if_neg]
    rintro rfl
    exact hD hD'
  exact LinearMap.mem_ker.mp (hle hx)

/-- The diagram of two crossing chords is not a combination of four-term and one-term
relations. -/
theorem single_cross_not_mem_sup :
    single (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) (1 : ℚ) ∉ fourTerm ℚ 1 ⊔ oneTerm ℚ 1 := by
  intro h
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h
  have h1 := apply_cross_eq_zero_of_mem_fourTerm hy
  have h2 := apply_eq_zero_of_mem_oneTerm (D := OnCircles.mk ![[0, 1, 0, 1]] (by decide))
    (by decide) hz
  have h3 := congrArg (fun x : OnCircles 1 →₀ ℚ => x (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) hyz
  simp only [Finsupp.add_apply, h1, h2, Finsupp.single_eq_same] at h3
  norm_num at h3

/-! ### The spaces of chord diagrams -/

/-- The two diagrams of three chords that do not cross have the same class in the space of chord
diagrams (CDM p.98). -/
theorem of_three_parallel (R : Type*) [CommRing R] :
    Space.of R threeApart = Space.of R threeParallel := by
  rw [← sub_eq_zero]
  exact (Submodule.Quotient.mk_eq_zero (fourTerm R 1)).mpr (fourTerm_order_three_parallel R)

/-- The class of the diagram of three chords crossing pairwise, in terms of the two other
diagrams of order three with crossing chords (CDM p.98). -/
theorem of_triangle (R : Type*) [CommRing R] :
    Space.of R triangle = (2 : R) • Space.of R chain - Space.of R crossingApart := by
  have h := (Submodule.Quotient.mk_eq_zero (fourTerm R 1)).mpr (fourTerm_order_three R)
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul] at h
  change Space.of R crossingApart - (2 : R) • Space.of R chain + Space.of R triangle = 0 at h
  rw [← sub_eq_zero, ← h]
  abel

/-- A consequence of a four-term relation whose fixed chord joins two circles. On three circles,
the chord `2` has both feet on the first circle, and the chords `0` and `1` go from the first
circle to the second and to the third. The foot of the chord `1` on the third circle is alone
there, so that a foot of the chord `2` slides across the other foot of the chord `1`: the diagram
in which the chord `2` separates the feet of the chords `0` and `1` and the diagram in which it
does not are different, and have the same class in the space of chord diagrams. -/
theorem of_slide_three_circles (R : Type*) [CommRing R] :
    OnCircles.mk ![[0, 2, 1, 2], [0], [1]] (by decide)
        ≠ OnCircles.mk ![[0, 1, 2, 2], [0], [1]] (by decide) ∧
      Space.of R (OnCircles.mk ![[0, 2, 1, 2], [0], [1]] (by decide))
        = Space.of R (OnCircles.mk ![[0, 1, 2, 2], [0], [1]] (by decide)) := by
  refine ⟨by decide +kernel, ?_⟩
  have h₁ : IsCode (insertAt ![[0, 1, 2], [0], [1]] 0 1 2) := by decide
  have h₂ : IsCode (insertAfter ![[0, 1, 2], [0], [1]] 0 1 2) := by decide
  have h₃ : IsCode (insertAt ![[0, 1, 2], [0], [1]] 2 0 2) := by decide
  have h₄ : IsCode (insertAfter ![[0, 1, 2], [0], [1]] 2 0 2) := by decide
  have hmem : single (OnCircles.mk _ h₁) (1 : R) - single (OnCircles.mk _ h₂) 1
      + single (OnCircles.mk _ h₃) 1 - single (OnCircles.mk _ h₄) 1 ∈ fourTerm R 3 :=
    Submodule.subset_span
      ⟨_, 1, 2, 0, 2, 1, 0, h₁, h₂, h₃, h₄, by decide, by decide, by decide, rfl⟩
  have e0 : OnCircles.mk _ h₁ = OnCircles.mk ![[0, 2, 1, 2], [0], [1]] (by decide) :=
    Subtype.ext (show codes _ = codes _ by decide)
  have e1 : OnCircles.mk _ h₂ = OnCircles.mk ![[0, 1, 2, 2], [0], [1]] (by decide) :=
    Subtype.ext (show codes _ = codes _ by decide)
  have e2 : OnCircles.mk _ h₃ = OnCircles.mk _ h₄ :=
    Subtype.ext (show codes _ = codes _ by decide)
  rw [e0, e1, e2, add_sub_cancel_right] at hmem
  rw [← sub_eq_zero]
  exact (Submodule.Quotient.mk_eq_zero (fourTerm R 3)).mpr hmem

/-- The two diagrams of order two have different classes in the space of chord diagrams. -/
theorem of_cross_ne_of_parallel :
    Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
      ≠ Space.of ℚ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
  intro h
  rw [← sub_eq_zero] at h
  exact cross_sub_parallel_not_mem_fourTerm ((Submodule.Quotient.mk_eq_zero (fourTerm ℚ 1)).mp h)

/-- A diagram with an isolated chord has class zero in the space of unframed chord diagrams. -/
theorem reduced_of_eq_zero {D : OnCircles k} (h : D.HasIsolatedChord) : ReducedSpace.of ℚ D = 0 :=
  (Submodule.Quotient.mk_eq_zero (fourTerm ℚ k ⊔ oneTerm ℚ k)).mpr
    (Submodule.mem_sup_right (Submodule.subset_span ⟨D, h, rfl⟩))

/-- The diagram with one chord has class zero in the space of unframed chord diagrams. -/
theorem reduced_of_one_chord : ReducedSpace.of ℚ (OnCircles.mk ![[0, 0]] (by decide)) = 0 :=
  reduced_of_eq_zero (by decide)

/-- The diagram of two chords that do not cross has class zero in the space of unframed chord
diagrams, although it is not zero in the space of chord diagrams. -/
theorem reduced_of_parallel :
    ReducedSpace.of ℚ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) = 0 :=
  reduced_of_eq_zero (by decide)

/-- The diagram of two crossing chords has a class that is not zero in the space of unframed
chord diagrams. -/
theorem reduced_of_cross_ne_zero :
    ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ≠ 0 := by
  intro h
  exact single_cross_not_mem_sup
    ((Submodule.Quotient.mk_eq_zero (fourTerm ℚ 1 ⊔ oneTerm ℚ 1)).mp h)


/-! ### The unframed space as a quotient of the space of chord diagrams -/

/-- A chord of the diagram joins two neighbouring points of a circle: in one of the codes of the
diagram the word of some circle begins with the same letter twice. -/
def HasAdjacentChord (D : OnCircles k) : Prop :=
  ∃ w ∈ D.1, ∃ (c : Fin k) (a : ℕ) (v : List ℕ), w c = a :: a :: v

/-- The projection of the space of chord diagrams onto the space of unframed chord diagrams. -/
noncomputable def toReduced (R : Type*) [CommRing R] (k : ℕ) : Space R k →ₗ[R] ReducedSpace R k :=
  (fourTerm R k).liftQ (fourTerm R k ⊔ oneTerm R k).mkQ fun _ hx =>
    LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left hx))

/-- The projection sends the class of a diagram to its class. -/
theorem toReduced_of (R : Type*) [CommRing R] (D : OnCircles k) :
    toReduced R k (Space.of R D) = ReducedSpace.of R D :=
  rfl

/-- The projection is onto. -/
theorem toReduced_surjective (R : Type*) [CommRing R] (k : ℕ) :
    Function.Surjective (toReduced R k) := by
  intro y
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- A chord joining two neighbouring points is an isolated chord. -/
theorem hasIsolatedChord_of_hasAdjacentChord {D : OnCircles k} (h : HasAdjacentChord D) :
    D.HasIsolatedChord := by
  obtain ⟨w, hw, c, a, v, hwc⟩ := h
  refine ⟨w, hw, c, a, ?_, [], ?_, v, ?_, ?_, ?_⟩
  · rw [hwc]; exact List.mem_cons_self
  · rw [List.mem_inits]; exact List.nil_prefix
  · rw [hwc, List.mem_tails]; exact ⟨[a, a], rfl⟩
  · rw [hwc]; rfl
  · intro x hx; simp at hx

/-- Modulo the four-term relations, a diagram with an isolated chord is a diagram in which that
chord joins two neighbouring points: one foot of the chord is moved across the stretch between its
feet, which no other chord leaves. -/
theorem exists_hasAdjacentChord_of_hasIsolatedChord (R : Type*) [CommRing R] {D : OnCircles k}
    (h : D.HasIsolatedChord) :
    ∃ D' : OnCircles k, HasAdjacentChord D' ∧ Space.of R D = Space.of R D' := by
  obtain ⟨S, hS, c, a, -, u, -, v, -, hSc, hu⟩ := h
  obtain ⟨hcode, rfl⟩ := OnCircles.exists_mk_of_mem hS
  set w := Function.update S c ([a] ++ u ++ v) with hw
  have hwc : w c = [a] ++ u ++ v := Function.update_self ..
  have e1 : insertAt w c ([a].length + u.length) a = S := by
    unfold insertAt
    rw [hwc, hw, Function.update_idem, ← List.length_append, insertIdx_append_length]
    have : [a] ++ u ++ a :: v = S c := by rw [hSc]; simp
    rw [this, Function.update_eq_self]
  have e2 : insertAt w c [a].length a = Function.update S c (a :: a :: (u ++ v)) := by
    unfold insertAt
    rw [hwc, hw, Function.update_idem]
    simp
  have hmiss : IsCodeMissing w a :=
    IsCodeMissing.of_isCode_insertAt (c := c) (p := [a].length + u.length)
      (by rw [hwc]; simp; omega) (by rw [e1]; exact hcode)
  have hcode2 : IsCode (Function.update S c (a :: a :: (u ++ v))) := by
    rw [← e2]
    exact hmiss.isCode_insertAt c (by rw [hwc]; simp)
  have key := Space.ofWords_insertAt_stretch R hmiss c [a] u v hwc (fun x hx _ => hu x hx)
  rw [e1, e2, Space.ofWords_of_isCode R hcode, Space.ofWords_of_isCode R hcode2] at key
  refine ⟨OnCircles.mk _ hcode2, ?_, key⟩
  set T := Function.update S c (a :: a :: (u ++ v)) with hT
  refine ⟨standardize T, standardize_mem_codes T, c, (flat T).idxOf a,
    (u ++ v).map (fun x => (flat T).idxOf x), ?_⟩
  rw [standardize_apply, hT, Function.update_self, List.map_cons, List.map_cons]

/-- The space of unframed chord diagrams is the quotient of the space of chord diagrams by the
classes of the diagrams with an isolated chord (CDM, Definition 4.4.2): these classes span the
kernel of the projection. -/
theorem ker_toReduced (R : Type*) [CommRing R] (k : ℕ) :
    LinearMap.ker (toReduced R k)
      = Submodule.span R (Space.of R '' {D : OnCircles k | D.HasIsolatedChord}) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := Space.mkQ_surjective R y
    have hx : x ∈ fourTerm R k ⊔ oneTerm R k :=
      (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hy)
    obtain ⟨f, hf, o, ho, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, (Space.mkQ_eq_zero_iff R).mpr hf, zero_add]
    have hle : oneTerm R k ≤ (Submodule.span R
        (Space.of R '' {D : OnCircles k | D.HasIsolatedChord})).comap (Space.mkQ R k) := by
      apply Submodule.span_le.mpr
      rintro x ⟨D, hD, rfl⟩
      exact Submodule.subset_span ⟨D, hD, rfl⟩
    exact hle ho
  · apply Submodule.span_le.mpr
    rintro y ⟨D, hD, rfl⟩
    exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_sup_right (Submodule.subset_span ⟨D, hD, rfl⟩)))

/-- The kernel of the projection is also spanned by the classes of the diagrams with a chord
joining two neighbouring points, the framing independence relations of Chmutov and Duzhin and of
Le and Murakami: modulo the four-term relations the two families of diagrams span the same
subspace. -/
theorem ker_toReduced_eq_span_adjacent (R : Type*) [CommRing R] (k : ℕ) :
    LinearMap.ker (toReduced R k)
      = Submodule.span R (Space.of R '' {D : OnCircles k | HasAdjacentChord D}) := by
  rw [ker_toReduced]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨D, hD, rfl⟩
    obtain ⟨D', hD', e⟩ := exists_hasAdjacentChord_of_hasIsolatedChord R hD
    rw [e]
    exact Submodule.subset_span ⟨D', hD', rfl⟩
  · apply Submodule.span_mono
    rintro y ⟨D, hD, rfl⟩
    exact ⟨D, hasIsolatedChord_of_hasAdjacentChord hD, rfl⟩

/-- A diagram in which a chord joins two neighbouring points of the `c`-th circle is the
connected sum, along that circle, of the diagram `Θ` with one chord and the diagram without that
chord. -/
theorem of_mem_range_connectedSum_of_hasAdjacentChord (R : Type*) [CommRing R] {D : OnCircles k}
    (h : HasAdjacentChord D) :
    ∃ i : Fin k, Space.of R D
      ∈ LinearMap.range (Space.connectedSum i (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))) := by
  obtain ⟨w, hw, c, a, v, hwc⟩ := h
  obtain ⟨hcode, rfl⟩ := OnCircles.exists_mk_of_mem hw
  set w' := Function.update w c v with hw'
  have hpre : w = prependAt w' c [a, a] := by
    unfold prependAt
    rw [hw', Function.update_self, Function.update_idem]
    have : [a, a] ++ v = w c := by rw [hwc]; rfl
    rw [this, Function.update_eq_self]
  have hcount : ∀ x, (flat w).count x = [a, a].count x + (flat w').count x := by
    intro x
    conv_lhs => rw [hpre]
    exact count_flat_prependAt w' c [a, a] x
  have ha' : a ∉ flat w' := by
    have h2 : (flat w).count a = 2 := by
      refine isCode_iff_flat.mp hcode a (mem_flat.mpr ⟨c, ?_⟩)
      rw [hwc]; exact List.mem_cons_self
    have h3 := hcount a
    rw [h2] at h3
    simp at h3
    exact List.count_eq_zero.mp h3
  have hcode' : IsCode w' := by
    rw [isCode_iff_count]
    intro x
    have h1 := isCode_iff_count.mp hcode x
    have h2 := hcount x
    by_cases hx : x = a
    · subst hx
      exact Or.inl (List.count_eq_zero.mpr ha')
    · have h3 : [a, a].count x = 0 := by
        rw [List.count_eq_zero]
        simp [hx]
      rw [h3, zero_add] at h2
      rw [← h2]
      exact h1
  set g : ℕ → ℕ := fun x => if x = a then 1 else 2 * x with hg
  have hinj : ∀ x ∈ flat w, ∀ y ∈ flat w, g x = g y → x = y := by
    intro x _ y _ hxy
    simp only [hg] at hxy
    split_ifs at hxy with h1 h2 h2
    · rw [h1, h2]
    · omega
    · omega
    · omega
  have hsum : sumWords c ![[0, 0]] w' = fun d => (w d).map g := by
    funext d
    unfold sumWords spliceWords prependAt
    by_cases hd : d = c
    · subst hd
      rw [Function.update_self, hwc]
      show List.map (fun a => 2 * a + 1) [0, 0] ++ List.map (fun a => 2 * a) (w' d)
        = List.map g (a :: a :: v)
      rw [hw', Function.update_self]
      have : v.map g = v.map fun a => 2 * a := by
        apply List.map_congr_left
        intro x hx
        have hxa : x ≠ a := by
          rintro rfl
          exact ha' (mem_flat.mpr ⟨d, by rw [hw', Function.update_self]; exact hx⟩)
        simp [hg, hxa]
      simp only [List.map_cons, List.map_nil, this]
      simp [hg]
    · rw [Function.update_of_ne hd, hw', Function.update_of_ne hd]
      apply List.map_congr_left
      intro x hx
      have hxa : x ≠ a := by
        rintro rfl
        exact ha' (mem_flat.mpr ⟨d, by rw [hw', Function.update_of_ne hd]; exact hx⟩)
      simp [hg, hxa]
  refine ⟨c, Space.of R (OnCircles.mk w' hcode'), ?_⟩
  rw [Space.connectedSum_of_mk_eq_of]
  congr 1
  rw [← OnCircles.mk_map hcode g hinj]
  exact Subtype.ext (congrArg codes hsum)

/-- In terms of the connected sum, the kernel of the projection onto the space of unframed chord
diagrams is spanned by the connected sums, along the `k` circles, of the diagram `Θ` with one
chord and arbitrary elements. -/
theorem ker_toReduced_eq_iSup_range_connectedSum (R : Type*) [CommRing R] (k : ℕ) :
    LinearMap.ker (toReduced R k) = ⨆ i : Fin k, LinearMap.range
      (Space.connectedSum i (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))) := by
  apply le_antisymm
  · rw [ker_toReduced_eq_span_adjacent]
    apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    obtain ⟨i, hi⟩ := of_mem_range_connectedSum_of_hasAdjacentChord R hD
    exact (le_iSup (fun i : Fin k => LinearMap.range
      (Space.connectedSum i (Space.of R (OnCircles.mk ![[0, 0]] (by decide))))) i) hi
  · apply iSup_le
    rintro i _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    have h := Space.toReduced_connectedSum (R := R) i
      (Space.of R (OnCircles.mk ![[0, 0]] (by decide))) x
    have e : toReduced R k = Space.toReduced R k := rfl
    have e1 : toReduced R 1 = Space.toReduced R 1 := rfl
    rw [e, h, ← e1, toReduced_of,
      ReducedSpace.of_eq_zero_of_hasIsolatedChord R (by decide), map_zero, LinearMap.zero_apply]

/-- On the circle, the kernel of the projection onto the space of unframed chord diagrams is the
set of the products, that is the connected sums, of the diagram `Θ` with one chord and the
elements of the space of chord diagrams: it is the ideal generated by `Θ`, and `A = Aᶠʳ/(Θ)`
(CDM 4.4.5). -/
theorem ker_toReduced_eq_range_connectedSum (R : Type*) [CommRing R] :
    LinearMap.ker (toReduced R 1) = LinearMap.range
      (Space.connectedSum 0 (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))) := by
  rw [ker_toReduced_eq_iSup_range_connectedSum, iSup_unique]
  rfl

/-! ### The grading by the number of chords -/

/-- The part of order `n` of a combination of chord diagrams: its terms with a diagram of order
`n`. -/
noncomputable def orderPart (R : Type*) [CommRing R] (k n : ℕ) :
    (OnCircles k →₀ R) →ₗ[R] (OnCircles k →₀ R) :=
  Finsupp.linearCombination R fun D : OnCircles k => if D.order = n then single D (1 : R) else 0

theorem orderPart_single (R : Type*) [CommRing R] (n : ℕ) (D : OnCircles k) (r : R) :
    orderPart R k n (single D r) = if D.order = n then single D r else 0 := by
  unfold orderPart
  rw [Finsupp.linearCombination_single]
  split_ifs <;> simp

/-- The four-term relations are homogeneous: the part of order `n` of a combination of four-term
relations is a combination of four-term relations. -/
theorem orderPart_mem_fourTerm (R : Type*) [CommRing R] (n : ℕ) {x : OnCircles k →₀ R}
    (hx : x ∈ fourTerm R k) : orderPart R k n x ∈ fourTerm R k := by
  have hle : fourTerm R k ≤ (fourTerm R k).comap (orderPart R k n) := by
    apply Submodule.span_le.mpr
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp ha₂).1
    have e₁ := order_mk_insertAt hi₁.le h₁
    have e₂ : (OnCircles.mk _ h₂).order = ((flat w).length + 1) / 2 :=
      order_mk_insertAt (Nat.succ_le_of_lt hi₁) h₂
    have e₃ := order_mk_insertAt hi₂.le h₃
    have e₄ : (OnCircles.mk _ h₄).order = ((flat w).length + 1) / 2 :=
      order_mk_insertAt (Nat.succ_le_of_lt hi₂) h₄
    rw [SetLike.mem_coe, Submodule.mem_comap]
    simp only [map_add, map_sub, orderPart_single, e₁, e₂, e₃, e₄]
    split_ifs
    · exact Submodule.subset_span ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    · simp
  exact hle hx

/-- The one-term relations are homogeneous. -/
theorem orderPart_mem_oneTerm (R : Type*) [CommRing R] (n : ℕ) {x : OnCircles k →₀ R}
    (hx : x ∈ oneTerm R k) : orderPart R k n x ∈ oneTerm R k := by
  have hle : oneTerm R k ≤ (oneTerm R k).comap (orderPart R k n) := by
    apply Submodule.span_le.mpr
    rintro x ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, orderPart_single]
    split_ifs
    · exact Submodule.subset_span ⟨D, hD, rfl⟩
    · simp
  exact hle hx

/-- The quotient of the free module on the chord diagrams by a homogeneous submodule is the direct
sum of the spans of the classes of the diagrams of each order. -/
theorem isInternal_of_homogeneous (R : Type*) [CommRing R] (p : Submodule R (OnCircles k →₀ R))
    (hp : ∀ n, p ≤ p.comap (orderPart R k n)) :
    DirectSum.IsInternal fun n : ℕ =>
      Submodule.span R ((fun D : OnCircles k => p.mkQ (single D 1)) '' {D | D.order = n}) := by
  have hπ : ∀ (n : ℕ) (D : OnCircles k), p.mapQ p (orderPart R k n) (hp n) (p.mkQ (single D 1))
      = if D.order = n then p.mkQ (single D 1) else 0 := by
    intro n D
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, orderPart_single]
    split_ifs <;> simp
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro n
    rw [Submodule.disjoint_def]
    intro y hy hy'
    have h1 : Submodule.span R ((fun D : OnCircles k => p.mkQ (single D 1)) '' {D | D.order = n})
        ≤ LinearMap.eqLocus (p.mapQ p (orderPart R k n) (hp n)) LinearMap.id := by
      apply Submodule.span_le.mpr
      rintro _ ⟨D, hD, rfl⟩
      have hD' : D.order = n := hD
      rw [SetLike.mem_coe, LinearMap.mem_eqLocus, hπ, if_pos hD']
      rfl
    have h2 : (⨆ m, ⨆ (_ : m ≠ n), Submodule.span R
        ((fun D : OnCircles k => p.mkQ (single D 1)) '' {D | D.order = m}))
        ≤ LinearMap.ker (p.mapQ p (orderPart R k n) (hp n)) := by
      refine iSup₂_le fun m hm => Submodule.span_le.mpr ?_
      rintro _ ⟨D, hD, rfl⟩
      have hD' : D.order = m := hD
      rw [SetLike.mem_coe, LinearMap.mem_ker, hπ, if_neg]
      rw [hD']
      exact hm
    have e1 := LinearMap.mem_eqLocus.mp (h1 hy)
    have e2 := LinearMap.mem_ker.mp (h2 hy')
    rw [e2] at e1
    exact e1.symm
  · rw [eq_top_iff]
    rintro y -
    obtain ⟨x, rfl⟩ := p.mkQ_surjective y
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add]
      exact Submodule.add_mem _ hf hg
    | single D r =>
      have : p.mkQ (single D r) = r • p.mkQ (single D 1) := by
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem D.order
        (Submodule.subset_span ⟨D, rfl, rfl⟩))

/-- The space of chord diagrams is the direct sum of its parts of degree `n`: it is graded by the
number of chords, and the part of degree `n` is the space of chord diagrams of order `n`. -/
theorem isInternal_degree (R : Type*) [CommRing R] (k : ℕ) :
    DirectSum.IsInternal (Space.degree R k) :=
  isInternal_of_homogeneous R (fourTerm R k) fun n _ hx => orderPart_mem_fourTerm R n hx

/-- The space of unframed chord diagrams is the direct sum of its parts of degree `n`. -/
theorem isInternal_reduced_degree (R : Type*) [CommRing R] (k : ℕ) :
    DirectSum.IsInternal (ReducedSpace.degree R k) :=
  isInternal_of_homogeneous R (fourTerm R k ⊔ oneTerm R k) fun n =>
    sup_le (fun _ hx => Submodule.mem_sup_left (orderPart_mem_fourTerm R n hx))
      fun _ hx => Submodule.mem_sup_right (orderPart_mem_oneTerm R n hx)

/-! ### Degrees and dimensions -/

/-- The sum of the coefficients of the diagrams of order `n`, as a linear functional on the space
of chord diagrams. -/
noncomputable def orderSumQ (k n : ℕ) : Space ℚ k →ₗ[ℚ] ℚ :=
  (fourTerm ℚ k).liftQ (orderSum ℚ k n) fun _ hx =>
    LinearMap.mem_ker.mpr (orderSum_eq_zero_of_mem_fourTerm ℚ n hx)

theorem orderSumQ_of (n : ℕ) (D : OnCircles k) :
    orderSumQ k n (Space.of ℚ D) = if D.order = n then 1 else 0 := by
  show (fourTerm ℚ k).liftQ (orderSum ℚ k n) _ (Submodule.Quotient.mk (single D 1)) = _
  rw [Submodule.liftQ_apply, orderSum_single]

/-- The coefficient of the diagram of two crossing chords, as a linear functional on the space of
chord diagrams. -/
noncomputable def crossCoeff : Space ℚ 1 →ₗ[ℚ] ℚ :=
  (fourTerm ℚ 1).liftQ (Finsupp.lapply (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) fun _ hx =>
    LinearMap.mem_ker.mpr (apply_cross_eq_zero_of_mem_fourTerm hx)

theorem crossCoeff_of (D : OnCircles 1) :
    crossCoeff (Space.of ℚ D) = if D = OnCircles.mk ![[0, 1, 0, 1]] (by decide) then 1 else 0 := by
  show (fourTerm ℚ 1).liftQ _ _ (Submodule.Quotient.mk (single D 1)) = _
  rw [Submodule.liftQ_apply, Finsupp.lapply_apply, Finsupp.single_apply]

/-- The coefficient of the diagram of two crossing chords, as a linear functional on the space of
unframed chord diagrams. -/
noncomputable def crossCoeffReduced : ReducedSpace ℚ 1 →ₗ[ℚ] ℚ :=
  (fourTerm ℚ 1 ⊔ oneTerm ℚ 1).liftQ (Finsupp.lapply (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
    (sup_le (fun _ hx => LinearMap.mem_ker.mpr (apply_cross_eq_zero_of_mem_fourTerm hx))
      fun _ hx => LinearMap.mem_ker.mpr (apply_eq_zero_of_mem_oneTerm (by decide) hx))

theorem crossCoeffReduced_of (D : OnCircles 1) :
    crossCoeffReduced (ReducedSpace.of ℚ D)
      = if D = OnCircles.mk ![[0, 1, 0, 1]] (by decide) then 1 else 0 := by
  show (fourTerm ℚ 1 ⊔ oneTerm ℚ 1).liftQ _ _ (Submodule.Quotient.mk (single D 1)) = _
  rw [Submodule.liftQ_apply, Finsupp.lapply_apply, Finsupp.single_apply]

/-- The class of the diagram of two crossing chords has degree two. -/
theorem of_cross_mem_degree :
    Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ∈ Space.degree ℚ 1 2 :=
  Submodule.subset_span ⟨_, by decide, rfl⟩

/-- The class of the diagram of two crossing chords does not have degree three. -/
theorem of_cross_not_mem_degree :
    Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ∉ Space.degree ℚ 1 3 := by
  intro h
  have hle : Space.degree ℚ 1 3 ≤ LinearMap.ker (orderSumQ 1 2) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    have hD' : D.order = 3 := hD
    rw [SetLike.mem_coe, LinearMap.mem_ker, orderSumQ_of, if_neg]
    rw [hD']
    norm_num
  have h0 := LinearMap.mem_ker.mp (hle h)
  rw [orderSumQ_of, if_pos (by decide)] at h0
  exact one_ne_zero h0

/-- The class of the diagram of two crossing chords has degree two in the space of unframed chord
diagrams. -/
theorem reduced_of_cross_mem_degree :
    ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ∈ ReducedSpace.degree ℚ 1 2 :=
  Submodule.subset_span ⟨_, by decide, rfl⟩

/-- The class of the diagram of two crossing chords does not have degree three in the space of
unframed chord diagrams. -/
theorem reduced_of_cross_not_mem_degree :
    ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ∉ ReducedSpace.degree ℚ 1 3 := by
  intro h
  have hle : ReducedSpace.degree ℚ 1 3 ≤ LinearMap.ker crossCoeffReduced := by
    apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, crossCoeffReduced_of, if_neg]
    rintro rfl
    have hD' : (OnCircles.mk ![[0, 1, 0, 1]] (by decide)).order = 3 := hD
    have h2 : (OnCircles.mk ![[0, 1, 0, 1]] (by decide)).order = 2 := by decide
    rw [hD'] at h2
    norm_num at h2
  have h0 := LinearMap.mem_ker.mp (hle h)
  rw [crossCoeffReduced_of, if_pos rfl] at h0
  exact one_ne_zero h0

/-- The diagrams of order one and two on the circle. -/
theorem order_eq_one_iff (D : OnCircles 1) :
    D.order = 1 ↔ D = OnCircles.mk ![[0, 0]] (by decide) := by
  rw [← OnCircles.mem_ofOrder,
    show OnCircles.ofOrder 1 1 = {OnCircles.mk ![[0, 0]] (by decide)} by decide,
    Finset.mem_singleton]

theorem order_eq_two_iff (D : OnCircles 1) :
    D.order = 2 ↔ D = OnCircles.mk ![[0, 1, 0, 1]] (by decide)
      ∨ D = OnCircles.mk ![[0, 0, 1, 1]] (by decide) := by
  rw [← OnCircles.mem_ofOrder,
    show OnCircles.ofOrder 1 2 = {OnCircles.mk ![[0, 1, 0, 1]] (by decide),
      OnCircles.mk ![[0, 0, 1, 1]] (by decide)} by decide,
    Finset.mem_insert, Finset.mem_singleton]

/-- There is no unframed chord diagram of order one: `A₁ = 0` (CDM p.106). -/
theorem reduced_degree_one : ReducedSpace.degree ℚ 1 1 = ⊥ := by
  unfold ReducedSpace.degree
  rw [Submodule.span_eq_bot]
  rintro _ ⟨D, hD, rfl⟩
  have hD' : D.order = 1 := hD
  rw [(order_eq_one_iff D).mp hD']
  exact reduced_of_one_chord

/-- The space of chord diagrams of order one has dimension one: `dim A₁ᶠʳ = 1` (CDM p.106). -/
theorem finrank_degree_one : Module.finrank ℚ (Space.degree ℚ 1 1) = 1 := by
  have h : Space.degree ℚ 1 1
      = Submodule.span ℚ {Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide))} := by
    unfold Space.degree
    congr 1
    ext x
    constructor
    · rintro ⟨D, hD, rfl⟩
      have hD' : D.order = 1 := hD
      rw [(order_eq_one_iff D).mp hD']
      rfl
    · rintro rfl
      exact ⟨_, (order_eq_one_iff _).mpr rfl, rfl⟩
  rw [h]
  exact finrank_span_singleton (of_ne_zero _)

/-- The space of unframed chord diagrams of order two has dimension one: `dim A₂ = 1`
(CDM p.106). -/
theorem finrank_reduced_degree_two : Module.finrank ℚ (ReducedSpace.degree ℚ 1 2) = 1 := by
  have h : ReducedSpace.degree ℚ 1 2
      = Submodule.span ℚ {ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))} := by
    unfold ReducedSpace.degree
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨D, hD, rfl⟩
      have hD' : D.order = 2 := hD
      rcases (order_eq_two_iff D).mp hD' with rfl | rfl
      · exact Submodule.subset_span rfl
      · rw [reduced_of_eq_zero (D := OnCircles.mk ![[0, 0, 1, 1]] (by decide)) (by decide)]
        exact Submodule.zero_mem _
    · apply Submodule.span_mono
      rintro _ rfl
      exact ⟨_, by decide, rfl⟩
  rw [h]
  exact finrank_span_singleton reduced_of_cross_ne_zero

/-- The space of chord diagrams of order two has dimension two: `dim A₂ᶠʳ = 2` (CDM p.106). -/
theorem finrank_degree_two : Module.finrank ℚ (Space.degree ℚ 1 2) = 2 := by
  have h : Space.degree ℚ 1 2
      = Submodule.span ℚ (Set.range ![Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)),
          Space.of ℚ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))]) := by
    unfold Space.degree
    congr 1
    ext x
    constructor
    · rintro ⟨D, hD, rfl⟩
      have hD' : D.order = 2 := hD
      rcases (order_eq_two_iff D).mp hD' with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨_, (order_eq_two_iff _).mpr (Or.inl rfl), rfl⟩
      · exact ⟨_, (order_eq_two_iff _).mpr (Or.inr rfl), rfl⟩
  have hli : LinearIndependent ℚ ![Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)),
      Space.of ℚ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg crossCoeff hst
    have h2 := congrArg (orderSumQ 1 2) hst
    have hne : OnCircles.mk ![[0, 0, 1, 1]] (by decide) ≠ OnCircles.mk ![[0, 1, 0, 1]] (by decide) := by
      decide
    simp only [map_add, map_smul, crossCoeff_of, orderSumQ_of, if_pos, if_neg hne, map_zero,
      smul_eq_mul, mul_one, mul_zero, add_zero] at h1 h2
    rw [if_pos (by decide), if_pos (by decide)] at h2
    constructor
    · exact h1
    · rw [h1] at h2
      simpa using h2
  rw [h, finrank_span_eq_card hli]
  rfl

/-! ### Order three -/

/-- There are five chord diagrams of order three on the circle (CDM p.106). -/
theorem order_eq_three_iff (D : OnCircles 1) :
    D.order = 3 ↔ D = threeApart ∨ D = threeParallel ∨ D = crossingApart ∨ D = chain
      ∨ D = triangle := by
  constructor
  · intro hD
    have h : ∀ D ∈ OnCircles.ofOrder 1 3, D = threeApart ∨ D = threeParallel ∨
        D = crossingApart ∨ D = chain ∨ D = triangle := by decide +kernel
    exact h D ((OnCircles.mem_ofOrder (k := 1) (m := 3) (D := D)).mpr hD)
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

/-- The function on the chord diagrams on the circle with the value `p` on the two diagrams of
three chords that do not cross, `q` on the diagram of two crossing chords and a chord aside, `r`
on the diagram in which one chord crosses the two others, `2r - q` on the diagram of three chords
crossing pairwise, and zero on the diagrams of the other orders. -/
def weightThree (p q r : ℚ) (D : OnCircles 1) : ℚ :=
  if D = threeApart ∨ D = threeParallel then p else if D = crossingApart then q
  else if D = chain then r else if D = triangle then 2 * r - q else 0

theorem weightThree_of_order_ne (p q r : ℚ) {D : OnCircles 1} (hD : D.order ≠ 3) :
    weightThree p q r D = 0 := by
  have h := mt (order_eq_three_iff D).mpr hD
  simp only [not_or] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  simp [weightThree, h₁, h₂, h₃, h₄, h₅]

theorem weightThree_values (p q r : ℚ) :
    weightThree p q r threeApart = p ∧ weightThree p q r threeParallel = p ∧
      weightThree p q r crossingApart = q ∧ weightThree p q r chain = r ∧
      weightThree p q r triangle = 2 * r - q := by
  have n₁ : crossingApart ≠ threeApart := by decide +kernel
  have n₂ : crossingApart ≠ threeParallel := by decide +kernel
  have n₃ : chain ≠ threeApart := by decide +kernel
  have n₄ : chain ≠ threeParallel := by decide +kernel
  have n₅ : chain ≠ crossingApart := by decide +kernel
  have n₆ : triangle ≠ threeApart := by decide +kernel
  have n₇ : triangle ≠ threeParallel := by decide +kernel
  have n₈ : triangle ≠ crossingApart := by decide +kernel
  have n₉ : triangle ≠ chain := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [weightThree]
  · simp [weightThree]
  · simp [weightThree, n₁, n₂]
  · simp [weightThree, n₃, n₄, n₅]
  · simp [weightThree, n₆, n₇, n₈, n₉]

/-- Every four-term combination of chord diagrams of order three on the circle cancels in pairs
or is, up to sign, one of the two relations of CDM p.98. So the functions `weightThree p q r`
vanish on the four-term relations. -/
theorem linearCombination_weightThree_eq_zero (p q r : ℚ) {x : OnCircles 1 →₀ ℚ}
    (hx : x ∈ fourTerm ℚ 1) : Finsupp.linearCombination ℚ (weightThree p q r) x = 0 := by
  have hle : fourTerm ℚ 1 ≤ LinearMap.ker (Finsupp.linearCombination ℚ (weightThree p q r)) := by
    apply Submodule.span_le.mpr
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    obtain ⟨l, b', g₁, g₂, g₃, g₄, hl, hb', hi₁, hi₂, hne', ha, e₁, e₂, e₃, e₄⟩ :=
      exists_standard_form w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
    obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := weightThree_values p q r
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
    rw [e₁, e₂, e₃, e₄]
    by_cases hlen : l.length = 5
    · rcases l with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, t⟩⟩⟩⟩⟩⟩ <;>
        simp only [List.length_cons, List.length_nil] at hlen <;> try omega
      have h0 : x₀ = 0 := Nat.le_zero.mp (hl 0 (by simp))
      have h1 : x₁ < 2 := Nat.lt_succ_of_le (hl 1 (by simp))
      have h2 : x₂ < 3 := Nat.lt_succ_of_le (hl 2 (by simp))
      have h3 : x₃ < 4 := Nat.lt_succ_of_le (hl 3 (by simp))
      have h4 : x₄ < 5 := Nat.lt_succ_of_le (hl 4 (by simp))
      subst h0
      have hcl := standard_form_three ⟨x₁, h1⟩ ⟨x₂, h2⟩ ⟨x₃, h3⟩ ⟨x₄, h4⟩ ⟨b', hb'⟩ ⟨i₁, hi₁⟩
        ⟨i₂, hi₂⟩ (fun h => hne' (congrArg Fin.val h)) ha g₁
      rcases hcl with ⟨e14, e23⟩ | ⟨e23, ⟨k₁, k₄⟩ | ⟨k₁, k₄⟩⟩ | ⟨e14, ⟨k₂, k₃⟩ | ⟨k₂, k₃⟩⟩ |
        ⟨k₂, k₄, ⟨k₁, k₃⟩ | ⟨k₁, k₃⟩⟩ | ⟨k₁, k₃, ⟨k₂, k₄⟩ | ⟨k₂, k₄⟩⟩
      · rw [show OnCircles.mk _ g₁ = OnCircles.mk _ g₄ from Subtype.ext e14,
          show OnCircles.mk _ g₂ = OnCircles.mk _ g₃ from Subtype.ext e23]
        ring
      · rw [show OnCircles.mk _ g₂ = OnCircles.mk _ g₃ from Subtype.ext e23,
          show OnCircles.mk _ g₁ = threeApart from Subtype.ext k₁,
          show OnCircles.mk _ g₄ = threeParallel from Subtype.ext k₄, v₁, v₂]
        ring
      · rw [show OnCircles.mk _ g₂ = OnCircles.mk _ g₃ from Subtype.ext e23,
          show OnCircles.mk _ g₁ = threeParallel from Subtype.ext k₁,
          show OnCircles.mk _ g₄ = threeApart from Subtype.ext k₄, v₁, v₂]
        ring
      · rw [show OnCircles.mk _ g₁ = OnCircles.mk _ g₄ from Subtype.ext e14,
          show OnCircles.mk _ g₂ = threeApart from Subtype.ext k₂,
          show OnCircles.mk _ g₃ = threeParallel from Subtype.ext k₃, v₁, v₂]
        ring
      · rw [show OnCircles.mk _ g₁ = OnCircles.mk _ g₄ from Subtype.ext e14,
          show OnCircles.mk _ g₂ = threeParallel from Subtype.ext k₂,
          show OnCircles.mk _ g₃ = threeApart from Subtype.ext k₃, v₁, v₂]
        ring
      · rw [show OnCircles.mk _ g₁ = crossingApart from Subtype.ext k₁,
          show OnCircles.mk _ g₂ = chain from Subtype.ext k₂,
          show OnCircles.mk _ g₃ = triangle from Subtype.ext k₃,
          show OnCircles.mk _ g₄ = chain from Subtype.ext k₄, v₃, v₄, v₅]
        ring
      · rw [show OnCircles.mk _ g₁ = triangle from Subtype.ext k₁,
          show OnCircles.mk _ g₂ = chain from Subtype.ext k₂,
          show OnCircles.mk _ g₃ = crossingApart from Subtype.ext k₃,
          show OnCircles.mk _ g₄ = chain from Subtype.ext k₄, v₃, v₄, v₅]
        ring
      · rw [show OnCircles.mk _ g₁ = chain from Subtype.ext k₁,
          show OnCircles.mk _ g₂ = crossingApart from Subtype.ext k₂,
          show OnCircles.mk _ g₃ = chain from Subtype.ext k₃,
          show OnCircles.mk _ g₄ = triangle from Subtype.ext k₄, v₃, v₄, v₅]
        ring
      · rw [show OnCircles.mk _ g₁ = chain from Subtype.ext k₁,
          show OnCircles.mk _ g₂ = triangle from Subtype.ext k₂,
          show OnCircles.mk _ g₃ = chain from Subtype.ext k₃,
          show OnCircles.mk _ g₄ = crossingApart from Subtype.ext k₄, v₃, v₄, v₅]
        ring
    · have h2 := (two_le_order_of_standard_form g₁ hi₁ hi₂ hne').2
      rw [weightThree_of_order_ne p q r (by rw [OnCircles.order_mk_insertIdx hi₁.le]; omega),
        weightThree_of_order_ne p q r (by rw [OnCircles.order_mk_insertIdx hi₁]; omega),
        weightThree_of_order_ne p q r (by rw [OnCircles.order_mk_insertIdx hi₂.le]; omega),
        weightThree_of_order_ne p q r (by rw [OnCircles.order_mk_insertIdx hi₂]; omega)]
      simp
  exact LinearMap.mem_ker.mp (hle hx)

/-- The linear functional on the space of chord diagrams that takes the value of
`weightThree p q r` on the class of every diagram. -/
noncomputable def weightThreeQ (p q r : ℚ) : Space ℚ 1 →ₗ[ℚ] ℚ :=
  (fourTerm ℚ 1).liftQ (Finsupp.linearCombination ℚ (weightThree p q r)) fun _ hx =>
    LinearMap.mem_ker.mpr (linearCombination_weightThree_eq_zero p q r hx)

theorem weightThreeQ_of (p q r : ℚ) (D : OnCircles 1) :
    weightThreeQ p q r (Space.of ℚ D) = weightThree p q r D := by
  show (fourTerm ℚ 1).liftQ _ _ (Submodule.Quotient.mk (single D 1)) = _
  rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

/-- The functions `weightThree 0 0 r` vanish on the diagrams with an isolated chord. -/
theorem weightThree_of_hasIsolatedChord (r : ℚ) {D : OnCircles 1} (hD : D.HasIsolatedChord) :
    weightThree 0 0 r D = 0 := by
  by_cases h : D.order = 3
  · obtain ⟨v₁, v₂, v₃, -, -⟩ := weightThree_values 0 0 r
    rcases (order_eq_three_iff D).mp h with rfl | rfl | rfl | rfl | rfl
    · exact v₁
    · exact v₂
    · exact v₃
    · exact absurd hD (by decide +kernel)
    · exact absurd hD (by decide +kernel)
  · exact weightThree_of_order_ne 0 0 r h

/-- The linear functional on the space of unframed chord diagrams that takes the value of
`weightThree 0 0 r` on the class of every diagram. -/
noncomputable def weightThreeReduced (r : ℚ) : ReducedSpace ℚ 1 →ₗ[ℚ] ℚ :=
  (fourTerm ℚ 1 ⊔ oneTerm ℚ 1).liftQ (Finsupp.linearCombination ℚ (weightThree 0 0 r))
    (sup_le (fun _ hx => LinearMap.mem_ker.mpr (linearCombination_weightThree_eq_zero 0 0 r hx))
      (Submodule.span_le.mpr (by
        rintro _ ⟨D, hD, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
        exact weightThree_of_hasIsolatedChord r hD)))

theorem weightThreeReduced_of (r : ℚ) (D : OnCircles 1) :
    weightThreeReduced r (ReducedSpace.of ℚ D) = weightThree 0 0 r D := by
  show (fourTerm ℚ 1 ⊔ oneTerm ℚ 1).liftQ _ _ (Submodule.Quotient.mk (single D 1)) = _
  rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

/-- The space of chord diagrams of order three has dimension three: `dim A₃ᶠʳ = 3` (CDM p.106).
The classes of three chords side by side, of two crossing chords with a chord aside, and of one
chord crossing the two others form a basis. -/
theorem finrank_degree_three : Module.finrank ℚ (Space.degree ℚ 1 3) = 3 := by
  have h : Space.degree ℚ 1 3 = Submodule.span ℚ
      (Set.range ![Space.of ℚ threeApart, Space.of ℚ crossingApart, Space.of ℚ chain]) := by
    unfold Space.degree
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨D, hD, rfl⟩
      have hD' : D.order = 3 := hD
      rcases (order_eq_three_iff D).mp hD' with rfl | rfl | rfl | rfl | rfl
      · exact Submodule.subset_span ⟨0, rfl⟩
      · rw [← of_three_parallel ℚ]
        exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · rw [of_triangle ℚ]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
          (Submodule.subset_span ⟨1, rfl⟩)
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨_, (order_eq_three_iff _).mpr (Or.inl rfl), rfl⟩
      · exact ⟨_, (order_eq_three_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      · exact ⟨_, (order_eq_three_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
  have hli : LinearIndependent ℚ
      ![Space.of ℚ threeApart, Space.of ℚ crossingApart, Space.of ℚ chain] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg
    have h1 := congrArg (weightThreeQ 1 0 0) hg
    have h2 := congrArg (weightThreeQ 0 1 0) hg
    have h3 := congrArg (weightThreeQ 0 0 1) hg
    simp only [map_add, map_smul, map_zero, weightThreeQ_of, (weightThree_values 1 0 0).1,
      (weightThree_values 1 0 0).2.2.1, (weightThree_values 1 0 0).2.2.2.1,
      (weightThree_values 0 1 0).1, (weightThree_values 0 1 0).2.2.1,
      (weightThree_values 0 1 0).2.2.2.1, (weightThree_values 0 0 1).1,
      (weightThree_values 0 0 1).2.2.1, (weightThree_values 0 0 1).2.2.2.1, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3
    intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  rw [h, finrank_span_eq_card hli]
  rfl

/-- In the space of unframed chord diagrams, the class of three chords crossing pairwise is twice
the class of one chord crossing the two others (CDM p.98). -/
theorem reduced_of_triangle :
    ReducedSpace.of ℚ triangle = (2 : ℚ) • ReducedSpace.of ℚ chain := by
  have h := (Submodule.Quotient.mk_eq_zero (fourTerm ℚ 1 ⊔ oneTerm ℚ 1)).mpr
    (Submodule.mem_sup_left (fourTerm_order_three ℚ))
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul] at h
  change ReducedSpace.of ℚ crossingApart - (2 : ℚ) • ReducedSpace.of ℚ chain
    + ReducedSpace.of ℚ triangle = 0 at h
  rw [reduced_of_eq_zero (D := crossingApart) (by decide +kernel), zero_sub] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- The space of unframed chord diagrams of order three has dimension one: `dim A₃ = 1`
(CDM p.106). -/
theorem finrank_reduced_degree_three : Module.finrank ℚ (ReducedSpace.degree ℚ 1 3) = 1 := by
  have h : ReducedSpace.degree ℚ 1 3 = Submodule.span ℚ {ReducedSpace.of ℚ chain} := by
    unfold ReducedSpace.degree
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨D, hD, rfl⟩
      have hD' : D.order = 3 := hD
      rcases (order_eq_three_iff D).mp hD' with rfl | rfl | rfl | rfl | rfl
      · rw [reduced_of_eq_zero (D := threeApart) (by decide +kernel)]
        exact Submodule.zero_mem _
      · rw [reduced_of_eq_zero (D := threeParallel) (by decide +kernel)]
        exact Submodule.zero_mem _
      · rw [reduced_of_eq_zero (D := crossingApart) (by decide +kernel)]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span rfl
      · rw [reduced_of_triangle]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · apply Submodule.span_mono
      rintro _ rfl
      exact ⟨_, (order_eq_three_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
  have hne : ReducedSpace.of ℚ chain ≠ 0 := by
    intro h0
    have h1 := congrArg (weightThreeReduced 1) h0
    rw [weightThreeReduced_of, (weightThree_values 0 0 1).2.2.2.1, map_zero] at h1
    exact one_ne_zero h1
  rw [h]
  exact finrank_span_singleton hne

/-! ### Degree zero, sums of different degrees, and the projection -/

/-- The only diagram of order zero on the circle is the circle without chords. -/
theorem order_eq_zero_iff (D : OnCircles 1) :
    D.order = 0 ↔ D = OnCircles.mk ![[]] (by decide) := by
  rw [← OnCircles.mem_ofOrder,
    show OnCircles.ofOrder 1 0 = {OnCircles.mk ![[]] (by decide)} by decide,
    Finset.mem_singleton]

/-- The space of chord diagrams of order zero is spanned by the class of the circle without
chords, which is not zero: `dim A₀ᶠʳ = 1` (CDM p.106). -/
theorem finrank_degree_zero : Module.finrank ℚ (Space.degree ℚ 1 0) = 1 := by
  have h : Space.degree ℚ 1 0
      = Submodule.span ℚ {Space.of ℚ (OnCircles.mk ![[]] (by decide))} := by
    unfold Space.degree
    congr 1
    ext x
    constructor
    · rintro ⟨D, hD, rfl⟩
      have hD' : D.order = 0 := hD
      rw [(order_eq_zero_iff D).mp hD']
      rfl
    · rintro rfl
      exact ⟨_, (order_eq_zero_iff _).mpr rfl, rfl⟩
  rw [h]
  exact finrank_span_singleton (of_ne_zero _)

/-- The sum of the classes of the diagram with one chord and of the diagram of two crossing
chords is not homogeneous: it lies in no part of degree `n` of the space of chord diagrams. -/
theorem of_one_chord_add_of_cross_not_mem_degree (n : ℕ) :
    Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide))
      + Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ∉ Space.degree ℚ 1 n := by
  intro h
  have hle : ∀ m, n ≠ m → Space.degree ℚ 1 n ≤ LinearMap.ker (orderSumQ 1 m) := by
    intro m hm
    apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    have hD' : D.order = n := hD
    rw [SetLike.mem_coe, LinearMap.mem_ker, orderSumQ_of, if_neg]
    rwa [hD']
  have h1 : n = 1 := by
    by_contra hn
    have h0 := LinearMap.mem_ker.mp (hle 1 hn h)
    rw [map_add, orderSumQ_of, orderSumQ_of, if_pos (by decide), if_neg (by decide)] at h0
    norm_num at h0
  have h2 : n = 2 := by
    by_contra hn
    have h0 := LinearMap.mem_ker.mp (hle 2 hn h)
    rw [map_add, orderSumQ_of, orderSumQ_of, if_neg (by decide), if_pos (by decide)] at h0
    norm_num at h0
  omega

/-- The sum of the coefficients of the diagrams of order zero vanishes on the one-term relations
on the circle: a diagram with an isolated chord has a chord. -/
theorem orderSum_zero_eq_zero_of_mem_oneTerm {x : OnCircles 1 →₀ ℚ} (hx : x ∈ oneTerm ℚ 1) :
    orderSum ℚ 1 0 x = 0 := by
  have hle : oneTerm ℚ 1 ≤ LinearMap.ker (orderSum ℚ 1 0) := by
    apply Submodule.span_le.mpr
    rintro x ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, orderSum_single, if_neg]
    intro h0
    rw [(order_eq_zero_iff D).mp h0] at hD
    exact not_isolated_empty hD
  exact LinearMap.mem_ker.mp (hle hx)

/-- The coefficient of the circle without chords, as a linear functional on the space of unframed
chord diagrams on the circle. -/
noncomputable def orderZeroReduced : ReducedSpace ℚ 1 →ₗ[ℚ] ℚ :=
  (fourTerm ℚ 1 ⊔ oneTerm ℚ 1).liftQ (orderSum ℚ 1 0)
    (sup_le (fun _ hx => LinearMap.mem_ker.mpr (orderSum_eq_zero_of_mem_fourTerm ℚ 0 hx))
      fun _ hx => LinearMap.mem_ker.mpr (orderSum_zero_eq_zero_of_mem_oneTerm hx))

theorem orderZeroReduced_of (D : OnCircles 1) :
    orderZeroReduced (ReducedSpace.of ℚ D) = if D.order = 0 then 1 else 0 := by
  show (fourTerm ℚ 1 ⊔ oneTerm ℚ 1).liftQ _ _ (Submodule.Quotient.mk (single D 1)) = _
  rw [Submodule.liftQ_apply, orderSum_single]

/-- The space of unframed chord diagrams of order zero is spanned by the class of the circle
without chords, which is not zero: `dim A₀ = 1` (CDM p.106). -/
theorem finrank_reduced_degree_zero : Module.finrank ℚ (ReducedSpace.degree ℚ 1 0) = 1 := by
  have h : ReducedSpace.degree ℚ 1 0
      = Submodule.span ℚ {ReducedSpace.of ℚ (OnCircles.mk ![[]] (by decide))} := by
    unfold ReducedSpace.degree
    congr 1
    ext x
    constructor
    · rintro ⟨D, hD, rfl⟩
      have hD' : D.order = 0 := hD
      rw [(order_eq_zero_iff D).mp hD']
      rfl
    · rintro rfl
      exact ⟨_, (order_eq_zero_iff _).mpr rfl, rfl⟩
  have hne : ReducedSpace.of ℚ (OnCircles.mk ![[]] (by decide)) ≠ 0 := by
    intro h0
    have h1 := congrArg orderZeroReduced h0
    rw [orderZeroReduced_of, if_pos (by decide), map_zero] at h1
    exact one_ne_zero h1
  rw [h]
  exact finrank_span_singleton hne

/-- The sum of the classes of the circle without chords and of the diagram of two crossing chords
is not homogeneous: it lies in no part of degree `n` of the space of unframed chord diagrams. -/
theorem reduced_of_empty_add_of_cross_not_mem_degree (n : ℕ) :
    ReducedSpace.of ℚ (OnCircles.mk ![[]] (by decide))
      + ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
        ∉ ReducedSpace.degree ℚ 1 n := by
  intro h
  have h0 : n = 0 := by
    by_contra hn
    have hle : ReducedSpace.degree ℚ 1 n ≤ LinearMap.ker orderZeroReduced := by
      apply Submodule.span_le.mpr
      rintro _ ⟨D, hD, rfl⟩
      have hD' : D.order = n := hD
      rw [SetLike.mem_coe, LinearMap.mem_ker, orderZeroReduced_of, if_neg]
      rwa [hD']
    have h1 := LinearMap.mem_ker.mp (hle h)
    rw [map_add, orderZeroReduced_of, orderZeroReduced_of, if_pos (by decide),
      if_neg (by decide)] at h1
    norm_num at h1
  have h2 : n = 2 := by
    by_contra hn
    have hle : ReducedSpace.degree ℚ 1 n ≤ LinearMap.ker crossCoeffReduced := by
      apply Submodule.span_le.mpr
      rintro _ ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, crossCoeffReduced_of, if_neg]
      rintro rfl
      have hD' : (OnCircles.mk ![[0, 1, 0, 1]] (by decide)).order = n := hD
      have h2 : (OnCircles.mk ![[0, 1, 0, 1]] (by decide)).order = 2 := by decide
      exact hn (hD'.symm.trans h2)
    have h1 := LinearMap.mem_ker.mp (hle h)
    rw [map_add, crossCoeffReduced_of, crossCoeffReduced_of, if_neg (by decide),
      if_pos rfl] at h1
    norm_num at h1
  omega

/-- The projection onto the space of unframed chord diagrams maps the part of degree `n` of the
space of chord diagrams onto the part of degree `n`. -/
theorem map_toReduced_degree (R : Type*) [CommRing R] (k n : ℕ) :
    (Space.degree R k n).map (toReduced R k) = ReducedSpace.degree R k n := by
  unfold Space.degree ReducedSpace.degree
  rw [Submodule.map_span, ← Set.image_comp]
  rfl

end SpaceSanity
end ChordDiagram

namespace ChordDiagram
namespace SpaceSanity

/-! ### Supports with lines

The sources define the space of chord diagrams for every support of numbered oriented lines and
circles. `SupportSpace R k L` is that space for `k` components of which those with the numbers in
`L` are lines, by generators and relations: it is spanned by the families of `k` words, a family
that is not a Gauss code being zero, subject to renaming of the chords, rotation of the words of
the circles, and the four-term relations. The tests below show that the space of chord diagrams
on circles is the case without lines, that closing the one line of a support is an isomorphism
onto it while closing two lines is not, and that concatenation makes the space of chord diagrams
on lines an algebra, which for one line is the algebra of chord diagrams on the circle with the
connected sum. They also give the isomorphism induced by a homeomorphism that permutes the
circles, and the dimension of the space of chord diagrams of order four. -/

/-- Without lines the space of chord diagrams on a support is the space of chord diagrams on
circles: a linear equivalence sends the class of every Gauss code to the class of its diagram. -/
theorem exists_linearEquiv_supportSpace_empty (R : Type*) [CommRing R] (k : ℕ) :
    ∃ e : SupportSpace R k ∅ ≃ₗ[R] Space R k, ∀ (w : Fin k → List ℕ) (hw : IsCode w),
      e (SupportSpace.of R ∅ w) = Space.of R (OnCircles.mk w hw) :=
  ⟨SupportSpace.circlesEquiv R k, fun _ hw => SupportSpace.circlesEquiv_of R hw⟩

/-- Closing the lines of a support into circles: for any set `L` of lines there is a surjective
linear map onto the space of chord diagrams on circles that sends the class of every Gauss code
to the class of its diagram. -/
theorem exists_closing_map (R : Type*) [CommRing R] {k : ℕ} (L : Finset (Fin k)) :
    ∃ f : SupportSpace R k L →ₗ[R] Space R k, Function.Surjective f ∧
      ∀ (w : Fin k → List ℕ) (hw : IsCode w),
        f (SupportSpace.of R L w) = Space.of R (OnCircles.mk w hw) :=
  ⟨SupportSpace.toCircles R L, SupportSpace.toCircles_surjective R L,
    fun _ hw => SupportSpace.toCircles_of_isCode R L hw⟩

/-- Closing some of the lines (Chmutov and Duzhin, 2.1): when the lines `L'` are among the lines
`L`, closing the other lines of `L` into circles is a surjective linear map that sends the class
of every family of words to the class of the same family, and closing the remaining lines after
it is the closing map of `L`. -/
theorem exists_closing_map_of_subset (R : Type*) [CommRing R] {k : ℕ} {L L' : Finset (Fin k)}
    (h : L' ⊆ L) (f : SupportSpace R k L →ₗ[R] Space R k)
    (f' : SupportSpace R k L' →ₗ[R] Space R k)
    (hf : ∀ (w : Fin k → List ℕ) (hw : IsCode w),
      f (SupportSpace.of R L w) = Space.of R (OnCircles.mk w hw))
    (hf' : ∀ (w : Fin k → List ℕ) (hw : IsCode w),
      f' (SupportSpace.of R L' w) = Space.of R (OnCircles.mk w hw)) :
    ∃ g : SupportSpace R k L →ₗ[R] SupportSpace R k L', Function.Surjective g ∧
      (∀ w : Fin k → List ℕ, g (SupportSpace.of R L w) = SupportSpace.of R L' w) ∧
      f' ∘ₗ g = f := by
  refine ⟨SupportSpace.close R h, SupportSpace.close_surjective R h, SupportSpace.close_of R h,
    SupportSpace.hom_ext R fun w => ?_⟩
  rw [LinearMap.comp_apply, SupportSpace.close_of]
  by_cases hw : IsCode w
  · rw [hf w hw, hf' w hw]
  · rw [SupportSpace.of_eq_zero R L hw, SupportSpace.of_eq_zero R L' hw, map_zero, map_zero]

/-- The closing isomorphism (Chmutov and Duzhin, 2.1): when exactly one component `c₀` of the
support is a line, closing it into a circle is a linear equivalence onto the space of chord
diagrams on `k` circles. For `k = 1` it identifies the chord diagrams on the line with the chord
diagrams on the circle. -/
theorem exists_closing_linearEquiv (R : Type*) [CommRing R] {k : ℕ} (c₀ : Fin k) :
    ∃ e : SupportSpace R k {c₀} ≃ₗ[R] Space R k, ∀ (w : Fin k → List ℕ) (hw : IsCode w),
      e (SupportSpace.of R {c₀} w) = Space.of R (OnCircles.mk w hw) :=
  ⟨SupportSpace.lineEquiv R c₀, fun _ hw => SupportSpace.lineEquiv_of_isCode R c₀ hw⟩

/-- Two chords that join two lines may be parallel or cross. On two lines the two diagrams have
different classes; on two circles they are the same diagram. -/
theorem of_parallel_ne_of_crossed_two_lines (R : Type*) [CommRing R] [Nontrivial R] :
    SupportSpace.of R (Finset.univ : Finset (Fin 2)) ![[0, 1], [0, 1]]
        ≠ SupportSpace.of R Finset.univ ![[0, 1], [1, 0]] ∧
      Space.of R (OnCircles.mk ![[0, 1], [0, 1]] (by decide))
        = Space.of R (OnCircles.mk ![[0, 1], [1, 0]] (by decide)) := by
  refine ⟨SupportSpace.of_parallel_ne_of_crossed R, ?_⟩
  rw [← SupportSpace.toCircles_of_isCode R Finset.univ, ← SupportSpace.toCircles_of_isCode R
    Finset.univ]
  exact SupportSpace.toCircles_parallel_eq_crossed R

/-- With two lines, closing the lines into circles is not injective: the closing isomorphism
needs a support with one line. -/
theorem closing_two_lines_not_injective (R : Type*) [CommRing R] [Nontrivial R]
    (f : SupportSpace R 2 Finset.univ →ₗ[R] Space R 2)
    (hf : ∀ (w : Fin 2 → List ℕ) (hw : IsCode w),
      f (SupportSpace.of R Finset.univ w) = Space.of R (OnCircles.mk w hw)) :
    ¬ Function.Injective f := by
  intro hinj
  refine (of_parallel_ne_of_crossed_two_lines R).1 (hinj ?_)
  rw [hf _ (by decide), hf _ (by decide)]
  exact (of_parallel_ne_of_crossed_two_lines R).2

/-- The algebra of chord diagrams on `k` lines (Chmutov and Duzhin, 2.1): concatenation of the
lines is a bilinear product on the space of chord diagrams on `k` lines, which sends the classes
of two families of words to the class of the words of the first put in front of the words of the
second. It is associative and the diagram without chords is its unit. After the lines are closed
into circles the product no longer depends on the order of the factors. -/
theorem exists_concat (R : Type*) [CommRing R] (k : ℕ) :
    ∃ (m : SupportSpace R k Finset.univ →ₗ[R] SupportSpace R k Finset.univ →ₗ[R]
        SupportSpace R k Finset.univ) (f : SupportSpace R k Finset.univ →ₗ[R] Space R k),
      (∀ u w : Fin k → List ℕ,
        m (SupportSpace.of R Finset.univ u) (SupportSpace.of R Finset.univ w)
          = SupportSpace.of R Finset.univ (catWords u w)) ∧
      (∀ x, m (SupportSpace.of R Finset.univ fun _ => []) x = x) ∧
      (∀ x, m x (SupportSpace.of R Finset.univ fun _ => []) = x) ∧
      (∀ x y z, m (m x y) z = m x (m y z)) ∧
      (∀ (w : Fin k → List ℕ) (hw : IsCode w),
        f (SupportSpace.of R Finset.univ w) = Space.of R (OnCircles.mk w hw)) ∧
      ∀ x y, f (m x y) = f (m y x) :=
  ⟨SupportSpace.concat R k, SupportSpace.toCircles R Finset.univ, SupportSpace.concat_of R,
    SupportSpace.concat_of_nil_left R, SupportSpace.concat_of_nil_right R,
    SupportSpace.concat_assoc R, fun _ hw => SupportSpace.toCircles_of_isCode R Finset.univ hw,
    SupportSpace.toCircles_concat_comm R⟩

/-- For one line the closing isomorphism carries concatenation to the connected sum of chord
diagrams on the circle, so that the algebra of chord diagrams on the line is the algebra of chord
diagrams on the circle (Chmutov and Duzhin, 2.1); it is commutative. -/
theorem exists_closing_linearEquiv_concat (R : Type*) [CommRing R] :
    ∃ (m : SupportSpace R 1 Finset.univ →ₗ[R] SupportSpace R 1 Finset.univ →ₗ[R]
        SupportSpace R 1 Finset.univ) (e : SupportSpace R 1 Finset.univ ≃ₗ[R] Space R 1),
      (∀ u w : Fin 1 → List ℕ,
        m (SupportSpace.of R Finset.univ u) (SupportSpace.of R Finset.univ w)
          = SupportSpace.of R Finset.univ (catWords u w)) ∧
      (∀ (w : Fin 1 → List ℕ) (hw : IsCode w),
        e (SupportSpace.of R Finset.univ w) = Space.of R (OnCircles.mk w hw)) ∧
      (∀ x y, e (m x y) = Space.connectedSum 0 (e x) (e y)) ∧
      ∀ x y, m x y = m y x :=
  ⟨SupportSpace.concat R 1,
    LinearEquiv.ofBijective (SupportSpace.toCircles R Finset.univ)
      (SupportSpace.toCircles_univ_one_bijective R),
    SupportSpace.concat_of R, fun _ hw => SupportSpace.toCircles_of_isCode R Finset.univ hw,
    SupportSpace.toCircles_concat R, SupportSpace.concat_comm_one R⟩

/-- The connected sum makes the space of chord diagrams on the circle a commutative algebra
(Le and Murakami, section 1): it is commutative and associative, and the class of the diagram
without chords is its unit. -/
theorem connectedSum_comm_assoc (R : Type*) [CommRing R] (a b c : Space R 1) :
    Space.connectedSum 0 a b = Space.connectedSum 0 b a ∧
      Space.connectedSum 0 (Space.connectedSum 0 a b) c
        = Space.connectedSum 0 a (Space.connectedSum 0 b c) ∧
      Space.connectedSum 0 (Space.of R (OnCircles.mk (fun _ => []) isCode_empty)) a = a :=
  ⟨Space.connectedSum_comm a b, Space.connectedSum_assoc 0 a b c,
    Space.connectedSum_of_empty 0 a⟩

/-- The connected sum adds the degrees, so that with it the chord diagrams on the circle form a
graded algebra: the product of classes of degrees `p` and `q` has degree `p + q`. -/
theorem connectedSum_mem_degree (R : Type*) [CommRing R] {p q : ℕ} {a b : Space R 1}
    (ha : a ∈ Space.degree R 1 p) (hb : b ∈ Space.degree R 1 q) :
    Space.connectedSum 0 a b ∈ Space.degree R 1 (p + q) :=
  Space.connectedSum_mem_degree 0 ha hb

/-- A homeomorphism of the support that keeps the orientations and permutes the circles induces
an isomorphism of the space of chord diagrams (Le and Murakami, section 1): for a permutation `σ`
of the numbers of the circles there is a linear automorphism that sends the class of a Gauss code
to the class of the code in which the circle `σ c` carries the word of the circle `c`. It maps
each part of degree `n` onto itself. -/
theorem exists_linearEquiv_permute (R : Type*) [CommRing R] {k : ℕ}
    (σ : Equiv.Perm (Fin k)) :
    ∃ e : Space R k ≃ₗ[R] Space R k,
      (∀ (w : Fin k → List ℕ) (hw : IsCode w) (hw' : IsCode fun c => w (σ.symm c)),
        e (Space.of R (OnCircles.mk w hw))
          = Space.of R (OnCircles.mk (fun c => w (σ.symm c)) hw')) ∧
      ∀ n, (Space.degree R k n).map (e : Space R k →ₗ[R] Space R k) = Space.degree R k n :=
  ⟨Space.reindex R σ, fun _ hw _ => Space.reindex_of_mk R σ hw, Space.map_degree_reindex R σ⟩

/-- The isomorphism induced by exchanging two circles is not the identity: it moves the class of
the diagram with one chord on the first of two circles to the class of the diagram with one
chord on the second, which is different. -/
theorem linearEquiv_swap_ne_refl (R : Type*) [CommRing R] [Nontrivial R]
    (e : Space R 2 ≃ₗ[R] Space R 2)
    (he : ∀ (w : Fin 2 → List ℕ) (hw : IsCode w)
      (hw' : IsCode fun c => w ((Equiv.swap (0 : Fin 2) 1).symm c)),
      e (Space.of R (OnCircles.mk w hw))
        = Space.of R (OnCircles.mk (fun c => w ((Equiv.swap (0 : Fin 2) 1).symm c)) hw')) :
    e ≠ LinearEquiv.refl R (Space R 2) := by
  intro h
  have h1 := he ![[0, 0], []] (by decide) (by decide)
  rw [h, LinearEquiv.refl_apply] at h1
  have h2 : (fun c => (![[0, 0], []] : Fin 2 → List ℕ) ((Equiv.swap (0 : Fin 2) 1).symm c))
      = ![[], [0, 0]] := by
    funext c
    fin_cases c <;> rfl
  refine Space.of_first_ne_of_second R (by decide) (by decide) ?_
  rw [h1]
  congr 2
  exact h2.symm

/-- The space of chord diagrams of order four has dimension six: `dim A₄ᶠʳ = 6` (CDM p.106). -/
theorem finrank_degree_four : Module.finrank ℚ (Space.degree ℚ 1 4) = 6 :=
  Space.finrank_degree_four ℚ

/-- The space of unframed chord diagrams of order four has dimension three: `dim A₄ = 3`. -/
theorem finrank_reduced_degree_four : Module.finrank ℚ (ReducedSpace.degree ℚ 1 4) = 3 :=
  ReducedSpace.finrank_degree_four ℚ

end SpaceSanity
end ChordDiagram
