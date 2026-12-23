import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.SymmetrizationInjective
import Canon.Lemmas.Jacobi.SymmetrizationValue
import Canon.Lemmas.Jacobi.TwoChordsStrand
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for the symmetrization map at a site

The value of the map on a diagram; diagrams on which it does nothing (at most one leg at the site,
or at most two legs placed on a circle); the explicit average for two legs; the image of the sum
of the diagrams in which one leg is merged into the others (zero on a circle); the total
coefficient of the diagrams without trivalent vertices, which pins down the normalisation;
compatibility with the degree; surjectivity, with the leading term of the symmetrization of a
diagram, and bijectivity onto a strand (the Poincaré–Birkhoff–Witt theorem for diagrams); the
comparison of the placements on a circle and on an interval; and examples with one
colour and with two colours, among them the symmetrization of two struts, which is not the
connected sum of the symmetrizations of the struts.
-/

noncomputable section

namespace Jacobi

namespace SymmetrizationAtSanity

open TangleSpace TangleDiagram

section general

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {s : S}
  {κ κ' : S → SiteKind}
  (hs : (κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) ∨
    ((κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle))
  (hκ : ∀ t, t ≠ s → κ' t = κ t)

/-- The value on a diagram with `n` legs at the site: the sum of the diagrams with these legs
in all `n!` orders, divided by `n!`. -/
theorem symmetrizationAt_of (D : TangleDiagram S) :
    symmetrizationAt k s κ κ' hs hκ (of k κ D) =
      ((D.numLegs s).factorial : k)⁻¹ •
        ((D.legs s).permutations.map fun l => of k κ' (D.setLegs s l)).sum :=
  lift_of _ _ _ _ _ _ D

omit [CharZero k] in
/-- The sum over the orderings of the legs at a site, divided by the number of orderings, in the
form of the lemma files. -/
theorem orderingSum_factorial_inv (κ' : S → SiteKind) (s : S) (D : TangleDiagram S) :
    orderingSum κ' s (fun n => ((n.factorial : k))⁻¹) D =
      ((D.numLegs s).factorial : k)⁻¹ •
        ((D.legs s).permutations.map fun l => of k κ' (D.setLegs s l)).sum :=
  rfl

theorem factorial_inv_mul (k : Type*) [Field k] [CharZero k] (n : ℕ) :
    ((n.factorial : k))⁻¹ * (n.factorial : k) = 1 :=
  inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- When all orderings of the legs at the site give the same class, this class is the value. -/
theorem symmetrizationAt_of_eq_of_forall (D : TangleDiagram S) (x : TangleSpace k κ')
    (h : ∀ l : List D.L, l.Perm (D.legs s) → of k κ' (D.setLegs s l) = x) :
    symmetrizationAt k s κ κ' hs hκ (of k κ D) = x := by
  rw [symmetrizationAt_of, ← orderingSum_factorial_inv, orderingSum_eq_smul _ D x h, factorial_inv_mul k, one_smul]

/-- A diagram with at most one leg at the site is sent to itself. -/
theorem symmetrizationAt_of_numLegs_le_one (D : TangleDiagram S) (hn : D.numLegs s ≤ 1) :
    symmetrizationAt k s κ κ' hs hκ (of k κ D) = of k κ' D := by
  refine symmetrizationAt_of_eq_of_forall hs hκ D _ fun l hl => ?_
  have : l = D.legs s := eq_of_perm_of_length_le_one hl hn
  rw [this, setLegs_self]

/-- A diagram with at most two legs at the site, placed on a circle, is sent to itself: all
orderings of two points on a circle agree. -/
theorem symmetrizationAt_of_numLegs_le_two (hs' : κ' s = SiteKind.circle) (D : TangleDiagram S)
    (hn : D.numLegs s ≤ 2) :
    symmetrizationAt k s κ κ' hs hκ (of k κ D) = of k κ' D := by
  rw [symmetrizationAt_of, ← orderingSum_factorial_inv, orderingSum_of_numLegs_le_two _ hs' D hn, factorial_inv_mul k, one_smul]

/-- Two legs `a`, `b` at the site: the value is half the sum of the diagrams with the legs in the
orders `a, b` and `b, a`. -/
theorem symmetrizationAt_of_two_legs (D : TangleDiagram S) {a b : D.L} (hab : D.legs s = [a, b]) :
    symmetrizationAt k s κ κ' hs hκ (of k κ D) =
      (2 : k)⁻¹ • (of k κ' D + of k κ' (D.setLegs s [b, a])) := by
  have hne : a ≠ b := by
    have := D.legs_nodup s
    rw [hab] at this
    simpa using this
  have hperm : ([a, b] : List D.L).permutations.Perm [[a, b], [b, a]] := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_permutations _ (by simpa using hne)) ?_).mpr ?_
    · simp only [List.nodup_cons, List.mem_singleton, List.cons.injEq, and_true, not_and,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil]
      exact fun h _ => hne h
    · intro l
      rw [List.mem_permutations, List.perm_pair]
      simp
  rw [symmetrizationAt_of, ← orderingSum_factorial_inv]
  unfold orderingSum numLegs
  rw [hab, (hperm.map _).sum_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
    List.length_nil]
  rw [← hab, setLegs_self]
  norm_num [Nat.factorial]

/-- The symmetrization of the sum of the diagrams in which a leg `ℓ` at the site is merged into
the other legs at the site (a link relation, when the colour carries them): the average, over the
orderings `m` of the other legs, of the difference of the two diagrams with `ℓ` placed after `m`
and before `m`. -/
theorem symmetrizationAt_sum_fuse (D : TangleDiagram S) (ℓ : D.L) (hℓ : ℓ ∈ D.legs s) :
    symmetrizationAt k s κ κ' hs hκ
      (∑ v : {v : D.L // v ≠ ℓ}, if v.1 ∈ D.legs s then of k κ (D.fuse v.1 ℓ v.2) else 0) =
        (((D.numLegs s - 1).factorial : k))⁻¹ •
          (((D.legs s).erase ℓ).permutations.map fun m =>
            of k κ' (D.setLegs s (m ++ [ℓ])) - of k κ' (D.setLegs s (ℓ :: m))).sum := by
  have hs' : κ' s = SiteKind.interval ∨ κ' s = SiteKind.circle :=
    hs.elim (fun h => Or.inl h.2) fun h => Or.inr h.2
  rw [map_sum, ← sum_orderingSum_fuse_erase (fun n => ((n.factorial : k))⁻¹) hs' D ℓ hℓ]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · exact symmetrizationAt_of hs hκ _
  · exact map_zero _

/-- On a circle the two diagrams agree, so that the symmetrization of a link relation vanishes;
on an interval they differ by moving the leg `ℓ` from the last place to the first. -/
theorem symmetrizationAt_sum_fuse_circle (hs' : κ' s = SiteKind.circle) (D : TangleDiagram S)
    (ℓ : D.L) (hℓ : ℓ ∈ D.legs s) :
    symmetrizationAt k s κ κ' hs hκ
      (∑ v : {v : D.L // v ≠ ℓ}, if v.1 ∈ D.legs s then of k κ (D.fuse v.1 ℓ v.2) else 0) =
        0 := by
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
    (orderingSum_link_self (fun n => ((n.factorial : k))⁻¹) hs' D ℓ hℓ)
  split_ifs
  · exact symmetrizationAt_of hs hκ _
  · exact map_zero _

/-- The total coefficient of the diagrams without trivalent vertices in the symmetrization of
such a diagram is `1`: an average is taken, not a sum. -/
theorem vertexFree_symmetrizationAt_of (D : TangleDiagram S) (hD : Fintype.card D.V = 0) :
    vertexFree k κ' (Fintype.card D.L) (symmetrizationAt k s κ κ' hs hκ (of k κ D)) = 1 := by
  rw [symmetrizationAt_of, ← orderingSum_factorial_inv, vertexFree_orderingSum _ D hD, factorial_inv_mul k]

/-- The symmetrization of a diagram without trivalent vertices is not zero. -/
theorem symmetrizationAt_of_ne_zero (D : TangleDiagram S) (hD : Fintype.card D.V = 0) :
    symmetrizationAt k s κ κ' hs hκ (of k κ D) ≠ 0 := by
  intro h
  have := vertexFree_symmetrizationAt_of (k := k) hs hκ D hD
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- The symmetrization map keeps the degree: the image of the part of degree `n` lies in the
part of degree `n`. -/
theorem map_degreePart_symmetrizationAt_le (n : ℕ) :
    (degreePart k κ n).map (symmetrizationAt k s κ κ' hs hκ) ≤ degreePart k κ' n :=
  Submodule.map_le_iff_le_comap.mpr fun x hx => symmetrizationAt_mem_degreePart_of_mem hs hκ n x hx

/-- Up to diagrams with fewer legs on the component, the symmetrization of a diagram is the
diagram itself, with its legs placed on the component in their own order. -/
theorem symmetrizationAt_of_sub_of_mem (D : TangleDiagram S) :
    symmetrizationAt k s κ κ' hs hκ (of k κ D) - of k κ' D ∈
      Submodule.span k
        {x | ∃ E : TangleDiagram S, E.numLegs s < D.numLegs s ∧ x = of k κ' E} := by
  have hs' : κ' s = SiteKind.interval ∨ κ' s = SiteKind.circle := by
    rcases hs with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  rw [symmetrizationAt_of, ← orderingSum_factorial_inv]
  exact orderingSum_sub_of_mem _ hs' D (factorial_inv_mul k _)

/-- The symmetrization map is surjective: by induction on the number of legs on the component,
every diagram is the symmetrization of itself up to diagrams with fewer legs there. -/
theorem symmetrizationAt_surjective :
    Function.Surjective (symmetrizationAt k s κ κ' hs hκ) := by
  have key : ∀ n : ℕ, ∀ D : TangleDiagram S, D.numLegs s = n →
      of k κ' D ∈ LinearMap.range (symmetrizationAt k s κ κ' hs hκ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D hD
      have h1 := symmetrizationAt_of_sub_of_mem (k := k) hs hκ D
      have h2 : Submodule.span k
          {x | ∃ E : TangleDiagram S, E.numLegs s < D.numLegs s ∧ x = of k κ' E} ≤
            LinearMap.range (symmetrizationAt k s κ κ' hs hκ) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨E, hE, rfl⟩
        exact ih _ (hD ▸ hE) E rfl
      have h3 := Submodule.sub_mem _ (LinearMap.mem_range_self _ (of k κ D)) (h2 h1)
      rwa [sub_sub_cancel] at h3
  intro x
  induction x using induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hof D => exact key _ D rfl
  | hadd x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩
  | hsmul r x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r • a, map_smul _ r a⟩

/-- The symmetrization map onto a strand is a bijection when no colour of the target carries
link relations: it is onto, and it is injective by the Poincaré–Birkhoff–Witt theorem for
diagrams, whose left inverse is found by induction on the number of legs on the strand. -/
theorem symmetrizationAt_bijective_of_interval
    (hs₀ : κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hno : ∀ t, κ' t ≠ SiteKind.circledAsterisk) :
    Function.Bijective (symmetrizationAt k s κ κ' (Or.inl hs₀) hκ) :=
  ⟨symmetrizationAt_injective hs₀ hκ hno, symmetrizationAt_surjective _ _⟩

end general

section closing

variable {S : Type} {s : S} {κ κ' : S → SiteKind}

/-- Closing an interval of the skeleton to a circle by joining its two ends: the linear map
between the spaces of diagrams that sends each diagram to itself. -/
def closeIntervalAt (k : Type*) [CommRing k] (s : S) (κ κ' : S → SiteKind)
    (hs : κ s = SiteKind.interval) (hs' : κ' s = SiteKind.circle)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) : TangleSpace k κ →ₗ[k] TangleSpace k κ' :=
  lift (fun D => of k κ' D)
    (fun D E h => by
      obtain ⟨f, g, hgraph, hlegs⟩ := h
      refine of_iso ⟨f, g, hgraph, fun t => ?_⟩
      by_cases ht : t = s
      · subst ht
        have := hlegs t
        rw [hs] at this
        rw [hs']
        exact this ▸ List.IsRotated.refl _
      · rw [hκ t ht]
        exact hlegs t)
    (fun D v i j hij => of_swapSlots D v hij)
    (fun D v w hD hvw => of_ihx D hD hvw)
    (fun D t l₁ l₂ p q hpq ht hl => by
      refine of_stu D hpq ?_ hl
      by_cases hts : t = s
      · subst hts
        exact Or.inr hs'
      · rw [hκ t hts]
        exact ht)
    (fun D t ℓ ht hℓ => by
      refine of_link D ?_ hℓ
      have hts : t ≠ s := by
        rintro rfl
        rw [hs] at ht
        cases ht
      rw [hκ t hts]
      exact ht)

/-- Placing the legs of a plain colour on a circle is the same as placing them on an interval
and then closing the interval. -/
theorem closeIntervalAt_symmetrizationAt {k : Type*} [Field k] [CharZero k] [DecidableEq S]
    {κ₁ : S → SiteKind} (hs : κ s = SiteKind.asterisk) (hs₁ : κ₁ s = SiteKind.interval)
    (hs' : κ' s = SiteKind.circle) (hκ₁ : ∀ t, t ≠ s → κ₁ t = κ t)
    (hκ' : ∀ t, t ≠ s → κ' t = κ t) (x : TangleSpace k κ) :
    closeIntervalAt k s κ₁ κ' hs₁ hs' (fun t ht => (hκ' t ht).trans (hκ₁ t ht).symm)
      (symmetrizationAt k s κ κ₁ (Or.inl ⟨hs, hs₁⟩) hκ₁ x) =
        symmetrizationAt k s κ κ' (Or.inr ⟨Or.inl hs, hs'⟩) hκ' x := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    rw [symmetrizationAt_of, symmetrizationAt_of, ← orderingSum_factorial_inv,
      ← orderingSum_factorial_inv]
    unfold orderingSum
    rw [map_smul, map_list_sum, List.map_map]
    congr 2
    exact List.map_congr_left fun l _ => lift_of _ _ _ _ _ _ _
  | hadd x y hx hy => simp [hx, hy]
  | hsmul r x hx => simp [hx]

end closing

section examples

/-- The strut: an edge that joins the legs `0` and `1`, without trivalent vertices. Placed on a
circle it is the chord diagram with one chord. -/
def strut : TangleDiagram Unit where
  V := Empty
  L := Fin 2
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1)
      pair_pair := by rintro (⟨v, _⟩ | l) <;> simp
      pair_ne := by
        rintro (⟨v, _⟩ | l)
        · exact v.elim
        · fin_cases l <;> simp }
  legs := fun _ => [0, 1]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := fun v => v.elim

/-- Two struts: the legs `0, 1, 2, 3` in this order, an edge that joins `0` to `1` and an edge
that joins `2` to `3`. Placed on a circle it is the chord diagram with two chords side by
side. -/
def twoStruts : TangleDiagram Unit where
  V := Empty
  L := Fin 4
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1 * Equiv.swap 2 3)
      pair_pair := by
        rintro (⟨v, _⟩ | l)
        · exact v.elim
        · fin_cases l <;> rfl
      pair_ne := by
        rintro (⟨v, _⟩ | l)
        · exact v.elim
        · fin_cases l <;> decide }
  legs := fun _ => [0, 1, 2, 3]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := fun v => v.elim

/-- Two struts with alternating legs: the legs `0, 1, 2, 3` in this order, an edge that joins
`0` to `2` and an edge that joins `1` to `3`. Placed on a circle it is the chord diagram with two
crossing chords. -/
def crossedStruts : TangleDiagram Unit where
  V := Empty
  L := Fin 4
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 2 * Equiv.swap 1 3)
      pair_pair := by
        rintro (⟨v, _⟩ | l)
        · exact v.elim
        · fin_cases l <;> rfl
      pair_ne := by
        rintro (⟨v, _⟩ | l)
        · exact v.elim
        · fin_cases l <;> decide }
  legs := fun _ => [0, 1, 2, 3]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := fun v => v.elim

/-- An edge that joins a leg of the colour `0` to a leg of the colour `1`. -/
def mixedStrut : TangleDiagram (Fin 2) where
  V := Empty
  L := Fin 2
  graph := strut.graph
  legs := fun s => [s]
  legs_nodup := fun _ => List.nodup_singleton _
  legs_disjoint := fun s t h => by simpa using Ne.symm h
  legs_cover := fun l => ⟨l, by simp⟩
  linked_leg := fun v => v.elim

/-- The three diagrams are the small diagrams of the lemma files. -/
theorem strut_eq : strut = SmallDiagram.strut :=
  rfl

theorem twoStruts_eq : twoStruts = SmallDiagram.parallelChords :=
  rfl

theorem crossedStruts_eq : crossedStruts = SmallDiagram.crossedChords :=
  rfl

/-- The strut, symmetrized from open to closed diagrams, is the circle with one chord. -/
theorem symmetrizationAt_strut :
    symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (of ℚ _ strut) = of ℚ _ strut :=
  symmetrizationAt_of_numLegs_le_two _ _ rfl strut (by decide)

/-- The circle with one chord is not zero. -/
theorem of_strut_ne_zero : of ℚ (fun _ : Unit => SiteKind.circle) strut ≠ 0 :=
  of_ne_zero_of_card_eq_zero ℚ _ strut rfl

/-- Two struts, symmetrized from open to closed diagrams: of the twenty-four orderings of the
four legs, sixteen give two chords side by side and eight give two crossing chords, so the value
is two thirds of the first chord diagram plus one third of the second. -/
theorem symmetrizationAt_twoStruts :
    symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (of ℚ _ twoStruts) =
      (2 / 3 : ℚ) • of ℚ _ twoStruts + (1 / 3 : ℚ) • of ℚ _ crossedStruts := by
  rw [symmetrizationAt_of, ← orderingSum_factorial_inv, twoStruts_eq, crossedStruts_eq,
    orderingSum_parallelChords, smul_add, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul, smul_smul]
  norm_num [Nat.factorial]

/-- Two struts, their legs placed on an oriented interval: each of the three chord diagrams with
two chords, side by side, nested and crossing, arises from eight of the twenty-four orderings, so
the value is the mean of the three. -/
theorem symmetrizationAt_twoStruts_interval :
    symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval)
      (Or.inl ⟨rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (of ℚ _ twoStruts) =
      (1 / 3 : ℚ) • (of ℚ _ twoStruts + of ℚ _ SmallDiagram.nestedChords +
        of ℚ _ crossedStruts) := by
  rw [symmetrizationAt_of, ← orderingSum_factorial_inv, twoStruts_eq, crossedStruts_eq,
    orderingSum_parallelChords_of_interval rfl]
  simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_add, smul_smul]
  norm_num [Nat.factorial]

/-- On a circle, two chords side by side and two crossing chords are different. -/
theorem of_twoStruts_sub_of_crossedStruts_ne_zero :
    of ℚ (fun _ : Unit => SiteKind.circle) twoStruts - of ℚ _ crossedStruts ≠ 0 :=
  of_parallelChords_sub_of_crossedChords_ne_zero ℚ

/-- The symmetrization of two struts is not the circle with two chords side by side, which is
the connected sum of the symmetrizations of the two struts: symmetrization does not carry the
disjoint union of open diagrams to the connected sum of closed diagrams. -/
theorem symmetrizationAt_twoStruts_ne :
    symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (of ℚ _ twoStruts) ≠ of ℚ _ twoStruts := by
  rw [symmetrizationAt_twoStruts]
  intro h
  refine of_twoStruts_sub_of_crossedStruts_ne_zero ?_
  linear_combination (norm := module) (-3 : ℚ) • h

/-- The wheel with two spokes, symmetrized from open to closed diagrams, is twice the difference
of the two chord diagrams with two chords. -/
theorem symmetrizationAt_wheelDiagram_two :
    symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (of ℚ _ (wheelDiagram 2)) =
      (2 : ℚ) • (of ℚ _ twoStruts - of ℚ _ crossedStruts) := by
  rw [symmetrizationAt_of_numLegs_le_two _ _ rfl (wheelDiagram 2) (by decide), twoStruts_eq,
    crossedStruts_eq, of_wheelDiagram_two, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat]

/-- Two struts have four legs, so twenty-four orderings are averaged; the total coefficient of
the chord diagrams in the result is `1`. -/
theorem vertexFree_symmetrizationAt_twoStruts :
    vertexFree ℚ (fun _ : Unit => SiteKind.circle) 4
      (symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (of ℚ _ twoStruts)) = 1 :=
  vertexFree_symmetrizationAt_of _ _ twoStruts rfl

/-- Two colours with link relations, the first of which is placed on a circle: the edge between
the two colours is sent to itself. -/
theorem symmetrizationAt_mixedStrut :
    symmetrizationAt ℚ (0 : Fin 2) ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
      ![SiteKind.circle, SiteKind.circledAsterisk] (Or.inr ⟨Or.inr rfl, rfl⟩)
      (fun t ht => by fin_cases t; exact absurd rfl ht; rfl)
      (of ℚ _ mixedStrut) = of ℚ _ mixedStrut :=
  symmetrizationAt_of_numLegs_le_one _ _ mixedStrut (by decide)

end examples

end SymmetrizationAtSanity

end Jacobi

end
