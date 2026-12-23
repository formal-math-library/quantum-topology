import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UnitInterval

/-!
# A simple polytope and the cubes of its facets

Let `R` be a relation between the facets of a polytope `P` such that some facets have a common point
exactly when no two of them are related. Then `P` is homeomorphic to the space of the functions `ℓ`
from the facets to the unit interval such that no two related facets have positive values. The facet
`d` corresponds to the functions with the value `1` at `d`.

* `ComplementaryLemmas.FacetCube.point c ℓ`: the point with the coordinates `ℓ`, if `c S` is a point inside
  the face in which the facets in `S` meet.
* `ComplementaryLemmas.IsFacetSystem`: the properties of a polytope with these points that are needed.
* `ComplementaryLemmas.IsFacetSystem.homeomorph`: the homeomorphism.
-/

open unitInterval

namespace ComplementaryLemmas

namespace FacetCube

variable {D E : Type*} [Fintype D] [DecidableEq D] [AddCommGroup E] [Module ℝ E]

/-- The length of the set of those `t` for which `S` consists of the coordinates `≥ t`. -/
def weight (ℓ : D → I) (S : Finset D) : ℝ :=
  max 0 (((S.inf ℓ : I) : ℝ) - ((Sᶜ.sup ℓ : I) : ℝ))

/-- The point with the coordinates `ℓ`: the mean value of `c S` over `0 < t ≤ 1`, where `S` consists
of the coordinates `≥ t`. -/
def point (c : Finset D → E) (ℓ : D → I) : E :=
  ∑ S, weight ℓ S • c S

/-- The coordinates outside `A` are multiplied by `m`, those in `A` are `1`. -/
def shrink (A : Finset D) (m : I) (ℓ : D → I) (d : D) : I :=
  if d ∈ A then 1 else m * ℓ d

theorem weight_shrink {A : Finset D} (m : I) {ℓ : D → I} (hA : ∀ d ∈ A, ℓ d = 1) (S : Finset D) :
    weight (shrink A m ℓ) S = m * weight ℓ S + if S = A then 1 - (m : ℝ) else 0 := by
  by_cases h : A ⊆ S
  · have hs : Sᶜ.sup (shrink A m ℓ) = m * Sᶜ.sup ℓ := by
      refine .trans (Finset.sup_congr rfl fun d hd => if_neg fun hdA =>
        Finset.mem_compl.1 hd (h hdA)) ?_
      exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x => m * x)
        (fun _ _ h => mul_le_mul_right h m) (mul_zero m)).symm
    by_cases hSA : S = A
    · subst hSA
      have hi : S.inf ℓ = 1 := (Finset.inf_eq_top_iff _ _).2 hA
      have hi' : S.inf (shrink S m ℓ) = 1 :=
        (Finset.inf_eq_top_iff _ _).2 fun d hd => if_pos hd
      have key (x : I) : max 0 (((1 : I) : ℝ) - (x : ℝ)) = 1 - x :=
        max_eq_right (sub_nonneg.2 x.2.2)
      rw [weight, weight, hs, hi, hi', if_pos rfl, key, key]
      push_cast
      ring
    · obtain ⟨d₀, hd₀, hd₀A⟩ := Finset.exists_of_ssubset (h.ssubset_of_ne (Ne.symm hSA))
      have hi : S.inf (shrink A m ℓ) = m * S.inf ℓ := by
        refine le_antisymm ?_ (Finset.le_inf fun d hd => ?_)
        · obtain ⟨d₁, hd₁, e⟩ := Finset.exists_mem_eq_inf S ⟨d₀, hd₀⟩ ℓ
          by_cases hd₁A : d₁ ∈ A
          · have h₀ : ℓ d₀ = S.inf ℓ :=
              le_antisymm (by rw [e, hA _ hd₁A]; exact le_one') (Finset.inf_le hd₀)
            rw [← h₀]
            exact (Finset.inf_le hd₀).trans_eq (if_neg hd₀A)
          · rw [e]
            exact (Finset.inf_le hd₁).trans_eq (if_neg hd₁A)
        · by_cases hdA : d ∈ A
          · rw [shrink, if_pos hdA]
            exact le_one'
          · rw [shrink, if_neg hdA]
            exact mul_le_mul_right (Finset.inf_le hd) m
      rw [weight, weight, hs, hi, if_neg hSA, add_zero, mul_max_of_nonneg _ _ m.2.1, mul_zero]
      push_cast
      rw [mul_sub]
  · obtain ⟨d, hd, hdS⟩ := Finset.not_subset.1 h
    have key (ℓ' : D → I) (h' : ℓ' d = 1) : weight ℓ' S = 0 :=
      max_eq_left (sub_nonpos.2 (le_one'.trans (h'.ge.trans
        (Finset.le_sup (f := ℓ') (Finset.mem_compl.2 hdS)))))
    rw [key _ (if_pos hd), key ℓ (hA d hd), if_neg fun e => h e.ge, mul_zero, add_zero]

theorem point_shrink (c : Finset D → E) {A : Finset D} (m : I) {ℓ : D → I}
    (hA : ∀ d ∈ A, ℓ d = 1) :
    point c (shrink A m ℓ) = (m : ℝ) • point c ℓ + (1 - (m : ℝ)) • c A := by
  simp only [point, weight_shrink m hA, add_smul, Finset.sum_add_distrib, mul_smul,
    Finset.smul_sum, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The set of the coordinates with the value `1`. -/
noncomputable def ones (ℓ : D → I) : Finset D :=
  {d | ℓ d = 1}

omit [DecidableEq D] in
theorem mem_ones {ℓ : D → I} {d : D} : d ∈ ones ℓ ↔ ℓ d = 1 := by
  simp [ones]

/-- Coordinates arise from others with more values `1`, or all the other values are `0`. -/
theorem exists_eq_shrink (ℓ : D → I) : ∃ (m : I) (ℓ' : D → I), m < 1 ∧ ℓ = shrink (ones ℓ) m ℓ' ∧
    (∀ d ∈ ones ℓ, ℓ' d = 1) ∧ (∀ d, ℓ d = 0 → ℓ' d = 0) ∧ (m = 0 ∨ ones ℓ ⊂ ones ℓ') := by
  have hle (d : D) (hd : d ∉ ones ℓ) : ℓ d ≤ (ones ℓ)ᶜ.sup ℓ :=
    Finset.le_sup (f := ℓ) (Finset.mem_compl.2 hd)
  have hlt : (ones ℓ)ᶜ.sup ℓ < 1 :=
    (Finset.sup_lt_iff (bot_lt_top : (⊥ : I) < ⊤)).2 fun d hd =>
      lt_of_le_of_ne le_one' fun h => Finset.mem_compl.1 hd (mem_ones.2 h)
  obtain ⟨m, hm⟩ : ∃ m, m = (ones ℓ)ᶜ.sup ℓ := ⟨_, rfl⟩
  rw [← hm] at hle hlt
  by_cases h0 : m = 0
  · refine ⟨m, ℓ, hlt, funext fun d => ?_, fun d hd => mem_ones.1 hd, fun d hd => hd, .inl h0⟩
    by_cases hd : d ∈ ones ℓ
    · rw [shrink, if_pos hd, mem_ones.1 hd]
    · rw [shrink, if_neg hd, h0, zero_mul]
      exact le_antisymm ((hle d hd).trans_eq h0) nonneg'
  have hm0 : (0 : ℝ) < m := lt_of_le_of_ne m.2.1 fun h => h0 (Subtype.ext h.symm)
  let ℓ' (d : D) : I := if hd : d ∈ ones ℓ then 1 else
    ⟨ℓ d / m, div_mem (ℓ d).2.1 m.2.1 (hle d hd)⟩
  have h₁ (d : D) (hd : d ∈ ones ℓ) : ℓ' d = 1 := dif_pos hd
  have h₂ (d : D) (hd : d ∉ ones ℓ) : ((ℓ' d : I) : ℝ) = ℓ d / m :=
    congrArg Subtype.val (dif_neg hd)
  refine ⟨m, ℓ', hlt, funext fun d => ?_, h₁, fun d hd => ?_, .inr ?_⟩
  · by_cases hd : d ∈ ones ℓ
    · rw [shrink, if_pos hd, mem_ones.1 hd]
    · rw [shrink, if_neg hd]
      refine Subtype.ext ?_
      push_cast
      rw [h₂ d hd, mul_div_cancel₀ _ hm0.ne']
  · have hd' : d ∉ ones ℓ := fun h => zero_ne_one (hd.symm.trans (mem_ones.1 h))
    refine Subtype.ext ?_
    rw [h₂ d hd', hd]
    simp
  · have hne : (ones ℓ)ᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h] at hm
      exact h0 hm
    obtain ⟨d, hd, e⟩ := Finset.exists_mem_eq_sup _ hne ℓ
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun d hd => mem_ones.2 (h₁ d hd), fun h => ?_⟩
    refine Finset.mem_compl.1 hd (h.ge (mem_ones.2 (Subtype.ext ?_)))
    rw [h₂ d (Finset.mem_compl.1 hd), ← e, ← hm, div_self hm0.ne']
    rfl

theorem ones_shrink {A : Finset D} {m : I} (hm : m < 1) (ℓ : D → I) : ones (shrink A m ℓ) = A := by
  ext d
  rw [mem_ones, shrink]
  split_ifs with h
  · simp [h]
  · exact iff_of_false (fun e => (mul_le_left.trans_lt hm).ne e) h

end FacetCube

open FacetCube

variable {D E : Type*} [Fintype D] [DecidableEq D] [AddCommGroup E] [Module ℝ E]

/-- The polytope consists of the points of `W` at which the functions `g d` are not negative. Two
facets that `R` relates do not meet, and `c S` is a point at which exactly the functions `g d` with
`d` in `S` are `0`, if no two members of `S` are related. -/
structure IsFacetSystem (W : Set E) (R : D → D → Prop) (g : D → E → ℝ) (c : Finset D → E) :
    Prop where
  combination_mem (s : ℝ) {x y : E} : x ∈ W → y ∈ W → s • x + (1 - s) • y ∈ W
  map_combination (d : D) (s : ℝ) (x y : E) :
    g d (s • x + (1 - s) • y) = s * g d x + (1 - s) * g d y
  mem {S : Finset D} : (∀ d ∈ S, ∀ e ∈ S, ¬R d e) → c S ∈ W
  nonneg {S : Finset D} : (∀ d ∈ S, ∀ e ∈ S, ¬R d e) → ∀ d, 0 ≤ g d (c S)
  eq_zero_iff {S : Finset D} : (∀ d ∈ S, ∀ e ∈ S, ¬R d e) → ∀ d, g d (c S) = 0 ↔ d ∈ S
  ne_zero {x : E} : x ∈ W → (∀ d, 0 ≤ g d x) → ∀ {d e : D}, R d e → g d x = 0 → g e x ≠ 0
  eq_of_le {x y : E} : x ∈ W → y ∈ W → (∀ d, g d y ≤ g d x) → x = y

namespace IsFacetSystem

variable {W : Set E} {R : D → D → Prop} {g : D → E → ℝ} {c : Finset D → E}

omit [DecidableEq D] in
theorem free_ones {ℓ : D → I} (hℓ : ∀ d e, R d e → ℓ d = 0 ∨ ℓ e = 0) :
    ∀ d ∈ ones ℓ, ∀ e ∈ ones ℓ, ¬R d e := by
  intro d hd e he h
  rcases hℓ d e h with h | h
  · exact zero_ne_one (h.symm.trans (mem_ones.1 hd))
  · exact zero_ne_one (h.symm.trans (mem_ones.1 he))

omit [Fintype D] in
theorem free_shrink {A : Finset D} (m : I) {ℓ : D → I} (hℓ : ∀ d e, R d e → ℓ d = 0 ∨ ℓ e = 0)
    (hA : ∀ d ∈ A, ℓ d = 1) (d e : D) (hde : R d e) : shrink A m ℓ d = 0 ∨ shrink A m ℓ e = 0 := by
  have key (d : D) (hd : ℓ d = 0) : shrink A m ℓ d = 0 := by
    rw [shrink, if_neg fun h => zero_ne_one (hd.symm.trans (hA d h)), hd, mul_zero]
  exact (hℓ d e hde).imp (key d) (key e)

/-- Induction over the number of coordinates with a value below `1`. -/
theorem induction {p : (D → I) → Prop}
    (zero : ∀ ℓ : D → I, (∀ d e, R d e → ℓ d = 0 ∨ ℓ e = 0) → ℓ = shrink (ones ℓ) 0 ℓ → p ℓ)
    (step : ∀ (A : Finset D) (m : I) (ℓ : D → I), (∀ d e, R d e → ℓ d = 0 ∨ ℓ e = 0) → 0 < m →
      m < 1 → A ⊂ ones ℓ → p ℓ → p (shrink A m ℓ))
    (ℓ : D → I) (hℓ : ∀ d e, R d e → ℓ d = 0 ∨ ℓ e = 0) : p ℓ := by
  obtain ⟨n, hn⟩ : ∃ n, n = (ones ℓ)ᶜ.card := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing ℓ with
  | _ n ih =>
    obtain ⟨m, ℓ', hm, h, h₁, h₀, h'⟩ := exists_eq_shrink ℓ
    rcases eq_or_ne m 0 with rfl | h0
    · refine zero ℓ hℓ (h.trans (funext fun d => ?_))
      rw [shrink, shrink, zero_mul, zero_mul]
    · replace h' := h'.resolve_left h0
      rw [h]
      refine step _ m ℓ' (fun d e hde => (hℓ d e hde).imp (h₀ d) (h₀ e))
        (lt_of_le_of_ne nonneg' h0.symm) hm h' (ih _ ?_ ℓ' (fun d e hde =>
          (hℓ d e hde).imp (h₀ d) (h₀ e)) rfl)
      rw [hn]
      exact Finset.card_lt_card (Finset.compl_ssubset_compl.2 h')

theorem point_eq_of_zero {ℓ : D → I} (h : ℓ = shrink (ones ℓ) 0 ℓ) : point c ℓ = c (ones ℓ) := by
  have := point_shrink c 0 (A := ones ℓ) (ℓ := ℓ) fun d hd => mem_ones.1 hd
  rw [← h] at this
  simpa using this

/-- The points lie in every convex set that contains the chosen ones. -/
theorem point_mem {K : Set E} (hK : Convex ℝ K)
    (hc : ∀ S : Finset D, (∀ d ∈ S, ∀ e ∈ S, ¬R d e) → c S ∈ K) (ℓ : D → I)
    (hℓ : ∀ d e, R d e → ℓ d = 0 ∨ ℓ e = 0) : point c ℓ ∈ K := by
  refine induction (R := R) (p := fun ℓ => point c ℓ ∈ K) (fun ℓ hℓ h => ?_)
    (fun A m ℓ hℓ _ _ hA h => ?_) ℓ hℓ
  · rw [point_eq_of_zero h]
    exact hc _ (free_ones hℓ)
  · rw [point_shrink c m fun d hd => mem_ones.1 (hA.subset hd)]
    exact hK h (hc A fun d hd e he => free_ones hℓ d (hA.subset hd) e (hA.subset he)) m.2.1
      (sub_nonneg.2 m.2.2) (by ring)

variable (h : IsFacetSystem W R g c)
include h

/-- The facet `d` belongs to the coordinates with the value `1` at `d`. -/
theorem point_mem_and (ℓ : D → I) (hℓ : ∀ d e, R d e → ℓ d = 0 ∨ ℓ e = 0) :
    point c ℓ ∈ W ∧ (∀ d, 0 ≤ g d (point c ℓ)) ∧ ∀ d, g d (point c ℓ) = 0 ↔ ℓ d = 1 := by
  refine induction (R := R) (p := fun ℓ => point c ℓ ∈ W ∧ (∀ d, 0 ≤ g d (point c ℓ)) ∧
    ∀ d, g d (point c ℓ) = 0 ↔ ℓ d = 1) (fun ℓ hℓ h' => ?_) (fun A m ℓ hℓ h₀ h₁ hA ih => ?_) ℓ hℓ
  · rw [point_eq_of_zero h']
    exact ⟨h.mem (free_ones hℓ), h.nonneg (free_ones hℓ), fun d =>
      (h.eq_zero_iff (free_ones hℓ) d).trans mem_ones⟩
  · have hf : ∀ d ∈ A, ∀ e ∈ A, ¬R d e := fun d hd e he =>
      free_ones hℓ d (hA.subset hd) e (hA.subset he)
    have hm₀ : (0 : ℝ) < m := h₀
    have hm₁ : (0 : ℝ) < 1 - m := sub_pos.2 h₁
    rw [point_shrink c m fun d hd => mem_ones.1 (hA.subset hd)]
    refine ⟨h.combination_mem _ ih.1 (h.mem hf), fun d => ?_, fun d => ?_⟩ <;>
      rw [h.map_combination]
    · exact add_nonneg (mul_nonneg hm₀.le (ih.2.1 d)) (mul_nonneg hm₁.le (h.nonneg hf d))
    · rw [add_eq_zero_iff_of_nonneg (mul_nonneg hm₀.le (ih.2.1 d))
        (mul_nonneg hm₁.le (h.nonneg hf d)), mul_eq_zero_iff_left hm₀.ne',
        mul_eq_zero_iff_left hm₁.ne', h.eq_zero_iff hf, ih.2.2, ← mem_ones, ← mem_ones,
        ones_shrink h₁]
      exact and_iff_right_of_imp fun hd => hA.subset hd

/-- A point determines its coordinates. -/
theorem eq_of_point_eq (ℓ : D → I) (hℓ : ∀ d e, R d e → ℓ d = 0 ∨ ℓ e = 0) :
    ∀ ℓ' : D → I, (∀ d e, R d e → ℓ' d = 0 ∨ ℓ' e = 0) → point c ℓ = point c ℓ' → ℓ = ℓ' := by
  have hones {ℓ ℓ' : D → I} (hℓ : ∀ d e, R d e → ℓ d = 0 ∨ ℓ e = 0)
      (hℓ' : ∀ d e, R d e → ℓ' d = 0 ∨ ℓ' e = 0) (he : point c ℓ = point c ℓ') :
      ones ℓ = ones ℓ' := by
    ext d
    rw [mem_ones, mem_ones, ← (h.point_mem_and ℓ hℓ).2.2, he, (h.point_mem_and ℓ' hℓ').2.2]
  -- the value of a function `g d` at a point on the segment from the point of `ℓ` to `c A`
  have key {A : Finset D} (m : I) {ℓ : D → I} (hℓ : ∀ d e, R d e → ℓ d = 0 ∨ ℓ e = 0)
      (hA : A ⊂ ones ℓ) :
      (∀ d, (1 - (m : ℝ)) * g d (c A) ≤ g d (point c (shrink A m ℓ))) ∧
        ∃ d, 0 < g d (c A) ∧ g d (point c (shrink A m ℓ)) = (1 - (m : ℝ)) * g d (c A) := by
    have hf : ∀ d ∈ A, ∀ e ∈ A, ¬R d e := fun d hd e he =>
      free_ones hℓ d (hA.subset hd) e (hA.subset he)
    obtain ⟨d, hd, hdA⟩ := Finset.exists_of_ssubset hA
    rw [point_shrink c m fun d hd => mem_ones.1 (hA.subset hd)]
    refine ⟨fun d => ?_, d, lt_of_le_of_ne (h.nonneg hf d) fun e => hdA
      ((h.eq_zero_iff hf d).1 e.symm), ?_⟩ <;> rw [h.map_combination]
    · exact le_add_of_nonneg_left (mul_nonneg m.2.1 ((h.point_mem_and ℓ hℓ).2.1 d))
    · rw [((h.point_mem_and ℓ hℓ).2.2 d).2 (mem_ones.1 hd), mul_zero, zero_add]
  refine induction (R := R) (p := fun ℓ => ∀ ℓ' : D → I, (∀ d e, R d e → ℓ' d = 0 ∨ ℓ' e = 0) →
    point c ℓ = point c ℓ' → ℓ = ℓ') (fun ℓ hℓ h' ℓ' hℓ' he => ?_)
    (fun A m ℓ hℓ h₀ h₁ hA ih ℓ' hℓ' he => ?_) ℓ hℓ
  · have hA := hones hℓ hℓ' he
    obtain ⟨m', ℓ₂, -, e', -, h₀', h₂⟩ := exists_eq_shrink ℓ'
    rcases eq_or_ne m' 0 with rfl | hm'
    · rw [h', e', hA]
      funext d
      rw [shrink, shrink, zero_mul, zero_mul]
    · obtain ⟨-, d, hd, e⟩ := key m' (fun d e hde => (hℓ' d e hde).imp (h₀' d) (h₀' e))
        (h₂.resolve_left hm')
      rw [← e', ← he, point_eq_of_zero h', hA, sub_mul, one_mul, eq_comm, sub_eq_self,
        mul_eq_zero_iff_right hd.ne'] at e
      exact absurd (Subtype.ext e) hm'
  · have hA' := hones (free_shrink m hℓ fun d hd => mem_ones.1 (hA.subset hd)) hℓ' he
    rw [ones_shrink h₁] at hA'
    obtain ⟨m', ℓ₂, -, e', h₁', h₀', h₂⟩ := exists_eq_shrink ℓ'
    rw [← hA'] at e' h₁' h₂
    have hℓ₂ : ∀ d e, R d e → ℓ₂ d = 0 ∨ ℓ₂ e = 0 := fun d e hde =>
      (hℓ' d e hde).imp (h₀' d) (h₀' e)
    obtain ⟨hle, d, hd, e⟩ := key m hℓ hA
    rcases eq_or_ne m' 0 with rfl | hm'
    · have hc : point c ℓ' = c A := by
        rw [e', point_shrink c 0 h₁']
        simp
      rw [he, hc, sub_mul, one_mul, eq_comm, sub_eq_self, mul_eq_zero_iff_right hd.ne'] at e
      exact absurd (Subtype.ext e.symm) (ne_of_lt h₀)
    · obtain ⟨hle', d', hd', e₂⟩ := key m' hℓ₂ (h₂.resolve_left hm')
      rw [← e', ← he] at hle' e₂
      have hm : m = m' := by
        refine Subtype.ext (le_antisymm ?_ ?_)
        · have := le_of_mul_le_mul_right ((hle' d).trans_eq e) hd
          linarith
        · have := le_of_mul_le_mul_right ((hle d').trans_eq e₂) hd'
          linarith
      subst hm
      rw [e', point_shrink c m fun d hd => mem_ones.1 (hA.subset hd),
        point_shrink c m h₁', add_left_inj] at he
      rw [e', ih ℓ₂ hℓ₂ (smul_right_injective E (ne_of_gt (show (0 : ℝ) < m from h₀)) he)]

/-- Every point of the polytope has coordinates. -/
theorem exists_point_eq {x : E} (hx : x ∈ W) (hx' : ∀ d, 0 ≤ g d x) :
    ∃ ℓ : D → I, (∀ d e, R d e → ℓ d = 0 ∨ ℓ e = 0) ∧ point c ℓ = x := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = (Finset.univ.filter fun d => g d x ≠ 0).card := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨A, hA⟩ : ∃ A : Finset D, A = Finset.univ.filter fun d => g d x = 0 := ⟨_, rfl⟩
    have memA (d : D) : d ∈ A ↔ g d x = 0 := by simp [hA]
    have hf : ∀ d ∈ A, ∀ e ∈ A, ¬R d e := fun d hd e he hde =>
      h.ne_zero hx hx' hde ((memA d).1 hd) ((memA e).1 he)
    by_cases hle : ∀ d, g d (c A) ≤ g d x
    · refine ⟨shrink A 0 fun _ => 1, fun d e hde => ?_, ?_⟩
      · have key (d : D) (hd : d ∉ A) : shrink A 0 (fun _ => 1) d = 0 := by
          rw [shrink, if_neg hd, zero_mul]
        by_cases hd : d ∈ A
        · exact .inr (key e fun he => hf d hd e he hde)
        · exact .inl (key d hd)
      · rw [h.eq_of_le hx (h.mem hf) hle, point_shrink c 0 fun _ _ => rfl]
        simp
    · push Not at hle
      obtain ⟨d₁, hd₁⟩ := hle
      -- the point where the ray from `c A` through `x` leaves the polytope
      obtain ⟨d₀, hd₀, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun d => g d x < g d (c A)) (fun d => g d x / g d (c A))
        ⟨d₁, by simpa using hd₁⟩
      replace hd₀ : g d₀ x < g d₀ (c A) := by simpa using hd₀
      have hpos (d : D) (hd : g d x < g d (c A)) : 0 < g d (c A) := (hx' d).trans_lt hd
      obtain ⟨r, hr⟩ : ∃ r, r = g d₀ x / g d₀ (c A) := ⟨_, rfl⟩
      have hr₁ : r < 1 := by rwa [hr, div_lt_one (hpos d₀ hd₀)]
      have hr₀ : 0 < r := by
        refine hr ▸ div_pos (lt_of_le_of_ne (hx' d₀) fun e => ?_) (hpos d₀ hd₀)
        exact (hpos d₀ hd₀).ne' ((h.eq_zero_iff hf d₀).2 ((memA d₀).2 e.symm))
      have hle (d : D) : r * g d (c A) ≤ g d x := by
        by_cases hd : g d x < g d (c A)
        · rw [hr, ← le_div_iff₀ (hpos d hd)]
          exact hmin d (by simpa using hd)
        · exact (mul_le_of_le_one_left (h.nonneg hf d) hr₁.le).trans (not_lt.1 hd)
      let m : I := ⟨1 - r, by linarith, by linarith⟩
      have hm : (m : ℝ) = 1 - r := rfl
      have hm₀ : (0 : ℝ) < m := by linarith
      obtain ⟨y, hy⟩ : ∃ y, y = (m : ℝ)⁻¹ • x + (1 - (m : ℝ)⁻¹) • c A := ⟨_, rfl⟩
      have hgy (d : D) : g d y = (m : ℝ)⁻¹ * (g d x - r * g d (c A)) := by
        have hrm : r = 1 - m := by linarith
        rw [hy, h.map_combination, hrm]
        field_simp
        ring
      have hgA (d : D) (hd : d ∈ A) : g d y = 0 := by
        rw [hgy, (memA d).1 hd, (h.eq_zero_iff hf d).2 hd]
        simp
      have hg₀ : g d₀ y = 0 := by
        rw [hgy, hr, div_mul_cancel₀ _ (hpos d₀ hd₀).ne', sub_self, mul_zero]
      have hcard : (Finset.univ.filter fun d => g d y ≠ 0).card < n := by
        rw [hn]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun d hd => ?_).2 ⟨d₀, ?_, ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
          exact fun h' => hd (hgA d ((memA d).2 h'))
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun h' => (hpos d₀ hd₀).ne' ((h.eq_zero_iff hf d₀).2 ((memA d₀).2 h'))
        · simp [hg₀]
      obtain ⟨ℓ, hℓ, e⟩ := ih _ hcard (hy ▸ h.combination_mem _ hx (h.mem hf)) (fun d => by
        rw [hgy]
        exact mul_nonneg (inv_nonneg.2 hm₀.le) (sub_nonneg.2 (hle d))) rfl
      have hA₁ (d : D) (hd : d ∈ A) : ℓ d = 1 := by
        rw [← (h.point_mem_and ℓ hℓ).2.2, e]
        exact hgA d hd
      refine ⟨shrink A m ℓ, free_shrink m hℓ hA₁, ?_⟩
      rw [point_shrink c m hA₁, e, hy, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hm₀.ne',
        one_smul, add_assoc, ← add_smul, mul_sub, mul_inv_cancel₀ hm₀.ne']
      simp

omit h in
/-- The point depends continuously on its coordinates. -/
theorem continuous_point [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (c : Finset D → E) : Continuous (point c) :=
  continuous_finsetSum _ fun _ _ => .smul (continuous_const.max
    ((continuous_subtype_val.comp (.finset_inf_apply fun d _ => continuous_apply d)).sub
      (continuous_subtype_val.comp (.finset_sup_apply fun d _ => continuous_apply d))))
    continuous_const

/-- The polytope is homeomorphic to the space of its coordinates. -/
noncomputable def homeomorph [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [T2Space E] : {ℓ : D → I // ∀ d e, R d e → ℓ d = 0 ∨ ℓ e = 0} ≃ₜ
      {x // x ∈ W ∧ ∀ d, 0 ≤ g d x} :=
  have : CompactSpace {ℓ : D → I // ∀ d e, R d e → ℓ d = 0 ∨ ℓ e = 0} := by
    refine isCompact_iff_compactSpace.1
      (IsClosed.isCompact (s := {ℓ : D → I | ∀ d e, R d e → ℓ d = 0 ∨ ℓ e = 0}) ?_)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun d => isClosed_iInter fun e => isClosed_iInter fun _ =>
      (isClosed_eq (continuous_apply d) continuous_const).union
        (isClosed_eq (continuous_apply e) continuous_const)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun ℓ => ⟨point c ℓ.1, (h.point_mem_and ℓ.1 ℓ.2).1,
      (h.point_mem_and ℓ.1 ℓ.2).2.1⟩)
      ⟨fun ℓ ℓ' e => Subtype.ext (h.eq_of_point_eq ℓ.1 ℓ.2 ℓ'.1 ℓ'.2 (congrArg Subtype.val e)),
        fun x => by
          obtain ⟨ℓ, hℓ, e⟩ := h.exists_point_eq x.2.1 x.2.2
          exact ⟨⟨ℓ, hℓ⟩, Subtype.ext e⟩⟩)
    (((continuous_point c).comp continuous_subtype_val).subtype_mk _)

end IsFacetSystem

end ComplementaryLemmas
