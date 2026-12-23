/-
The state sum of a disc of a knot diagram along a clasp.
-/
import Canon.JonesUnknot.Proofs.Halves.Rows

/-!
# The vector of a disc after a clasp

Two crossings that hang together on two neighbouring ends of a disc with eight ends leave it with
eight ends.  Its vector is then a combination of the old one and of the one after a single crossing.

* `RefinedNotions.JonesUnknot.Disc.HasVector.clasp`: the coefficients of the state sum after a clasp.
* `RefinedNotions.JonesUnknot.Disc.HasRow.clasp`: the row after a clasp.
-/

namespace RefinedNotions.JonesUnknot.Disc

open EndMatching

variable {R : Type*} [CommRing R] {x : Rˣ} {A : Disc} {v : List ℕ → R}

/-- The vector of a disc with eight places after a clasp. -/
def claspVector (x : Rˣ) (b : Bool) (v : List ℕ → R) (κ : List ℕ) : R :=
  if b then (x : R) * attachVector x 8 2 false v κ - ((x⁻¹ : Rˣ) : R) * v κ
  else attachVector x 8 2 true v κ - (x : R) ^ 3 * v κ

/-- The smoothings of a clasp. -/
theorem clasp_smoothings {κ : List ℕ} (hκ : κ ∈ matchings 8) (b s t : Bool) :
    (List.range 8).map (turnedPartner 8 7 (attached 3 (!b) t
        (turnedPartner 10 1 (attached 1 b s fun i => κ.getD i 0)))) =
      (if s = b ∧ t = b then attachedList 8 2 true false κ else κ) ∧
    closed (extended 1 fun i => κ.getD i 0) (smoothed b s 0) +
        closed (extended 3 (turnedPartner 10 1 (attached 1 b s fun i => κ.getD i 0)))
          (smoothed (!b) t 0) =
      if s = b ∧ t = b then attachedLoops 2 true false κ else if s = t then 1 else 0 := by
  revert κ b s t
  decide +kernel

/-- The smoothings of a crossing on two ends. -/
theorem attachedList_two {κ : List ℕ} (hκ : κ ∈ matchings 8) :
    (attachedList 8 2 false false κ = κ ∧ attachedLoops 2 false false κ = 0) ∧
    (attachedList 8 2 true true κ = κ ∧ attachedLoops 2 true true κ = 0) ∧
    attachedList 8 2 false true κ = attachedList 8 2 true false κ ∧
      attachedLoops 2 false true κ = attachedLoops 2 true false κ := by
  revert κ
  decide +kernel

/-- The vector after a clasp, from the two ways to join its ends. -/
theorem claspVector_eq (x : Rˣ) (b : Bool) (v : List ℕ → R) {κ' : List ℕ} (h : κ' ∈ matchings 8) :
    claspVector x b v κ' = ∑ κ ∈ matchings 8, v κ *
      ((if κ = κ' then (x : R) - bif b then ((x⁻¹ : Rˣ) : R) else (x : R) ^ 3 else 0) +
        if attachedList 8 2 true false κ = κ' then (bif b then (x : R) ^ 2 else 1) *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ attachedLoops 2 true false κ else 0) := by
  have e1 : v κ' = ∑ κ ∈ matchings 8, if κ = κ' then v κ else 0 := by
    rw [Finset.sum_ite_eq' _ _ v, if_pos h]
  rw [claspVector, attachVector, attachVector, e1]
  cases b
  · rw [if_neg Bool.false_ne_true, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := attachedList_two hκ
    rw [h1, h2, cond_false, cond_false]
    split_ifs <;> ring
  · rw [if_pos rfl, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    obtain ⟨⟨h1, h2⟩, -, h3, h4⟩ := attachedList_two hκ
    rw [h1, h2, h3, h4, cond_true, cond_true]
    split_ifs <;> ring

/-- **The vector of a disc after a clasp.** -/
theorem HasVector.clasp (h : A.HasVector x v) (hA : A.IsWellFormed) (hnd : A.rim.Nodup)
    (h8 : A.rim.length = 8) (b : Bool) :
    (((A.attach 1 b).rotate 1).attach 3 (!b)).HasVector x fun κ =>
      claspVector x b v (turnBack 8 1 κ) := by
  have hA1 := (hA.attach (r := 1) (by omega) b).rotate 1
  have hA2 := hA1.attach (r := 3) (by omega) (!b)
  have hnd1 : (A.attach 1 b).rim.Nodup := nodup_rim_attach hA hnd
  have hnd2 : (((A.attach 1 b).rotate 1).attach 3 (!b)).rim.Nodup :=
    nodup_rim_attach hA1 (List.nodup_rotate.2 hnd1)
  have hl1 : (A.attach 1 b).rim.length = 10 := by
    rw [length_rim_attach_sub (by omega) (by omega), h8]
  have hl2 : ((A.attach 1 b).rotate 1).rim.length = 10 := (List.length_rotate _ _).trans hl1
  have hl3 : (((A.attach 1 b).rotate 1).attach 3 (!b)).rim.length = 8 := by
    rw [length_rim_attach_sub (by omega) (by omega), hl2]
  have hl4 : ((((A.attach 1 b).rotate 1).attach 3 (!b)).rotate 7).rim.length = 8 :=
    (List.length_rotate _ _).trans hl3
  have h1 := ((((h.hasTerms.attach hA hnd (r := 1) (by omega) (by omega) b).rotate
    (hA.attach (by omega) b) hnd1 (p := 1) (by omega)).attach hA1 (List.nodup_rotate.2 hnd1)
    (r := 3) (by omega) (by omega) (!b)).rotate hA2 hnd2 (p := 7) (by omega))
  rw [h8, hl1, hl3] at h1
  have h2 : ((((A.attach 1 b).rotate 1).attach 3 (!b)).rotate 7).HasVector x
      (claspVector x b v) := by
    refine (h1.hasVector fun t ht => ?_).congr fun κ' hκ' => ?_
    · obtain ⟨t₃, h₃, rfl⟩ := List.mem_map.1 ht
      obtain ⟨t₂, h₂, h₃⟩ := List.mem_flatMap.1 h₃
      obtain ⟨t₁, h₁, rfl⟩ := List.mem_map.1 h₂
      obtain ⟨t₀, h₀, h₁⟩ := List.mem_flatMap.1 h₁
      obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 h₀
      rw [← List.mem_toFinset] at hκ
      have key : ∀ s t, (List.range 8).map (turnedPartner 8 7 (attached 3 (!b) t
          (turnedPartner 10 1 (attached 1 b s fun i => κ.getD i 0)))) ∈ matchings 8 := fun s t => by
        rw [(clasp_smoothings hκ b s t).1]
        split_ifs
        · exact attachedList_mem (by decide) le_rfl (by decide) hκ true false
        · exact hκ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₃
      rw [hl4]
      obtain rfl | rfl := h₁ <;> obtain rfl | rfl := h₃ <;> exact key _ _
    · rw [hl4] at hκ' ⊢
      simp only [List.flatMap_def, List.map_map, List.map_flatten, List.sum_flatten]
      rw [← sum_matchings, claspVector_eq x b v hκ']
      refine Finset.sum_congr rfl fun κ hκ => ?_
      have hx := x.mul_inv
      have key : ∀ s t : Bool,
          (if (List.range 8).map (turnedPartner 8 7 (attached 3 (!b) t
              (turnedPartner 10 1 (attached 1 b s fun i => κ.getD i 0)))) = κ' then
            (smoothedTerm x 3 (!b) t ((smoothedTerm x 1 b s (v κ, fun i => κ.getD i 0)).1,
              turnedPartner 10 1 (attached 1 b s fun i => κ.getD i 0))).1 else 0) =
          if (if s = b ∧ t = b then attachedList 8 2 true false κ else κ) = κ' then
            v κ * ((if s then (x : R) else 1) * (if t then (x : R) else 1)) *
              (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^
                (if s = b ∧ t = b then attachedLoops 2 true false κ else if s = t then 1 else 0)
          else 0 := fun s t => by
        obtain ⟨h2, h3⟩ := clasp_smoothings hκ b s t
        rw [h2, ← h3, smoothedTerm, smoothedTerm, pow_add]
        refine if_congr Iff.rfl ?_ rfl
        ring
      refine ((congrArg₂ (· + ·) (congrArg₂ (· + ·) (key false false) (congrArg (· + 0)
        (key false true))) (congrArg (· + 0) (congrArg₂ (· + ·) (key true false) (congrArg (· + 0)
          (key true true)))))).trans ?_
      clear key
      cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
        if_true, if_false, cond_false, cond_true]
      · split_ifs
        · linear_combination (-(v κ * x)) * hx
        · ring
        · linear_combination (-(v κ * x)) * hx
        · ring
      · split_ifs <;> ring
  have h3 := h2.rotate (hA2.rotate 7) (List.nodup_rotate.2 hnd2) (p := 1) (by omega)
  rw [hl4] at h3
  have h4 : ((((A.attach 1 b).rotate 1).attach 3 (!b)).rotate 7).rotate 1 =
      ((A.attach 1 b).rotate 1).attach 3 (!b) := by
    exact congrArg (Disc.mk _ _ _) ((List.rotate_rotate _ _ _).trans
      ((congrArg _ hl3.symm).trans (List.rotate_length _)))
  rwa [h4] at h3

/-- **The row of a disc after a clasp.**  Its two crossings have the same sign. -/
theorem HasRow.clasp {u : ℕ → Bool} {b : Bool} (h : A.HasRow u x v) (hA : A.IsWellFormed)
    (hnd : A.rim.Nodup) (h8 : A.rim.length = 8)
    (hu : (((A.attach 1 b).rotate 1).attach 3 (!b)).IsDirected u) :
    (((A.attach 1 b).rotate 1).attach 3 (!b)).HasRow u x fun κ =>
      (if (u (4 * A.size) == u (4 * A.size + 1)) == b then ((x⁻¹ : Rˣ) : R) ^ 4 else (x : R) ^ 2) *
        claspVector x b v (turnBack 8 1 κ) := by
  have h1 := HasVector.clasp h hA hnd h8 b
  have hA1 := (hA.attach (r := 1) (by omega) b).rotate 1
  set n := A.size with hn
  have hlen : ((A.attach 1 b).rotate 1).rim.length = 10 :=
    (List.length_rotate _ _).trans (by rw [length_rim_attach_sub (by omega) (by omega), h8])
  have h2 : (u (4 * (n + 1)) == u (4 * (n + 1) + 1)) = !(u (4 * n) == u (4 * n + 1)) := by
    have e1 := hu.rim_attach (by omega)
    obtain ⟨x₀, x₁, l, hl⟩ : ∃ x₀ x₁ l, A.rim = x₀ :: x₁ :: l := by
      match hl : A.rim with
      | [] | [_] => simp [hl] at h8
      | x₀ :: x₁ :: l => exact ⟨x₀, x₁, l, rfl⟩
    have e2 : u (4 * n + 2) = !u (4 * n) := hu.opp n (by show n < A.size + 2; omega) 0 (by decide)
    have e3 : u (4 * n + 3) = !u (4 * n + 1) :=
      hu.opp n (by show n < A.size + 2; omega) 1 (by decide)
    have e4 : u (4 * (n + 1) + 2) = !u (4 * (n + 1)) :=
      hu.opp (n + 1) (by show n + 1 < A.size + 2; omega) 0 (by decide)
    simp only [Disc.rotate, Disc.attach, hl, List.range', List.rotate_cons_succ, List.rotate_zero,
      List.take_succ_cons, List.drop_succ_cons, List.drop_zero, List.take_zero, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, ← hn] at e1
    have e5 : u (4 * n + 2) = !u (4 * (n + 1) + 2) := (List.cons.inj e1).1
    have e6 : u (4 * n + 3) = !u (4 * (n + 1) + 1) := (List.cons.inj (List.cons.inj e1).2).1
    rw [e2, e4, Bool.not_not] at e5
    rw [e3] at e6
    rw [← e5, ← Bool.not_inj e6]
    cases u (4 * n) <;> cases u (4 * n + 1) <;> rfl
  have hneg : (((A.attach 1 b).rotate 1).attach 3 (!b)).negative u = A.negative u +
      if (u (4 * n) == u (4 * n + 1)) == b then 2 else 0 := by
    rw [negative_attach hA1]
    have : ((A.attach 1 b).rotate 1).negative u = (A.attach 1 b).negative u := rfl
    rw [this, negative_attach hA]
    have : ((A.attach 1 b).rotate 1).size = n + 1 := rfl
    rw [this, h2]
    cases b <;> cases u (4 * n) == u (4 * n + 1) <;> simp 
  have hlin : ∀ (a : R) (κ : List ℕ),
      claspVector x b (fun κ => a * v κ) κ = a * claspVector x b v κ := fun a κ => by
    simp only [claspVector, attachVector_mul]
    split_ifs <;> ring
  unfold HasRow
  refine h1.congr fun κ _ => ?_
  rw [hlin, hneg, show (((A.attach 1 b).rotate 1).attach 3 (!b)).size = n + 2 from rfl]
  have hx : ∀ k, ((x⁻¹ : Rˣ) : R) ^ k * (x : R) ^ k = 1 := fun k => by
    rw [← mul_pow, x.inv_mul, one_pow]
  split_ifs
  · linear_combination (-((-((x⁻¹ : Rˣ) : R)) ^ n * (x : R) ^ (3 * A.negative u) *
      claspVector x b v (turnBack 8 1 κ))) * hx 6
  · linear_combination (-((-((x⁻¹ : Rˣ) : R)) ^ n * (x : R) ^ (3 * A.negative u) *
      claspVector x b v (turnBack 8 1 κ))) * hx 2

end RefinedNotions.JonesUnknot.Disc
