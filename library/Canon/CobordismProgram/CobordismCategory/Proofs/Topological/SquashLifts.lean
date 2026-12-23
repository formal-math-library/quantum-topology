import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.LiftedStrings

/-!
# Moving lifts towards the cuts

The lift of a string of embedded bordisms moves, near each cut, towards the value at the cut, until
it is constant in time near the cuts.  A string that is a product near the cuts does not change.

## Main definitions

* `ComparisonTheorems.StringFamilies.toCuts ε a u`: the times moved towards the near cuts.
* `ComparisonTheorems.StringFamilies.IsProductNear ε x`: the string is a product near its cuts.
* `ComparisonTheorems.StringFamilies.squashString ε u x`: the string with the lift moved.

## Main results

* `ComparisonTheorems.StringFamilies.squashString_eq_self`
* `ComparisonTheorems.StringFamilies.isProductNear_squashString_one`
-/

open Set Filter CobordismProgram.Submanifolds CobordismProgram.Topological CobordismProgram.Stages
open CobordismProgram.CutsResolution FurtherTheorems.TangentialFibration
open TopCat hiding carrier
open scoped Topology unitInterval

noncomputable section

namespace ComparisonTheorems.StringFamilies

/-! ### Times -/

section Times

variable {p : ℕ} {a : Fin (p + 1) → ℝ} {ε u x c : ℝ}

/-- The way from the time `x` towards the time `c`, within distance `ε`, at the stage `u`. -/
def pull (ε c u x : ℝ) : ℝ :=
  u * max 0 (min 1 (2 - 2 * |x - c| / ε)) * (c - x)

/-- The time `x` moved towards a cut at distance less than `ε`, at the stage `u`. -/
def toCuts (ε : ℝ) (a : Fin (p + 1) → ℝ) (u x : ℝ) : ℝ :=
  x + (Finset.univ.sup' Finset.univ_nonempty fun i ↦ max 0 (pull ε (a i) u x)) +
    Finset.univ.inf' Finset.univ_nonempty fun i ↦ min 0 (pull ε (a i) u x)

/-- Different cuts are at distance at least `2 * ε` from each other. -/
def AreSeparated (ε : ℝ) (a : Fin (p + 1) → ℝ) : Prop :=
  ∀ i j, a i ≠ a j → 2 * ε ≤ |a i - a j|

/-- Far from a cut there is no way to it. -/
theorem pull_of_le_abs (hε : 0 < ε) (hx : ε ≤ |x - c|) : pull ε c u x = 0 := by
  have h₂ : 2 ≤ 2 * |x - c| / ε := (le_div_iff₀ hε).2 (by linarith)
  rw [pull, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, zero_mul]

/-- Near a cut the time moves by the way to this cut. -/
theorem toCuts_of_abs_lt (hε : 0 < ε) (ha : AreSeparated ε a) {i : Fin (p + 1)}
    (hx : |x - a i| < ε) : toCuts ε a u x = x + pull ε (a i) u x := by
  have h : ∀ j, pull ε (a j) u x = 0 ∨ pull ε (a j) u x = pull ε (a i) u x := fun j ↦ by
    by_cases hj : a j = a i
    · exact .inr (by rw [hj])
    · refine .inl (pull_of_le_abs hε ?_)
      have h₁ := ha j i hj
      have h₂ := abs_sub_le (a j) x (a i)
      rw [abs_sub_comm (a j) x] at h₂
      linarith
  have h₁ : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ max 0 (pull ε (a j) u x)) =
      max 0 (pull ε (a i) u x) := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
      (Finset.le_sup' (fun j ↦ max 0 (pull ε (a j) u x)) (Finset.mem_univ i))
    rcases h j with h | h <;> simp [h]
  have h₂ : (Finset.univ.inf' Finset.univ_nonempty fun j ↦ min 0 (pull ε (a j) u x)) =
      min 0 (pull ε (a i) u x) := by
    refine le_antisymm (Finset.inf'_le (fun j ↦ min 0 (pull ε (a j) u x)) (Finset.mem_univ i))
      (Finset.le_inf' _ _ fun j _ ↦ ?_)
    rcases h j with h | h <;> simp [h]
  rw [toCuts, h₁, h₂, add_assoc, max_add_min, zero_add]

/-- Far from all cuts the time does not move. -/
theorem toCuts_of_le_abs (hε : 0 < ε) (hx : ∀ i, ε ≤ |x - a i|) : toCuts ε a u x = x := by
  have h : ∀ i, pull ε (a i) u x = 0 := fun i ↦ pull_of_le_abs hε (hx i)
  simp [toCuts, h]

/-- Near a cut the time moves towards it. -/
theorem toCuts_mem_uIcc (hε : 0 < ε) (ha : AreSeparated ε a) (hu : u ∈ Icc (0 : ℝ) 1)
    {i : Fin (p + 1)} (hx : |x - a i| < ε) : toCuts ε a u x ∈ uIcc x (a i) := by
  rw [toCuts_of_abs_lt hε ha hx, pull]
  set b := max 0 (min 1 (2 - 2 * |x - a i| / ε))
  have hb₀ : 0 ≤ u * b := mul_nonneg hu.1 (le_max_left _ _)
  have hb₁ : u * b ≤ 1 := mul_le_one₀ hu.2 (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
  rcases le_total x (a i) with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith

/-- A moved time stays near the cut. -/
theorem abs_toCuts_sub_lt (hε : 0 < ε) (ha : AreSeparated ε a) (hu : u ∈ Icc (0 : ℝ) 1)
    {i : Fin (p + 1)} {δ : ℝ} (hδ : δ ≤ ε) (hx : |x - a i| < δ) : |toCuts ε a u x - a i| < δ := by
  have h := abs_sub_right_of_mem_uIcc (toCuts_mem_uIcc hε ha hu (hx.trans_le hδ))
  rw [abs_sub_comm] at h
  exact h.trans_lt (by rwa [abs_sub_comm])

/-- Times between the outer cuts stay there. -/
theorem toCuts_mem_Icc (hε : 0 < ε) (ha : AreSeparated ε a) (hm : Monotone a)
    (hu : u ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (a 0) (a (Fin.last p))) :
    toCuts ε a u x ∈ Icc (a 0) (a (Fin.last p)) := by
  by_cases h : ∃ i, |x - a i| < ε
  · obtain ⟨i, hi⟩ := h
    exact ordConnected_Icc.uIcc_subset hx ⟨hm (Fin.zero_le i), hm (Fin.le_last i)⟩
      (toCuts_mem_uIcc hε ha hu hi)
  · rwa [toCuts_of_le_abs hε fun i ↦ not_lt.1 fun hi ↦ h ⟨i, hi⟩]

/-- At the beginning the times do not move. -/
theorem toCuts_zero (ε x : ℝ) (a : Fin (p + 1) → ℝ) : toCuts ε a 0 x = x := by
  simp [toCuts, pull]

/-- In the end the times near a cut are at the cut. -/
theorem toCuts_one (hε : 0 < ε) (ha : AreSeparated ε a) {i : Fin (p + 1)}
    (hx : |x - a i| < ε / 2) : toCuts ε a 1 x = a i := by
  have h : 2 * |x - a i| / ε ≤ 1 := (div_le_one hε).2 (by linarith)
  rw [toCuts_of_abs_lt hε ha (hx.trans (half_lt_self hε)), pull, min_eq_left (by linarith),
    max_eq_right zero_le_one, one_mul, one_mul, add_sub_cancel]

/-- The moved time depends continuously on the cuts, the stage and the time. -/
theorem continuous_toCuts (ε : ℝ) :
    Continuous fun z : (Fin (p + 1) → ℝ) × ℝ × ℝ ↦ toCuts ε z.1 z.2.1 z.2.2 := by
  have h : ∀ i, Continuous fun z : (Fin (p + 1) → ℝ) × ℝ × ℝ ↦ pull ε (z.1 i) z.2.1 z.2.2 :=
    fun i ↦ by
      unfold pull
      fun_prop
  refine (continuous_snd.comp continuous_snd).add ?_ |>.add ?_
  · exact Continuous.finset_sup'_apply _ fun i _ ↦ continuous_const.max (h i)
  · exact Continuous.finset_inf'_apply _ fun i _ ↦ continuous_const.min (h i)

end Times

/-! ### Strings -/

variable {p : ℕ} {Z Z' : Type} {x : (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × Z)} {ε ε' u : ℝ}

/-- The graph is a product, between the outer times, within distance `ε` of each time. -/
def IsProductNear (ε : ℝ) (x : (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × Z)) : Prop :=
  ∀ i, ∀ z ∈ x.2, ∀ c : ℝ, |GMTW.time z.1 - x.1 i| < ε → |GMTW.time z.1 + c - x.1 i| < ε →
    GMTW.time z.1 + c ∈ Icc (x.1 0) (x.1 (Fin.last p)) → (z.1 + Finsupp.single 0 c, z.2) ∈ x.2

/-- A product near the times is one nearer to them. -/
theorem IsProductNear.anti (h : IsProductNear ε' x) (hε : ε ≤ ε') : IsProductNear ε x :=
  fun i z hz c h₁ h₂ ↦ h i z hz c (h₁.trans_le hε) (h₂.trans_le hε)

/-- The time of a point moved in time. -/
theorem time_add_single (z : ℕ →₀ ℝ) (c : ℝ) :
    GMTW.time (z + Finsupp.single 0 c) = GMTW.time z + c := by
  simp [GMTW.time]

/-- The string whose lift at a point is the one at the point moved towards a near cut. -/
def squashString (ε u : ℝ) (x : (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × Z)) :
    (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × Z) :=
  (x.1, {z | (∃ y, (z.1, y) ∈ x.2) ∧
    (z.1 + Finsupp.single 0 (toCuts ε x.1 u (GMTW.time z.1) - GMTW.time z.1), z.2) ∈ x.2})

/-- Moving lifts commutes with maps of the structures. -/
theorem squashString_mapGraph (ε u : ℝ) (x : (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × Z)) (g : Z → Z') :
    squashString ε u (x.1, mapGraph g x.2) = (x.1, mapGraph g (squashString ε u x).2) := by
  refine Prod.ext rfl (Set.ext fun z ↦ ⟨?_, ?_⟩)
  · rintro ⟨⟨_, ⟨w, hw, e⟩⟩, ⟨w', hw', e'⟩⟩
    obtain ⟨e₁, -⟩ := Prod.ext_iff.1 e
    obtain ⟨e₂, e₃⟩ := Prod.ext_iff.1 e'
    refine ⟨(z.1, w'.2), ⟨⟨w.2, ?_⟩, ?_⟩, Prod.ext rfl e₃⟩
    · exact (show w.1 = z.1 from e₁) ▸ hw
    · have hw'' : (w'.1, w'.2) ∈ x.2 := hw'
      rw [show w'.1 = _ from e₂] at hw''
      exact hw''
  · rintro ⟨w, ⟨⟨y, hy⟩, hw⟩, rfl⟩
    exact ⟨⟨g y, (w.1, y), hy, rfl⟩, ⟨_, hw, rfl⟩⟩

/-- At the beginning nothing moves. -/
theorem squashString_zero (ε : ℝ) (x : (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × Z)) :
    squashString ε 0 x = x :=
  Prod.ext rfl (Set.ext fun z ↦ by
    show (∃ y, (z.1, y) ∈ x.2) ∧ _ ∈ x.2 ↔ _
    rw [toCuts_zero, sub_self, Finsupp.single_zero, add_zero]
    exact and_iff_right_of_imp fun h ↦ ⟨_, h⟩)

variable (hε : 0 < ε) (ha : AreSeparated ε x.1) (hm : Monotone x.1) (hu : u ∈ Icc (0 : ℝ) 1)

include hε ha hm hu

/-- A string that is a product near the times does not change. -/
theorem squashString_eq_self (h : IsProductNear ε x)
    (hx : x.2 ⊆ {z | GMTW.time z.1 ∈ Icc (x.1 0) (x.1 (Fin.last p))}) :
    squashString ε u x = x := by
  refine Prod.ext rfl (Set.ext fun z ↦ ?_)
  set t := GMTW.time z.1 with ht
  by_cases hi : ∃ i, |t - x.1 i| < ε
  · obtain ⟨i, hi⟩ := hi
    have hi' := abs_toCuts_sub_lt hε ha hu le_rfl hi
    constructor
    · rintro ⟨⟨y, hy⟩, hz⟩
      have h₁ := h i _ hz (t - toCuts ε x.1 u t)
      rw [time_add_single, ← ht, add_sub_cancel, add_sub_cancel, add_assoc, ← Finsupp.single_add,
        sub_add_sub_cancel, sub_self, Finsupp.single_zero, add_zero] at h₁
      exact h₁ hi' hi (@hx (z.1, y) hy)
    · intro hz
      refine ⟨⟨_, hz⟩, h i z hz _ hi ?_ ?_⟩
      · rwa [← ht, add_sub_cancel]
      · rw [← ht, add_sub_cancel]
        exact toCuts_mem_Icc hε ha hm hu (hx hz)
  · have e : toCuts ε x.1 u t = t := toCuts_of_le_abs hε fun i ↦ not_lt.1 fun h ↦ hi ⟨i, h⟩
    show (∃ y, (z.1, y) ∈ x.2) ∧ (z.1 + Finsupp.single 0 (toCuts ε x.1 u t - t), z.2) ∈ x.2 ↔ _
    rw [e, sub_self, Finsupp.single_zero, add_zero]
    exact and_iff_right_of_imp fun h ↦ ⟨_, h⟩

/-- A string that is a product near the times stays so. -/
theorem IsProductNear.squashString (h : IsProductNear ε' x) (hle : ε' ≤ ε) :
    IsProductNear ε' (StringFamilies.squashString ε u x) := by
  rintro i z ⟨⟨y, hy⟩, hz⟩ c h₁ h₂ h₃
  refine ⟨⟨y, h i (z.1, y) hy c h₁ h₂ h₃⟩, ?_⟩
  set t := GMTW.time z.1 with ht
  have h₅ := h i _ hz (toCuts ε x.1 u (t + c) - toCuts ε x.1 u t)
  have e₁ : GMTW.time (z.1 + Finsupp.single 0 (toCuts ε x.1 u t - t)) = toCuts ε x.1 u t := by
    rw [time_add_single, ← ht, add_sub_cancel]
  simp only [e₁, add_sub_cancel] at h₅
  have h₆ := h₅ (abs_toCuts_sub_lt hε ha hu hle h₁) (abs_toCuts_sub_lt hε ha hu hle h₂)
    (toCuts_mem_Icc hε ha hm hu h₃)
  show (z.1 + Finsupp.single 0 c + Finsupp.single 0 (toCuts ε x.1 u
    (GMTW.time (z.1 + Finsupp.single 0 c)) - GMTW.time (z.1 + Finsupp.single 0 c)), z.2) ∈ x.2
  rw [time_add_single, ← ht]
  convert h₆ using 2
  rw [add_assoc, add_assoc, ← Finsupp.single_add, ← Finsupp.single_add]
  congr 2
  ring

omit hm hu in
/-- In the end a string of manifolds that are products near the times is so itself. -/
theorem isProductNear_squashString_one {g : Z → Z'} (h : IsProductNear ε (x.1, mapGraph g x.2)) :
    IsProductNear (ε / 2) (StringFamilies.squashString ε 1 x) := by
  rintro i z ⟨⟨y, hy⟩, hz⟩ c h₁ h₂ h₃
  have hσ : ∀ t, |t - x.1 i| < ε / 2 → toCuts ε x.1 1 t = x.1 i := fun t ht ↦ toCuts_one hε ha ht
  obtain ⟨w, hw, hw'⟩ := h i (z.1, g y) ⟨_, hy, rfl⟩ c (h₁.trans (half_lt_self hε))
    (h₂.trans (half_lt_self hε)) h₃
  refine ⟨⟨w.2, ?_⟩, ?_⟩
  · have e : w.1 = z.1 + Finsupp.single 0 c := congrArg Prod.fst hw'
    rwa [← e]
  · show (z.1 + Finsupp.single 0 c + Finsupp.single 0 (toCuts ε x.1 1
      (GMTW.time (z.1 + Finsupp.single 0 c)) - GMTW.time (z.1 + Finsupp.single 0 c)), z.2) ∈ x.2
    rw [time_add_single, hσ _ h₂]
    rw [hσ _ h₁] at hz
    convert hz using 2
    rw [add_assoc, ← Finsupp.single_add]
    congr 2
    ring

end ComparisonTheorems.StringFamilies
