import Canon.Cluster.Scattering.BrokenLine
import Canon.Lemmas.Cluster.Scattering.Generic
import Canon.Lemmas.Cluster.PathOrdered
import Mathlib.Data.Finsupp.Interval

/-!
# Broken lines by recursion on the last bend

Let `Q` be a point on no rational hyperplane. Then every bend of a broken line that ends at `Q`
is at a point that is generic on the hyperplane of its walls, so a broken line is determined by
its last bend and a broken line that ends there. The theta function at
`m₀ + p*(ν)` is the sum `Cluster.ScatteringDiagram.lineSum`, which is defined by this recursion
on `ν`.

## Main results

* `Cluster.ScatteringDiagram.quantumTheta_eq_lineSum`: the coefficient of `z ^ (m₀ + p*(ν))`.
* `Cluster.ScatteringDiagram.quantumTheta_eq_zero`: the other coefficients vanish.
-/

open Matrix Finset

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- A line may arrive at `y` with the exponent `e`: the point is generic on a covector that is
zero or does not pair to zero with `e`. -/
def IsArrivalPoint (y : ι → ℝ) (e : ι → ℤ) : Prop :=
  ∃ n : ι → ℤ, IsGenericOn n y ∧ (n = 0 ∨ n ⬝ᵥ e ≠ 0)

/-- A point on no rational hyperplane can be reached with every exponent. -/
theorem IsGenericOn.isArrivalPoint {y : ι → ℝ} (h : IsGenericOn 0 y) (e : ι → ℤ) :
    IsArrivalPoint y e :=
  ⟨0, h, Or.inl rfl⟩

/-- The points of the line through an arrival point are generic. -/
theorem IsArrivalPoint.exists_isGenericOn_add_smul {y : ι → ℝ} {e : ι → ℤ}
    (h : IsArrivalPoint y e) (s : ℝ) :
    ∃ n : ι → ℤ, IsGenericOn n (y + s • fun i => (e i : ℝ)) := by
  obtain ⟨n, hn, hna⟩ := h
  by_cases hc : ∃ c : ι → ℤ, c ≠ 0 ∧ intPairing c (y + s • fun i => (e i : ℝ)) = 0
  · obtain ⟨c, hc0, hc⟩ := hc
    exact ⟨c, hn.add_smul hna hc0 hc⟩
  · push Not at hc
    exact ⟨0, isGenericOn_zero hc⟩

/-- A point of the line through an arrival point on the hyperplane of a non-zero covector can be
reached with an exponent that does not pair to zero with it. -/
theorem IsArrivalPoint.add_smul {y : ι → ℝ} {e e' c : ι → ℤ} (h : IsArrivalPoint y e) {s : ℝ}
    (hc : intPairing c (y + s • fun i => (e i : ℝ)) = 0) (he' : c ⬝ᵥ e' ≠ 0) :
    IsArrivalPoint (y + s • fun i => (e i : ℝ)) e' := by
  obtain ⟨n, hn⟩ := h.exists_isGenericOn_add_smul s
  exact ⟨c, hn.of_intPairing_eq_zero (fun h0 => he' (by rw [h0, zero_dotProduct])) hc,
    Or.inr he'⟩

variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-! ### Lists of bends -/

/-- The exponent carried after the last bend of a list of bends. -/
def lastExponent (m₀ : ι → ℤ) (l : List (ℝ × k × (ι → ℤ))) : ι → ℤ :=
  (l.getLast?.map fun b => b.2.2).getD m₀

/-- The coefficient carried after the last bend of a list of bends. -/
def lastCoeff (l : List (ℝ × k × (ι → ℤ))) : k :=
  (l.getLast?.map fun b => b.2.1).getD 1

/-- The bends of a list, seen from a later end time: the times are moved by `d`. -/
def shiftBends (d : ℝ) (l : List (ℝ × k × (ι → ℤ))) : List (ℝ × k × (ι → ℤ)) :=
  l.map fun b => (b.1 + d, b.2)

omit [Fintype ι] [CommRing k] in
/-- Moving the times twice moves them by the sum. -/
theorem shiftBends_shiftBends (d d' : ℝ) (l : List (ℝ × k × (ι → ℤ))) :
    shiftBends d (shiftBends d' l) = shiftBends (d' + d) l := by
  simp [shiftBends, List.map_map, Function.comp_def, add_assoc]

omit [Fintype ι] [CommRing k] in
/-- Moving the times by zero changes nothing. -/
theorem shiftBends_zero (l : List (ℝ × k × (ι → ℤ))) : shiftBends 0 l = l := by
  simp [shiftBends]

omit [Fintype ι] [CommRing k] in
/-- Moving the times does not change the last exponent. -/
theorem lastExponent_shiftBends (m₀ : ι → ℤ) (d : ℝ) (l : List (ℝ × k × (ι → ℤ))) :
    lastExponent m₀ (shiftBends d l) = lastExponent m₀ l := by
  simp [lastExponent, shiftBends, List.getLast?_map, Option.map_map, Function.comp_def]

omit [Fintype ι] in
/-- Moving the times does not change the last coefficient. -/
theorem lastCoeff_shiftBends (d : ℝ) (l : List (ℝ × k × (ι → ℤ))) :
    lastCoeff (shiftBends d l) = lastCoeff l := by
  simp [lastCoeff, shiftBends, List.getLast?_map, Option.map_map, Function.comp_def]

omit [Fintype ι] [CommRing k] in
/-- Before the last bend, the path of a list of bends is the path to the last bend. -/
theorem brokenPath_append_singleton (b : ℝ × k × (ι → ℤ)) :
    ∀ (l : List (ℝ × k × (ι → ℤ))) (m₀ : ι → ℤ) (y : ι → ℝ) (t : ℝ),
      (∀ a ∈ l, a.1 ≤ b.1) → t ≤ b.1 →
      brokenPath m₀ ((l ++ [b]).map fun a => (a.1, a.2.2)) y t =
        brokenPath m₀ ((shiftBends (-b.1) l).map fun a => (a.1, a.2.2))
          (y + (-b.1) • fun i => (b.2.2 i : ℝ)) (t + -b.1) := by
  intro l
  induction l with
  | nil =>
    intro m₀ y t _ ht
    funext i
    simp [brokenPath, shiftBends, if_pos ht]
    ring
  | cons a l ih =>
    intro m₀ y t hl ht
    have ha := hl a List.mem_cons_self
    have hl' : ∀ c ∈ l, c.1 ≤ b.1 := fun c hc => hl c (List.mem_cons_of_mem a hc)
    simp only [shiftBends, List.map_cons, List.cons_append, brokenPath, add_le_add_iff_right]
    split_ifs with h
    · rw [show a.1 + -b.1 - (t + -b.1) = a.1 - t by ring]
      exact congrArg (· + _) (ih a.2.2 y a.1 hl' ha)
    · exact ih a.2.2 y t hl' ht

omit [Fintype ι] [CommRing k] in
/-- After the last bend, the path of a list of bends is straight. -/
theorem brokenPath_eq_of_forall_lt (m₀ : ι → ℤ) (l : List (ℝ × k × (ι → ℤ))) (y : ι → ℝ)
    (t : ℝ) (h : ∀ b ∈ l, b.1 < t) :
    brokenPath m₀ (l.map fun a => (a.1, a.2.2)) y t =
      y - t • fun i => (lastExponent m₀ l i : ℝ) := by
  induction l generalizing m₀ with
  | nil => rfl
  | cons b l ih =>
    have hb : ¬ t ≤ b.1 := not_le.2 (h b List.mem_cons_self)
    simp only [List.map_cons, brokenPath, if_neg hb]
    rw [ih b.2.2 fun c hc => h c (List.mem_cons_of_mem _ hc)]
    cases l with
    | nil => rfl
    | cons c l =>
      obtain ⟨d, hd⟩ : ∃ d, (c :: l).getLast? = some d :=
        ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil c l)⟩
      simp [lastExponent, List.getLast?_cons_cons, hd]

section Lines

variable [DecidableEq ι] (𝔇 : ScatteringDiagram B k) (q : kˣ) (m₀ : ι → ℤ)

/-- The rule that two consecutive entries of a list of bends obey, for the path with the bends
`L` that ends at `y`. -/
def BendRel (L : List (ℝ × k × (ι → ℤ))) (y : ι → ℝ) (a b : ℝ × k × (ι → ℤ)) : Prop :=
  b.2.2 ≠ a.2.2 ∧
    𝔇.IsBend q (brokenPath m₀ (L.map fun c => (c.1, c.2.2)) y b.1) a.2.1 a.2.2 b.2.1 b.2.2

/-- A list of bends of a line for the exponent `m₀` that arrives at `y` at the time `0`. -/
def IsLineTo (y : ι → ℝ) (l : List (ℝ × k × (ι → ℤ))) : Prop :=
  l.Pairwise (fun a b => a.1 < b.1) ∧ (∀ b ∈ l, b.1 < 0) ∧
    List.IsChain (BendRel 𝔇 q m₀ l y) ((0, 1, m₀) :: l)

variable {𝔇 q m₀}

/-- A chain is moved to a chain by a map that respects the relations on it. -/
theorem isChain_cons_map_iff {α : Type*} {R R' : α → α → Prop} (f : α → α) :
    ∀ (L : List α) (a a' : α),
      (∀ c ∈ L, (R a c ↔ R' a' (f c)) ∧ ∀ d ∈ L, (R d c ↔ R' (f d) (f c))) →
      (List.IsChain R (a :: L) ↔ List.IsChain R' (a' :: L.map f)) := by
  intro L
  induction L with
  | nil => simp
  | cons c L ih =>
    intro a a' h
    rw [List.map_cons, List.isChain_cons_cons, List.isChain_cons_cons,
      (h c List.mem_cons_self).1,
      ih c (f c) fun d hd => ⟨(h d (List.mem_cons_of_mem c hd)).2 c List.mem_cons_self,
        fun e he => (h d (List.mem_cons_of_mem c hd)).2 e (List.mem_cons_of_mem c he)⟩]

omit [DecidableEq ι] in
/-- The straight line is a line. -/
theorem isLineTo_nil (y : ι → ℝ) : IsLineTo 𝔇 q m₀ y [] :=
  ⟨List.Pairwise.nil, by simp, List.isChain_singleton _⟩

omit [DecidableEq ι] in
/-- A line with a last bend `b` is a line to the bend point and a bend there. -/
theorem isLineTo_append_singleton {y : ι → ℝ} {l : List (ℝ × k × (ι → ℤ))}
    {b : ℝ × k × (ι → ℤ)} :
    IsLineTo 𝔇 q m₀ y (l ++ [b]) ↔ b.1 < 0 ∧
      IsLineTo 𝔇 q m₀ (y + (-b.1) • fun i => (b.2.2 i : ℝ)) (shiftBends (-b.1) l) ∧
      b.2.2 ≠ lastExponent m₀ l ∧
      𝔇.IsBend q (y + (-b.1) • fun i => (b.2.2 i : ℝ)) (lastCoeff l) (lastExponent m₀ l)
        b.2.1 b.2.2 := by
  set x := y + (-b.1) • fun i => (b.2.2 i : ℝ) with hx
  have hpair : (l ++ [b]).Pairwise (fun a b => a.1 < b.1) ↔
      l.Pairwise (fun a b => a.1 < b.1) ∧ ∀ a ∈ l, a.1 < b.1 := by
    simp [List.pairwise_append]
  have hpair' : (shiftBends (-b.1) l).Pairwise (fun a b => a.1 < b.1) ↔
      l.Pairwise (fun a b => a.1 < b.1) := by
    simp [shiftBends, List.pairwise_map]
  have hlast : ((0 : ℝ), (1 : k), m₀) :: (l ++ [b]) = ((0, 1, m₀) :: l) ++ [b] := rfl
  have hgl : ∀ a, ((0 : ℝ), (1 : k), m₀) :: l ≠ [] ∧
      (((0 : ℝ), (1 : k), m₀) :: l).getLast? = some a →
        a.2.1 = lastCoeff l ∧ a.2.2 = lastExponent m₀ l := by
    rintro a ⟨-, ha⟩
    cases l with
    | nil => simp at ha; subst ha; simp [lastCoeff, lastExponent]
    | cons c l =>
      rw [List.getLast?_cons_cons] at ha
      simp [lastCoeff, lastExponent, ha]
  -- the path of the long list at the times of its bends
  have hpath : (∀ a ∈ l, a.1 < b.1) → ∀ t ≤ b.1,
      brokenPath m₀ ((l ++ [b]).map fun a => (a.1, a.2.2)) y t =
        brokenPath m₀ ((shiftBends (-b.1) l).map fun a => (a.1, a.2.2)) x (t + -b.1) :=
    fun hlt t ht => brokenPath_append_singleton b l m₀ y t (fun a ha => (hlt a ha).le) ht
  have hb : (∀ a ∈ l, a.1 < b.1) →
      brokenPath m₀ ((l ++ [b]).map fun a => (a.1, a.2.2)) y b.1 = x := fun hlt => by
    rw [hpath hlt b.1 le_rfl, brokenPath_eq_of_forall_lt]
    · funext i; simp
    · intro a ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      simpa using hlt c hc
  have hchain : (∀ a ∈ l, a.1 < b.1) →
      (List.IsChain (BendRel 𝔇 q m₀ (l ++ [b]) y) ((0, 1, m₀) :: l) ↔
        List.IsChain (BendRel 𝔇 q m₀ (shiftBends (-b.1) l) x)
          ((0, 1, m₀) :: shiftBends (-b.1) l)) := fun hlt => by
    refine isChain_cons_map_iff (fun a => (a.1 + -b.1, a.2)) l _ _ fun c hc => ?_
    have he := hpath hlt c.1 (hlt c hc).le
    refine ⟨?_, fun d _ => ?_⟩ <;> simp only [BendRel, shiftBends] at he ⊢ <;> rw [he]
  constructor
  · rintro ⟨hp, hneg, hch⟩
    obtain ⟨hpl, hlt⟩ := hpair.1 hp
    rw [hlast, List.isChain_append] at hch
    obtain ⟨hch1, -, hrel⟩ := hch
    obtain ⟨a, ha⟩ : ∃ a, (((0 : ℝ), (1 : k), m₀) :: l).getLast? = some a :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
    obtain ⟨h1, h2⟩ := hgl a ⟨List.cons_ne_nil _ _, ha⟩
    have hr := hrel a ha b (by simp)
    rw [BendRel, hb hlt, h1, h2] at hr
    refine ⟨hneg b (by simp), ⟨hpair'.2 hpl, ?_, (hchain hlt).1 hch1⟩, hr⟩
    intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    have := hlt c hc
    simp only
    linarith
  · rintro ⟨hb0, ⟨hp, hneg, hch⟩, hr⟩
    have hlt : ∀ a ∈ l, a.1 < b.1 := fun a ha => by
      have := hneg _ (List.mem_map.2 ⟨a, ha, rfl⟩)
      simp only at this
      linarith
    refine ⟨hpair.2 ⟨hpair'.1 hp, hlt⟩, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact (hlt a ha).trans hb0
      · simp at ha; subst ha; exact hb0
    · rw [hlast, List.isChain_append]
      refine ⟨(hchain hlt).2 hch, List.isChain_singleton _, fun a ha c hc => ?_⟩
      obtain ⟨h1, h2⟩ := hgl a ⟨List.cons_ne_nil _ _, ha⟩
      simp at hc
      subst hc
      rw [BendRel, hb hlt, h1, h2]
      exact hr

omit [DecidableEq ι] in
/-- At a non-trivial bend there is a wall through the bend point. -/
theorem ScatteringDiagram.exists_wall_of_bendCoeff_ne_zero {x : ι → ℝ} {n : ex →₀ ℕ}
    {m : ι → ℤ} {j : ℕ} (hj : 0 < j) (h : 𝔇.bendCoeff q x n m j ≠ 0) :
    ∃ W ∈ 𝔇.walls, x ∈ W.support := by
  by_contra hc
  push Not at hc
  refine h ?_
  have hone : (∏ᶠ (W : Wall B k) (_ : W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.NontrivialAt (j * n.degree)),
      wallFactor q W.series (wallHeight n m)) = 1 :=
    finprod_eq_one_of_forall_eq_one fun W => by
      classical
      rw [finprod_eq_if, if_neg fun hW => hc W hW.1 hW.2.1]
  rw [ScatteringDiagram.bendCoeff, hone, PowerSeries.coeff_one, if_neg hj.ne', mul_zero]

omit [DecidableEq ι] in
/-- The exponents that a line carries differ from `m₀` by exponents of degrees. -/
theorem IsLineTo.exists_lastExponent_eq {l : List (ℝ × k × (ι → ℤ))} :
    ∀ {y : ι → ℝ}, IsLineTo 𝔇 q m₀ y l → ∃ ν, lastExponent m₀ l = m₀ + wallExponent B ν := by
  induction h : l.length generalizing l with
  | zero =>
    intro y _
    obtain rfl := List.length_eq_zero_iff.1 h
    exact ⟨0, by simp [lastExponent, wallExponent_zero]⟩
  | succ N ih =>
    intro y hy
    obtain rfl | ⟨l', b, rfl⟩ := List.eq_nil_or_concat' l
    · simp at h
    obtain ⟨-, hl, -, n, -, j, -, he, -⟩ := isLineTo_append_singleton.1 hy
    obtain ⟨ν, hν⟩ := ih (l := shiftBends (-b.1) l')
      (by simp [shiftBends]; simpa using h) hl
    refine ⟨ν + j • n, ?_⟩
    rw [lastExponent_shiftBends] at hν
    simp [lastExponent, wallExponent_add, wallExponent_nsmul] at he hν ⊢
    rw [he, hν, add_assoc]

omit [DecidableEq ι] in
/-- The point of a bend of a line is on the hyperplane of its walls, behind the arrival point. -/
theorem bend_point_spec {y : ι → ℝ} {e : ι → ℤ} (hy : IsArrivalPoint y e) {s : ℝ} {n : ex →₀ ℕ}
    (hn : n ≠ 0) (hx : intPairing (wallNormal n) (y + s • fun i => (e i : ℝ)) = 0) :
    wallHeight n e ≠ 0 ∧ s = -intPairing (wallNormal n) y / (wallHeight n e : ℝ) := by
  obtain ⟨a, ha, hna⟩ := hy
  have hne : wallHeight n e ≠ 0 := fun h0 =>
    ha.dotProduct_ne_zero hna (wallNormal_ne_zero hn) hx ((dotProduct_comm _ _).trans h0)
  refine ⟨hne, ?_⟩
  rw [intPairing_add_right, intPairing_smul_right, intPairing_intCast, dotProduct_comm] at hx
  have : (wallHeight n e : ℝ) ≠ 0 := by exact_mod_cast hne
  rw [eq_div_iff this, wallHeight]
  linarith

omit [DecidableEq ι] in
/-- The points of a line that arrives at an arrival point are generic. -/
theorem IsLineTo.exists_isGenericOn {l : List (ℝ × k × (ι → ℤ))} :
    ∀ {y : ι → ℝ}, IsLineTo 𝔇 q m₀ y l → IsArrivalPoint y (lastExponent m₀ l) → ∀ t ≤ 0,
      ∃ n : ι → ℤ, IsGenericOn n (brokenPath m₀ (l.map fun a => (a.1, a.2.2)) y t) := by
  induction h : l.length generalizing l with
  | zero =>
    intro y _ hy t _
    obtain rfl := List.length_eq_zero_iff.1 h
    rw [brokenPath_eq_of_forall_lt _ _ _ _ (by simp), sub_eq_add_neg, ← neg_smul]
    exact hy.exists_isGenericOn_add_smul _
  | succ N ih =>
    intro y hl hy t ht
    by_cases hall : ∀ a ∈ l, a.1 < t
    · rw [brokenPath_eq_of_forall_lt _ _ _ _ hall, sub_eq_add_neg, ← neg_smul]
      exact hy.exists_isGenericOn_add_smul _
    obtain rfl | ⟨l', b, rfl⟩ := List.eq_nil_or_concat' l
    · simp at h
    have hlt : ∀ a ∈ l', a.1 < b.1 := fun a ha =>
      (List.pairwise_append.1 hl.1).2.2 a ha b (by simp)
    have htb : t ≤ b.1 := by
      by_contra hc
      refine hall fun a ha => ?_
      rcases List.mem_append.1 ha with ha | ha
      · exact (hlt a ha).trans (not_le.1 hc)
      · simp at ha; subst ha; exact not_le.1 hc
    have hlast : lastExponent m₀ (l' ++ [b]) = b.2.2 := by simp [lastExponent]
    obtain ⟨-, hl', -, n, hn, j, hj, he, hc, hc0⟩ := isLineTo_append_singleton.1 hl
    rw [hlast] at hy
    rw [brokenPath_append_singleton b l' m₀ y t (fun a ha => (hlt a ha).le) htb]
    obtain ⟨W, hW, hWx⟩ := 𝔇.exists_wall_of_bendCoeff_ne_zero hj
      (right_ne_zero_of_mul (hc ▸ hc0))
    have hnW := hn W hW hWx
    have hx0 : intPairing (wallNormal n) (y + (-b.1) • fun i => (b.2.2 i : ℝ)) = 0 := by
      rw [← hnW]
      exact W.intPairing_eq_zero hWx
    obtain ⟨hne, -⟩ := bend_point_spec hy (hnW ▸ W.normal_ne_zero') hx0
    refine ih (l := shiftBends (-b.1) l') (by simp [shiftBends]; simpa using h) hl'
      (hy.add_smul hx0 ?_) _ (by linarith)
    rw [lastExponent_shiftBends, dotProduct_comm]
    have := wallHeight_add_nsmul W.skew n (lastExponent m₀ l') j
    rw [wallExponent_nsmul, ← he] at this
    rw [← wallHeight, ← this]
    exact hne

end Lines

/-! ### The recursion -/

/-- The pairs of a primitive degree `n` and a positive integer `j` with `j • n ≤ ν`. -/
noncomputable def bendDegrees [DecidableEq ι] (ν : ex →₀ ℕ) : Finset ((ex →₀ ℕ) × ℕ) :=
  ((Finset.Iic ν) ×ˢ Finset.Icc 1 ν.degree).filter fun p =>
    Finset.univ.gcd p.1 = 1 ∧ p.2 • p.1 ≤ ν

omit [Fintype ι] in
/-- A primitive degree is not zero. -/
theorem degree_pos_of_gcd_eq_one {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) : 0 < n.degree := by
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [(Finsupp.degree_eq_zero_iff _).1 h] at hn
  have h0 : Finset.univ.gcd ((0 : ex →₀ ℕ) : ex → ℕ) = 0 :=
    Finset.gcd_eq_zero_iff.2 fun _ _ => rfl
  exact zero_ne_one (h0.symm.trans hn)

variable [DecidableEq ι]

omit [Fintype ι] in
/-- Membership in `bendDegrees`. -/
theorem mem_bendDegrees {ν : ex →₀ ℕ} {p : (ex →₀ ℕ) × ℕ} :
    p ∈ bendDegrees ν ↔ 0 < p.2 ∧ Finset.univ.gcd p.1 = 1 ∧ p.2 • p.1 ≤ ν := by
  simp only [bendDegrees, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_Icc]
  refine ⟨fun h => ⟨h.1.2.1, h.2⟩, fun ⟨hj, hn, hle⟩ => ⟨⟨?_, hj, ?_⟩, hn, hle⟩⟩
  · refine le_trans (Finsupp.le_def.2 fun i => ?_) hle
    simpa using Nat.le_mul_of_pos_left (p.1 i) hj
  · have := Finsupp.degree_mono hle
    rw [map_nsmul, smul_eq_mul] at this
    exact (Nat.le_mul_of_pos_right _ (degree_pos_of_gcd_eq_one hn)).trans this

omit [Fintype ι] in
/-- Taking away a bend lowers the degree. -/
theorem degree_sub_lt_of_mem_bendDegrees {ν : ex →₀ ℕ} {p : (ex →₀ ℕ) × ℕ}
    (hp : p ∈ bendDegrees ν) : (ν - p.2 • p.1).degree < ν.degree := by
  obtain ⟨hj, hn, hle⟩ := mem_bendDegrees.1 hp
  have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add, map_nsmul, smul_eq_mul] at h
  have := Nat.mul_pos hj (degree_pos_of_gcd_eq_one hn)
  omega

namespace ScatteringDiagram

/-- The point at which the line that arrives at `y` with the exponent `r` meets the hyperplane
of `n`. -/
noncomputable def bendPoint (y : ι → ℝ) (r : ι → ℤ) (n : ex →₀ ℕ) : ι → ℝ :=
  y + (-intPairing (wallNormal n) y / (wallHeight n r : ℝ)) • fun i => (r i : ℝ)

open Classical in
/-- The sum of the final coefficients of the lines for `m₀` that arrive at `y` with the exponent
`m₀ + p*(ν)`, by recursion on the last bend. -/
noncomputable def lineSum (𝔇 : ScatteringDiagram B k) (q : kˣ) (m₀ : ι → ℤ) (y : ι → ℝ)
    (ν : ex →₀ ℕ) : k :=
  (if ν = 0 then 1 else 0) + ∑ p ∈ (bendDegrees ν).attach,
    if wallHeight p.1.1 (m₀ + wallExponent B ν) ≠ 0 ∧
        0 < -intPairing (wallNormal p.1.1) y / (wallHeight p.1.1 (m₀ + wallExponent B ν) : ℝ)
    then
      lineSum 𝔇 q m₀ (bendPoint y (m₀ + wallExponent B ν) p.1.1) (ν - p.1.2 • p.1.1) *
        𝔇.bendCoeff q (bendPoint y (m₀ + wallExponent B ν) p.1.1) p.1.1
          (m₀ + wallExponent B (ν - p.1.2 • p.1.1)) p.1.2
    else 0
termination_by ν.degree
decreasing_by exact degree_sub_lt_of_mem_bendDegrees p.2

variable {𝔇 : ScatteringDiagram B k} {q : kˣ} {m₀ : ι → ℤ}

open Classical in
/-- The lines to an arrival point with a given final exponent are finitely many, and their final
coefficients add up to `lineSum`. -/
theorem exists_lines (hinj : Function.Injective (wallExponent B)) :
    ∀ (ν : ex →₀ ℕ) (y : ι → ℝ), IsArrivalPoint y (m₀ + wallExponent B ν) →
      ∃ S : Finset (List (ℝ × k × (ι → ℤ))),
        (∀ l, l ∈ S ↔ IsLineTo 𝔇 q m₀ y l ∧ lastExponent m₀ l = m₀ + wallExponent B ν) ∧
        ∑ l ∈ S, lastCoeff l = 𝔇.lineSum q m₀ y ν := by
  intro ν
  induction hN : ν.degree using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
    subst hN
    intro y hy
    set r := m₀ + wallExponent B ν with hr
    let s : (ex →₀ ℕ) → ℝ := fun n => -intPairing (wallNormal n) y / (wallHeight n r : ℝ)
    let C := (bendDegrees ν).filter fun p => wallHeight p.1 r ≠ 0 ∧ 0 < s p.1
    have hexp : ∀ p ∈ C, m₀ + wallExponent B (ν - p.2 • p.1) + p.2 • wallExponent B p.1 = r := by
      intro p hp
      rw [add_assoc, ← wallExponent_nsmul, ← wallExponent_add,
        tsub_add_cancel_of_le (mem_bendDegrees.1 (Finset.mem_filter.1 hp).1).2.2]
    have harr : ∀ p ∈ C, intPairing (wallNormal p.1) (bendPoint y r p.1) = 0 := by
      intro p hp
      have hne : (wallHeight p.1 r : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.1 hp).2.1
      rw [bendPoint, intPairing_add_right, intPairing_smul_right, intPairing_intCast,
        dotProduct_comm, ← wallHeight, div_mul_cancel₀ _ hne]
      ring
    have harr' : ∀ (W : Wall B k), ∀ p ∈ C,
        IsArrivalPoint (bendPoint y r p.1) (m₀ + wallExponent B (ν - p.2 • p.1)) := by
      intro W p hp
      refine hy.add_smul (harr p hp) ?_
      rw [dotProduct_comm, ← wallHeight,
        ← wallHeight_add_nsmul W.skew p.1 _ p.2, wallExponent_nsmul, hexp p hp]
      exact (Finset.mem_filter.1 hp).2.1
    have hS : ∀ p : (ex →₀ ℕ) × ℕ, ∃ S : Finset (List (ℝ × k × (ι → ℤ))),
        ∀ hp : p ∈ C, (∃ W, W ∈ 𝔇.walls) →
        (∀ l, l ∈ S ↔ IsLineTo 𝔇 q m₀ (bendPoint y r p.1) l ∧
          lastExponent m₀ l = m₀ + wallExponent B (ν - p.2 • p.1)) ∧
        ∑ l ∈ S, lastCoeff l = 𝔇.lineSum q m₀ (bendPoint y r p.1) (ν - p.2 • p.1) := by
      intro p
      by_cases hp : p ∈ C ∧ ∃ W, W ∈ 𝔇.walls
      · obtain ⟨hp, W, -⟩ := hp
        obtain ⟨S, hS⟩ := ih _ (degree_sub_lt_of_mem_bendDegrees (Finset.mem_filter.1 hp).1) _ rfl
          _ (harr' W p hp)
        exact ⟨S, fun _ _ => hS⟩
      · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
    choose S hS using hS
    let F : (Σ _ : (ex →₀ ℕ) × ℕ, List (ℝ × k × (ι → ℤ))) → List (ℝ × k × (ι → ℤ)) := fun z =>
      shiftBends (-s z.1.1) z.2 ++ [(-s z.1.1, lastCoeff z.2 *
        𝔇.bendCoeff q (bendPoint y r z.1.1) z.1.1 (m₀ + wallExponent B (ν - z.1.2 • z.1.1))
          z.1.2, r)]
    let T := (C.sigma S).filter fun z => (∃ W, W ∈ 𝔇.walls) ∧ lastCoeff z.2 *
      𝔇.bendCoeff q (bendPoint y r z.1.1) z.1.1 (m₀ + wallExponent B (ν - z.1.2 • z.1.1))
        z.1.2 ≠ 0
    have hlastF : ∀ z, lastExponent m₀ (F z) = r := fun z => by simp [F, lastExponent]
    have hcoeffF : ∀ z, lastCoeff (F z) = lastCoeff z.2 *
        𝔇.bendCoeff q (bendPoint y r z.1.1) z.1.1 (m₀ + wallExponent B (ν - z.1.2 • z.1.1))
          z.1.2 := fun z => by simp [F, lastCoeff]
    have hmemT : ∀ z ∈ T, IsLineTo 𝔇 q m₀ y (F z) := by
      rintro ⟨p, l⟩ hz
      obtain ⟨hsig, hw, hne⟩ := Finset.mem_filter.1 hz
      obtain ⟨hp, hl⟩ := Finset.mem_sigma.1 hsig
      obtain ⟨hline, hlast⟩ := ((hS p hp hw).1 l).1 hl
      obtain ⟨hdeg, hrne, hs⟩ := Finset.mem_filter.1 hp
      obtain ⟨hj, hn, hle⟩ := mem_bendDegrees.1 hdeg
      have hpt : y + (- -s p.1) • (fun i => (r i : ℝ)) = bendPoint y r p.1 := by
        rw [neg_neg]; rfl
      simp only [F]
      rw [isLineTo_append_singleton]
      simp only
      rw [hpt, shiftBends_shiftBends, add_neg_cancel, shiftBends_zero, lastExponent_shiftBends,
        lastCoeff_shiftBends, hlast]
      refine ⟨by linarith, hline, fun h => ?_, p.1, ?_, p.2, hj, (hexp p hp).symm, rfl, hne⟩
      · have h1 := hinj (add_left_cancel ((hr ▸ h) : m₀ + wallExponent B ν =
          m₀ + wallExponent B (ν - p.2 • p.1)))
        have := degree_sub_lt_of_mem_bendDegrees hdeg
        rw [← h1] at this
        exact lt_irrefl _ this
      · intro W _ hWx
        obtain ⟨a, ha⟩ := hy.exists_isGenericOn_add_smul (s p.1)
        have hn0 : p.1 ≠ 0 := fun h =>
          (degree_pos_of_gcd_eq_one hn).ne' (by rw [h, map_zero])
        exact (ha.of_intPairing_eq_zero (wallNormal_ne_zero hn0) (harr p hp)).normal_eq hn
          W.normal_primitive (W.intPairing_eq_zero hWx)
    have hinjF : Set.InjOn F (T : Set _) := by
      rintro ⟨p, l⟩ hz ⟨p', l'⟩ hz' heq
      obtain ⟨hsig, hw, -⟩ := Finset.mem_filter.1 hz
      obtain ⟨hsig', -, -⟩ := Finset.mem_filter.1 hz'
      obtain ⟨hp, hl⟩ := Finset.mem_sigma.1 hsig
      obtain ⟨hp', hl'⟩ := Finset.mem_sigma.1 hsig'
      simp only [F] at heq
      obtain ⟨h1, h2⟩ := List.append_inj' heq rfl
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h2
      rw [← h2.1] at h1
      have hll : l = l' := by
        have := congrArg (shiftBends (s p.1)) h1
        simpa [shiftBends_shiftBends, shiftBends_zero] using this
      subst hll
      obtain ⟨hdeg, -, -⟩ := Finset.mem_filter.1 hp
      obtain ⟨hdeg', -, -⟩ := Finset.mem_filter.1 hp'
      obtain ⟨hj, hn, hle⟩ := mem_bendDegrees.1 hdeg
      obtain ⟨hj', hn', hle'⟩ := mem_bendDegrees.1 hdeg'
      have hν := hinj (add_left_cancel
        ((((hS p hp hw).1 l).1 hl).2.symm.trans (((hS p' hp' hw).1 l).1 hl').2))
      have hjn : p.2 • p.1 = p'.2 • p'.1 := by
        have e1 := congrArg (ν - ·) hν
        simpa [tsub_tsub_cancel_of_le hle, tsub_tsub_cancel_of_le hle'] using e1
      have hj2 : p.2 = p'.2 := by
        have := congrArg (fun n : ex →₀ ℕ => (Finset.univ : Finset ex).gcd n) hjn
        simp only [Finsupp.coe_smul, Pi.smul_def, smul_eq_mul, Finset.gcd_mul_left] at this
        rw [show (Finset.univ.gcd fun i => p.1 i) = 1 from hn,
          show (Finset.univ.gcd fun i => p'.1 i) = 1 from hn'] at this
        simpa using this
      have hn2 : p.1 = p'.1 := by
        refine Finsupp.ext fun i => ?_
        have := DFunLike.congr_fun hjn i
        rw [hj2] at this
        exact Nat.eq_of_mul_eq_mul_left hj' (by simpa using this)
      obtain rfl : p = p' := Prod.ext hn2 hj2
      rfl
    have hchar : ∀ l, IsLineTo 𝔇 q m₀ y l → lastExponent m₀ l = r → l = [] ∨ l ∈ T.image F := by
      intro l hl hlast
      obtain rfl | ⟨l', b, rfl⟩ := List.eq_nil_or_concat' l
      · exact Or.inl rfl
      right
      have hb : b.2.2 = r := by simpa [lastExponent] using hlast
      obtain ⟨hb0, hline, -, n, hn, j, hj, he, hc, hc0⟩ := isLineTo_append_singleton.1 hl
      rw [hb] at hline hn he hc
      obtain ⟨W, hW, hWx⟩ := 𝔇.exists_wall_of_bendCoeff_ne_zero hj
        (right_ne_zero_of_mul (hc ▸ hc0))
      have hnW := hn W hW hWx
      have hprim : Finset.univ.gcd n = 1 := hnW ▸ W.normal_primitive
      have hx0 : intPairing (wallNormal n) (y + (-b.1) • fun i => (r i : ℝ)) = 0 :=
        hnW ▸ W.intPairing_eq_zero hWx
      obtain ⟨hne, hsn⟩ := bend_point_spec hy (hnW ▸ W.normal_ne_zero') hx0
      have hsn' : s n = -b.1 := hsn.symm
      have hpt : bendPoint y r n = y + (-b.1) • fun i => (r i : ℝ) := by
        rw [bendPoint, ← hsn]
      obtain ⟨ν₀, hν₀⟩ := hline.exists_lastExponent_eq
      rw [lastExponent_shiftBends] at hν₀
      rw [hν₀, add_assoc, ← wallExponent_nsmul, ← wallExponent_add] at he
      have hν : ν₀ + j • n = ν := (hinj (add_left_cancel he)).symm
      have hsub : ν - j • n = ν₀ := by rw [← hν, add_tsub_cancel_right]
      have hp : (n, j) ∈ C := Finset.mem_filter.2
        ⟨mem_bendDegrees.2 ⟨hj, hprim, hν ▸ le_add_self⟩, hne, by
          change 0 < s n
          rw [hsn']; linarith⟩
      refine Finset.mem_image.2 ⟨⟨(n, j), shiftBends (-b.1) l'⟩, Finset.mem_filter.2
        ⟨Finset.mem_sigma.2 ⟨hp, ((hS _ hp ⟨W, hW⟩).1 _).2 ?_⟩, ⟨W, hW⟩, ?_⟩, ?_⟩
      · rw [lastExponent_shiftBends, hsub, hpt]
        exact ⟨hline, hν₀⟩
      · simp only [lastCoeff_shiftBends, hsub, hpt]
        rw [← hν₀, ← hc]
        exact hc0
      · simp only [F, hsn', neg_neg, shiftBends_shiftBends, neg_add_cancel, shiftBends_zero,
          lastCoeff_shiftBends, hsub, hpt]
        rw [← hν₀, ← hc, ← hb]
    let E : Finset (List (ℝ × k × (ι → ℤ))) := if ν = 0 then {[]} else ∅
    refine ⟨E ∪ T.image F, fun l => ⟨fun hl => ?_, fun hl => ?_⟩, ?_⟩
    · rcases Finset.mem_union.1 hl with hl | hl
      · by_cases h0 : ν = 0
        · simp [E, h0] at hl
          subst hl
          exact ⟨isLineTo_nil y, by simp [hr, h0, lastExponent, wallExponent_zero]⟩
        · simp [E, h0] at hl
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hl
        exact ⟨hmemT z hz, hlastF z⟩
    · rcases hchar l hl.1 hl.2 with rfl | h
      · have h0 : ν = 0 := hinj (by
          have := hl.2
          simpa [lastExponent, hr, wallExponent_zero] using this)
        exact Finset.mem_union_left _ (by simp [E, h0])
      · exact Finset.mem_union_right _ h
    · rw [Finset.sum_union, Finset.sum_image hinjF]
      · rw [lineSum]
        congr 1
        · by_cases h0 : ν = 0 <;> simp [E, h0, lastCoeff]
        · rw [Finset.sum_attach (bendDegrees ν) fun p =>
            if wallHeight p.1 r ≠ 0 ∧ 0 < s p.1 then
              𝔇.lineSum q m₀ (bendPoint y r p.1) (ν - p.2 • p.1) *
                𝔇.bendCoeff q (bendPoint y r p.1) p.1 (m₀ + wallExponent B (ν - p.2 • p.1)) p.2
            else 0, ← Finset.sum_filter]
          simp only [hcoeffF, T, Finset.sum_filter (s := C.sigma S), Finset.sum_sigma]
          refine Finset.sum_congr rfl fun p hp => ?_
          by_cases hw : ∃ W, W ∈ 𝔇.walls
          · rw [← (hS p hp hw).2, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            by_cases hz : lastCoeff l * 𝔇.bendCoeff q (bendPoint y r p.1) p.1
                (m₀ + wallExponent B (ν - p.2 • p.1)) p.2 = 0
            · simp [hz]
            · simp [hw, hz]
          · have hz : 𝔇.bendCoeff q (bendPoint y r p.1) p.1
                (m₀ + wallExponent B (ν - p.2 • p.1)) p.2 = 0 := by
              by_contra hne
              obtain ⟨W, hW, -⟩ := 𝔇.exists_wall_of_bendCoeff_ne_zero
                (mem_bendDegrees.1 (Finset.mem_filter.1 hp).1).1 hne
              exact hw ⟨W, hW⟩
            simp [hz]
      · refine Finset.disjoint_left.2 fun l hl hl' => ?_
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hl'
        by_cases h0 : ν = 0 <;> simp [E, h0, F] at hl

omit [DecidableEq ι] in
/-- A broken line is its list of bends. -/
theorem bends_injective {Q : ι → ℝ} :
    Function.Injective (QuantumBrokenLine.bends : QuantumBrokenLine 𝔇 q m₀ Q → _) := by
  rintro ⟨b, _, _, _, _, _, _⟩ ⟨b', _, _, _, _, _, _⟩ h
  subst h
  rfl

/-- Off the rational hyperplanes, the quantum theta function at `m₀ + p*(ν)` is the sum over the
broken lines by recursion on the last bend. -/
theorem quantumTheta_eq_lineSum (hinj : Function.Injective (wallExponent B)) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (hm : m₀ ≠ 0) (ν : ex →₀ ℕ) :
    𝔇.quantumTheta q Q m₀ (m₀ + wallExponent B ν) = 𝔇.lineSum q m₀ Q ν := by
  classical
  obtain ⟨S, hS, hsum⟩ := exists_lines (𝔇 := 𝔇) (q := q) hinj ν Q
    (hQ.isArrivalPoint (m₀ + wallExponent B ν))
  rw [ScatteringDiagram.quantumTheta, if_neg hm, ← hsum]
  have hQs : Q ∉ 𝔇.support := hQ.notMem_support 𝔇
  have hmk : ∀ l ∈ S, ∃ γ : QuantumBrokenLine 𝔇 q m₀ Q, γ.bends = l := by
    intro l hl
    obtain ⟨hline, hlast⟩ := (hS l).1 hl
    exact ⟨⟨l, hm, hQs, hline.1, hline.2.1, hline.2.2, fun t ht =>
      (hline.exists_isGenericOn (hQ.isArrivalPoint _) t ht).elim fun _ h =>
        h.notMem_singularLocus 𝔇⟩, rfl⟩
  rw [finsum_eq_sum_of_support_subset _ (s := S.preimage _ bends_injective.injOn)]
  · rw [← Finset.sum_preimage (QuantumBrokenLine.bends : QuantumBrokenLine 𝔇 q m₀ Q → _) S
      bends_injective.injOn lastCoeff fun l hl hnot => absurd (hmk l hl) fun ⟨γ, hγ⟩ =>
        hnot ⟨γ, hγ⟩]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [Finset.mem_preimage] at hγ
    exact if_pos ((hS _).1 hγ).2
  · intro γ hγ
    rw [Finset.mem_coe, Finset.mem_preimage, hS]
    refine ⟨⟨γ.times_increasing, γ.times_neg, γ.bend_rule⟩, ?_⟩
    by_contra hne
    exact hγ (if_neg hne)

omit [DecidableEq ι] in
/-- The quantum theta function of `m₀` is supported on the exponents `m₀ + p*(ν)`. -/
theorem quantumTheta_eq_zero (hm : m₀ ≠ 0) {Q : ι → ℝ} {a : ι → ℤ}
    (ha : ∀ ν : ex →₀ ℕ, a ≠ m₀ + wallExponent B ν) : 𝔇.quantumTheta q Q m₀ a = 0 := by
  rw [ScatteringDiagram.quantumTheta, if_neg hm]
  refine finsum_eq_zero_of_forall_eq_zero fun γ => if_neg fun h => ?_
  obtain ⟨ν, hν⟩ := IsLineTo.exists_lastExponent_eq (𝔇 := 𝔇) (q := q)
    ⟨γ.times_increasing, γ.times_neg, γ.bend_rule⟩
  exact ha ν (h.symm.trans hν)

end ScatteringDiagram

end Cluster
