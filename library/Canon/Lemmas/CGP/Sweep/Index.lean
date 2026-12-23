/-
The cut amplitudes of a sweep are proportional to `t - t⁻¹`.
-/
import Canon.Lemmas.CGP.Sweep.Length
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The cut amplitudes of a sweep

The amplitude of a sweep cut at a strand coloured `W` is `t W - (t W)⁻¹` times a number that
does not depend on the cut.  The amplitude of the sweep itself is its amplitude cut at the first
strand of the last row.

A labelling of a row is read as a monomial of the exterior algebra on the intervals of the row:
the ordered product of the intervals marked `true`.  A function `k` on signed colours gives every
interval `j` of a row the weight `K_j`, the product of the values of `k` on the strands on its
left, and the row the vector `ω = ∑_j K_j ψ_j`.  For `k = -t⁻¹` on strands directed upwards and
`k = t` on strands directed downwards, and for the inverse function, the multiplication by `ω`
on the left commutes with the transfer of every event (`SweepStep.op_wedge`).  The cut of a
strand is the composite of the contractions with its two intervals, and a contraction is a
derivation, which gives the theorem.

## Main definitions

* `RibbonDiagramB.strandFactor`: the function `k`.
* `RibbonDiagramB.wedge`: the multiplication by `ω` on the left, on combinations of labellings.
* `RibbonDiagramB.contract`: the contraction with an interval.
-/

universe u

namespace RibbonDiagramB

variable {C : Type u} {K : Type*} [Field K]

/-- The factor `k` of a strand: `-t⁻¹` for a strand directed upwards and `t` for a strand
directed downwards, where `t` is the variable of its colour. -/
def strandFactor (t : C → Kˣ) (x : C × Bool) : K :=
  if x.2 then -((t x.1)⁻¹ : Kˣ) else t x.1

/-- The function `k` on signed colours is compatible with the corner weights: the two strands of
a cup or of a cap have factors of product `-1`, and at every crossing of a strand `a` with a
strand `b` on its right the corner weights `w₀`, `w₁`, `w₂`, `w₃` (left, bottom, right, top)
satisfy `w₀ + w₁ k_a + w₂ k_a k_b = w₃ k_b`. -/
def IsStrandWeight (t : C → Kˣ) (k : C × Bool → K) : Prop :=
  (∀ V : C, k (V, true) * k (V, false) = -1) ∧
    ∀ (o : Bool) (a b : C × Bool),
      cornerWeight o a.2 b.2 (t a.1) (t b.1) 0 + cornerWeight o a.2 b.2 (t a.1) (t b.1) 1 * k a +
          cornerWeight o a.2 b.2 (t a.1) (t b.1) 2 * (k a * k b) =
        cornerWeight o a.2 b.2 (t a.1) (t b.1) 3 * k b

/-- The product of the vector `ω = ∑_j K_j ψ_j` of a row with a labelling, where `K_0 = κ` and
`K_(j+1) = K_j k_j` for the strand `j`: the sum over the intervals `j` marked `false` of
`± K_j` times the labelling with the mark of `j` changed to `true`, the sign being `-1` to the
number of intervals marked `true` on the left of `j`. -/
noncomputable def wedgeVec (k : C × Bool → K) : K → List (C × Bool) → List Bool → (List Bool →₀ K)
  | κ, [], [x₀] => if x₀ then 0 else Finsupp.single [true] κ
  | κ, x :: r, x₀ :: u =>
    (if x₀ then 0 else Finsupp.single (true :: u) κ) +
      (if x₀ then -1 else 1 : K) • Finsupp.mapDomain (List.cons x₀) (wedgeVec k (κ * k x) r u)
  | _, _, _ => 0

/-- The multiplication by the vector `ω` of a row on the left, on combinations of labellings. -/
noncomputable def wedge (k : C × Bool → K) (κ : K) (r : List (C × Bool)) :
    (List Bool →₀ K) →ₗ[K] (List Bool →₀ K) :=
  Finsupp.linearCombination K (wedgeVec k κ r)

/-- The contraction with the interval `j`: a labelling with the mark `true` on `j` goes to the
labelling with the mark `false` there, with the sign `-1` to the number of intervals marked
`true` on the left of `j`; the other labellings go to zero. -/
noncomputable def contract (j : ℕ) : (List Bool →₀ K) →ₗ[K] (List Bool →₀ K) :=
  Finsupp.linearCombination K fun u =>
    if u.getD j false then Finsupp.single (u.set j false) ((-1) ^ (u.take j).count true) else 0

namespace SweepStep

/-- The transfer of an event on a labelling. -/
theorem op_single_smul (t : C → Kˣ) {r r' : List (C × Bool)} (s : SweepStep C r r')
    (u : List Bool) (c : K) :
    s.op t (Finsupp.single u c) = c • ((s.moves t u).map fun q => Finsupp.single q.1 q.2).sum :=
  Finsupp.linearCombination_single _ _ _

/-- If the moves of an event on the labellings `e l` are the labellings `q l` with fixed weights,
its transfer on a combination of the labellings `e l` is the combination of the `q l`. -/
theorem op_mapDomain (t : C → Kˣ) {r r' : List (C × Bool)} (s : SweepStep C r r')
    (e : List Bool → List Bool) (f : List ((List Bool → List Bool) × K))
    (h : ∀ l, s.moves t (e l) = f.map fun q => (q.1 l, q.2)) (z : List Bool →₀ K) :
    s.op t (Finsupp.mapDomain e z) = (f.map fun q => q.2 • Finsupp.mapDomain q.1 z).sum := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ =>
    rw [Finsupp.mapDomain_add, map_add, h₁, h₂, ← List.sum_map_add]
    simp [Finsupp.mapDomain_add]
  | single l c =>
    rw [Finsupp.mapDomain_single, op_single_smul, h l, List.smul_sum, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    simp [Finsupp.mapDomain_single, mul_comm]

/-- The transfer of a cup on the combinations of labellings with a given first mark. -/
theorem op_cup_mapDomain (t : C → Kˣ) (V : C) (r : List (C × Bool)) (x : Bool)
    (z : List Bool →₀ K) :
    (cup V r).op t (Finsupp.mapDomain (List.cons x) z) =
      if x then Finsupp.mapDomain (fun l => true :: true :: false :: l) z +
        Finsupp.mapDomain (fun l => false :: true :: true :: l) z
      else Finsupp.mapDomain (fun l => false :: true :: false :: l) z := by
  cases x
  · rw [op_mapDomain t (cup V r) (List.cons false)
      [(fun l => false :: true :: false :: l, 1)] (fun l => rfl)]
    simp
  · rw [op_mapDomain t (cup V r) (List.cons true)
      [(fun l => true :: true :: false :: l, 1), (fun l => false :: true :: true :: l, 1)]
      (fun l => rfl)]
    simp

/-- The transfer of a cap on the combinations of labellings with given first three marks. -/
theorem op_cap_mapDomain (t : C → Kˣ) (V : C) (r : List (C × Bool)) (x m y : Bool)
    (z : List Bool →₀ K) :
    (cap V r).op t (Finsupp.mapDomain (fun l => x :: m :: y :: l) z) =
      if m then 0 else if x && y then Finsupp.mapDomain (List.cons true) z
      else if x || y then Finsupp.mapDomain (List.cons false) z else 0 := by
  cases m
  · cases x <;> cases y
    · rw [op_mapDomain t (cap V r) (fun l => false :: false :: false :: l) [] (fun l => rfl)]
      simp
    · rw [op_mapDomain t (cap V r) (fun l => false :: false :: true :: l)
        [(List.cons false, 1)] (fun l => rfl)]
      simp
    · rw [op_mapDomain t (cap V r) (fun l => true :: false :: false :: l)
        [(List.cons false, 1)] (fun l => rfl)]
      simp
    · rw [op_mapDomain t (cap V r) (fun l => true :: false :: true :: l)
        [(List.cons true, 1)] (fun l => rfl)]
      simp
  · rw [op_mapDomain t (cap V r) (fun l => x :: true :: y :: l) [] (fun l => rfl)]
    simp

/-- The transfer of a crossing on the combinations of labellings with given first three
marks. -/
theorem op_cross_mapDomain (t : C → Kˣ) (o : Bool) (a b : C × Bool) (r : List (C × Bool))
    (x m y : Bool) (z : List Bool →₀ K) :
    (cross o a b r).op t (Finsupp.mapDomain (fun l => x :: m :: y :: l) z) =
      if m then cornerWeight o a.2 b.2 (t a.1) (t b.1) 1 •
        Finsupp.mapDomain (fun l => x :: true :: y :: l) z
      else cornerWeight o a.2 b.2 (t a.1) (t b.1) 3 •
          Finsupp.mapDomain (fun l => x :: false :: y :: l) z +
        ((if x then cornerWeight o a.2 b.2 (t a.1) (t b.1) 0 •
            Finsupp.mapDomain (fun l => false :: true :: y :: l) z else 0) +
          (if y then cornerWeight o a.2 b.2 (t a.1) (t b.1) 2 •
            Finsupp.mapDomain (fun l => x :: true :: false :: l) z else 0)) := by
  cases m
  · cases x <;> cases y
    · rw [op_mapDomain t (cross o a b r) (fun l => false :: false :: false :: l)
        [(fun l => false :: false :: false :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 3)]
        (fun l => rfl)]
      simp
    · rw [op_mapDomain t (cross o a b r) (fun l => false :: false :: true :: l)
        [(fun l => false :: false :: true :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 3),
          (fun l => false :: true :: false :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 2)]
        (fun l => rfl)]
      simp
    · rw [op_mapDomain t (cross o a b r) (fun l => true :: false :: false :: l)
        [(fun l => true :: false :: false :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 3),
          (fun l => false :: true :: false :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 0)]
        (fun l => rfl)]
      simp
    · rw [op_mapDomain t (cross o a b r) (fun l => true :: false :: true :: l)
        [(fun l => true :: false :: true :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 3),
          (fun l => false :: true :: true :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 0),
          (fun l => true :: true :: false :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 2)]
        (fun l => rfl)]
      simp
  · rw [op_mapDomain t (cross o a b r) (fun l => x :: true :: y :: l)
      [(fun l => x :: true :: y :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 1)] (fun l => rfl)]
    simp

/-- The transfer of a curl is a multiplication by a scalar. -/
theorem op_curl (t : C → Kˣ) (o : Bool) (a : C × Bool) (r : List (C × Bool))
    (z : List Bool →₀ K) :
    (curl o a r).op t z = cornerWeight o a.2 a.2 (t a.1) (t a.1) 2 • z := by
  have h := op_mapDomain t (SweepStep.curl o a r) (fun l => l)
    [(fun l => l, cornerWeight o a.2 a.2 (t a.1) (t a.1) 2)] (fun l => rfl) z
  have e : Finsupp.mapDomain (fun l : List Bool => l) z = z := Finsupp.mapDomain_id
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [e] at h
  exact h

/-- The transfer of an event moved one place to the right keeps the first mark. -/
theorem op_shift_mapDomain (t : C → Kˣ) (x : C × Bool) {r r' : List (C × Bool)}
    (s : SweepStep C r r') (b : Bool) (z : List Bool →₀ K) :
    (shift x s).op t (Finsupp.mapDomain (List.cons b) z) =
      Finsupp.mapDomain (List.cons b) (s.op t z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => rw [Finsupp.mapDomain_add, map_add, map_add, Finsupp.mapDomain_add, h₁, h₂]
  | single l c =>
    rw [Finsupp.mapDomain_single, op_single_smul, op_single_smul, moves_shift,
      Finsupp.mapDomain_smul, List.map_map]
    congr 1
    induction s.moves t l with
    | nil => simp
    | cons q L ih => simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]

end SweepStep

/-- The defining equation of `wedgeVec` on the empty row. -/
theorem wedgeVec_nil (k : C × Bool → K) (κ : K) (x₀ : Bool) :
    wedgeVec k κ [] [x₀] = if x₀ then 0 else Finsupp.single [true] κ := rfl

/-- The defining equation of `wedgeVec` on a row with a first strand. -/
theorem wedgeVec_cons (k : C × Bool → K) (κ : K) (x : C × Bool) (r : List (C × Bool))
    (x₀ : Bool) (u : List Bool) :
    wedgeVec k κ (x :: r) (x₀ :: u) =
      (if x₀ then 0 else Finsupp.single (true :: u) κ) +
        (if x₀ then -1 else 1 : K) • Finsupp.mapDomain (List.cons x₀) (wedgeVec k (κ * k x) r u) :=
  rfl

/-- The product of `ω` with a labelling. -/
theorem wedge_single (k : C × Bool → K) (κ : K) (r : List (C × Bool)) (u : List Bool) (c : K) :
    wedge k κ r (Finsupp.single u c) = c • wedgeVec k κ r u :=
  Finsupp.linearCombination_single _ _ _

/-- The vector `ω` is homogeneous in the weight of the first interval. -/
theorem wedgeVec_mul_left (k : C × Bool → K) (c : K) :
    ∀ (r : List (C × Bool)) (u : List Bool) (κ : K),
      wedgeVec k (c * κ) r u = c • wedgeVec k κ r u
  | [], [], κ => by simp [wedgeVec]
  | [], [x₀], κ => by cases x₀ <;> simp [wedgeVec_nil]
  | [], _ :: _ :: _, κ => by simp [wedgeVec]
  | x :: r, [], κ => by simp [wedgeVec]
  | x :: r, x₀ :: u, κ => by
    rw [wedgeVec_cons, wedgeVec_cons, mul_assoc, wedgeVec_mul_left k c r u (κ * k x)]
    cases x₀ <;> simp [Finsupp.mapDomain_smul, smul_comm]

/-- The product of `ω` with a labelling of the right length, in terms of the first mark: there is
a vector `τ`, the product of the rest of `ω` with the rest of the labelling for `κ = 1`. -/
theorem exists_wedgeVec_cons (k : C × Bool → K) (r : List (C × Bool)) (l : List Bool)
    (hl : l.length = r.length) :
    ∃ τ : List Bool →₀ K, ∀ (κ : K) (x : Bool), wedgeVec k κ r (x :: l) =
      (if x then 0 else κ • Finsupp.single (true :: l) 1) +
        ((if x then -1 else 1) * κ) • Finsupp.mapDomain (List.cons x) τ := by
  cases r with
  | nil =>
    obtain rfl : l = [] := List.length_eq_zero_iff.mp hl
    exact ⟨0, fun κ x => by simp [wedgeVec_nil]⟩
  | cons y r =>
    refine ⟨wedgeVec k (k y) r l, fun κ x => ?_⟩
    rw [wedgeVec_cons, wedgeVec_mul_left, Finsupp.mapDomain_smul, smul_smul,
      Finsupp.smul_single_one]

/-- The product of `ω` with a labelling of the right length, in terms of the first three
marks. -/
theorem wedgeVec_cons_cons (k : C × Bool → K) (κ : K) (a b : C × Bool) (r : List (C × Bool))
    (x m y : Bool) (l : List Bool) (τ : List Bool →₀ K)
    (hτ : ∀ (κ : K) (x : Bool), wedgeVec k κ r (x :: l) =
      (if x then 0 else κ • Finsupp.single (true :: l) 1) +
        ((if x then -1 else 1) * κ) • Finsupp.mapDomain (List.cons x) τ) :
    wedgeVec k κ (a :: b :: r) (x :: m :: y :: l) =
      (if x then 0 else κ • Finsupp.single (true :: m :: y :: l) 1) +
        (if x then -1 else 1 : K) •
          ((if m then 0 else (κ * k a) • Finsupp.single (x :: true :: y :: l) 1) +
            (if m then -1 else 1 : K) •
              ((if y then 0 else (κ * k a * k b) • Finsupp.single (x :: m :: true :: l) 1) +
                ((if y then -1 else 1) * (κ * k a * k b)) •
                  Finsupp.mapDomain (fun l => x :: m :: y :: l) τ)) := by
  have e : Finsupp.mapDomain (List.cons x) (Finsupp.mapDomain (List.cons m)
      (Finsupp.mapDomain (List.cons y) τ)) = Finsupp.mapDomain (fun l => x :: m :: y :: l) τ := by
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  have hneg : ∀ (f : List Bool → List Bool) (v : List Bool →₀ K),
      Finsupp.mapDomain f (-v) = -Finsupp.mapDomain f v := fun f v => by
    rw [← neg_one_smul K v, Finsupp.mapDomain_smul, neg_one_smul]
  rw [wedgeVec_cons, wedgeVec_cons, hτ, ← e]
  cases x <;> cases m <;> cases y <;>
    simp [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_single, hneg]

/-- The product of `ω` with the combinations of labellings with a given first mark. -/
theorem wedge_mapDomain_cons (k : C × Bool → K) (κ : K) (x : C × Bool) (r : List (C × Bool))
    (b : Bool) (z : List Bool →₀ K) :
    wedge k κ (x :: r) (Finsupp.mapDomain (List.cons b) z) =
      (if b then 0 else κ • Finsupp.mapDomain (List.cons true) z) +
        (if b then -1 else 1 : K) • Finsupp.mapDomain (List.cons b) (wedge k (κ * k x) r z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ =>
    rw [Finsupp.mapDomain_add, map_add, h₁, h₂, map_add, Finsupp.mapDomain_add,
      Finsupp.mapDomain_add]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> module
  | single l c =>
    rw [Finsupp.mapDomain_single, wedge_single, wedge_single, wedgeVec_cons,
      Finsupp.mapDomain_single, Finsupp.mapDomain_smul, ← Finsupp.smul_single_one (true :: l) κ,
      ← Finsupp.smul_single_one (true :: l) c]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> module

namespace SweepStep

/-- The transfer of a cup on a labelling. -/
theorem op_cup_single (t : C → Kˣ) (V : C) (r : List (C × Bool)) (x : Bool) (l : List Bool) :
    (cup V r).op t (Finsupp.single (x :: l) 1) =
      if x then (Finsupp.single (true :: true :: false :: l) 1 +
        Finsupp.single (false :: true :: true :: l) 1 : List Bool →₀ K)
      else Finsupp.single (false :: true :: false :: l) 1 := by
  have h := op_cup_mapDomain t V r x (Finsupp.single l (1 : K))
  simpa [Finsupp.mapDomain_single] using h

/-- The transfer of a cap on a labelling. -/
theorem op_cap_single (t : C → Kˣ) (V : C) (r : List (C × Bool)) (x m y : Bool)
    (l : List Bool) :
    (cap V r).op t (Finsupp.single (x :: m :: y :: l) 1) =
      if m then 0 else if x && y then (Finsupp.single (true :: l) 1 : List Bool →₀ K)
      else if x || y then Finsupp.single (false :: l) 1 else 0 := by
  have h := op_cap_mapDomain t V r x m y (Finsupp.single l (1 : K))
  simpa [Finsupp.mapDomain_single] using h

/-- The transfer of a crossing on a labelling. -/
theorem op_cross_single (t : C → Kˣ) (o : Bool) (a b : C × Bool) (r : List (C × Bool))
    (x m y : Bool) (l : List Bool) :
    (cross o a b r).op t (Finsupp.single (x :: m :: y :: l) 1) =
      if m then cornerWeight o a.2 b.2 (t a.1) (t b.1) 1 •
        (Finsupp.single (x :: true :: y :: l) 1 : List Bool →₀ K)
      else cornerWeight o a.2 b.2 (t a.1) (t b.1) 3 • Finsupp.single (x :: false :: y :: l) 1 +
        ((if x then cornerWeight o a.2 b.2 (t a.1) (t b.1) 0 •
            Finsupp.single (false :: true :: y :: l) 1 else 0) +
          (if y then cornerWeight o a.2 b.2 (t a.1) (t b.1) 2 •
            Finsupp.single (x :: true :: false :: l) 1 else 0)) := by
  have h := op_cross_mapDomain t o a b r x m y (Finsupp.single l (1 : K))
  simpa [Finsupp.mapDomain_single] using h

end SweepStep

/-- The multiplication by `ω` commutes with the transfer of an event, on a labelling of the
source row. -/
theorem SweepStep.op_wedgeVec {t : C → Kˣ} {k : C × Bool → K} (hk : IsStrandWeight t k)
    {r r' : List (C × Bool)} (s : SweepStep C r r') :
    ∀ (κ : K) (u : List Bool), u.length = r.length + 1 →
      s.op t (wedgeVec k κ r u) = wedge k κ r' (s.op t (Finsupp.single u 1)) := by
  induction s with
  | cup V r =>
    intro κ u hu
    cases u with
    | nil => simp at hu
    | cons x l =>
      have hl : l.length = r.length := by simpa using hu
      obtain ⟨τ, hτ⟩ := exists_wedgeVec_cons k r l hl
      have hκ : κ * k (V, true) * k (V, false) = -κ := by rw [mul_assoc, hk.1, mul_neg_one]
      rw [hτ, SweepStep.op_cup_single]
      cases x
      · simp only [Bool.false_eq_true, if_false, map_add, map_smul, SweepStep.op_cup_mapDomain,
          SweepStep.op_cup_single, if_true, wedge_single,
          wedgeVec_cons_cons k κ _ _ r _ _ _ l τ hτ, hκ]
        module
      · simp only [Bool.false_eq_true, if_false, map_add, map_smul, SweepStep.op_cup_mapDomain,
          if_true, wedge_single, wedgeVec_cons_cons k κ _ _ r _ _ _ l τ hτ, hκ, map_zero]
        module
  | cap V r =>
    intro κ u hu
    match u, hu with
    | x :: m :: y :: l, hu =>
      have hl : l.length = r.length := by simpa using hu
      obtain ⟨τ, hτ⟩ := exists_wedgeVec_cons k r l hl
      have hκ : κ * k (V, false) * k (V, true) = -κ := by
        rw [mul_assoc, mul_comm (k (V, false)), hk.1, mul_neg_one]
      rw [wedgeVec_cons_cons k κ _ _ r x m y l τ hτ, SweepStep.op_cap_single, hκ]
      cases x <;> cases m <;> cases y <;>
        simp only [Bool.false_eq_true, if_false, if_true, map_add, map_smul, map_zero,
          SweepStep.op_cap_mapDomain, SweepStep.op_cap_single, wedge_single, hτ, Bool.and_self,
          Bool.and_true, Bool.and_false, Bool.or_self, Bool.or_true, Bool.or_false] <;>
        module
  | cross o a b r =>
    intro κ u hu
    match u, hu with
    | x :: m :: y :: l, hu =>
      have hl : l.length = r.length := by simpa using hu
      obtain ⟨τ, hτ⟩ := exists_wedgeVec_cons k r l hl
      have h := hk.2 o a b
      have hX := fun x m y z => SweepStep.op_cross_mapDomain (K := K) t o a b r x m y z
      have hS := fun x m y l => SweepStep.op_cross_single (K := K) t o a b r x m y l
      generalize cornerWeight o a.2 b.2 (t a.1) (t b.1) 0 = w₀ at h hX hS
      generalize cornerWeight o a.2 b.2 (t a.1) (t b.1) 1 = w₁ at h hX hS
      generalize cornerWeight o a.2 b.2 (t a.1) (t b.1) 2 = w₂ at h hX hS
      generalize cornerWeight o a.2 b.2 (t a.1) (t b.1) 3 = w₃ at h hX hS
      obtain rfl : w₀ = w₃ * k b - w₁ * k a - w₂ * (k a * k b) := by
        rw [← h]
        ring
      rw [wedgeVec_cons_cons k κ a b r x m y l τ hτ, hS]
      cases x <;> cases m <;> cases y <;>
        simp only [Bool.false_eq_true, if_false, if_true, map_add, map_smul, map_zero, hX, hS,
          wedge_single, wedgeVec_cons_cons k κ b a r _ _ _ l τ hτ] <;>
        module
  | curl o a r =>
    intro κ u _
    rw [SweepStep.op_curl, SweepStep.op_curl, map_smul, wedge_single, one_smul]
  | @shift x r₁ r₂ s ih =>
    intro κ u hu
    cases u with
    | nil => simp at hu
    | cons x₀ l =>
      have hl : l.length = r₁.length + 1 := by simpa using hu
      have e : (Finsupp.single (x₀ :: l) 1 : List Bool →₀ K)
          = Finsupp.mapDomain (List.cons x₀) (Finsupp.single l 1) := by
        rw [Finsupp.mapDomain_single]
      have e' : (Finsupp.single (true :: l) κ : List Bool →₀ K)
          = κ • Finsupp.mapDomain (List.cons true) (Finsupp.single l 1) := by
        rw [Finsupp.mapDomain_single, Finsupp.smul_single_one]
      rw [e, SweepStep.op_shift_mapDomain, wedge_mapDomain_cons, wedgeVec_cons, e']
      cases x₀ <;>
        simp only [Bool.false_eq_true, if_false, if_true, map_add, map_smul, map_zero,
          SweepStep.op_shift_mapDomain, ih _ _ hl]

/-- The factors `-t⁻¹`, `t` are compatible with the corner weights. -/
theorem isStrandWeight_strandFactor (t : C → Kˣ) : IsStrandWeight t (strandFactor t) := by
  have e0 : (0 : ZMod 4) - 1 = 3 := by decide
  have e2 : (2 : ZMod 4) - 1 = 1 := by decide
  have e3 : (3 : ZMod 4) - 1 = 2 := by decide
  have q0 : ∀ a b c d : Bool, quad (a, b, c, d) 0 = a := fun _ _ _ _ => rfl
  have q1 : ∀ a b c d : Bool, quad (a, b, c, d) 1 = b := fun _ _ _ _ => rfl
  have q2 : ∀ a b c d : Bool, quad (a, b, c, d) 2 = c := fun _ _ _ _ => rfl
  have q3 : ∀ a b c d : Bool, quad (a, b, c, d) 3 = d := fun _ _ _ _ => rfl
  refine ⟨fun V => ?_, fun o a b => ?_⟩
  · simp [strandFactor]
  · obtain ⟨Va, sa⟩ := a
    obtain ⟨Vb, sb⟩ := b
    have ha : (t Va : K) ≠ 0 := (t Va).ne_zero
    have hb : (t Vb : K) ≠ 0 := (t Vb).ne_zero
    cases o <;> cases sa <;> cases sb <;>
      simp [cornerWeight, e0, e2, e3, q0, q1, q2, q3, strandFactor] <;>
      field_simp <;> ring

/-- The inverses of the factors `-t⁻¹`, `t` are compatible with the corner weights. -/
theorem isStrandWeight_inv_strandFactor (t : C → Kˣ) :
    IsStrandWeight t fun x => (strandFactor t x)⁻¹ := by
  have e0 : (0 : ZMod 4) - 1 = 3 := by decide
  have e2 : (2 : ZMod 4) - 1 = 1 := by decide
  have e3 : (3 : ZMod 4) - 1 = 2 := by decide
  have q0 : ∀ a b c d : Bool, quad (a, b, c, d) 0 = a := fun _ _ _ _ => rfl
  have q1 : ∀ a b c d : Bool, quad (a, b, c, d) 1 = b := fun _ _ _ _ => rfl
  have q2 : ∀ a b c d : Bool, quad (a, b, c, d) 2 = c := fun _ _ _ _ => rfl
  have q3 : ∀ a b c d : Bool, quad (a, b, c, d) 3 = d := fun _ _ _ _ => rfl
  refine ⟨fun V => ?_, fun o a b => ?_⟩
  · simp [strandFactor]
  · obtain ⟨Va, sa⟩ := a
    obtain ⟨Vb, sb⟩ := b
    have ha : (t Va : K) ≠ 0 := (t Va).ne_zero
    have hb : (t Vb : K) ≠ 0 := (t Vb).ne_zero
    cases o <;> cases sa <;> cases sb <;>
      simp [cornerWeight, e0, e2, e3, q0, q1, q2, q3, strandFactor] <;>
      field_simp <;> ring

/-- The multiplication by `ω` commutes with the transfer of an event, on the combinations of
labellings of the source row. -/
theorem SweepStep.op_wedge {t : C → Kˣ} {k : C × Bool → K} (hk : IsStrandWeight t k)
    {r r' : List (C × Bool)} (s : SweepStep C r r') (κ : K) {z : List Bool →₀ K}
    (hz : z ∈ Finsupp.supported K K {u : List Bool | u.length = r.length + 1}) :
    s.op t (wedge k κ r z) = wedge k κ r' (s.op t z) := by
  have key : ∀ u ∈ z.support, s.op t (wedge k κ r (Finsupp.single u (z u))) =
      wedge k κ r' (s.op t (Finsupp.single u (z u))) := fun u hu => by
    have hlen : u.length = r.length + 1 := hz (Finset.mem_coe.mpr hu)
    rw [wedge_single, map_smul, SweepStep.op_wedgeVec hk s κ u hlen,
      ← Finsupp.smul_single_one u (z u), map_smul, map_smul]
  conv_lhs => rw [← Finsupp.sum_single z]
  conv_rhs => rw [← Finsupp.sum_single z]
  simp only [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl key

/-- The multiplication by `ω` commutes with the transfer of a sweep, on the combinations of
labellings of the source row. -/
theorem Sweep.op_wedge {t : C → Kˣ} {k : C × Bool → K} (hk : IsStrandWeight t k)
    {r r' : List (C × Bool)} (S : Sweep C r r') (κ : K) {z : List Bool →₀ K}
    (hz : z ∈ Finsupp.supported K K {u : List Bool | u.length = r.length + 1}) :
    S.op t (wedge k κ r z) = wedge k κ r' (S.op t z) := by
  induction S generalizing z with
  | nil r => rfl
  | cons s S ih =>
    change S.op t (s.op t (wedge k κ _ z)) = wedge k κ _ (S.op t (s.op t z))
    rw [SweepStep.op_wedge hk s κ hz, ih (SweepStep.op_mem_supported t s hz)]

/-- The contraction of one labelling. -/
theorem contract_single (j : ℕ) (u : List Bool) (c : K) :
    contract j (Finsupp.single u c) =
      c • (if u.getD j false then
        Finsupp.single (u.set j false) ((-1 : K) ^ (u.take j).count true) else 0) := by
  rw [contract, Finsupp.linearCombination_single]

/-- The cut of one labelling. -/
theorem cutOp_single (j : ℕ) (u : List Bool) (c : K) :
    cutOp j (Finsupp.single u c) =
      c • (if u.getD j false && u.getD (j + 1) false then
        Finsupp.single ((u.set j false).set (j + 1) false) (1 : K) else 0) := by
  rw [cutOp, Finsupp.linearCombination_single]

/-- After the mark of the interval `j` is changed to `false`, the number of the marks `true` on
the intervals up to `j` is the number of the marks `true` on the left of `j`. -/
theorem count_take_succ_set (u : List Bool) (j : ℕ) :
    ((u.set j false).take (j + 1)).count true = (u.take j).count true := by
  induction u generalizing j with
  | nil => simp
  | cons x u ih =>
    cases j with
    | zero => simp
    | succ j => simp [List.count_cons, ih]

/-- Changing the mark of the interval `j` does not change the mark of the next interval. -/
theorem getD_succ_set (u : List Bool) (j : ℕ) (b : Bool) :
    (u.set j b).getD (j + 1) false = u.getD (j + 1) false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega)]

/-- The cut of the strand `j` is the contraction with the interval `j` followed by the
contraction with the interval `j + 1`. -/
theorem cutOp_eq_contract (j : ℕ) :
    (cutOp j : (List Bool →₀ K) →ₗ[K] (List Bool →₀ K)) = contract (j + 1) ∘ₗ contract j := by
  refine Finsupp.lhom_ext fun u c => ?_
  rw [LinearMap.comp_apply, contract_single, cutOp_single]
  by_cases h0 : u.getD j false
  · rw [if_pos h0, map_smul, contract_single, getD_succ_set, count_take_succ_set, h0,
      Bool.true_and]
    by_cases h1 : u.getD (j + 1) false
    · rw [if_pos h1, if_pos h1, Finsupp.smul_single ((-1 : K) ^ _), smul_eq_mul, ← pow_add,
        ← two_mul, pow_mul, neg_one_sq, one_pow]
    · simp only [if_neg h1, smul_zero]
  · rw [if_neg h0, smul_zero, map_zero, if_neg (by rw [Bool.and_eq_true]; exact fun h => h0 h.1),
      smul_zero]

/-- The contraction with the first interval of labellings that begin with `true`. -/
theorem contract_zero_mapDomain_cons_true (z : List Bool →₀ K) :
    contract 0 (Finsupp.mapDomain (List.cons true) z) =
      Finsupp.mapDomain (List.cons false) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, hf, hg, Finsupp.mapDomain_add]
  | single w c => simp [contract_single, Finsupp.mapDomain_single]

/-- The contraction with the first interval of labellings that begin with `false`. -/
theorem contract_zero_mapDomain_cons_false (z : List Bool →₀ K) :
    contract 0 (Finsupp.mapDomain (List.cons false) z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, hf, hg, add_zero]
  | single w c => simp [contract_single, Finsupp.mapDomain_single]

/-- The contraction with a later interval of labellings that begin with the same mark. -/
theorem contract_succ_mapDomain_cons (a : ℕ) (x₀ : Bool) (z : List Bool →₀ K) :
    contract (a + 1) (Finsupp.mapDomain (List.cons x₀) z) =
      (if x₀ then -1 else 1 : K) • Finsupp.mapDomain (List.cons x₀) (contract a z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, map_add, hf, hg, map_add, Finsupp.mapDomain_add, smul_add]
  | single w c =>
    rw [Finsupp.mapDomain_single, contract_single, contract_single, List.getD_cons_succ,
      List.set_cons_succ, List.take_succ_cons, List.count_cons, Finsupp.mapDomain_smul]
    by_cases hw : w.getD a false
    · rw [if_pos hw, if_pos hw, Finsupp.mapDomain_single]
      cases x₀
      · simp
      · simp [pow_succ]
    · simp only [if_neg hw, smul_zero, Finsupp.mapDomain_zero]

/-- A contraction is a derivation: contracting the product of `ω` with a labelling `u` of the
row, with the interval `a`, gives `K_a u` minus the product of `ω` with the contraction. -/
theorem contract_wedge (k : C × Bool → K) (κ : K) (r : List (C × Bool)) (u : List Bool)
    (hu : u.length = r.length + 1) (a : ℕ) (ha : a ≤ r.length) :
    contract a (wedge k κ r (Finsupp.single u 1)) +
        wedge k κ r (contract a (Finsupp.single u 1)) =
      Finsupp.single u (κ * ((r.take a).map k).prod) := by
  induction r generalizing κ u a with
  | nil =>
    obtain rfl : a = 0 := by simpa using ha
    match u, hu with
    | [x₀], _ =>
      cases x₀
      · simp [wedge_single, contract_single, wedgeVec]
      · simp [wedge_single, contract_single, wedgeVec]
  | cons x r ih =>
    match u, hu with
    | x₀ :: u, hu =>
      have hu' : u.length = r.length + 1 := by simpa using hu
      have hs : Finsupp.single (x₀ :: u) (1 : K) =
          Finsupp.mapDomain (List.cons x₀) (Finsupp.single u 1) := by
        rw [Finsupp.mapDomain_single]
      cases a with
      | zero =>
        cases x₀
        · rw [hs, wedge_mapDomain_cons, contract_zero_mapDomain_cons_false, map_zero]
          simp only [Bool.false_eq_true, if_false, one_smul, map_add, map_smul,
            contract_zero_mapDomain_cons_true, contract_zero_mapDomain_cons_false]
          simp [Finsupp.mapDomain_single]
        · rw [hs, wedge_mapDomain_cons, contract_zero_mapDomain_cons_true,
            wedge_mapDomain_cons]
          simp only [Bool.false_eq_true, if_false, if_true, one_smul, map_smul,
            contract_zero_mapDomain_cons_true, zero_add]
          simp [Finsupp.mapDomain_single]
      | succ a =>
        have ha' : a ≤ r.length := by simpa using ha
        have key := ih (κ * k x) u hu' a ha'
        have key' : Finsupp.single (x₀ :: u) (κ * ((List.take (a + 1) (x :: r)).map k).prod) =
            Finsupp.mapDomain (List.cons x₀)
              (contract a (wedge k (κ * k x) r (Finsupp.single u 1)) +
                wedge k (κ * k x) r (contract a (Finsupp.single u 1))) := by
          rw [key, Finsupp.mapDomain_single, List.take_succ_cons, List.map_cons, List.prod_cons,
            mul_assoc]
        rw [key', hs, wedge_mapDomain_cons, contract_succ_mapDomain_cons, map_smul,
          wedge_mapDomain_cons, map_add, map_smul, contract_succ_mapDomain_cons,
          Finsupp.mapDomain_add]
        cases x₀
        · simp only [Bool.false_eq_true, if_false, one_smul, map_smul,
            contract_succ_mapDomain_cons, if_true]
          module
        · simp only [if_true, map_zero, zero_add, smul_smul]
          simp

/-- The product of `ω` with a labelling has no term without a mark `true`. -/
theorem wedgeVec_apply_eq_zero (k : C × Bool → K) (κ : K) (r : List (C × Bool)) (u : List Bool)
    {l : List Bool} (hl : ∀ x ∈ l, x = false) : wedgeVec k κ r u l = 0 := by
  induction r generalizing κ u l with
  | nil =>
    match u with
    | [] => simp [wedgeVec]
    | [x₀] =>
      rw [wedgeVec]
      split_ifs
      · rfl
      · rw [Finsupp.single_apply, if_neg]
        rintro rfl
        simpa using hl true
    | _ :: _ :: _ => simp [wedgeVec]
  | cons x r ih =>
    match u with
    | [] => simp [wedgeVec]
    | x₀ :: u =>
      have h1 : (if x₀ then (0 : List Bool →₀ K) else Finsupp.single (true :: u) κ) l = 0 := by
        split_ifs
        · rfl
        · rw [Finsupp.single_apply, if_neg]
          rintro rfl
          simpa using hl true
      have h2 : Finsupp.mapDomain (List.cons x₀) (wedgeVec k (κ * k x) r u) l = 0 := by
        match l, hl with
        | [], _ => exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
        | y :: l, hl =>
          by_cases hy : x₀ = y
          · subst hy
            rw [Finsupp.mapDomain_apply (List.cons_injective)]
            exact ih _ _ fun x hx => hl x (List.mem_cons_of_mem _ hx)
          · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
            rintro ⟨w, hw⟩
            exact hy (List.cons.inj hw).1
      rw [wedgeVec_cons, Finsupp.add_apply, Finsupp.smul_apply, h1, h2, smul_zero, add_zero]

/-- The product of `ω` with anything has no term without a mark `true`. -/
theorem wedge_apply_eq_zero (k : C × Bool → K) (κ : K) (r : List (C × Bool))
    (z : List Bool →₀ K) {l : List Bool} (hl : ∀ x ∈ l, x = false) : wedge k κ r z l = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, add_zero]
  | single u c =>
    rw [wedge_single, Finsupp.smul_apply, wedgeVec_apply_eq_zero k κ r u hl, smul_zero]

/-- Labellings of length `n` with a new first mark are labellings of length `n + 1`. -/
theorem mapDomain_cons_mem_supported (x₀ : Bool) {n : ℕ} {z : List Bool →₀ K}
    (hz : z ∈ Finsupp.supported K K {u : List Bool | u.length = n}) :
    Finsupp.mapDomain (List.cons x₀) z ∈
      Finsupp.supported K K {u : List Bool | u.length = n + 1} := by
  intro w hw
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
  exact congrArg (· + 1) (hz hw')

/-- The product of `ω` with a labelling of the row is a combination of labellings of the row. -/
theorem wedgeVec_mem_supported (k : C × Bool → K) (κ : K) (r : List (C × Bool)) (u : List Bool)
    (hu : u.length = r.length + 1) :
    wedgeVec k κ r u ∈ Finsupp.supported K K {w : List Bool | w.length = r.length + 1} := by
  induction r generalizing κ u with
  | nil =>
    match u, hu with
    | [x₀], _ =>
      rw [wedgeVec]
      split_ifs
      · exact zero_mem _
      · exact Finsupp.single_mem_supported K _ rfl
  | cons x r ih =>
    match u, hu with
    | x₀ :: u, hu =>
      have hu' : u.length = r.length + 1 := by simpa using hu
      rw [wedgeVec_cons]
      refine add_mem ?_ (Submodule.smul_mem _ _ (mapDomain_cons_mem_supported x₀ (ih _ u hu')))
      split_ifs
      · exact zero_mem _
      · exact Finsupp.single_mem_supported K _ hu

/-- The product of `ω` with a combination of labellings of the row is one. -/
theorem wedge_mem_supported (k : C × Bool → K) (κ : K) (r : List (C × Bool))
    {z : List Bool →₀ K}
    (hz : z ∈ Finsupp.supported K K {u : List Bool | u.length = r.length + 1}) :
    wedge k κ r z ∈ Finsupp.supported K K {u : List Bool | u.length = r.length + 1} :=
  linearCombination_mem_supported (fun u hu => wedgeVec_mem_supported k κ r u hu) hz

/-- A contraction keeps the length of the labellings. -/
theorem contract_mem_supported (j : ℕ) {n : ℕ} {z : List Bool →₀ K}
    (hz : z ∈ Finsupp.supported K K {u : List Bool | u.length = n}) :
    contract j z ∈ Finsupp.supported K K {u : List Bool | u.length = n} := by
  refine linearCombination_mem_supported (fun u hu => ?_) hz
  split_ifs
  · exact Finsupp.single_mem_supported K _ (by simpa using hu)
  · exact zero_mem _

/-- A contraction is a derivation, on the combinations of labellings of the row. -/
theorem contract_wedge_of_mem (k : C × Bool → K) (κ : K) (r : List (C × Bool)) (a : ℕ)
    (ha : a ≤ r.length) {z : List Bool →₀ K}
    (hz : z ∈ Finsupp.supported K K {u : List Bool | u.length = r.length + 1}) :
    contract a (wedge k κ r z) =
      (κ * ((r.take a).map k).prod) • z - wedge k κ r (contract a z) := by
  rw [eq_sub_iff_add_eq]
  rw [Finsupp.supported_eq_span_single] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u, hu, rfl⟩ := hz
    rw [contract_wedge k κ r u hu a ha, Finsupp.smul_single, smul_eq_mul, mul_one]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, map_add, map_add, smul_add, ← hx, ← hy]
    abel
  | smul c x _ hx => rw [map_smul, map_smul, map_smul, map_smul, ← smul_add, hx, smul_comm]

/-- The cut of a strand after the products with two vectors `ω`: the labellings themselves with
a coefficient, up to products with the two vectors. -/
theorem cutOp_wedge_wedge (k k' : C × Bool → K) (κ κ' : K) (r : List (C × Bool)) {j : ℕ}
    (hj : j < r.length) {z : List Bool →₀ K}
    (hz : z ∈ Finsupp.supported K K {u : List Bool | u.length = r.length + 1}) :
    ∃ y y' : List Bool →₀ K,
      y ∈ Finsupp.supported K K {u : List Bool | u.length = r.length + 1} ∧
      y' ∈ Finsupp.supported K K {u : List Bool | u.length = r.length + 1} ∧
      cutOp j (wedge k κ r (wedge k' κ' r z)) =
        (κ * ((r.take j).map k).prod * (κ' * ((r.take (j + 1)).map k').prod) -
          κ * ((r.take (j + 1)).map k).prod * (κ' * ((r.take j).map k').prod)) • z +
        wedge k κ r y + wedge k' κ' r y' := by
  have h1 := contract_wedge_of_mem k κ r j hj.le (wedge_mem_supported k' κ' r hz)
  have h2 := contract_wedge_of_mem k' κ' r j hj.le hz
  have h3 := contract_wedge_of_mem k' κ' r (j + 1) hj hz
  have h4 := contract_wedge_of_mem k κ r (j + 1) hj hz
  have h5 := contract_wedge_of_mem k κ r (j + 1) hj
    (wedge_mem_supported k' κ' r (contract_mem_supported j hz))
  refine ⟨(κ' * ((r.take j).map k').prod) • contract (j + 1) z -
      contract (j + 1) (wedge k' κ' r (contract j z)),
    (κ * ((r.take (j + 1)).map k).prod) • contract j z -
      (κ * ((r.take j).map k).prod) • contract (j + 1) z, ?_, ?_, ?_⟩
  · exact sub_mem (Submodule.smul_mem _ _ (contract_mem_supported _ hz))
      (contract_mem_supported _ (wedge_mem_supported k' κ' r (contract_mem_supported j hz)))
  · exact sub_mem (Submodule.smul_mem _ _ (contract_mem_supported _ hz))
      (Submodule.smul_mem _ _ (contract_mem_supported _ hz))
  · rw [cutOp_eq_contract, LinearMap.comp_apply, h1, h2]
    simp only [map_sub, map_smul, h3, h4, h5]
    module

/-- The cut of the first strand of a row of two strands, read at the labelling without a mark
`true`, is the coefficient of the labelling `true, true, false`. -/
theorem cutOp_zero_apply (z : List Bool →₀ K) :
    cutOp 0 z [false, false, false] = z [true, true, false] := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]
  | single u c =>
    rw [cutOp_single, Finsupp.smul_apply, Finsupp.single_apply]
    match u with
    | [] => simp
    | [a] => simp
    | [a, b] => cases a <;> cases b <;> simp
    | [a, b, d] => cases a <;> cases b <;> cases d <;> simp
    | a :: b :: d :: e :: l => cases a <;> cases b <;> simp

/-- The transfer of the cup on the empty row, from the labelling `true`. -/
theorem SweepStep.op_cup_single_true (t : C → Kˣ) (V : C) :
    (SweepStep.cup V []).op t (Finsupp.single [true] (1 : K)) =
      Finsupp.single [true, true, false] 1 + Finsupp.single [false, true, true] 1 := by
  rw [SweepStep.op, Finsupp.linearCombination_single, one_smul, SweepStep.moves_cup]
  simp

/-- On the row of a cup, the product of the vectors `ω` of two functions `k`, `k'` with the
labelling without a mark `true` is the transfer of the cup, up to a factor. -/
theorem wedge_wedge_single_false (k k' : C × Bool → K) (V : C)
    (hk : k (V, true) * k (V, false) = -1) (hk' : k' (V, true) * k' (V, false) = -1) :
    wedge k 1 [(V, true), (V, false)]
        (wedge k' 1 [(V, true), (V, false)] (Finsupp.single [false, false, false] 1)) =
      (k' (V, true) - k (V, true)) •
        (Finsupp.single [true, true, false] 1 + Finsupp.single [false, true, true] 1) := by
  simp only [wedge_single, wedgeVec, Bool.false_eq_true, ↓reduceIte, one_mul,
    Finsupp.mapDomain_single, one_smul, Finsupp.mapDomain_add, smul_add, map_add, neg_smul,
    zero_add, smul_neg, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.mapDomain_zero,
    smul_zero, add_zero, Finsupp.single_sub]
  rw [hk, hk']
  simp only [Finsupp.single_neg, neg_neg, Finsupp.mapDomain_single, Finsupp.smul_single,
    smul_eq_mul, mul_one, neg_mul, one_mul, sub_eq_add_neg]
  abel

/-- The factor of a strand is not zero. -/
theorem strandFactor_ne_zero (t : C → Kˣ) (x : C × Bool) : strandFactor t x ≠ 0 := by
  rw [strandFactor]
  split_ifs
  · exact neg_ne_zero.2 (Units.ne_zero _)
  · exact Units.ne_zero _

/-- The inverse of the factor of a strand minus the factor does not depend on the direction of
the strand: it is `-(t - t⁻¹)` for the variable `t` of its colour. -/
theorem inv_strandFactor_sub (t : C → Kˣ) (x : C × Bool) :
    (strandFactor t x)⁻¹ - strandFactor t x = -((t x.1 : K) - ((t x.1)⁻¹ : Kˣ)) := by
  rw [strandFactor]
  split_ifs
  · rw [inv_neg, Units.val_inv_eq_inv_val, inv_inv]
    ring
  · rw [Units.val_inv_eq_inv_val]
    ring

/-- The weights of the two intervals next to a strand, for a function `k` without zero and for
its inverse: the difference of the two mixed products is the inverse of the factor of the strand
minus the factor. -/
theorem prod_take_mul_sub (k : C × Bool → K) (hk : ∀ x, k x ≠ 0) (r : List (C × Bool))
    (j : Fin r.length) :
    1 * ((r.take j).map k).prod * (1 * ((r.take (j + 1)).map fun x => (k x)⁻¹).prod) -
        1 * ((r.take (j + 1)).map k).prod * (1 * ((r.take j).map fun x => (k x)⁻¹).prod) =
      (k (r.get j))⁻¹ - k (r.get j) := by
  have h1 : ((r.take j).map fun x => (k x)⁻¹).prod = (((r.take j).map k).prod)⁻¹ := by
    rw [List.prod_inv, List.map_map]
    rfl
  have h2 : ((r.take j).map k).prod ≠ 0 := by
    refine List.prod_ne_zero fun h => ?_
    obtain ⟨x, -, hx⟩ := List.mem_map.1 h
    exact hk x hx
  rw [List.take_succ_eq_append_getElem j.isLt, List.map_append, List.map_append,
    List.prod_append, List.prod_append, h1]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
    List.get_eq_getElem]
  field_simp

/-- The amplitude of a sweep that begins with a cup coloured `V`, cut at a strand coloured `W`
and multiplied by `t V - (t V)⁻¹`, is `t W - (t W)⁻¹` times a number that does not depend on the
cut: the coefficient of the labelling without a mark `true` in the transfer of the labelling
without a mark `true` along the sweep after the cup. -/
theorem Sweep.cutAmplitude_cons_cup (t : C → Kˣ) {r : List (C × Bool)} {x y : C × Bool} (V : C)
    (S : Sweep C [(V, true), (V, false)] r) (S₂ : Sweep C r [x, y]) (j : Fin r.length) :
    ((t V : K) - ((t V)⁻¹ : Kˣ)) *
        Sweep.cutAmplitude t (Sweep.cons (SweepStep.cup V []) S) j S₂ =
      ((t (r.get j).1 : K) - ((t (r.get j).1)⁻¹ : Kˣ)) *
        S₂.op t (S.op t (Finsupp.single [false, false, false] 1)) [false, false, false] := by
  have hW := isStrandWeight_strandFactor (K := K) t
  have hW' := isStrandWeight_inv_strandFactor (K := K) t
  have h0 : Finsupp.single [false, false, false] (1 : K) ∈
      Finsupp.supported K K {u : List Bool | u.length = [(V, true), (V, false)].length + 1} :=
    Finsupp.single_mem_supported K _ rfl
  have hz := Sweep.op_mem_supported t S h0
  obtain ⟨y₁, y₂, hy₁, hy₂, hc⟩ := cutOp_wedge_wedge (strandFactor t)
    (fun x => (strandFactor t x)⁻¹) 1 1 r j.isLt hz
  have hb : ((strandFactor t (V, true))⁻¹ - strandFactor t (V, true)) •
      S.op t ((SweepStep.cup V []).op t (Finsupp.single [true] 1)) =
      wedge (strandFactor t) 1 r (wedge (fun x => (strandFactor t x)⁻¹) 1 r
        (S.op t (Finsupp.single [false, false, false] 1))) := by
    rw [← map_smul, SweepStep.op_cup_single_true,
      ← wedge_wedge_single_false (strandFactor t) (fun x => (strandFactor t x)⁻¹) V
        (hW.1 V) (hW'.1 V),
      Sweep.op_wedge hW S 1 (wedge_mem_supported _ 1 _ h0), Sweep.op_wedge hW' S 1 h0]
  have hd : ((strandFactor t (V, true))⁻¹ - strandFactor t (V, true)) *
      Sweep.cutAmplitude t (Sweep.cons (SweepStep.cup V []) S) j S₂ =
      ((strandFactor t (r.get j))⁻¹ - strandFactor t (r.get j)) *
        S₂.op t (S.op t (Finsupp.single [false, false, false] 1)) [false, false, false] := by
    rw [Sweep.cutAmplitude, Sweep.op, LinearMap.comp_apply, ← smul_eq_mul, ← Finsupp.smul_apply,
      ← map_smul, ← map_smul, hb, hc, map_add, map_add, map_smul, Sweep.op_wedge hW S₂ 1 hy₁,
      Sweep.op_wedge hW' S₂ 1 hy₂, Finsupp.add_apply, Finsupp.add_apply,
      wedge_apply_eq_zero _ _ _ _ (by simp), wedge_apply_eq_zero _ _ _ _ (by simp), add_zero,
      add_zero, Finsupp.smul_apply, smul_eq_mul,
      prod_take_mul_sub _ (strandFactor_ne_zero t) r j]
  rw [inv_strandFactor_sub, inv_strandFactor_sub] at hd
  linear_combination -hd

/-- The amplitude of a sweep to the row `(V₀, -), (V₀, +)` cut at a strand coloured `W`,
multiplied by `t V₀ - (t V₀)⁻¹`, is the amplitude of the sweep multiplied by
`t W - (t W)⁻¹`. -/
theorem Sweep.cutAmplitude_mul (t : C → Kˣ) {r : List (C × Bool)}
    {V₀ : C} (S₁ : Sweep C [] r) (S₂ : Sweep C r [(V₀, false), (V₀, true)])
    (h : ∀ V ∈ (S₁.append S₂).cups, (t V : K) - ((t V)⁻¹ : Kˣ) ≠ 0) (j : Fin r.length) :
    ((t V₀ : K) - ((t V₀)⁻¹ : Kˣ)) * Sweep.cutAmplitude t S₁ j S₂ =
      ((t (r.get j).1 : K) - ((t (r.get j).1)⁻¹ : Kˣ)) * Sweep.amplitude t (S₁.append S₂) := by
  cases S₁ with
  | nil => exact j.elim0
  | cons s S =>
    cases s with
    | cup V r₀ =>
      have hV : (t V : K) - ((t V)⁻¹ : Kˣ) ≠ 0 :=
        h V (by simp [Sweep.append, Sweep.cups, SweepStep.cups])
      have H1 := Sweep.cutAmplitude_cons_cup t V S S₂ j
      have H2 := Sweep.cutAmplitude_cons_cup t V (S.append S₂) (Sweep.nil _) ⟨0, by simp⟩
      simp only [Sweep.cutAmplitude, Sweep.op, Sweep.op_append, LinearMap.comp_apply,
        LinearMap.id_apply, cutOp_zero_apply, List.get_eq_getElem, List.getElem_cons_zero] at H2
      simp only [Sweep.amplitude, Sweep.append, Sweep.op, Sweep.op_append, LinearMap.comp_apply]
      apply mul_left_cancel₀ hV
      linear_combination ((t V₀ : K) - ((t V₀)⁻¹ : Kˣ)) * H1 -
        ((t (r.get j).1 : K) - ((t (r.get j).1)⁻¹ : Kˣ)) * H2

end RibbonDiagramB
