/-
The crossings of the nice model and the names of their quarters.
-/
import Canon.Lemmas.FloerAnalysis.HS.NiceModelProduct
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The quarters of the nice model

The crossings of the nice model are the eight of the core and two for every thin pair.  In a
positive crossing chart, the first family being the real axis, we name the regions of the four
quarters counterclockwise, `none` standing for a region with a basepoint.  In the core the sign
`true` tells the point below the axis of the pants and `upper` the half below it, so that the
corner equations of the core are those of domains from the first generator to the second; of a
thin pair `true` tells the point at which both bigons begin.

## Main results

* `FloerAnalysis.NiceModel.cornerEquations_iff`: the corner equations are those of the model.
* `FloerAnalysis.NiceModel.indexSum_eq`: Euler measures and means give the index of the model.
* `FloerAnalysis.NiceModel.ncard_quarter_eq`: every region has two or four corners.
-/

namespace FloerAnalysis.NiceModel

/-- The regions of the core without a basepoint. -/
inductive Region
  | capA | capB | capK | stripA | stripK | upper | lower
  deriving DecidableEq

open Region in
instance : Fintype Region :=
  ⟨{capA, capB, capK, stripA, stripK, upper, lower}, fun r => by cases r <;> decide⟩

/-- The four pairs of circles of the core that meet. -/
inductive Kind
  | p | q | e | f
  deriving DecidableEq

instance : Fintype Kind := ⟨{.p, .q, .e, .f}, fun k => by cases k <;> decide⟩

/-- The crossings of the model. -/
abbrev Crossing (ι : Type*) : Type _ := (Kind × Bool) ⊕ (ι × Bool)

/-- The regions of the model without a basepoint. -/
abbrev RegionName (ι : Type*) : Type _ := Region ⊕ (ι × Bool)

open Region in
/-- The quarters at the crossings of the core. -/
def coreQuarter : Kind × Bool → Fin 4 → Option Region
  | (.p, false) => ![some stripA, some capA, none, some lower]
  | (.p, true) => ![some upper, none, some capA, some stripA]
  | (.q, false) => ![some capB, none, some lower, none]
  | (.q, true) => ![none, some upper, none, some capB]
  | (.e, false) => ![none, some stripA, some lower, some stripK]
  | (.e, true) => ![some stripK, some upper, some stripA, none]
  | (.f, false) => ![none, some capK, some stripK, some lower]
  | (.f, true) => ![some upper, some stripK, some capK, none]

variable {ι : Type*}

/-- The quarters at the crossings of the model. -/
def modelQuarter : Crossing ι → Fin 4 → Option (RegionName ι)
  | .inl c, j => (coreQuarter c j).map .inl
  | .inr (l, true), j => ![some (.inr (l, true)), none, some (.inr (l, false)), none] j
  | .inr (l, false), j => ![none, some (.inr (l, true)), none, some (.inr (l, false))] j

/-- The circle of the first family through a crossing: in the core `true` is `A`. -/
def lowerIndex : Crossing ι → Bool ⊕ ι
  | .inl (.p, _) => .inl true
  | .inl (.e, _) => .inl true
  | .inl (.q, _) => .inl false
  | .inl (.f, _) => .inl false
  | .inr (l, _) => .inr l

/-- The circle of the second family through a crossing: in the core `true` is `K`. -/
def upperIndex : Crossing ι → Bool ⊕ ι
  | .inl (.p, _) => .inl false
  | .inl (.q, _) => .inl false
  | .inl (.e, _) => .inl true
  | .inl (.f, _) => .inl true
  | .inr (l, _) => .inr l

/-- The point of a generator on a circle of the first family. -/
def crossingAt (x : Gen × (ι → Bool)) : Bool ⊕ ι → Crossing ι
  | .inl true => if x.1.1 then .inl (.p, x.1.2.1) else .inl (.e, x.1.2.2)
  | .inl false => if x.1.1 then .inl (.f, x.1.2.2) else .inl (.q, x.1.2.1)
  | .inr l => .inr (l, x.2 l)

/-- The circle of the second family through the point of a generator on one of the first. -/
def pairing (x : Gen × (ι → Bool)) : Bool ⊕ ι → Bool ⊕ ι
  | .inl b => .inl (if x.1.1 then !b else b)
  | .inr l => .inr l

/-- The point on a circle lies on it. -/
theorem lowerIndex_crossingAt (x : Gen × (ι → Bool)) (k : Bool ⊕ ι) :
    lowerIndex (crossingAt x k) = k := by
  obtain ⟨⟨a, b, c⟩, s⟩ := x
  rcases k with (_ | _) | l <;> cases a <;> rfl

/-- The circle of the second family through the point on a circle. -/
theorem upperIndex_crossingAt (x : Gen × (ι → Bool)) (k : Bool ⊕ ι) :
    upperIndex (crossingAt x k) = pairing x k := by
  obtain ⟨⟨a, b, c⟩, s⟩ := x
  rcases k with (_ | _) | l <;> cases a <;> rfl

/-- The pairing of the circles is a bijection. -/
theorem bijective_pairing (x : Gen × (ι → Bool)) : Function.Bijective (pairing x) := by
  refine Function.Involutive.bijective fun k => ?_
  rcases k with b | l
  · cases h : x.1.1 <;> cases b <;> simp [pairing, h]
  · rfl

/-- Different generators differ at some circle. -/
theorem crossingAt_injective : Function.Injective (crossingAt (ι := ι)) := by
  rintro ⟨⟨a, b, c⟩, s⟩ ⟨⟨a', b', c'⟩, s'⟩ h
  have h1 := congrFun h (.inl true)
  have h2 := congrFun h (.inl false)
  have h3 : s = s' := funext fun l => by
    have := congrFun h (.inr l)
    simpa [crossingAt] using this
  cases a <;> cases a' <;> simp_all [crossingAt]

/-- A choice of a point on every circle, one on every circle of each family, is a generator. -/
theorem exists_eq_crossingAt {P : Bool ⊕ ι → Crossing ι} (hP : ∀ k, lowerIndex (P k) = k)
    (hinj : Function.Injective (upperIndex ∘ P)) : ∃ x, crossingAt x = P := by
  have hthin : ∀ l, ∃ s, P (.inr l) = .inr (l, s) := fun l => by
    rcases h : P (.inr l) with ⟨k, s⟩ | ⟨m, s⟩
    · have := hP (.inr l)
      rw [h] at this
      cases k <;> simp [lowerIndex] at this
    · have := hP (.inr l)
      rw [h] at this
      exact ⟨s, by simp_all [lowerIndex]⟩
  choose s hs using hthin
  have hA : ∃ b, P (.inl true) = .inl (.p, b) ∨ P (.inl true) = .inl (.e, b) := by
    rcases h : P (.inl true) with ⟨k, b⟩ | ⟨m, b⟩ <;> have := hP (.inl true) <;> rw [h] at this
    · cases k <;> simp [lowerIndex] at this ⊢
    · simp [lowerIndex] at this
  have hB : ∃ b, P (.inl false) = .inl (.q, b) ∨ P (.inl false) = .inl (.f, b) := by
    rcases h : P (.inl false) with ⟨k, b⟩ | ⟨m, b⟩ <;> have := hP (.inl false) <;> rw [h] at this
    · cases k <;> simp [lowerIndex] at this ⊢
    · simp [lowerIndex] at this
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hne := @hinj (.inl true) (.inl false)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · simp [ha, hb, upperIndex] at hne
  · exact ⟨(genPF a b, s), funext fun k => by
      rcases k with (_ | _) | l <;> simp [crossingAt, ha, hb, hs]⟩
  · exact ⟨(genQE b a, s), funext fun k => by
      rcases k with (_ | _) | l <;> simp [crossingAt, ha, hb, hs]⟩
  · simp [ha, hb, upperIndex] at hne

section Sums

variable [DecidableEq ι]

/-- The number of times a generator passes through a crossing. -/
def occurs (x : Gen × (ι → Bool)) (c : Crossing ι) : ℤ :=
  if crossingAt x (lowerIndex c) = c then 1 else 0

/-- The value in the quarter of a crossing. -/
def value (v : RegionName ι → ℤ) (c : Crossing ι) (j : Fin 4) : ℤ :=
  (modelQuarter c j).elim 0 v

/-- The coefficients of the model of an assignment of numbers to its regions. -/
def coeff (v : RegionName ι → ℤ) : Coeff × (ι → ℤ × ℤ) :=
  (⟨v (.inl .capA), v (.inl .capB), v (.inl .capK), v (.inl .stripA), v (.inl .stripK),
      v (.inl .upper), v (.inl .lower)⟩, fun l => (v (.inr (l, true)), v (.inr (l, false))))

/-- The assignment with given coefficients. -/
def ofCoeff (c : Coeff × (ι → ℤ × ℤ)) : RegionName ι → ℤ
  | .inl .capA => c.1.capA
  | .inl .capB => c.1.capB
  | .inl .capK => c.1.capK
  | .inl .stripA => c.1.stripA
  | .inl .stripK => c.1.stripK
  | .inl .upper => c.1.upper
  | .inl .lower => c.1.lower
  | .inr (l, s) => if s then (c.2 l).1 else (c.2 l).2

omit [DecidableEq ι] in
/-- The coefficients of the assignment with given coefficients. -/
theorem coeff_ofCoeff (c : Coeff × (ι → ℤ × ℤ)) : coeff (ofCoeff c) = c := rfl

omit [DecidableEq ι] in
/-- The assignment is determined by its coefficients. -/
theorem ofCoeff_coeff (v : RegionName ι → ℤ) : ofCoeff (coeff v) = v := by
  funext n
  rcases n with r | ⟨l, s⟩
  · cases r <;> rfl
  · cases s <;> rfl

/-- The alternating sum of the quarters at a crossing. -/
def alternating (v : RegionName ι → ℤ) (c : Crossing ι) : ℤ :=
  value v c 0 - value v c 1 + value v c 2 - value v c 3

/-- The corner equations of an assignment are those of the model. -/
theorem cornerEquations_iff (v : RegionName ι → ℤ) (x y : Gen × (ι → Bool)) :
    (∀ c, alternating v c = occurs x c - occurs y c) ↔
      IsCoreDomain x.1 y.1 (coeff v).1 ∧ ∀ l, IsThinDomain (x.2 l) (y.2 l) ((coeff v).2 l) := by
  obtain ⟨g, s⟩ := x
  obtain ⟨g', s'⟩ := y
  have hP : ∀ (g : Gen) (s : ι → Bool) (b : Bool),
      occurs (g, s) (.inl (.p, b)) = atP g b ∧ occurs (g, s) (.inl (.q, b)) = atQ g b ∧
      occurs (g, s) (.inl (.e, b)) = atE g b ∧ occurs (g, s) (.inl (.f, b)) = atF g b := by
    rintro ⟨a, b, c⟩ s d
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [occurs, crossingAt, lowerIndex, atP, atQ, atE, atF]
  simp only [Sum.forall, Prod.forall, Bool.forall_bool, IsCoreDomain, IsThinDomain]
  constructor
  · rintro ⟨hc, ht⟩
    obtain ⟨hp0, hp1⟩ := hc .p
    obtain ⟨hq0, hq1⟩ := hc .q
    obtain ⟨he0, he1⟩ := hc .e
    obtain ⟨hf0, hf1⟩ := hc .f
    simp [alternating, value, modelQuarter, coreQuarter, hP] at hp0 hp1 hq0 hq1 he0 he1 hf0 hf1
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun l => ?_⟩ <;> simp only [coeff]
    all_goals try omega
    obtain ⟨-, h⟩ := ht l
    simp [alternating, value, modelQuarter, occurs, crossingAt, lowerIndex] at h
    exact h
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, ht⟩
    simp only [coeff] at h1 h2 h3 h4 h5 h6 h7 h8 ht
    refine ⟨fun k => ?_, fun l => ?_⟩
    · cases k <;> refine ⟨?_, ?_⟩ <;>
        simp [alternating, value, modelQuarter, coreQuarter, hP] <;> omega
    · have h := ht l
      constructor <;> simp [alternating, value, modelQuarter, occurs, crossingAt, lowerIndex] <;>
        cases hs : s l <;> cases hs' : s' l <;> simp [hs, hs'] at h ⊢ <;> omega

/-- The number of corners of a region. -/
def cornerNumber : RegionName ι → ℕ
  | .inl .capA => 2
  | .inl .capB => 2
  | .inl .capK => 2
  | .inl .stripA => 4
  | .inl .stripK => 4
  | .inl .upper => 4
  | .inl .lower => 4
  | .inr _ => 2

/-- Every region has two or four corners. -/
theorem ncard_quarter_eq (n : RegionName ι) :
    {e : Crossing ι × Fin 4 | modelQuarter e.1 e.2 = some n}.ncard = cornerNumber n := by
  rcases n with r | ⟨l, s⟩
  · have hset : {e : Crossing ι × Fin 4 | modelQuarter e.1 e.2 = some (.inl r)} =
        ↑(((Finset.univ : Finset ((Kind × Bool) × Fin 4)).filter
          fun e => coreQuarter e.1 e.2 = some r).image fun e => ((.inl e.1 : Crossing ι), e.2)) := by
      ext ⟨c, j⟩
      rcases c with c | ⟨m, t⟩
      · simp [modelQuarter]
      · cases t <;> fin_cases j <;> simp [modelQuarter]
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _
      (fun a b h => by simpa [Prod.ext_iff] using h)]
    cases r <;> rfl
  · have hset : {e : Crossing ι × Fin 4 | modelQuarter e.1 e.2 = some (.inr (l, s))} =
        {(.inr (l, true), if s then 0 else 2), (.inr (l, false), if s then 1 else 3)} := by
      ext ⟨c, j⟩
      rcases c with ⟨k, t⟩ | ⟨m, t⟩
      · cases h : coreQuarter (k, t) j <;> simp [modelQuarter, h]
      · cases s <;> cases t <;> fin_cases j <;> simp [modelQuarter, eq_comm]
    rw [hset, Set.ncard_pair (by simp), cornerNumber]

variable [Fintype ι]

omit [DecidableEq ι] in
/-- Euler measures of the regions and means at the points of the two generators give a quarter of
the index form of the model. -/
theorem indexSum_eq (v : RegionName ι → ℤ) (x y : Gen × (ι → Bool)) :
    (∑ n, (v n : ℚ) * (1 - (cornerNumber n : ℚ) / 4)) +
        (∑ k, ((∑ j, value v (crossingAt x k) j : ℤ) : ℚ) / 4) +
        ∑ k, ((∑ j, value v (crossingAt y k) j : ℤ) : ℚ) / 4 =
      ((indexFour x.1 y.1 (coeff v).1 + ∑ l, thinIndex ((coeff v).2 l) : ℤ) : ℚ) / 4 := by
  have huniv : (Finset.univ : Finset Region) =
      {.capA, .capB, .capK, .stripA, .stripK, .upper, .lower} := by decide
  have hthin : ∀ (g : Gen) (s : ι → Bool) l,
      (∑ j, value v (crossingAt (g, s) (.inr l)) j) = v (.inr (l, true)) + v (.inr (l, false)) := by
    intro g s l
    cases h : s l <;> simp [Fin.sum_univ_four, value, crossingAt, modelQuarter, h]
  have hcore : ∀ (g : Gen) (s : ι → Bool),
      (∑ b : Bool, ((∑ j, value v (crossingAt (g, s) (.inl b)) j : ℤ) : ℚ) / 4) =
        (pointSum g (coeff v).1 : ℚ) / 4 := by
    rintro ⟨a, b, c⟩ s
    cases a <;> cases b <;> cases c <;>
      simp [Fin.sum_univ_four, value, crossingAt, modelQuarter, coreQuarter,
        pointSum, coeff] <;> ring
  obtain ⟨g, s⟩ := x
  obtain ⟨g', s'⟩ := y
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, hcore, hthin, huniv,
    indexFour, thinIndex]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton]
  simp only [coeff, cornerNumber]
  push_cast
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

end Sums

end FloerAnalysis.NiceModel
