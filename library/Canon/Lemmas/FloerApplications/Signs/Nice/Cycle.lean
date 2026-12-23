/-
The cycles over the integers of the nice model of a handleslide.
-/
import Canon.Lemmas.FloerApplications.Signs.Nice.Table
import Canon.Lemmas.FloerAnalysis.HS.NiceModelRank
import Canon.Lemmas.FloerAnalysis.HS.NiceModelTable
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Int.Order.Units

/-!
# The cycles of the nice model over the integers

In the nice model of a handleslide every rigid disc is a bigon or a square, so each domain of
index one counts with a sign.  Let the signs of the two ways of breaking each class of index two
cancel.  If moreover two domains between the same generators have opposite signs and the four
domains between the generators next to the top ones have sign one, at every position of the thin
pairs each of the four cycles modulo two of the core lifts to a cycle, with coefficients `1` and
`-1`.  One change of the signs by the parities of the coefficients on `stripA`, on `capB` and on one
bigon of every thin pair gives any signs these two properties.  The cycles are as many as the
generators before the slide, which is what an annulus count would give (Ozsváth and Szabó,
Proposition 9.4).

## Main results

* `FarFloer.Signs.exists_niceCycle`: the cycles of given signs.
* `FarFloer.Signs.exists_niceCycles`: the twist and the cycles.
-/

open FloerAnalysis FloerAnalysis.NiceModel

namespace FarFloer.Signs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 100000 in
/-- The domains of index one out of the generators of the four cycles of the core. -/
theorem indexOne_cycles (g : Gen) :
    indexOne (genPF true true) g =
        (if g = genPF true false then {⟨0, 0, 1, 0, 0, 0, 0⟩} else
          if g = genPF false true then {⟨1, 0, 0, 0, 0, 0, 0⟩} else
            if g = genQE true true then {⟨0, 0, 0, 0, 0, 1, 0⟩} else ∅) ∧
      indexOne (genQE false true) g =
        (if g = genPF true false then {⟨0, 0, 0, 1, 0, 0, 1⟩} else
          if g = genPF false true then {⟨0, 0, 0, 0, 1, 0, 1⟩} else
            if g = genQE true true then {⟨0, 1, 0, 0, 0, 0, 0⟩} else
              if g = genQE false false then {⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨1, 0, 0, 1, 0, 0, 0⟩}
              else ∅) ∧
      indexOne (genQE true true) g =
        (if g = genQE true false then {⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨1, 0, 0, 1, 0, 0, 0⟩} else ∅) ∧
      indexOne (genPF false true) g =
        (if g = genPF false false then {⟨0, 0, 1, 0, 0, 0, 0⟩} else
          if g = genQE true false then {⟨0, 0, 0, 1, 0, 1, 0⟩} else ∅) ∧
      indexOne (genQE false false) g =
        (if g = genPF false false then {⟨0, 0, 0, 0, 0, 0, 1⟩} else
          if g = genQE true false then {⟨0, 1, 0, 0, 0, 0, 0⟩} else ∅) ∧
      indexOne (genPF false false) g = ∅ := by
  simp only [indexOne_eq]
  revert g
  decide +kernel

set_option maxRecDepth 100000 in
/-- Two domains of index one of the core between the same generators are those of one pair. -/
theorem core_bigons : ∀ g g', ∀ c ∈ indexOne g g', ∀ c' ∈ indexOne g g', c ≠ c' →
    ∃ b, g = genQE b true ∧ g' = genQE b false ∧
      (c = ⟨0, 0, 1, 0, 1, 0, 0⟩ ∧ c' = ⟨1, 0, 0, 1, 0, 0, 0⟩ ∨
        c = ⟨1, 0, 0, 1, 0, 0, 0⟩ ∧ c' = ⟨0, 0, 1, 0, 1, 0, 0⟩) := by
  simp only [indexOne_eq]
  decide +kernel

/-- A unit is odd. -/
theorem cast_unit_eq_one (u : ℤˣ) : ((u : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

omit [Fintype ι] [DecidableEq ι] in
/-- Sums of domains agree when the sums of their coefficients do. -/
theorem ofCoeff_add_eq {c c' d d' : Coeff}
    (h : [c.capA + c'.capA, c.capB + c'.capB, c.capK + c'.capK, c.stripA + c'.stripA,
        c.stripK + c'.stripK, c.upper + c'.upper, c.lower + c'.lower] =
      [d.capA + d'.capA, d.capB + d'.capB, d.capK + d'.capK, d.stripA + d'.stripA,
        d.stripK + d'.stripK, d.upper + d'.upper, d.lower + d'.lower])
    {v v' w w' : ι → ℤ × ℤ} (hv : v + v' = w + w') :
    ofCoeff (c, v) + ofCoeff (c', v') = ofCoeff (d, w) + ofCoeff (d', w') := by
  simp only [List.cons.injEq, and_true] at h
  funext n
  rcases n with r | ⟨l, s⟩
  · cases r <;> simp [ofCoeff, h]
  · have := congrFun hv l
    simp only [Pi.add_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at this
    cases s <;> simp [ofCoeff, this]

/-- Signs are opposite on any two domains between the same generators if they are so on the pair
of the core and on the two bigons of every thin pair. -/
theorem forall_bigons {A : Type*} [InvolutiveNeg A]
    {σ : Gen × (ι → Bool) → Gen × (ι → Bool) → Coeff × (ι → ℤ × ℤ) → A}
    (hcore : ∀ b s, σ (genQE b true, s) (genQE b false, s) (⟨0, 0, 1, 0, 1, 0, 0⟩, 0) =
      -σ (genQE b true, s) (genQE b false, s) (⟨1, 0, 0, 1, 0, 0, 0⟩, 0))
    (hthin : ∀ g s l, s l = true → σ (g, s) (g, Function.update s l false)
        (⟨0, 0, 0, 0, 0, 0, 0⟩, Pi.single l (1, 0)) =
      -σ (g, s) (g, Function.update s l false) (⟨0, 0, 0, 0, 0, 0, 0⟩, Pi.single l (0, 1)))
    (x y : Gen × (ι → Bool)) (c c' : Coeff × (ι → ℤ × ℤ)) (h : IsIndexOne x y c)
    (h' : IsIndexOne x y c') (hne : c ≠ c') : σ x y c = -σ x y c' := by
  obtain ⟨g, s⟩ := x
  obtain ⟨g', s'⟩ := y
  obtain ⟨d, v⟩ := c
  obtain ⟨d', v'⟩ := c'
  rcases (isIndexOne_iff _ _ _).1 h with ⟨rfl, hd, rfl⟩ | ⟨rfl, rfl, l, hl, hl', hr, i, rfl⟩ <;>
    rcases (isIndexOne_iff _ _ _).1 h' with ⟨e, hd', e'⟩ | ⟨-, e, m, hm, hm', -, j, e'⟩
  · obtain rfl : v' = 0 := e'
    obtain ⟨b, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      core_bigons g g' d hd d' hd' fun e => hne (by rw [e])
    exacts [hcore b s, by rw [hcore b s, neg_neg]]
  · exact absurd (hm.symm.trans hm') (by simp)
  · obtain rfl : s = s' := e
    exact absurd (hl.symm.trans hl') (by simp)
  · obtain rfl : d' = _ := e
    obtain rfl : v' = _ := e'
    obtain rfl : m = l := by
      by_contra hml
      exact absurd (hm.symm.trans ((hr m hml).trans hm')) (by simp)
    obtain rfl : s' = Function.update s m false := funext fun n => by
      rcases eq_or_ne n m with rfl | hn
      exacts [by simpa using hm', by simpa [hn] using (hr n hn).symm]
    cases i <;> cases j
    exacts [absurd rfl hne, by simpa [neg_eq_iff_eq_neg] using (hthin g s m hm).symm,
      by simpa using hthin g s m hm, absurd rfl hne]

/-- The entry of the differential of the nice model with given signs: their sum over the domains
of index one. -/
noncomputable def niceEntry
    (σ : Gen × (ι → Bool) → Gen × (ι → Bool) → Coeff × (ι → ℤ × ℤ) → ℤˣ)
    (x y : Gen × (ι → Bool)) : ℤ :=
  ∑ᶠ c ∈ {c | IsIndexOne x y c}, (σ x y c : ℤ)

variable {σ : Gen × (ι → Bool) → Gen × (ι → Bool) → Coeff × (ι → ℤ × ℤ) → ℤˣ}

omit [DecidableEq ι] in
/-- At one position of the thin pairs the domains are those of the core. -/
theorem niceEntry_core (g g' : Gen) (s : ι → Bool) :
    niceEntry σ (g, s) (g', s) = ∑ d ∈ indexOne g g', (σ (g, s) (g', s) (d, 0) : ℤ) := by
  classical
  rw [← Finset.sum_image (s := indexOne g g') (g := fun d => (d, (0 : ι → ℤ × ℤ)))
    (f := fun c => (σ (g, s) (g', s) c : ℤ)) fun p _ q _ h => congrArg Prod.fst h]
  refine finsum_mem_eq_sum_of_inter_support_eq _ (congrArg (· ∩ _) (Set.ext fun d => ?_))
  simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, isIndexOne_iff]
  refine ⟨fun h => ?_, fun ⟨d', hd', e⟩ => e ▸ .inl ⟨trivial, hd', rfl⟩⟩
  rcases h with ⟨-, h', h0⟩ | ⟨-, -, l, hl, hl', -⟩
  exacts [⟨d.1, h', Prod.ext rfl h0.symm⟩, absurd (hl.symm.trans hl') (by simp)]

/-- The two bigons of a thin pair cancel, so the entries are zero between two positions. -/
theorem niceEntry_eq_zero
    (hσ : ∀ x y c c', IsIndexOne x y c → IsIndexOne x y c' → c ≠ c' → σ x y c = -σ x y c')
    (g g' : Gen) {s s' : ι → Bool} (hs : s ≠ s') : niceEntry σ (g, s) (g', s') = 0 := by
  rcases Set.eq_empty_or_nonempty {c | IsIndexOne (g, s) (g', s') c} with h | ⟨c, hc⟩
  · rw [niceEntry, h, finsum_mem_empty]
  rcases (isIndexOne_iff _ _ _).1 hc with ⟨h, -⟩ | ⟨rfl, -, l, hl, hl', hr, -⟩
  · exact absurd h hs
  have hset : {c | IsIndexOne (g, s) (g, s') c} = {(⟨0, 0, 0, 0, 0, 0, 0⟩, Pi.single l (1, 0)),
      (⟨0, 0, 0, 0, 0, 0, 0⟩, Pi.single l (0, 1))} := by
    ext d
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases (isIndexOne_iff _ _ _).1 h with ⟨h', -⟩ | ⟨-, h0, m, hm, hm', -, i, hi⟩
      · exact absurd h' hs
      · obtain rfl : m = l := by
          by_contra hml
          exact absurd (hm.symm.trans ((hr m hml).trans hm')) (by simp)
        cases i
        exacts [.inr (Prod.ext h0 hi), .inl (Prod.ext h0 hi)]
    · rcases h with rfl | rfl
      exacts [(isIndexOne_iff _ _ _).2 (.inr ⟨rfl, rfl, l, hl, hl', hr, true, rfl⟩),
        (isIndexOne_iff _ _ _).2 (.inr ⟨rfl, rfl, l, hl, hl', hr, false, rfl⟩)]
  have hne : ((⟨0, 0, 0, 0, 0, 0, 0⟩, Pi.single l (1, 0)) : Coeff × (ι → ℤ × ℤ)) ≠
      (⟨0, 0, 0, 0, 0, 0, 0⟩, Pi.single l (0, 1)) := fun h => by
    simpa using congrFun (congrArg Prod.snd h) l
  rw [niceEntry, hset, finsum_mem_pair hne,
    hσ _ _ _ _ (hset.ge (.inl rfl)) (hset.ge (.inr rfl)) hne]
  simp

/-- The entries reduce to the matrix of the core. -/
theorem cast_niceEntry (x y : Gen × (ι → Bool)) :
    (niceEntry σ x y : ZMod 2) = if x.2 = y.2 then matrix x.1 y.1 else 0 := by
  obtain ⟨hfin, hcard⟩ := natCast_card_isIndexOne x y
  have := hfin.fintype
  rw [← hcard, show Nat.card {c : Coeff × (ι → ℤ × ℤ) // IsIndexOne x y c} =
    {c | IsIndexOne x y c}.ncard from rfl, Set.ncard_eq_toFinset_card' _, niceEntry,
    finsum_mem_eq_toFinset_sum, Int.cast_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [cast_unit_eq_one, Nat.cast_one]

/-- The relations of the core make signs cancel along the four cycles. -/
theorem core_cancellations {a b c a' b' c' g₁ e₁ e₂ w w' x₁ x₃ h : ℤˣ}
    (r₁ : a * w = -(c * e₁)) (r₂ : b * w' = -(c * e₂)) (r₃ : a' * w = -(b' * w'))
    (r₄ : c' * e₁ = -(g₁ * h)) (r₅ : b' * x₁ = -(g₁ * x₃)) (he : e₁ = -e₂)
    (hs : a * c * (a' * c') = 1) :
    b = a * a' * b' ∧ c = a * a' * c' ∧ w' = x₁ * x₃ * h := by
  have cancel : ∀ {p q r : ℤˣ}, p * q = r → q = p * r := by decide +kernel
  obtain rfl := cancel r₁
  obtain rfl := cancel r₂
  subst he
  revert a b c a' b' c' g₁ e₂ x₁ x₃ h
  decide +kernel

/-- **The cycles of given signs.**  Let the signs of two decompositions of a domain of index two
cancel, let two domains between the same generators have opposite signs, and let the four domains
from the cycle of top degree to the next two generators have sign one together.  Then at every
position of the thin pairs each cycle modulo two of the core lifts. -/
theorem exists_niceCycle
    (hsq : ∀ x m m' z c c' e e', IsIndexOne x m c → IsIndexOne m z c' → IsIndexOne x m' e →
      IsIndexOne m' z e' → ofCoeff c + ofCoeff c' = ofCoeff e + ofCoeff e' →
      (m, c) ≠ (m', e) → σ x m c * σ m z c' = -(σ x m' e * σ m' z e'))
    (hbigons : ∀ x y c c', IsIndexOne x y c → IsIndexOne x y c' → c ≠ c' → σ x y c = -σ x y c')
    (htop : ∀ s, σ (genPF true true, s) (genPF true false, s) (⟨0, 0, 1, 0, 0, 0, 0⟩, 0) *
      σ (genPF true true, s) (genQE true true, s) (⟨0, 0, 0, 0, 0, 1, 0⟩, 0) *
      (σ (genQE false true, s) (genPF true false, s) (⟨0, 0, 0, 1, 0, 0, 1⟩, 0) *
        σ (genQE false true, s) (genQE true true, s) (⟨0, 1, 0, 0, 0, 0, 0⟩, 0)) = 1)
    (s : ι → Bool) (i : Fin 4) : ∃ co : Gen → ℤ,
      (∀ g, (co g : ZMod 2) = if g ∈ cycleSupport i then 1 else 0) ∧
        ∀ y, ∑ g, co g * niceEntry σ (g, s) y = 0 := by
  let C : Gen → Gen → Coeff → ℤˣ := fun g g' d => σ (g, s) (g', s) (d, 0)
  have mem : ∀ {g g' : Gen} {d : Coeff}, d ∈ indexOne g g' →
      IsIndexOne (g, s) (g', s) (d, 0) := fun hd => (isIndexOne_iff _ _ _).2 (.inl ⟨rfl, hd, rfl⟩)
  have rel : ∀ {g m m' h : Gen} {c c' e e' : Coeff}, c ∈ indexOne g m → c' ∈ indexOne m h →
      e ∈ indexOne g m' → e' ∈ indexOne m' h →
      [c.capA + c'.capA, c.capB + c'.capB, c.capK + c'.capK, c.stripA + c'.stripA,
        c.stripK + c'.stripK, c.upper + c'.upper, c.lower + c'.lower] =
      [e.capA + e'.capA, e.capB + e'.capB, e.capK + e'.capK, e.stripA + e'.stripA,
        e.stripK + e'.stripK, e.upper + e'.upper, e.lower + e'.lower] → (m, c) ≠ (m', e) →
      C g m c * C m h c' = -(C g m' e * C m' h e') := fun hc hc' he he' hsum hne =>
    hsq _ _ _ _ _ _ _ _ (mem hc) (mem hc') (mem he) (mem he') (ofCoeff_add_eq hsum rfl)
      fun h => hne (by simpa using h)
  -- the coefficients
  let a : Coeff := ⟨0, 0, 1, 0, 0, 0, 0⟩
  let b : Coeff := ⟨1, 0, 0, 0, 0, 0, 0⟩
  let c : Coeff := ⟨0, 0, 0, 0, 0, 1, 0⟩
  let a' : Coeff := ⟨0, 0, 0, 1, 0, 0, 1⟩
  let b' : Coeff := ⟨0, 0, 0, 0, 1, 0, 1⟩
  let c' : Coeff := ⟨0, 1, 0, 0, 0, 0, 0⟩
  let g₁ : Coeff := ⟨0, 0, 1, 0, 1, 0, 0⟩
  let g₂ : Coeff := ⟨1, 0, 0, 1, 0, 0, 0⟩
  let w : Coeff := ⟨0, 0, 0, 0, 1, 1, 0⟩
  let w' : Coeff := ⟨0, 0, 0, 1, 0, 1, 0⟩
  let x₃ : Coeff := ⟨0, 0, 0, 0, 0, 0, 1⟩
  have mA : a ∈ indexOne (genPF true true) (genPF true false) := by decide +kernel
  have mB : b ∈ indexOne (genPF true true) (genPF false true) := by decide +kernel
  have mC : c ∈ indexOne (genPF true true) (genQE true true) := by decide +kernel
  have mA' : a' ∈ indexOne (genQE false true) (genPF true false) := by decide +kernel
  have mB' : b' ∈ indexOne (genQE false true) (genPF false true) := by decide +kernel
  have mC' : c' ∈ indexOne (genQE false true) (genQE true true) := by decide +kernel
  have mG₁ : g₁ ∈ indexOne (genQE false true) (genQE false false) := by decide +kernel
  have mG₂ : g₂ ∈ indexOne (genQE false true) (genQE false false) := by decide +kernel
  have mE₁ : g₁ ∈ indexOne (genQE true true) (genQE true false) := by decide +kernel
  have mE₂ : g₂ ∈ indexOne (genQE true true) (genQE true false) := by decide +kernel
  have mW : w ∈ indexOne (genPF true false) (genQE true false) := by decide +kernel
  have mW' : w' ∈ indexOne (genPF false true) (genQE true false) := by decide +kernel
  have mH : c' ∈ indexOne (genQE false false) (genQE true false) := by decide +kernel
  have mX₁ : a ∈ indexOne (genPF false true) (genPF false false) := by decide +kernel
  have mX₃ : x₃ ∈ indexOne (genQE false false) (genPF false false) := by decide +kernel
  have kG : C (genQE false true) (genQE false false) g₁ =
      -C (genQE false true) (genQE false false) g₂ :=
    hbigons _ _ _ _ (mem mG₁) (mem mG₂) (by simp [g₁, g₂])
  have kE : C (genQE true true) (genQE true false) g₁ =
      -C (genQE true true) (genQE true false) g₂ :=
    hbigons _ _ _ _ (mem mE₁) (mem mE₂) (by simp [g₁, g₂])
  obtain ⟨kB, kC, kW⟩ := core_cancellations
    (rel mA mW mC mE₁ rfl (by decide)) (rel mB mW' mC mE₂ rfl (by decide))
    (rel mA' mW mB' mW' rfl (by decide)) (rel mC' mE₁ mG₁ mH rfl (by decide))
    (rel mB' mX₁ mG₁ mX₃ rfl (by decide)) kE (htop s)
  have cast : ∀ {p q k : ℤˣ}, p = k * q → (p : ℤ) = k * q := fun h => by rw [h, Units.val_mul]
  have pair : ∀ {g g' : Gen}, C g g' g₁ = -C g g' g₂ →
      ∑ d ∈ ({g₁, g₂} : Finset Coeff), (C g g' d : ℤ) = 0 := fun h => by
    rw [Finset.sum_pair (by decide), h, Units.val_neg, neg_add_cancel]
  -- one and two generators
  have one : ∀ {p : Gen} {i : Fin 4}, cycleSupport i = {p} →
      (∀ g', niceEntry σ (p, s) (g', s) = 0) → ∃ co : Gen → ℤ,
      (∀ g, (co g : ZMod 2) = if g ∈ cycleSupport i then 1 else 0) ∧
        ∀ y, ∑ g, co g * niceEntry σ (g, s) y = 0 := by
    intro p i hi hcol
    refine ⟨fun g => if g = p then 1 else 0, fun g => by rw [hi]; by_cases h : g = p <;> simp [h],
      fun ⟨g', s'⟩ => ?_⟩
    rw [Fintype.sum_eq_single p fun g hg => by simp [hg]]
    simp only [if_true, one_mul]
    rcases eq_or_ne s s' with rfl | hs
    exacts [hcol g', niceEntry_eq_zero hbigons _ _ hs]
  have two : ∀ {p q : Gen} {i : Fin 4} (k : ℤˣ), p ≠ q → cycleSupport i = {p, q} →
      (∀ g', niceEntry σ (p, s) (g', s) = k * niceEntry σ (q, s) (g', s)) → ∃ co : Gen → ℤ,
      (∀ g, (co g : ZMod 2) = if g ∈ cycleSupport i then 1 else 0) ∧
        ∀ y, ∑ g, co g * niceEntry σ (g, s) y = 0 := by
    intro p q i k hpq hi hcol
    refine ⟨fun g => if g = p then 1 else if g = q then -k else 0, fun g => ?_,
      fun ⟨g', s'⟩ => ?_⟩
    · rw [hi]
      by_cases h : g = p <;> by_cases h' : g = q <;> simp [h, h', hpq.symm, cast_unit_eq_one]
    · rw [Fintype.sum_eq_add p q hpq fun g hg => by simp [hg.1, hg.2]]
      rcases eq_or_ne s s' with rfl | hs
      · simp [hcol g', hpq.symm]
      · simp [niceEntry_eq_zero hbigons _ _ hs]
  fin_cases i
  · refine two (p := genPF true true) (q := genQE false true)
      (C (genPF true true) (genPF true false) a * C (genQE false true) (genPF true false) a')
      (by decide) rfl fun g' => ?_
    rw [niceEntry_core, niceEntry_core, (indexOne_cycles g').1, (indexOne_cycles g').2.1]
    split_ifs with h₁ h₂ h₃ h₄
    · subst h₁
      simp only [Finset.sum_singleton]
      exact cast (by rw [mul_assoc, Int.units_mul_self, mul_one])
    · subst h₂
      simp only [Finset.sum_singleton]
      exact cast kB
    · subst h₃
      simp only [Finset.sum_singleton]
      exact cast kC
    · subst h₄
      rw [Finset.sum_empty, pair kG, mul_zero]
    · simp
  · refine one (p := genQE true true) rfl fun g' => ?_
    rw [niceEntry_core, (indexOne_cycles g').2.2.1]
    split_ifs with h
    · subst h
      exact pair kE
    · simp
  · refine two (p := genPF false true) (q := genQE false false)
      (C (genPF false true) (genPF false false) a * C (genQE false false) (genPF false false) x₃)
      (by decide) rfl fun g' => ?_
    rw [niceEntry_core, niceEntry_core, (indexOne_cycles g').2.2.2.1,
      (indexOne_cycles g').2.2.2.2.1]
    split_ifs with h₁ h₂
    · subst h₁
      simp only [Finset.sum_singleton]
      exact cast (by rw [mul_assoc, Int.units_mul_self, mul_one])
    · subst h₂
      simp only [Finset.sum_singleton]
      exact cast kW
    · simp
  · refine one (p := genPF false false) rfl fun g' => ?_
    rw [niceEntry_core, (indexOne_cycles g').2.2.2.2.2, Finset.sum_empty]

/-- **The cycles.**  For some signs `sA`, `sB`, `t l` the signs changed by them to the powers of
the coefficients on `stripA`, `capB` and the bigons `(l, true)` give, at every position of the
thin pairs, a lift with coefficients `1` and `-1` of each cycle modulo two of the core. -/
theorem exists_niceCycles
    (hsq : ∀ x m m' z c c' e e', IsIndexOne x m c → IsIndexOne m z c' → IsIndexOne x m' e →
      IsIndexOne m' z e' → ofCoeff c + ofCoeff c' = ofCoeff e + ofCoeff e' →
      (m, c) ≠ (m', e) → σ x m c * σ m z c' = -(σ x m' e * σ m' z e')) :
    ∃ (sA sB : ℤˣ) (t : ι → ℤˣ), ∀ (s : ι → Bool) (i : Fin 4), ∃ co : Gen → ℤ,
      (∀ g, (co g : ZMod 2) = if g ∈ cycleSupport i then 1 else 0) ∧
        ∀ y, ∑ g, co g * niceEntry (fun x y c =>
          sA ^ c.1.stripA * sB ^ c.1.capB * (∏ l, t l ^ (c.2 l).1) * σ x y c) (g, s) y = 0 := by
  classical
  set top : ι → Bool := fun _ => true
  have core : ∀ (g g' : Gen) (s : ι → Bool) (c : Coeff), c ∈ indexOne g g' →
      IsIndexOne (g, s) (g', s) (c, 0) := fun g g' s c hc =>
    (isIndexOne_iff _ _ _).2 (.inl ⟨rfl, hc, rfl⟩)
  set low : (ι → Bool) → ι → ι → Bool := fun s l => Function.update s l false
  set v : ι → Bool → ι → ℤ × ℤ := fun l b => Pi.single l (if b then ((1 : ℤ), (0 : ℤ)) else (0, 1))
  have thin : ∀ (g : Gen) (s : ι → Bool) (l : ι) (b : Bool), s l = true →
      IsIndexOne (g, s) (g, low s l) (⟨0, 0, 0, 0, 0, 0, 0⟩, v l b) :=
    fun g s l b hl => (isIndexOne_iff _ _ _).2 (.inr ⟨rfl, rfl, l, hl, by simp [low],
      fun m hm => by simp [low, Function.update_of_ne hm], b, rfl⟩)
  set C : (ι → Bool) → Gen → Gen → Coeff → ℤˣ := fun s g g' c => σ (g, s) (g', s) (c, 0)
  set T : (ι → Bool) → Gen → ι → Bool → ℤˣ := fun s g l b =>
    σ (g, s) (g, low s l) (⟨0, 0, 0, 0, 0, 0, 0⟩, v l b)
  -- a thin bigon against a domain of the core
  have pair : ∀ {g g' : Gen} {c : Coeff}, c ∈ indexOne g g' → ∀ {s l}, s l = true → ∀ b,
      T s g l b * C (low s l) g g' c = -(C s g g' c * T s g' l b) := by
    intro g g' c hc s l hl b
    refine hsq _ _ _ _ _ _ _ _ (thin g s l b hl) (core g g' _ c hc) (core g g' s c hc)
      (thin g' s l b hl) (ofCoeff_add_eq (by simp) (by simp)) fun h => ?_
    have := congrFun (congrArg Prod.snd (congrArg Prod.fst h)) l
    simp [low, hl] at this
  -- what is kept when a thin pair changes is kept everywhere
  have const : ∀ Φ : (ι → Bool) → ℤˣ, (∀ s l, s l = true → Φ (low s l) = Φ s) →
      ∀ s, Φ s = Φ top := by
    intro Φ hΦ
    have main : ∀ F : Finset ι, Φ (fun l => decide (l ∉ F)) = Φ top := by
      intro F
      induction F using Finset.induction_on with
      | empty => exact congrArg Φ (funext fun l => by simp [top])
      | insert m F hm ih =>
        rw [← ih, ← hΦ (fun l => decide (l ∉ F)) m (by simp [hm])]
        refine congrArg Φ (funext fun l => ?_)
        rcases eq_or_ne l m with rfl | hl <;> simp [low, *]
    intro s
    rw [← main (Finset.univ.filter fun l => s l = false)]
    exact congrArg Φ (funext fun l => by cases h : s l <;> simp [h])
  have neg₂ : ∀ p q r p' q' r' : ℤˣ, p = p' → r = r' →
      -(p * q * r) * -(p' * q' * r') = q * q' := by decide +kernel
  have neg₄ : ∀ p q r s A B A' B' : ℤˣ,
      -(p * A * r) * -(p * B * s) * (-(q * A' * r) * -(q * B' * s)) = A * B * (A' * B') := by
    decide +kernel
  have flip : ∀ {g g' : Gen} {c : Coeff}, c ∈ indexOne g g' → ∀ {s l}, s l = true →
      C (low s l) g g' c = -(T s g l true * C s g g' c * T s g' l true) := by
    intro g g' c hc s l hl
    rw [mul_assoc, ← mul_neg, ← pair hc hl true, ← mul_assoc, Int.units_mul_self, one_mul]
  -- the coefficients
  let a : Coeff := ⟨0, 0, 1, 0, 0, 0, 0⟩
  let c : Coeff := ⟨0, 0, 0, 0, 0, 1, 0⟩
  let a' : Coeff := ⟨0, 0, 0, 1, 0, 0, 1⟩
  let c' : Coeff := ⟨0, 1, 0, 0, 0, 0, 0⟩
  let g₁ : Coeff := ⟨0, 0, 1, 0, 1, 0, 0⟩
  let g₂ : Coeff := ⟨1, 0, 0, 1, 0, 0, 0⟩
  have mA : a ∈ indexOne (genPF true true) (genPF true false) := by decide +kernel
  have mC : c ∈ indexOne (genPF true true) (genQE true true) := by decide +kernel
  have mA' : a' ∈ indexOne (genQE false true) (genPF true false) := by decide +kernel
  have mC' : c' ∈ indexOne (genQE false true) (genQE true true) := by decide +kernel
  have mG : ∀ b, g₁ ∈ indexOne (genQE b true) (genQE b false) ∧
      g₂ ∈ indexOne (genQE b true) (genQE b false) := by decide +kernel
  have mH : c' ∈ indexOne (genQE false false) (genQE true false) := by decide +kernel
  -- the twist
  set PA : (ι → Bool) → ℤˣ := fun s =>
    C s (genQE false true) (genQE false false) g₁ * C s (genQE false true) (genQE false false) g₂
  set PB : (ι → Bool) → ℤˣ := fun s =>
    C s (genPF true true) (genPF true false) a * C s (genPF true true) (genQE true true) c *
      (C s (genQE false true) (genPF true false) a' * C s (genQE false true) (genQE true true) c')
  have hPA : ∀ s, PA s = PA top := const PA fun s l hl => by
    simp only [PA, flip (mG false).1 hl, flip (mG false).2 hl]
    exact neg₂ _ _ _ _ _ _ rfl rfl
  have hPB : ∀ s, PB s = PB top := const PB fun s l hl => by
    simp only [PB, flip mA hl, flip mC hl, flip mA' hl, flip mC' hl]
    exact neg₄ _ _ _ _ _ _ _ _
  set R : (ι → Bool) → Gen → ι → ℤˣ := fun s g l => T s g l true * T s g l false
  have hR : ∀ {g g' : Gen} {c : Coeff}, c ∈ indexOne g g' → ∀ {s l}, s l = true →
      R s g l = R s g' l := by
    intro g g' c hc s l hl
    have h := congrArg₂ (· * ·) (pair hc hl true) (pair hc hl false)
    rw [mul_mul_mul_comm, Int.units_mul_self, mul_one, neg_mul_neg, mul_mul_mul_comm,
      Int.units_mul_self, one_mul] at h
    exact h
  have hRtop : ∀ (g : Gen) (l : ι) (s : ι → Bool), s l = true → R s g l = R top g l := by
    intro g l s hl
    have main := const (fun s => R (Function.update s l true) g l) fun s m hm => by
      rcases eq_or_ne m l with rfl | hml
      · simp [low]
      set s' := Function.update s l true
      have hl' : s' l = true := by simp [s']
      have hm' : s' m = true := by simp [s', hml, hm]
      have heq : Function.update (low s m) l true = low s' m := by
        simp only [low, s']
        exact Function.update_comm hml _ _ _
      show R (Function.update (low s m) l true) g l = R s' g l
      rw [heq]
      have hl'' : low s' m l = true := by simp [low, hml.symm, hl']
      have hm'' : low s' l m = true := by simp [low, hml, hm']
      have hcomm : low (low s' l) m = low (low s' m) l := Function.update_comm hml.symm _ _ _
      have sq : ∀ b, T s' g m true * T (low s' m) g l b =
          -(T s' g l b * T (low s' l) g m true) := by
        intro b
        have h₂ := thin g (low s' l) m true hm''
        rw [hcomm] at h₂
        have := hsq _ _ _ _ _ _ _ _ (thin g s' m true hm') (thin g (low s' m) l b hl'')
          (thin g s' l b hl') h₂ (ofCoeff_add_eq rfl (add_comm _ _)) fun h => by
            simpa [low, hml, hm'] using congrFun (congrArg Prod.snd (congrArg Prod.fst h)) m
        simpa [T, hcomm] using this
      have h := congrArg₂ (· * ·) (sq true) (sq false)
      rw [mul_mul_mul_comm, Int.units_mul_self, one_mul, neg_mul_neg, mul_mul_mul_comm,
        Int.units_mul_self, mul_one] at h
      exact h
    simpa [← hl, top] using main s
  have hRg : ∀ (g : Gen) {s l}, s l = true → R s g l = R top (genPF true true) l := by
    intro g s l hl
    have b₁ : R s (genPF true true) l = R s (genPF false true) l :=
      hR (c := ⟨1, 0, 0, 0, 0, 0, 0⟩) (by decide +kernel) hl
    have b₂ : R s (genPF false true) l = R s (genPF false false) l :=
      hR (c := a) (by decide +kernel) hl
    rw [← hRtop _ l s hl]
    rcases g with ⟨_ | _, _ | _, _ | _⟩
    exacts [(hR (mG false).1 hl).symm.trans ((hR mA' hl).trans (hR mA hl).symm),
      (hR mA' hl).trans (hR mA hl).symm, (hR (mG true).1 hl).symm.trans (hR mC hl).symm,
      (hR mC hl).symm, (b₁.trans b₂).symm, b₁.symm, (hR mA hl).symm, rfl]
  set sA : ℤˣ := -(PA top)
  set t : ι → ℤˣ := fun l => -(R top (genPF true true) l)
  set sB : ℤˣ := sA * PB top
  set W : Coeff × (ι → ℤ × ℤ) → ℤˣ := fun c =>
    sA ^ c.1.stripA * sB ^ c.1.capB * ∏ l, t l ^ (c.2 l).1
  have hW : ∀ c c' e e', ofCoeff c + ofCoeff c' = ofCoeff e + ofCoeff e' →
      W c * W c' = W e * W e' := by
    have sum : ∀ c c', W c * W c' = sA ^ (c.1.stripA + c'.1.stripA) *
        sB ^ (c.1.capB + c'.1.capB) * ∏ l, t l ^ ((c.2 l).1 + (c'.2 l).1) := fun c c' => by
      simp only [W, zpow_add, Finset.prod_mul_distrib]
      rw [mul_mul_mul_comm, mul_mul_mul_comm (sA ^ c.1.stripA)]
    intro c c' e e' h
    have hA : c.1.stripA + c'.1.stripA = e.1.stripA + e'.1.stripA := congrFun h (.inl .stripA)
    have hB : c.1.capB + c'.1.capB = e.1.capB + e'.1.capB := congrFun h (.inl .capB)
    have hT : ∀ l, (c.2 l).1 + (c'.2 l).1 = (e.2 l).1 + (e'.2 l).1 := fun l =>
      congrFun h (.inr (l, true))
    simp only [sum, hA, hB, hT]
  refine ⟨sA, sB, t, exists_niceCycle ?_ (forall_bigons ?_ ?_) ?_⟩
  · intro x m m' z c c' e e' h₁ h₂ h₃ h₄ hs hne
    show W c * σ x m c * (W c' * σ m z c') = -(W e * σ x m' e * (W e' * σ m' z e'))
    rw [mul_mul_mul_comm, mul_mul_mul_comm (W e), hW c c' e e' hs,
      hsq x m m' z c c' e e' h₁ h₂ h₃ h₄ hs hne, mul_neg]
  · intro b s
    have hG : C s (genQE b true) (genQE b false) g₁ * C s (genQE b true) (genQE b false) g₂ =
        PA top := by
      rw [← hPA s]
      cases b
      · rfl
      have rel : ∀ d, d ∈ indexOne (genQE true true) (genQE true false) →
          d ∈ indexOne (genQE false true) (genQE false false) → d ≠ c' →
          C s (genQE false true) (genQE true true) c' * C s (genQE true true) (genQE true false) d =
          -(C s (genQE false true) (genQE false false) d *
            C s (genQE false false) (genQE true false) c') := fun d h h' hd =>
        hsq _ _ _ _ _ _ _ _ (core _ _ s _ mC') (core _ _ s _ h) (core _ _ s _ h') (core _ _ s _ mH)
          (ofCoeff_add_eq (by simp [add_comm]) rfl) fun e => by simp at e
      have h := congrArg₂ (· * ·) (rel g₁ (mG true).1 (mG false).1 (by decide))
        (rel g₂ (mG true).2 (mG false).2 (by decide))
      rwa [mul_mul_mul_comm, Int.units_mul_self, one_mul, neg_mul_neg, mul_mul_mul_comm,
        Int.units_mul_self, mul_one] at h
    have key : ∀ p q : ℤˣ, p = -(-(p * q) * q) := by decide +kernel
    simpa [W, sA, ← hG] using key _ _
  · intro g s l hl
    have hone : ∀ b, W (⟨0, 0, 0, 0, 0, 0, 0⟩, v l b) = t l ^ (v l b l).1 := fun b => by
      simp only [W, zpow_zero, one_mul]
      exact Finset.prod_eq_single l (fun m _ hm => by simp [v, Pi.single_eq_of_ne hm])
        (fun h => absurd (Finset.mem_univ l) h)
    have key : ∀ p q : ℤˣ, -(p * q) * p = -q := by decide +kernel
    show W (_, v l true) * T s g l true = -(W (_, v l false) * T s g l false)
    rw [hone, hone, show t l = -R s g l by rw [hRg g hl]]
    simpa [v, R] using key _ _
  · intro s
    have key : ∀ p q r u k : ℤˣ, k * k = 1 → p * q * (k * r * (k * (p * q * (r * u)) * u)) = 1 := by
      decide +kernel
    simpa [W, sB, ← hPB s] using key _ _ _ _ _ (Int.units_mul_self sA)

end FarFloer.Signs
