/-
The generators of a maximum with a crossing at one of its ends.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Maximum

/-!
# The generators of a trident

A generator of the maximum with the crossing below it is a corner and the state between the two
rows, and is fixed by its data in the window and the state beside it.  A generator of one side has
a partner on the other side with the same states below and above, and this gives a bijection.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.TridentWindow.TridentGen`: the generators.
* `BorderedKnot.TridentWindow.flipSide`: the bijection between the two sides.
* `BorderedKnot.TridentWindow.boxGen`: the generators of the box products.
* `BorderedKnot.TridentWindow.tridentArcs`: the arcs of the two box products.
* `BorderedKnot.TridentWindow.perturbation`: the correction of the bijection.
-/

namespace BorderedKnot.TridentWindow

open DDWindow SliceState SliceAlgebra

variable {m k o : ℕ} {low : Bool} {S : Finset ℕ} {u : Bool}

/-- The generators of a maximum with a crossing below it. -/
abbrev TridentGen (m k o : ℕ) (low : Bool) : Type :=
  {g : CrossingState (m + 2) (k + 1) (o + crossPos low) × MaxGen m k (o + maxPos low) //
    g.1.upper = g.2.1}

namespace TridentGen

variable (g g' : TridentGen m k o low)

/-- The state between the two rows. -/
abbrev mid : IdemState (m + 2) (k + 1) := g.1.2.1

/-- The state below the two rows. -/
abbrev below : IdemState (m + 2) (k + 1) := g.1.1.lower

/-- The state above the two rows. -/
abbrev above : IdemState m k := aboveMaximum g.1.2.1 g.1.2.2

/-- The data in the window. -/
def code : Code := (g.1.1.corner, bitsAt o 3 g.mid.1)

/-- The left point of the crossing lies in the window. -/
theorem crossPos_bounds : 1 ≤ crossPos low ∧ crossPos low + 1 ≤ 3 := by
  cases low <;> simp [crossPos]

/-- The maximum lies in the window. -/
theorem maxPos_bounds : 1 ≤ maxPos low ∧ maxPos low ≤ 2 := by
  cases low <;> simp [maxPos]

/-- The data of a generator are those of a generator of the window. -/
theorem code_mem : g.code ∈ codes low := by
  refine List.mem_flatMap.2 ⟨_, mem_midStates rfl g.1.2, List.mem_map.2
    ⟨g.1.1.corner, List.mem_filter.2 ⟨by cases g.1.1.corner <;> simp, ?_⟩, rfl⟩⟩
  rw [fits_iff crossPos_bounds.1 crossPos_bounds.2, ← g.2]
  exact g.1.1.2.2

/-- The state below in the window. -/
theorem bottom_code : bottom low g.code = bitsAt o 3 g.below.1 := by
  rw [bitsAt_lower crossPos_bounds.1 crossPos_bounds.2, g.2]
  rfl

/-- The states below and between the rows agree beside the window. -/
theorem sameOutside_below : SameOutside o 3 g.below.1 g.mid.1 := by
  have := sameOutside_lower crossPos_bounds.1 crossPos_bounds.2 g.1.1
  rwa [g.2] at this

/-- The states above in the window. -/
theorem bitsAt_above : bitsAt o 1 g.above.1 = aboveBits low g.code.2 :=
  bitsAt_aboveMaximum rfl g.1.2

variable {g g'}

/-- Generators with the same data that agree beside the window are equal. -/
theorem ext (h : SameOutside o 3 g.mid.1 g'.mid.1) (hc : g.code = g'.code) : g = g' := by
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hc
  have e : g.1.2 = g'.1.2 := Subtype.ext (Subtype.ext (eq_of_bitsAt h h2))
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h1 ?_)) e)
  show g.1.1.upper = g'.1.1.upper
  rw [g.2, g'.2, e]

end TridentGen

/-- The number of occupied intervals in the window is that of the state below. -/
theorem count_codes : ∀ low : Bool, ∀ g ∈ codes low, count 3 (bottom low g) 0 = count 3 g.2 0 := by
  decide +kernel

/-- States in the window with allowed data are generators. -/
theorem exists_of_code (hom : o + 3 ≤ m + 2) (v : IdemState (m + 2) (k + 1)) {d : Code}
    (hd : d ∈ codes low) (hcount : count 3 (bitsAt o 3 v.1) 0 = count 3 d.2 0) :
    ∃ g : TridentGen m k o low, SameOutside o 3 v.1 g.mid.1 ∧ g.code = d := by
  simp only [codes, List.mem_flatMap, List.mem_map, List.mem_filter] at hd
  obtain ⟨y, hy, q, ⟨-, hq⟩, rfl⟩ := hd
  rw [midStates, List.mem_filter] at hy
  have hlen : y.length = 3 + 1 := by
    have : ∀ b ∈ allBits 4, b.length = 4 := by decide
    exact this y hy.1
  obtain ⟨w, hvw, hw⟩ := exists_patch v hom hlen hcount
  have hb := TridentGen.maxPos_bounds (low := low)
  have hmax : IsAllowedBelowMax m (o + maxPos low) w.1 :=
    (allowed_bitsAt_iff rfl (by omega) _).1 (by rw [hw]; exact hy.2)
  have hfit : q.Fits (o + crossPos low) w.1 := by
    rw [← fits_iff TridentGen.crossPos_bounds.1 TridentGen.crossPos_bounds.2, hw]
    exact hq
  have hb' := TridentGen.crossPos_bounds (low := low)
  exact ⟨⟨(⟨(q, w), ⟨by omega, by omega⟩, hfit⟩, ⟨w, hmax⟩), rfl⟩, hvw, Prod.ext rfl hw⟩

/-- The partner has the same states below and above. -/
theorem partner_spec : ∀ g ∈ codes false, partner g ∈ codes true ∧
    bottom true (partner g) = bottom false g ∧
      aboveBits true (partner g).2 = aboveBits false g.2 := by
  decide +kernel

/-- The partner is a bijection of the data. -/
theorem partner_bijective :
    (∀ g ∈ codes false, ∀ g' ∈ codes false, partner g = partner g' → g = g') ∧
    ∀ d ∈ codes true, ∃ g ∈ codes false, partner g = d := by
  decide +kernel

variable (hom : o + 3 ≤ m + 2)
include hom

/-- A generator of the other side with the partner data. -/
theorem exists_partner (g : TridentGen m k o false) :
    ∃ g' : TridentGen m k o true, SameOutside o 3 g.mid.1 g'.mid.1 ∧ g'.code = partner g.code := by
  obtain ⟨h1, h2, -⟩ := partner_spec g.code g.code_mem
  obtain ⟨g', hg', hc⟩ := exists_of_code hom g.below h1 (by
    rw [← g.bottom_code, ← h2, count_codes true _ h1])
  exact ⟨g', fun a ha => (g.sameOutside_below a ha).symm.trans (hg' a ha), hc⟩

/-- The generator of the other side. -/
noncomputable def toHigh (g : TridentGen m k o false) : TridentGen m k o true :=
  (exists_partner hom g).choose

/-- The generator of the other side has the partner data. -/
theorem toHigh_spec (g : TridentGen m k o false) :
    SameOutside o 3 g.mid.1 (toHigh hom g).mid.1 ∧ (toHigh hom g).code = partner g.code :=
  (exists_partner hom g).choose_spec

/-- Passing to the other side is a bijection. -/
theorem toHigh_bijective : Function.Bijective (toHigh (k := k) hom) := by
  constructor
  · intro g g' e
    obtain ⟨h1, h2⟩ := toHigh_spec hom g
    obtain ⟨h1', h2'⟩ := toHigh_spec hom g'
    rw [e] at h1 h2
    exact TridentGen.ext (fun a ha => (h1 a ha).trans (h1' a ha).symm)
      (partner_bijective.1 _ g.code_mem _ g'.code_mem (h2.symm.trans h2'))
  · intro g'
    obtain ⟨d, hd, he⟩ := partner_bijective.2 _ g'.code_mem
    obtain ⟨g, hg, hc⟩ := exists_of_code hom g'.below hd (by
      rw [← g'.bottom_code, ← he, (partner_spec d hd).2.1, count_codes false _ hd])
    obtain ⟨h1, h2⟩ := toHigh_spec hom g
    refine ⟨g, TridentGen.ext (fun a ha => ?_) (by rw [h2, hc, he])⟩
    exact (h1 a ha).symm.trans ((hg a ha).symm.trans (g'.sameOutside_below a ha))

/-- The bijection between the two sides. -/
noncomputable def flipSide : TridentGen m k o false ≃ TridentGen m k o true :=
  Equiv.ofBijective _ (toHigh_bijective hom)

/-- The bijection keeps the states below and above, and beside the window. -/
theorem flipSide_spec (g : TridentGen m k o false) :
    (flipSide hom g).below = g.below ∧ (flipSide hom g).above = g.above ∧
      SameOutside o 3 g.mid.1 (flipSide hom g).mid.1 ∧ (flipSide hom g).code = partner g.code := by
  obtain ⟨h1, h2⟩ := toHigh_spec hom g
  obtain ⟨-, hb, ha⟩ := partner_spec g.code g.code_mem
  refine ⟨Subtype.ext (eq_of_bitsAt (o := o) (w := 3) (fun a h => ?_) ?_),
    (aboveMaximum_eq_iff rfl rfl _ _).2 ⟨fun a h => (h1 a h).symm, ?_⟩, h1, h2⟩
  · exact ((toHigh hom g).sameOutside_below a h).trans
      ((h1 a h).symm.trans (g.sameOutside_below a h).symm)
  · exact (toHigh hom g).bottom_code.symm.trans ((h2 ▸ hb).trans g.bottom_code)
  · show aboveBits true (toHigh hom g).code.2 = aboveBits false g.code.2
    rw [h2, ha]

omit hom

/-- The box product of a crossing and a maximum with one of its ends. -/
noncomputable abbrev tridentBox (p : Bool) (m k : ℕ) (S : Finset ℕ) (o : ℕ) (low u : Bool) :
    DAOperations (m + 2) (k + 1)
      ((maximumPoints (o + maxPos low) u S).image
        (Equiv.swap (o + crossPos low) (o + crossPos low + 1))) m k S :=
  (crossingOf p (m + 2) (k + 1) (maximumPoints (o + maxPos low) u S) (o + crossPos low)).box
    (maximum m k S (o + maxPos low) u)

/-- The names of the generators of the box product. -/
def boxGen (p low : Bool) : TridentGen m k o low ≃ (tridentBox p m k S o low u).Gen :=
  match p with
  | true => Equiv.refl _
  | false => Equiv.refl _

/-- The states of a named generator. -/
theorem boxGen_states (p : Bool) (g : TridentGen m k o low) :
    (tridentBox p m k S o low u).left (boxGen p low g) = g.below ∧
      (tridentBox p m k S o low u).right (boxGen p low g) = g.above := by
  cases p <;> exact ⟨rfl, rfl⟩

/-- The arcs of a trident at the points after `o`: the outer two of the three are joined, the
middle one runs up, and so do the others. -/
def tridentArcs (o : ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.elim (fun t => if t = o + 1 then Sum.inl (o + 3) else if t = o + 3 then Sum.inl (o + 1)
      else Sum.inr (if t ≤ o then t else if t = o + 2 then o + 1 else t - 2))
    fun t => Sum.inl (if t = o + 1 then o + 2 else if t ≤ o then t else t + 2)

open Classical in
/-- The correction of the bijection between two generators of one side with the same state
above. -/
noncomputable def perturbation (T : Finset ℕ) (p u : Bool) (g g' : TridentGen m k o false) :
    SliceAlgebra (m + 2) (k + 1) T :=
  if g.1.1.corner = sourceCorner p u ∧ g'.1.1.corner = targetCorner p u ∧ g.above = g'.above then
    place o 3 g.below g'.below (hWeights u) (hGens u)
  else 0

end BorderedKnot.TridentWindow
