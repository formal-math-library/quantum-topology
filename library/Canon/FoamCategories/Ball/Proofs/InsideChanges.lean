/-
Surfaces changed inside a disc at inner times, and moving links avoiding triple points.
-/
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Proofs.TwistDetour
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SurfaceAgreement

/-!
# Changes inside a column

A surface that has the frames of another at all points outside the open disc or outside the open
interval of time of a column has the same column and the same slices at its ends.  A moving link
avoids a kind of triple points if it is immersed at all times and the signs of the crossings at
each triple point, read from top to bottom, are not of the kind.

## Main definitions

* `Canon.LinkCobordism.AgreeOutsideColumn`: two surfaces differ only inside a column.
* `FloerLinks.CyclicThird.FamilyAvoids`: a moving link avoids a kind of triple points.

## Main results

* `Canon.LinkCobordism.AgreeOutsideColumn.isColumn`: the column is shared.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link}

/-- The surfaces have the same positive frames at all points that are not over the open disc or
are at times outside the open interval. -/
def AgreeOutsideColumn (T T' : LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r a b : ℝ) : Prop :=
  ∀ p u v, (p.2 ∉ Ioo a b ∨ shadowPoint p ∉ openRoundDisc c r) →
    (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v)

namespace AgreeOutsideColumn

variable {T T' T'' : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r r' a a' b b' : ℝ}

/-- A smaller place of change is one. -/
theorem mono (h : AgreeOutsideColumn T T' c r' a' b') (hr₀ : 0 ≤ r') (hr : r' ≤ r) (ha : a ≤ a')
    (hb : b' ≤ b) : AgreeOutsideColumn T T' c r a b := fun p u v hp => by
  refine h p u v (hp.imp (fun hn hm => hn (Ioo_subset_Ioo ha hb hm)) fun hn hm => hn ?_)
  simp only [openRoundDisc, mem_ofPred_eq] at hm ⊢
  exact lt_of_lt_of_le hm (pow_le_pow_left₀ hr₀ hr 2)

/-- Changes compose. -/
theorem trans (h : AgreeOutsideColumn T T' c r a b) (h' : AgreeOutsideColumn T' T'' c r a b) :
    AgreeOutsideColumn T T'' c r a b :=
  fun p u v hp => (h p u v hp).trans (h' p u v hp)

variable (h : AgreeOutsideColumn T T' c r a b)
include h

/-- Agreement off the disc. -/
theorem agreeOff : AgreeOff T T' c r (Icc a b) := fun p u v _ hs => h p u v (.inr hs)

/-- Agreement everywhere at each time outside the interval. -/
theorem agreeOn_univ {t : ℝ} (ht : t ∉ Ioo a b) : AgreeOn T T' univ (Icc t t) :=
  fun p u v hp _ => h p u v (.inl (le_antisymm hp.2 hp.1 ▸ ht))

/-- The same slices at times outside the interval. -/
theorem isSliceAt_iff {t : ℝ} (ht : t ∉ Ioo a b) {L : Link} :
    T.IsSliceAt t L ↔ T'.IsSliceAt t L :=
  isSliceAt_congr (fun p u v hp => h.agreeOn_univ ht p u v hp (mem_univ _)) ⟨le_rfl, le_rfl⟩

/-- The same column. -/
theorem isColumn (hcol : T.IsColumn c r a b) : T'.IsColumn c r a b := by
  have hag := h.agreeOff
  have hrim : ∀ p : SpaceTime, (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      shadowPoint p ∈ (openRoundDisc c r)ᶜ := fun p hp hm => (ne_of_lt (α := ℝ) hm) hp
  refine
    { radius_pos := hcol.radius_pos
      lt := hcol.lt
      subset := hcol.subset
      generic_start := (h.agreeOn_univ (fun hm => lt_irrefl a hm.1)).isGenericOver
        hcol.generic_start ⟨le_rfl, le_rfl⟩ fun x _ => mem_univ x
      generic_end := (h.agreeOn_univ (fun hm => lt_irrefl b hm.2)).isGenericOver
        hcol.generic_end ⟨le_rfl, le_rfl⟩ fun x _ => mem_univ x
      generic_outside := fun τ hτ =>
        hag.isGenericOver (hcol.generic_outside τ hτ) hτ fun x hx => hx
      rim_transverse := fun p hp hpt hr v hv => ?_
      rim_injective := fun p hp q hq hpt hr he hsh => ?_ }
  · have hpT := (hag.mem_carrier_iff hpt (hrim p hr)).2 hp
    exact hcol.rim_transverse p hpT hpt hr v (hag.tangentSpan_eq hpT hpt (hrim p hr) ▸ hv)
  · exact hcol.rim_injective p ((hag.mem_carrier_iff hpt (hrim p hr)).2 hp) q
      ((hag.mem_carrier_iff (he ▸ hpt) (hsh ▸ hrim p hr)).2 hq) hpt hr he hsh

end AgreeOutsideColumn

end Canon.LinkCobordism

namespace FloerLinks.CyclicThird

/-- At all times the projection is immersed and at a triple point the signs of the crossings of
top and middle, top and bottom, middle and bottom branch are not in `Bad`. -/
def FamilyAvoids (Bad : ℝ → ℝ → ℝ → Prop) (F : Canon.CurveFamily) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, (∀ i u, Canon.partialParam (F.plane i) (s, u) ≠ 0) ∧
    ∀ x y z : Fin F.numComponents × ℝ, F.IsMeeting s x y → F.IsMeeting s y z →
      F.height y.1 (s, y.2) < F.height x.1 (s, x.2) →
      F.height z.1 (s, z.2) < F.height y.1 (s, y.2) →
      ¬ Bad (F.cross s x y) (F.cross s x z) (F.cross s y z)

end FloerLinks.CyclicThird

end
