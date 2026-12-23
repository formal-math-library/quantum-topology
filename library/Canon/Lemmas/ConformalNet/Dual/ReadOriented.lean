/-
Maps of bicoloured intervals that need not respect the colours, read between oriented segments.
-/
import Canon.Lemmas.ConformalNet.Dual.IdentityDefect

/-!
# Embeddings read between oriented segments

An embedding of the coordinate segments of two bicoloured intervals, which need not respect the
colour change, becomes an embedding of their oriented segments.

## Main definitions

* `ConformalNet.BiInterval.readOriented`: the embedding of oriented segments.

## Main results

* `ConformalNet.BiInterval.readOriented_comp`: it respects composition.
* `ConformalNet.BiInterval.range_readOriented`: its image.
-/

open Set

noncomputable section

namespace ConformalNet.BiInterval

variable {M N Q : BiInterval} {K : Interval}

/-- An embedding of the coordinate segments, read between the oriented segments. -/
def readOriented (f : Interval.Emb M.toInterval N.toInterval) :
    Interval.Emb M.oriented N.oriented :=
  N.toOriented.comp (f.comp M.ofOriented)

/-- Reading respects composition. -/
theorem readOriented_comp (g : Interval.Emb N.toInterval Q.toInterval)
    (f : Interval.Emb M.toInterval N.toInterval) :
    readOriented (g.comp f) = (readOriented g).comp (readOriented f) := by
  refine Interval.Emb.ext (funext fun t => Subtype.ext ?_)
  show Q.sign * (g (f (M.ofOriented t)) : ℝ) =
    Q.sign * (g ((N.ofOriented.comp N.toOriented) (f (M.ofOriented t))) : ℝ)
  rw [ofOriented_comp_toOriented]
  rfl

/-- Maps with the same values read the same. -/
theorem readOriented_congr {f g : Interval.Emb M.toInterval N.toInterval}
    (h : ∀ x, (f x : ℝ) = g x) : readOriented f = readOriented g :=
  congrArg readOriented (Interval.Emb.ext (funext fun x => Subtype.ext (h x)))

/-- A subinterval carried along, read between oriented segments. -/
theorem readOriented_comp_toOriented (f : Interval.Emb M.toInterval N.toInterval)
    (h : Interval.Emb K M.toInterval) :
    (readOriented f).comp (M.toOriented.comp h) = N.toOriented.comp (f.comp h) := by
  refine Interval.Emb.ext (funext fun t => Subtype.ext ?_)
  show N.sign * (f ((M.ofOriented.comp M.toOriented) (h t)) : ℝ) = N.sign * (f (h t) : ℝ)
  rw [ofOriented_comp_toOriented]
  rfl

/-- Between intervals of one orientation an increasing map reads increasing. -/
theorem isPreserving_readOriented {f : Interval.Emb M.toInterval N.toInterval}
    (hf : f.IsPreserving) (h : M.positive = N.positive) : (readOriented f).IsPreserving := by
  rw [readOriented, Interval.Emb.isPreserving_comp, Interval.Emb.isPreserving_comp,
    isPreserving_toOriented, isPreserving_ofOriented, iff_true_intro hf, h]
  simp

/-- The image of a map that is read between oriented segments. -/
theorem range_readOriented (f : Interval.Emb M.toInterval N.toInterval) :
    (readOriented f).range = (fun x => N.sign * x) '' f.range := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨M.ofOriented t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨M.toOriented u, ?_⟩
    show N.sign * (f ((M.ofOriented.comp M.toOriented) u) : ℝ) = _
    rw [ofOriented_comp_toOriented]
    rfl

/-- Disjoint maps read disjoint. -/
theorem disjoint_range_readOriented {f : Interval.Emb M.toInterval Q.toInterval}
    {g : Interval.Emb N.toInterval Q.toInterval} (h : Disjoint f.range g.range) :
    Disjoint (readOriented f).range (readOriented g).range := by
  rw [range_readOriented, range_readOriented]
  exact (disjoint_image_iff
    (mul_right_injective₀ (left_ne_zero_of_mul_eq_one Q.sign_mul_sign))).2 h

/-- Maps that cover read as maps that cover. -/
theorem union_range_readOriented {f : Interval.Emb M.toInterval Q.toInterval}
    {g : Interval.Emb N.toInterval Q.toInterval} (h : f.range ∪ g.range = Q.toInterval.carrier) :
    (readOriented f).range ∪ (readOriented g).range = Q.oriented.carrier := by
  rw [range_readOriented, range_readOriented, ← image_union, h, image_sign_carrier]

end ConformalNet.BiInterval
