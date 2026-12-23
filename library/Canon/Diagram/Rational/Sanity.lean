/-
Tests for the closures of tangle diagrams with four ends and for 2-bridge link diagrams.
-/
import Canon.Diagram.Rational
import Canon.Diagram.RationalTangle.Sanity
import Canon.Diagram.Alternating
import Canon.Diagram.Reidemeister
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Component
import Mathlib.Tactic

namespace Diagram

open Example

/-! ### The two closures -/

/-- The numerator closure of the tangle of two horizontal arcs is two circles, its denominator
closure one circle; for the tangle of two vertical arcs it is the other way round. -/
theorem closures_trivial :
    (numerator zeroTangle).numCrossings = 0 ∧ (numerator zeroTangle).loops = 2 ∧
    (denominator zeroTangle).loops = 1 ∧ (numerator inftyTangle).loops = 1 ∧
    (denominator inftyTangle).loops = 2 := by decide

/-- A circle beside the two horizontal arcs is a component of both closures: there are three
circles in the numerator closure and two in the denominator closure. -/
theorem closures_zero_circle :
    (numerator { zeroTangle with loops := 1 }).loops = 3 ∧
      (denominator { zeroTangle with loops := 1 }).loops = 2 := by decide

/-- Circles added beside the strands of a tangle diagram are added to both closures. -/
theorem loops_closures_add (T : TangleB.PD 2 2) (n : ℕ) :
    (numerator { T with loops := T.loops + n }).loops = (numerator T).loops + n ∧
      (denominator { T with loops := T.loops + n }).loops = (denominator T).loops + n := by
  simp only [numerator, denominator, closeUp]
  omega

/-- A closure has the crossings of the tangle diagram, with the same strands on top. -/
theorem numCrossings_closures (T : TangleB.PD 2 2) :
    (numerator T).numCrossings = T.numCrossings ∧ (denominator T).numCrossings = T.numCrossings ∧
    (∀ c, (numerator T).oddOver c = T.oddOver c) ∧ ∀ c, (denominator T).oddOver c = T.oddOver c :=
  ⟨rfl, rfl, fun c => by simp [numerator, closeUp, PD.oddOver, PD.overOfOdd],
    fun c => by simp [denominator, closeUp, PD.oddOver, PD.overOfOdd]⟩

/-- The numerator closure of one crossing joins its darts `0`, `3` and its darts `1`, `2`; the
denominator closure joins its darts `0`, `1` and its darts `2`, `3`. -/
theorem closures_one :
    (∀ c : (numerator (rationalTangle [1])).Crossing,
      (numerator (rationalTangle [1])).edge (c, 0) = (c, 3) ∧
      (numerator (rationalTangle [1])).edge (c, 1) = (c, 2)) ∧
    ∀ c : (denominator (rationalTangle [1])).Crossing,
      (denominator (rationalTangle [1])).edge (c, 0) = (c, 1) ∧
      (denominator (rationalTangle [1])).edge (c, 2) = (c, 3) := by decide

/-- The denominator closure of one positive crossing is the standard diagram of the unknot with
one positive crossing. -/
theorem denominator_one_iso_kink : (denominator (rationalTangle [1])).Iso kink := by
  refine ⟨by decide, finCongr (by decide), fun _ => 0, ?_, ?_⟩
  · decide
  · decide

/-- The numerator closure of one positive crossing is the standard diagram of the unknot with
one negative crossing. -/
theorem numerator_one_iso_kinkNeg : (numerator (rationalTangle [1])).Iso kinkNeg := by
  refine ⟨by decide, finCongr (by decide), fun _ => 1, ?_, ?_⟩
  · decide
  · decide

/-- The numerator closure of the horizontal band `T(3)` is the standard diagram of the
left-handed trefoil. -/
theorem numerator_three_iso_trefoilLeft : (numerator (rationalTangle [3])).Iso trefoilLeft := by
  refine ⟨by decide, ((finCongr (by decide)).trans (Equiv.swap (1 : Fin 3) 2) : _ ≃ Fin 3),
    fun _ => 0, ?_, ?_⟩
  · decide
  · decide

/-- The closures of the diagram of a rational tangle with two bands: the numerator closure is a
knot diagram when the numerator of the value of the continued fraction is odd and a diagram of a
link of two components when it is even; the same holds for the denominator closure and the
denominator of the value.  Checked for all entries between `-1` and `2`. -/
theorem numComponents_closures : ∀ x y : Fin 4,
    (numerator (rationalTangle [(x.val : ℤ) - 1, (y.val : ℤ) - 1])).numComponentsB =
      (if 2 ∣ (fraction [(x.val : ℤ) - 1, (y.val : ℤ) - 1]).1 then 2 else 1) ∧
    (denominator (rationalTangle [(x.val : ℤ) - 1, (y.val : ℤ) - 1])).numComponentsB =
      (if 2 ∣ (fraction [(x.val : ℤ) - 1, (y.val : ℤ) - 1]).2 then 2 else 1) := by
  decide +kernel

/-- The closures of the diagrams of rational tangles can be drawn on the sphere. -/
theorem isPlanar_closures : ∀ x y : Fin 3,
    (numerator (rationalTangle [(x.val : ℤ) - 1, (y.val : ℤ) - 1])).IsPlanar ∧
    (denominator (rationalTangle [(x.val : ℤ) - 1, (y.val : ℤ) - 1])).IsPlanar := by
  decide +kernel

/-- The closures of the diagram of a rational tangle whose entries are all positive are
alternating; with entries of both signs they need not be. -/
theorem isAlternating_closures :
    (numerator (rationalTangle [2, 3, 1])).IsAlternating ∧
    (denominator (rationalTangle [2, 3, 1])).IsAlternating ∧
    ¬ (numerator (rationalTangle [2, -3])).IsAlternating ∧
    ¬ (denominator (rationalTangle [2, -3])).IsAlternating := by
  decide +kernel

/-! ### Diagrams of 2-bridge links -/

/-- The diagram `K[]` is a round circle. -/
theorem twoBridge_nil : (twoBridge []).numCrossings = 0 ∧ (twoBridge []).loops = 1 := by decide

/-- The diagram `K[aₙ₋₁, …, a₁]` has `|aₙ₋₁| + ⋯ + |a₁|` crossings. -/
theorem numCrossings_twoBridge (a : List ℤ) :
    (twoBridge a).numCrossings = (a.map Int.natAbs).sum := by
  show (rationalTangle (0 :: a)).numCrossings = _
  rw [numCrossings_rationalTangle]
  simp

/-- The diagram `K[1]` is the standard diagram of the unknot with one positive crossing. -/
theorem twoBridge_one_iso_kink : (twoBridge [1]).Iso kink := by
  refine ⟨by decide, finCongr (by decide), fun _ => 0, ?_, ?_⟩
  · decide
  · decide

/-- The diagram `K[2]` is the standard diagram of the Hopf link. -/
theorem twoBridge_two_iso_hopf : (twoBridge [2]).Iso hopf := by
  refine ⟨by decide, finCongr (by decide), fun c => if c.val = 0 then 0 else 2, ?_, ?_⟩
  · decide
  · decide

/-- The diagram `K[3]` is the standard diagram of the right-handed trefoil. -/
theorem twoBridge_three_iso_trefoilRight : (twoBridge [3]).Iso trefoilRight := by
  refine ⟨by decide, finCongr (by decide), fun _ => 1, ?_, ?_⟩
  · decide
  · decide

/-- The diagram `K[-3]` is the standard diagram of the left-handed trefoil. -/
theorem twoBridge_neg_three_iso_trefoilLeft : (twoBridge [-3]).Iso trefoilLeft := by
  refine ⟨by decide, finCongr (by decide), fun _ => 1, ?_, ?_⟩
  · decide
  · decide

/-- The diagram `K[2, 2]` is the standard diagram of the figure-eight knot. -/
theorem twoBridge_two_two_iso_figureEight : (twoBridge [2, 2]).Iso figureEight := by
  refine ⟨by decide, finCongr (by decide),
    fun c => if c.val = 0 ∨ c.val = 3 then 0 else 2, ?_, ?_⟩
  · decide
  · decide

/-- The diagram `K[2, 1]` is the standard diagram of the right-handed trefoil, like `K[3]`: the
continued fraction `[0, 2, 1]` has the value `1/3`, as `[0, 3]` has. -/
theorem twoBridge_two_one_iso_trefoilRight : (twoBridge [2, 1]).Iso trefoilRight := by
  refine ⟨by decide, finCongr (by decide), fun _ => 1, ?_, ?_⟩
  · decide
  · decide

/-- The order of the entries matters: the diagram `K[1, 2]` is the standard diagram of the
left-handed trefoil, the mirror image of `K[2, 1]`, and not that of the right-handed one. -/
theorem twoBridge_one_two_iso_trefoilLeft :
    (twoBridge [1, 2]).Iso trefoilLeft ∧ ¬ (twoBridge [1, 2]).Iso trefoilRight := by
  refine ⟨⟨by decide, finCongr (by decide), fun c => if c.val = 2 then 0 else 2, ?_, ?_⟩, ?_⟩
  · decide
  · decide
  · decide +kernel

/-- The diagrams `K[2, 2]` and `K[2, 1, 3]`, with positive entries, are alternating; the diagram
`K[2, -2]` is not. -/
theorem isAlternating_twoBridge : (twoBridge [2, 2]).IsAlternating ∧
    (twoBridge [2, 1, 3]).IsAlternating ∧ ¬ (twoBridge [2, -2]).IsAlternating := by
  decide +kernel

/-- The twist regions of `K[a, b]` fit together into an alternating diagram when the two entries
have the same sign, and not when their signs differ.  Checked for entries of absolute value at
most `3`. -/
theorem isAlternating_twoBridge_pair : ∀ x y : Fin 3,
    (twoBridge [(x.val : ℤ) + 1, (y.val : ℤ) + 1]).IsAlternating ∧
      (twoBridge [-((x.val : ℤ) + 1), -((y.val : ℤ) + 1)]).IsAlternating ∧
      ¬ (twoBridge [(x.val : ℤ) + 1, -((y.val : ℤ) + 1)]).IsAlternating ∧
      ¬ (twoBridge [-((x.val : ℤ) + 1), (y.val : ℤ) + 1]).IsAlternating := by
  decide +kernel

/-- The diagram `K[a]`, a band of `|a|` crossings closed up, has one component when `a` is odd
and two components when `a` is even and not zero; `K[0]` is two circles. -/
theorem numComponents_twoBridge_single : ∀ x : Fin 9,
    (twoBridge [(x.val : ℤ) - 4]).numComponentsB = if 2 ∣ (x.val : ℤ) - 4 then 2 else 1 := by
  decide +kernel

/-- Diagrams of 2-bridge links can be drawn on the sphere. -/
theorem isPlanar_twoBridge : (twoBridge [3]).IsPlanar ∧ (twoBridge [2, 2]).IsPlanar ∧
    (twoBridge [2, -2]).IsPlanar := by
  decide +kernel

/-- A horizontal band in front does not change the number of components of the denominator
closure: the denominator closure of the diagram of `T(a, 3)` has as many components as
`K[3]`, for `a` between `-1` and `1`. -/
theorem numComponents_denominator_cons : ∀ x : Fin 3,
    (denominator (rationalTangle [(x.val : ℤ) - 1, 3])).numComponentsB =
      (twoBridge [3]).numComponentsB := by
  decide +kernel

/-- Each crossing of the horizontal band in front is unwound in the denominator closure by a
first Reidemeister move: the denominator closure of the diagram of `T(1, 3)` is `K[3]` with a
positive curl added, that of `T(2, 3)` is the closure of `T(1, 3)` with a positive curl added,
and that of `T(-1, 3)` is `K[3]` with a negative curl added. -/
theorem addsCurl_denominator_cons :
    PD.AddsCurl true (twoBridge [3]) (denominator (rationalTangle [1, 3])) ∧
      PD.AddsCurl true (denominator (rationalTangle [1, 3]))
        (denominator (rationalTangle [2, 3])) ∧
      PD.AddsCurl false (twoBridge [3]) (denominator (rationalTangle [-1, 3])) := by
  refine ⟨⟨(⟨3, by decide⟩, 2), by decide, by decide, Fin.castLE (by decide), fun _ => 0, ?_⟩,
    ⟨(⟨4, by decide⟩, 2), by decide, by decide, Fin.castLE (by decide), fun _ => 0, ?_⟩,
    ⟨(⟨3, by decide⟩, 2), by decide, by decide, Fin.castLE (by decide), fun _ => 0, ?_⟩⟩
  · decide
  · decide
  · decide

/-! ### Colourings and the number of components of the closures -/

/-- A closure of a tangle diagram with four ends has at least two components if the tangle
diagram has a colouring, constant along arcs and across crossings, in which the ends of each
of the two closing arcs have the same colour and the two closing arcs have different colours. -/
theorem one_lt_numComponents_closeUp (T : TangleB.PD 2 2)
    {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2}
    (h : [e₁, e₁', e₂, e₂'].Nodup)
    (hadj : TangleB.PD.boundaryEquiv 2 2 e₁' ≠ TangleB.PD.boundaryEquiv 2 2 e₁ + 2)
    {χ : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ZMod 2}
    (hedge : ∀ x, χ (T.edge x) = χ x)
    (hopp : ∀ c i, χ (Sum.inl (c, i + 2)) = χ (Sum.inl (c, i)))
    (h1 : χ (Sum.inr e₁) = χ (Sum.inr e₁')) (h2 : χ (Sum.inr e₂) = χ (Sum.inr e₂'))
    (h12 : χ (Sum.inr e₁) ≠ χ (Sum.inr e₂)) :
    1 < (closeUp T e₁ e₁' e₂ e₂' h hadj).numComponentsB := by
  obtain ⟨D, hD⟩ : ∃ D : PD, D = closeUp T e₁ e₁' e₂ e₂' h hadj := ⟨_, rfl⟩
  rw [← hD, ← D.card_component, Fintype.one_lt_card_iff]
  subst hD
  have hφe : ∀ d : Fin T.numCrossings × ZMod 4,
      χ (Sum.inl ((closeUp T e₁ e₁' e₂ e₂' h hadj).edge d)) = χ (Sum.inl d) := by
    intro d
    obtain ⟨d', hd'⟩ := exists_detach_detach_inl T h d
    have hd : (closeUp T e₁ e₁' e₂ e₂' h hadj).edge d = d' :=
      pull_eq (ρ := Sum.getLeft?) (fun _ => rfl) hd'
    rw [hd, ← hd']
    exact colour_detach (colour_detach hedge h1) h2 _
  have hne : ∀ d d' : Fin T.numCrossings × ZMod 4, χ (Sum.inl d) ≠ χ (Sum.inl d') →
      (closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf d ≠
        (closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf d' :=
    fun d d' hdd hc => hdd (PD.eq_of_componentOf_eq _ (fun d => χ (Sum.inl d)) hφe
      (fun d => hopp d.1 d.2) hc)
  have hn := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  have hA : (∃ d : Fin T.numCrossings × ZMod 4, χ (Sum.inl d) = χ (Sum.inr e₁)) ∨
      T.edge (Sum.inr e₁) = Sum.inr e₁' := by
    rcases hx : T.edge (Sum.inr e₁) with d | e
    · exact Or.inl ⟨d, by rw [← hx, hedge]⟩
    · right
      have hc : χ (Sum.inr e) = χ (Sum.inr e₁) := by rw [← hx, hedge]
      rcases end_mem_of_nodup e₁ e₁' e₂ e₂' h e with rfl | rfl | rfl | rfl
      · exact absurd hx (T.edge_ne _)
      · rfl
      · exact absurd hc.symm h12
      · exact absurd (hc.symm.trans h2.symm) h12
  have hB : (∃ d : Fin T.numCrossings × ZMod 4, χ (Sum.inl d) = χ (Sum.inr e₂)) ∨
      T.edge (Sum.inr e₂) = Sum.inr e₂' := by
    rcases hx : T.edge (Sum.inr e₂) with d | e
    · exact Or.inl ⟨d, by rw [← hx, hedge]⟩
    · right
      have hc : χ (Sum.inr e) = χ (Sum.inr e₂) := by rw [← hx, hedge]
      rcases end_mem_of_nodup e₁ e₁' e₂ e₂' h e with rfl | rfl | rfl | rfl
      · exact absurd hc h12
      · exact absurd (h1.trans hc) h12
      · exact absurd hx (T.edge_ne _)
      · rfl
  have hB' : T.edge (Sum.inr e₂) = Sum.inr e₂' →
      detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₂) = Sum.inr e₂' := fun hx =>
    detach_of_pair T.edge_edge hx (by simp [Ne.symm hn.1.2.1]) (by simp [Ne.symm hn.1.2.2])
      (by simp [Ne.symm hn.2.1.1]) (by simp [Ne.symm hn.2.1.2])
  rcases hA with ⟨dA, hdA⟩ | hA <;> rcases hB with ⟨dB, hdB⟩ | hB
  · exact ⟨_, _, hne dA dB (by rw [hdA, hdB]; exact h12)⟩
  · have hl : 0 < (closeUp T e₁ e₁' e₂ e₂' h hadj).loops := by simp [closeUp, hB' hB]
    exact ⟨_, _, PD.componentOf_ne_loopComponent _ dA ⟨0, hl⟩⟩
  · have hl : 0 < (closeUp T e₁ e₁' e₂ e₂' h hadj).loops := by simp [closeUp, hA]
    exact ⟨_, _, PD.componentOf_ne_loopComponent _ dB ⟨0, hl⟩⟩
  · have hl : 1 < (closeUp T e₁ e₁' e₂ e₂' h hadj).loops := by simp [closeUp, hA, hB' hB]
    exact ⟨PD.loopComponent _ ⟨0, by omega⟩, PD.loopComponent _ ⟨1, hl⟩, fun hc => by
      have := PD.loopComponent_injective _ hc
      simp at this⟩

/-- The value modulo `2` of an even integer is zero and that of an integer coprime to an even
integer is one. -/
theorem cast_zmod_two_of_even {p q : ℤ} (hp : Even p) (h : IsCoprime p q) :
    (p : ZMod 2) = 0 ∧ (q : ZMod 2) = 1 := by
  refine ⟨ZMod.intCast_eq_zero_iff_even.2 hp, ?_⟩
  have hq : ¬ Even q := fun hq => by
    have h2 : IsCoprime (2 : ℤ) 2 :=
      (h.of_isCoprime_of_dvd_left hp.two_dvd).of_isCoprime_of_dvd_right hq.two_dvd
    have : IsUnit (2 : ℤ) := isCoprime_self.1 h2
    rw [Int.isUnit_iff] at this
    omega
  have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact h01 _ fun h0 => hq (ZMod.intCast_eq_zero_iff_even.1 h0)

/-- **The numerator closure of a rational tangle `p/q` with `p` even is not a knot**: it has at
least two components. -/
theorem one_lt_numComponents_numerator_rationalTangle (a : List ℤ) (h : Even (fraction a).1) :
    1 < (numerator (rationalTangle a)).numComponentsB := by
  obtain ⟨χ, hedge, hopp, hNW, hNE, hSW, hSE⟩ := exists_colouring_rationalTangle a
  obtain ⟨hP, hQ⟩ := cast_zmod_two_of_even h (fraction_coprime a)
  rw [hP] at hNE hSE
  rw [hQ] at hSW hSE
  exact one_lt_numComponents_closeUp _ _ _ hedge hopp (hNW.trans hNE.symm) (hSW.trans hSE.symm)
    (by rw [hNW, hSW]; decide)

/-- **The denominator closure of a rational tangle `p/q` with `q` even is not a knot**: it has
at least two components. -/
theorem one_lt_numComponents_denominator_rationalTangle (a : List ℤ)
    (h : Even (fraction a).2) : 1 < (denominator (rationalTangle a)).numComponentsB := by
  obtain ⟨χ, hedge, hopp, hNW, hNE, hSW, hSE⟩ := exists_colouring_rationalTangle a
  obtain ⟨hQ, hP⟩ := cast_zmod_two_of_even h (fraction_coprime a).symm
  rw [hP] at hNE hSE
  rw [hQ] at hSW hSE
  exact one_lt_numComponents_closeUp _ _ _ hedge hopp (hNW.trans hSW.symm) (hNE.trans hSE.symm)
    (by rw [hNW, hNE]; decide)

/-- **A 2-bridge diagram `K[aₙ₋₁, …, a₁]` whose continued fraction has an even numerator is not
a diagram of a knot**: it has at least two components. -/
theorem one_lt_numComponents_twoBridge (a : List ℤ) (h : Even (fraction a).1) :
    1 < (twoBridge a).numComponentsB :=
  one_lt_numComponents_denominator_rationalTangle (0 :: a) h

/-- Darts of a tangle diagram with four ends that are joined by arcs, crossings and the two
closing arcs lie on one component of the closure. -/
theorem componentOf_closeUp_eq (T : TangleB.PD 2 2)
    {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2}
    (h : [e₁, e₁', e₂, e₂'].Nodup)
    (hadj : TangleB.PD.boundaryEquiv 2 2 e₁' ≠ TangleB.PD.boundaryEquiv 2 2 e₁ + 2)
    {d d' : Fin T.numCrossings × ZMod 4}
    (hj : Relation.EqvGen (fun x y => y = T.edge x ∨
      ((∃ c i, x = Sum.inl (c, i) ∧ y = Sum.inl (c, i + 2)) ∨
        (x = Sum.inr e₂ ∧ y = Sum.inr e₂')) ∨ (x = Sum.inr e₁ ∧ y = Sum.inr e₁'))
      (Sum.inl d) (Sum.inl d')) :
    (closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf d =
      (closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf d' := by
  have hn := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  have s1 := eqvGen_detach T.edge_edge T.edge_ne (a := Sum.inr e₁) (b := Sum.inr e₁')
    (by simp [hn.1.1])
    (r := fun x y => (∃ c i, x = Sum.inl (c, i) ∧ y = Sum.inl (c, i + 2)) ∨
      (x = Sum.inr e₂ ∧ y = Sum.inr e₂'))
    (by
      rintro x y (⟨c, i, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp
      · simp [Ne.symm hn.1.2.1, Ne.symm hn.1.2.2, Ne.symm hn.2.1.1, Ne.symm hn.2.1.2])
    hj (by simp) (by simp)
  have s2 := eqvGen_detach (detach_detach T.edge_edge (Sum.inr e₁) (Sum.inr e₁'))
    (detach_ne T.edge_ne (Sum.inr e₁) (Sum.inr e₁')) (a := Sum.inr e₂) (b := Sum.inr e₂')
    (by simp [hn.2.2])
    (r := fun x y => ∃ c i, x = Sum.inl (c, i) ∧ y = Sum.inl (c, i + 2))
    (by
      rintro x y ⟨c, i, rfl, rfl⟩
      simp)
    s1 (by simp) (by simp)
  -- the component of a point: that of a dart, nothing for an end
  have i2 : ∀ x, detach (detach T.edge (Sum.inr e₁) (Sum.inr e₁')) (Sum.inr e₂) (Sum.inr e₂')
      (detach (detach T.edge (Sum.inr e₁) (Sum.inr e₁')) (Sum.inr e₂) (Sum.inr e₂') x) = x :=
    detach_detach (detach_detach T.edge_edge _ _) _ _
  have key : ∀ x y : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2),
      Relation.EqvGen (fun x y =>
        y = detach (detach T.edge (Sum.inr e₁) (Sum.inr e₁')) (Sum.inr e₂) (Sum.inr e₂') x ∨
          ∃ c i, x = Sum.inl (c, i) ∧ y = Sum.inl (c, i + 2)) x y →
      Sum.elim (fun d : Fin T.numCrossings × ZMod 4 =>
          some ((closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf d)) (fun _ => none) x =
        Sum.elim (fun d : Fin T.numCrossings × ZMod 4 =>
          some ((closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf d)) (fun _ => none) y := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with rfl | ⟨c, i, rfl, rfl⟩
      · rcases x with d | e
        · obtain ⟨d', hd'⟩ := exists_detach_detach_inl T h d
          have hd : (closeUp T e₁ e₁' e₂ e₂' h hadj).edge d = d' :=
            pull_eq (ρ := Sum.getLeft?) (fun _ => rfl) hd'
          rw [hd']
          exact congrArg some (((closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf_edge d).symm.trans
            (congrArg (closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf hd))
        · rcases hσ : detach (detach T.edge (Sum.inr e₁) (Sum.inr e₁')) (Sum.inr e₂)
            (Sum.inr e₂') (Sum.inr e) with d | e'
          · exfalso
            obtain ⟨d', hd'⟩ := exists_detach_detach_inl T h d
            rw [← hσ, i2] at hd'
            simp at hd'
          · rfl
      · exact congrArg some ((closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf_opp (c, i)).symm
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  exact Option.some.inj (key _ _ s2)

/-- **A closure with one component.**  Let a tangle diagram with four ends have no closed
components and a colouring by two colours, constant along arcs, in which points of the same
colour are joined.  If the first closing arc joins ends of different colours, the closure has
exactly one component. -/
theorem numComponents_closeUp_eq_one (T : TangleB.PD 2 2)
    {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2}
    (h : [e₁, e₁', e₂, e₂'].Nodup)
    (hadj : TangleB.PD.boundaryEquiv 2 2 e₁' ≠ TangleB.PD.boundaryEquiv 2 2 e₁ + 2)
    (hl : T.loops = 0)
    {χ : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ZMod 2}
    (hedge : ∀ x, χ (T.edge x) = χ x)
    (hc : ∀ x y, χ x = χ y → Joined T.edge x y)
    (h1 : χ (Sum.inr e₁) ≠ χ (Sum.inr e₁')) :
    (closeUp T e₁ e₁' e₂ e₂' h hadj).numComponentsB = 1 := by
  have hn := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  -- all points are joined once the closing arcs are added
  have two : ∀ a b c : ZMod 2, a ≠ b → c = a ∨ c = b := by decide
  have hall : ∀ x, Relation.EqvGen (fun x y => y = T.edge x ∨
      ((∃ c i, x = Sum.inl (c, i) ∧ y = Sum.inl (c, i + 2)) ∨
        (x = Sum.inr e₂ ∧ y = Sum.inr e₂')) ∨ (x = Sum.inr e₁ ∧ y = Sum.inr e₁'))
      x (Sum.inr e₁) := by
    intro x
    have hJ : ∀ x y, Joined T.edge x y → Relation.EqvGen (fun x y => y = T.edge x ∨
        ((∃ c i, x = Sum.inl (c, i) ∧ y = Sum.inl (c, i + 2)) ∨
          (x = Sum.inr e₂ ∧ y = Sum.inr e₂')) ∨ (x = Sum.inr e₁ ∧ y = Sum.inr e₁')) x y :=
      fun x y hxy => by
        induction hxy with
        | rel x y hh =>
          rcases hh with hh | hh
          · exact Relation.EqvGen.rel _ _ (Or.inl hh)
          · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl (Or.inl hh)))
        | refl x => exact Relation.EqvGen.refl _
        | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    rcases two _ _ (χ x) h1 with hx | hx
    · exact hJ _ _ (hc _ _ hx)
    · exact Relation.EqvGen.trans _ _ _ (hJ _ _ (hc _ _ hx))
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have hdd : ∀ d d' : Fin T.numCrossings × ZMod 4,
      (closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf d =
        (closeUp T e₁ e₁' e₂ e₂' h hadj).componentOf d' :=
    fun d d' => componentOf_closeUp_eq T h hadj
      (Relation.EqvGen.trans _ _ _ (hall (Sum.inl d))
        (Relation.EqvGen.symm _ _ (hall (Sum.inl d'))))
  have hA : T.edge (Sum.inr e₁) ≠ Sum.inr e₁' := fun hh => h1 (by rw [← hh, hedge])
  have hloops : (closeUp T e₁ e₁' e₂ e₂' h hadj).loops =
      if detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₂) = Sum.inr e₂' then 1 else 0 := by
    simp [closeUp, hl, hA]
  -- the pairing after the first closing arc is added
  have i1 : ∀ x, detach T.edge (Sum.inr e₁) (Sum.inr e₁')
      (detach T.edge (Sum.inr e₁) (Sum.inr e₁') x) = x := detach_detach T.edge_edge _ _
  have n1 : ∀ x, detach T.edge (Sum.inr e₁) (Sum.inr e₁') x ≠ x := detach_ne T.edge_ne _ _
  have hL : detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₁) = Sum.inr e₁' :=
    detach_left T.edge_edge T.edge_ne (by simp [hn.1.1])
  have hR : detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₁') = Sum.inr e₁ :=
    detach_right T.edge_ne (by simp [hn.1.1])
  rw [← PD.card_component, Fintype.card_eq_one_iff]
  rcases Nat.eq_zero_or_pos T.numCrossings with h0 | hpos
  · -- no crossings: the closure is one curve without crossings
    have hB : detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₂) = Sum.inr e₂' := by
      rcases hσ : detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₂) with d | e
      · exact absurd d.1.isLt (by omega)
      · rcases end_mem_of_nodup e₁ e₁' e₂ e₂' h e with rfl | rfl | rfl | rfl
        · exfalso
          have := i1 (Sum.inr e₂)
          rw [hσ, hL] at this
          exact hn.2.1.1 (Sum.inr_injective this)
        · exfalso
          have := i1 (Sum.inr e₂)
          rw [hσ, hR] at this
          exact hn.1.2.1 (Sum.inr_injective this)
        · exact absurd hσ (n1 _)
        · rfl
    rw [if_pos hB] at hloops
    refine ⟨PD.loopComponent _ ⟨0, by rw [hloops]; exact Nat.one_pos⟩, fun y => ?_⟩
    rcases PD.exists_eq_componentOf_or_loopComponent _ y with ⟨d, rfl⟩ | ⟨k, rfl⟩
    · exact absurd (show d.1.val < T.numCrossings from d.1.isLt) (by omega)
    · congr 1
      exact Fin.ext (by have := lt_of_lt_of_eq k.isLt hloops; omega)
  · -- some crossing: no curve without crossings, and all darts on one component
    have hB : detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₂) ≠ Sum.inr e₂' := by
      intro hB
      have hB' : detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₂') = Sum.inr e₂ := by
        rw [← hB, i1]
      have hend : ∀ e, ∃ e', detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e) = Sum.inr e' := by
        intro e
        rcases end_mem_of_nodup e₁ e₁' e₂ e₂' h e with rfl | rfl | rfl | rfl
        · exact ⟨_, hL⟩
        · exact ⟨_, hR⟩
        · exact ⟨_, hB⟩
        · exact ⟨_, hB'⟩
      have hleft : ∀ x, (detach T.edge (Sum.inr e₁) (Sum.inr e₁') x).isLeft = x.isLeft := by
        rintro (d | e)
        · rcases hσ : detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inl d) with d' | e
          · rfl
          · exfalso
            obtain ⟨e', he'⟩ := hend e
            rw [← hσ, i1] at he'
            simp at he'
        · obtain ⟨e', he'⟩ := hend e
          rw [he']
          rfl
      have s1 := eqvGen_detach T.edge_edge T.edge_ne (a := Sum.inr e₁) (b := Sum.inr e₁')
        (by simp [hn.1.1])
        (r := fun x y => (∃ c i, x = Sum.inl (c, i) ∧ y = Sum.inl (c, i + 2)) ∨
          (x = Sum.inr e₂ ∧ y = Sum.inr e₂'))
        (by
          rintro x y (⟨c, i, rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · simp
          · simp [Ne.symm hn.1.2.1, Ne.symm hn.1.2.2, Ne.symm hn.2.1.1, Ne.symm hn.2.1.2])
        (Relation.EqvGen.trans _ _ _ (hall (Sum.inl (⟨0, hpos⟩, 0)))
          (Relation.EqvGen.symm _ _ (hall (Sum.inr e₂))))
        (by simp) (by simp [Ne.symm hn.1.2.1, Ne.symm hn.2.1.1])
      have key : ∀ x y : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2),
          Relation.EqvGen (fun x y => y = detach T.edge (Sum.inr e₁) (Sum.inr e₁') x ∨
            ((∃ c i, x = Sum.inl (c, i) ∧ y = Sum.inl (c, i + 2)) ∨
              (x = Sum.inr e₂ ∧ y = Sum.inr e₂'))) x y → x.isLeft = y.isLeft := by
        intro x y hxy
        induction hxy with
        | rel x y hxy =>
          rcases hxy with rfl | ⟨c, i, rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hleft x).symm
          · rfl
          · rfl
        | refl x => rfl
        | symm x y _ ih => exact ih.symm
        | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
      have := key _ _ s1
      simp at this
    rw [if_neg hB] at hloops
    refine ⟨PD.componentOf _ (⟨0, hpos⟩, 0), fun y => ?_⟩
    rcases PD.exists_eq_componentOf_or_loopComponent _ y with ⟨d, rfl⟩ | ⟨k, rfl⟩
    · exact hdd _ _
    · exact absurd (lt_of_lt_of_eq k.isLt hloops) (Nat.not_lt_zero _)

/-- **The numerator closure of a rational tangle `p/q` with `p` odd is a knot diagram**: it has
exactly one component. -/
theorem numComponents_numerator_rationalTangle_of_odd (a : List ℤ) (h : Odd (fraction a).1) :
    (numerator (rationalTangle a)).numComponentsB = 1 := by
  obtain ⟨χ, hedge, -, hNW, hNE, -, -, hc⟩ := hasColouring_rationalTangle a
  rw [ZMod.intCast_eq_one_iff_odd.2 h] at hNE
  exact numComponents_closeUp_eq_one _ _ _ (loops_rationalTangle a) hedge hc
    (by rw [hNW, hNE]; decide)

/-- **The denominator closure of a rational tangle `p/q` with `q` odd is a knot diagram**: it
has exactly one component. -/
theorem numComponents_denominator_rationalTangle_of_odd (a : List ℤ)
    (h : Odd (fraction a).2) : (denominator (rationalTangle a)).numComponentsB = 1 := by
  obtain ⟨χ, hedge, -, hNW, -, hSW, -, hc⟩ := hasColouring_rationalTangle a
  rw [ZMod.intCast_eq_one_iff_odd.2 h] at hSW
  exact numComponents_closeUp_eq_one _ _ _ (loops_rationalTangle a) hedge hc
    (by rw [hNW, hSW]; decide)

/-- **The numerator closure of a rational tangle `p/q` is a knot diagram exactly when `p` is
odd.** -/
theorem numComponents_numerator_rationalTangle_eq_one_iff (a : List ℤ) :
    (numerator (rationalTangle a)).numComponentsB = 1 ↔ Odd (fraction a).1 := by
  refine ⟨fun h => ?_, numComponents_numerator_rationalTangle_of_odd a⟩
  by_contra ho
  have := one_lt_numComponents_numerator_rationalTangle a (Int.not_odd_iff_even.1 ho)
  omega

/-- **The denominator closure of a rational tangle `p/q` is a knot diagram exactly when `q` is
odd.** -/
theorem numComponents_denominator_rationalTangle_eq_one_iff (a : List ℤ) :
    (denominator (rationalTangle a)).numComponentsB = 1 ↔ Odd (fraction a).2 := by
  refine ⟨fun h => ?_, numComponents_denominator_rationalTangle_of_odd a⟩
  by_contra ho
  have := one_lt_numComponents_denominator_rationalTangle a (Int.not_odd_iff_even.1 ho)
  omega

/-- **The 2-bridge diagram `K[aₙ₋₁, …, a₁]` is a knot diagram exactly when the numerator of its
continued fraction is odd.** -/
theorem numComponents_twoBridge_eq_one_iff (a : List ℤ) :
    (twoBridge a).numComponentsB = 1 ↔ Odd (fraction a).1 :=
  numComponents_denominator_rationalTangle_eq_one_iff (0 :: a)

/-- The continued fraction `[4, -2, -2, 3]` has the value `47/13`, and both closures of the
diagram of its rational tangle are knot diagrams with eleven crossings. -/
theorem closures_four_neg_two_neg_two_three :
    fraction [4, -2, -2, 3] = (47, 13) ∧
      (numerator (rationalTangle [4, -2, -2, 3])).numCrossings = 11 ∧
      (numerator (rationalTangle [4, -2, -2, 3])).numComponentsB = 1 ∧
      (denominator (rationalTangle [4, -2, -2, 3])).numComponentsB = 1 :=
  ⟨by decide, by decide, numComponents_numerator_rationalTangle_of_odd _ (by decide),
    numComponents_denominator_rationalTangle_of_odd _ (by decide)⟩

end Diagram
