/-
Equivalence of reduced collections of pulled tight curves with one type D structure.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.SelfMeeting
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Invariant

/-!
# Equivalence of collections with one type D structure

Running a curve backwards keeps it pulled tight.  So, as soon as pulled tight curves that are
freely homotopic are regularly homotopic, no two components of a reduced collection of pulled
tight curves are parallel, and two such collections with one type D structure are equivalent.

## Main statements

* `BorderedFloer.CurveUniqueness.isPulledTight_reverse`: reversal keeps curves pulled tight.
* `BorderedFloer.CurveUniqueness.exists_equiv_isEquivalent`: uniqueness up to equivalence.
-/

open Set

noncomputable section

namespace BorderedFloer.CurveUniqueness

open PuncturedTorus CurvePosition

/-- A closed curve run backwards meets itself at least as often. -/
theorem encard_selfMeetings_le_reverse {γ : ℝ → ℝ × ℝ} (hγ : IsClosedCurve γ) :
    (selfMeetings γ).encard ≤ (selfMeetings fun t => γ (-t)).encard := by
  obtain ⟨P, hP⟩ := hγ.2.1
  have hfract : ∀ a ∈ Ico (0 : ℝ) 1, Int.fract (-Int.fract (-a)) = a := fun a ha =>
    Int.fract_eq_iff.2 ⟨ha.1, ha.2, ⟨⌊-a⌋, by rw [Int.fract]; ring⟩⟩
  have hval : ∀ a : ℝ, γ (-Int.fract (-a)) = γ a + (⌊-a⌋ : ℝ) • latticePoint P := fun a => by
    rw [← apply_add_intCast hP, Int.fract]
    ring_nf
  refine encard_le_encard_of_injOn (f := fun x => (Int.fract (-x.1), Int.fract (-x.2)))
    (fun x hx => ?_) fun x hx y hy e => ?_
  · obtain ⟨h1, h2, hne, p, hp⟩ := hx
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      fun e => hne (by rw [← hfract _ h1, ← hfract _ h2]; exact congrArg (fun r => Int.fract (-r)) e),
      p + ⌊-x.1⌋ • P - ⌊-x.2⌋ • P, ?_⟩
    show γ (-Int.fract (-x.1)) = γ (-Int.fract (-x.2)) + _
    rw [hval, hval, hp, sub_eq_add_neg (p + _), latticePoint_add, latticePoint_add,
      latticePoint_neg, latticePoint_zsmul, latticePoint_zsmul]
    abel
  · rw [Prod.mk.injEq] at e
    exact Prod.ext
      (by rw [← hfract _ hx.1, ← hfract _ hy.1]; exact congrArg (fun r => Int.fract (-r)) e.1)
      (by rw [← hfract _ hx.2.1, ← hfract _ hy.2.1]; exact congrArg (fun r => Int.fract (-r)) e.2)

/-- A closed curve run backwards has as many self-intersections. -/
theorem encard_selfIntersections_reverse {γ : ℝ → ℝ × ℝ} (hγ : IsClosedCurve γ) :
    (selfIntersections fun t => γ (-t)).encard = (selfIntersections γ).encard := by
  have double : ∀ a b : ℕ∞, a + a ≤ b + b → a ≤ b := fun a b h => by
    by_contra hlt
    rw [not_le] at hlt
    exact (ENat.add_lt_add hlt hlt).not_ge h
  refine le_antisymm (double _ _ ?_) (double _ _ ?_) <;>
    rw [← encard_selfMeetings, ← encard_selfMeetings]
  · simpa using encard_selfMeetings_le_reverse (isClosedCurve_reverse hγ)
  · exact encard_selfMeetings_le_reverse hγ

/-- A decorated curve run backwards is pulled tight when the curve is. -/
theorem isPulledTight_reverse {c d : DecoratedCurve} (hc : c.IsPulledTight)
    (hd : d.curve = fun t => c.curve (-t)) : d.IsPulledTight := by
  refine ⟨fun x h => hc.1 x ?_, fun γ hγ h => ?_⟩
  · simpa [hd] using isFreelyHomotopic_reverse h
  · rw [hd, encard_selfIntersections_reverse c.isImmersed.1]
    refine le_of_le_of_eq (hc.2 _ (isImmersedCurve_reverse hγ) ?_)
      (encard_selfIntersections_reverse hγ.1)
    simpa [hd] using isFreelyHomotopic_reverse h

/-- **Uniqueness**: if freely homotopic pulled tight curves are regularly homotopic, two reduced
collections of pulled tight curves with one type D structure are equivalent. -/
theorem exists_equiv_isEquivalent
    (hreg : ∀ c c' : DecoratedCurve, ¬ c.IsProperPower → c.IsPulledTight → c'.IsPulledTight →
      IsFreelyHomotopic c.curve c'.curve → IsRegularlyHomotopic c.curve c'.curve)
    {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G} {H : ℝ × ℝ ≃ₜ ℝ × ℝ} {r r' : ℕ}
    {C : Fin r → DecoratedCurve} {C' : Fin r' → DecoratedCurve}
    (hper : ∀ c, ¬ (C c).IsProperPower) (hC : IsReducedCollection C)
    (ht : ∀ c, (C c).IsPulledTight) (hper' : ∀ c, ¬ (C' c).IsProperPower)
    (hC' : IsReducedCollection C')
    (ht' : ∀ c, (C' c).IsPulledTight) (h : IsTypeDOfCurves N C H) (h' : IsTypeDOfCurves N C' H) :
    ∃ e : Fin r ≃ Fin r', ∀ c, DecoratedCurve.IsEquivalent {C c} {C' (e c)} := by
  let rev : DecoratedCurve → DecoratedCurve := fun c =>
    ⟨fun t => c.curve (-t), c.rank, c.monodromy, c.rank_pos, isImmersedCurve_reverse c.isImmersed⟩
  have hrev : ∀ c c' : DecoratedCurve, ¬ c.IsProperPower → c.IsPulledTight → c'.IsPulledTight →
      IsFreelyHomotopic c.curve (fun t => c'.curve (-t)) →
      IsRegularlyHomotopic c.curve fun t => c'.curve (-t) := fun c c' hc hct hct' hh =>
    hreg c (rev c') hc hct (isPulledTight_reverse hct' rfl) hh
  have hne : ∀ {s : ℕ} {D : Fin s → DecoratedCurve}, (∀ c, ¬ (D c).IsProperPower) →
      IsReducedCollection D →
      (∀ c, (D c).IsPulledTight) → Pairwise fun a b => ¬ IsParallel (D a).curve (D b).curve :=
    fun {s D} hDp hD hDt a b hab hp => hp.elim
      (fun hh => (hD.2 hab).1 (hreg _ _ (hDp a) (hDt a) (hDt b) hh))
      fun hh => (hD.2 hab).2 (hrev _ _ (hDp a) (hDt a) (hDt b) hh)
  obtain ⟨σ, hσ⟩ := exists_equiv_of_isTypeDOfCurves hper (hne hper hC ht) hper'
    (hne hper' hC' ht') h h'
  refine ⟨σ, fun c => Relation.EqvGen.rel _ _ ⟨0, Or.inl ⟨C c, C' (σ c), Or.inl ?_, rfl, rfl⟩⟩⟩
  obtain ⟨Λ, ⟨hh, hv⟩ | ⟨hh, hv⟩⟩ := hσ c
  · exact ⟨Λ, Or.inl ⟨hreg _ _ (hper c) (ht c) (ht' _) hh, hv⟩⟩
  · exact ⟨Λ, Or.inr ⟨hrev _ _ (hper c) (ht c) (ht' _) hh, hv⟩⟩

end BorderedFloer.CurveUniqueness
