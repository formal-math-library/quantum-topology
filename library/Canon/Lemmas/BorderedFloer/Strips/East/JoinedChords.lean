/-
The chords of two levels that merge.
-/
import Canon.BorderedFloer.CurveEnds

/-!
# The join from sheets

Give every sheet at most one chord of each of two neighbouring levels, such that a chord of the
lower one and a chord of the upper one are composable exactly when they share a sheet.  Then the
chords of the sheets after merging are the join of the two sets, with no chord lost when different
sheets keep different chords.

## Main results

* `BorderedFloer.Strips.East.mem_joinChordSets_iff`: the join.
* `BorderedFloer.Strips.East.card_joinChordSets`: the count.
-/

open Finset

namespace BorderedFloer.Strips.East

variable {n : ℕ} {ι : Type*} {ρ σ : Finset (Fin n × Fin n)} {a b : ι → Option (Fin n × Fin n)}

/-- The chord of a sheet after merging. -/
def mergedChord (a b : ι → Option (Fin n × Fin n)) (i : ι) : Option (Fin n × Fin n) :=
  Option.merge (fun e e' => (e.1, e'.2)) (a i) (b i)

/-- The composable pairs are the pairs on one sheet. -/
theorem mem_composablePairs_iff (hρ : ∀ e, e ∈ ρ ↔ ∃ i, a i = some e)
    (hσ : ∀ e, e ∈ σ ↔ ∃ i, b i = some e)
    (hsame : ∀ i e e', a i = some e → b i = some e' → e.2 = e'.1)
    (hcomp : ∀ i j e e', a i = some e → b j = some e' → e.2 = e'.1 → i = j)
    (P : (Fin n × Fin n) × Fin n × Fin n) :
    P ∈ composablePairs ρ σ ↔ ∃ i, a i = some P.1 ∧ b i = some P.2 := by
  simp only [composablePairs, mem_filter, mem_product, hρ, hσ]
  constructor
  · rintro ⟨⟨⟨i, hi⟩, j, hj⟩, he⟩
    obtain rfl := hcomp i j _ _ hi hj he
    exact ⟨i, hi, hj⟩
  · rintro ⟨i, hi, hj⟩
    exact ⟨⟨⟨i, hi⟩, i, hj⟩, hsame i _ _ hi hj⟩

/-- **The merged chords are the join.** -/
theorem mem_joinChordSets_iff (hρ : ∀ e, e ∈ ρ ↔ ∃ i, a i = some e)
    (hσ : ∀ e, e ∈ σ ↔ ∃ i, b i = some e)
    (ha : ∀ i j e, a i = some e → a j = some e → i = j)
    (hb : ∀ i j e, b i = some e → b j = some e → i = j)
    (hsame : ∀ i e e', a i = some e → b i = some e' → e.2 = e'.1)
    (hcomp : ∀ i j e e', a i = some e → b j = some e' → e.2 = e'.1 → i = j)
    (f : Fin n × Fin n) :
    f ∈ joinChordSets ρ σ ↔ ∃ i, mergedChord a b i = some f := by
  have hP := mem_composablePairs_iff hρ hσ hsame hcomp
  simp only [joinChordSets, mem_union, Finset.mem_sdiff, mem_image]
  constructor
  · rintro ((⟨hf, hn⟩ | ⟨hf, hn⟩) | ⟨P, hPm, rfl⟩)
    · obtain ⟨i, hi⟩ := (hρ f).1 hf
      cases h : b i with
      | none => exact ⟨i, by simp [mergedChord, hi, h]⟩
      | some e' => exact absurd ⟨(f, e'), (hP _).2 ⟨i, hi, h⟩, rfl⟩ hn
    · obtain ⟨i, hi⟩ := (hσ f).1 hf
      cases h : a i with
      | none => exact ⟨i, by simp [mergedChord, hi, h]⟩
      | some e => exact absurd ⟨(e, f), (hP _).2 ⟨i, h, hi⟩, rfl⟩ hn
    · obtain ⟨i, hi, hj⟩ := (hP P).1 hPm
      exact ⟨i, by simp [mergedChord, hi, hj]⟩
  · rintro ⟨i, hf⟩
    cases h : a i with
    | none =>
      cases h' : b i with
      | none => simp [mergedChord, h, h'] at hf
      | some e' =>
        simp [mergedChord, h, h'] at hf
        subst hf
        refine Or.inl (Or.inr ⟨(hσ _).2 ⟨i, h'⟩, ?_⟩)
        rintro ⟨P, hPm, hPf⟩
        obtain ⟨j, hj, hj'⟩ := (hP P).1 hPm
        obtain rfl := hb i j _ h' (hPf ▸ hj')
        simp [h] at hj
    | some e =>
      cases h' : b i with
      | none =>
        simp [mergedChord, h, h'] at hf
        subst hf
        refine Or.inl (Or.inl ⟨(hρ _).2 ⟨i, h⟩, ?_⟩)
        rintro ⟨P, hPm, hPf⟩
        obtain ⟨j, hj, hj'⟩ := (hP P).1 hPm
        obtain rfl := ha i j _ h (hPf ▸ hj)
        simp [h'] at hj'
      | some e' =>
        simp [mergedChord, h, h'] at hf
        exact Or.inr ⟨(e, e'), (hP _).2 ⟨i, h, h'⟩, hf⟩

/-- **No chord is lost.** -/
theorem card_joinChordSets [Fintype ι] (hρ : ∀ e, e ∈ ρ ↔ ∃ i, a i = some e)
    (hσ : ∀ e, e ∈ σ ↔ ∃ i, b i = some e)
    (ha : ∀ i j e, a i = some e → a j = some e → i = j)
    (hb : ∀ i j e, b i = some e → b j = some e → i = j)
    (hsame : ∀ i e e', a i = some e → b i = some e' → e.2 = e'.1)
    (hcomp : ∀ i j e e', a i = some e → b j = some e' → e.2 = e'.1 → i = j)
    (hinj : ∀ i j f, mergedChord a b i = some f → mergedChord a b j = some f → i = j) :
    (joinChordSets ρ σ).card + (composablePairs ρ σ).card = ρ.card + σ.card := by
  classical
  set A := univ.filter fun i => (a i).isSome
  set B := univ.filter fun i => (b i).isSome
  have hA : A.card = ρ.card := by
    refine card_bij (fun i hi => (a i).get (mem_filter.1 hi).2)
      (fun i hi => (hρ _).2 ⟨i, (Option.some_get _).symm⟩)
      (fun i hi j hj e => ha i j _ (Option.some_get _).symm (by rw [e, Option.some_get]))
      fun e he => ?_
    obtain ⟨i, hi⟩ := (hρ e).1 he
    exact ⟨i, mem_filter.2 ⟨mem_univ i, by simp [hi]⟩, by simp [hi]⟩
  have hB : B.card = σ.card := by
    refine card_bij (fun i hi => (b i).get (mem_filter.1 hi).2)
      (fun i hi => (hσ _).2 ⟨i, (Option.some_get _).symm⟩)
      (fun i hi j hj e => hb i j _ (Option.some_get _).symm (by rw [e, Option.some_get]))
      fun e he => ?_
    obtain ⟨i, hi⟩ := (hσ e).1 he
    exact ⟨i, mem_filter.2 ⟨mem_univ i, by simp [hi]⟩, by simp [hi]⟩
  have hP : (A ∩ B).card = (composablePairs ρ σ).card := by
    refine card_bij (fun i hi => ((a i).get (mem_filter.1 (mem_inter.1 hi).1).2,
        (b i).get (mem_filter.1 (mem_inter.1 hi).2).2))
      (fun i hi => (mem_composablePairs_iff hρ hσ hsame hcomp _).2
        ⟨i, (Option.some_get _).symm, (Option.some_get _).symm⟩)
      (fun i hi j hj e => ha i j _ (Option.some_get _).symm
        (by rw [(Prod.mk_inj.1 e).1, Option.some_get]))
      fun P hPm => ?_
    obtain ⟨i, hi, hj⟩ := (mem_composablePairs_iff hρ hσ hsame hcomp P).1 hPm
    exact ⟨i, by simp [A, B, hi, hj], by simp [hi, hj]⟩
  have hsome : ∀ i, i ∈ A ∪ B ↔ (mergedChord a b i).isSome := fun i => by
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and, mergedChord]
    cases a i <;> cases b i <;> simp
  have hJ : (A ∪ B).card = (joinChordSets ρ σ).card := by
    refine card_bij (fun i hi => (mergedChord a b i).get ((hsome i).1 hi))
      (fun i hi => (mem_joinChordSets_iff hρ hσ ha hb hsame hcomp _).2
        ⟨i, (Option.some_get _).symm⟩)
      (fun i hi j hj e => hinj i j _ (Option.some_get _).symm (by rw [e, Option.some_get]))
      fun f hf => ?_
    obtain ⟨i, hi⟩ := (mem_joinChordSets_iff hρ hσ ha hb hsame hcomp f).1 hf
    exact ⟨i, (hsome i).2 (by simp [hi]), by simp [hi]⟩
  rw [← hJ, ← hP, card_union_add_card_inter, hA, hB]

end BorderedFloer.Strips.East
