/-
The chords of a collision taken apart.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.JoinedChords
import Canon.Lemmas.BorderedFloer.Strips.East.SheetLog

/-!
# Taking the join of two levels apart

If no chord is lost in the join of two sets of chords with distinct starts and ends, every chord
of the join comes from one sheet with at most one chord of each level.  This gives the exponents
of the two levels at a puncture of the merged curve; they add up to that of the joined chord, and
for offsets in the order of the levels the rays between them are rays of ends of arcs.

## Main results

* `BorderedFloer.Strips.East.exists_chordSplit`: the chords of the two levels.
* `BorderedFloer.Strips.East.sum_pairExponent`: the exponents add up.
* `BorderedFloer.Strips.East.exists_angle_pairExponent`: the rays between them.
-/

open Finset
open scoped Real

noncomputable section

namespace BorderedFloer.Strips.East

/-- The exponent of an optional chord in each of two levels. -/
def pairExponent {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
    (a b : Option (Fin (4 * k) × Fin (4 * k))) : Fin 2 → ℝ :=
  ![a.elim 0 (exponent H), b.elim 0 (exponent H)]

/-- **The chords of the join taken apart.** -/
theorem exists_chordSplit {n : ℕ} {ρ σ : Finset (Fin n × Fin n)}
    (hρ : Set.InjOn Prod.snd (ρ : Set (Fin n × Fin n)))
    (hσ : Set.InjOn Prod.fst (σ : Set (Fin n × Fin n)))
    (hcard : (joinChordSets ρ σ).card + (composablePairs ρ σ).card = ρ.card + σ.card) :
    ∃ a b : {f // f ∈ joinChordSets ρ σ} → Option (Fin n × Fin n),
      (∀ e, e ∈ ρ ↔ ∃ f, a f = some e) ∧ (∀ e, e ∈ σ ↔ ∃ f, b f = some e) ∧
      (∀ f g e, a f = some e → a g = some e → f = g) ∧
      (∀ f g e, b f = some e → b g = some e → f = g) ∧
      (∀ f e e', a f = some e → b f = some e' → e.2 = e'.1) ∧
      ∀ f : {f // f ∈ joinChordSets ρ σ}, mergedChord a b f = some f.1 := by
  classical
  set P := composablePairs ρ σ
  have hP : ∀ q ∈ P, q.1 ∈ ρ ∧ q.2 ∈ σ ∧ q.1.2 = q.2.1 := fun q hq => by
    simpa [P, composablePairs, and_assoc] using hq
  have hfst : Set.InjOn Prod.fst (P : Set _) := fun q hq q' hq' e => Prod.ext e
    (hσ (hP q hq).2.1 (hP q' hq').2.1 ((hP q hq).2.2.symm.trans (e ▸ (hP q' hq').2.2)))
  have hsnd : Set.InjOn Prod.snd (P : Set _) := fun q hq q' hq' e => Prod.ext
    (hρ (hP q hq).1 (hP q' hq').1 ((hP q hq).2.2.trans (e ▸ (hP q' hq').2.2.symm))) e
  let ι := {e // e ∈ ρ \ P.image Prod.fst} ⊕ {e // e ∈ σ \ P.image Prod.snd} ⊕ {q // q ∈ P}
  let a : ι → Option (Fin n × Fin n) :=
    Sum.elim (fun e => some e.1) (Sum.elim (fun _ => none) fun q => some q.1.1)
  let b : ι → Option (Fin n × Fin n) :=
    Sum.elim (fun _ => none) (Sum.elim (fun e => some e.1) fun q => some q.1.2)
  have hra : ∀ e, e ∈ ρ ↔ ∃ i, a i = some e := fun e => by
    refine ⟨fun he => ?_, ?_⟩
    · by_cases h : e ∈ P.image Prod.fst
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 h
        exact ⟨.inr (.inr ⟨q, hq⟩), rfl⟩
      · exact ⟨.inl ⟨e, mem_sdiff.2 ⟨he, h⟩⟩, rfl⟩
    · rintro ⟨⟨e', he'⟩ | ⟨e', he'⟩ | ⟨q, hq⟩, h⟩ <;> simp [a] at h <;> subst h
      · exact (mem_sdiff.1 he').1
      · exact (hP q hq).1
  have hrb : ∀ e, e ∈ σ ↔ ∃ i, b i = some e := fun e => by
    refine ⟨fun he => ?_, ?_⟩
    · by_cases h : e ∈ P.image Prod.snd
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 h
        exact ⟨.inr (.inr ⟨q, hq⟩), rfl⟩
      · exact ⟨.inr (.inl ⟨e, mem_sdiff.2 ⟨he, h⟩⟩), rfl⟩
    · rintro ⟨⟨e', he'⟩ | ⟨e', he'⟩ | ⟨q, hq⟩, h⟩ <;> simp [b] at h <;> subst h
      · exact (mem_sdiff.1 he').1
      · exact (hP q hq).2.1
  have ha : ∀ i j e, a i = some e → a j = some e → i = j := by
    rintro (⟨e₁, h₁⟩ | ⟨e₁, h₁⟩ | ⟨q₁, h₁⟩) (⟨e₂, h₂⟩ | ⟨e₂, h₂⟩ | ⟨q₂, h₂⟩) e hi hj <;>
      simp [a] at hi hj <;> subst hi
    · subst hj; rfl
    · exact absurd (mem_image.2 ⟨q₂, h₂, hj⟩) (mem_sdiff.1 h₁).2
    · exact absurd (mem_image.2 ⟨q₁, h₁, hj.symm⟩) (mem_sdiff.1 h₂).2
    · obtain rfl := hfst h₁ h₂ hj.symm; rfl
  have hb : ∀ i j e, b i = some e → b j = some e → i = j := by
    rintro (⟨e₁, h₁⟩ | ⟨e₁, h₁⟩ | ⟨q₁, h₁⟩) (⟨e₂, h₂⟩ | ⟨e₂, h₂⟩ | ⟨q₂, h₂⟩) e hi hj <;>
      simp [b] at hi hj <;> subst hi
    · subst hj; rfl
    · exact absurd (mem_image.2 ⟨q₂, h₂, hj⟩) (mem_sdiff.1 h₁).2
    · exact absurd (mem_image.2 ⟨q₁, h₁, hj.symm⟩) (mem_sdiff.1 h₂).2
    · obtain rfl := hsnd h₁ h₂ hj.symm; rfl
  have hsame : ∀ i e e', a i = some e → b i = some e' → e.2 = e'.1 := by
    rintro (⟨e₁, h₁⟩ | ⟨e₁, h₁⟩ | ⟨q₁, h₁⟩) e e' hi hj <;> simp [a, b] at hi hj
    subst hi hj
    exact (hP q₁ h₁).2.2
  have hcomp : ∀ i j e e', a i = some e → b j = some e' → e.2 = e'.1 → i = j := by
    intro i j e e' hi hj h
    have hq : (e, e') ∈ P := by
      simp only [P, composablePairs, Finset.mem_filter, mem_product]
      exact ⟨⟨(hra e).2 ⟨i, hi⟩, (hrb e').2 ⟨j, hj⟩⟩, h⟩
    exact (ha i (.inr (.inr ⟨_, hq⟩)) e hi rfl).trans (hb (.inr (.inr ⟨_, hq⟩)) j e' rfl hj)
  have hmem := mem_joinChordSets_iff hra hrb ha hb hsame hcomp
  have hsome : ∀ i, (mergedChord a b i).isSome := by
    rintro (i | i | i) <;> simp [mergedChord, a, b]
  let φ : ι → {f // f ∈ joinChordSets ρ σ} := fun i =>
    ⟨(mergedChord a b i).get (hsome i), (hmem _).2 ⟨i, (Option.some_get _).symm⟩⟩
  have hφ : Function.Bijective φ := by
    refine (Fintype.bijective_iff_surjective_and_card φ).2 ⟨fun f => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := (hmem f.1).1 f.2
      exact ⟨i, Subtype.ext (by simp [φ, hi])⟩
    · have h1 : (ρ \ P.image Prod.fst).card + P.card = ρ.card := by
        rw [← card_image_of_injOn hfst]
        exact card_sdiff_add_card_eq_card (image_subset_iff.2 fun q hq => (hP q hq).1)
      have h2 : (σ \ P.image Prod.snd).card + P.card = σ.card := by
        rw [← card_image_of_injOn hsnd]
        exact card_sdiff_add_card_eq_card (image_subset_iff.2 fun q hq => (hP q hq).2.1)
      simp only [ι, Fintype.card_sum, Fintype.card_coe]
      have : (joinChordSets ρ σ).card + P.card = ρ.card + σ.card := hcard
      omega
  let ψ := (Equiv.ofBijective φ hφ).symm
  refine ⟨a ∘ ψ, b ∘ ψ, fun e => (hra e).trans ψ.surjective.exists,
    fun e => (hrb e).trans ψ.surjective.exists,
    fun f g e hf hg => ψ.injective (ha _ _ e hf hg),
    fun f g e hf hg => ψ.injective (hb _ _ e hf hg), fun f => hsame _, fun f => ?_⟩
  have h : φ (ψ f) = f := Equiv.ofBijective_apply_symm_apply φ hφ f
  conv_rhs => rw [← h]
  exact (Option.some_get _).symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {a b : Option (Fin (4 * k) × Fin (4 * k))} {f : Fin (4 * k) × Fin (4 * k)}

/-- Exponents of increasing chords are positive. -/
theorem pairExponent_nonneg (ha : ∀ e, a = some e → e.1 < e.2) (hb : ∀ e, b = some e → e.1 < e.2)
    (j : Fin 2) : 0 ≤ pairExponent H a b j := by
  have hpos : ∀ e : Fin (4 * k) × Fin (4 * k), e.1 < e.2 → 0 ≤ exponent H e := fun e he =>
    div_nonneg (sub_nonneg.2 (H.angle_spec.1 he).le) Real.pi_pos.le
  fin_cases j
  · rcases a with _ | e
    · exact le_refl (0 : ℝ)
    · exact hpos e (ha e rfl)
  · rcases b with _ | e
    · exact le_refl (0 : ℝ)
    · exact hpos e (hb e rfl)

/-- **The exponents add up.** -/
theorem sum_pairExponent (hsame : ∀ e e', a = some e → b = some e' → e.2 = e'.1)
    (hf : Option.merge (fun e e' => (e.1, e'.2)) a b = some f) :
    ∑ j, pairExponent H a b j = exponent H f := by
  rcases a with _ | e <;> rcases b with _ | e' <;> simp [pairExponent] at hf ⊢
  · rw [hf]
  · rw [hf]
  · rw [← hf, exponent, exponent, exponent, hsame e e' rfl rfl]
    ring

/-- **The rays between the levels.**  With the lower level below the upper one the angle of the
final point plus the exponents above a height that is none of the offsets is an angle of an end of
an arc. -/
theorem exists_angle_pairExponent (hsame : ∀ e e', a = some e → b = some e' → e.2 = e'.1)
    (hf : Option.merge (fun e e' => (e.1, e'.2)) a b = some f) {δ : Fin 2 → ℝ} (hδ : δ 0 < δ 1)
    (s : ℝ) : ∃ q : Fin (4 * k),
      H.angle f.2 + π * ∑ j, (if s < δ j then pairExponent H a b j else 0) = H.angle q := by
  have hπ := Real.pi_pos.ne'
  have he : ∀ e : Fin (4 * k) × Fin (4 * k),
      H.angle e.2 + π * exponent H e = H.angle e.1 := fun e => by
    rw [exponent, mul_div_cancel₀ _ hπ]
    ring
  rw [Fin.sum_univ_two]
  simp only [pairExponent, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h1 : s < δ 1
  · by_cases h0 : s < δ 0
    · have := sum_pairExponent (H := H) hsame hf
      rw [Fin.sum_univ_two] at this
      simp only [pairExponent, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      exact ⟨f.1, by rw [if_pos h0, if_pos h1, this, he]⟩
    · rw [if_neg h0, if_pos h1, zero_add]
      rcases b with _ | e'
      · exact ⟨f.2, by simp⟩
      · refine ⟨e'.1, ?_⟩
        have h2 : f.2 = e'.2 := by rcases a with _ | e <;> simp at hf <;> rw [← hf]
        rw [h2]
        exact he e'
  · exact ⟨f.2, by rw [if_neg h1, if_neg fun h => h1 (h.trans hδ)]; simp⟩

end BorderedFloer.Strips.East
