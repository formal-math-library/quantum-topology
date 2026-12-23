/-
The pairs of discs of a weak splitting or a weak shuffle.
-/
import Canon.BorderedFloer.CurveEnds
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleChords
import Canon.Lemmas.BorderedFloer.Strips.East.DoublePair

/-!
# The discs of a weak splitting or shuffle

A curve with a set of chords replaced by a weak splitting or a weak shuffle of it has at that
height two punctures with the new chords.  About them there is, as small as wanted, a pair of
discs whose exponents are those of the old and the new chords.

## Main definitions

* `BorderedFloer.Strips.East.DoublePair.HasChords`: the chords of a pair of discs.

## Main results

* `BorderedFloer.Strips.East.exists_doublePair`: the pairs exist.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer StripCover

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The pair of discs carries the chords `cs` of `τ`, and `σ` is `τ` with their two outer chords in
their place, the second only where its exponent is not zero. -/
structure DoublePair.HasChords {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}
    (D : DoublePair M t₀) (σ τ : Finset (Fin (4 * k) × Fin (4 * k)))
    (cs : Bool → Fin (4 * k) × Fin (4 * k)) : Prop where
  /-- The angles of the two sheets. -/
  angle_eq : D.angle = H.angle (cs true).2 ∧
    D.angle + (D.left - D.lower) * π = H.angle (cs false).2
  /-- The exponents of the two sheets. -/
  exponent_sheet : exponent H (cs true) = D.left + D.right - D.lower ∧
    exponent H (cs false) = D.lower
  /-- The exponents at the two preimages. -/
  exponent_root : exponent H ((cs false).1, (cs true).2) = D.left ∧
    exponent H ((cs true).1, (cs false).2) = D.right
  /-- The order of the ends. -/
  lt : (cs true).1 < (cs true).2 ∧ (cs false).1 < (cs false).2 ∧
    (cs false).1 < (cs true).2 ∧ (cs true).1 ≤ (cs false).2
  /-- Without a second preimage the two chords are composable. -/
  right_eq_zero_iff : D.right = 0 ↔ (cs true).1 = (cs false).2
  /-- The chords are two of the set. -/
  mem : cs true ∈ τ ∧ cs false ∈ τ ∧ cs true ≠ cs false
  /-- The other set. -/
  mem_iff : ∀ c, c ∈ σ ↔ (c ∈ τ ∧ c ≠ cs true ∧ c ≠ cs false) ∨
    c = ((cs false).1, (cs true).2) ∨ (D.right ≠ 0 ∧ c = ((cs true).1, (cs false).2))
  /-- Its new chords are new. -/
  fresh : ((cs false).1, (cs true).2) ∉ τ ∧ (D.right ≠ 0 → ((cs true).1, (cs false).2) ∉ τ ∧
    ((cs true).1, (cs false).2) ≠ ((cs false).1, (cs true).2))

variable [BorderedRiemannSurface X] {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {τ : Finset (Fin (4 * k) × Fin (4 * k))}

/-- The discs of two chords of one height with the exponents of a split or interleaved pair. -/
private theorem exists_pair (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {t₀ : ℝ}
    {q : Bool → X} (hq : ∀ b, q b ∈ E) (hvq : ∀ b, v (q b) = 1 + t₀ * Complex.I)
    (hne : q true ≠ q false) {cs : Bool → Fin (4 * k) × Fin (4 * k)}
    (hch : ∀ b, H.HasChord u (q b) (cs b)) {a b c : ℝ} (habc : 0 < a ∧ 0 ≤ b ∧
      (a - c) * (b - c) < 0)
    (ht : exponent H (cs true) = a + b - c) (hf : exponent H (cs false) = c)
    (hang : H.angle (cs false).2 = H.angle (cs true).2 + (a - c) * π) :
    ∃ D : DoublePair M t₀, D.radius ≤ R₀ ∧ D.puncture = q ∧ D.angle = H.angle (cs true).2 ∧
      D.left = a ∧ D.right = b ∧ D.lower = c := by
  choose i g _ hd using fun b => eventually_isMergeDisc M h hV hJ (hq b) (hvq b) (hch b)
  obtain ⟨R, hR, hR0, hRle⟩ : ∃ R, (∀ b, IsMergeDisc M t₀ (q b) (i b) R (H.angle (cs b).2)
      (exponent H (cs b)) (g b)) ∧ (0 : ℝ) < R ∧ R ≤ R₀ :=
    ((eventually_all.2 hd).and ((eventually_mem_nhdsWithin : ∀ᶠ R in 𝓝[>] (0 : ℝ), R ∈ Ioi 0).and
      ((eventually_le_nhds hR₀).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨⟨q, i, H.angle (cs true).2, g, a, b, c, R, ⟨R / 4, R / 2, by
    linarith, by linarith⟩, half_lt_self hR0, hne, habc,
      fun l => ?_⟩, hRle, rfl, rfl, rfl, rfl, rfl⟩
  cases l
  · simpa [hf, hang] using hR false
  · simpa [ht] using hR true

/-- **The pairs exist**, as small as wanted. -/
theorem exists_doublePair (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {l : ℕ} (hl : l < ρs.length)
    (h : IsSimpleCurve H Js x y (ρs.set l τ) Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hτ : IsWeakSplitting ρs[l] τ ∨ IsWeakShuffle ρs[l] τ)
    {t : Fin (ρs.set l τ).length → ℝ}
    {lab : E → Fin (ρs.set l τ).length × (Fin (4 * k) × Fin (4 * k))}
    (hlab : BijOn lab univ {e | e.2 ∈ (ρs.set l τ)[(e.1 : ℕ)]})
    (hch : ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ (i₀ : Fin (ρs.set l τ).length) (D : DoublePair M (t i₀))
      (cs : Bool → Fin (4 * k) × Fin (4 * k)),
      (i₀ : ℕ) = l ∧ D.radius ≤ R₀ ∧ D.HasChords ρs[l] τ cs ∧
      ∀ b, ∃ hb : D.puncture b ∈ E, lab ⟨D.puncture b, hb⟩ = (i₀, cs b) := by
  set i₀ : Fin (ρs.set l τ).length := ⟨l, by rwa [List.length_set]⟩
  have hpre : ∀ e ∈ τ, ∃ q : E, lab q = (i₀, e) := fun e he => by
    obtain ⟨q, -, hq⟩ := hlab.surjOn
      (show (i₀, e) ∈ {e : Fin (ρs.set l τ).length × _ | e.2 ∈ (ρs.set l τ)[(e.1 : ℕ)]} by
        simpa [i₀] using he)
    exact ⟨q, hq⟩
  have key : ∀ {a b c : ℝ} {cs : Bool → Fin (4 * k) × Fin (4 * k)},
      (∀ b', cs b' ∈ τ) → cs true ≠ cs false → 0 < a ∧ 0 ≤ b ∧ (a - c) * (b - c) < 0 →
      exponent H (cs true) = a + b - c → exponent H (cs false) = c →
      H.angle (cs false).2 = H.angle (cs true).2 + (a - c) * π →
      ∃ D : DoublePair M (t i₀), D.radius ≤ R₀ ∧
        (∀ b', ∃ hb : D.puncture b' ∈ E, lab ⟨D.puncture b', hb⟩ = (i₀, cs b')) ∧
        D.angle = H.angle (cs true).2 ∧ D.left = a ∧ D.right = b ∧ D.lower = c := by
    intro a b c cs hmem hne habc ht hf hang
    choose q hq using fun b' => hpre _ (hmem b')
    obtain ⟨D, hD, hpu, hrest⟩ := exists_pair M hR₀ h hV hJ (t₀ := t i₀) (q := fun b' => (q b' : X))
      (fun b' => (q b').2) (fun b' => by rw [(hch (q b')).1, hq b'])
      (fun e => hne (by
        have := (hq true).symm.trans ((congrArg lab (Subtype.ext e)).trans (hq false))
        exact congrArg Prod.snd this))
      (fun b' => by simpa [hq b'] using (hch (q b')).2) habc ht hf hang
    exact ⟨D, hD, fun b' => ⟨by rw [hpu]; exact (q b').2, by simpa [hpu] using hq b'⟩, hrest⟩
  have hπ := Real.pi_pos
  rcases hτ with ⟨a, b, c, hab, hbc, hac, hab', hbc', rfl⟩ |
    ⟨a, b, c, d, hab, hbc, hcd, had, hbc', hac', hbd', rfl⟩
  · obtain ⟨e1, e2⟩ := signs_of_split (H := H) hab hbc
    obtain ⟨D, hD, hlabD, hang, hl', hr', hlo⟩ := key (a := exponent H (a, c)) (b := 0)
      (c := exponent H (a, b)) (cs := fun b' => if b' then (b, c) else (a, b))
      (fun b' => by cases b' <;> simp) (by simp [hab.ne'])
      ⟨div_pos (sub_pos.2 (H.angle_spec.1 (hab.trans hbc))) hπ, le_rfl, e2⟩
      (by simp only [if_true]; linarith) (by simp) (by
        simp only [Bool.false_eq_true, if_false, if_true]
        rw [e1, mul_comm _ π, pi_mul_exponent]
        ring)
    refine ⟨i₀, D, _, rfl, hD, ?_, hlabD⟩
    simp only [if_true] at hang
    refine ⟨⟨by simp [hang], ?_⟩, ⟨by simp [hl', hr', hlo]; linarith, by simp [hlo]⟩,
      ⟨by simp [hl'], by simp [hr', exponent]⟩, ⟨by simpa using hbc, by simpa using hab,
        by simpa using hab.trans hbc, by simp⟩, by simp [hr'],
      ⟨by simp, by simp, by simp [hab.ne']⟩, fun e => ?_, ⟨?_, by simp [hr']⟩⟩
    · simp only [Bool.false_eq_true, if_false, hang, hl', hlo]
      rw [e1, mul_comm _ π, pi_mul_exponent]
      ring
    · simp only [Bool.false_eq_true, if_false, if_true, hr', ne_eq, not_true, false_and, or_false,
        Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro he
        by_cases hec : e = (a, c)
        · exact .inr hec
        · exact .inl ⟨.inr (.inr ⟨hec, he⟩), fun e' => hbc' (e' ▸ he), fun e' => hab' (e' ▸ he)⟩
      · rintro (⟨(rfl | rfl | ⟨-, he⟩), h1, h2⟩ | rfl)
        exacts [absurd rfl h2, absurd rfl h1, he, hac]
    · simp [Prod.ext_iff, hbc.ne', hab.ne]
  · obtain ⟨e1, e2⟩ := signs_of_interleaved (H := H) hab hcd
    obtain ⟨D, hD, hlabD, hang, hl', hr', hlo⟩ := key (a := exponent H (a, d))
      (b := exponent H (b, c)) (c := exponent H (a, c))
      (cs := fun b' => if b' then (b, d) else (a, c))
      (fun b' => by cases b' <;> simp) (by simp [hab.ne'])
      ⟨div_pos (sub_pos.2 (H.angle_spec.1 (hab.trans (hbc.trans hcd)))) hπ,
        (div_pos (sub_pos.2 (H.angle_spec.1 hbc)) hπ).le, e2⟩
      (by simp only [if_true]; linarith) (by simp) (by
        simp only [Bool.false_eq_true, if_false, if_true]
        rw [sub_mul, mul_comm _ π, pi_mul_exponent, mul_comm _ π, pi_mul_exponent]
        ring)
    refine ⟨i₀, D, _, rfl, hD, ?_, hlabD⟩
    simp only [if_true] at hang
    have hr0 : D.right ≠ 0 := by
      rw [hr']
      exact (div_pos (sub_pos.2 (H.angle_spec.1 hbc)) hπ).ne'
    refine ⟨⟨by simp [hang], ?_⟩, ⟨by simp [hl', hr', hlo]; linarith, by simp [hlo]⟩,
      ⟨by simp [hl'], by simp [hr']⟩, ⟨by simpa using hbc.trans hcd, by simpa using hab.trans hbc,
        by simpa using hab.trans (hbc.trans hcd), by simpa using hbc.le⟩,
      by simp [hr0, hbc.ne], ⟨by simp, by simp, by simp [hab.ne']⟩, fun e => ?_,
      ⟨?_, fun _ => ⟨?_, ?_⟩⟩⟩
    · simp only [Bool.false_eq_true, if_false, hang, hl', hlo]
      rw [sub_mul, mul_comm _ π, pi_mul_exponent, mul_comm _ π, pi_mul_exponent]
      ring
    · simp only [Bool.false_eq_true, if_false, if_true, ne_eq, hr0, not_false_eq_true, true_and,
        Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro he
        by_cases hed : e = (a, d)
        · exact .inr (.inl hed)
        by_cases hec : e = (b, c)
        · exact .inr (.inr hec)
        exact .inl ⟨.inr (.inr ⟨hec, hed, he⟩), fun e' => hbd' (e' ▸ he), fun e' => hac' (e' ▸ he)⟩
      · rintro (⟨(rfl | rfl | ⟨-, -, he⟩), h1, h2⟩ | rfl | rfl)
        exacts [absurd rfl h2, absurd rfl h1, he, had, hbc']
    · simp [Prod.ext_iff, hcd.ne', hab.ne]
    · simp [Prod.ext_iff, hcd.ne, hab.ne']
    · simp [Prod.ext_iff, hab.ne']

end BorderedFloer.Strips.East
