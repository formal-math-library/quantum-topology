/-
The sets of chords of a curve have sections over the pairs met along it.
-/
import Canon.Lemmas.BorderedFloer.ChordAlgebra.Collisions
import Canon.Lemmas.BorderedFloer.CountModule.Occupied

/-!
# Levels of counted curves

At each height the chords of a curve start at different arcs met just below it and end at
different arcs, none of them met at the height.  So the chords of each level have a section over
the pairs occupied below it, and the sequence is a chain.

## Main results

* `BorderedFloer.MatchedAlgebra.hasSection_of_injOn`: when a set of chords has a section.
* `BorderedFloer.isChordChain_of_curveCount`: counted sequences are chains.
-/

open scoped Manifold Topology
open Set Filter

namespace BorderedFloer

open AnalyticBorderedDiagram HeegaardFloer CurveArcs

variable {k : ℕ} {Z : PointedMatchedCircle k}

namespace MatchedAlgebra

open Strand PointedMatchedCircle

/-- Chords going up, whose initial points lie in different pairs among `s` and whose final points
lie in different pairs outside the remaining ones, have a section over `s`. -/
theorem hasSection_of_injOn {s : Finset (Fin (2 * k))}
    {ρ : Finset (Fin (4 * k) × Fin (4 * k))} (hup : ∀ c ∈ ρ, c.1 < c.2)
    (h₁ : InjOn (fun c => Z.matching c.1) (ρ : Set (Fin (4 * k) × Fin (4 * k))))
    (h₂ : InjOn (fun c => Z.matching c.2) (ρ : Set (Fin (4 * k) × Fin (4 * k))))
    (hin : ∀ c ∈ ρ, Z.matching c.1 ∈ s)
    (hout : ∀ c ∈ ρ, Z.matching c.2 ∈ s → ∃ c' ∈ ρ, Z.matching c'.1 = Z.matching c.2) :
    HasSection Z s ρ := by
  classical
  obtain ⟨f₀, hf₀, hm₀, hs₀⟩ := exists_horizontal_section (Z := Z) s
  let free : Fin (4 * k) → Prop := fun a =>
    a ∈ f₀.source ∧ ∀ c ∈ ρ, Z.matching c.1 ≠ Z.matching a
  let F : Fin (4 * k) → Option (Fin (4 * k)) := fun a =>
    if h : ∃ c ∈ ρ, c.1 = a then some h.choose.2 else if free a then some a else none
  have hF : ∀ a b, F a = some b ↔ (a, b) ∈ ρ ∨ (free a ∧ a = b) := by
    intro a b
    by_cases h : ∃ c ∈ ρ, c.1 = a
    · obtain ⟨hc, hca⟩ := h.choose_spec
      simp only [F, dif_pos h, Option.some.injEq]
      constructor
      · rintro rfl
        exact .inl ((Prod.ext hca rfl : h.choose = (a, h.choose.2)) ▸ hc)
      · rintro (hab | ⟨hfree, -⟩)
        · rw [h₁ hc hab (congrArg Z.matching hca)]
        · exact absurd (congrArg Z.matching hca) (hfree.2 _ hc)
    · simp only [F, dif_neg h]
      have : ∀ b, (a, b) ∉ ρ := fun b hb => h ⟨_, hb, rfl⟩
      by_cases hfree : free a <;> simp [hfree, this]
  have hsep : ∀ a, free a → ∀ c ∈ ρ, Z.matching a ≠ Z.matching c.2 := by
    intro a ha c hc e
    obtain ⟨c', hc', e'⟩ := hout c hc (e ▸ hs₀ ▸ Finset.mem_image_of_mem _ ha.1)
    exact ha.2 c' hc' (e'.trans e.symm)
  let f : Strand (4 * k) := ⟨F, fun a b e => ((hF a b).1 e).elim (fun h => (hup _ h).le)
    fun h => h.2.le, fun a a' b e e' => by
    rcases (hF a b).1 e with h | ⟨h, rfl⟩ <;> rcases (hF a' _).1 e' with h' | ⟨h', e''⟩
    · exact congrArg Prod.fst (h₂ h h' rfl)
    · subst e''
      exact absurd rfl (hsep a' h' _ h)
    · exact absurd rfl (hsep _ h _ h')
    · exact e''.symm⟩
  have hap : ∀ a b, f.1 a = some b ↔ (a, b) ∈ ρ ∨ (free a ∧ a = b) := hF
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha a' ha' e
    obtain ⟨b, hb⟩ := mem_source.1 (Finset.mem_coe.1 ha)
    obtain ⟨b', hb'⟩ := mem_source.1 (Finset.mem_coe.1 ha')
    rcases (hap a b).1 hb with h | ⟨h, -⟩ <;> rcases (hap a' b').1 hb' with h' | ⟨h', -⟩
    · exact congrArg Prod.fst (h₁ h h' e)
    · exact absurd e (h'.2 _ h)
    · exact absurd e.symm (h.2 _ h')
    · exact hf₀.1 h.1 h'.1 e
  · intro b hb b' hb' e
    obtain ⟨a, ha⟩ := mem_target.1 (Finset.mem_coe.1 hb)
    obtain ⟨a', ha'⟩ := mem_target.1 (Finset.mem_coe.1 hb')
    rcases (hap a b).1 ha with h | ⟨h, rfl⟩ <;> rcases (hap a' b').1 ha' with h' | ⟨h', rfl⟩
    · exact congrArg Prod.snd (h₂ h h' e)
    · exact absurd e.symm (hsep _ h' _ h)
    · exact absurd e (hsep _ h _ h')
    · exact hf₀.1 h.1 h'.1 e
  · ext ⟨a, b⟩
    rw [mem_moving, hap]
    exact ⟨fun ⟨h, hne⟩ => h.resolve_right fun e => hne e.2, fun h => ⟨.inl h, (hup _ h).ne⟩⟩
  · ext i
    simp only [Finset.mem_image, mem_source]
    constructor
    · rintro ⟨a, ⟨b, hb⟩, rfl⟩
      rcases (hap a b).1 hb with h | ⟨h, -⟩
      · exact hin _ h
      · exact hs₀ ▸ Finset.mem_image_of_mem _ h.1
    · intro hi
      by_cases h : ∃ c ∈ ρ, Z.matching c.1 = i
      · obtain ⟨c, hc, rfl⟩ := h
        exact ⟨c.1, ⟨c.2, (hap _ _).2 (.inl hc)⟩, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hs₀.symm ▸ hi)
        push Not at h
        exact ⟨a, ⟨a, (hap _ _).2 (.inr ⟨⟨ha, h⟩, rfl⟩)⟩, rfl⟩

end MatchedAlgebra

/-- A sequence is a chain when each set has a section over the pairs occupied before it. -/
theorem isChordChain_of_forall : ∀ {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {s : Finset (Fin (2 * k))},
    (∀ m (h : m < ρs.length),
      MatchedAlgebra.HasSection Z (occupiedAfter Z s (ρs.take m)) ρs[m]) →
    IsChordChain Z s ρs
  | [], _, _ => trivial
  | ρ :: ρs, s, h => ⟨h 0 (Nat.zero_lt_succ _), isChordChain_of_forall fun m hm => by
      simpa [occupiedAfter, MatchedAlgebra.pairsAfter] using h (m + 1) (Nat.succ_lt_succ hm)⟩

/-- **Strongly boundary monotone sequences are chains.** -/
theorem isChordChain_of_isStronglyBoundaryMonotone {s : Finset (Fin (2 * k))}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (h : IsStronglyBoundaryMonotone Z s ρs) :
    IsChordChain Z s ρs :=
  isChordChain_of_forall fun m hm =>
    have ⟨h₁, h₂, hin, hout⟩ := h.2.2 ⟨m, hm⟩
    MatchedAlgebra.hasSection_of_injOn (h.2.1 _ (List.getElem_mem hm)) h₁ h₂ hin hout

variable {H : AnalyticBorderedDiagram Z} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {V : Set H.Surface} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- **The sequence of the sets of chords of a curve is a chain.** -/
theorem isChordChain_of_isCurve (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) :
    IsChordChain Z (H.occupied x) ρs :=
  isChordChain_of_isStronglyBoundaryMonotone (hc.isStronglyBoundaryMonotone hV hJ)

/-- Counted sequences for a split structure are chains. -/
theorem isChordChain_of_curveCount (hV : IsOpen V) (hp : H.puncture ∈ V)
    {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hJ : J ∈ H.structuresSplitOver V)
    (h : H.curveCount (J : H.StructureFamily) x y ρs ≠ 0) :
    IsChordChain Z (H.occupied x) ρs := by
  obtain ⟨-, -, X, _, _, Pm, Pp, E, u, v, hcurve, -, -⟩ := curves_nonempty_of_curveCount h
  exact isChordChain_of_isCurve hcurve (hV.mem_nhds hp) fun s hs a ha w => (hJ.2 s hs).2 a ha w

end BorderedFloer
