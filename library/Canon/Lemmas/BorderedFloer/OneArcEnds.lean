/-
A level of a curve holds at most as many chords as there are arcs met.
-/
import Canon.Lemmas.BorderedFloer.CurveArcs
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Ends

/-!
# Ends where the levels are full

A curve meets `k` arcs over each height, punctures at east infinity included, so a level holds at
most `k` chords.  A split or shuffled level holds at least two, so with `k = 1` neither join nor
odd shuffle ends occur.

## Main results

* `BorderedFloer.OneArcEnds.card_le`: at most `k` chords at a level.
* `BorderedFloer.OneArcEnds.joinCurveEnds_eq_empty`: no join curve ends for `k = 1`.
* `BorderedFloer.OneArcEnds.oddShuffleEnds_eq_empty`: no odd shuffle ends for `k = 1`.
-/

open Set

namespace BorderedFloer.OneArcEnds

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- Each level of a curve holds at most `k` chords. -/
theorem card_le (h : (H.imageModuliSpace J x y n ρs).Nonempty)
    {ρ : Finset (Fin (4 * k) × Fin (4 * k))} (hρ : ρ ∈ ρs) : ρ.card ≤ k := by
  obtain ⟨_, _, ⟨X, _, _, Pm, Pp, E, u, v, hc, -, rfl⟩, rfl⟩ := h
  have : CompactSpace X := hc.source.1
  have : BorderedRiemannSurface X := hc.source.2
  obtain ⟨τ, lab, hτ, hlab, hchord⟩ := hc.chords
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hρ
  set l : Fin ρs.length := ⟨i, hi⟩
  have hex : ∀ c : ρs[i], ∃ q : E, lab q = (l, (c : Fin (4 * k) × Fin (4 * k))) := fun c =>
    (hlab.surjOn (show (l, (c : Fin (4 * k) × Fin (4 * k))) ∈ _ from c.2)).imp fun q hq => hq.2
  choose g hg using hex
  have hE : E.Finite := hc.punctures.1.subset subset_union_right
  have hle : ρs[i].card ≤ {q | q ∈ E ∧ v q = 1 + τ l * Complex.I}.ncard := by
    have hsub : range (fun c => (g c : X)) ⊆ {q | q ∈ E ∧ v q = 1 + τ l * Complex.I} := by
      rintro _ ⟨c, rfl⟩
      exact ⟨(g c).2, by rw [(hchord (g c)).1, hg c]⟩
    refine le_of_eq_of_le ?_ (ncard_le_ncard hsub (hE.subset fun q hq => hq.1))
    rw [← image_univ, InjOn.ncard_image, ncard_univ, Nat.card_eq_finsetCard]
    intro c _ d _ hcd
    have h1 := congrArg lab (Subtype.ext hcd)
    rw [hg c, hg d] at h1
    exact Subtype.ext (Prod.ext_iff.1 h1).2
  have := CurveArcs.ncard_arcsAt hc (τ l)
  omega

/-- For `k = 1` no level splits, so there are no join curve ends. -/
theorem joinCurveEnds_eq_empty (hk : k = 1) : H.imageJoinEnds J x y n ρs = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro ⟨i, ρ', O⟩ ⟨hi, ⟨a, b, c, hab, -, -, -, -, hρ'⟩, -, hO⟩
  dsimp only at hi hρ' hO
  subst hρ'
  have hne : ((a, b) : Fin (4 * k) × Fin (4 * k)) ≠ (b, c) := fun e =>
    hab.ne (Prod.ext_iff.1 e).1
  have h2 : 1 < (insert (a, b) (insert (b, c) (ρs[i].erase (a, c)))).card :=
    Finset.one_lt_card.2 ⟨(a, b), by simp, (b, c), by simp, hne⟩
  exact absurd (card_le ⟨O, hO⟩ (List.mem_set hi _)) (by omega)

/-- For `k = 1` no level holds a nested pair, so there are no odd shuffle ends. -/
theorem oddShuffleEnds_eq_empty (hk : k = 1) : H.imageShuffleEnds J x y n ρs = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro ⟨i, ρ', O⟩ ⟨hi, ⟨a, b, c, d, hab, -, -, -, -, -, -, hρ'⟩, -, hO⟩
  dsimp only at hi hρ' hO
  subst hρ'
  have hne : ((a, c) : Fin (4 * k) × Fin (4 * k)) ≠ (b, d) := fun e =>
    hab.ne (Prod.ext_iff.1 e).1
  have h2 : 1 < (insert (a, c) (insert (b, d) ((ρs[i].erase (a, d)).erase (b, c)))).card :=
    Finset.one_lt_card.2 ⟨(a, c), by simp, (b, d), by simp, hne⟩
  exact absurd (card_le ⟨O, hO⟩ (List.mem_set hi _)) (by omega)

end BorderedFloer.OneArcEnds
