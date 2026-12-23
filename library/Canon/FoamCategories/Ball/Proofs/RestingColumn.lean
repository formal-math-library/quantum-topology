/-
A resting column without critical points has its local map as a stable value.
-/
import Canon.FoamCategories.Ball.Proofs.ColumnRule
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.RestingStep

/-!
# Resting columns

Where the slices rest outside the disc of a column and the surface has no critical point over its
time, every fine surface near has small columns over that time, and their composite is a local
morphism of degree zero of the same cuts.  So where there is only one it is a stable value,
whatever lies over the disc: the column need not be elementary.

## Main results

* `FloerLinks.ColumnRule.local_of_smallValue`: small columns inside a column compose to a local
  morphism.
* `FloerLinks.ColumnRule.isStableValue_of_resting`: the stable value.
-/

noncomputable section

open CategoryTheory Set

namespace FloerLinks.ColumnRule

open Canon Canon.LinkCobordism

variable {C : Type*} [Category C] {obj : DrawnDiagram → C} {loc : CutMaps obj}
  {locS : SectionMaps obj} {rel : RelabelMaps obj} {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}
  {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}

/-- **Small columns over the time of a column without critical points compose to a local
morphism** of degree zero. -/
theorem local_of_smallValue (h : IsLawfulData obj loc rel) (hc : IsLocalClosed obj loc locS rel)
    (hT : T.IsFine) (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link)
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → ¬ T.IsCriticalPoint p)
    (K : T.ColumnCut c r a b X.drawing Y.drawing) :
    ∃ δ > 0, ∀ φ, (theory obj loc rel).HasValueWithin T (T.IsSmallColumn δ 0) a X b Y φ →
      loc K 0 φ := by
  obtain ⟨δ, hδ, hinner⟩ := hcol.exists_small_inner hT
  refine ⟨δ, hδ, fun φ hφ => hc.ends hcol hX hY ?_⟩
  refine K.discInduction (Θ := theory obj loc rel) (isLawful_theory h) hcol hX hY
    (fun S S' f => locS S S' 0 f) ?comp ?redraw ?missed ?step
    (fun {c' r' s t} hP hr' has htb => hinner hP hr' has htb) hφ
  case comp =>
    intro s t u W W' W'' S S' S'' f f' hst htu hf hf'
    simpa using hc.comp hcol hX hst htu (.inl rfl) hf hf'
  case redraw =>
    intro t W W' S S' M hM g hg
    exact hc.redraw S S' hM hg
  case missed =>
    intro s t c' r' W W' S S' hcol' hgen' K' hout g hg
    exact hc.missed S S' hcol hX hcol' hgen' K' hout hg.1
  case step =>
    intro s t c' r' d' W W' S S' hP hel' hin K' g hg
    have hs : a ≤ s := S.time_mem.1
    have ht : t ≤ b := S'.time_mem.2
    obtain rfl : d' = 0 := hel'.degree_eq_zero fun p hp hpt =>
      hreg p hp ⟨hs.trans hpt.1, hpt.2.trans ht⟩
    exact hc.shrink S S' hcol hX hel'.toIsColumn hin K' hg.1

/-- A fine surface has the unique local morphism of degree zero of a column without critical
points as value over its time. -/
theorem hasValue_of_regular (h : IsLawfulData obj loc rel) (he : HasEventMaps obj loc)
    (hc : IsLocalClosed obj loc locS rel) (hT : T.IsFine) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → ¬ T.IsCriticalPoint p)
    (K : T.ColumnCut c r a b X.drawing Y.drawing) {φ : obj X ⟶ obj Y}
    (hφ : (theory obj loc rel).IsColumnMap K 0 φ) :
    (theory obj loc rel).HasValue T a X b Y φ := by
  obtain ⟨δ, hδ, hloc⟩ := local_of_smallValue h hc hT hcol hX hY hreg K
  obtain ⟨ψ, hψ⟩ := hasSmallValues_theory h he hT δ 0 hδ a b X Y hcol.lt.le
    (fun _ => hcol.subset) hX hY
  obtain rfl : ψ = φ := hφ.2 ψ (hloc ψ hψ)
  exact hψ.mono fun _ _ _ _ _ => trivial

/-- **A resting column without critical points has its only local morphism as stable value.** -/
theorem isStableValue_of_resting (h : IsLawfulData obj loc rel) (he : HasEventMaps obj loc)
    (hc : IsLocalClosed obj loc locS rel) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
      ((x, t) ∈ T.carrier ↔ x ∈ X.link.image))
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ roundDisc c r →
      ¬ T.IsCriticalPoint p)
    (K : T.ColumnCut c r a b X.drawing Y.drawing) {φ : obj X ⟶ obj Y}
    (hφ : (theory obj loc rel).IsColumnMap K 0 φ) :
    (theory obj loc rel).IsStableValue T a X b Y φ := by
  obtain ⟨ε₁, hε₁, hreg'⟩ := exists_stable_regular (T := T) hcol.lt.le hreg
  obtain ⟨ε₂, hε₂, hnear⟩ := K.exists_nearby_motion hcol hrest
  refine ⟨{a, b}, min (min ε₁ ε₂) (1 / 2), lt_min (lt_min hε₁ hε₂) one_half_pos, fun t ht => ?_,
    fun w G hw hG hfix hfine => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [⟨left_mem_Icc.2 hcol.lt.le, hcol.generic_start⟩,
      ⟨right_mem_Icc.2 hcol.lt.le, hcol.generic_end⟩]
  have hhalf : min (min ε₁ ε₂) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hGa : G.IsSliceAt a X.link := hG.isSliceAt hw hhalf (hfix a (by simp)) hX
  have hGb : G.IsSliceAt b Y.link := hG.isSliceAt hw hhalf (hfix b (by simp)) hY
  have hends : ∀ t ∈ ({a, b} : Set ℝ), ∀ z, (z, t) ∈ G.carrier ↔ (z, t) ∈ T.carrier := by
    rintro t (rfl | rfl) z
    · exact Set.ext_iff.1 (hGa.1.trans hX.1.symm) z
    · exact Set.ext_iff.1 (hGb.1.trans hY.1.symm) z
  obtain ⟨hGcol, M, h₁, h₂, h₃⟩ := hnear w
    (hw.mono ((min_le_left _ _).trans (min_le_right _ _))) G hG.carrier_eq hends
  have hGreg : ∀ p ∈ G.carrier, p.2 ∈ Icc a b → ¬ G.IsCriticalPoint p := fun p hp hpt => by
    by_cases hin : shadowPoint p ∈ openRoundDisc c r
    · exact hreg' w (hw.mono ((min_le_left _ _).trans (min_le_left _ _))) G hG.carrier_eq a b
        (by simpa using hε₁.le) (by simpa using hε₁.le) p hp hpt (le_of_lt (α := ℝ) hin)
    · exact ((hGcol.generic_outside p.2 hpt).1 p ⟨hp, rfl, hin⟩).1
  exact hasValue_of_regular h he hc hfine hGcol hGa hGb hGreg _
    ((isLawful_theory h).withMotion M h₁ h₂ h₃ hφ)

end FloerLinks.ColumnRule

end
