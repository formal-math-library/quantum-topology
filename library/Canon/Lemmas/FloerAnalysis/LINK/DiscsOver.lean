/-
Discs that lie over discs through a map of the tuples.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts

/-!
# Discs over discs

When the discs of two targets are related by a map of the points, read on the strip, translates
are related to translates, so orbits to orbits, one to one when a disc over a given one is unique.

## Main definitions

* `FloerAnalysis.Link.IsOver`: a disc lies over another through a map of the points.

## Main results

* `FloerAnalysis.Link.IsOver.bijOn_orbits`: orbits over orbits.
-/

open Set Metric Function HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {π : Y → X}
  {u u' : C(closedBall (0 : ℂ) 1, Y)} {w w' : C(closedBall (0 : ℂ) 1, X)}

/-- The disc `u` lies over `w` through the map `π`: on the strip `π` carries it to `w`. -/
def IsOver (π : Y → X) (u : C(closedBall (0 : ℂ) 1, Y)) (w : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∀ q ∈ strip, π (stripForm u q) = stripForm w q

/-- Translates lie over translates. -/
theorem IsOver.translate (h : IsOver π u w) (τ : ℝ) :
    IsOver π (translate τ u) (translate τ w) := fun q hq => by
  rw [NICE.stripForm_translate τ u hq, NICE.stripForm_translate τ w hq]
  exact h _ ⟨hq.1, mem_univ _⟩

/-- A disc lies over one disc only. -/
theorem IsOver.unique [T2Space X] (h : IsOver π u w) (h' : IsOver π u w') : w = w' := by
  refine ContinuousMap.ext (congrFun (StripPath.denseRange_stripPoint.equalizer w.continuous
    w'.continuous (funext fun q => ?_)))
  simp only [Function.comp_apply]
  refine (StripPath.stripArc_eq_stripForm w q.1 q.2).trans ?_
  refine Eq.trans ?_ (StripPath.stripArc_eq_stripForm w' q.1 q.2).symm
  exact (h _ ⟨q.2.2, mem_univ _⟩).symm.trans (h' _ ⟨q.2.2, mem_univ _⟩)

/-- **Orbits over orbits.**  Let every disc of a set stable under translation lie over one of a
second such set, every disc of that have one over it, and two discs over one be equal.  Then the
discs over those of an orbit give a bijection of the orbits. -/
theorem IsOver.bijOn_orbits [T2Space X] {M : Set C(closedBall (0 : ℂ) 1, Y)}
    {N : Set C(closedBall (0 : ℂ) 1, X)} (hM : ∀ u ∈ M, ∀ τ, FloerAnalysis.translate τ u ∈ M)
    (hover : ∀ u ∈ M, ∃ w ∈ N, IsOver π u w) (hlift : ∀ w ∈ N, ∃ u ∈ M, IsOver π u w)
    (huniq : ∀ u ∈ M, ∀ u' ∈ M, ∀ w ∈ N, IsOver π u w → IsOver π u' w → u = u') :
    BijOn (fun O => {w | ∃ u ∈ O, IsOver π u w}) {O | ∃ u ∈ M, O = {v | IsTranslate u v}}
      {O | ∃ w ∈ N, O = {v | IsTranslate w v}} := by
  have himage : ∀ {u : C(closedBall (0 : ℂ) 1, Y)} {w : C(closedBall (0 : ℂ) 1, X)},
      IsOver π u w →
        {w' | ∃ u' ∈ {v | IsTranslate u v}, IsOver π u' w'} = {v | IsTranslate w v} := by
    intro u w h
    ext w'
    constructor
    · rintro ⟨u', hu', hw'⟩
      obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq hu'
      rw [mem_ofPred_eq, hw'.unique (h.translate τ)]
      exact GLUB.isTranslate_translate τ w
    · intro hw'
      obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq hw'
      exact ⟨_, GLUB.isTranslate_translate τ u, h.translate τ⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, h⟩ := hover u hu
    exact ⟨w, hw, himage h⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ he
    obtain ⟨w, -, h⟩ := hover u hu
    obtain ⟨w', hwN, h'⟩ := hover u' hu'
    have hww : IsTranslate w w' := by
      have e : {v | IsTranslate w v} = {v | IsTranslate w' v} :=
        (himage h).symm.trans (he.trans (himage h'))
      exact e.symm.subset (IsTranslate.refl w')
    obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq hww
    obtain rfl := huniq _ (hM u hu τ) _ hu' _ hwN (h.translate τ) h'
    exact (GLUB.isTranslate_translate τ u).setOf_eq.symm
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, h⟩ := hlift w hw
    exact ⟨_, ⟨u, hu, rfl⟩, himage h⟩

end FloerAnalysis.Link

end
