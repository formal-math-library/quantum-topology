/-
A regrouping of three glued surfaces extends over the bounding 3-manifolds.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.BoundingGluing

/-!
# Regrouping extends over the bounding 3-manifolds

A map between the two iterated gluings of three surfaces which matches the three pieces extends
over the bounding 3-manifolds: these are glued from the same three pieces.

## Main results

* `BordismPresentation.Signature.extendsOverBounding_of_regroup`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

/-- **Regrouping extends over the bounding 3-manifolds.** -/
theorem extendsOverBounding_of_regroup {A B C D : Obj} {f : Hom A B} {g : Hom B C} {h : Hom C D}
    {fg : Hom A C} {l : Hom A D} {gh : Hom B D} {r : Hom A D}
    {a₁ : f.bordism.carrier → fg.bordism.carrier} {a₂ : g.bordism.carrier → fg.bordism.carrier}
    {b₁ : f.bounding.carrier → fg.bounding.carrier} {b₂ : g.bounding.carrier → fg.bounding.carrier}
    {c₁ : fg.bordism.carrier → l.bordism.carrier} {c₂ : h.bordism.carrier → l.bordism.carrier}
    {d₁ : fg.bounding.carrier → l.bounding.carrier} {d₂ : h.bounding.carrier → l.bounding.carrier}
    {a₁' : g.bordism.carrier → gh.bordism.carrier} {a₂' : h.bordism.carrier → gh.bordism.carrier}
    {b₁' : g.bounding.carrier → gh.bounding.carrier}
    {b₂' : h.bounding.carrier → gh.bounding.carrier}
    {c₁' : f.bordism.carrier → r.bordism.carrier} {c₂' : gh.bordism.carrier → r.bordism.carrier}
    {d₁' : f.bounding.carrier → r.bounding.carrier}
    {d₂' : gh.bounding.carrier → r.bounding.carrier}
    (hfg : f.IsGluing g fg a₁ a₂ b₁ b₂) (hl : fg.IsGluing h l c₁ c₂ d₁ d₂)
    (hgh : g.IsGluing h gh a₁' a₂' b₁' b₂') (hr : f.IsGluing gh r c₁' c₂' d₁' d₂')
    {Θ : l.bordism.carrier → r.bordism.carrier} (e₁ : ∀ p, Θ (c₁ (a₁ p)) = c₁' p)
    (e₂ : ∀ p, Θ (c₁ (a₂ p)) = c₂' (a₁' p)) (e₃ : ∀ p, Θ (c₂ p) = c₂' (a₂' p)) :
    ExtendsOverBounding (f := l) (g := r) Θ := by
  -- where the factors meet
  have mfg := fun p => (hfg.2.1.2.2.1.2 (f.boundaryIncl (f.inclOut p))
    (g.boundaryIncl (g.inclIn p))).2 ⟨p, rfl, rfl⟩
  have mgh := fun p => (hgh.2.1.2.2.1.2 (g.boundaryIncl (g.inclOut p))
    (h.boundaryIncl (h.inclIn p))).2 ⟨p, rfl, rfl⟩
  have ml := fun p => (hl.2.1.2.2.1.2 (fg.boundaryIncl (fg.inclOut p))
    (h.boundaryIncl (h.inclIn p))).2 ⟨p, rfl, rfl⟩
  have mr := fun p => (hr.2.1.2.2.1.2 (f.boundaryIncl (f.inclOut p))
    (gh.boundaryIncl (gh.inclIn p))).2 ⟨p, rfl, rfl⟩
  have hfg' := hfg
  have hl' := hl
  have hgh' := hgh
  have hr' := hr
  obtain ⟨hS, ⟨cb, -⟩, fgI, fgS, fgS', fgO⟩ := hfg
  obtain ⟨hlS, ⟨cl, -⟩, lI, lS, lS', lO⟩ := hl
  obtain ⟨-, ⟨cb', -⟩, ghI, ghS, ghS', ghO⟩ := hgh
  obtain ⟨-, ⟨cr, -⟩, rI, rS, rS', rO⟩ := hr
  constructor
  · obtain ⟨w, hw, w₁, w₂⟩ := exists_boundingMap_of_isGluing hfg' cr.1 (cr.2.comp cb'.1) fun p => by
      exact (mr p).trans (congrArg d₂' (ghI p))
    obtain ⟨Φ, hΦ, Φ₁, Φ₂⟩ := exists_boundingMap_of_isGluing hl' hw (cr.2.comp cb'.2) fun p => by
      rw [fgO, w₂]
      exact congrArg d₂' (mgh p)
    refine ⟨Φ, hΦ, fun p => by rw [lI, Φ₁, fgI, w₁, rI], fun p => ?_,
      fun p => by rw [lO, Φ₂, rO, ghO]; rfl⟩
    rcases hlS.range_union.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [lS, Φ₁]
      rcases hS.range_union.ge (mem_univ q) with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · rw [fgS, w₁, e₁, rS]
      · rw [fgS', w₂, e₂, rS', ghS]
        rfl
    · rw [lS', Φ₂, e₃, rS', ghS']
      rfl
  · obtain ⟨w, hw, w₁, w₂⟩ := exists_boundingMap_of_isGluing hgh' (cl.1.comp cb.2) cl.2 fun p => by
      rw [comp_apply, ← ml p, fgO]
    obtain ⟨Φ, hΦ, Φ₁, Φ₂⟩ := exists_boundingMap_of_isGluing hr' (cl.1.comp cb.1) hw fun p => by
      exact (congrArg d₁ (mfg p)).trans ((w₁ _).symm.trans (congrArg w (ghI p).symm))
    refine ⟨Φ, hΦ, fun p => by rw [rI, Φ₁, lI, fgI]; rfl, fun p => ?_,
      fun p => by rw [rO, Φ₂, ghO, w₂, lO]⟩
    rcases hlS.range_union.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [lS]
      rcases hS.range_union.ge (mem_univ q) with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · rw [fgS, e₁, rS, Φ₁]
        rfl
      · rw [fgS', e₂, rS', Φ₂, ghS, w₁]
        rfl
    · rw [lS', e₃, rS', Φ₂, ghS', w₂]

end BordismPresentation.Signature

end
