import Canon.Lemmas.BranchedCover.GreatCircleDouble
import Canon.Lemmas.Covering.Classification

/-!
# The cyclic covering of the 3-sphere with four sheets over the great circle

The map `(z, w) ↦ (z, w ^ 4 / |w| ^ 3)`, which is `polarCover` composed with itself, is a covering
of the 3-sphere with four sheets branched over the great circle `w = 0`.  Going along a path in
the base, a sheet of a composite of two coverings lies over the corresponding sheet of the outer
covering.

* `Sphere3.isBranchedCoveringOverLink_polarCover_comp`: the composite is a branched covering.
* `BranchedCover.monodromy_comp`: monodromy in a composite covers monodromy in the outer map.
* `BranchedCover.monodromyPerm_comp_ne`: a loop that moves every sheet of the outer map moves
  every sheet of the composite.
-/

open Metric Set Topology

noncomputable section

namespace Sphere3

/-- A point of the 3-sphere is on the great circle if its image under `polarCover` twice is. -/
theorem polarCover_polarCover_mem_greatCircle_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    polarCover (polarCover x) ∈ greatCircle ↔ x ∈ greatCircle :=
  (polarCover_mem_greatCircle_iff _).trans (polarCover_mem_greatCircle_iff x)

/-- The map `polarCover ∘ polarCover` is a covering of the 3-sphere by itself, branched over the
great circle. -/
theorem isBranchedCoveringOverLink_polarCover_comp :
    IsBranchedCoveringOverLink greatCircle (polarCover ∘ polarCover) := by
  have := locallyConnectedSpace_sphere
  refine BranchedCover.isBranchedCoveringOverLink_of_finite isClassicalLink_greatCircle
    (continuous_polarCover.comp continuous_polarCover)
    (polarCover_surjective.comp polarCover_surjective) (fun y => ?_) ?_ fun x hx => ?_
  · rw [preimage_comp]
    exact (finite_preimage_polarCover y).preimage' fun b _ => finite_preimage_polarCover b
  · refine IsCoveringMapOn.of_isLocalHomeomorphOn
      (continuous_polarCover.comp continuous_polarCover) ?_
    have h := isCoveringMapOn_polarCover.isLocalHomeomorphOn
    rw [preimage_polarCover_compl_greatCircle] at h
    have hset : (polarCover ∘ polarCover) ⁻¹' greatCircleᶜ = greatCircleᶜ := by
      rw [preimage_comp, preimage_polarCover_compl_greatCircle,
        preimage_polarCover_compl_greatCircle]
    rw [hset]
    exact h.comp h fun x hx => mt (polarCover_mem_greatCircle_iff x).1 hx
  · rw [preimage_comp, preimage_polarCover_compl_greatCircle,
      preimage_polarCover_compl_greatCircle]
    exact hasBasis_nhds_of_mem_greatCircle ((polarCover_polarCover_mem_greatCircle_iff x).1 hx)

end Sphere3

namespace BranchedCover

/-- Monodromy in a composite of coverings lies over monodromy in the outer covering. -/
theorem monodromy_comp {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E']
    [TopologicalSpace X] {f : E → E'} {g : E' → X} {B : Set X} (hf : Continuous f)
    (hp : IsCoveringMap (Bᶜ.restrictPreimage g))
    (hq : IsCoveringMap (Bᶜ.restrictPreimage (g ∘ f))) {x y : ↥Bᶜ} (m : Path x y)
    (e : Bᶜ.restrictPreimage (g ∘ f) ⁻¹' {x}) (e₁ : Bᶜ.restrictPreimage g ⁻¹' {x})
    (he : (e₁.1 : E') = f e.1) :
    f (hq.monodromy (Path.Homotopic.Quotient.mk m) e).1 =
      ((hp.monodromy (Path.Homotopic.Quotient.mk m) e₁).1 : E') := by
  have h0 : (m : C(unitInterval, ↥Bᶜ)) 0 = Bᶜ.restrictPreimage (g ∘ f) e := by
    simpa using e.2.symm
  set L := hq.liftPath m e.1 h0
  have hL0 : L 0 = e.1 := hq.liftPath_zero ..
  have hLp : ∀ t, Bᶜ.restrictPreimage (g ∘ f) (L t) = m t := fun t =>
    congrFun (hq.liftPath_lifts ..) t
  let Γ : unitInterval → ↥(g ⁻¹' Bᶜ) := fun t => ⟨f (L t), (L t).2⟩
  have hΓ : Continuous Γ :=
    (hf.comp (continuous_subtype_val.comp L.continuous)).subtype_mk _
  have h1 := hp.monodromy_mk_eq_of_lift m e₁ hΓ
    (fun t => Subtype.ext (congrArg Subtype.val (hLp t) :))
    (Subtype.ext ((congrArg (fun z => f (Subtype.val z)) hL0).trans he.symm))
  rw [h1, hq.monodromy_mk_eq_of_lift m e L.continuous hLp hL0]

/-- A loop which moves every point of the fibre of the outer covering moves every point of the
fibre of a composite. -/
theorem monodromyPerm_comp_ne {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E']
    [TopologicalSpace X] {f : E → E'} {g : E' → X} {B : Set X} (hf : Continuous f)
    (hp : IsCoveringMap (Bᶜ.restrictPreimage g))
    (hq : IsCoveringMap (Bᶜ.restrictPreimage (g ∘ f))) {x : ↥Bᶜ} (m : Path x x)
    (hm : ∀ z, hp.monodromy (Path.Homotopic.Quotient.mk m) z ≠ z)
    (e : Bᶜ.restrictPreimage (g ∘ f) ⁻¹' {x}) :
    hq.monodromyPerm x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) e ≠ e := by
  intro h
  let e₁ : Bᶜ.restrictPreimage g ⁻¹' {x} :=
    ⟨⟨f e.1, e.1.2⟩, Subtype.ext (congrArg Subtype.val e.2 :)⟩
  refine hm e₁ (Subtype.ext (Subtype.ext ?_))
  rw [← monodromy_comp hf hp hq m e e₁ rfl]
  exact congrArg (fun w => f w.1.1) h

end BranchedCover
