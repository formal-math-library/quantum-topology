import Canon.Manifold3.SlopeCurve
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# Inverting both factors of the torus keeps every slope

Inverting both coordinates of `S¹ × S¹` sends a loop of winding numbers `(a, b)` to one of winding
numbers `(-a, -b)`, which is the same curve run backwards.

## Main results

* `Export.isCurveOfSlope_inv_image`
-/

noncomputable section

open Topology

namespace Export

/-- The image of a curve of a slope under the inversion of both factors of the torus is a curve of
the same slope. -/
theorem isCurveOfSlope_inv_image {α : FundamentalGroup (Circle × Circle) 1}
    {c : Set (Circle × Circle)} (h : Manifold3.IsCurveOfSlope α c) :
    Manifold3.IsCurveOfSlope α (Homeomorph.inv (Circle × Circle) '' c) := by
  obtain ⟨hα, γ, hγ, hc, hrep⟩ := h
  let J : C(Circle × Circle, Circle × Circle) := ⟨fun x => x⁻¹, by fun_prop⟩
  let γ' : C(Circle, Circle × Circle) := ⟨fun z => (γ z⁻¹)⁻¹, by fun_prop⟩
  refine ⟨hα, γ', ?_, ?_, ?_⟩
  · exact (Homeomorph.inv (Circle × Circle)).isEmbedding.comp
      (hγ.comp (Homeomorph.inv Circle).isEmbedding)
  · rw [← hc, ← Set.range_comp]
    exact ((Homeomorph.inv Circle).surjective.range_comp fun z => (γ z)⁻¹)
  · have hrev : FundamentalGroup.RepresentsLoop (FundamentalGroup.map J 1 α)⁻¹ γ' :=
      (hrep.map J).inv fun z => rfl
    rw [Torus.representsLoop_iff] at hrev ⊢
    have congr : ∀ h k : C(Circle × Circle, Circle), h = k →
        Circle.fundamentalGroupEquiv (h 1) (FundamentalGroup.map h 1 α) =
          Circle.fundamentalGroupEquiv (k 1) (FundamentalGroup.map k 1 α) := by
      rintro h k rfl
      rfl
    have key : ∀ f : C(Circle × Circle, Circle), (∀ x, f x⁻¹ = (f x) ^ (-1 : ℤ)) →
        (Circle.fundamentalGroupEquiv (f (J 1))
          (FundamentalGroup.map f (J 1) (FundamentalGroup.map J 1 α)⁻¹)) =
          Circle.fundamentalGroupEquiv (f 1) (FundamentalGroup.map f 1 α) := by
      intro f hf
      refine ((congrArg _ (map_inv _ _)).trans (map_inv _ _)).trans (inv_eq_iff_eq_inv.2 ?_)
      refine Eq.trans ?_ ((congr (f.comp J) ((Circle.zpowMap (-1)).comp f)
        (ContinuousMap.ext hf)).trans ?_)
      · obtain ⟨p, rfl⟩ := Quotient.exists_rep α
        rfl
      · refine Eq.trans ?_ (Circle.fundamentalGroupEquiv_map_inv _ _)
        obtain ⟨p, rfl⟩ := Quotient.exists_rep α
        rfl
    exact ⟨(key ContinuousMap.fst fun x => (zpow_neg_one _).symm).symm.trans hrev.1,
      (key ContinuousMap.snd fun x => (zpow_neg_one _).symm).symm.trans hrev.2⟩

end Export

end
