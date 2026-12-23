import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Two homotopies from one map

In a Kan complex, two homotopies that start at one map, and whose restrictions to a subobject
are homotopic relative to their ends, end at maps that are homotopic relative to this subobject.

## Main results

* `CobordismGeneral.Models.exists_relHomotopy_of_homotopies`.
* `CobordismGeneral.Models.exists_extension_homotopy`: homotopies extend from a subobject.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Opposite Limits HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismGeneral.Models

variable {A K Y : SSet.{u}}

/-- A homotopy on a subobject into a Kan complex extends, from a given map on the whole. -/
theorem exists_extension_homotopy [SSet.KanComplex Y] (j : A ⟶ K) [Mono j] (g : K ⟶ Y)
    (H : A ⊗ Δ[1] ⟶ Y) (h : j ≫ g = SSet.ι₀ ≫ H) :
    ∃ G : K ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ G = g ∧ j ▷ Δ[1] ≫ G = H := by
  obtain ⟨G, -, hG, hG₀⟩ := exists_lift_cylinder_of_mono j (p := terminal.from Y)
    (terminal.from _) H 0 g (terminal.hom_ext _ _) (terminal.hom_ext _ _) h
  exact ⟨G, hG₀, hG⟩

/-- Two homotopies into a Kan complex from one map, whose restrictions to a subobject `A` are
homotopic relative to their ends, give a homotopy between their ends that is constant on `A`. -/
theorem exists_relHomotopy_of_homotopies [SSet.KanComplex Y] (j : A ⟶ K) [Mono j]
    (G₀ G₁ : K ⊗ Δ[1] ⟶ Y) (Φ : Δ[1] ⊗ (A ⊗ Δ[1]) ⟶ Y) (h : SSet.ι₀ ≫ G₀ = SSet.ι₀ ≫ G₁)
    (hΦ₀ : pathSpace.incl _ 0 ≫ Φ = j ▷ Δ[1] ≫ G₀)
    (hΦ₁ : pathSpace.incl _ 1 ≫ Φ = j ▷ Δ[1] ≫ G₁)
    (hΦs : Δ[1] ◁ SSet.ι₀ ≫ Φ = snd _ _ ≫ SSet.ι₀ ≫ j ▷ Δ[1] ≫ G₀)
    (hΦe : Δ[1] ◁ SSet.ι₁ ≫ Φ = snd _ _ ≫ SSet.ι₁ ≫ j ▷ Δ[1] ≫ G₀) :
    ∃ V : K ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ V = SSet.ι₁ ≫ G₀ ∧ SSet.ι₁ ≫ V = SSet.ι₁ ≫ G₁ ∧
      j ▷ Δ[1] ≫ V = fst _ _ ≫ j ≫ SSet.ι₁ ≫ G₀ := by
  have := fibration_pre_app (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι Y
  obtain ⟨L, hL, hjL, -⟩ := exists_lift_cylinder_of_mono j
    (p := (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app Y)
    (curry (boundaryOneTensorDesc G₀ G₁)) (curry Φ) 0
    (curry (snd _ _ ≫ SSet.ι₀ ≫ G₀))
    (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc,
        ← uncurry_eq, uncurry_curry, uncurry_curry, whiskerLeft_boundaryOneTensorDesc,
        boundary_ι_whiskerRight_comp, hΦ₀, hΦ₁])
    (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc,
        ← uncurry_eq, uncurry_curry, uncurry_curry, whiskerLeft_boundaryOneTensorDesc,
        boundary_ι_whiskerRight_comp]
      congr 1)
    (by
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg curry (Eq.trans ?_ hΦs.symm)
      rw [whiskerLeft_snd_assoc]
      rfl)
  have hL' := congrArg uncurry hL
  rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq, uncurry_curry]
    at hL'
  obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hL'
  refine ⟨(β_ _ _).hom ≫ Δ[1] ◁ SSet.ι₁ ≫ uncurry L, ?_, ?_, ?_⟩
  · rw [← e₀]
    ext n x
    rfl
  · rw [← e₁]
    ext n x
    rfl
  · have hj := congrArg uncurry hjL
    rw [uncurry_natural_left, uncurry_curry] at hj
    calc j ▷ Δ[1] ≫ (β_ _ _).hom ≫ Δ[1] ◁ SSet.ι₁ ≫ uncurry L
        = (β_ A Δ[1]).hom ≫ Δ[1] ◁ SSet.ι₁ ≫ (Δ[1] ◁ j ▷ Δ[1] ≫ uncurry L) := by
          ext n x
          rfl
      _ = (β_ A Δ[1]).hom ≫ Δ[1] ◁ SSet.ι₁ ≫ Φ := by rw [hj]
      _ = fst _ _ ≫ j ≫ SSet.ι₁ ≫ G₀ := by
          rw [hΦe]
          ext n x
          rfl

end CobordismGeneral.Models
