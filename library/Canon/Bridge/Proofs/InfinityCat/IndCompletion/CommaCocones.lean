import Canon.Bridge.Proofs.InfinityCat.Sifted.SliceSifted
import Canon.Lemmas.InfinityCat.Filtered.LexElements
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# Filtered slices from cocones in the fat slice

Over a quasicategory the slice over a vertex is equivalent to the fat slice, so the comma object
`C ×_D D_{/d}` of a map `f : C ⟶ D` is filtered as soon as the finite diagrams in the base change
of the fat slice have cocones.

See more: Lurie, *Higher topos theory*, Definition 5.3.1.7 and Proposition 4.2.1.5.

## Main results

* `InfinityCat.isCardinalFiltered_comma_of_cocones`: the criterion.
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open InfinityCat.KanExtensions (comma commaProj)

noncomputable section

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- The slice of a map over a vertex is filtered if finite diagrams in the base change of the fat
slice have cocones. -/
theorem isCardinalFiltered_comma_of_cocones (f : C ⟶ D) (d : D _⦋0⦌)
    (h : ∀ (A : SSet.{u}) [A.Finite]
      (g : A ⟶ pullback f (altSliceOver.forget (SSet.yonedaEquiv.symm d : Δ[0] ⟶ D))),
      ∃ (y : (pullback f (altSliceOver.forget (SSet.yonedaEquiv.symm d : Δ[0] ⟶ D))) _⦋0⦌)
        (H : A ⊗ Δ[1] ⟶ pullback f (altSliceOver.forget (SSet.yonedaEquiv.symm d : Δ[0] ⟶ D))),
        ι₀ ≫ H = g ∧ ι₁ ≫ H = SSet.const y) :
    SSet.IsCardinalFiltered.{w} Cardinal.aleph0 (comma f d) := by
  have hR' := IsPullback.of_hasPullback f
    (altSliceOver.forget (SSet.yonedaEquiv.symm d : Δ[0] ⟶ D))
  have := ((isRightFibration_overVertex_forget d).of_isPullback
    (baseChange.isPullback f (overVertex.forget d)).flip).innerFibration
  have : Quasicategory (comma f d) := quasicategory_of_innerFibration (commaProj f d)
  obtain ⟨ψ, e, hψ, ⟨H₀, h₀₀, h₀₁, hH₀⟩, ⟨H₁, h₁₀, h₁₁, hH₁⟩, ⟨H₂, h₂₀, h₂₁, hH₂⟩⟩ :=
    altSliceOver.exists_inverse_ofSlim d
  obtain ⟨φ', ψ', -, he₀⟩ := exists_isEquivalence_baseChange
    (baseChange.isPullback f (overVertex.forget d)) hR' (isRightFibration_overVertex_forget d)
    (isRightFibration_altSliceOver_forget d) (altSliceOver.ofSlim d)
    (altSliceOver.ofSlim_forget d) ψ hψ H₀ h₀₀ h₀₁
    (by rw [hH₀, Category.assoc (altSliceOver.ofSlim d), hψ, altSliceOver.ofSlim_forget])
    H₁ h₁₀ h₁₁ (by rw [hH₁, Category.assoc ψ, altSliceOver.ofSlim_forget, hψ])
    H₂ h₂₀ h₂₁ (by rw [hH₂, Category.id_comp])
  refine ⟨inferInstance, fun A p hA => ?_⟩
  have := finite_of_lift_mk_lt hA
  obtain ⟨y, H, hH₀, hH₁⟩ := h A (p ≫ φ')
  obtain ⟨E, hE₀, hE₁, -⟩ := (he₀.symm).comp_left p
  have a₀ : ι₀ ≫ E = p := by rw [hE₀, Category.comp_id]
  have b₀ : ι₀ ≫ H ≫ ψ' = p ≫ φ' ≫ ψ' := by rw [reassoc_of% hH₀]
  have b₁ : ι₁ ≫ H ≫ ψ' = SSet.const (ψ'.app _ y) := by rw [reassoc_of% hH₁, const_comp]
  obtain ⟨K, K₀, K₁, -⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls E a₀ hE₁ ≫ MapEdge.cls (H ≫ ψ') b₀ b₁)
  obtain ⟨c, -, -⟩ := exists_coconeCylinder_eq (p := p) K _ K₀ K₁
  exact ⟨c⟩

end InfinityCat

end
