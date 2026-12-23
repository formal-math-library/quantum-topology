/-
Marked ribbons along deformations of diagrams coloured by marks.
-/
import Canon.Bridge.Proofs.Export.CGP.MarkColouring
import Canon.Lemmas.Export.CGP.Marks
import Canon.Export.CGP.SpaceGraph

/-!
# Marks along deformations

When each component has a mark of its own, a deformation of diagrams coloured by marks carries
the ribbons of these marks to each other, so over the category of the colours it is an isotopy of
marked graphs.

## Main results

* `Export.MarkTable.eqvGen_isMarkedStep`
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}

namespace MarkTable

variable {Γ : RibbonGraphB} {K : Γ.Colouring C}
  {D D' : Diagram (Boundary.empty : Boundary (MarkRow (Fin Γ.ribbons))) Boundary.empty}

/-- A smooth deformation keeps the coloured graph, so being marked. -/
theorem isMarked_iff_of_isDeformationStep (h : D.IsDeformationStep D') :
    IsMarked D.colouring ↔ IsMarked D'.colouring := by
  obtain ⟨γ, ν, κ, -, -, -, -, -, h1⟩ := h
  let P : (Σ Δ : RibbonGraphB, Δ.Colouring (MarkRow (Fin Γ.ribbons)) ×
      (Fin Δ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Δ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
      (Fin Δ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) → Prop := fun x => IsMarked x.2.1
  show P D.data ↔ P D'.data
  rw [h1]
  rfl

/-- Being marked is kept by deformations. -/
theorem isMarked_iff_of_isDeformableTo (h : D.IsDeformableTo D') :
    IsMarked D.colouring ↔ IsMarked D'.colouring := by
  induction h with
  | rel E E' h =>
    rcases h with h | h
    · exact ⟨fun hm => hm.of_figure_eq h, fun hm => hm.of_figure_eq h.symm⟩
    · exact isMarked_iff_of_isDeformationStep h
  | refl E => rfl
  | symm E E' _ ih => exact ih.symm
  | trans E E' E'' _ _ ih ih' => exact ih.trans ih'

/-- A smooth deformation keeps the numbers of the ribbons with a colour. -/
theorem exists_val_eq_of_isDeformationStep (h : D.IsDeformationStep D')
    (ρ' : Fin D'.graph.ribbons) :
    ∃ ρ : Fin D.graph.ribbons, (ρ : ℕ) = ρ' ∧ D.colouring.ribbon ρ = D'.colouring.ribbon ρ' := by
  obtain ⟨γ, ν, κ, -, -, -, -, -, h1⟩ := h
  let P : (Σ Δ : RibbonGraphB, Δ.Colouring (MarkRow (Fin Γ.ribbons)) ×
      (Fin Δ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Δ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
      (Fin Δ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) → Prop :=
    fun x => ∃ ρ : Fin x.1.ribbons,
      (ρ : ℕ) = ρ' ∧ x.2.1.ribbon ρ = D'.colouring.ribbon ρ'
  have h2 : P D'.data := ⟨ρ', rfl, rfl⟩
  rw [h1] at h2
  exact h2

/-- The marks of the components are carried to each other, colours read over `C`. -/
theorem eqvGen_isMarkedStep {p : Fin n → Fin Γ.ribbons} (h : D.IsDeformableTo D')
    (hD : IsMarked D.colouring) (hD' : IsMarked D'.colouring) (hm : HasMarks D (pt ∘ p))
    (κ : Fin n → Fin D.graph.ribbons) (κ' : Fin n → Fin D'.graph.ribbons)
    (hκ : ∀ i, D.colouring.ribbon (κ i) = pt (p i))
    (hκ' : ∀ i, D'.colouring.ribbon (κ' i) = pt (p i)) :
    Relation.EqvGen IsMarkedStep ⟨lift K D hD, κ⟩ ⟨lift K D' hD', κ'⟩ := by
  induction h with
  | rel E E' h =>
    refine .rel _ _ ?_
    rcases h with h | h
    · refine Or.inl ⟨?_, fun i => ?_⟩
      · rw [figure_lift, figure_lift, h]
      · obtain ⟨ρ₀, -, hρ₀⟩ := hm i
        obtain ⟨ρ₁, -, hρ₁⟩ := hm.of_figure_eq h i
        refine subset_antisymm ?_ ?_ <;> rintro _ ⟨s, hs, rfl⟩
        · obtain ⟨ρ', s', hs', hcol, he⟩ := exists_strand_eq_of_figure_eq h (κ i) hs
          obtain rfl : ρ' = κ' i :=
            ((hρ₁ ρ').1 (hcol.trans (hκ i))).trans ((hρ₁ (κ' i)).1 (hκ' i)).symm
          exact ⟨s', hs', he⟩
        · obtain ⟨ρ', s', hs', hcol, he⟩ := exists_strand_eq_of_figure_eq h.symm (κ' i) hs
          obtain rfl : ρ' = κ i :=
            ((hρ₀ ρ').1 (hcol.trans (hκ' i))).trans ((hρ₀ (κ i)).1 (hκ i)).symm
          exact ⟨s', hs', he⟩
    · refine Or.inr ⟨lift_isDeformationStep hD hD' h, fun i => ?_⟩
      obtain ⟨ρ₀, -, hρ₀⟩ := hm i
      obtain ⟨ρ, hv, hρ⟩ := exists_val_eq_of_isDeformationStep h (κ' i)
      obtain rfl : ρ = κ i :=
        ((hρ₀ ρ).1 (hρ.trans (hκ' i))).trans ((hρ₀ (κ i)).1 (hκ i)).symm
      exact hv
  | refl E =>
    obtain rfl : κ = κ' := funext fun i => by
      obtain ⟨ρ₀, -, hρ₀⟩ := hm i
      exact ((hρ₀ _).1 (hκ i)).trans ((hρ₀ _).1 (hκ' i)).symm
    exact .refl _
  | symm E E' h ih =>
    exact .symm _ _ (ih hD' hD ((hasMarks_iff_of_isDeformableTo h).2 hm) κ' κ hκ' hκ)
  | trans E E' E'' h _ ih ih' =>
    have hm' := (hasMarks_iff_of_isDeformableTo h).1 hm
    have hE' := (isMarked_iff_of_isDeformableTo h).1 hD
    choose κ₁ _ hκ₁ using hm'
    exact .trans _ ⟨lift K E' hE', κ₁⟩ _ (ih hD hE' hm κ κ₁ hκ fun i => (hκ₁ i _).2 rfl)
      (ih' hE' hD' ((hasMarks_iff_of_isDeformableTo h).1 hm) κ₁ κ' (fun i => (hκ₁ i _).2 rfl) hκ')

end MarkTable

end Export

end
