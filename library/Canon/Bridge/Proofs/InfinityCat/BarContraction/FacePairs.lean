import Canon.Bridge.Proofs.InfinityCat.BarContraction.Main
import Canon.Lemmas.InfinityCat.Operators.MonoidalModuleAction

/-!
# Face pairs of a contracted bar construction

At an object `w` over `[0]` the two homotopies that contract a bar construction, over leaving out
the last vertex and over the last vertex, are the two faces out of one object over `[1]`, to `w`
and to the value of the section at the image of `w`.

See more: Lurie, *Higher algebra*, Proposition 4.4.3.16.

## Main results

* `InfinityCat.exists_facePair_of_contraction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {D B : SSet.{u}} {q : D ⟶ NDelta.{u} 1}

/-- **The face pair of a contraction** at an object over `[0]`: its two edges are the components
of the two homotopies. -/
theorem exists_facePair_of_contraction {μ : D ⟶ B} {σ : B ⟶ D}
    (hσ : σ ≫ q = SSet.const (NDelta.pt fun _ => ⦋0⦌)) {h₁ h₂ : D ⊗ Δ[1] ⟶ D}
    (h₀ : ι₀ ≫ h₁ = ι₀ ≫ h₂) (h₁₁ : ι₁ ≫ h₁ = 𝟙 _) (h₂₁ : ι₁ ≫ h₂ = μ ≫ σ)
    (hq₁ : h₁ ≫ q = q ▷ Δ[1] ≫ nerveHomotopy
      (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.{u}.op ⟶ 𝟭 _))
    (hq₂ : h₂ ≫ q = q ▷ Δ[1] ≫ nerveHomotopy DeltaN.lastVertex)
    (hc₁ : ∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₁)))
    (hc₂ : ∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₂)))
    (w : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌) :
    ∃ (y : (fibre q (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌)
      (v₀ : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌),
      v₀.1 = σ.app _ (μ.app _ w.1) ∧ Nonempty (FacePair q y v₀ w) := by
  have hw : q.app _ w.1 = NDelta.pt fun _ => ⦋0⦌ := (vertex_mem_fibre_iff _ _ _).1 w.2
  let e₁ := MapEdge.component (f := ι₀ ≫ h₁) (g := 𝟙 D) h₁ rfl h₁₁ w.1
  let e₂ := MapEdge.component (f := ι₀ ≫ h₁) (g := μ ≫ σ) h₂ h₀.symm h₂₁ w.1
  have hv : (σ.app _ (μ.app _ w.1)) ∈ (fibre q (NDelta.pt fun _ => ⦋0⦌)).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 (congrArg (fun φ : B ⟶ _ => φ.app _ (μ.app _ w.1)) hσ)
  have key : ∀ {F : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ} (h : D ⊗ Δ[1] ⟶ D) (α : DeltaN.addMarked.{u}.op ⟶ F),
      h ≫ q = q ▷ Δ[1] ≫ nerveHomotopy α →
      q.app _ (SSet.yonedaEquiv (lift (SSet.const w.1) (𝟙 Δ[1]) ≫ h)) =
        ComposableArrows.mk₁ (α.app (nerveEquiv (q.app _ w.1))) := fun {F} h α hh => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hh).trans
        ((lift_whiskerRight_assoc _ _ _ _).trans (congrArg
          (fun c => lift c (𝟙 Δ[1]) ≫ nerveHomotopy α) (SSet.const_comp _ _)))))).trans ?_)
    exact (congrArg (fun x => SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ nerveHomotopy α))
      (nerveEquiv.symm_apply_apply (q.app _ w.1)).symm).trans (component_nerveHomotopy α _)
  have hy : (ι₀ ≫ h₁).app _ w.1 ∈ (fibre q (NDelta.pt fun _ => ⦋1⦌)).obj (op ⦋0⦌) := by
    refine (vertex_mem_fibre_iff _ _ _).2 ?_
    refine ((congrArg (fun φ : D ⟶ _ => φ.app _ w.1) (show (ι₀ ≫ h₁) ≫ q = q ≫ nerveMap _ by
      exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hq₁).trans
        ((ι₀_comp_assoc _ _).trans (congrArg (q ≫ ·) (ι₀_nerveHomotopy _)))))).trans
      (congrArg ((nerveMap DeltaN.addMarked.{u}.op).app _) hw)).trans ?_
    exact NDelta.addMarked_pt 0
  refine ⟨⟨_, hy⟩, ⟨_, hv⟩, rfl, ⟨⟨e₂, e₁, ?_, ?_, hc₂ _, hc₁ _⟩⟩⟩
  · refine (key h₂ DeltaN.lastVertex hq₂).trans ?_
    rw [hw]
    exact congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => (NDelta.edgeOf.{u} g).edge)
      (show SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ (0 : Fin 2) by decide)
  · refine (key h₁ _ hq₁).trans ?_
    rw [hw]
    rfl

end InfinityCat
