import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces

/-!
# The fibres of a left-tensored infinity-category

In the model over `N(Δᵒᵖ)` an infinity-category tensored over a monoidal one is a map to it.  The
fibre over `[n]` is the underlying infinity-category, the fibre over `[0]`, together with `n`
copies of the underlying infinity-category of the monoidal one.

## Main results

* `Checks.exists_isEquivalence_fibre_of_isLeftTensored`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat

noncomputable section

namespace Checks

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- **The fibre over `[n]` consists of `n` acting objects and one object acted on**: the acting
objects are the values at the elementary intervals of `[n]`, the last one is carried along the
inclusion of the last vertex. -/
theorem exists_isEquivalence_fibre_of_isLeftTensored (h : IsLeftTensored p r) (n : ℕ) :
    ∃ (F : Fin n → ((fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
        deltaUnderlying 1 p))
      (G : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r),
      (∀ j, IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋n⦌) fun _ => j) (F j)) ∧
        IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge n) G ∧
          IsEquivalence (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌) ≫ Pi.lift F) G) := by
  obtain ⟨G, hG, hE⟩ := h.segal n
  obtain ⟨F, hF, hF'⟩ := h.isDeltaMonoidal.segal fun _ => ⦋n⦌
  have hu := h.isDeltaMonoidal.isCoCartesianFibration.1
  refine ⟨fun j => F fun _ => j, G, fun j => hF _, hG, ?_⟩
  let e : Fin n ≃ DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌) :=
    ⟨fun j _ => j, fun c => c 0, fun _ => rfl,
      fun c => funext fun k => by rw [Subsingleton.elim k 0]⟩
  let D : SSet.{u} := deltaUnderlying 1 p
  have he : Pi.lift F ≫ (Pi.reindex e fun _ => D).inv = Pi.lift fun j : Fin n => F fun _ => j := by
    rw [Iso.comp_inv_eq]
    refine Pi.hom_ext _ _ fun c => ?_
    obtain ⟨j, rfl⟩ := e.surjective c
    have h1 := Pi.reindex_hom_π e (fun _ => D) j
    rw [Category.assoc, h1]
    exact (Pi.lift_π F (e j)).trans (Pi.lift_π (fun j : Fin n => F fun _ => j) j).symm
  have hP : IsEquivalence (Pi.lift fun j : Fin n => F fun _ => j) := by
    rw [← he]
    have := hF'.2.1
    exact hF'.comp (isEquivalence_of_isIso _)
  have hM : Quasicategory (tensoredUnderlying p r : SSet.{u}) := by
    have := h.isCoCartesianFibration.1
    exact quasicategory_fibre _ _
  have key := hE.comp (LanglandsTheory.isEquivalence_tensorHom hP (isEquivalence_of_isIso (𝟙 _)))
  rwa [lift_map, Category.comp_id] at key

end Checks

end
