import Canon.CobordismGeneral.Values.Proofs.Overlap.Empty
import Canon.CobordismProgram.Wall.Proofs.Overlap.Band

/-!
# The tilted products of sliced walls over no colours

Sliced bordisms with walls with no allowed colour have no points.  So they are modelled by the
diagram without simplices, and every target sees the tilted products over the empty set of colours
as an equivalence.

## Main results

* `CobordismProgram.Walls.exists_isLocal_of_forall_not`: no simplices model no allowed values.
* `CobordismProgram.Walls.isWeakEquivalence_precomp_wallBandPart_empty`: the equivalence.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.IsLocal Local.Sub Local.model Opens.fieldBord)
open CobordismGeneral.Slices (slicedType forgetLast)
open CobordismGeneral.Values (emptyDiagram isEmpty_emptyDiagram)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

/-- Sliced walls with an impossible condition receive a local map from the diagram without
simplices. -/
theorem exists_isLocal_of_forall_not {n : ℕ} {K : ℝ → (Fin (n + 1) → ℝ) → Prop}
    (hK : ∀ x b, ¬ K x b) :
    ∃ α : emptyDiagram (Opens.fieldBord (slicedType n)) ⟶ (slicedWallSubOn K).toDiagram,
      Local.IsLocal α := by
  have e : CobordismLow.Opens.valueSub (slicedType n) (fun _ ↦ False) = slicedWallSubOn K :=
    Local.Sub.ext fun {d L} z ↦ ⟨fun h ↦ ⟨fun p hp ↦ (h ⟨p, hp⟩).elim, fun q ↦ (h q).elim,
      fun q ↦ (h q).elim⟩, fun h q ↦ hK _ _ (h.2.2 q)⟩
  rw [← e]
  exact CobordismGeneral.Values.exists_isLocal_emptyDiagram (slicedType n) fun _ h ↦ h

variable {k : ℕ} (ε : ℝ) (h : ε ≠ 0)

/-- **The tilted products over no colours** are seen as an equivalence by complete targets. -/
theorem isWeakEquivalence_precomp_wallBandPart_empty
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1)} (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence (mapSpace.precomp (wallBandPart ε h (∅ : Set (Fin (k + 1) → ℝ)))
      (Local.model C)) := by
  obtain ⟨α, hα⟩ := exists_isLocal_of_forall_not (n := k)
    (K := fun x b ↦ wallColour x b ∈ (∅ : Set (Fin (k + 1) → ℝ))) fun _ _ hx ↦ hx
  obtain ⟨β, hβ⟩ := exists_isLocal_of_forall_not (n := k + 1)
    (K := fun x b ↦ bandColour x b ∈ (∅ : Set (Fin (k + 1) → ℝ))) fun _ _ hx ↦ hx
  let A := Functor.whiskerLeft (forgetLast k) α
  let ι : forgetLast k ⋙ emptyDiagram (Opens.fieldBord (slicedType k)) ⟶
      emptyDiagram (Opens.fieldBord (slicedType (k + 1))) :=
    { app := fun d ↦
        { app := fun L ↦ ↾fun z ↦ ((isEmpty_emptyDiagram _ _ L).false z).elim
          naturality := fun L _ _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
            ((isEmpty_emptyDiagram _ _ L).false z).elim }
      naturality := fun d _ _ ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        ((isEmpty_emptyDiagram _ _ L).false z).elim }
  have : IsIso ι := CobordismLow.Local.Sub.isIso_of_isEmpty ι
    (fun _ _ ↦ isEmpty_emptyDiagram _ _ _) (isEmpty_emptyDiagram _)
  have e : A ≫ wallBandPart ε h ∅ = ι ≫ β := by
    ext d L z
    exact ((isEmpty_emptyDiagram _ _ L).false z).elim
  have hTt := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (CobordismGeneral.Slices.isWeakEquivalence_precomp_forgetLast hα hC)).1 ?_
  exact (congrArg Canon.IsWeakEquivalence
    ((Canon.mapSpace.precomp_comp A (wallBandPart ε h ∅) (Local.model C)).symm.trans
      (congrArg (fun u ↦ mapSpace.precomp u (Local.model C)) e))).mpr
        (((CobordismLow.Local.isLocal_of_isIso ι).comp hβ).isWeakEquivalence hTt)

end CobordismProgram.Walls
