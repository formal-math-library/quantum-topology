import Canon.CobordismProgram.Noncompact.Proofs.CoherentInvolution
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Restriction of coherent transformations along a coreflective inclusion of indices

For an adjunction `L ⊣ R` with invertible unit, a diagram is compared by the counit with the one
restricted along `L` and then along `R`.  When coherent transformations into a diagram of Kan
complexes see this comparison as a weak equivalence, they are those of the restrictions along `L`.

## Main results

* `CobordismProgram.isWeakEquivalence_reindex_coreflective`
-/

universe u

open CategoryTheory HigherCat HigherCat.Bridge

namespace CobordismProgram

variable {D D' : Type} [SmallCategory D] [SmallCategory D'] {L : D' ⥤ D} {R : D ⥤ D'}

/-- **Restriction along a coreflective inclusion of indices is a weak equivalence** on coherent
transformations out of a diagram whose comparison by the counit they see as a weak equivalence. -/
theorem isWeakEquivalence_reindex_coreflective (adj : L ⊣ R) [IsIso adj.unit]
    (X G : D ⥤ SSet.{u})
    (hX : IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerRight adj.counit X : (R ⋙ L) ⋙ X ⟶ 𝟭 D ⋙ X) (𝟭 D ⋙ G)))
    (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    IsWeakEquivalence (coherentNat.reindex L X G) := by
  refine isWeakEquivalence_of_comp_comp
    (g := coherentNat.reindex R (L ⋙ X) (L ⋙ G) ≫
      coherentNat.postcomp ((R ⋙ L) ⋙ X) (Functor.whiskerRight adj.counit G :
        (R ⋙ L) ⋙ G ⟶ 𝟭 D ⋙ G))
    (h := coherentNat.reindex L ((R ⋙ L) ⋙ X) (𝟭 D ⋙ G)) ?_ ?_
  · exact ((isWeakEquivalence_id _).comp hX).of_homotopyClass_eq
      (homotopyClass_reindex adj.counit X G).symm
  · have hη : IsWeakEquivalence (coherentNat.reindex (L ⋙ R) (L ⋙ X) (L ⋙ G)) :=
      (isWeakEquivalence_precomp
        (α := Functor.whiskerRight adj.unit (L ⋙ X)) (G := (L ⋙ R) ⋙ L ⋙ G)
        (fun d ↦ isWeakEquivalence_of_isIso _) fun _ ↦ hG _).of_comp_right
        (((isWeakEquivalence_id _).comp (isWeakEquivalence_postcomp (𝟭 D' ⋙ L ⋙ X)
          (β := Functor.whiskerRight adj.unit (L ⋙ G))
          (fun d ↦ isWeakEquivalence_of_isIso _) (fun _ ↦ hG _) fun _ ↦ hG _)
          ).of_homotopyClass_eq (homotopyClass_reindex adj.unit (L ⋙ X) (L ⋙ G)))
    refine Eq.subst (motive := fun t ↦ IsWeakEquivalence t) ?_ (hη.comp
      (isWeakEquivalence_postcomp ((L ⋙ R) ⋙ L ⋙ X)
        (β := Functor.whiskerLeft L (Functor.whiskerRight adj.counit G))
        (fun d ↦ ?_) (fun _ ↦ hG _) fun _ ↦ hG _))
    · rfl
    · have : IsIso (L.map (adj.unit.app d) ≫ adj.counit.app (L.obj d)) :=
        Eq.mpr (congrArg (fun t ↦ IsIso t) (adj.left_triangle_components d)) (IsIso.id _)
      have := IsIso.of_isIso_comp_left (L.map (adj.unit.app d)) (adj.counit.app (L.obj d))
      exact isWeakEquivalence_of_isIso (G.map (adj.counit.app (L.obj d)))

end CobordismProgram
