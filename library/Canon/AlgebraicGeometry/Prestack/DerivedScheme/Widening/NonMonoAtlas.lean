import Canon.AlgebraicGeometry.Prestack.DerivedScheme
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Products

namespace AlgebraicGeometry.Prestack.IsScheme.WideningProbe

open CategoryTheory Limits Opposite

/-- The first projection `Bool × Bool → Bool` in `Type` is not a monomorphism.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §3.1.1.
Catalogue: ht-def-derived-scheme. -/
theorem not_mono_fst : ¬ Mono (prod.fst : Bool ⨯ Bool ⟶ Bool) := by
  intro h
  have e := h.right_cancellation
    (prod.lift (TypeCat.ofHom fun _ : PUnit.{1} => true) (TypeCat.ofHom fun _ => true))
    (prod.lift (TypeCat.ofHom fun _ : PUnit.{1} => true) (TypeCat.ofHom fun _ => false))
    (by simp only [prod.lift_fst])
  have e' := congrArg (· ≫ prod.snd) e
  simp only [prod.lift_snd] at e'
  exact absurd (ConcreteCategory.congr_hom e' PUnit.unit) (by simp)

/-- The probe: over `C = Type`, with the trivial topologies and `O = Cl = ⊤`, the representable
prestack of `Bool` is a scheme (the proof takes the first projection `Bool × Bool → Bool` as atlas;
the statement records only that this map meets the `O` clause); and the
class `O` is not contained in the monomorphisms (open embeddings are monomorphisms in the source),
witnessed in the proof by that first projection (`not_mono_fst`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §3.1.1.
Catalogue: ht-def-derived-scheme. -/
theorem over_types :
    IsScheme (⊥ : GrothendieckTopology Type) ⊥ ⊤ ⊤ (yoneda.obj Bool) ∧
      (⊤ : MorphismProperty Type).presheaf (yoneda.map (prod.fst : Bool ⨯ Bool ⟶ Bool)) ∧
      ¬ ((⊤ : MorphismProperty Type) ≤ MorphismProperty.monomorphisms Type) := by
  have hfst : (⊤ : MorphismProperty Type).presheaf
      (yoneda.map (prod.fst : Bool ⨯ Bool ⟶ Bool)) :=
    MorphismProperty.relative_map trivial
  refine ⟨⟨Presieve.isSheaf_bot, ?_, ?_⟩, hfst, fun h => not_mono_fst (h _ trivial)⟩
  · have hd : (⊤ : MorphismProperty Type).presheaf (yoneda.map (diag Bool)) :=
      MorphismProperty.relative_map trivial
    have e : diag (yoneda.obj Bool) =
        yoneda.map (diag Bool) ≫ (PreservesLimitPair.iso yoneda Bool Bool).hom := by
      apply prod.hom_ext <;>
        simp [PreservesLimitPair.iso_hom, ← Functor.map_comp, diag, prod.lift_fst, prod.lift_snd]
    rw [e]
    exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 hd
  · refine ⟨PUnit, fun _ => Bool ⨯ Bool, fun _ => yoneda.map prod.fst, fun _ => hfst,
      fun T y => ⟨⊤, GrothendieckTopology.top_mem _ T, fun T' g _ => ⟨PUnit.unit,
        prod.lift (g ≫ y) (g ≫ y), by simp; exact prod.lift_fst _ _⟩⟩⟩

end AlgebraicGeometry.Prestack.IsScheme.WideningProbe
