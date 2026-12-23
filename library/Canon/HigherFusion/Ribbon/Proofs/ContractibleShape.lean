import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismProgram.Noncompact.Proofs.CoherentInvolution
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Mathlib.CategoryTheory.PUnit

/-!
# Coherent transformations out of a point over a shape that contracts

If an endofunctor of a shape is joined to the identity and to a constant functor by natural
transformations, and a diagram of Kan complexes on the shape sends every arrow to a weak
equivalence, then its coherent transformations out of the point are its value at the constant
object: restriction along the endofunctor is then homotopic to a weak equivalence and to
restriction along the constant one.

## Main results

* `HigherFusion.isWeakEquivalence_evalAt_of_contraction`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E]

/-- **Out of the point, a diagram of weak equivalences on a contracting shape is its value.** -/
theorem isWeakEquivalence_evalAt_of_contraction {Φ : E ⥤ E} {e₀ : E} (θ : Φ ⟶ 𝟭 E)
    (ψ : Φ ⟶ (Functor.const E).obj e₀) (G : E ⥤ SSet.{0})
    (hG : ∀ e, SSet.KanComplex (G.obj e))
    (hw : ∀ {e e' : E} (f : e ⟶ e'), HigherCat.IsWeakEquivalence (G.map f)) :
    HigherCat.IsWeakEquivalence
      (coherentNat.evalAt (F := 𝟙_ (E ⥤ SSet.{0})) (G := G) e₀ PUnit.unit) := by
  let point : Discrete PUnit.{1} ⥤ E := Functor.fromPUnit e₀
  let star : E ⥤ Discrete PUnit.{1} := Functor.star E
  let F : E ⥤ SSet.{0} := 𝟙_ (E ⥤ SSet.{0})
  have hΦ : HigherCat.IsWeakEquivalence (coherentNat.reindex Φ F G) :=
    (isWeakEquivalence_postcomp (Φ ⋙ F) (β := Functor.whiskerRight θ G) (fun e => hw _)
      (fun _ => hG _) fun _ => hG _).of_comp_right
        ((((isWeakEquivalence_id _).comp (isWeakEquivalence_precomp
          (α := Functor.whiskerRight θ F) (G := 𝟭 E ⋙ G)
          (fun _ => isWeakEquivalence_id (𝟙_ SSet.{0})) fun _ => hG _))).of_homotopyClass_eq
            (homotopyClass_reindex θ F G).symm)
  have hc : HigherCat.IsWeakEquivalence
      (coherentNat.reindex ((Functor.const E).obj e₀) F G) :=
    (isWeakEquivalence_precomp (α := Functor.whiskerRight ψ F)
      (G := (Functor.const E).obj e₀ ⋙ G) (fun _ => isWeakEquivalence_id (𝟙_ SSet.{0}))
        fun _ => hG _).of_comp_right
      ((hΦ.comp (isWeakEquivalence_postcomp (Φ ⋙ F) (β := Functor.whiskerRight ψ G)
        (fun e => hw _) (fun _ => hG _) fun _ => hG _)).of_homotopyClass_eq
          (homotopyClass_reindex ψ F G))
  have hp : HigherCat.IsWeakEquivalence (coherentNat.reindex point F G) := by
    refine CobordismProgram.isWeakEquivalence_of_comp_comp
      (g := coherentNat.reindex star (point ⋙ F) (point ⋙ G))
      (h := coherentNat.reindex point (star ⋙ point ⋙ F) (star ⋙ point ⋙ G)) ?_ ?_
    · rw [coherentNat.reindex_reindex]
      exact hc
    · rw [coherentNat.reindex_reindex]
      exact isWeakEquivalence_id _
  let P : Discrete PUnit.{1} ⥤ Type := (Functor.const _).obj PUnit
  let w : UniversalElement P (Discrete.mk PUnit.unit) :=
    { elt := PUnit.unit
      arrow := fun {_} _ => Discrete.eqToHom rfl
      map_arrow := fun _ => rfl
      arrow_map := fun _ => Subsingleton.elim _ _ }
  have hy : HigherCat.IsWeakEquivalence (coherentNat.evalAt (F := point ⋙ F) (G := point ⋙ G)
      (Discrete.mk PUnit.unit) PUnit.unit) :=
    w.isWeakEquivalence_evalAt (point ⋙ G)
  exact (hp.comp hy).of_homotopyClass_eq (congrArg HomotopyClass.mk
    (coherentNat.reindex_evalAt point F G (Discrete.mk PUnit.unit) PUnit.unit))

end HigherFusion

end
