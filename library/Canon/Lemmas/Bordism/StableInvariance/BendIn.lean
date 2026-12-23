/-
A field theory is determined on a bordism by its value on the bordism with the source bent.
-/
import Canon.Bordism.TQFT
import Canon.Lemmas.Bordism.Dual
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Bending the source of a bordism

A bordism `W : M → N` is recovered from `W.bendIn : ∅ → N ⊔ M̄` by composing with the evaluation
of `M`.  So the value of a field theory on `W` is determined by its value on `W.bendIn`.

## Main results

* `BordismB.mk_bendIn_whiskerRight_comp`: the recovery.
* `BordismB.TQFT.map_mk_eq_of_bendIn`: the consequence for field theories.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe u v

namespace BordismB

open ClosedOrientedManifold

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The bent bordism, with the evaluation of the source attached, is the bordism. -/
theorem mk_bendIn_whiskerRight_comp (W : BordismB M N) :
    (Hom.mk W.bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ N ⊗ M.reverse) ▷ M ≫
        (α_ N M.reverse M).hom ≫
          N ◁ (Hom.mk (cylinder M).bendOut : M.reverse ⊗ M ⟶ 𝟙_ _) =
      (λ_ M).hom ≫ (Hom.mk W : M ⟶ N) ≫ (ρ_ N).inv := by
  obtain ⟨a₁, a₂, hW⟩ := exists_isGluing_cylinder_self W
  obtain ⟨b₁, b₂, hC⟩ := exists_isGluing_cylinder_self (cylinder M)
  obtain ⟨c₁, c₂, hD⟩ := exists_isGluing_self_cylinder W
  have h := hW.zigzag hC hD
  change ((Hom.mk W.bendIn).tensor (Hom.id M)).comp
      ((Hom.ofDiffeo (sumAssoc N M.reverse M) (preserves_sumAssoc N M.reverse M)).comp
        ((Hom.id N).tensor (Hom.mk (cylinder M).bendOut))) =
    (Hom.ofDiffeo (emptySum M) (preserves_emptySum M)).comp
      ((Hom.mk W).comp
        (Hom.ofDiffeo (sumEmpty N).symm (preserves_symm (sumEmpty N) (preserves_sumEmpty N))))
  have h1 : ((Hom.mk W.bendIn).tensor (Hom.id M)).comp
      (Hom.ofDiffeo (sumAssoc N M.reverse M) (preserves_sumAssoc N M.reverse M)) =
      Hom.mk ((W.bendIn.sum (cylinder M)).relabelOut (sumAssoc N M.reverse M)
        (preserves_sumAssoc N M.reverse M)) :=
    Hom.mk_comp_ofDiffeo _ _ _
  have h2 : ((Hom.ofDiffeo (emptySum M) (preserves_emptySum M)).comp (Hom.mk W)).comp
      (Hom.ofDiffeo (sumEmpty N).symm (preserves_symm (sumEmpty N) (preserves_sumEmpty N))) =
      Hom.mk ((W.relabelIn (emptySum M) (preserves_emptySum M)).relabelOut
        (sumEmpty N).symm (preserves_symm (sumEmpty N) (preserves_sumEmpty N))) := by
    rw [Hom.ofDiffeo_comp_mk, Hom.mk_comp_ofDiffeo]
  rw [← Hom.comp_assoc, h1, ← Hom.comp_assoc, h2]
  exact Hom.mk_comp_mk_eq_of_isGluing h

namespace TQFT

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- Two bordisms with the same value on their bent forms have the same value. -/
theorem map_mk_eq_of_bendIn (Z : TQFT m D) {W W' : BordismB M N}
    (h : Z.map (Hom.mk W.bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ N ⊗ M.reverse) =
      Z.map (Hom.mk W'.bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ N ⊗ M.reverse)) :
    Z.map (Hom.mk W : M ⟶ N) = Z.map (Hom.mk W' : M ⟶ N) := by
  have key : ∀ V : BordismB M N, Z.map (Hom.mk V : M ⟶ N) =
      Z.map (λ_ M).inv ≫ Z.map ((Hom.mk V.bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ _) ▷ M) ≫
        Z.map ((α_ N M.reverse M).hom ≫
          N ◁ (Hom.mk (cylinder M).bendOut : M.reverse ⊗ M ⟶ 𝟙_ _) ≫ (ρ_ N).hom) := by
    intro V
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    have := mk_bendIn_whiskerRight_comp V
    rw [← Category.assoc (α_ N M.reverse M).hom, ← Category.assoc ((Hom.mk V.bendIn : _ ⟶ _) ▷ M),
      this]
    simp
  rw [key W, key W', Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight, h]

end TQFT

end BordismB
