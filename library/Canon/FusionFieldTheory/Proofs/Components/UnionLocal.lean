/-
A contractible part glued to the range of a monomorphism.
-/
import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.PointSimplices

/-!
# Contractible parts glued to ranges

If a subdiagram `E` has contractible spaces and so has its preimage along a monomorphism `φ`, then
the domain of `φ` includes locally into the union of `E` with the range of `φ`, and values on `E`
and on the domain which agree on the preimage give a value on this union.

* `FusionFieldTheory.isLocal_lift_union`: the inclusion is local.
* `FusionFieldTheory.exists_union_value`: the glued value.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow CobordismLow.Local
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory

variable {N : ℕ} {P F : Diagram N} (φ : P ⟶ F) [Mono φ] (E : Sub F)

/-- The preimage of a part maps to it. -/
abbrev preimageMap : (Sub.preimage φ E).toDiagram ⟶ E.toDiagram :=
  Sub.lift ((Sub.preimage φ E).ι ≫ φ) E fun z ↦ z.2

/-- The preimage, the part, the domain and the union form a pushout. -/
theorem isPushout_union :
    IsPushout (preimageMap φ E) (Sub.preimage φ E).ι
      (Sub.homOfLE (show E ≤ Sub.union E (Sub.range φ) from fun _ _ _ h ↦ Or.inl h))
      (Sub.lift φ (Sub.union E (Sub.range φ)) fun z ↦ Or.inr ⟨z, rfl⟩) :=
  Sub.isPushout_attach φ _ _ (fun _ h ↦ h) fun {d l} _ _ _ _ e ↦
    injective_of_mono ((φ.app d).app l) e

/-- **The domain includes locally into the union** when the part and its preimage have
contractible spaces. -/
theorem isLocal_lift_union (hE : ∀ d, Canon.IsContractibleSSet (E.toDiagram.obj d))
    (hQ : ∀ d, Canon.IsContractibleSSet ((Sub.preimage φ E).toDiagram.obj d)) :
    IsLocal (Sub.lift φ (Sub.union E (Sub.range φ)) fun z ↦ Or.inr ⟨z, rfl⟩) := by
  have : Mono (preimageMap φ E) :=
    mono_of_mono_fac (Sub.lift_ι ((Sub.preimage φ E).ι ≫ φ) E fun z ↦ z.2)
  exact (isLocal_of_levelwise fun d ↦ (Bridge.isWeakEquivalence_iff _).1
    (Canon.isWeakEquivalence_of_isContractibleSSet ((preimageMap φ E).app d) (hQ d) (hE d))
      ).of_isPushout (isPushout_union φ E).flip

/-- **The glued value.** -/
theorem exists_union_value (Z : Diagram N) (a : (mapSpace E.toDiagram Z) _⦋0⦌)
    (b : (mapSpace P Z) _⦋0⦌)
    (h : (mapSpace.precomp (preimageMap φ E) Z).app (op ⦋0⦌) a =
      (mapSpace.precomp (Sub.preimage φ E).ι Z).app (op ⦋0⦌) b) :
    ∃ g : (mapSpace (Sub.union E (Sub.range φ)).toDiagram Z) _⦋0⦌,
      (mapSpace.precomp (Sub.homOfLE (show E ≤ Sub.union E (Sub.range φ) from
          fun _ _ _ h ↦ Or.inl h)) Z).app (op ⦋0⦌) g = a ∧
        (mapSpace.precomp (Sub.lift φ (Sub.union E (Sub.range φ)) fun z ↦ Or.inr ⟨z, rfl⟩)
          Z).app (op ⦋0⦌) g = b :=
  Limits.Types.exists_of_isPullback
    ((Canon.mapSpace.isPullback_precomp (isPushout_union φ E) Z).map
      ((evaluation _ _).obj (op ⦋0⦌))) a b h

end FusionFieldTheory
