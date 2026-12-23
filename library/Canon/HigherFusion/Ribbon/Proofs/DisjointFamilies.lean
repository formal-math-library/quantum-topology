import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.TangleGeneral.Labels.Proofs.DisjointPieces
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Data.Fintype.Option

/-!
# Finitely many disjoint pieces give a product

An excisive presheaf whose value at the empty set is contractible takes a finite family of
disjoint open sets to the product of its values on them.

## Main results

* `HigherFusion.isWeakEquivalence_pi_lift_of_disjoint`
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open TopologicalSpace HigherCat
open TangleGeneral.Labels (IsExcisive)

noncomputable section

namespace HigherFusion

variable {X : Type} [TopologicalSpace X] {F : (Opens X)ᵒᵖ ⥤ SSet.{0}}

/-- **A finite family of disjoint open sets gives a product** when the value at the empty set is
contractible. -/
theorem isWeakEquivalence_pi_lift_of_disjoint (hF : IsExcisive F)
    (hbot : IsWeakEquivalence (toUnit (F.obj (op ⊥)))) {ι : Type} [Finite ι] (W : ι → Opens X)
    (hW : Pairwise fun i j ↦ W i ⊓ W j = ⊥) {U : Opens X} (hle : ∀ i, W i ≤ U)
    (hU : U ≤ ⨆ i, W i) :
    IsWeakEquivalence (Pi.lift fun i ↦ F.map (homOfLE (hle i)).op) := by
  revert W U
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro W hW U hle hU
    have h := ih (fun a ↦ W (e a)) (fun a b hab ↦ hW (e.injective.ne hab)) (fun a ↦ hle (e a))
      (hU.trans (e.iSup_comp (g := W)).ge)
    let g : (∏ᶜ fun a ↦ F.obj (op (W (e a)))) ⟶ ∏ᶜ fun i ↦ F.obj (op (W i)) :=
      (Pi.reindex e fun i ↦ F.obj (op (W i))).hom
    refine (congrArg IsWeakEquivalence ?_).mp (h.comp (isWeakEquivalence_of_isIso g))
    refine (cancel_mono (Pi.reindex e fun i ↦ F.obj (op (W i))).inv).1 ?_
    refine Limits.Pi.hom_ext _ _ fun a ↦ ?_
    simp only [g, Category.assoc, Iso.hom_inv_id, Category.comp_id, Pi.reindex_inv_π, Pi.lift_π]
    exact Pi.lift_π (f := fun a ↦ F.obj (op (W (e a)))) _ a
  | h_empty =>
    intro W _ U hle hU
    obtain rfl : U = ⊥ := eq_bot_iff.2 (hU.trans (iSup_le fun i ↦ i.elim))
    let T := ∏ᶜ fun i ↦ F.obj (op (W i))
    have : IsIso (toUnit T) :=
      ⟨Pi.lift fun i ↦ i.elim, Limits.Pi.hom_ext _ _ fun i ↦ i.elim, toUnit_unique _ _⟩
    refine (isWeakEquivalence_of_isIso (toUnit T)).of_comp_right ?_
    rwa [toUnit_unique (_ ≫ toUnit T) (toUnit _)]
  | @h_option α _ ih =>
    intro W hW U hle hU
    let R : Opens X := ⨆ a, W (some a)
    have hUeq : U = W none ⊔ R :=
      le_antisymm (hU.trans_eq (iSup_option W)) (sup_le (hle none) (iSup_le fun a ↦ hle _))
    subst hUeq
    have hR : ∀ a, W (some a) ≤ R := le_iSup fun a ↦ W (some a)
    have hd : W none ⊓ R = ⊥ := by
      rw [inf_iSup_eq]
      exact iSup_eq_bot.2 fun a ↦ hW (Option.some_ne_none a).symm
    have h := ih (fun a ↦ W (some a)) (fun a b hab ↦ hW ((Option.some_injective α).ne hab)) hR
        le_rfl
    have := fun i ↦ hF.kanComplex (W i)
    have := hF.kanComplex R
    have := kanComplex_pi fun a ↦ F.obj (op (W (some a)))
    let L := fun i ↦ F.obj (op (W i))
    let e : F.obj (op (W none)) ⊗ (∏ᶜ fun a ↦ L (some a)) ⟶ ∏ᶜ L :=
      Pi.lift fun | none => fst _ _ | some a => snd _ _ ≫ Pi.π _ a
    have : IsIso e := by
      refine ⟨lift (Pi.π L none) (Pi.lift fun a ↦ Pi.π L (some a)),
        CartesianMonoidalCategory.hom_ext _ _ ?_ (Limits.Pi.hom_ext _ _ fun a ↦ ?_),
        Limits.Pi.hom_ext _ _ fun i ↦ ?_⟩
      · simp [e, L]
      · simp [e, L]
      · cases i <;> simp [e, L]
    refine (congrArg IsWeakEquivalence ?_).mp
      ((((Bridge.isWeakEquivalence_iff _).1 (hF.isWeakEquivalence_lift_of_disjoint hd hbot)).comp
        (isWeakEquivalence_tensorHom_of_kanComplex (isWeakEquivalence_id _) h)).comp
          (isWeakEquivalence_of_isIso e))
    refine Limits.Pi.hom_ext _ _ fun i ↦ ?_
    cases i with
    | none => simp [e, L]
    | some a => simp [e, L, ← Functor.map_comp, ← op_comp]

end HigherFusion

end
