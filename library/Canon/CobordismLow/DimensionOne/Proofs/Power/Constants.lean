import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance

/-!
# Weak equivalences of unions of components

A map which is a weak equivalence onto some components after composition with a weak equivalence
restricts to weak equivalences between smaller unions of components.

## Main results

* `CobordismLow.DimensionOne.exists_componentsSubcomplex_isWeakEquivalence`: weak equivalences of
  components from one after composition with a weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace CobordismLow.DimensionOne

open Canon

universe u

/-- The inclusion of some components in more components is a fibration. -/
theorem fibration_of_comp_componentsSubcomplex_ι {Y : SSet.{u}} {T Q : Set (SSet.π₀ Y)}
    (j : (componentsSubcomplex Y T : SSet) ⟶ (componentsSubcomplex Y Q : SSet))
    (hj : j ≫ (componentsSubcomplex Y Q).ι = (componentsSubcomplex Y T).ι) : Fibration j := by
  have h := fibration_componentsSubcomplex_ι Y T
  rw [SSet.modelCategoryQuillen.fibration_iff] at h ⊢
  intro A B i hi
  have := h i hi
  refine ⟨fun {f g} sq => ?_⟩
  have sq' : CommSq f i (componentsSubcomplex Y T).ι (g ≫ (componentsSubcomplex Y Q).ι) :=
    ⟨by rw [← hj, reassoc_of% sq.w]⟩
  exact CommSq.HasLift.mk' ⟨sq'.lift, sq'.fac_left,
    (cancel_mono (componentsSubcomplex Y Q).ι).1 (by rw [Category.assoc, hj, sq'.fac_right])⟩

/-- If a map is a weak equivalence onto some components after composition with a weak
equivalence, it restricts to a weak equivalence over smaller sets of components. -/
theorem exists_componentsSubcomplex_isWeakEquivalence {X Y Z : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] (α : X ⟶ Y) {κ : Y ⟶ Z} (hκ : IsWeakEquivalence κ)
    {S : Set (SSet.π₀ X)} {T : Set (SSet.π₀ Y)} {P : Set (SSet.π₀ Z)}
    (d : X ⟶ (componentsSubcomplex Z P : SSet))
    (hd : d ≫ (componentsSubcomplex Z P).ι = α ≫ κ) (hd' : IsWeakEquivalence d)
    (hT : ∀ y, SSet.π₀.mk y ∈ T → SSet.π₀.mk (κ.app (op ⦋0⦌) y) ∈ P)
    (hS : ∀ x, SSet.π₀.mk x ∈ S ↔ SSet.π₀.mk (α.app (op ⦋0⦌) x) ∈ T) :
    ∃ ψ : (componentsSubcomplex X S : SSet) ⟶ (componentsSubcomplex Y T : SSet),
      ψ ≫ (componentsSubcomplex Y T).ι = (componentsSubcomplex X S).ι ≫ α ∧
        IsWeakEquivalence ψ := by
  let Q : Set (SSet.π₀ Y) := {c | SSet.mapπ₀ κ c ∈ P}
  let κ' : (componentsSubcomplex Y Q : SSet) ⟶ (componentsSubcomplex Z P : SSet) :=
    componentsLift P ((componentsSubcomplex Y Q).ι ≫ κ) fun y => by
      have h := π₀_mk_mem_of_componentsSubcomplex Q y
      rwa [Set.mem_ofPred_eq, SSet.mapπ₀_mk] at h
  have hκ' : IsWeakEquivalence κ' :=
    isWeakEquivalence_componentsLift hκ (fun _ => Iff.rfl) (componentsLift_ι _ _ _)
  let α' : X ⟶ (componentsSubcomplex Y Q : SSet) := componentsLift Q α fun x => by
    have h := π₀_mk_mem_of_componentsSubcomplex P (d.app _ x)
    rwa [← NatTrans.comp_app_apply, hd, NatTrans.comp_app_apply, ← SSet.mapπ₀_mk] at h
  have hα' : IsWeakEquivalence α' := by
    refine (IsWeakEquivalence.comp_iff_left hκ').1 ?_
    have : α' ≫ κ' = d := (cancel_mono (componentsSubcomplex Z P).ι).1
      ((Category.assoc _ _ _).trans hd.symm)
    rwa [this]
  let j : (componentsSubcomplex Y T : SSet) ⟶ (componentsSubcomplex Y Q : SSet) :=
    componentsLift Q (componentsSubcomplex Y T).ι fun y => by
      have h := hT _ (π₀_mk_mem_of_componentsSubcomplex T y)
      rwa [← SSet.mapπ₀_mk] at h
  have : Fibration j := fibration_of_comp_componentsSubcomplex_ι j (componentsLift_ι _ _ _)
  have : Fibration (componentsSubcomplex Y Q).ι := fibration_componentsSubcomplex_ι Y Q
  have : SSet.KanComplex (componentsSubcomplex Y Q : SSet) :=
    isFibrant_of_fibration (componentsSubcomplex Y Q).ι
  let ψ : (componentsSubcomplex X S : SSet) ⟶ (componentsSubcomplex Y T : SSet) :=
    componentsLift T ((componentsSubcomplex X S).ι ≫ α) fun x =>
      (hS _).1 (π₀_mk_mem_of_componentsSubcomplex S x)
  refine ⟨ψ, componentsLift_ι _ _ _, IsWeakEquivalence.of_isPullback hα' (p := j)
    (c := (componentsSubcomplex X S).ι) ?_⟩
  refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · rfl
  · rintro s t ⟨-, h⟩
    exact Subtype.ext h
  · intro y x h
    have h' : y.1 = α.app l x := congrArg Subtype.val h
    have hx : x ∈ (componentsSubcomplex X S).obj l := fun i ↦ by
      refine (hS _).2 ?_
      rw [NatTrans.naturality_apply, ← h']
      exact y.2 i
    exact ⟨⟨x, hx⟩, Subtype.ext h'.symm, rfl⟩

end CobordismLow.DimensionOne
