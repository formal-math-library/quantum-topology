/-
Maps onto full parts on cores of maps.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalParts

/-!
# Maps onto full parts and cores of maps

A monomorphism whose image contains every simplex with all vertices in the image is a homotopy
monomorphism of cores of maps out of any simplicial set.  A map out of a simplicial set lies, up
to equivalence, in the image as soon as all its values at vertices do.

## Main results

* `HigherCat.Bridge.isHomotopyPullback_diag_core_of_full`
* `HigherCat.Bridge.exists_π₀_eq_core_of_full`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open MonoidalClosed (curry uncurry)
open CartesianMonoidalCategory (fst snd lift)

namespace HigherCat.Bridge

variable {A X : SSet.{u}} [SSet.Quasicategory X]

/-- The image contains every simplex all of whose vertices it contains. -/
abbrev IsFullImage (i : A ⟶ X) : Prop :=
  ∀ {d : SimplexCategoryᵒᵖ} (σ : X.obj d), (∀ v : Fin (d.unop.len + 1),
    ∃ a : A _⦋0⦌, i.app _ a = X.map (SimplexCategory.const ⦋0⦌ d.unop v).op σ) →
      ∃ τ : A.obj d, i.app d τ = σ

omit [SSet.Quasicategory X] in
/-- A monomorphism onto a full part is isomorphic to its inclusion. -/
theorem exists_iso_fullSubcomplex_of_full (i : A ⟶ X) [Mono i] (hi : IsFullImage i) :
    ∃ j : A ⟶ (X.fullSubcomplex_o fun x => ∃ a, i.app _ a = x : SSet.{u}),
      IsIso j ∧ j ≫ (X.fullSubcomplex_o fun x => ∃ a, i.app _ a = x).ι = i := by
  let T := X.fullSubcomplex_o fun x => ∃ a, i.app _ a = x
  let j : A ⟶ (T : SSet.{u}) := SSet.Subcomplex.lift i (by
    rintro d _ ⟨τ, rfl⟩ v
    exact ⟨_, NatTrans.naturality_apply i _ τ⟩)
  have : ∀ d, IsIso (j.app d) := fun d => by
    refine (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun σ => ?_⟩
    · exact (mono_iff_injective (i.app d)).1 inferInstance (congrArg Subtype.val h)
    · obtain ⟨τ, hτ⟩ := hi σ.1 σ.2
      exact ⟨τ, Subtype.ext hτ⟩
  exact ⟨j, NatIso.isIso_of_isIso_app j, SSet.Subcomplex.lift_ι _ _⟩

/-- A monomorphism onto a full part is a homotopy monomorphism of cores of maps. -/
theorem isHomotopyPullback_diag_core_of_full [SSet.Quasicategory A] (i : A ⟶ X) [Mono i]
    (hi : IsFullImage i) (K : SSet.{u}) :
    IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom K).map i))
      (SSet.coreMap ((ihom K).map i)) := by
  obtain ⟨j, hj, e⟩ := exists_iso_fullSubcomplex_of_full i hi
  have : IsIso (SSet.coreMap ((ihom K).map j)) :=
    ⟨SSet.coreMap ((ihom K).map (inv j)), by
      rw [← SSet.coreMap_comp, ← (ihom K).map_comp, IsIso.hom_inv_id j,
        CategoryTheory.Functor.map_id,
        SSet.coreMap_id], by
      rw [← SSet.coreMap_comp, ← (ihom K).map_comp, IsIso.inv_hom_id j,
        CategoryTheory.Functor.map_id,
        SSet.coreMap_id]⟩
  refine (isHomotopyPullback_diag_iff_of_isWeakEquivalence
    (isWeakEquivalence_of_isIso (SSet.coreMap ((ihom K).map j))) (isWeakEquivalence_id _)
    ?_).2 (isHomotopyPullback_diag_core_fullSubcomplex_ι _ K)
  rw [Category.comp_id, ← SSet.coreMap_comp, ← (ihom K).map_comp, e]

/-- A map is, in the core, one into the image of a monomorphism onto a full part if all its values
are equivalent to images of vertices. -/
theorem exists_π₀_eq_core_of_full [SSet.Quasicategory A] (i : A ⟶ X) [Mono i] (hi : IsFullImage i)
    {K : SSet.{u}} (z : (SSet.core ((ihom K).obj X) : SSet.{u}) _⦋0⦌)
    (hz : ∀ v : K _⦋0⦌, ∃ a : A _⦋0⦌, coreClass (i.app _ a) = coreClass ((evalAt v X).app _ z.1)) :
    ∃ z' : (SSet.core ((ihom K).obj A) : SSet.{u}) _⦋0⦌,
      SSet.π₀.mk ((SSet.coreMap ((ihom K).map i)).app _ z') = SSet.π₀.mk z := by
  obtain ⟨j, hj, e⟩ := exists_iso_fullSubcomplex_of_full i hi
  obtain ⟨c, hc⟩ := exists_fullPart_chain (fun x => ∃ a, i.app _ a = x) z fun v =>
    let ⟨a, ha⟩ := hz v
    ⟨_, ⟨a, rfl⟩, ha⟩
  refine ⟨(SSet.coreMap ((ihom K).map (inv j))).app _ c, Eq.trans ?_ hc⟩
  refine congrArg SSet.π₀.mk (Eq.trans
    (ConcreteCategory.comp_apply ((SSet.coreMap ((ihom K).map (inv j))).app _)
      ((SSet.coreMap ((ihom K).map i)).app _) c).symm ?_)
  exact congrArg (fun φ => φ.app (op ⦋0⦌) c) (show SSet.coreMap ((ihom K).map (inv j)) ≫
    SSet.coreMap ((ihom K).map i) = SSet.coreMap ((ihom K).map _) by
      rw [← SSet.coreMap_comp, ← (ihom K).map_comp, (IsIso.inv_comp_eq j).2 e.symm])

end HigherCat.Bridge
