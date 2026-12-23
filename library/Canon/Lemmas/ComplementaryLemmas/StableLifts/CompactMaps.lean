import Canon.Lemmas.ComplementaryLemmas.StableLifts.ColimitValues
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.FurtherTheory.InfinityCat.CompactGenerator
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure

/-!
# Maps from compact objects to colimits of functors

Let a colimit of functors between derived categories be formed in stable ∞-categories. If the
diagram is filtered and countable and a compact object has countably many maps to the values of the
functors, then it has countably many maps to the value of the colimit. The maps to the value of one
functor embed in these if the functor embeds in a functor under the diagram.
-/

open CategoryTheory SSet Simplicial Limits InfinityCat Triangulated CompactThick

universe w u v u₁ v₁ u₂ v₂

noncomputable section

namespace ComplementaryLemmas.StableLift

variable {I : Type u} [Category.{v} I] {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
  [Category.{v₂} B] {G : I ⥤ A ⥤ B} (L : StableLift.{w} G)

/-- An object that is compact in the homotopy category is compact. -/
theorem exists_isCardinalCompact_iso [Preadditive B] {K : B} (hK : factorsFiniteSums.{0} B K) :
    ∃ k : L.target _⦋0⦌, SSet.IsCardinalCompact.{0} Cardinal.aleph0 k ∧
      Nonempty (L.targetEquiv.functor.obj (hoObj k) ≅ K) := by
  have hst := L.isStable_target
  have := hst.quasicategory
  let _ : HasShift (hoFunctor.obj L.target) ℤ := suspensionHasShift hst
  let _ : Preadditive (hoFunctor.obj L.target) := hoPreadditive hst
  have := hasZeroObject_hoFunctor hst.exists_zero
  have (n : ℤ) : (shiftFunctor (hoFunctor.obj L.target) n).Additive :=
    additive_shiftFunctor_hoFunctor hst n
  let _ : Pretriangulated (hoFunctor.obj L.target) :=
    cofiberPretriangulated hst (suspensionShiftIso hst)
  have : HasCoproducts.{0} (hoFunctor.obj L.target) :=
    DiscreteDiagram.hasCoproducts (C := L.target) L.hasSmallColimits
  have : HasCoproducts.{0} B := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence L.targetEquiv.inverse
  have : L.targetEquiv.symm.inverse.Additive :=
    Functor.additive_of_preserves_binary_products L.targetEquiv.functor
  exact ⟨(L.targetEquiv.inverse.obj K).as.as,
    FurtherTheory.isCardinalCompact_of_factorsFiniteSums hst L.hasSmallColimits
      (factorsFiniteSums_obj L.targetEquiv.symm.toAdjunction hK), ⟨L.targetEquiv.counitIso.app K⟩⟩

variable {J : Type} [SmallCategory J] (H : J ⥤ I)

/-- **A compact object has countably many maps to the value of a countable filtered colimit** if it
has countably many to the values of the functors. -/
theorem countable_hom_colimit [Preadditive B] [IsFiltered J] [Countable J] {K : B}
    (hK : factorsFiniteSums.{0} B K) {X : A} (h : ∀ j, Countable (K ⟶ (G.obj (H.obj j)).obj X)) :
    Countable (K ⟶ (L.colimit H).obj X) := by
  obtain ⟨l, -, hl⟩ := L.exists_legs H X
  obtain ⟨k, hk, ⟨e⟩⟩ := L.exists_isCardinalCompact_iso hK
  refine Function.Surjective.countable
    (f := fun p : Σ j, K ⟶ (G.obj (H.obj j)).obj X => p.2 ≫ l p.1) fun f => ?_
  obtain ⟨j, g, hg⟩ := hl inferInstance k hk (e.hom ≫ f)
  exact ⟨⟨j, e.inv ≫ g⟩, by
    change (e.inv ≫ g) ≫ l j = f
    rw [Category.assoc, hg, e.inv_hom_id_assoc]⟩

/-- The maps to the value of a functor of the diagram embed in the maps to the value of the colimit,
if this functor embeds in a functor under the diagram. -/
theorem exists_injective_hom_colimit {X : A} (c : Cocone H) (j : J)
    [Mono ((G.map (c.ι.app j)).app X)] (K : B) :
    ∃ φ : (K ⟶ (G.obj (H.obj j)).obj X) → (K ⟶ (L.colimit H).obj X), Function.Injective φ := by
  obtain ⟨l, hl, -⟩ := L.exists_legs H X
  obtain ⟨d, hd⟩ := hl c
  refine ⟨fun g => g ≫ l j, fun g g' h => ?_⟩
  rw [← cancel_mono ((G.map (c.ι.app j)).app X), ← hd, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ d) h

end ComplementaryLemmas.StableLift
