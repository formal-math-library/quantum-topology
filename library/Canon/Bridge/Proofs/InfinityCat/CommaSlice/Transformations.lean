/-
Diagrams of partial sections related by natural transformations.
-/
import Canon.Bridge.Proofs.InfinityCat.CommaSlice.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorHomotopy

/-!
# Diagrams of partial sections and natural transformations

Pushing the diagram of a partial section along an arrow changes the arrows to the object.  Two
diagrams whose functors are related by a natural transformation compatible with the arrows to the
object, and inverted by the section at every object, are equivalent.

## Main results

* `Canon.RelativeExtension.partialDiagram_comp`
* `Canon.RelativeExtension.areEquivalentMaps_partialDiagram_of_natTrans`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace Canon.RelativeExtension

variable {I : Type} [SmallCategory I] {D : Type u} [Category.{0} D] (χ : D ⥤ I) {F : I ⥤ SSet.{u}}
  {J : Type} [SmallCategory J] {P : (nerve D : SSet.{u}) _⦋0⦌ → Prop}
  (Φ : PartialSection (nerveProj χ) F fun {m} σ ↦
    σ ∈ ((nerve D : SSet.{u}).fullSubcomplex_o P).obj m)

/-- The diagram of a partial section pushed along an arrow. -/
theorem partialDiagram_comp (G : J ⥤ D) {c c' : I} (β : G ⋙ χ ⟶ (Functor.const J).obj c)
    (hG : ∀ j, P (ComposableArrows.mk₀ (G.obj j))) (g : c ⟶ c') :
    partialDiagram χ Φ G β hG ≫ F.map g =
      partialDiagram χ Φ G (β ≫ (Functor.const J).map g) hG := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  have h : under ((overOfFunctor χ G β).app m x) ∈
      ((nerve D : SSet.{u}).fullSubcomplex_o P).obj m := fun i ↦ by
    refine (congrArg P ?_).mp (hG (x.down.obj i))
    exact ComposableArrows.ext₀ rfl
  exact (Φ.val_push g _ h).symm.trans (Φ.val_congr (overMap_mk g _ _) h _)

/-- An arrow between objects with the property is an edge of the part. -/
theorem mk₁_mem_part {a b : D} (f : a ⟶ b) (ha : P (ComposableArrows.mk₀ a))
    (hb : P (ComposableArrows.mk₀ b)) :
    (ComposableArrows.mk₁ f : (nerve D : SSet.{u}) _⦋1⦌) ∈
      ((nerve D : SSet.{u}).fullSubcomplex_o P).obj (op ⦋1⦌) := fun i ↦ by
  match i with
  | 0 => exact (congrArg P (ComposableArrows.ext₀ rfl)).mp ha
  | 1 => exact (congrArg P (ComposableArrows.ext₀ rfl)).mp hb

/-- The value of the diagram of a partial section at an arrow. -/
theorem partialDiagram_app_mk₁ (G : J ⥤ D) {c : I} (β : G ⋙ χ ⟶ (Functor.const J).obj c)
    (hG : ∀ j, P (ComposableArrows.mk₀ (G.obj j))) {i j : J} (f : i ⟶ j) :
    (partialDiagram χ Φ G β hG).app (op ⦋1⦌) ⟨ComposableArrows.mk₁ f⟩ =
      Φ.val c (mk (nerveProj χ) (m := op ⦋1⦌) (ComposableArrows.mk₁ (G.map f)) (β.app j))
        (mk₁_mem_part (G.map f) (hG i) (hG j)) := by
  have key : ∀ σ, σ = ComposableArrows.mk₁ (G.map f) → ∀ (φ : χ.obj (σ.obj (Fin.last _)) ⟶ c),
      HEq φ (β.app j) → mk (nerveProj χ) (m := op ⦋1⦌) σ φ =
        mk (nerveProj χ) (m := op ⦋1⦌) (ComposableArrows.mk₁ (G.map f)) (β.app j) := by
    rintro _ rfl φ hφ
    rw [eq_of_heq hφ]
  exact Φ.val_congr (key (ComposableArrows.mk₁ f ⋙ G) (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm) _ HEq.rfl) _ _

/-- The arrows of a prism to an object, given at both ends. -/
def prismLeg {G G' : J ⥤ D} (η : G ⟶ G') {c : I} (β : G ⋙ χ ⟶ (Functor.const J).obj c)
    (β' : G' ⋙ χ ⟶ (Functor.const J).obj c) (hβ : ∀ j, χ.map (η.app j) ≫ β'.app j = β.app j) :
    Functor.uncurry.obj (ComposableArrows.mk₁ η) ⋙ χ ⟶
      (Functor.const (Fin 2 × J)).obj c where
  app
    | (0, j) => β.app j
    | (1, j) => β'.app j
  naturality := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨h, f⟩
    match i, i' with
    | 0, 0 =>
      show χ.map (𝟙 _ ≫ G.map f) ≫ β.app j' = β.app j ≫ 𝟙 c
      rw [Category.id_comp]
      exact β.naturality f
    | 0, 1 =>
      show χ.map (η.app j ≫ G'.map f) ≫ β'.app j' = β.app j ≫ 𝟙 c
      have e : χ.map (G'.map f) ≫ β'.app j' = β'.app j :=
        (β'.naturality f).trans (Category.comp_id _)
      rw [Functor.map_comp, Category.assoc, e, hβ]
      exact (Category.comp_id _).symm
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 =>
      show χ.map (𝟙 _ ≫ G'.map f) ≫ β'.app j' = β'.app j ≫ 𝟙 c
      rw [Category.id_comp]
      exact β'.naturality f

/-- Diagrams related by a natural transformation which the section inverts are equivalent. -/
theorem areEquivalentMaps_partialDiagram_of_natTrans {G G' : J ⥤ D} (η : G ⟶ G') {c : I}
    (β : G ⋙ χ ⟶ (Functor.const J).obj c) (β' : G' ⋙ χ ⟶ (Functor.const J).obj c)
    (hβ : ∀ j, χ.map (η.app j) ≫ β'.app j = β.app j)
    (hG : ∀ j, P (ComposableArrows.mk₀ (G.obj j))) (hG' : ∀ j, P (ComposableArrows.mk₀ (G'.obj j)))
    (hinv : ∀ j, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
      (mk (nerveProj χ) (m := op ⦋1⦌) (ComposableArrows.mk₁ (η.app j)) (β'.app j))
      (mk₁_mem_part (η.app j) (hG j) (hG' j))))) :
    SSet.AreEquivalentMaps (partialDiagram χ Φ G β hG) (partialDiagram χ Φ G' β' hG') := by
  let E := Functor.uncurry.obj (ComposableArrows.mk₁ η)
  let k := Canon.nerveCylinder.{u} J ≫ partialDiagram χ Φ E (prismLeg χ η β β' hβ) (fun ⟨i, j⟩ ↦
    match i with
    | 0 => hG j
    | 1 => hG' j)
  have key : ∀ {m : SimplexCategoryᵒᵖ} (σ σ' : ComposableArrows D m.unop.len), σ = σ' →
      ∀ (φ : χ.obj (σ.obj (Fin.last _)) ⟶ c) (φ' : χ.obj (σ'.obj (Fin.last _)) ⟶ c),
      HEq φ φ' → mk (nerveProj χ) (m := m) σ φ = mk (nerveProj χ) (m := m) σ' φ' := by
    rintro m σ _ rfl φ φ' hφ
    rw [eq_of_heq hφ]
  have hid : ∀ (H : J ⥤ D) {m : ℕ} (x : ComposableArrows J m) {i i' : Fin (m + 1)} (f : i ⟶ i'),
      𝟙 (H.obj (x.obj i)) ≫ H.map (x.map f) = H.map (x.map f) := fun _ _ _ _ _ _ ↦
    Category.id_comp _
  have h₀ : SSet.ι₀ ≫ k = partialDiagram χ Φ G β hG := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine Φ.val_congr ?_ _ _
    refine key _ _ ?_ _ _ ?_
    · exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i i' f ↦ heq_of_eq (hid G x.down f)
    · exact HEq.rfl
  have h₁ : SSet.ι₁ ≫ k = partialDiagram χ Φ G' β' hG' := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine Φ.val_congr ?_ _ _
    refine key _ _ ?_ _ _ ?_
    · exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i i' f ↦ heq_of_eq (hid G' x.down f)
    · exact HEq.rfl
  refine SSet.AreEquivalentMaps.of_homotopy (SSet.Homotopy.ofCylinder k h₀ h₁) fun y ↦ ?_
  obtain ⟨j, rfl⟩ : ∃ j : J, y = ⟨ComposableArrows.mk₀ j⟩ :=
    ⟨y.down.obj 0, ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ (hinv j)
  refine Φ.val_congr ?_ _ _
  refine key _ _ ?_ _ _ ?_
  · refine ComposableArrows.ext₁ ?_ ?_ ?_
    · rfl
    · rfl
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    show η.app j = η.app j ≫ G'.map (𝟙 j)
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  · exact HEq.rfl

end Canon.RelativeExtension

end
