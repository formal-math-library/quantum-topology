import Canon.Export.Higher.StringDiagram
import Canon.Lemmas.Export.Higher.StringDiagramExamples
import Canon.Lemmas.Export.Higher.StringDiagramSpace
import Canon.Lemmas.HigherCat.DiscreteWeightedLimit
import Canon.Lemmas.HigherCat.IsoNerve
import Mathlib.AlgebraicTopology.Quasicategory.StrictSegal
import Mathlib.CategoryTheory.Skeletal

/-!
# Tests for string-diagram data and their spaces of strings

* Data that are constant in the first index are double categories: simplicial categories with the
  Segal condition.  Nothing is asked in the first index.
* The grids of commuting squares in a category are data.
* With identities only, the simplices of a simplicial set are the strings of data exactly when it is
  strict Segal, so the nerve of a category gives data and the inner horn does not.  The same holds
  for the morphisms of data with one string of each length.  With one morphism between any two
  strings nothing is asked: composites of strings exist up to isomorphism.
* The space of strings is a Segal space in its second direction and a complete one in its third.
  There the arrows from `x` to `y` are the morphisms of strings from `x` to `y`, and for a groupoid
  the space is constant up to weak equivalence.
* Its components are the isomorphism classes of chains.  For the category `0 ⟶ 1`, put in each of
  the three directions, they are counted.
-/

namespace Export.StringDiagramSanity

open CategoryTheory Simplicial Opposite HigherCat

universe u

/-- The grids of commuting squares in a category are data: a string of length `b` in the column `a`
is a chain of length `b` in the category of chains of length `a`. -/
theorem exists_stringDiagram_squares (D : Type u) [Category.{u} D] :
    ∃ P : StringDiagram.{u}, ∀ a b : ℕ,
      P.diagram.obj (op ⦋a⦌, op ⦋b⦌) = Cat.of (ComposableArrows (ComposableArrows D a) b) := by
  obtain ⟨P, hP⟩ := exists_stringDiagram_grids D
  exact ⟨P, fun _ _ ↦ hP ▸ rfl⟩

/-- Data that are constant in the first index are double categories. -/
theorem exists_stringDiagram_double_iff (C : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) :
    (∃ P : StringDiagram.{u}, P.diagram = CategoryTheory.Prod.snd _ _ ⋙ C) ↔
      ∀ m n, (segalFunctor C m n).IsEquivalence :=
  exists_stringDiagram_snd_iff C

/-- Nothing is asked in the first index. -/
theorem exists_stringDiagram_columns (C : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) :
    ∃ P : StringDiagram.{u}, P.diagram = CategoryTheory.Prod.fst _ _ ⋙ C :=
  exists_stringDiagram_fst C

/-- The simplices of a simplicial set are the strings of data, with identities only, exactly when it
is strict Segal. -/
theorem exists_stringDiagram_simplices_iff (K : SSet.{u}) :
    (∃ P : StringDiagram.{u}, P.diagram = CategoryTheory.Prod.snd _ _ ⋙ K ⋙ typeToCat) ↔
      K.IsStrictSegal :=
  exists_stringDiagram_discrete_iff K

/-- In the inner horn two edges have no composite, so it does not give data. -/
theorem not_exists_stringDiagram_horn : ¬ ∃ P : StringDiagram.{0},
    P.diagram = CategoryTheory.Prod.snd _ _ ⋙ (Λ[2, 1] : SSet.{0}) ⋙ typeToCat := fun h ↦ by
  have := (exists_stringDiagram_simplices_iff _).1 h
  refine SSet.DiscreteBisimplicial.not_surjective_horn_two_one_comp fun σ₀ ↦ ?_
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide) σ₀
  exact ⟨σ, hσ.symm⟩

/-- The elements of a simplicial monoid are the morphisms of data with one string of each length
exactly when it is strict Segal. -/
theorem exists_stringDiagram_elements_iff (M : SimplexCategoryᵒᵖ ⥤ MonCat.{0}) :
    (∃ P : StringDiagram.{0}, P.diagram = CategoryTheory.Prod.snd _ _ ⋙ M ⋙ MonCat.toCat) ↔
      SSet.IsStrictSegal (M ⋙ forget MonCat) :=
  exists_stringDiagram_monoid_iff M

/-- A set gives the double category with one string between any two of its elements and no other
morphisms but identities. -/
theorem exists_stringDiagram_pairs (S : Type u) : ∃ P : StringDiagram.{u},
    P.diagram = CategoryTheory.Prod.snd _ _ ⋙ nerve (Codiscrete S) ⋙ typeToCat :=
  (exists_stringDiagram_simplices_iff _).2 inferInstance

/-- With one morphism between any two strings there is no condition on the strings. -/
theorem exists_stringDiagram_chaotic (K : SSet.{0}) : ∃ P : StringDiagram.{0},
    P.diagram = CategoryTheory.Prod.snd _ _ ⋙ K ⋙ Codiscrete.functorToCat :=
  exists_stringDiagram_codiscrete K

/-- The space of strings is a Segal space in the direction of strings. -/
theorem isSegalSpace_slice_strings (P : StringDiagram.{u}) (k : Fin 3 → SimplexCategory) :
    IsSegalSpace (P.space.slice 1 k) :=
  P.isSegalSpace_slice_one k

/-- The space of strings is a complete Segal space in Rezk's direction. -/
theorem isCompleteSegalSpace_slice_chains (P : StringDiagram.{0}) (k : Fin 3 → SimplexCategory) :
    IsCompleteSegalSpace (P.space.slice 2 k) :=
  P.isCompleteSegalSpace_slice_two k

/-- A chain of morphisms of strings as a vertex of the space of strings. -/
abbrev chainVertex (P : StringDiagram.{u}) (k : Fin 3 → SimplexCategory) {c : ℕ}
    (F : ComposableArrows (P.diagram.obj (op (k 0), op (k 1))) c) :
    ((P.space.slice 2 k).obj (op ⦋c⦌)) _⦋0⦌ :=
  nerveEquiv.symm (Core.mk F)

theorem chainVertex_injective (P : StringDiagram.{u}) (k : Fin 3 → SimplexCategory) {c : ℕ} :
    Function.Injective (chainVertex P k (c := c)) := fun _ _ h ↦
  congrArg Core.of (nerveEquiv.symm.injective h)

/-- The maps in Rezk's direction restrict chains. -/
theorem map_chainVertex (P : StringDiagram.{u}) (k : Fin 3 → SimplexCategory) {b c : ℕ}
    (f : ⦋b⦌ ⟶ ⦋c⦌) (F : ComposableArrows (P.diagram.obj (op (k 0), op (k 1))) c) :
    ((P.space.slice 2 k).map f.op).app (op ⦋0⦌) (chainVertex P k F) =
      chainVertex P k (F.whiskerLeft f.toOrderHom.monotone.functor) :=
  (congrArg (fun g ↦ g.app (op ⦋0⦌) (chainVertex P k F))
    ((P.isoNerveIso k).hom.naturality f.op)).symm.trans (nerveEquiv.injective rfl)

/-- In Rezk's direction a vertex of the first level has `d₁ = x` and `d₀ = y` exactly when it is a
morphism of strings from `x` to `y`, and it is only one. -/
theorem ends_eq_iff (P : StringDiagram.{u}) (k : Fin 3 → SimplexCategory)
    (x y : P.diagram.obj (op (k 0), op (k 1))) (σ : ((P.space.slice 2 k).obj (op ⦋1⦌)) _⦋0⦌) :
    (((P.space.slice 2 k).map (SimplexCategory.δ 1).op).app (op ⦋0⦌) σ =
        chainVertex P k (ComposableArrows.mk₀ x) ∧
      ((P.space.slice 2 k).map (SimplexCategory.δ 0).op).app (op ⦋0⦌) σ =
        chainVertex P k (ComposableArrows.mk₀ y)) ↔
      ∃! f : x ⟶ y, σ = chainVertex P k (ComposableArrows.mk₁ f) := by
  obtain ⟨F, rfl⟩ : ∃ F, σ = chainVertex P k F :=
    ⟨(nerveEquiv σ).of, (nerveEquiv.symm_apply_apply σ).symm⟩
  rw [map_chainVertex, map_chainVertex]
  constructor
  · rintro ⟨h₁, h₀⟩
    obtain ⟨x', y', f, rfl⟩ := ComposableArrows.mk₁_surjective F
    obtain rfl : x' = x := Functor.congr_obj (chainVertex_injective P k h₁) 0
    obtain rfl : y' = y := Functor.congr_obj (chainVertex_injective P k h₀) 0
    exact ⟨f, rfl, fun g hg ↦ Arrow.mk_injective _ _ (congrArg
      (fun G : ComposableArrows _ 1 ↦ Arrow.mk G.hom) (chainVertex_injective P k hg)).symm⟩
  · rintro ⟨f, hf, -⟩
    rw [chainVertex_injective P k hf]
    exact ⟨congrArg _ (ComposableArrows.ext₀ rfl), congrArg _ (ComposableArrows.ext₀ rfl)⟩

/-- When the strings form a groupoid the space of strings is constant in Rezk's direction, up to
weak equivalence. -/
theorem isWeakEquivalence_slice_chains (P : StringDiagram.{u}) (k : Fin 3 → SimplexCategory)
    [IsGroupoid (P.diagram.obj (op (k 0), op (k 1)))] {b c : SimplexCategory} (f : b ⟶ c) :
    IsWeakEquivalence ((P.space.slice 2 k).map f.op) :=
  (congrArg (fun g ↦ IsWeakEquivalence g) ((Category.id_comp _).symm.trans
    (((P.isoNerveIso k).hom.naturality f.op).symm.trans (Category.comp_id _)))).mpr
      (isWeakEquivalence_isoNerve_map _ f)

/-- The components at `([a], [b], [c])` are the isomorphism classes of chains of length `c` of
strings of length `b` in the column `a`. -/
theorem nonempty_π₀_space_equiv (P : StringDiagram.{0}) (k : Fin 3 → SimplexCategory) :
    Nonempty (SSet.π₀ (P.space.obj (op k)) ≃ Quotient (isIsomorphicSetoid
      (ComposableArrows (P.diagram.obj (op (k 0), op (k 1))) (k 2).len))) :=
  ⟨P.π₀SpaceEquiv k⟩

/-- The space of strings of data whose category of strings is, at `([a], [b])`, a partially ordered
set has a component for each chain. -/
theorem card_π₀_space (P : StringDiagram.{0}) (k : Fin 3 → SimplexCategory) {D : Type}
    [SmallCategory D] [Quiver.IsThin D] (hD : Skeletal D)
    (hP : P.diagram.obj (op (k 0), op (k 1)) = Cat.of D) :
    Nat.card (SSet.π₀ (P.space.obj (op k))) = Nat.card (ComposableArrows D (k 2).len) := by
  refine (Nat.card_congr (P.π₀SpaceEquiv k)).trans ?_
  rw [hP]
  exact (Nat.card_congr (Equiv.ofBijective (Quotient.mk (isIsomorphicSetoid _))
    ⟨fun F G h ↦ functor_skeletal hD (Quotient.exact h), Quotient.mk_surjective⟩)).symm

/-- In the category `0 ⟶ 1` there are `c + 2` chains of length `c`. -/
theorem card_composableArrows_fin_two (c : ℕ) : Nat.card (ComposableArrows (Fin 2) c) = c + 2 :=
  (Nat.card_congr ((SimplexCategory.toMk₁Equiv (n := c)).trans
    (SimplexCategory.homEquivOrderHom.trans OrderHom.equivFunctor))).symm.trans (Nat.card_fin _)

/-- When the category of strings is `0 ⟶ 1`, whose arrow has no inverse, there are `c + 2`
components at `([a], [b], [c])`. -/
theorem card_π₀_space_third : ∃ P : StringDiagram.{0},
    P.diagram = (Functor.const _).obj (Cat.of (Fin 2)) ∧
      ∀ k, Nat.card (SSet.π₀ (P.space.obj (op k))) = (k 2).len + 2 := by
  obtain ⟨P, hP⟩ := exists_stringDiagram_fst ((Functor.const _).obj (Cat.of (Fin 2)))
  exact ⟨P, hP, fun k ↦ (card_π₀_space P k (D := Fin 2)
    (fun _ _ ⟨e⟩ ↦ le_antisymm (leOfHom e.hom) (leOfHom e.inv)) (hP ▸ rfl)).trans
      (card_composableArrows_fin_two _)⟩

/-- A chain of identities is an element of the set of objects. -/
theorem card_composableArrows_discrete (X : Type) (c : ℕ) :
    Nat.card (ComposableArrows (Discrete X) c) = Nat.card X :=
  Nat.card_congr
    { toFun F := (F.obj 0).as
      invFun x := (Functor.const _).obj ⟨x⟩
      left_inv F := CategoryTheory.Functor.ext (fun i ↦ Discrete.ext (Discrete.eq_of_hom
        (F.map (homOfLE (Fin.zero_le i))))) fun _ _ _ ↦ Subsingleton.elim _ _
      right_inv _ := rfl }

/-- When the strings of length `b` are the chains of length `b` in `0 ⟶ 1`, with identities only,
there are `b + 2` components at `([a], [b], [c])`. -/
theorem card_π₀_space_second : ∃ P : StringDiagram.{0},
    P.diagram = CategoryTheory.Prod.snd _ _ ⋙ nerve (Fin 2) ⋙ typeToCat ∧
      ∀ k, Nat.card (SSet.π₀ (P.space.obj (op k))) = (k 1).len + 2 := by
  obtain ⟨P, hP⟩ := (exists_stringDiagram_discrete_iff (nerve (Fin 2))).2 inferInstance
  exact ⟨P, hP, fun k ↦ (card_π₀_space P k (D := Discrete (ComposableArrows (Fin 2) (k 1).len))
    (fun _ _ ⟨e⟩ ↦ Discrete.ext (Discrete.eq_of_hom e.hom)) (hP ▸ rfl)).trans
      ((card_composableArrows_discrete _ _).trans (card_composableArrows_fin_two _))⟩

/-- When the strings in the column `a` are the chains of length `a` in `0 ⟶ 1`, with identities
only, there are `a + 2` components at `([a], [b], [c])`. -/
theorem card_π₀_space_first : ∃ P : StringDiagram.{0},
    P.diagram = CategoryTheory.Prod.fst _ _ ⋙ nerve (Fin 2) ⋙ typeToCat ∧
      ∀ k, Nat.card (SSet.π₀ (P.space.obj (op k))) = (k 0).len + 2 := by
  obtain ⟨P, hP⟩ := exists_stringDiagram_fst (nerve (Fin 2) ⋙ typeToCat)
  exact ⟨P, hP, fun k ↦ (card_π₀_space P k (D := Discrete (ComposableArrows (Fin 2) (k 0).len))
    (fun _ _ ⟨e⟩ ↦ Discrete.ext (Discrete.eq_of_hom e.hom)) (hP ▸ rfl)).trans
      ((card_composableArrows_discrete _ _).trans (card_composableArrows_fin_two _))⟩

end Export.StringDiagramSanity
