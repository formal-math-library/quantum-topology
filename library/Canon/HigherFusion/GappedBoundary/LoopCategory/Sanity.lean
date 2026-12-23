/-
Tests for endomorphism categories and categories of double loops.
-/
import Canon.HigherFusion.GappedBoundary.LoopCategory
import Canon.Lemmas.FurtherTheory.FusionLoops.Chains.LoopTransport
import Canon.Lemmas.FurtherTheory.LoopCategory.GridPowers
import Canon.Lemmas.HigherCat.SegalInverse
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.EndExists
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.LoopUnique
import Canon.Lemmas.HigherFusion.GappedBoundary.EndPush
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.BicharacterBraiding
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.InducedIsos
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.MonoidChains
import Canon.Lemmas.Supplements.DoubleLoops.Unique
import Canon.Lemmas.FurtherNotions.CircleModels.GradedLines
import Canon.Lemmas.FurtherNotions.LoopBraiding.Grids

/-!
# Tests for chains of endomorphisms, grids and their comparisons

* Maps of chains compose, keep chains of identities, and send edges to edges; a chain of length
  one is an arrow from the object to itself and the edges of a chain of identities are identities.
* A map of grids is taken cell by cell in both indices, composites of maps of grids are maps of
  composites, identities go to identities and the maps in the two directions commute.
* The unit of a category compared with the endomorphisms of an object is the identity, through an
  isomorphism that the comparison of the tensor product determines, so a category in which all
  parallel morphisms agree is no category of endomorphisms when the identity has two endomorphisms;
  likewise for double loops.
* Chains of length one are the arrows from the object to itself, isomorphisms induce isomorphisms
  of chains, and grids of one cell are the twofold looping.
* Uniqueness: two categories of endomorphisms of one object are equivalent compatibly with the
  comparisons, by an equivalence preserving the products of composable endomorphisms and the unit;
  likewise for double loops in a complete fold Segal space, by a braided functor. In a complete fold
  Segal space every object has a category of endomorphisms, and the other ones are the monoidal
  categories that are monoidally equivalent to it.
* The braiding is that of Eckmann and Hilton and no assumption: it is the exchange of two rows of
  which each has a unit as a cell, and in a complete fold Segal space exactly one braiding fits the
  comparisons as a category of endomorphisms.
* Existence: the double loops at every object of a complete fold Segal space, the comparisons for a
  monoid and those for the double delooping of a bicharacter, described next.
* Invariance: a levelwise weak equivalence of complete fold Segal spaces changes no double loops.
* The grids of `a` by `b` double loops are the families of their cells, the Segal condition of a
  monoid object among monoidal categories, so any four objects form a grid. For every space each
  object of the category is a single cell.
* The comparisons along the object are determined by those of composition along the identity, and
  the two comparisons of the unit agree.
* In a monoid as a category with one object every pair of elements is the pair of edges of exactly
  one chain of two, and its inner face is the product.
* The category with the elements of a monoid `M` as objects and only identities is the category of
  endomorphisms of the object of the category with one object of `M`, the first factor composed
  last; the one of a monoid `N` is another one exactly when `N` is isomorphic to `M`.
* The double delooping of a bicharacter `c` of an abelian group `A` with values in `B` has one
  object and one arrow, and grids are read in configurations, cell by cell. The category of
  endomorphisms of the identity of its object is the braided category with the elements of `A` as
  objects, `B` as the endomorphisms of each and the braiding `c h g` of `g` and `h`, composition
  along the identity being compared through the cocycle of a configuration; with the same
  identifications the bicharacter of the braiding is forced. A change of the comparison is a
  cocycle, by the associator.
* The even and the odd line are the double loops of the delooping of their symmetric monoidal
  category if the braiding of two odd lines has no sign, and are not if it has one.
-/

noncomputable section

universe u v w v' w'

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

namespace HigherFusion.LoopCategoryTests

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

section Chains

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 1)} (y : Y.Obj)

/-- Maps of chains compose. -/
theorem endChainsMap_comp {a b c : SimplexCategory} (φ : b ⟶ a) (ψ : c ⟶ b) :
    endChainsMap y φ ≫ endChainsMap y ψ = endChainsMap y (ψ ≫ φ) :=
  ((endChains Y y).map_comp φ.op ψ.op).symm

/-- The map of chains of an identity is the identity. -/
theorem endChainsMap_id (a : SimplexCategory) :
    endChainsMap y (𝟙 a) = 𝟙 (endChainSpace Y y a) :=
  (endChains Y y).map_id (op a)

/-- On chains of length one the only edge is the comparison with the arrows from `y` to `y`. -/
theorem chainEdge_id : chainEdge y (𝟙 ⦋1⦌) = endChainsOneToHom y := by
  rw [chainEdge, endChainsMap_id, Category.id_comp]

/-- Every edge of every chain of identities is the identity arrow of the object. -/
theorem chainEdge_idChain {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    objMap (chainEdge y f) (idChain Y y a) = Y.idHom y :=
  objMap_chainEdge_idChain y f

/-- The edges of the image of a chain are edges of the chain. -/
theorem endChainsMap_chainEdge {a b : SimplexCategory} (φ : b ⟶ a) (f : ⦋1⦌ ⟶ b) :
    endChainsMap y φ ≫ chainEdge y f = chainEdge y (f ≫ φ) :=
  endChainsMap_comp_chainEdge y φ f

/-- The map induced on chains by the identity is the identity. -/
theorem endChainsPush_id (h : objMap (𝟙 Y) y = y) (a : SimplexCategory) :
    endChainsPush (𝟙 Y) h a = 𝟙 (endChainSpace Y y a) :=
  HigherFusion.endChainsPush_id y h a

end Chains

section Grids

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 3)) (x : X.Obj)

/-- Cells of the image of a grid are cells of the grid, in both directions. -/
theorem gridMap_cell {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) (f : ⦋1⦌ ⟶ a')
    (g : ⦋1⦌ ⟶ b') :
    gridMap X x φ ψ ≫ gridColumn X x f ≫ chainEdge (X.idHom x) g =
      gridColumn X x (f ≫ φ) ≫ chainEdge (X.idHom x) (g ≫ ψ) := by
  rw [← Category.assoc, gridMap_comp_gridColumn, Category.assoc, endChainsMap_comp_chainEdge]

/-- The map of grids along the identity of `x` alone is the map of chains. -/
theorem gridMap_id_left {a b b' : SimplexCategory} (ψ : b' ⟶ b) :
    gridMap X x (𝟙 a) ψ ≫ gridColumn X x (SimplexCategory.const ⦋1⦌ a 0) =
      gridColumn X x (SimplexCategory.const ⦋1⦌ a 0) ≫ endChainsMap (X.idHom x) ψ := by
  rw [gridMap_comp_gridColumn, Category.comp_id]

/-- The map along `x` and the map along the identity of `x` commute: in the other order they give
the map of grids too. -/
theorem gridMap_eq_other_order {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) :
    gridMap X x φ ψ = endChainsMap (idChain X x a) ψ ≫
      endChainsPush (endChainsMap x φ) (objMap_endChainsMap_idChain x φ) b' :=
  (endChainsMap_comp_endChainsPush (endChainsMap x φ) _ ψ).symm

/-- Maps of grids compose. -/
theorem gridMap_comp {a a' a'' b b' b'' : SimplexCategory} (φ : a' ⟶ a) (φ' : a'' ⟶ a')
    (ψ : b' ⟶ b) (ψ' : b'' ⟶ b') :
    gridMap X x φ ψ ≫ gridMap X x φ' ψ' = gridMap X x (φ' ≫ φ) (ψ' ≫ ψ) := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (endChainsPush (endChainsMap x φ) _ b ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ endChainsMap (idChain X x a'') ψ')
      (endChainsMap_comp_endChainsPush (endChainsMap x φ') _ ψ)))).trans ?_
  refine (congrArg (endChainsPush (endChainsMap x φ) _ b ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg₂ (· ≫ ·) ((endChainsPush_comp _ _ _ _ b).trans
    (endChainsPush_congr (endChainsMap_comp x φ φ') _ _ b)) (endChainsMap_comp _ ψ ψ')

/-- The map of grids of the identities is the identity. -/
theorem gridMap_id (a b : SimplexCategory) : gridMap X x (𝟙 a) (𝟙 b) = 𝟙 (gridSpace X x a b) := by
  have e : endChainsPush (endChainsMap x (𝟙 a)) (objMap_endChainsMap_idChain x (𝟙 a)) b =
      𝟙 (gridSpace X x a b) := by
    refine (endChainsPush_congr (endChainsMap_id x a) _ rfl b).trans ?_
    exact endChainsPush_id _ _ b
  exact (congrArg₂ (· ≫ ·) e (endChainsMap_id _ b)).trans (Category.comp_id _)

end Grids

section Comparisons

variable {n : ℕ} {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- The unit of a category of endomorphisms corresponds to the identity. -/
theorem nonempty_realize_idHom_iso_unit (Y : NUpleSimplicialSpace.{u} (n + 2)) (y : Y.Obj)
    (c : EndComparisons Y y B) :
    Nonempty (c.realize.obj (hoCat.mk (Y.idHom y)) ≅ 𝟙_ B) := by
  have e := (c.unitIso.app (hoCat.mk (idChain Y y ⦋0⦌))).symm
  dsimp only [edgeFunctor, Functor.comp_obj, Functor.const_obj_obj] at e
  rw [hoCat.map_obj_mk, objMap_chainEdge_idChain] at e
  exact ⟨e⟩

/-- A category in which all parallel morphisms agree is no category of endomorphisms of an object
whose identity has two endomorphisms. -/
theorem isEmpty_endComparisons [∀ P Q : B, Subsingleton (P ⟶ Q)]
    (Y : NUpleSimplicialSpace.{u} (n + 2)) (y : Y.Obj)
    (h : ∃ η : hoCat.mk (Y.idHom y) ⟶ hoCat.mk (Y.idHom y), η ≠ 𝟙 _) :
    IsEmpty (EndComparisons Y y B) :=
  ⟨fun c => by
    have := c.isEquivalence
    obtain ⟨η, hη⟩ := h
    exact hη (c.realize.map_injective (Subsingleton.elim _ _))⟩

/-- A category in which all parallel morphisms agree is no category of double loops at an object
whose identity of identity has two endomorphisms. -/
theorem isEmpty_loopComparisons [BraidedCategory B] [∀ P Q : B, Subsingleton (P ⟶ Q)]
    (X : NUpleSimplicialSpace.{u} (n + 3)) (x : X.Obj)
    (h : ∃ η : hoCat.mk ((X.homSpace x x).idHom (X.idHom x)) ⟶
      hoCat.mk ((X.homSpace x x).idHom (X.idHom x)), η ≠ 𝟙 _) :
    IsEmpty (LoopComparisons X x B) :=
  have := isEmpty_endComparisons (B := B) (X.homSpace x x) (X.idHom x) h
  ⟨fun c => isEmptyElim c.toEndComparisons⟩

/-- The comparison of the unit with the identity is no further choice: the comparison of the tensor
product with composition determines it. -/
theorem eq_of_tensorIso {n : ℕ} {B : Type u} [Category.{u} B] [MonoidalCategory B]
    {Y : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj} (c c' : EndComparisons Y y B)
    (h : c.realize = c'.realize) (h' : HEq c.tensorIso c'.tensorIso) : c = c' := by
  obtain ⟨G, _, τ, υ, _, l, _⟩ := c
  obtain ⟨G', _, τ', υ', _, l', _⟩ := c'
  obtain rfl : G = G' := h
  obtain rfl : τ = τ' := eq_of_heq h'
  suffices υ = υ' by subst this; rfl
  refine Iso.ext (NatTrans.ext (funext fun S => ?_))
  let T := (hoCat.map (endChainsMap y (SimplexCategory.σ (0 : Fin 1)))).obj S
  have hS : (hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 2)))).obj T = S := by
    have e := (endChains Y y).map_comp (SimplexCategory.σ (0 : Fin 1)).op
      (SimplexCategory.δ (0 : Fin 2)).op
    have e' : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ :=
      Subsingleton.elim _ _
    rw [← op_comp, e', op_id, CategoryTheory.Functor.map_id] at e
    have e'' := Functor.congr_obj (congrArg hoCat.map e) S
    rw [hoCat.map_id, hoCat.map_comp] at e''
    exact e''.symm
  have key := (cancel_mono _).1 ((l T).symm.trans (l' T))
  have b : (edgeFunctor Y y G (𝟙 ⦋1⦌)).obj T ≅ 𝟙_ B :=
    (edgeCompIso Y y G (SimplexCategory.σ (0 : Fin 1)) (Category.id_comp _) S).symm ≪≫
      (υ.app S).symm
  rw [← cancel_mono (_ ◁ b.hom), ← whisker_exchange, ← whisker_exchange, cancel_epi,
    whiskerRight_id, whiskerRight_id, cancel_epi, cancel_mono, cancel_mono] at key
  rwa [hS] at key

end Comparisons

end HigherFusion.LoopCategoryTests

namespace HigherFusion

/-! ### Chains of length one -/

section Sizes

variable {n : ℕ}

/-- Chains of length one are the arrows from the object to itself. -/
theorem isIso_oneToHom {Y : NUpleSimplicialSpace.{u} (n + 1)} (y : Y.Obj) :
    IsIso (endChainsOneToHom y) :=
  isIso_endChainsOneToHom y

/-- An isomorphism of multiple simplicial spaces induces isomorphisms of spaces of chains. -/
theorem isIso_push_of_isIso {Y Y' : NUpleSimplicialSpace.{u} (n + 1)} (g : Y ⟶ Y') [IsIso g]
    {y : Y.Obj} {y' : Y'.Obj} (h : objMap g y = y') (a : SimplexCategory) :
    IsIso (endChainsPush g h a) :=
  isIso_endChainsPush g h a

/-- The grids of one cell are the twofold looping: the endomorphisms of the identity of the
object. -/
theorem isIso_gridColumn_comp_endChainsOneToHom (X : NUpleSimplicialSpace.{u} (n + 3)) (x : X.Obj) :
    IsIso (gridColumn X x (b := ⦋1⦌) (𝟙 ⦋1⦌) ≫ endChainsOneToHom (X.idHom x)) := by
  have h₁ := isIso_gridColumn_id X x ⦋1⦌
  have h₂ := isIso_endChainsOneToHom (X.idHom x)
  exact IsIso.comp_isIso

end Sizes

/-! ### Uniqueness -/

section Uniqueness

variable {n : ℕ} {B : Type w} [Category.{v} B] [MonoidalCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B']

/-- A functor carrying compared factors and composites to compared ones preserves the tensor
products of the factors. -/
theorem nonempty_tensor_comp_iso {C : Type*} [Category C] {F₀ F₁ F₂ : C ⥤ B}
    {G₀ G₁ G₂ : C ⥤ B'} (H : B ⥤ B') (e₀ : F₀ ⋙ H ≅ G₀) (e₁ : F₁ ⋙ H ≅ G₁) (e₂ : F₂ ⋙ H ≅ G₂)
    (τ : F₀.prod' F₂ ⋙ tensor B ≅ F₁) (τ' : G₀.prod' G₂ ⋙ tensor B' ≅ G₁) :
    Nonempty ((F₀.prod' F₂ ⋙ tensor B) ⋙ H ≅ (F₀ ⋙ H).prod' (F₂ ⋙ H) ⋙ tensor B') :=
  ⟨Functor.isoWhiskerRight τ H ≪≫ e₁ ≪≫ τ'.symm ≪≫
    NatIso.ofComponents (fun T => (e₀.app T).symm ⊗ᵢ (e₂.app T).symm) fun f => by
      have h₀ := e₀.inv.naturality f
      have h₂ := e₂.inv.naturality f
      simp only [Functor.comp_map, Functor.prod'_map, tensor_map, Iso.symm_hom, Iso.app_inv,
        tensorIso_hom, tensorHom_comp_tensorHom] at h₀ h₂ ⊢
      rw [h₀, h₂]⟩

/-- Two categories of endomorphisms of one object are equivalent compatibly with the comparisons,
by an equivalence preserving the products of composable endomorphisms, naturally in the witness of
composition, and the unit. -/
theorem exists_equivalence_of_endComparisons (Y : NUpleSimplicialSpace.{u} (n + 2)) (y : Y.Obj)
    (c : EndComparisons Y y B) (c' : EndComparisons Y y B') :
    ∃ H : B ≌ B', Nonempty (c.realize ⋙ H.functor ≅ c'.realize) ∧
      Nonempty (((edgeFunctor Y y c.realize (SimplexCategory.δ (0 : Fin 3))).prod'
            (edgeFunctor Y y c.realize (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B) ⋙ H.functor ≅
          (edgeFunctor Y y c.realize (SimplexCategory.δ (0 : Fin 3)) ⋙ H.functor).prod'
            (edgeFunctor Y y c.realize (SimplexCategory.δ (2 : Fin 3)) ⋙ H.functor) ⋙ tensor B') ∧
      Nonempty (H.functor.obj (𝟙_ B) ≅ 𝟙_ B') := by
  have := c.isEquivalence
  have := c'.isEquivalence
  let H : B ≌ B' := c.realize.asEquivalence.symm.trans c'.realize.asEquivalence
  let e : c.realize ⋙ H.functor ≅ c'.realize := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight c.realize.asEquivalence.unitIso.symm c'.realize ≪≫
      c'.realize.leftUnitor
  refine ⟨H, ⟨e⟩, ?_, ⟨?_⟩⟩
  · exact nonempty_tensor_comp_iso H.functor
      (Functor.isoWhiskerLeft (hoCat.map (chainEdge y _)) e)
      (Functor.isoWhiskerLeft (hoCat.map (chainEdge y _)) e)
      (Functor.isoWhiskerLeft (hoCat.map (chainEdge y _)) e) c.tensorIso c'.tensorIso
  · exact H.functor.mapIso (c.unitIso.app (hoCat.mk (idChain Y y ⦋0⦌))) ≪≫
      e.app _ ≪≫ (c'.unitIso.app (hoCat.mk (idChain Y y ⦋0⦌))).symm

/-- Every object of a complete fold Segal space has a category of endomorphisms. -/
theorem exists_endomorphisms {Y : NUpleSimplicialSpace.{u} (n + 2)} (hY : IsCompleteNFoldSegal Y)
    (y : Y.Obj) : ∃ (B : Type u) (_ : Category.{u} B) (_ : MonoidalCategory B),
      Nonempty (EndComparisons Y y B) :=
  exists_endComparisons y hY

/-- **The category of endomorphisms is determined up to monoidal equivalence**: in a complete fold
Segal space a monoidal category is another category of endomorphisms of the object exactly when the
two are monoidally equivalent. -/
theorem nonempty_endComparisons_iff_monoidal {Y : NUpleSimplicialSpace.{u} (n + 2)}
    (hY : IsCompleteNFoldSegal Y) {y : Y.Obj} (c : EndComparisons Y y B) :
    Nonempty (EndComparisons Y y B') ↔ ∃ (H : B ⥤ B') (_ : H.Monoidal), H.IsEquivalence := by
  constructor
  · rintro ⟨c'⟩
    have := c.isEquivalence
    have := c'.isEquivalence
    have : c.toReading.realize.IsEquivalence := c.isEquivalence
    exact ⟨_, EndReading.functorMonoidal c.toReading c'.toReading (isSegalChains y hY),
      inferInstanceAs (c.realize.inv ⋙ c'.realize).IsEquivalence⟩
  · rintro ⟨H, _, _⟩
    exact ⟨c.push H⟩

/-- In a complete fold Segal space two categories of double loops at one object are equivalent as
braided categories, compatibly with the comparisons: the braiding is no free choice. -/
theorem exists_braidedEquivalence_of_loopComparisons [BraidedCategory B] [BraidedCategory B']
    {X : NUpleSimplicialSpace.{u} (n + 3)} (hX : IsCompleteNFoldSegal X) (x : X.Obj)
    (c : LoopComparisons X x B) (c' : LoopComparisons X x B') :
    ∃ (H : B ⥤ B') (_ : H.Braided), H.IsEquivalence ∧ Nonempty (c.realize ⋙ H ≅ c'.realize) := by
  exact exists_braided_of_loopComparisons (Supplements.toGridComparisons c)
    (Supplements.toGridComparisons c') hX

/-- Every object of a complete fold Segal space has a category of double loops. -/
theorem exists_doubleLoops {X : NUpleSimplicialSpace.{u} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (x : X.Obj) :
    ∃ (B : Type u) (_ : Category.{u} B) (_ : MonoidalCategory B) (_ : BraidedCategory B),
      Nonempty (LoopComparisons X x B) := by
  obtain ⟨B, hB, hB', hB'', ⟨d⟩⟩ :=
    FurtherTheory.FusionLoops.HigherFusion.exists_loopComparisons hX x
  exact ⟨B, hB, hB', hB'', ⟨d.toLoopComparisons hX⟩⟩

/-- A levelwise weak equivalence changes no double loops: a braided category is the category of the
double loops at an object exactly if it is that at the image. -/
theorem nonempty_loopComparisons_objMap_iff [BraidedCategory B]
    {X Y : NUpleSimplicialSpace.{u} (n + 3)} (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (g : X ⟶ Y) (hg : ∀ M, IsWeakEquivalence (g.app M)) (x : X.Obj) :
    Nonempty (LoopComparisons Y (objMap g x) B) ↔ Nonempty (LoopComparisons X x B) := by
  have := FurtherTheory.FusionLoops.HigherFusion.isEquivalence_loopMap_of_isWeakEquivalence
    hX hY g hg (rfl : objMap g x = _)
  exact ⟨fun ⟨c⟩ => ⟨((Supplements.toGridComparisons c).pullback g rfl).toLoopComparisons hX⟩,
    fun ⟨c⟩ => ⟨(FurtherTheory.FusionLoops.HigherFusion.exists_loopComparisons_map hX hY g rfl
      (Supplements.toGridComparisons c)).choose.toLoopComparisons hY⟩⟩

/-- The braiding is no assumption. Let a monoidal category be the category of endomorphisms of the
identity of an object of a complete fold Segal space, under composition. It is the category of
double loops for exactly one braiding. -/
theorem existsUnique_braiding {X : NUpleSimplicialSpace.{u} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (x : X.Obj)
    (c : EndComparisons (X.homSpace x x) (X.idHom x) B) :
    ∃! _ : BraidedCategory B, ∃ d : LoopComparisons X x B, d.toEndComparisons = c :=
  FurtherNotions.LoopBraiding.existsUnique_loopComparisons hX c

/-- The order of the factors along the object is no choice either: in a complete fold Segal space
there are comparisons with the later cell as the left factor exactly if there are ones with the
earlier cell. -/
theorem exists_loopComparisons_iff_exists_gridComparisons [BraidedCategory B]
    {X : NUpleSimplicialSpace.{u} (n + 3)} (hX : IsCompleteNFoldSegal X) (x : X.Obj)
    (c : EndComparisons (X.homSpace x x) (X.idHom x) B) :
    (∃ d : LoopComparisons X x B, d.toEndComparisons = c) ↔
      ∃ d : GridComparisons X x B, d.toEndComparisons = c :=
  ⟨fun ⟨d, hd⟩ => ⟨Supplements.toGridComparisons d, hd⟩,
    fun ⟨d, hd⟩ => ⟨d.toLoopComparisons hX, hd⟩⟩

end Uniqueness

/-! ### The double delooping of a bicharacter -/

namespace BicharacterLoops

open HigherCat.Bicharacter

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {c : A →+ A →+ B}

variable (c) in
/-- The cocycle of a chain of two cells in one column. -/
def compositionValue (T : hoCat (endChainSpace (loops c) (loop c) ⦋2⦌)) : B :=
  -(((chainConfig ⦋2⦌).obj T).obj.g 0 1).φ 0 1 2

/-- The endomorphisms of the identity in the double delooping of a bicharacter, with composition
compared through the cocycle, form the braided category of the transposed bicharacter. -/
theorem exists_comparisons (c : A →+ A →+ B) :
    ∃ C : LoopComparisons (space c) (point c) (Labelled c.flip),
      C.realize = realizeLoops c.flip ∧
        ∀ T, Labelled.label (C.tensorIso.hom.app T) = compositionValue c T :=
  ⟨loopComparisons c, rfl, fun _ => rfl⟩

/-- With the identifications of the comparisons for the double delooping of `c`, the braiding is
the transposed bicharacter. -/
theorem eq_flip_of_comparisons {b : A →+ A →+ B}
    (C : LoopComparisons (space c) (point c) (Labelled b)) (hr : C.realize = realizeLoops b)
    (hτ : ∀ T, Labelled.label (C.tensorIso.hom.app T) = compositionValue c T) : b = c.flip :=
  eq_flip_of_loopComparisons C hr hτ

/-- The comparisons of endomorphisms of the identity know the cocycle of composition: a correction
of it is a cocycle. -/
theorem isCocycle_correction {b : A →+ A →+ B}
    (C : EndComparisons (loops c) (loop c) (Labelled b)) (hr : C.realize = realizeLoops b)
    (f : A → A → B)
    (hτ : ∀ T, Labelled.label (C.tensorIso.hom.app T) = compositionValue c T +
      f ((((chainConfig ⦋2⦌).obj T).obj.g 0 1).x 1 2) ((((chainConfig ⦋2⦌).obj T).obj.g 0 1).x 0 1))
    (p q r : A) : f q r + f p (q + r) = f p q + f (p + q) r := by
  have k := (reading c b).isCocycle_of_endComparisons C
  dsimp only [Nat.reduceAdd] at k
  exact k hr f hτ (exists_chainConfig_eq ⦋3⦌) p q r

/-- The value at a cell of a grid is the element of that cell in its configuration. -/
theorem deg_cellFunctor (b : A →+ A →+ B) {a a' : SimplexCategory}
    (T : hoCat (gridSpace (space c) (point c) a a')) (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ a') :
    ((cellFunctor (space c) (point c) (realizeLoops (c := c) b) f g).obj T).deg =
      (((gridConfig a a').obj T).obj.g (f.toOrderHom 0) (f.toOrderHom 1)).x
        (g.toOrderHom 0) (g.toOrderHom 1) := by
  rw [cellFunctor_eq]
  rfl

/-- Every configuration of cells is realised by a grid whose cells have the elements of the
configuration. -/
theorem exists_cells (b : A →+ A →+ B) {a a' : SimplexCategory} (s : Grid c a a') :
    ∃ T : hoCat (gridSpace (space c) (point c) a a'), ∀ (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ a'),
      ((cellFunctor (space c) (point c) (realizeLoops (c := c) b) f g).obj T).deg =
        (s.obj.g (f.toOrderHom 0) (f.toOrderHom 1)).x (g.toOrderHom 0) (g.toOrderHom 1) := by
  obtain ⟨T, hT⟩ := exists_gridConfig_eq a a' s
  refine ⟨T, fun f g => ?_⟩
  rw [cellFunctor_eq, ← hT]
  rfl

/-- The cells of the image of a realised configuration are the cells at the image indices: a map
of grids acts on the first index along the object and on the second along its identity. -/
theorem exists_cells_gridMap (b : A →+ A →+ B) {a a' : SimplexCategory} (s : Grid c a a') :
    ∃ T : hoCat (gridSpace (space c) (point c) a a'), ∀ (r r' : SimplexCategory) (φ : r ⟶ a)
      (ψ : r' ⟶ a') (f : ⦋1⦌ ⟶ r) (g : ⦋1⦌ ⟶ r'),
      ((cellFunctor (space c) (point c) (realizeLoops (c := c) b) f g).obj
          ((hoCat.map (gridMap (space c) (point c) φ ψ)).obj T)).deg =
        (s.obj.g (φ.toOrderHom (f.toOrderHom 0)) (φ.toOrderHom (f.toOrderHom 1))).x
          (ψ.toOrderHom (g.toOrderHom 0)) (ψ.toOrderHom (g.toOrderHom 1)) := by
  obtain ⟨T, hT⟩ := exists_gridConfig_eq a a' s
  refine ⟨T, fun r r' φ ψ f g => ?_⟩
  have e := Functor.congr_obj (gridConfig_gridMap (c := c) φ ψ) T
  simp only [Functor.comp_obj] at e
  rw [cellFunctor_eq, Functor.comp_obj, Functor.comp_obj, e, hT]
  rfl

end BicharacterLoops

/-! ### The endomorphisms of the object of a monoid -/

namespace MonoidEndomorphisms

variable {M : Type u} [Monoid M]

/-- The elements of a monoid, read as themselves, are the category of endomorphisms of the object
of its category with one object. -/
theorem exists_endComparisons (M : Type u) [Monoid M] :
    ∃ C : EndComparisons (space M) (point M) (Discrete M),
      C.realize = realizeEndomorphisms M :=
  ⟨endComparisons, rfl⟩

/-- Every pair of elements is the pair of edges of a chain of two, and the inner face of that chain
is their product, the later edge first. -/
theorem exists_chain_edges (M : Type u) [Monoid M] (m m' : M) :
    ∃ T : hoCat (endChainSpace (space M) (point M) ⦋2⦌),
      ((edgeFunctor (space M) (point M) (realizeEndomorphisms M)
          (SimplexCategory.δ (0 : Fin 3))).obj T).as = m ∧
        ((edgeFunctor (space M) (point M) (realizeEndomorphisms M)
          (SimplexCategory.δ (2 : Fin 3))).obj T).as = m' ∧
        ((edgeFunctor (space M) (point M) (realizeEndomorphisms M) (𝟙 ⦋1⦌)).obj
          ((hoCat.map (endChainsMap (point M) (SimplexCategory.δ (1 : Fin 3)))).obj T)).as =
            m * m' := by
  obtain ⟨T, hT⟩ := exists_chainSimplex_eq ⦋2⦌ (ComposableArrows.mk₂
    (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) (X₂ := SingleObj.star M) m' m)
  refine ⟨T, by rw [deg_edge, hT]; rfl, by rw [deg_edge, hT]; rfl, ?_⟩
  have e : ((edgeFunctor (space M) (point M) (realizeEndomorphisms M)
      (SimplexCategory.δ (1 : Fin 3))).obj T).as = m * m' := by
    rw [deg_edge, hT]
    rfl
  exact (congrArg Discrete.as (Discrete.ext (Discrete.eq_of_hom (edgeCompIso (space M) (point M)
    (realizeEndomorphisms M) (SimplexCategory.δ (1 : Fin 3)) (Category.id_comp _) T).inv))).trans e

/-- A chain of two endomorphisms is determined by its two edges: the chains satisfy the Segal
condition. -/
theorem chain_eq_of_edges (M : Type u) [Monoid M]
    (T T' : hoCat (endChainSpace (space M) (point M) ⦋2⦌))
    (h₀ : ((edgeFunctor (space M) (point M) (realizeEndomorphisms M)
        (SimplexCategory.δ (0 : Fin 3))).obj T).as =
      ((edgeFunctor (space M) (point M) (realizeEndomorphisms M)
        (SimplexCategory.δ (0 : Fin 3))).obj T').as)
    (h₂ : ((edgeFunctor (space M) (point M) (realizeEndomorphisms M)
        (SimplexCategory.δ (2 : Fin 3))).obj T).as =
      ((edgeFunctor (space M) (point M) (realizeEndomorphisms M)
        (SimplexCategory.δ (2 : Fin 3))).obj T').as) :
    T = T' := by
  rw [deg_edge, deg_edge] at h₀ h₂
  have h₁ : IsIso (chainsFst (Y := space M) (point M) ⦋2⦌) :=
    isIso_hoPullbackFunctor_fst
      (fun j => IsTerminal.isTerminalObj ((evaluation _ SSet.{u}).obj j) _
        (isTerminalPi _ fun _ => isTerminalOfLevels (isTerminalFirst M))) _ _
  have h : IsIso (chainFst (M := M) ⦋2⦌) := @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ inferInstance
  have inj : ∀ U : hoCat (endChainSpace (space M) (point M) ⦋2⦌),
      (hoCat.map (inv (chainFst (M := M) ⦋2⦌))).obj ((hoCat.map (chainFst ⦋2⦌)).obj U) = U := by
    intro U
    rw [← Functor.comp_obj, ← hoCat.map_comp, IsIso.hom_inv_id, hoCat.map_id]
    rfl
  rw [← inj T, ← inj T']
  refine congrArg _ ?_
  obtain ⟨F, hF⟩ := hoCat.mk_bijective.2 ((hoCat.map (chainFst ⦋2⦌)).obj T)
  obtain ⟨F', hF'⟩ := hoCat.mk_bijective.2 ((hoCat.map (chainFst ⦋2⦌)).obj T')
  rw [← hF, ← hF']
  have eF : chainSimplex T = F := by rw [chainSimplex, ← hF]; rfl
  have eF' : chainSimplex T' = F' := by rw [chainSimplex, ← hF']; rfl
  rw [eF, eF'] at h₀ h₂
  refine congrArg hoCat.mk (ComposableArrows.ext₂ rfl rfl rfl ?_ ?_)
  · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact h₂
  · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact h₀

/-- **The endomorphisms of the object of a monoid are the monoid.** The elements of `N` are a
category of endomorphisms of the object of `M` exactly when `N` is isomorphic to `M`, with the
products in the same order. -/
theorem nonempty_endComparisons_iff (M N : Type u) [Monoid M] [Monoid N] :
    Nonempty (EndComparisons (space M) (point M) (Discrete N)) ↔ Nonempty (M ≃* N) := by
  constructor
  · rintro ⟨C⟩
    have := C.isEquivalence
    have := isEquivalence_realizeEndomorphisms M
    -- arrows with the same element have the same value
    have key : ∀ S S' : hoCat ((space M).homSpace (point M) (point M)),
        ((realizeEndomorphisms M).obj S).as = ((realizeEndomorphisms M).obj S').as ↔
          (C.realize.obj S).as = (C.realize.obj S').as := fun S S' =>
      ⟨fun h => Discrete.eq_of_hom
          (C.realize.map ((realizeEndomorphisms M).preimage (Discrete.eqToHom h))),
        fun h => Discrete.eq_of_hom
          ((realizeEndomorphisms M).map (C.realize.preimage (Discrete.eqToHom h)))⟩
    choose r hr using fun x : M => (isEquivalence_realizeEndomorphisms M).essSurj.mem_essImage
      (⟨x⟩ : Discrete M)
    have hr' : ∀ x, ((realizeEndomorphisms M).obj (r x)).as = x := fun x =>
      Discrete.eq_of_hom (hr x).some.hom
    refine ⟨MulEquiv.ofBijective (⟨fun x => (C.realize.obj (r x)).as, fun x y => ?_⟩ : M →ₙ* N)
      ⟨fun x y h => ?_, fun m => ?_⟩⟩
    · obtain ⟨T, hT⟩ := exists_chainSimplex_eq ⦋2⦌ (ComposableArrows.mk₂
        (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) (X₂ := SingleObj.star M) y x)
      have hval : ∀ (f : ⦋1⦌ ⟶ ⦋2⦌) (z : M),
          z = ((edgeFunctor (space M) (point M) (realizeEndomorphisms M) f).obj T).as →
          (C.realize.obj (r z)).as = ((edgeFunctor (space M) (point M) C.realize f).obj T).as :=
        fun f z h => (key _ _).1 ((hr' z).trans h)
      rw [hval (SimplexCategory.δ (1 : Fin 3)) (x * y) (by rw [deg_edge, hT]; rfl),
        hval (SimplexCategory.δ (0 : Fin 3)) x (by rw [deg_edge, hT]; rfl),
        hval (SimplexCategory.δ (2 : Fin 3)) y (by rw [deg_edge, hT]; rfl)]
      exact (Discrete.eq_of_hom (C.tensorIso.hom.app T)).symm
    · rw [← hr' x, ← hr' y]
      exact (key _ _).2 h
    · obtain ⟨S, ⟨e⟩⟩ := C.isEquivalence.essSurj.mem_essImage (⟨m⟩ : Discrete N)
      exact ⟨_, ((key _ _).1 (hr' _)).trans (Discrete.eq_of_hom e.hom)⟩
  · rintro ⟨e⟩
    have : (Discrete.monoidalFunctor e.toMonoidHom).IsEquivalence :=
      (Discrete.equivalence e.toEquiv).isEquivalence_functor
    exact ⟨(endComparisons (M := M)).push (Discrete.monoidalFunctor e.toMonoidHom)⟩

/-- The elements of a commutative monoid are no category of endomorphisms of the object of a
noncommutative monoid. -/
theorem isEmpty_endComparisons_comm {N : Type u} [CommMonoid N] {m m' : M}
    (h : m * m' ≠ m' * m) : IsEmpty (EndComparisons (space M) (point M) (Discrete N)) := by
  refine ⟨fun C => h ?_⟩
  obtain ⟨e⟩ := (nonempty_endComparisons_iff M N).1 ⟨C⟩
  exact e.injective (by rw [map_mul, map_mul, mul_comm])

end MonoidEndomorphisms

end HigherFusion

namespace HigherFusion.LoopCategoryTests

/-! ### The double loops as a monoid object among monoidal categories -/

section MonoidObject

/-- An isomorphism of spaces induces an equivalence of homotopy categories. -/
theorem isEquivalence_map_of_isIso {m : ℕ} {Y Y' : NUpleSimplicialSpace.{u} (m + 1)} (f : Y ⟶ Y')
    [IsIso f] : (hoCat.map f).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (hoCat.map f) (hoCat.map (inv f))
    (eqToIso (by rw [← hoCat.map_comp, IsIso.hom_inv_id, hoCat.map_id]))
    (eqToIso (by rw [← hoCat.map_comp, IsIso.inv_hom_id, hoCat.map_id]))).isEquivalence_functor

variable {n : ℕ} {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}

/-- The comparison at a single cell is an equivalence: every object of the category is the value of
a single cell. -/
theorem isEquivalence_singleCell (c : LoopComparisons X x B) :
    (cellFunctor X x c.realize (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).IsEquivalence := by
  have := c.isEquivalence
  have := isIso_gridColumn_id X x ⦋1⦌
  have := isIso_endChainsOneToHom (X.idHom x)
  have h : endChainsMap (X.idHom x) (𝟙 ⦋1⦌) = 𝟙 _ :=
    (endChains (X.homSpace x x) (X.idHom x)).map_id (op ⦋1⦌)
  have : IsIso (chainEdge (X.idHom x) (𝟙 ⦋1⦌)) := by
    rw [chainEdge, h, Category.id_comp]
    infer_instance
  have : (hoCat.map (gridColumn X x (b := ⦋1⦌) (𝟙 ⦋1⦌))).IsEquivalence :=
    isEquivalence_map_of_isIso _
  have : (hoCat.map (chainEdge (X.idHom x) (𝟙 ⦋1⦌))).IsEquivalence :=
    isEquivalence_map_of_isIso _
  exact inferInstanceAs (hoCat.map (gridColumn X x (b := ⦋1⦌) (𝟙 ⦋1⦌)) ⋙
    hoCat.map (chainEdge (X.idHom x) (𝟙 ⦋1⦌)) ⋙ c.realize).IsEquivalence

/-- The grids of `a` by `b` double loops are, on homotopy categories, the families of their `a * b`
cells in the category of double loops: both indices satisfy the Segal condition, as for a monoid
object among monoidal categories. -/
theorem isEquivalence_cells (c : LoopComparisons X x B)
    (hX : ∀ i : Fin n, SatisfiesCSS X i.succ.succ.succ) (a b : ℕ) :
    (Functor.pi' fun p : Fin a × Fin b => cellFunctor X x c.realize
      (SimplexCategory.mkOfSucc p.1) (SimplexCategory.mkOfSucc p.2)).IsEquivalence :=
  have := c.isEquivalence
  FurtherTheory.LoopGrids.isEquivalence_gridCells_of_isNFoldSegal x c.isNFoldSegal hX c.realize a b

/-- Any four objects of the category are the cells of a grid. -/
theorem exists_grid_of_cells (hX : ∀ i : Fin n, SatisfiesCSS X i.succ.succ.succ)
    (c : LoopComparisons X x B) (a b a' b' : B) :
    ∃ T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌),
      Nonempty ((c.rowValue (SimplexCategory.δ 0)).obj ((gridRow 0).obj T) ≅ a) ∧
      Nonempty ((c.rowValue (SimplexCategory.δ 0)).obj ((gridRow 2).obj T) ≅ b) ∧
      Nonempty ((c.rowValue (SimplexCategory.δ 2)).obj ((gridRow 0).obj T) ≅ a') ∧
      Nonempty ((c.rowValue (SimplexCategory.δ 2)).obj ((gridRow 2).obj T) ≅ b') :=
  Supplements.exists_grid_of_cells hX c a b a' b'

/-- Composition along the object is no choice: its comparisons with the tensor product are
determined by those of composition along the identity. -/
theorem toEndComparisons_injective (hX : ∀ i : Fin n, SatisfiesCSS X i.succ.succ.succ) :
    Function.Injective (LoopComparisons.toEndComparisons (X := X) (x := x) (B := B)) :=
  Supplements.toEndComparisons_injective hX

/-- The two compositions have the same unit: the comparison of the unit with the identity for
composition along the object is that with the identity for composition along the identity. -/
theorem unitIso_eq_alongUnitIso (c : LoopComparisons X x B) (T : hoCat (gridSpace X x ⦋0⦌ ⦋0⦌)) :
    c.unitIso.app ((hoCat.map (gridColumn X x (SimplexCategory.σ (0 : Fin 1)))).obj T) =
      c.alongUnitIso.app
          ((hoCat.map (gridMap X x (𝟙 ⦋0⦌) (SimplexCategory.σ (0 : Fin 1)))).obj T) ≪≫
        (cellCompIso X x c.realize (𝟙 ⦋0⦌) (SimplexCategory.σ (0 : Fin 1)) (Category.comp_id _)
          (Category.id_comp _) T).symm :=
  Iso.ext ((Supplements.toGridComparisons c).unit_eq T)

/-- The braiding of `a` and `b` is their interchange (Eckmann–Hilton). They are the composites along
the object of a row `(1, a)` and a row `(b, 1)`; these rows can be composed in either order, with the
same composite `(b, a)`, and this exchange of the rows is the braiding. -/
theorem isInterchange_iff (hX : ∀ i : Fin n, SatisfiesCSS X i.succ.succ.succ)
    (c : LoopComparisons X x B) {a b : B} (s : a ⊗ b ≅ b ⊗ a) : c.IsInterchange s ↔ s = β_ a b := by
  have := c.isEquivalence
  refine ⟨c.eq_braiding, ?_⟩
  rintro rfl
  obtain ⟨t, ht⟩ := (FurtherNotions.LoopBraiding.hasCells (x := x) c.isNFoldSegal hX
    c.realize).exists_isInterchange a b
  exact c.eq_braiding ht ▸ ht

end MonoidObject

/-! ### Lines with and without signs -/

section Lines

open FurtherNotions.CircleModels

/-- The even and the odd line, with a sign as the braiding of two odd lines or without, are the
double loops of the double delooping of their symmetric monoidal category only without. -/
theorem nonempty_loopComparisons_lineSpace_iff (x : lineSpace.Obj)
    (b : ZMod 2 →+ ZMod 2 →+ ZMod 2) :
    Nonempty (LoopComparisons lineSpace x (Labelled b)) ↔ b = 0 :=
  ⟨fun ⟨C⟩ => eq_zero_of_loopComparisons C, fun h => h ▸ ⟨lineLoopComparisons x⟩⟩

end Lines

end HigherFusion.LoopCategoryTests

end
