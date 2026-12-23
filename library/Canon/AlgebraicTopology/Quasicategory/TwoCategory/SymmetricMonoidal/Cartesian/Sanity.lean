import Canon.AlgebraicTopology.Quasicategory.TwoCategory.SymmetricMonoidal.Cartesian
import Canon.Lemmas.ComplementaryLemmas.CartesianStructure.Models.TypeProducts
import Canon.Lemmas.ComplementaryLemmas.CartesianStructure.Products
import Canon.Lemmas.FoundationalLemmas.MaxOrder.Support
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Bicategory.Kan.IsKan

section

universe u

open CategoryTheory
open Limits Opposite Simplicial
open MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas.CartesianSymmetricMonoidalStructure

open SSet CartesianStructure

/-- The Cartesian symmetric monoidal structure on the category of types: its total category
consists of finite families of types.
Catalogue: ht-def-cartesian-monoidal-structure. -/
noncomputable def types : CartesianSymmetricMonoidalStructure (nerve Type) :=
  ⟨_, _, _, CartesianTypes.isCartesianStructure⟩

/-- For types the product functor sends a family to the type of choices of one element from each.
Catalogue: ht-def-cartesian-monoidal-structure. -/
theorem types_product {n : ℕ} (X : Fin n → Type) :
    types.product.app (op ⦋0⦌) (nerveEquiv.symm (⟨n, X⟩ : InfinityCat.TypeProd)) =
      nerveEquiv.symm (∀ i, X i) := rfl

variable {C : SSet.{u}} (S : CartesianSymmetricMonoidalStructure C)

include S

/-- An ∞-category with a Cartesian structure has finite products.
Catalogue: ht-def-cartesian-monoidal-structure. -/
theorem exists_product {n : ℕ} (a : Fin n → C _⦋0⦌) :
    ∃ (v : C _⦋0⦌) (g : ∀ i, hoObj v ⟶ hoObj (a i)), IsProductCone (Fan.mk (hoObj v) g) :=
  exists_isProductCone S.isCartesian a

/-- The tensor product of a family of objects is their product: for a coCartesian edge `t` over the
active map `⟨n⟩ → ⟨1⟩`, the image of its target is the product of the images of the members, with
the projections that come from those of the family.
Catalogue: ht-def-cartesian-monoidal-structure. -/
theorem exists_isProductCone_tensor {n : ℕ} {x z : S.total _⦋0⦌} {c : Fin n → S.total _⦋0⦌}
    (e : ∀ i, Edge x (c i)) (hx : S.proj.app _ x = finStarVertex n)
    (he : ∀ i, S.proj.app _ (e i).edge = finStarEdge (FinPointed.proj n i) ∧
      IsCocartesianEdge S.proj (e i).edge)
    (t : Edge x z) (α : FinPointed.of n ⟶ FinPointed.of 1) (hα : FinPointed.IsActive α)
    (ht : S.proj.app _ t.edge = finStarEdge α) (hc : IsCocartesianEdge S.proj t.edge) :
    ∃ g : ∀ i, hoObj (S.product.app _ z) ⟶ hoObj (S.product.app _ (c i)),
      (∀ i, Truncated.HomotopyCategory.homMk (t.map S.product).toTruncated ≫ g i =
        Truncated.HomotopyCategory.homMk ((e i).map S.product).toTruncated) ∧
      IsProductCone (Fan.mk (hoObj (S.product.app _ z)) g) :=
  exists_isProductCone_of_isCocartesianEdge S.isCartesian e hx he t α hα ht hc

/-- The symmetric monoidal ∞-category of the structure is Cartesian in the sense of Lurie, Higher
algebra, Definition 2.4.0.1: the unit object is final, and the tensor product with the maps to its
two factors is the product.
Catalogue: ht-def-cartesian-monoidal-structure. -/
theorem isCartesianSymmetricMonoidal : IsCartesianSymmetricMonoidal S.proj :=
  CartesianStructure.isCartesianSymmetricMonoidal S.isCartesian

omit S

/-- The empty ∞-category has no Cartesian symmetric monoidal structure.
Catalogue: ht-def-cartesian-monoidal-structure. -/
theorem isEmpty_of_isEmpty (h : IsEmpty (C _⦋0⦌)) :
    IsEmpty (CartesianSymmetricMonoidalStructure C) :=
  ⟨fun S => h.elim (exists_product S (n := 0) Fin.elim0).choose⟩

/-- The discrete category with two objects has no final object, so that it has no Cartesian
symmetric monoidal structure.
Catalogue: ht-def-cartesian-monoidal-structure. -/
theorem isEmpty_nerve_discrete_bool :
    IsEmpty (CartesianSymmetricMonoidalStructure (nerve (Discrete Bool))) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨v, g, hg⟩ := exists_product S (n := 0) Fin.elim0
  have key : ∀ b : Bool, (nerveEquiv v).as = b := fun b => by
    obtain ⟨f, -⟩ := (bijective_of_isProductCone hg
      (hoObj (nerveEquiv.symm (Discrete.mk b)))).2 fun i => i.elim0
    obtain ⟨e, -⟩ := InfinityCat.TwoCells.exists_homMk_eq f
    exact (Discrete.eq_of_hom (nerve.homEquiv e)).symm
  exact Bool.false_ne_true ((key false).symm.trans (key true))

open FoundationalLemmas FoundationalLemmas.MaxOrder in
/-- The truth values are a symmetric monoidal category with the tensor product `or`. It carries no
Cartesian structure: the unit object `false` is not final.
Catalogue: ht-def-cartesian-monoidal-structure. -/
theorem not_isCartesianStructure_or {D : SSet.{0}} (π : total Bool ⟶ D) :
    ¬ IsCartesianStructure (proj Bool) π := fun h => by
  have := h.1.1.2.1
  have := quasicategory_underlying_of_innerFibrations h.1.1.1.1
  have := InfinityCat.isEquivalence_hoFunctor_map
    (isCategoricalEquivalence_iff_isEquivalence.1 h.2)
  obtain ⟨w, hw⟩ := exists_underlyingι_eq_idHom (M := Bool) (a := fun _ => false)
    (b := fun _ => true) fun _ => bot_le
  let B := underlyingCategory (proj Bool)
  have hone : IsMonoidalUnitObject (proj Bool) ((underlyingι (proj Bool)).app _ (B.δ 1 w)) := by
    refine ⟨edge (toPush (FinPointed.fold 0) Fin.elim0), (isCocartesianEdge_edge_iff _).2 rfl,
      proj_edge _, ?_⟩
    rw [SSet.δ_naturality_apply, hw]
    exact ULift.ext _ _ (ComposableArrows.ext₀ (congrArg (Family.mk (FinPointed.of 1))
      (funext fun i => rfl)))
  obtain ⟨f, -⟩ := (bijective_of_isProductCone (isProductCone_unit h hone)
    (hoObj (π.app _ ((underlyingι (proj Bool)).app _ (B.δ 0 w))))).2 fun i => i.elim0
  obtain ⟨m, -⟩ := (hoFunctor.map (underlyingι (proj Bool) ≫ π)).toFunctor.map_surjective
    (X := hoObj (B.δ 0 w)) (Y := hoObj (B.δ 1 w)) f
  obtain ⟨e, -⟩ := InfinityCat.TwoCells.exists_homMk_eq m
  obtain ⟨a, b, φ, hφ, he⟩ := exists_edge_eq (M := Bool) (𝟙 (FinPointed.of 1))
    ((underlyingι (proj Bool)).app _ e.edge)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (underlyingι_comp_eq (proj Bool)) _)
        e.edge).trans (show (const (finStarVertex 1)).app _ e.edge =
          finStarEdge (𝟙 (FinPointed.of 1)) from
            ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))))
  have h₁ := congrArg ((total Bool).δ 1) he
  have h₀ := congrArg ((total Bool).δ 0) he
  rw [← SSet.δ_naturality_apply, e.src_eq, SSet.δ_naturality_apply, hw] at h₁
  rw [← SSet.δ_naturality_apply, e.tgt_eq, SSet.δ_naturality_apply, hw] at h₀
  obtain rfl : (fun _ => true) = a := eq_of_heq (Family.mk.inj
    (congrArg (fun z : (total Bool) _⦋0⦌ => z.down.obj 0) h₁)).2
  obtain rfl : (fun _ => false) = b := eq_of_heq (Family.mk.inj
    (congrArg (fun z : (total Bool) _⦋0⦌ => z.down.obj 0) h₀)).2
  exact absurd (φ.2 (0 : Fin 1) (0 : Fin 1) (by rw [hφ]; rfl)) (by decide)

end ComplementaryLemmas.CartesianSymmetricMonoidalStructure

namespace SimplexCategory

/-- `tw_0` has exactly the two objects `-0`, `0`, and `-0 < 0`.
Catalogue: ht-def-twisted-arrow-category-combinatorial-model. -/
theorem tw_zero :
    (∀ z : Tw ⦋0⦌, z = Tw.neg 0 ∨ z = Tw.pos 0) ∧
      Tw.neg (x := ⦋0⦌) 0 < Tw.pos 0 := by
  refine ⟨?_, Sum.Lex.inl_lt_inr _ _⟩
  intro z
  rcases z with k | k
  · left
    exact congrArg (fun q : Fin 1 => toLex (Sum.inl (OrderDual.toDual q)))
      (Fin.fin_one_eq_zero k)
  · right
    exact congrArg (fun q : Fin 1 => toLex (Sum.inr q)) (Fin.fin_one_eq_zero k)

/-- The negative copy is reversed: `-1 → -0` in `tw_1`.
Catalogue: ht-def-twisted-arrow-category-combinatorial-model. -/
theorem tw_neg_one_lt_neg_zero : Tw.neg (x := ⦋1⦌) 1 < Tw.neg 0 := by
  refine Sum.Lex.inl_lt_inl_iff.2 ?_
  exact OrderDual.toDual_lt_toDual.2 (by decide)

/-- `tw(δ₀) : tw_0 → tw_1` sends `-0 ↦ -1` and `0 ↦ 1`.
Catalogue: ht-def-twisted-arrow-category-combinatorial-model. -/
theorem tw_map_δ_zero :
    Tw.map (δ (n := 0) 0) (Tw.neg 0) = Tw.neg 1 ∧
      Tw.map (δ (n := 0) 0) (Tw.pos 0) = Tw.pos 1 :=
  And.intro rfl rfl

end SimplexCategory

namespace SSet

/-- `Fun(K, Δ[0])` has at most one simplex in each degree. -/
theorem subsingleton_ihom_stdSimplex_zero (K : SSet.{u}) (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((ihom K).obj (Δ[0] : SSet.{u})).obj k) := by
  obtain ⟨m⟩ := k
  refine ⟨fun f g => ?_⟩
  apply yonedaEquiv.symm.injective
  refine MonoidalClosed.uncurry_injective (A := K) ?_
  refine stdSimplex.isTerminalObj₀.hom_ext _ _

/-- `Tw_n(D)` is a space: its edges are invertible in the ambient functor ∞-category
`Fun(N(tw_n), D)` itself.
Catalogue: ht-def-the-simplicial-space-tw-d. -/
theorem twistedArrowSpace_edge_invertible (Z : SSet.{u})
    (d : SimplexCategoryᵒᵖ) (ε : ((twistedArrowSpace Z).obj d) _⦋1⦌) :
    ((ihom (uliftFunctor.{u, 0}.obj (nerve (SimplexCategory.Tw d.unop)))).obj Z).IsInvertibleEdge
      ((Subcomplex.ι _).app _ ε) := by
  rcases ε.2 (𝟙 _) with ⟨-, inv⟩
  simp at inv
  exact inv

/-- `Tw_n(Δ[0])` has exactly one vertex (the unique functor `N(tw_n) → Δ[0]`, all of
whose edges are invertible).
Catalogue: ht-def-the-simplicial-space-tw-d. -/
theorem twistedArrowSpace_stdSimplex_zero (d : SimplexCategoryᵒᵖ) :
    Subsingleton (((twistedArrowSpace (Δ[0] : SSet.{u})).obj d) _⦋0⦌) ∧
      Nonempty (((twistedArrowSpace (Δ[0] : SSet.{u})).obj d) _⦋0⦌) := by
  have uniq := subsingleton_ihom_stdSimplex_zero
    (uliftFunctor.{u, 0}.obj (nerve (SimplexCategory.Tw d.unop)))
  -- the only `k`-simplex of `Fun(N(tw_n), Δ[0])`
  let pt (k : ℕ) : ((ihom (uliftFunctor.{u, 0}.obj (nerve (SimplexCategory.Tw d.unop)))).obj
      (Δ[0] : SSet.{u})) _⦋k⦌ :=
    yonedaEquiv (MonoidalClosed.curry (toUnit _ ≫ stdSimplex.isTerminalObj₀.from _))
  constructor
  · exact ⟨fun a b => Subtype.ext ((uniq _).elim _ _)⟩
  · refine ⟨⟨pt 0, fun f => ⟨trivial, ⟨?_⟩⟩⟩⟩
    exact
      { inv := ⟨pt 1, (uniq _).elim _ _, (uniq _).elim _ _⟩
        homInvId := ⟨pt 2, (uniq _).elim _ _, (uniq _).elim _ _, (uniq _).elim _ _⟩
        invHomId := ⟨pt 2, (uniq _).elim _ _, (uniq _).elim _ _, (uniq _).elim _ _⟩ }

/-- `Tw_n(∅) = ∅`: a functor out of the nonempty `tw_n` needs an object of `D`.
Catalogue: ht-def-the-simplicial-space-tw-d. -/
theorem twistedArrowSpace_isEmpty (Z : SSet.{u}) (noVertex : IsEmpty (Z _⦋0⦌))
    (d : SimplexCategoryᵒᵖ) :
    IsEmpty (((twistedArrowSpace Z).obj d) _⦋0⦌) := by
  constructor
  intro φ
  exact noVertex.elim ((evalAt
    (K := uliftFunctor.{u, 0}.obj (nerve (SimplexCategory.Tw d.unop))) Z
    (ULift.up (ComposableArrows.mk₀ (SimplexCategory.Tw.pos 0)))).app _ φ.1)

end SSet

namespace CategoryTheory.Functor

variable {A : Type u} [Category.{u} A] (a b : A)

/-- For `F = id` the comparison `colim_{Iᵒᵖ} Maps(t₁', t₁) → Maps(t, t₁)` is injective.
Catalogue: ht-con-index-category-for-a-relative-right-kan-extension-along-f. -/
theorem rkeComparison_id_injective :
    Function.Injective (rkeComparison (𝟭 A) a b) := by
  -- each class is represented by an identity, at the index given by the composite `a ⟶ b`
  have normal : ∀ (i : (StructuredArrow a (𝟭 A))ᵒᵖ) (p : i.unop.right ⟶ b),
      colimit.ι (rkeIndexDiagram (𝟭 A) a b) i p = colimit.ι (rkeIndexDiagram (𝟭 A) a b)
        (op (StructuredArrow.mk (Y := b) (i.unop.hom ≫ p))) (𝟙 b) := by
    intro i p
    refine Eq.trans ?_ (colimit.w_apply (rkeIndexDiagram (𝟭 A) a b)
      (StructuredArrow.homMk p : i.unop ⟶ StructuredArrow.mk (Y := b) (i.unop.hom ≫ p)).op
        (𝟙 b))
    congr 1
    exact (Category.comp_id p).symm
  intro x y hxy
  obtain ⟨i, p, rfl⟩ := Types.jointly_surjective' x
  obtain ⟨j, q, rfl⟩ := Types.jointly_surjective' y
  have composites : i.unop.hom ≫ p = j.unop.hom ≫ q := by
    change (colimit.ι _ i ≫ colimit.desc _ (rkeComparisonCocone (𝟭 A) a b)) p =
      (colimit.ι _ j ≫ colimit.desc _ (rkeComparisonCocone (𝟭 A) a b)) q at hxy
    rw [colimit.ι_desc, colimit.ι_desc] at hxy
    exact hxy
  rw [normal i p, normal j q, composites]

/-- For `F = id` the comparison map is surjective.
Catalogue: ht-con-index-category-for-a-relative-right-kan-extension-along-f. -/
theorem rkeComparison_id_surjective :
    Function.Surjective (rkeComparison (𝟭 A) a b) := by
  intro p
  refine ⟨colimit.ι (rkeIndexDiagram (𝟭 A) a b) (op (StructuredArrow.mk p)) (𝟙 b), ?_⟩
  change (colimit.ι (rkeIndexDiagram (𝟭 A) a b) (op (StructuredArrow.mk p)) ≫
    colimit.desc _ (rkeComparisonCocone (𝟭 A) a b)) (𝟙 b) = p
  rw [colimit.ι_desc]
  exact Category.comp_id p

end CategoryTheory.Functor

namespace CategoryTheory

namespace Bicategory

/-- The right Kan extension along an identity 1-morphism exists and is the 1-morphism itself
(in particular in `S = 1-Cat`).
Catalogue: ht-def-right-kan-extension. -/
theorem rightExtension_alongId_isKan {K : Type u} [Bicategory.{u, u} K] {s t : K}
    (f : s ⟶ t) : Nonempty (RightExtension.alongId f).IsKan := by
  refine ⟨IsTerminal.ofUniqueHom (fun r => CostructuredArrow.homMk
    ((Bicategory.leftUnitor r.left).inv ≫ r.hom) ?_) (fun r k => ?_)⟩
  · obtain ⟨x, pt, ε⟩ := r
    change 𝟙 s ≫ x ⟶ f at ε
    change 𝟙 s ◁ ((Bicategory.leftUnitor x).inv ≫ ε) ≫ (Bicategory.leftUnitor f).hom = ε
    simp
  · obtain ⟨x, pt, ε⟩ := r
    change 𝟙 s ≫ x ⟶ f at ε
    obtain ⟨θ, pt', tri⟩ := k
    change x ⟶ f at θ
    change 𝟙 s ◁ θ ≫ (Bicategory.leftUnitor f).hom = ε ≫ 𝟙 f at tri
    ext
    change θ = (Bicategory.leftUnitor x).inv ≫ ε
    rw [Category.comp_id] at tri
    rw [← tri]
    simp

section Cat

variable {X Y Z : Type u} [Category.{u} X] [Category.{u} Y] [Category.{u} Z]
  (K : Cat.of X ⟶ Cat.of Y) (G : Cat.of X ⟶ Cat.of Z)

/-- A bicategorical right extension in `Cat` as a right extension of functors. -/
def rightExtensionToFunctor :
    RightExtension K G ⥤ K.toFunctor.RightExtension G.toFunctor where
  obj s := Functor.RightExtension.mk s.extension.toFunctor s.counit.toNatTrans
  map θ := CostructuredArrow.homMk θ.left.toNatTrans (by
    have tri := congrArg Cat.Hom₂.toNatTrans (CostructuredArrow.w θ)
    exact tri)

/-- A right extension of functors as a bicategorical right extension in `Cat`. -/
def rightExtensionOfFunctor :
    K.toFunctor.RightExtension G.toFunctor ⥤ RightExtension K G where
  obj s := RightExtension.mk s.left.toCatHom s.hom.toCatHom₂
  map θ := CostructuredArrow.homMk θ.left.toCatHom₂ (Cat.Hom₂.ext (CostructuredArrow.w θ))

/-- The two categories of right extensions in `Cat` are isomorphic. -/
def rightExtensionEquivalence :
    RightExtension K G ≌ K.toFunctor.RightExtension G.toFunctor :=
  CategoryTheory.Equivalence.mk (rightExtensionToFunctor K G) (rightExtensionOfFunctor K G)
    (Iso.refl _) (Iso.refl _)

/-- In `S = 1-Cat`, `RKE_α` is the classical right Kan extension: a bicategorical right
extension of `F` along `L` is Kan iff its functor and counit form a right Kan extension.
Catalogue: ht-def-right-kan-extension. -/
theorem isKan_iff_isRightKanExtension (s : RightExtension K G) :
    Nonempty s.IsKan ↔ s.extension.toFunctor.IsRightKanExtension
      (s.counit.toNatTrans : K.toFunctor ⋙ s.extension.toFunctor ⟶ G.toFunctor) := by
  constructor
  · rintro ⟨kan⟩
    exact ⟨⟨(IsTerminal.isTerminalIffObj (rightExtensionEquivalence K G).functor s) kan⟩⟩
  · rintro ⟨⟨kan⟩⟩
    exact ⟨(IsTerminal.isTerminalIffObj (rightExtensionEquivalence K G).functor s).symm kan⟩

end Cat

end Bicategory

end CategoryTheory

end
