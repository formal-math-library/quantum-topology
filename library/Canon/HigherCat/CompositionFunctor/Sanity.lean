import Canon.HigherCat.CompositionFunctor
import Canon.HigherCat.HoCat.Sanity
import Canon.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.BarComplete
import Canon.Lemmas.HigherCat.BarHom
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.Cylinder
import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.LevelComponents
import Canon.Lemmas.HigherCat.LoopingCell
import Canon.Lemmas.HigherCat.NerveComposition
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.ToConstGamma
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Tests of composition functors

* The homotopy category. Isomorphisms and the inclusion of the end of a cylinder, which is not
  an isomorphism for the point, are levelwise weak homotopy equivalences, and these have
  invertible classes; a map of simplicial sets, with discrete levels, is one exactly when it
  is bijective in every degree, so a map that is bijective on vertices only is not one. Between
  complete Segal spaces the class is the one inverted in the homotopy category of
  (∞,n)-categories.
* The recipe of the source. In a complete (n+1)-fold Segal space the Segal map on composition
  witnesses is a levelwise weak homotopy equivalence; the composition functor is the inverse of
  its class followed by the class of the face sending a triangle to its long edge, and there is
  exactly one over each triple of objects. The class of a map that sends the two short edges of
  every triangle to its long edge, on the nose or up to a simplicial homotopy, is the
  composition functor.
* Path components and the homotopy category. A composition functor sends, in every level, the
  component of the two sides of a composition witness to the component of its composite. It
  induces the composition of the homotopy category, the first arrow coming first, for which
  the identity arrows are units and which is associative.
* Nerves. The nerve of a category `C`, with discrete levels, has a composition functor exactly
  when every isomorphism of `C` is an identity arrow, and it is then the class of the
  composition of `C`. So the multiplication of natural numbers is the composition functor of
  the nerve of their multiplicative monoid; neither the class of the first projection nor that
  of the constant map at the identity arrow is one, and for two morphisms that do not commute
  the composition in the opposite order is not one. The nerve of the category with two objects
  and one arrow between any two of them, a Segal space that is not complete, has none.
* Levels. The double delooping of the natural numbers is a complete 2-fold Segal space, and its
  space of arrows is the delooping of the natural numbers; the classes of the two projections,
  which agree in the level of objects and differ in the level `(1)`, are not both composition
  functors.
* Homotopy. The constant simplicial space on the nerve of the category with two objects and one
  arrow between any two of them is a complete Segal space with weakly contractible spaces of
  arrows, and the class of every map between them is the composition functor.
-/

namespace HigherCat.CompositionFunctorSanity

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  NUpleSimplicialSpace

/-! ### Levelwise weak homotopy equivalences and the homotopy category -/

section Levelwise

variable {n : ℕ} {A B : NUpleSimplicialSpace.{u} n}

/-- Every isomorphism of n-uple simplicial spaces is a levelwise weak homotopy equivalence. -/
theorem levelwiseWeakEquivalences_of_isIso (f : A ⟶ B) [IsIso f] :
    NUpleSimplicialSpace.levelwiseWeakEquivalences n f := fun _ => isWeakEquivalence_of_isIso _

/-- The inclusion of an n-uple simplicial space at the end of its levelwise cylinder is a
levelwise weak homotopy equivalence. -/
theorem levelwiseWeakEquivalences_cylinderIncl (A : NUpleSimplicialSpace.{u} n) :
    NUpleSimplicialSpace.levelwiseWeakEquivalences n ((cylinderIncl n).app A) := fun k =>
  isWeakEquivalence_ι₁ (A.obj k)

/-- Not every levelwise weak homotopy equivalence is an isomorphism: the inclusion of the point
at the end `1` of its cylinder, the interval, is not one, since the vertex `0` of the interval
is not in its image. -/
theorem not_isIso_cylinderIncl_point :
    ¬ IsIso ((cylinderIncl 0).app ((Functor.const _).obj (Δ[0] : SSet.{u}))) := fun h₁ => by
  have h₂ : IsIso (((cylinderIncl 0).app ((Functor.const _).obj (Δ[0] : SSet.{u}))).app
      (op (zeroIndex 0))) := inferInstance
  have h₃ : IsIso ((SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]).app (op ⦋0⦌)) :=
    have : IsIso (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) := h₂
    inferInstance
  obtain ⟨a, ha⟩ := ((isIso_iff_bijective _).1 h₃).2
    (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0)
  have key : (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) =
      SSet.stdSimplex.obj₀Equiv.symm 0 := congrArg Prod.snd ha
  exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective key) (by decide)

/-- The class of a levelwise weak homotopy equivalence is an isomorphism of the homotopy
category. -/
theorem isIso_Q_map_of_levelwiseWeakEquivalences {f : A ⟶ B}
    (hf : NUpleSimplicialSpace.levelwiseWeakEquivalences n f) :
    IsIso ((NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.map f) :=
  (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q_inverts f hf

/-- A map of simplicial sets, viewed as a map of simplicial spaces with discrete levels, is a
levelwise weak homotopy equivalence exactly when it is bijective in every degree. -/
theorem levelwiseWeakEquivalences_discreteSpace_map_iff {K L : SSet.{u}} (f : K ⟶ L) :
    NUpleSimplicialSpace.levelwiseWeakEquivalences 1 (discreteSpace.map f) ↔
      ∀ m : SimplexCategoryᵒᵖ, Function.Bijective (f.app m) := by
  constructor
  · intro h m
    exact (isWeakEquivalence_discrete_map_iff _).1 (h (op fun _ => m.unop))
  · intro h k
    exact (isWeakEquivalence_discrete_map_iff _).2 (h (op (k.unop 0)))

/-- A weak homotopy equivalence in the level of objects alone is not enough. The map from the
nerve of the multiplicative monoid of natural numbers to the point, with discrete levels, is
bijective on vertices, but it is not a levelwise weak homotopy equivalence. -/
theorem not_levelwiseWeakEquivalences_discreteSpace_map_from :
    ¬ NUpleSimplicialSpace.levelwiseWeakEquivalences 1
      (discreteSpace.map (SSet.stdSimplex.isTerminalObj₀.from (nerve (SingleObj ℕ)))) := fun h =>
  not_injective_nerve_singleObj_from_app_one
    ((isWeakEquivalence_discrete_map_iff _).1 (h (op fun _ => ⦋1⦌))).1

/-- The levelwise weak homotopy equivalences between complete n-fold Segal spaces, which are
inverted in the homotopy category of (∞,n)-categories, are the maps of complete n-fold Segal
spaces that are levelwise weak homotopy equivalences of n-uple simplicial spaces. -/
theorem levelwiseWeakEquivalences_inftyNCat_iff {E E' : InftyNCat.{u} n} (f : E ⟶ E') :
    HigherCat.levelwiseWeakEquivalences n f ↔
      NUpleSimplicialSpace.levelwiseWeakEquivalences n f.hom :=
  ⟨fun h k => h k.unop, fun h k => h (op k)⟩

end Levelwise

/-! ### Complete Segal spaces and the recipe of the source -/

section Segal

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x y z : X.Obj}
  {c : (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj
      (X.homSpace x y ⊗ X.homSpace y z) ⟶
    (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj (X.homSpace x z)}

/-- Only a complete (n+1)-fold Segal space, the setting of the source, has composition
functors. -/
theorem isCompleteNFoldSegal_of_isCompositionFunctor (hc : X.IsCompositionFunctor x y z c) :
    IsCompleteNFoldSegal X :=
  hc.1

/-- The Segal map on composition witnesses is an equivalence for Segal spaces. If the levels
`X_{m, k}` of an (n+1)-uple simplicial space `X`, for a fixed multi-index `k` of the last `n`
indices, form a Segal space, then over every triple of objects the Segal map is a weak homotopy
equivalence in the level `k`. -/
theorem isWeakEquivalence_compEdges_app (k : (Fin n → SimplexCategory)ᵒᵖ)
    (h : IsSegalSpace (X.curry ⋙ (evaluation _ _).obj k)) (x y z : X.Obj) :
    IsWeakEquivalence ((X.compEdges x y z).app k) := by
  have := h.1 0
  have := h.1 1
  have := h.1 2
  have hw := h.isHomotopyPullback_δ.isWeakEquivalence_lift
  have key : IsWeakEquivalence
      (lift (compSpace.first (X.curry ⋙ (evaluation _ _).obj k)
          ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) x)
          ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) y)
          ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) z))
        (compSpace.second (X.curry ⋙ (evaluation _ _).obj k)
          ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) x)
          ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) y)
          ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) z))) :=
    isWeakEquivalence_lift_hoPullback_map_δ (X.curry ⋙ (evaluation _ _).obj k) hw _ _ _ _
  exact key

/-- In a complete (n+1)-fold Segal space the Segal map on composition witnesses is a levelwise
weak homotopy equivalence. -/
theorem levelwiseWeakEquivalences_compEdges (h : IsCompleteNFoldSegal X) (x y z : X.Obj) :
    NUpleSimplicialSpace.levelwiseWeakEquivalences n (X.compEdges x y z) := fun k =>
  isWeakEquivalence_compEdges_app k (h.1.1.isSegalSpace_curry_comp_evaluation k.unop) x y z

/-- The recipe of the source. The composition functor of a complete (n+1)-fold Segal space is
the inverse of the class of the Segal map, which is invertible in the homotopy category,
followed by the class of the map sending a composition witness to its composite arrow. -/
theorem isCompositionFunctor_iff_eq_inv_comp (h : IsCompleteNFoldSegal X) :
    X.IsCompositionFunctor x y z c ↔
      c = (Localization.isoOfHom (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q
          (NUpleSimplicialSpace.levelwiseWeakEquivalences n) (X.compEdges x y z)
          (levelwiseWeakEquivalences_compEdges h x y z)).inv ≫
        (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.map (X.compComposite x y z) := by
  rw [Iso.eq_inv_comp, Localization.isoOfHom_hom]
  exact and_iff_right h

/-- A complete (n+1)-fold Segal space has exactly one composition functor over each triple of
objects. -/
theorem existsUnique_isCompositionFunctor (h : IsCompleteNFoldSegal X) (x y z : X.Obj) :
    ∃! c, X.IsCompositionFunctor x y z c :=
  ⟨_, (isCompositionFunctor_iff_eq_inv_comp h).2 rfl,
    fun _ hc => (isCompositionFunctor_iff_eq_inv_comp h).1 hc⟩

/-- The class of a map of n-uple simplicial spaces that sends the two short edges of every
composition witness of a complete (n+1)-fold Segal space to its long edge is the composition
functor. -/
theorem isCompositionFunctor_Q_map_of_comp_eq (h : IsCompleteNFoldSegal X)
    (c₀ : X.homSpace x y ⊗ X.homSpace y z ⟶ X.homSpace x z)
    (hc₀ : X.compEdges x y z ≫ c₀ = X.compComposite x y z) :
    X.IsCompositionFunctor x y z
      ((NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.map c₀) :=
  ⟨h, by rw [← Functor.map_comp, hc₀]⟩

/-- The class of a map of n-uple simplicial spaces that sends the two short edges of every
composition witness of a complete (n+1)-fold Segal space to its long edge up to a simplicial
homotopy, a map `H` from the cylinder on the composition witnesses whose two ends are the Segal
map followed by the given map and the long edge, is the composition functor. -/
theorem isCompositionFunctor_Q_map_of_cylinder (h : IsCompleteNFoldSegal X)
    (c₀ : X.homSpace x y ⊗ X.homSpace y z ⟶ X.homSpace x z)
    (H : X.compSpace x y z ⊗ (Functor.const _).obj Δ[1] ⟶ X.homSpace x z)
    (h₀ : ∀ k, SSet.ι₀ ≫ H.app k = (X.compEdges x y z ≫ c₀).app k)
    (h₁ : ∀ k, SSet.ι₁ ≫ H.app k = (X.compComposite x y z).app k) :
    X.IsCompositionFunctor x y z
      ((NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.map c₀) :=
  ⟨h, by
    rw [← Functor.map_comp]
    exact Q_map_eq_of_cylinder _ (fun _ _ _ h => h) H h₀ h₁⟩

end Segal

/-! ### Path components and the homotopy category -/

section Components

variable {n : ℕ}

/-- The map of path components of the level `k` induced by a morphism of the homotopy category
of n-uple simplicial spaces. -/
noncomputable abbrev componentsMap (k : (Fin n → SimplexCategory)ᵒᵖ)
    {A B : NUpleSimplicialSpace.{u} n}
    (φ : (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj A ⟶
      (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj B) :
    SSet.π₀ (A.obj k) → SSet.π₀ (B.obj k) :=
  levelComponentsMap (NUpleSimplicialSpace.levelwiseWeakEquivalences n) (fun _ _ _ h => h) k φ

variable {X : NUpleSimplicialSpace.{u} (n + 1)} {x y z : X.Obj}
  {c : (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj
      (X.homSpace x y ⊗ X.homSpace y z) ⟶
    (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj (X.homSpace x z)}

/-- A composition functor sends, in every level, the path component of the two short edges of
a composition witness to the path component of its long edge. -/
theorem componentsMap_of_isCompositionFunctor (hc : X.IsCompositionFunctor x y z c)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (t : ((X.compSpace x y z).obj k) _⦋0⦌) :
    componentsMap k c (SSet.π₀.mk (((X.compFirst x y z).app k).app (op ⦋0⦌) t,
        ((X.compSecond x y z).app k).app (op ⦋0⦌) t)) =
      SSet.π₀.mk (((X.compComposite x y z).app k).app (op ⦋0⦌) t) := by
  have h := levelComponentsMap_comp (NUpleSimplicialSpace.levelwiseWeakEquivalences n)
    (fun _ _ _ h => h) k
    ((NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.map (X.compEdges x y z)) c
    (SSet.π₀.mk t)
  have h₁ := levelComponentsMap_Q_map (NUpleSimplicialSpace.levelwiseWeakEquivalences n)
    (fun _ _ _ h => h) k (X.compEdges x y z) (SSet.π₀.mk t)
  have h₂ := levelComponentsMap_Q_map (NUpleSimplicialSpace.levelwiseWeakEquivalences n)
    (fun _ _ _ h => h) k (X.compComposite x y z) (SSet.π₀.mk t)
  have h₃ := congrArg (fun φ => levelComponentsMap
    (NUpleSimplicialSpace.levelwiseWeakEquivalences n) (fun _ _ _ h => h) k φ (SSet.π₀.mk t)) hc.2
  exact ((congrArg (componentsMap k c) h₁).symm.trans h.symm).trans (h₃.trans h₂)

/-- A composition functor induces the composition of the homotopy category. If a composition
functor sends the path component of a pair of arrows `(f, g)` to the path component of an arrow
`m`, then the class of `m` is the composite of the classes of `f` and `g`, the first arrow
coming first. -/
theorem hoCat_homMk_of_componentsMap (hc : X.IsCompositionFunctor x y z c)
    (f : (X.homSpace x y).Obj) (g : (X.homSpace y z).Obj) (m : (X.homSpace x z).Obj)
    (hm : componentsMap (op (zeroIndex n)) c (SSet.π₀.mk (f, g)) = SSet.π₀.mk m) :
    hoCat.homMk m = hoCat.homMk f ≫ hoCat.homMk g := by
  have h : IsSegalSpace X.zeroSlice := hc.1.1.1.isSegalSpace_curry_comp_evaluation (zeroIndex n)
  obtain ⟨w, ⟨t, h1, h2, -⟩, -⟩ := existsUnique_isComposite_of_isSegalSpace X.zeroSlice h
    (x := X.objZero x) (y := X.objZero y) (z := X.objZero z) (SSet.π₀.mk f) (SSet.π₀.mk g)
  have h1' : SSet.π₀.mk (objMap (X.compFirst x y z) t) = SSet.π₀.mk f := h1
  have h2' : SSet.π₀.mk (objMap (X.compSecond x y z) t) = SSet.π₀.mk g := h2
  have e : SSet.π₀.mk (X := (X.homSpace x y).obj (op (zeroIndex n)) ⊗
        (X.homSpace y z).obj (op (zeroIndex n)))
      (objMap (X.compFirst x y z) t, objMap (X.compSecond x y z) t) = SSet.π₀.mk (f, g) :=
    π₀_mk_prod_eq h1' h2'
  have e' : SSet.π₀.mk (objMap (X.compComposite x y z) t) = SSet.π₀.mk m :=
    (componentsMap_of_isCompositionFunctor hc (op (zeroIndex n)) t).symm.trans
      ((congrArg (componentsMap (op (zeroIndex n)) c) e).trans hm)
  exact (HoCatSanity.hoCat.homMk_comp_of_isComposite X f g m ⟨t, h1, h2, e'⟩).symm

/-- Unitality on the left, in the homotopy category: if a composition functor sends the path
component of the identity arrow of `x` and an arrow `f` from `x` to `y` to the path component
of an arrow `m`, then `m` has the class of `f`. -/
theorem hoCat_homMk_of_componentsMap_idHom_left
    {c : (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj
        (X.homSpace x x ⊗ X.homSpace x y) ⟶
      (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj (X.homSpace x y)}
    (hc : X.IsCompositionFunctor x x y c) (f m : (X.homSpace x y).Obj)
    (hm : componentsMap (op (zeroIndex n)) c (SSet.π₀.mk (X.idHom x, f)) = SSet.π₀.mk m) :
    hoCat.homMk m = hoCat.homMk f := by
  rw [hoCat_homMk_of_componentsMap hc _ _ _ hm, hoCat.homMk_idHom, Category.id_comp]

/-- Unitality on the right, in the homotopy category: if a composition functor sends the path
component of an arrow `f` from `x` to `y` and the identity arrow of `y` to the path component
of an arrow `m`, then `m` has the class of `f`. -/
theorem hoCat_homMk_of_componentsMap_idHom_right
    {c : (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj
        (X.homSpace x y ⊗ X.homSpace y y) ⟶
      (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj (X.homSpace x y)}
    (hc : X.IsCompositionFunctor x y y c) (f m : (X.homSpace x y).Obj)
    (hm : componentsMap (op (zeroIndex n)) c (SSet.π₀.mk (f, X.idHom y)) = SSet.π₀.mk m) :
    hoCat.homMk m = hoCat.homMk f := by
  rw [hoCat_homMk_of_componentsMap hc _ _ _ hm, hoCat.homMk_idHom, Category.comp_id]

/-- Associativity, in the homotopy category: if composition functors send the path components
of the pairs `(f, g)`, `(m₁, k)`, `(g, k)` and `(f, m₃)` to those of `m₁`, `m₂`, `m₃` and `m₄`,
so that `m₂` composes `f` with `g` first and `m₄` composes `g` with `k` first, then `m₂` and
`m₄` have the same class. -/
theorem hoCat_homMk_assoc_of_componentsMap {w : X.Obj}
    {c₁ : (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj
        (X.homSpace x y ⊗ X.homSpace y z) ⟶
      (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj (X.homSpace x z)}
    {c₂ : (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj
        (X.homSpace x z ⊗ X.homSpace z w) ⟶
      (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj (X.homSpace x w)}
    {c₃ : (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj
        (X.homSpace y z ⊗ X.homSpace z w) ⟶
      (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj (X.homSpace y w)}
    {c₄ : (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj
        (X.homSpace x y ⊗ X.homSpace y w) ⟶
      (NUpleSimplicialSpace.levelwiseWeakEquivalences n).Q.obj (X.homSpace x w)}
    (h₁ : X.IsCompositionFunctor x y z c₁) (h₂ : X.IsCompositionFunctor x z w c₂)
    (h₃ : X.IsCompositionFunctor y z w c₃) (h₄ : X.IsCompositionFunctor x y w c₄)
    (f : (X.homSpace x y).Obj) (g : (X.homSpace y z).Obj) (k : (X.homSpace z w).Obj)
    (m₁ : (X.homSpace x z).Obj) (m₂ : (X.homSpace x w).Obj) (m₃ : (X.homSpace y w).Obj)
    (m₄ : (X.homSpace x w).Obj)
    (e₁ : componentsMap (op (zeroIndex n)) c₁ (SSet.π₀.mk (f, g)) = SSet.π₀.mk m₁)
    (e₂ : componentsMap (op (zeroIndex n)) c₂ (SSet.π₀.mk (m₁, k)) = SSet.π₀.mk m₂)
    (e₃ : componentsMap (op (zeroIndex n)) c₃ (SSet.π₀.mk (g, k)) = SSet.π₀.mk m₃)
    (e₄ : componentsMap (op (zeroIndex n)) c₄ (SSet.π₀.mk (f, m₃)) = SSet.π₀.mk m₄) :
    hoCat.homMk m₂ = hoCat.homMk m₄ := by
  rw [hoCat_homMk_of_componentsMap h₂ _ _ _ e₂, hoCat_homMk_of_componentsMap h₁ _ _ _ e₁,
    hoCat_homMk_of_componentsMap h₄ _ _ _ e₄, hoCat_homMk_of_componentsMap h₃ _ _ _ e₃,
    Category.assoc]

end Components

/-! ### The nerve of a category -/

section Nerve

variable {C : Type u} [Category.{v} C]

/-- If every isomorphism of a category `C` is an identity arrow, so that its nerve, viewed as a
simplicial space with discrete levels, is a complete Segal space, then the class of the
composition of `C` is the composition functor of the nerve. -/
theorem isCompositionFunctor_Q_map_nerveComp
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) (x y z : C) :
    (discreteSpace.obj (nerve C)).IsCompositionFunctor (nerveEquiv.symm x) (nerveEquiv.symm y)
      (nerveEquiv.symm z)
      ((NUpleSimplicialSpace.levelwiseWeakEquivalences 0).Q.map
        (discreteSpace.nerveComp x y z)) :=
  isCompositionFunctor_Q_map_of_comp_eq ((discreteSpace.isCompleteNFoldSegal_nerve_iff C).2 hC) _
    (discreteSpace.lift_compFirst_compSecond_comp_nerveComp x y z)

variable {x y z : C}

/-- The nerve of a category `C`, viewed as a simplicial space with discrete levels, has a
composition functor exactly when every isomorphism of `C` is an identity arrow, and the
composition functor is then the class of the composition of `C`, and nothing else. -/
theorem isCompositionFunctor_nerve_iff
    {c : (NUpleSimplicialSpace.levelwiseWeakEquivalences 0).Q.obj
        ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y) ⊗
          (discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm y) (nerveEquiv.symm z)) ⟶
      (NUpleSimplicialSpace.levelwiseWeakEquivalences 0).Q.obj
        ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm z))} :
    (discreteSpace.obj (nerve C)).IsCompositionFunctor (nerveEquiv.symm x) (nerveEquiv.symm y)
        (nerveEquiv.symm z) c ↔
      (∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) ∧
        c = (NUpleSimplicialSpace.levelwiseWeakEquivalences 0).Q.map
          (discreteSpace.nerveComp x y z) := by
  constructor
  · intro hc
    have hC := (discreteSpace.isCompleteNFoldSegal_nerve_iff C).1 hc.1
    exact ⟨hC, (existsUnique_isCompositionFunctor hc.1 _ _ _).unique hc
      (isCompositionFunctor_Q_map_nerveComp hC x y z)⟩
  · rintro ⟨hC, rfl⟩
    exact isCompositionFunctor_Q_map_nerveComp hC x y z

/-- If the class of a map of the spaces of arrows of the nerve of a category is a composition
functor, then the map sends a pair of arrows to the arrow of the composite of their morphisms,
the first arrow coming first. -/
theorem nerveHomEquiv_objMap
    {c₀ : (discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y) ⊗
        (discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm y) (nerveEquiv.symm z) ⟶
      (discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm z)}
    (hc : (discreteSpace.obj (nerve C)).IsCompositionFunctor (nerveEquiv.symm x)
      (nerveEquiv.symm y) (nerveEquiv.symm z)
      ((NUpleSimplicialSpace.levelwiseWeakEquivalences 0).Q.map c₀))
    (f : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj)
    (g : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm y) (nerveEquiv.symm z)).Obj) :
    discreteSpace.nerveHomEquiv x z (objMap c₀ (f, g)) =
      discreteSpace.nerveHomEquiv x y f ≫ discreteSpace.nerveHomEquiv y z g := by
  obtain ⟨t, h₁, h₂, h₃⟩ := (discreteSpace.nerve_exists_comp_iff f g
    ((discreteSpace.nerveHomEquiv x z).symm
      (discreteSpace.nerveHomEquiv x y f ≫ discreteSpace.nerveHomEquiv y z g))).2
    (by rw [Equiv.apply_symm_apply])
  have e : SSet.π₀.mk (X := ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x)
        (nerveEquiv.symm y)).obj (op (zeroIndex 0)) ⊗
        ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm y)
          (nerveEquiv.symm z)).obj (op (zeroIndex 0)))
      (objMap ((discreteSpace.obj (nerve C)).compFirst _ _ _) t,
        objMap ((discreteSpace.obj (nerve C)).compSecond _ _ _) t) = SSet.π₀.mk (f, g) :=
    π₀_mk_prod_eq h₁ h₂
  have e' : SSet.π₀.mk (objMap c₀ (objMap ((discreteSpace.obj (nerve C)).compFirst _ _ _) t,
      objMap ((discreteSpace.obj (nerve C)).compSecond _ _ _) t)) =
      SSet.π₀.mk (objMap c₀ (f, g)) :=
    congrArg (SSet.mapπ₀ (c₀.app (op (zeroIndex 0)))) e
  have e₀ := (levelComponentsMap_Q_map (NUpleSimplicialSpace.levelwiseWeakEquivalences 0)
    (fun _ _ _ h => h) (op (zeroIndex 0)) c₀ _).symm.trans
    (componentsMap_of_isCompositionFunctor hc (op (zeroIndex 0)) t)
  have key := (discreteSpace.nerve_π₀_mk_eq_iff _ _).1 ((e'.symm.trans e₀).trans h₃)
  rwa [Equiv.apply_symm_apply] at key

/-- The multiplication of natural numbers is a composition functor: the nerve of the
multiplicative monoid of natural numbers, as a category with one object, is with discrete
levels a complete Segal space, since the only invertible natural number is `1`, and the class
of its composition is the composition functor. -/
theorem isCompositionFunctor_Q_map_nerveComp_singleObj_nat :
    (discreteSpace.obj (nerve (SingleObj ℕ))).IsCompositionFunctor
      (nerveEquiv.symm (SingleObj.star ℕ)) (nerveEquiv.symm (SingleObj.star ℕ))
      (nerveEquiv.symm (SingleObj.star ℕ))
      ((NUpleSimplicialSpace.levelwiseWeakEquivalences 0).Q.map
        (discreteSpace.nerveComp (SingleObj.star ℕ) (SingleObj.star ℕ) (SingleObj.star ℕ))) :=
  isCompositionFunctor_Q_map_of_comp_eq discreteSpace.isCompleteNFoldSegal_nerve_singleObj_nat _
    (discreteSpace.lift_compFirst_compSecond_comp_nerveComp _ _ _)

/-- For the multiplicative monoid of natural numbers, as a category with one object, the class
of the first projection of the product of the space of arrows with itself is not a composition
functor: the composite of `1` and `2` is not `1`. -/
theorem not_isCompositionFunctor_Q_map_fst :
    ¬ (discreteSpace.obj (nerve (SingleObj ℕ))).IsCompositionFunctor
      (nerveEquiv.symm (SingleObj.star ℕ)) (nerveEquiv.symm (SingleObj.star ℕ))
      (nerveEquiv.symm (SingleObj.star ℕ))
      ((NUpleSimplicialSpace.levelwiseWeakEquivalences 0).Q.map (fst _ _)) := fun h => by
  obtain ⟨f, g, hne⟩ := discreteSpace.exists_nerveHomEquiv_objMap_fst_ne
  exact hne (nerveHomEquiv_objMap h f g)

/-- For the multiplicative monoid of natural numbers, as a category with one object, the class
of the constant map at the identity arrow is not a composition functor, although it is the
class of a map into the composition witnesses, the constant map at the degenerate witness,
followed by the long edge: the composite of `1` and `2` is not `1`. -/
theorem not_isCompositionFunctor_Q_map_const_idHom :
    ¬ (discreteSpace.obj (nerve (SingleObj ℕ))).IsCompositionFunctor
      (nerveEquiv.symm (SingleObj.star ℕ)) (nerveEquiv.symm (SingleObj.star ℕ))
      (nerveEquiv.symm (SingleObj.star ℕ))
      ((NUpleSimplicialSpace.levelwiseWeakEquivalences 0).Q.map
        (homMkZero (SSet.const ((discreteSpace.obj (nerve (SingleObj ℕ))).idHom
          (nerveEquiv.symm (SingleObj.star ℕ)))))) := fun h => by
  obtain ⟨f, g, hne⟩ := discreteSpace.exists_nerveHomEquiv_objMap_const_ne
  exact hne (nerveHomEquiv_objMap h f g)

/-- The order of composition. For two endomorphisms `f` and `g` of an object that do not
commute, the class of the composition in the opposite order, the composition of the nerve after
the exchange of the two factors, is not a composition functor. -/
theorem not_isCompositionFunctor_Q_map_swap_comp_nerveComp {x : C} {f g : x ⟶ x}
    (h : f ≫ g ≠ g ≫ f) :
    ¬ (discreteSpace.obj (nerve C)).IsCompositionFunctor (nerveEquiv.symm x) (nerveEquiv.symm x)
      (nerveEquiv.symm x)
      ((NUpleSimplicialSpace.levelwiseWeakEquivalences 0).Q.map
        (lift (snd _ _) (fst _ _) ≫ discreteSpace.nerveComp x x x)) := fun hc => by
  have e := nerveHomEquiv_objMap hc ((discreteSpace.nerveHomEquiv x x).symm f)
    ((discreteSpace.nerveHomEquiv x x).symm g)
  have e' := discreteSpace.nerveHomEquiv_nerveComp x x x
    ((discreteSpace.nerveHomEquiv x x).symm g) ((discreteSpace.nerveHomEquiv x x).symm f)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e e'
  exact h (e.symm.trans e')

/-- Completeness is part of the notion. The nerve of the category with two objects and exactly
one arrow between any two of them is, with discrete levels, a Segal space that is not complete:
its two objects are isomorphic and different. It has no composition functor, although the class
of its composition sends the two short edges of every composition witness to its long edge. -/
theorem not_isCompositionFunctor_nerve_codiscrete (x y z : Codiscrete Bool)
    (c : (NUpleSimplicialSpace.levelwiseWeakEquivalences 0).Q.obj
        ((discreteSpace.obj (nerve (Codiscrete Bool))).homSpace (nerveEquiv.symm x)
            (nerveEquiv.symm y) ⊗
          (discreteSpace.obj (nerve (Codiscrete Bool))).homSpace (nerveEquiv.symm y)
            (nerveEquiv.symm z)) ⟶
      (NUpleSimplicialSpace.levelwiseWeakEquivalences 0).Q.obj
        ((discreteSpace.obj (nerve (Codiscrete Bool))).homSpace (nerveEquiv.symm x)
          (nerveEquiv.symm z))) :
    ¬ (discreteSpace.obj (nerve (Codiscrete Bool))).IsCompositionFunctor (nerveEquiv.symm x)
      (nerveEquiv.symm y) (nerveEquiv.symm z) c := fun hc => by
  obtain ⟨h, -⟩ := (isCompositionFunctor_nerve_iff.1 hc).1 (Codiscrete.mk false)
    (Codiscrete.mk true) (Codiscrete.iso _ _).hom inferInstance
  exact Bool.false_ne_true (congrArg Codiscrete.as h)

end Nerve

/-! ### The double delooping of the natural numbers -/

section Delooping

/-- The double delooping of the natural numbers, a complete 2-fold Segal space, has exactly one
composition functor at its object. -/
theorem existsUnique_isCompositionFunctor_bar (x : (bar 2 ℕ).Obj) :
    ∃! c, (bar 2 ℕ).IsCompositionFunctor x x x c :=
  existsUnique_isCompositionFunctor
    (bar_isCompleteNFoldSegal fun _ _ h => Nat.eq_zero_of_add_eq_zero_right h) x x x

/-- The levels other than the level of objects matter. In the double delooping of the natural
numbers, whose space of arrows from the object to itself is the delooping of the natural
numbers, the classes of the two projections are not both composition functors: the composition
functor is unique, and the two projections differ in the level `(1)`, the natural numbers,
although they agree in the level `(0)`, a point. -/
theorem not_isCompositionFunctor_Q_map_fst_and_Q_map_snd_bar (x : (bar 2 ℕ).Obj) :
    ¬ ((bar 2 ℕ).IsCompositionFunctor x x x
          ((NUpleSimplicialSpace.levelwiseWeakEquivalences 1).Q.map (fst _ _)) ∧
        (bar 2 ℕ).IsCompositionFunctor x x x
          ((NUpleSimplicialSpace.levelwiseWeakEquivalences 1).Q.map (snd _ _))) := by
  rintro ⟨h₁, h₂⟩
  have e := (existsUnique_isCompositionFunctor_bar x).unique h₁ h₂
  let a : (((bar 2 ℕ).homSpace x x).obj (op fun _ => ⦋1⦌)) _⦋0⦌ :=
    ((barHomIso ℕ x x).inv.app (op fun _ => ⦋1⦌)).app (op ⦋0⦌) (barSet.ofCube ℕ 0)
  let b : (((bar 2 ℕ).homSpace x x).obj (op fun _ => ⦋1⦌)) _⦋0⦌ :=
    ((barHomIso ℕ x x).inv.app (op fun _ => ⦋1⦌)).app (op ⦋0⦌) (barSet.ofCube ℕ 1)
  have e' := congrArg (fun φ => componentsMap (op fun _ => ⦋1⦌) φ (SSet.π₀.mk (a, b))) e
  have hf := levelComponentsMap_Q_map (NUpleSimplicialSpace.levelwiseWeakEquivalences 1)
    (fun _ _ _ h => h) (op fun _ => ⦋1⦌)
    (fst ((bar 2 ℕ).homSpace x x) ((bar 2 ℕ).homSpace x x)) (SSet.π₀.mk (a, b))
  have hs := levelComponentsMap_Q_map (NUpleSimplicialSpace.levelwiseWeakEquivalences 1)
    (fun _ _ _ h => h) (op fun _ => ⦋1⦌)
    (snd ((bar 2 ℕ).homSpace x x) ((bar 2 ℕ).homSpace x x)) (SSet.π₀.mk (a, b))
  have e'' : SSet.π₀.mk a = SSet.π₀.mk b := hf.symm.trans (e'.trans hs)
  have e₃ := congrArg (SSet.mapπ₀ ((barHomIso ℕ x x).hom.app (op fun _ => ⦋1⦌))) e''
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e₃
  have ha : ((barHomIso ℕ x x).hom.app (op fun _ => ⦋1⦌)).app (op ⦋0⦌) a = barSet.ofCube ℕ 0 :=
    congrArg (fun φ : (bar 1 ℕ).obj (op fun _ => ⦋1⦌) ⟶ (bar 1 ℕ).obj (op fun _ => ⦋1⦌) =>
      φ.app (op ⦋0⦌) (barSet.ofCube ℕ 0)) ((barHomIso ℕ x x).inv_hom_id_app _)
  have hb : ((barHomIso ℕ x x).hom.app (op fun _ => ⦋1⦌)).app (op ⦋0⦌) b = barSet.ofCube ℕ 1 :=
    congrArg (fun φ : (bar 1 ℕ).obj (op fun _ => ⦋1⦌) ⟶ (bar 1 ℕ).obj (op fun _ => ⦋1⦌) =>
      φ.app (op ⦋0⦌) (barSet.ofCube ℕ 1)) ((barHomIso ℕ x x).inv_hom_id_app _)
  rw [ha, hb] at e₃
  have e₄ : barSet.ofCube (k := 1) ℕ 0 = barSet.ofCube ℕ 1 := congrArg (π₀DiscreteEquiv _) e₃
  exact absurd (congrArg (barSet.cubeEquiv ℕ) e₄) (by decide)

end Delooping

/-! ### A complete Segal space with contractible spaces of arrows -/

section Contractible

/-- The composition functor is a morphism of the homotopy category, not a map. The constant
simplicial space on the nerve of the category with two objects and exactly one arrow between
any two of them is a complete Segal space, and its spaces of arrows are weakly contractible
without being points; so the class of every map from the product of two of them to a third is
the composition functor, also that of a constant map, which does not send the two short edges
of every composition witness to its long edge. -/
theorem isCompositionFunctor_Q_map_const_nerve_codiscrete
    (x y z : (NUpleSimplicialSpace.const 1 (nerve (Codiscrete Bool))).Obj)
    (c₀ : (NUpleSimplicialSpace.const 1 (nerve (Codiscrete Bool))).homSpace x y ⊗
        (NUpleSimplicialSpace.const 1 (nerve (Codiscrete Bool))).homSpace y z ⟶
      (NUpleSimplicialSpace.const 1 (nerve (Codiscrete Bool))).homSpace x z) :
    (NUpleSimplicialSpace.const 1 (nerve (Codiscrete Bool))).IsCompositionFunctor x y z
      ((NUpleSimplicialSpace.levelwiseWeakEquivalences 0).Q.map c₀) := by
  have hK := kanComplex_nerve_codiscrete Bool
  have h0 : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve (Codiscrete Bool))) :=
    isWeakEquivalence_of_contraction _ _ (nerveCodiscreteContraction Bool true _)
  have : IsIso (toUnit (Δ[0] : SSet.{0})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  have h1 : IsWeakEquivalence (toUnit (nerve (Codiscrete Bool))) := by
    rw [toUnit_unique (toUnit (nerve (Codiscrete Bool)))
      (SSet.stdSimplex.isTerminalObj₀.from (nerve (Codiscrete Bool)) ≫ toUnit Δ[0])]
    exact h0.comp (isWeakEquivalence_of_isIso _)
  have hw : NUpleSimplicialSpace.levelwiseWeakEquivalences 0
      (toUnit ((NUpleSimplicialSpace.const 1 (nerve (Codiscrete Bool))).homSpace x z)) :=
    fun k => isWeakEquivalence_toUnit_homSpace_obj (fun _ => hK) x z k.unop h1 h1
  have := (NUpleSimplicialSpace.levelwiseWeakEquivalences 0).Q_inverts _ hw
  refine ⟨isCompleteNFoldSegal_const_of_kanComplex 1 _, ?_⟩
  rw [← Functor.map_comp, ← cancel_mono ((NUpleSimplicialSpace.levelwiseWeakEquivalences 0).Q.map
    (toUnit ((NUpleSimplicialSpace.const 1 (nerve (Codiscrete Bool))).homSpace x z))),
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (toUnit_unique _ _)

end Contractible

end HigherCat.CompositionFunctorSanity
