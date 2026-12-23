import Canon.FactorizationHomology.IntervalAlgebra
import Canon.FactorizationHomology.IntervalAlgebra.AssocRL
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.CoCartesian
import Mathlib.AlgebraicTopology.SimplicialObject.II
import Mathlib.CategoryTheory.Category.ULift

/-!
# The two-sided bar construction and the gaps of disc-like sets

A right module `M` and a left module `N` over an associative algebra `A` have a two-sided bar
construction, the simplicial object with the value `M ⊗ A ⊗ ⋯ ⊗ A ⊗ N`, with `a` copies of `A`, at
`[a]`.  The relative tensor product `M ⊗_A N` is its colimit.  The disc-like open subsets of
`[-1, 1]` that contain both end points index the same tensor products: a set with `a + 1` gaps
between its components stands for `[a]`.

## Main definitions

* `ComparisonTheorems.IntervalModules.IsBarConstruction q E S`: the simplicial object `S` is the two-sided
  bar construction of the two modules over one algebra that `E` consists of.
* `ComparisonTheorems.IntervalModules.IsRelativeTensorProduct q E X`: the object `X` is a relative tensor
  product of these modules.
* `ComparisonTheorems.IntervalModules.valueDiagram`: the diagram `U ↦ T(U)` of the values of a symmetric
  monoidal functor `T` on the disc-like open subsets.
* `ComparisonTheorems.IntervalModules.BothEnds`: the disc-like open subsets of `[-1, 1]` that contain both
  end points.
* `ComparisonTheorems.IntervalModules.gaps`: the functor from these to `Δᵒᵖ` that counts gaps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet Simplicial InfinityCat
  FactorizationHomology ComparisonTheorems.IntervalAlgebra

namespace ComparisonTheorems.IntervalModules

/-! ### The two-sided bar construction -/

/-- The colours of the family `(M, A, …, A, N)` with `a` copies of the algebra `A`: the colour of a
module that stands first in a product, `a` times that of the algebra, and that of a module that
stands last. -/
def barColour {a : ℕ} (i : Fin (a + 2)) : AssocRL.Colour :=
  if i = 0 then .L else if i = Fin.last (a + 1) then .R else .M

/-- The elements that `g` sends to `j`, in increasing order. -/
def sortedFibre {m n : ℕ} (g : Fin m → Fin n) (j : Fin n) : List (Fin m) :=
  (List.finRange m).filter (g · = j)

section Fibre

variable {l m n : ℕ}

/-- The elements of the list are those that `g` sends to `j`. -/
theorem mem_sortedFibre {g : Fin m → Fin n} {i : Fin m} {j : Fin n} :
    i ∈ sortedFibre g j ↔ g i = j := by
  simp [sortedFibre]

/-- The list is in increasing order. -/
theorem pairwise_sortedFibre (g : Fin m → Fin n) (j : Fin n) :
    (sortedFibre g j).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange m).filter _

/-- For the identity, the list at `j` consists of `j` alone. -/
theorem sortedFibre_id (j : Fin n) : sortedFibre id j = [j] :=
  (pairwise_sortedFibre _ _).eq_of_mem_iff (List.pairwise_singleton _ _) fun i => by
    rw [mem_sortedFibre, List.mem_singleton, id]

/-- The list of a composite joins the lists of the first map, as long as this map is monotone. -/
theorem sortedFibre_comp {g : Fin m → Fin n} (hg : Monotone g) (h : Fin n → Fin l) (k : Fin l) :
    sortedFibre (h ∘ g) k = (sortedFibre h k).flatMap (sortedFibre g) := by
  refine (pairwise_sortedFibre _ _).eq_of_mem_iff (List.pairwise_flatMap.2
    ⟨fun j _ => pairwise_sortedFibre _ j, (pairwise_sortedFibre h k).imp
      fun hj i hi i' hi' => ?_⟩) fun i => by simp [mem_sortedFibre]
  rw [mem_sortedFibre] at hi hi'
  subst hi hi'
  exact lt_of_not_ge fun h => hj.not_ge (hg h)

end Fibre

/-- Products of neighbouring factors are multimorphisms of `AssocRL`. -/
theorem isHom_bar {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1)) :
    AssocRL.Operators.IsHom (.of (barColour (a := a))) (.of.{u} (barColour (a := b)))
      (fun i => some (SimplexCategory.II.map' f i), sortedFibre (SimplexCategory.II.map' f)) := by
  refine fun j => ⟨(List.nodup_finRange _).filter _,
    fun i => mem_sortedFibre.trans Option.some_inj.symm, fun i hi => ?_⟩
  obtain rfl := mem_sortedFibre.1 hi
  change (barColour i = .M ∨ barColour i = barColour _) ∧ (barColour i = .L → _) ∧
    (barColour i = .R → _)
  have h₁ : ∀ n, Fin.last (n + 1) ≠ 0 := fun n => Fin.last_pos'.ne'
  rcases eq_or_ne i 0 with rfl | h₀
  · simp [barColour, sortedFibre, List.finRange_succ]
  rcases eq_or_ne i (Fin.last _) with rfl | h₂
  · simp [barColour, sortedFibre, List.finRange_succ_last, h₁]
  · simp [barColour, h₀, h₂]

/-- The functor from `Δᵒᵖ` to the category of operators of `AssocRL` that sends `[a]` to the colours
of the family `(M, A, …, A, N)` with `a` copies of `A`.  It sends a monotone map `f` from `[b]` to
`[a]` to products of neighbouring factors, in their order: the factor `i` becomes a part of the
factor whose number is the number of elements of `[b]` with a value below `i`. -/
def barFunctor : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ AssocRL.Operators.{u} where
  obj X := .of (barColour (a := (AsSmall.down.obj X).unop.len))
  map f := ⟨_, isHom_bar (AsSmall.down.map f).unop.toOrderHom⟩
  map_id _ := AssocRL.Operators.Hom.ext
    (funext fun i => congrArg some (SimplexCategory.II.map'_id i))
    (funext fun j => (congrArg (sortedFibre · j) (funext SimplexCategory.II.map'_id)).trans
      (sortedFibre_id j))
  map_comp f g :=
    have h := funext (SimplexCategory.II.map'_map' (AsSmall.down.map g).unop.toOrderHom
      (AsSmall.down.map f).unop.toOrderHom)
    AssocRL.Operators.Hom.ext (funext fun i => congrArg some (congrFun h i).symm) (funext fun k =>
      (congrArg (sortedFibre · k) h.symm).trans
        (sortedFibre_comp (SimplexCategory.II.monotone_map' _) (SimplexCategory.II.map' _) k))

/-- The simplicial object of `AssocRL` that consists of the colours of the families
`(M, A, …, A, N)`. -/
def barFamilies : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ assocRL.{u}.1 where
  app _ := ↾fun X => (barFunctor.mapComposableArrows _).obj X

/-- Let `E` be an algebra over `AssocRL` with values in a symmetric monoidal ∞-category `q`: an
associative algebra `A` with a unital right module `M` and a unital left module `N`.  The simplicial
object `S` is the *two-sided bar construction* `Bar(M, A, N)`.

The families `(M, A, …, A, N)` with `a` copies of `A` are values of `E`, and they form a simplicial
object of families.  There is a transformation from it to `S` whose components are coCartesian edges
over the maps to `{*, 1}` that send all points but the base point to `1`: it tensors the members of
each family.  So the value of `S` at `[a]` is `M ⊗ A ⊗ ⋯ ⊗ A ⊗ N`, the faces come from the actions
and from the multiplication of `A`, and the degeneracies from its unit.

See more: lurie-ha p.576 ; ayala-francis-factorization-homology p.17
Convention: a relation, since a coCartesian pushforward is unique up to equivalence only; for one-sided modules in a symmetric monoidal ∞-category, which are unital and given with their algebra by an algebra over `AssocRL`, as in the second source. -/
def IsBarConstruction {V : SSet.{u}} (q : V ⟶ NFin.{u}) (E : assocRL.{u}.1 ⟶ V)
    (S : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ (underlying q : SSet.{u})) : Prop :=
  InfinityCat.IsSymmetricMonoidal q ∧ IsOperadMap assocRL.2 q E ∧
    ∃ G : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⊗ Δ[1] ⟶ V,
      ι₀ ≫ G = barFamilies ≫ E ∧ ι₁ ≫ G = S ≫ (underlying q).ι ∧ ∀ I,
        let e := SSet.yonedaEquiv (lift (SSet.const I) (𝟙 Δ[1]) ≫ G)
        IsCoCartesianEdge q e ∧ ∃ n, q.app _ e = (NFin.fold n).edge

/-- Let `E` be an algebra over `AssocRL` with values in a symmetric monoidal ∞-category `q`: an
associative algebra `A` with a unital right module `M` and a unital left module `N`.  The object `X`
*is a relative tensor product* `M ⊗_A N` if it is a colimit of the two-sided bar construction
`Bar(M, A, N)`, its geometric realisation.

See more: lurie-classification-tft-cobordism-hypothesis p.88 ; bzbj-integrating-quantum-groups p.25
Convention: a relation, since a colimit is unique up to equivalence only; the colimit is not assumed to exist, and so goodness is not asked; the modules are unital and given with their algebra by an algebra over `AssocRL`. -/
def IsRelativeTensorProduct {V : SSet.{u}} (q : V ⟶ NFin.{u}) (E : assocRL.{u}.1 ⟶ V)
    (X : (underlying q : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ S, IsBarConstruction q E S ∧ ∃ h, ι₀ ≫ h = S ∧ IsColimitCocone h X

/-! ### Disc-like sets -/

/-- The *diagram `U ↦ T(U)`* of the values of the symmetric monoidal functor `T` on the disc-like
open subsets `U` of `J`, each taken as a family with one member, and on their inclusions.  Its index
is the ordinary category of these subsets, a partially ordered set, and it has values in the
underlying ∞-category of the symmetric monoidal ∞-category `q`.

See more: ayala-francis-factorization-homology p.14 ; ayala-francis-factorization-homology p.18 -/
noncomputable def valueDiagram {J : Set ℝ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    {T : (IntervalOp.{u} J).1 ⟶ V} (hT : IsSymMonFunctor (IntervalOp J).2 q T) :
    nerve (IntervalOp.Disc.{u} J) ⟶ (underlying q : SSet.{u + 1}) :=
  Subcomplex.lift (nerveMap (IntervalOp.Disc.single J) ≫ T) (range_le_fibre _ _ _
    (congrArg (nerveMap (IntervalOp.Disc.single J) ≫ ·) hT.1))

/-- The disc-like open subsets of `[-1, 1]` that *contain both end points*, the disjoint unions of
an interval `[-1, x)`, finitely many open intervals and an interval `(y, 1]`.

See more: ayala-francis-factorization-homology p.17 -/
abbrev BothEnds : ObjectProperty (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) :=
  IntervalOp.Disc.containsEnds

/-- The isomorphism between the two nerves of the opposite of the simplex category whose objects are
lifted to the universe `u`, with morphisms as they are and with morphisms lifted as well. -/
def simplexMap : NDelta.{u} 1 ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ) where
  app _ := ↾fun X => (Functor.mapComposableArrows
    { obj := fun I => AsSmall.up.obj (op (I.unop.shape 0))
      map := fun f => AsSmall.up.map (f.unop 0).op } _).obj X

/-- The functor that *counts gaps*: it sends a disc-like open subset `U` of `[-1, 1]` that contains
both end points to the linearly ordered set of the components of its complement, which is `[a]` for
`a + 1` gaps, and an inclusion `U ⊆ U'` to the map in the opposite direction that sends a gap of
`U'` to the gap of `U` around it.

See more: ayala-francis-factorization-homology p.17
Convention: on the ordinary category of these subsets, in which isotopy equivalences are not inverted, so that the functor is not an equivalence as in the source; it is given as a map of nerves. -/
noncomputable def gaps :
    nerve BothEnds.{u}.FullSubcategory ⟶ nerve (AsSmall.{u + 1} SimplexCategoryᵒᵖ) :=
  IntervalOp.Disc.gapsMap ≫ simplexMap

end ComparisonTheorems.IntervalModules
