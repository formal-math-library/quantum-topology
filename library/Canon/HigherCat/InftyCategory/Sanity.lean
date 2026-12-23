import Canon.HigherCat.InftyCategory
import Canon.Bordism.Higher.Bord
import Canon.Geometry.Manifold.Bordism.SmoothCob
import Canon.HigherCat.ArrowSpace.Sanity
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.Hybrid.Sanity
import Canon.HigherCat.NFold.Sanity
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Complete
import Canon.Lemmas.CobordismProgram.HalfDualizable.ClassificationComplete
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.ChainSpaceOne
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# Tests of `(∞, n)`-categories

* An `(∞, n)`-category is a complete n-fold Segal space; with at least one direction this is an
  n-fold Segal space that is complete in every direction, and an `(∞, n + 1)`-category is a
  simplicial object in `(∞, n)`-categories. With one direction these are Rezk's complete Segal
  spaces, and with none the Kan complexes.
* Examples: the nerve of a category is an `(∞, 1)`-category exactly when its only isomorphisms
  are identities, so the nerve of a partial order is one; a space, as a constant diagram, is an
  `(∞, n)`-category exactly when it is a Kan complex; the chains of bimodules between
  semilattices form an `(∞, 2)`-category. Every category, such as that of closed oriented manifolds
  and the classes of their cobordisms, is an `(∞, 1)`-category through its classification diagram.
  So are the bordisms embedded in `ℝ^r × ℝ`, with discrete levels. The `n`-dimensional bordisms of
  Calaque and Scheimbauer form an `(∞, n)`-category; that there is one for `n ≥ 1` is
  `FurtherNotions.exists_bord`, which rests on the proofs about bordisms and so stands with them, in
  `Canon.Bridge.Proofs.HigherBord.BordismCategories`.
* Non-examples, one for each clause: the nerve of the category with two isomorphic objects is
  a Segal space that is not complete; the double delooping of a commutative group is complete in
  its first direction and not in its second; the diagram `(k, l) ↦ N(0 < 1)_l` is complete in both
  directions and not globular; the inner horn is not a Segal space; the interval, as a constant
  diagram, has a level that is not a Kan complex.
* Properties: the arrows between two objects of an `(∞, n + 1)`-category form an
  `(∞, n)`-category, products of `(∞, n)`-categories are `(∞, n)`-categories, the
  `(∞, n)`-categories are the n-fold Segal spaces that are their own completion, and they are
  the 0-hybrid n-fold Segal spaces.
-/

namespace HigherCat

universe v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace MonoidalCategory
  CartesianMonoidalCategory

variable {n : ℕ}

/-! ### The form of the definition -/

/-- An `(∞, n)`-category is a complete n-fold Segal space. -/
theorem isInftyNCategory_iff_isCompleteNFoldSegal (X : NUpleSimplicialSpace.{u} n) :
    IsInftyNCategory X ↔ IsCompleteNFoldSegal X :=
  Iff.rfl

/-- With at least one direction, an `(∞, n)`-category is an n-fold Segal space that satisfies
the completeness condition in every direction: its levels are then Kan complexes. -/
theorem isInftyNCategory_succ_iff (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsInftyNCategory X ↔ IsNFoldSegal X ∧ ∀ i, SatisfiesCSS X i :=
  isCompleteNFoldSegal_succ_iff X

/-- Without any direction, an `(∞, 0)`-category is a Kan complex. -/
theorem isInftyNCategory_zero_iff (X : NUpleSimplicialSpace.{u} 0) :
    IsInftyNCategory X ↔ SSet.KanComplex (X.obj (op fun _ => ⦋0⦌)) :=
  isCompleteNFoldSegal_zero_iff X

/-- With one direction, the `(∞, 1)`-categories are the complete Segal spaces. -/
theorem isInftyNCategory_ofSimplicial_iff (X : SimplicialObject SSet.{u}) :
    IsInftyNCategory (ofSimplicial.obj X) ↔ IsCompleteSegalSpace X :=
  isCompleteNFoldSegal_ofSimplicial_iff X

/-- The iterative form: an `(∞, n + 1)`-category is an (n+1)-fold Segal space `X` such that
every `k ↦ X_{a, k}` is an `(∞, n)`-category and the simplicial space `a ↦ X_{a, 0, …, 0}` is a
complete Segal space. -/
theorem isInftyNCategory_succ_iff_atFirstIndex (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsInftyNCategory X ↔
      IsNFoldSegal X ∧ (∀ a : SimplexCategory, IsInftyNCategory (atFirstIndex X a)) ∧
        IsCompleteSegalSpace (X.slice 0 fun _ => ⦋0⦌) :=
  isCompleteNFoldSegal_succ_iff_atFirstIndex X

/-! ### Examples -/

/-- The nerve of a category, with discrete levels, is an `(∞, 1)`-category exactly when every
isomorphism of the category is an identity arrow. -/
theorem isInftyNCategory_nerve_iff (C : Type u) [Category.{v} C] :
    IsInftyNCategory (ofSimplicial.obj (nerve C ⋙ discrete)) ↔
      ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h :=
  (isCompleteNFoldSegal_ofSimplicial_iff _).trans (isCompleteSegalSpace_nerve_comp_discrete_iff C)

/-- The nerve of a partially ordered set is an `(∞, 1)`-category. -/
theorem isInftyNCategory_nerve_of_partialOrder (P : Type u) [PartialOrder P] :
    IsInftyNCategory (ofSimplicial.obj (nerve P ⋙ discrete)) :=
  (isCompleteNFoldSegal_ofSimplicial_iff _).2
    (isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder P)

/-- A simplicial set, as a constant diagram, is an `(∞, n)`-category exactly when it is a Kan
complex: the spaces are the `(∞, n)`-categories all of whose morphisms are invertible. -/
theorem isInftyNCategory_const_iff (n : ℕ) (K : SSet.{u}) :
    IsInftyNCategory (NUpleSimplicialSpace.const n K) ↔ SSet.KanComplex K :=
  ⟨fun h => h.2.1 (zeroIndex n), fun h => haveI := h; isCompleteNFoldSegal_const_of_kanComplex n K⟩

/-- The chains of composite monotone predicates for one tensor product, which are the chains of
bimodules between algebras in the truth values, form an `(∞, 2)`-category. -/
theorem isInftyNCategory_underlyingSegal_chainSpace_one :
    IsInftyNCategory ((underlyingSegal 2).obj (InfinityCat.PropFam.chainSpace.{u} 1)) :=
  InfinityCat.PropFam.isCompleteNFoldSegal_underlyingSegal_chainSpace_one

/-! ### Non-examples -/

/-- Completeness is needed: the nerve of the category with two objects and exactly one arrow
between any two of them is a 1-fold Segal space with Kan levels and not an `(∞, 1)`-category,
because its two objects are isomorphic and different. -/
theorem not_isInftyNCategory_nerve_codiscrete_bool :
    ¬ IsInftyNCategory (ofSimplicial.obj (nerve (Codiscrete Bool) ⋙ discrete)) :=
  fun h => not_isCompleteSegalSpace_nerve_comp_discrete_codiscrete_bool
    ((isCompleteNFoldSegal_ofSimplicial_iff _).1 h)

/-- Completeness is needed for the morphisms of every dimension: the double delooping of a
non-trivial commutative group has one object, one 1-morphism and the elements of the group as
2-morphisms. All of these are invertible and only the zero is an identity, so it is not an
`(∞, 2)`-category, although its single object and 1-morphism leave nothing to ask of the first
direction. -/
theorem not_isInftyNCategory_bar_two (G : Type u) [AddCommGroup G] [Nontrivial G] :
    ¬ IsInftyNCategory (bar 2 G) := fun h =>
  not_isCompleteSegalSpace_bar_slice G 1 (zeroAfter 1 fun _ => ⦋1⦌)
    (fun j hj => by fin_cases j <;> simp_all [zeroAfter]) (h.2.2 1 fun _ => ⦋1⦌)

/-- Globularity is needed: the diagram `(k, l) ↦ N(0 < 1)_l` satisfies the Segal condition and
the completeness condition in both directions, and it is not an `(∞, 2)`-category, because
behind a `0` in the first direction it is not essentially constant. -/
theorem not_isInftyNCategory_vertical_nerve_fin_two :
    ¬ IsInftyNCategory (vertical (nerve (Fin 2) ⋙ discrete)) :=
  fun h => not_isNFoldSegal_secondDirection_nerve_fin_two h.1

/-- The Segal condition is needed: the inner horn `Λ[2, 1]`, two composable arrows without a
composite, is not an `(∞, 1)`-category. -/
theorem not_isInftyNCategory_horn :
    ¬ IsInftyNCategory (ofSimplicial.obj ((Λ[2, 1] : SSet.{u}) ⋙ discrete)) :=
  fun h => not_isNUpleSegal_horn h.1.1

/-- The levels are Kan complexes: the simplicial interval, as a constant diagram, is not an
`(∞, n)`-category. -/
theorem not_isInftyNCategory_const_stdSimplex_one (n : ℕ) :
    ¬ IsInftyNCategory (NUpleSimplicialSpace.const n (Δ[1] : SSet.{u})) :=
  not_isCompleteNFoldSegal_const_stdSimplex_one n

/-! ### Properties -/

/-- The arrows between two objects of an `(∞, n + 1)`-category form an `(∞, n)`-category. -/
theorem IsInftyNCategory.homSpace {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsInftyNCategory X) (x y : X.Obj) : IsInftyNCategory (X.homSpace x y) :=
  isCompleteNFoldSegal_homSpace h x y

/-- A levelwise product of two `(∞, n)`-categories is an `(∞, n)`-category. -/
theorem IsInftyNCategory.tensor {A B : NUpleSimplicialSpace.{u} n} (hA : IsInftyNCategory A)
    (hB : IsInftyNCategory B) : IsInftyNCategory (A ⊗ B) :=
  isCompleteNFoldSegal_tensor hA hB

/-- An n-uple simplicial space isomorphic to an `(∞, n)`-category is one. -/
theorem IsInftyNCategory.of_iso {X Y : NUpleSimplicialSpace.{u} n} (e : X ≅ Y)
    (h : IsInftyNCategory X) : IsInftyNCategory Y :=
  IsCompleteNFoldSegal.of_iso e h

/-- The `(∞, n)`-categories are the n-uple simplicial spaces that are their own completion. -/
theorem isCompletion_id_iff_isInftyNCategory (X : NUpleSimplicialSpace.{u} n) :
    IsCompletion (𝟙 X) ↔ IsInftyNCategory X :=
  isCompletion_id_iff X

/-- The `(∞, n)`-categories are the 0-hybrid n-fold Segal spaces. -/
theorem isHybrid_zero_iff_isInftyNCategory (X : NUpleSimplicialSpace.{u} n) :
    IsHybrid 0 X ↔ IsInftyNCategory X :=
  isHybrid_zero_iff X

end HigherCat

namespace AdditionalLemmas.InftyCategorySanity

open CategoryTheory HigherCat NUpleSimplicialSpace

universe v u

/-- The `n`-dimensional bordisms of Calaque and Scheimbauer form an `(∞, n)`-category. -/
theorem isInftyNCategory_bord {n : ℕ} (B : HigherBord.Bord n) : IsInftyNCategory B.obj := by
  obtain ⟨P, j, c, -, -, hc⟩ := B.isCompletion
  exact hc.2.1

/-- The `n`-dimensional bordisms embedded in `ℝ^r × ℝ`, with their cuts over closed intervals as
objects, form an `(∞, 1)`-category: only the identities are invertible. -/
theorem isInftyNCategory_embeddedBordisms (r n : ℕ) :
    IsInftyNCategory (PBordSegal.vertices r n 1) :=
  PBordSegal.isInftyNCategory_vertices r n

/-- Every category is an `(∞, 1)`-category, through its classification diagram: the groupoids of
its chains of arrows. -/
theorem isInftyNCategory_isoNerve (C : Type u) [Category.{v} C] :
    IsInftyNCategory (ofSimplicial.obj (isoNerve C)) :=
  (isInftyNCategory_ofSimplicial_iff _).2
    (CobordismProgram.HalfDualizableTarget.isCompleteSegalSpace_classification C)

/-- The closed oriented `n`-manifolds, with the classes of their cobordisms as arrows, form an
`(∞, 1)`-category. -/
theorem isInftyNCategory_smoothCob (n : ℕ) :
    IsInftyNCategory (ofSimplicial.obj (isoNerve (SmoothCob.{u} n))) :=
  isInftyNCategory_isoNerve _

end AdditionalLemmas.InftyCategorySanity
