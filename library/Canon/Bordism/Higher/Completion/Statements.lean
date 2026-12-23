import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.Gamma
import Canon.CobordismLurie.Completion
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete

/-!
# The bordism `(∞, d)`-categories: symmetric monoidal structure and duals

For `d ≤ n` the `d`-fold simplicial space `PBord n d` of `n`-dimensional bordisms, cut along `d`
directions, of Calaque and Scheimbauer is a `d`-fold Segal space, disjoint union makes it
symmetric monoidal, and so is its completion, the `(∞, d)`-category of `n`-dimensional bordisms;
for `d = n` this is the `(∞, n)`-category of bordisms. The same holds for the `n`-fold simplicial
space `PBordFr n n` of `n`-framed bordisms, and in its completion every object is fully
dualizable.

The spaces of the source are Kan complexes, and the levels of a Segal space here are Kan
complexes. The levels of the simplicial spaces of bordisms are not: as soon as a level has two
intervals in some direction it has a horn without a filler (`HigherBord.PBord.not_kanComplex`).
So the statements speak of the bordisms up to levelwise weak homotopy equivalence: a claim that a
diagram of bordisms is a Segal space is made of every diagram of Kan complexes that receives a
levelwise weak equivalence from it, and a completion is taken of such a diagram.

The completion of a `d`-fold Segal space is fixed only up to equivalence, so the statements
speak of every completion: a functor `B` from Segal's category `Γ` with a natural transformation
that is a completion map at every `⟨m⟩`, from a `Γ`-object that receives a levelwise weak
equivalence from the `Γ`-object of bordisms.
-/

open CategoryTheory HigherCat CobordismLurie

namespace HigherBord

/-- **The bordism categories are symmetric monoidal.** The `(∞, d)`-category of `n`-dimensional
bordisms is the completion of the `Γ`-object of bordisms: a map `k` from it that is universal, in
the homotopy category, among those to complete `d`-fold Segal spaces
(`HigherBord.isCompletionOfGamma_pBordGamma_iff`; for framed bordisms,
`HigherBord.isCompletionOfGamma_pBordFrGamma_iff`). Let `n ≥ 0`. For every `d ≤ n`:

* every `d`-uple simplicial space whose levels are Kan complexes and that receives a levelwise
  weak homotopy equivalence from the `d`-fold simplicial space of `n`-dimensional bordisms is a
  `d`-fold Segal space;
* the value at `⟨1⟩` of the `Γ`-object of tuples of disjoint bordisms, whose maps take unions,
  is isomorphic to the space of bordisms;
* every `Γ`-object whose levels are Kan complexes and that receives a levelwise weak homotopy
  equivalence from the `Γ`-object of bordisms is symmetric monoidal: its values are `d`-fold
  Segal spaces and its Segal maps are levelwise weak equivalences;
* the `(∞, d)`-category of bordisms exists: there is a map `k` that exhibits some `Γ`-object `B`
  as the completion, value by value, of the `Γ`-object of bordisms;
* whenever `k` and `B` are such, `B` is a symmetric monoidal complete `d`-fold Segal space, so the
  completion `B⟨1⟩` of the space of bordisms is a complete `d`-fold Segal space.

The case `d = n` is the `(∞, n)`-category of bordisms. The same assertions hold for the `n`-fold
simplicial space of `n`-framed bordisms and its `Γ`-object.

Catalogue: qt-thm-newst-024

Convention: the source's spaces are Kan complexes, its spaces of bordisms are not; so each Segal condition is asserted of every levelwise weakly equivalent diagram of Kan complexes, and the completion, fixed by the source up to equivalence, is any completion of any such Γ-object; one is asserted to exist.

The levels of the spaces of bordisms with two or more intervals in some direction are not Kan
complexes (`HigherBord.PBord.not_kanComplex`, and `HigherBord.PBordFr.not_kanComplex` for framed
bordisms). As in the source, they are the homotopy colimits of the spaces of the bordisms in `V ×
ℝ^d` over the finite-dimensional subspaces `V` of `ℝ^∞`
(`HigherBord.PBordGamma.isWeakEquivalence_homotopyColimit_withinCocone`,
`HigherBord.PBordFrGamma.isWeakEquivalence_homotopyColimit`).
First proved or stated (we believe): Lurie (2009), On the Classification of Topological Field Theories [sketch]; Calaque, Scheimbauer (2019), A note on the (∞,n)-category of cobordisms [definition and full construction]. -/
theorem isSymmetricMonoidal_of_isCompletion_pBordGamma (n : ℕ) :
    (∀ d : ℕ, d ≤ n →
      (∀ (P' : NUpleSimplicialSpace.{0} d) (j : PBord n d ⟶ P'),
        (∀ K, IsWeakEquivalence (j.app K)) → (∀ K, SSet.KanComplex (P'.obj K)) →
          IsNFoldSegal P') ∧
      Nonempty ((PBordGamma n d).obj (1 : ℕ) ≅ PBord n d) ∧
      (∀ (P' : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (j : PBordGamma n d ⟶ P'),
        (∀ m K, IsWeakEquivalence ((j.app m).app K)) →
          (∀ m K, SSet.KanComplex ((P'.obj m).obj K)) → IsSymmetricMonoidal P') ∧
      (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (k : PBordGamma n d ⟶ B),
        IsCompletionOfGamma k) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (k : PBordGamma n d ⟶ B),
        IsCompletionOfGamma k → IsSymmetricMonoidalComplete B) ∧
    ((∀ (P' : NUpleSimplicialSpace.{0} n) (j : PBordFr n n ⟶ P'),
        (∀ K, IsWeakEquivalence (j.app K)) → (∀ K, SSet.KanComplex (P'.obj K)) →
          IsNFoldSegal P') ∧
      Nonempty ((PBordFrGamma n n).obj (1 : ℕ) ≅ PBordFr n n) ∧
      (∀ (P' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : PBordFrGamma n n ⟶ P'),
        (∀ m K, IsWeakEquivalence ((j.app m).app K)) →
          (∀ m K, SSet.KanComplex ((P'.obj m).obj K)) → IsSymmetricMonoidal P') ∧
      (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrGamma n n ⟶ B),
        IsCompletionOfGamma k) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrGamma n n ⟶ B),
        IsCompletionOfGamma k → IsSymmetricMonoidalComplete B) :=
  sorry

/-- **The objects of the `(∞, n)`-category of `n`-framed bordisms are `n`-dualizable.** This
symmetric monoidal `(∞, n)`-category is the completion of the `Γ`-object of `n`-framed bordisms: a
map `k` from it that is universal, in the homotopy category, among those to complete `n`-fold Segal
spaces (`HigherBord.isCompletionOfGamma_pBordFrGamma_iff`). Let `n ≥ 1`. The completion exists, and
for every `k` that exhibits `B` as this completion:

* `B` is a symmetric monoidal complete `n`-fold Segal space;
* it has duals: every object has a left and a right dual, and every `j`-morphism with `0 < j < n`
  has a left and a right adjoint;
* every object of `B⟨1⟩` is fully dualizable in `B`. These are the `n`-dualizable objects: they have
  a dual, the evaluation and the coevaluation have adjoints, the units and the counits of these have
  adjoints, and so on (`HigherCat.isFullyDualizable_iff_exists_isDualityOf`).

The framed bordisms with two intervals in some direction form no Kan complex
(`HigherBord.PBordFr.not_kanComplex`). Any two completions are joined by levelwise weak equivalences
(`Checks.CompletionUnique.exists_levelwise_equivalences`).

The bordisms lie in `ℝ^∞`. Their spaces are the homotopy colimits of those of the bordisms in
`V × ℝ^n` over the finite-dimensional subspaces `V` of `ℝ^∞`
(`HigherBord.PBordFrGamma.isWeakEquivalence_homotopyColimit`).

Catalogue: qt-prop-full-dualizability-of-objects-in-the-framed-bordism-category

Convention: the source's spaces are Kan complexes, which its spaces of bordisms are not; so the (∞,n)-category of n-framed bordisms, which the source fixes up to equivalence, is any value-by-value completion of any Γ-object levelwise weakly equivalent to that of the framed bordisms; one is asserted to exist.
First proved or stated (we believe): Lurie (2009), On the Classification of Topological Field Theories. -/
theorem isFullyDualizable_of_isCompletion_pBordFrGamma (n : ℕ) (hn : 1 ≤ n) :
    (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrGamma n n ⟶ B),
      IsCompletionOfGamma k) ∧
    ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrGamma n n ⟶ B),
      IsCompletionOfGamma k →
        IsSymmetricMonoidalComplete B ∧ HasDuals B ∧
          ∀ x : (B.obj (1 : ℕ)).Obj, IsFullyDualizable B x :=
  sorry

end HigherBord
