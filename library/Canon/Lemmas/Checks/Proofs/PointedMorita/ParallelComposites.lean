import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Composite
import Canon.Lemmas.Checks.PointedMorita.ChainFaces
import Canon.Lemmas.Checks.Proofs.PointedMorita.ParallelFaceValues
import Canon.Lemmas.PointedMorita.Proofs.FactorizationComposites

/-!
# Composition of factorization algebras in the pointed Morita category, in all dimensions

For `n ≥ 1` let `F` be a factorization algebra on `ℝⁿ` that is constructible for the parallel
hyperplanes on which the first coordinate is `0` or `1`.  It gives two composable 1-morphisms of the
pointed Morita category: its restrictions to open cubes around a point of either hyperplane.  Their
composite is the push-forward of `F` along the map that collapses the slab between the hyperplanes.

## Main definitions and results

* `HigherCat.PointedPresentation.IsSlabComposition`: a pair of composable 1-morphisms, with their
  composite, is given by a factorization algebra with two marked hyperplanes.
* `HigherCat.PointedPresentation.exists_isSlabComposition`
* `HigherCat.IsPointedMoritaGamma.exists_isSlabComposition`
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits TopologicalSpace Topology
open InfinityCat HigherCat FactorizationHomology ComparisonTheorems.TCPresentation
open Checks.PointedMorita

namespace Checks.PointedMorita

universe u

/-- Every composite algebra is the value at the identity of a composite algebra in the first power
of `q`. -/
theorem exists_isComposite_evalOne {n : ℕ} {V C : SSet.{u}} {q : V ⟶ NFin.{u}}
    {p : C ⟶ NDelta.{u} n} {t : C ⟶ V} (hq : IsCoCartesianFibration q) (ht : IsCutPullback q p t)
    {I : Fin n → SimplexCategory} {M : NDelta.over.{u} I ⟶ C} (hM : DeltaAlg.IsComposite p I M) :
    ∃ X : NDelta.over.{u} I ⟶ (deltaPower q n (1 : ℕ) : SSet.{u}),
      DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)) I X ∧ X ≫ evalOne q n = M ≫ t := by
  obtain ⟨e, he, het, hr⟩ := exists_evaluation_deltaPower_one hq ht
  obtain ⟨X, -, rfl⟩ := exists_lift_of_rlp_mono hr
    (⊥ : (NDelta.over.{u} I).Subcomplex).ι (Subcomplex.isInitialBot.to _)
    M (Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨X, ?_, ?_⟩
  · rw [← he]
    exact (DeltaAlg.isComposite_comp_iff_of_rlp hr p I X).2 hM
  · rw [Category.assoc, het]
    rfl

end Checks.PointedMorita

namespace FactorizationHomology

variable {k : ℕ}

/-- The map that applies `f` to the first coordinate and shrinks the others to `(-1, 1)` is an open
embedding. -/
theorem isOpenEmbedding_strip {f : ℝ → ℝ} (hf : StrictMono f) (hc : Continuous f) :
    IsOpenEmbedding (coordinateMap.{0} (Fin.cons f fun _ : Fin k => shrink)) :=
  isOpenEmbedding_coordinateMap (Fin.forall_fin_succ.2 ⟨hf, fun _ => strictMono_shrink⟩)
    (Fin.forall_fin_succ.2 ⟨hc, fun _ => continuous_shrink⟩)

/-- The map of Euclidean space that collapses the slab between the hyperplanes on which the first
coordinate is `0` or `1`. -/
noncomputable def collapseSlab (k : ℕ) :
    C(ULift.{0} (Fin (k + 1) → ℝ), ULift.{0} (Fin (k + 1) → ℝ)) :=
  ⟨onFirst collapse, continuous_onFirst collapse.continuous⟩

/-- A factorization algebra that is constructible for two parallel marked hyperplanes does not
change when a box that meets at most one of them gets larger but meets the same one. -/
theorem isConstantOnBoxes_parallel {C : SymmetricMonoidalInfinityCategory.{0}}
    {F : nerve (OpenFam (ULift.{0} (Fin (k + 1) → ℝ))) ⟶ C.total}
    (hF : IsConstructibleFactorizationAlgebra (k + 2) (parallelStrata k) C F)
    {i j : ∀ d, Fin ((chainIndex 2 (k + 1) d).len + 1)} (h : ∀ d, (j d : ℕ) ≤ i d + 1) :
    IsConstantOnBoxes (parallelLower k) (parallelUpper k) i j F := by
  have nb {lo hi} (hb : IsLabelledBox (parallelLower k) (parallelUpper k) i j lo hi) :=
    exists_isStratifiedBasicNbhd_parallel (U := openBox lo hi) (fun _ => Iff.rfl) hb.lo_lt_hi
      (i := i 0) (j := j 0) (Nat.lt_succ_iff.1 (by
        have := (hb.lower 0).1.trans ((hb.lo_lt_hi 0).trans_le (hb.upper 0).2.le)
        rw [parallelLower, parallelUpper, if_pos rfl, sub_lt_iff_lt_add] at this
        exact_mod_cast this)) (h 0) (Fin.is_le _) (hb.lower 0).1
      ((hb.lower 0).2.trans_eq (if_pos rfl)) (hb.upper 0).1 ((hb.upper 0).2.trans_eq (if_pos rfl))
  intro lo hi lo' hi' hU hW _ _
  obtain ⟨x, hx, hx'⟩ := nb hU
  obtain ⟨y, hy, hy'⟩ := nb hW
  exact hF.2.2.2.2 x y _ _ _ (hx'.trans hy'.symm) hx hy

end FactorizationHomology

namespace HigherCat

/-- The edge of a chain of two 1-morphisms of `B⟨1⟩` along a monotone map from `[1]` to `[2]`. -/
abbrev chainEdge {a : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} a} (φ : ⦋1⦌ ⟶ ⦋2⦌)
    (σ : ((B.obj (1 : ℕ)).obj (op (chainIndex 2 a))) _⦋0⦌) :
    ((B.obj (1 : ℕ)).obj (op (flagIndex a 1))) _⦋0⦌ :=
  ((B.obj (1 : ℕ)).map (edgeIndex φ _).op).app (op ⦋0⦌) σ

variable {m k : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1 + 1 + m)}

/-- The pair `σ` of composable 1-morphisms of the pointed Morita category `B` of `S`, with their
composite, *is the factorization algebra* `F` on Euclidean space with the marked hyperplanes on
which the first coordinate is `0` or `1` if its first 1-morphism is the restriction of `F` to an
open cube around a point of the first hyperplane, its second 1-morphism is the restriction of `F` to
an open cube around a point of the second, and their composite is the restriction of `F` to a strip
around these cubes, pushed forward along the map that collapses the slab between the hyperplanes. -/
def PointedPresentation.IsSlabComposition (P : PointedPresentation S (k + 1) B)
    (F : nerve (OpenFam (ULift.{0} (Fin (k + 1) → ℝ))) ⟶ P.values.total)
    (σ : ((B.obj (1 : ℕ)).obj (op (chainIndex 2 (k + 1 + 1 + m)))) _⦋0⦌) : Prop :=
  P.IsCell 1 (nerveMap (OpenFam.image (isOpenEmbedding_coordinateMap (fun _ => strictMono_shrink)
      fun _ => continuous_shrink)) ≫ F) (chainEdge (SimplexCategory.δ 2) σ) ∧
    P.IsCell 1 (nerveMap (OpenFam.image (isOpenEmbedding_strip (strictMono_shrink.const_add 1)
      (continuous_shrink.const_add 1))) ≫ F) (chainEdge (SimplexCategory.δ 0) σ) ∧
    P.IsCell 1 (nerveMap (OpenFam.preimage (collapseSlab k)) ≫
      nerveMap (OpenFam.image (isOpenEmbedding_strip strictMono_id continuous_id)) ≫ F)
      (chainEdge (SimplexCategory.δ 1) σ)

/-- Every factorization algebra on Euclidean space that is constructible for two parallel marked
hyperplanes is a pair of composable 1-morphisms of the pointed Morita category, with their
composite. -/
theorem PointedPresentation.exists_isSlabComposition (P : PointedPresentation S (k + 1) B)
    {F : nerve (OpenFam (ULift.{0} (Fin (k + 1) → ℝ))) ⟶ P.values.total}
    (hF : IsConstructibleFactorizationAlgebra (k + 2) (parallelStrata k) P.values F) :
    ∃ σ, P.IsSlabComposition F σ := by
  have h := P.isPointedMoritaRows
  have ht : IsCutPullback (P.pointedProj.app (op (zeroIndex m))) _ _ :=
    IsPullback.of_hasPullback (C := SSet.{0}) (Z := NFin.{0}) _ (NDelta.cut (k + 1))
  obtain ⟨F', hF', rfl, -⟩ := (h.1 _).exists_isOperadMap_lift P.values.isSymmetricMonoidal hF.2.1
  obtain ⟨M, hM, hE⟩ := exists_isComposite (parallelLower_lt_parallelUpper k)
    (parallelUpper_le_parallelLower k) (h.1 _) ⟨hF.2.1, hF.2.2.1, hF.2.2.2.1⟩
    (fun _ _ => isConstantOnBoxes_parallel hF) ht
    (isDeltaMonoidal_of_isPullback_cut ht (h.1 _).1) fun _ E r hr =>
      h.2.1 E r (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨_, ht⟩ hr)
  obtain ⟨X, hX, hXM⟩ := exists_isComposite_evalOne (h.1 _).1.isCoCartesianFibration ht hM
  obtain ⟨σ, hσ⟩ := exists_isCellOf_chain P.isAlgRowsEmbedding P.completion k.succ_pos rfl hX
  replace hσ := (congrArg (fun N => IsCellOf (K := chainIndex 2 (k + 1 + 1 + m)) P.embedding
    P.completion N σ) ((congrArg (· ≫ _) ((NDelta.overFunctor (k + 1)).map_id _)).trans
      ((Category.id_comp _).trans hXM))).mp hσ
  exact ⟨σ, P.isCell_edge_first hF' hσ hE _, P.isCell_edge_second hF' hσ hE _,
    P.isCell_edge_composite hF' hσ hE _⟩

/-- **The factorization algebras on Euclidean space that are constructible for two parallel
hyperplanes are pairs of composable 1-morphisms of the pointed Morita category of `S`, with their
composites.** -/
theorem IsPointedMoritaGamma.exists_isSlabComposition (h : IsPointedMoritaGamma S (k + 1) B) {F}
    (hF : IsConstructibleFactorizationAlgebra (k + 2) (parallelStrata k) h.presentation.values F) :
    ∃ σ, h.presentation.IsSlabComposition F σ :=
  h.presentation.exists_isSlabComposition hF

end HigherCat
