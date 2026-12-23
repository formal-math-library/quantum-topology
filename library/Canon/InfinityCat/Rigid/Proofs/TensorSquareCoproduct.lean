import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.UniversalObject
import Canon.Bridge.Proofs.InfinityCat.PrLTensor.ClassifyingAlgebra
import Canon.Bridge.Proofs.InfinityCat.Rigid.FoldEdges
import Canon.Bridge.Proofs.InfinityCat.Rigid.SquareCoproduct.AlgebraCoproduct
import Canon.Bridge.Proofs.InfinityCat.Rigid.SquareCoproduct.Continuous
import Canon.Bridge.Proofs.InfinityCat.Rigid.SquareCoproduct.PairedFunctor
import Canon.Bridge.Proofs.InfinityCat.Rigid.TensorSquare
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Fold
import Canon.Lemmas.InfinityCat.PrLTensor.StableAlgebras

/-!
# Tensor squares are coproducts of commutative algebras

Presentably stable symmetric monoidal infinity-categories and the symmetric monoidal functors
between them that preserve small colimits are the commutative algebras among presentable stable
infinity-categories and their maps.  Two such functors from `A` to `B` exhibit `B` as the tensor
square of `A` exactly when they exhibit it as the coproduct of two copies of `A` in this
infinity-category; and `A` has a tensor square.

See more: Lurie, *Higher algebra*, Propositions 3.2.4.7 and 4.8.2.18.

## Main results

* `InfinityCat.exists_stableAlgebras_edges`: the algebras and maps of given `A`, `B` and functors.
* `InfinityCat.isSelfTensorSquare_iff_isColimitCocone`: tensor squares are coproducts.
* `InfinityCat.isSelfTensorSquare_iff_exists_isColimitCocone`: the same for given functors.
* `InfinityCat.exists_isSelfTensorSquare`: every presentably stable `A` has a tensor square.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace PrLTensor

attribute [local instance] quasicategory_catInfty_obj

variable {a b : (commutativeAlgebras proj.{w, u}) _⦋0⦌}
  {A B : SymmetricMonoidalInfinityCategory.{u}}
  {cA : catElements (algebraDiagram a) ⟶ A.total} {cB : catElements (algebraDiagram b) ⟶ B.total}

/-- An algebra is stable if and only if the symmetric monoidal infinity-category that it classifies
is presentably stable. -/
theorem isStableCategory_iff (hA : IsClassifyingEquivalence (algebraDiagram a) A.proj cA) :
    SSet.IsStableCategory (CatInfty.obj (forgetAlgebra.app _ a)).obj ↔
      A.IsPresentablyStableSymmetricMonoidal.{w} := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hα := hA.isEquivalence_value (NFin.pt 1)
  have := hα.1
  obtain ⟨_, _, γ, c, c'⟩ := id hα
  have hγ : IsEquivalence γ := ⟨‹_›, ‹_›, _, c'.symm, c.symm⟩
  rw [show SSet.IsStableCategory (CatInfty.obj (forgetAlgebra.app _ a)).obj ↔
    SSet.IsStableCategory (CatInfty.obj (toCatInfty.app _ ((algebraSection proj a).app _
      (NFin.pt 1)))).obj from iff_of_eq (congrArg SSet.IsStableCategory (obj_forgetAlgebra a))]
  exact ⟨fun h => ⟨Supplements.AlgebrasUnder.isPresentablySymmetricMonoidal
    (isOperadMap_algebraSection proj a) A hA, isStableCategory_of_isEquivalence hα h⟩,
    fun h => isStableCategory_of_isEquivalence hγ h.2⟩

/-- **Tensor squares by maps of algebras.**  The functors underlying two maps of stable algebras
from `a` to `b` exhibit a tensor square if and only if the map from the pair `(a, a)` to `b` that
they give is coCartesian. -/
theorem isSelfTensorSquare_iff_isCoCartesianEdge (hT : HasUniversalBilinearMaps.{w, u})
    (hA : IsClassifyingEquivalence (algebraDiagram a) A.proj cA)
    (hB : IsClassifyingEquivalence (algebraDiagram b) B.proj cB)
    (hAs : A.IsPresentablyStableSymmetricMonoidal.{w})
    (hBs : B.IsPresentablyStableSymmetricMonoidal.{w}) {i : Fin 2 → (A.total ⟶ B.total)}
    (hi : ∀ k, IsSymMonFunctor A.proj B.proj (i k)) {e : Fin 2 → Edge a b}
    (he : ∀ k, AreNaturallyEquivalentOver B.proj
      (algebraFunctor (e k) ≫ regularComparison b cB) (regularComparison a cA ≫ i k))
    {J : Edge ((algebraSection proj a).app _ (NFin.pt 2))
      ((algebraSection proj b).app _ (NFin.pt 1))} (hJ : IsAlgebraPairing e J) :
    A.IsSelfTensorSquare.{w} B i ↔ IsCoCartesianEdge proj J.edge := by
  have key {T} (hT' : B.IsTensorProduct T) : IsCoCartesianEdge proj J.edge ↔
      IsStableTensorProduct.{w}
        ((underlyingMap (i 0) (hi 0).1 ⊗ₘ underlyingMap (i 1) (hi 1).1) ≫ T) := by
    obtain ⟨Q, hQ, hQT⟩ := exists_isStableTensorProduct_iff hA hB (fun k => (hi k).1) he hT' hJ
    refine (isCoCartesianEdge_fold_iff hT J hJ.app_edge (isCoCartesianEdge_algebraSection_rho a 2 0)
      (app_algebraSection a _) (isCoCartesianEdge_algebraSection_rho a 2 1) (app_algebraSection a _)
      ?_ hQ.symm).trans hQT
    exact (congrArg SSet.IsStableCategory (obj_forgetAlgebra a)).mp
      ((isStableCategory_iff hA).2 hAs)
  refine ⟨fun ⟨_, h, T, hT, hTi⟩ => (key hT).2 hTi, fun h => ?_⟩
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct B
  exact ⟨hBs, hi, T, hT, (key hT).1 h⟩

end PrLTensor

open PrLTensor

/-- **Presentably stable symmetric monoidal infinity-categories and the symmetric monoidal functors
between them that preserve small colimits come from stable algebras and their maps.** -/
theorem exists_stableAlgebras_edges {A B : SymmetricMonoidalInfinityCategory.{u}}
    (hA : A.IsPresentablyStableSymmetricMonoidal.{w})
    (hB : B.IsPresentablyStableSymmetricMonoidal.{w}) {i : Fin 2 → (A.total ⟶ B.total)}
    (hi : ∀ k, IsSymMonFunctor A.proj B.proj (i k))
    (hc : ∀ k, SSet.PreservesSmallColimits.{w} (underlyingMap (i k) (hi k).1)) :
    ∃ (a b : (stableAlgebras.{w, u} : SSet.{u + 1}) _⦋0⦌)
      (cA : catElements (algebraDiagram a.1) ⟶ A.total)
      (cB : catElements (algebraDiagram b.1) ⟶ B.total) (e : Fin 2 → Edge a b),
      IsClassifyingEquivalence (algebraDiagram a.1) A.proj cA ∧
      IsClassifyingEquivalence (algebraDiagram b.1) B.proj cB ∧
      ∀ k, IsFunctorOfMap ((e k).map stableAlgebras.ι) cA cB B.proj (i k) := by
  obtain ⟨a, cA, ha⟩ := A.exists_classifyingAlgebra hA.1
  obtain ⟨b, cB, hb⟩ := B.exists_classifyingAlgebra hB.1
  choose e he using fun k => exists_isFunctorOfMap (i k) (hi k) ha hb (hc k)
  let a' : (stableAlgebras.{w, u} : SSet.{u + 1}) _⦋0⦌ :=
    ⟨a, (vertex_mem_fullSubcomplex_iff _).2 ((isStableCategory_iff ha).2 hA)⟩
  let b' : (stableAlgebras.{w, u} : SSet.{u + 1}) _⦋0⦌ :=
    ⟨b, (vertex_mem_fullSubcomplex_iff _).2 ((isStableCategory_iff hb).2 hB)⟩
  choose e' he' using fun k => exists_map_ι_eq (x := a') (y := b') (e k)
  refine ⟨a', b', cA, cB, e', ha, hb, fun k => ?_⟩
  have h := he k
  rwa [← he' k] at h

section

variable {a b : (stableAlgebras.{w, u} : SSet.{u + 1}) _⦋0⦌}
  {A B : SymmetricMonoidalInfinityCategory.{u}}
  {cA : catElements (algebraDiagram a.1) ⟶ A.total}
  {cB : catElements (algebraDiagram b.1) ⟶ B.total}

/-- Tensor squares are coproducts of stable algebras, when these form a symmetric monoidal
infinity-category. -/
theorem isSelfTensorSquare_iff_isColimitCocone_of_bilinearMaps [IsSymmetricMonoidal proj.{w, u}]
    (hT : HasUniversalBilinearMaps.{w, u})
    (hA : IsClassifyingEquivalence (algebraDiagram a.1) A.proj cA)
    (hB : IsClassifyingEquivalence (algebraDiagram b.1) B.proj cB)
    {i : Fin 2 → (A.total ⟶ B.total)} (hi : ∀ k, IsSymMonFunctor A.proj B.proj (i k))
    {e : Fin 2 → Edge a b} (he : ∀ k, AreNaturallyEquivalentOver B.proj
      (algebraFunctor ((e k).map stableAlgebras.ι) ≫ regularComparison b.1 cB)
        (regularComparison a.1 cA ≫ i k)) :
    A.IsSelfTensorSquare.{w} B i ↔ IsColimitCocone
      (DiscreteDiagram.family fun k : ULift.{u + 1} (Fin 2) => (e k.down).edge) b := by
  have hAs := (isStableCategory_iff hA).1 ((vertex_mem_fullSubcomplex_iff _).1 a.2)
  have hBs := (isStableCategory_iff hB).1 ((vertex_mem_fullSubcomplex_iff _).1 b.2)
  obtain ⟨J, hJ⟩ := exists_isAlgebraPairing fun k => (e k).map stableAlgebras.ι
  obtain ⟨B', i', m, h', -⟩ := exists_isMultiplication_of_bilinearMaps hT A hAs
  obtain ⟨hBs', hi', -⟩ := id h'
  obtain ⟨b', cB', hB'⟩ := B'.exists_classifyingAlgebra hBs'.1
  choose e' he' using fun k => exists_algebraEdge (i' k) (hi' k) hA hB'
    (h'.preservesSmallColimits (fun k => (hi' k).1) k)
  obtain ⟨J', hJ'⟩ := exists_isAlgebraPairing e'
  exact (isSelfTensorSquare_iff_isCoCartesianEdge hT hA hB hAs hBs hi he hJ).trans
    (hJ.isCoCartesianEdge_iff ((isStableCategory_iff hB').2 hBs') hJ'
      ((isSelfTensorSquare_iff_isCoCartesianEdge hT hA hB' hAs hBs' hi' he' hJ').1 h'))

end

/-- **Tensor squares are coproducts of commutative algebras.**  Let the stable algebras `a` and `b`
classify `A` and `B`, and let the maps of algebras `e 0` and `e 1` be the symmetric monoidal
functors `i 0` and `i 1` from `A` to `B`.  Then `i 0` and `i 1` exhibit `B` as the tensor square of
`A` if and only if `e 0` and `e 1` exhibit `b` as the coproduct of two copies of `a` among the
commutative algebras in presentable stable infinity-categories. -/
theorem isSelfTensorSquare_iff_isColimitCocone
    {a b : (stableAlgebras.{w, max u (w + 1)} : SSet.{max u (w + 1) + 1}) _⦋0⦌}
    {A B : SymmetricMonoidalInfinityCategory.{max u (w + 1)}}
    {cA : catElements (algebraDiagram a.1) ⟶ A.total}
    {cB : catElements (algebraDiagram b.1) ⟶ B.total}
    (hA : IsClassifyingEquivalence (algebraDiagram a.1) A.proj cA)
    (hB : IsClassifyingEquivalence (algebraDiagram b.1) B.proj cB)
    {i : Fin 2 → (A.total ⟶ B.total)} (hi : ∀ k, IsSymMonFunctor A.proj B.proj (i k))
    {e : Fin 2 → Edge a b}
    (he : ∀ k, IsFunctorOfMap ((e k).map stableAlgebras.ι) cA cB B.proj (i k)) :
    A.IsSelfTensorSquare.{w} B i ↔ IsColimitCocone (DiscreteDiagram.family
      fun k : ULift.{max u (w + 1) + 1} (Fin 2) => (e k.down).edge) b := by
  have := isSymmetricMonoidal_proj_max.{w, u}
  exact isSelfTensorSquare_iff_isColimitCocone_of_bilinearMaps hasUniversalBilinearMaps.{w, u}
    hA hB hi fun k => (he k).areNaturallyEquivalentOver hB.1

/-- **The tensor square is the coproduct among commutative algebras.**  Let `A` be presentably
stable.  Two functors from `A` to `B` exhibit `B` as the tensor square of `A` if and only if they
are symmetric monoidal, and are maps of stable algebras that exhibit `B` as the coproduct of two
copies of `A`. -/
theorem isSelfTensorSquare_iff_exists_isColimitCocone
    {A B : SymmetricMonoidalInfinityCategory.{max u (w + 1)}}
    (hA : A.IsPresentablyStableSymmetricMonoidal.{w}) {i : Fin 2 → (A.total ⟶ B.total)} :
    A.IsSelfTensorSquare.{w} B i ↔ (∀ k, IsSymMonFunctor A.proj B.proj (i k)) ∧
      ∃ (a b : (stableAlgebras.{w, max u (w + 1)} : SSet.{max u (w + 1) + 1}) _⦋0⦌)
        (cA : catElements (algebraDiagram a.1) ⟶ A.total)
        (cB : catElements (algebraDiagram b.1) ⟶ B.total) (e : Fin 2 → Edge a b),
        IsClassifyingEquivalence (algebraDiagram a.1) A.proj cA ∧
        IsClassifyingEquivalence (algebraDiagram b.1) B.proj cB ∧
        (∀ k, IsFunctorOfMap ((e k).map stableAlgebras.ι) cA cB B.proj (i k)) ∧
        IsColimitCocone (DiscreteDiagram.family
          fun k : ULift.{max u (w + 1) + 1} (Fin 2) => (e k.down).edge) b := by
  refine ⟨fun h => ?_, fun ⟨hi, a, b, cA, cB, e, ha, hb, he, h⟩ =>
    (isSelfTensorSquare_iff_isColimitCocone.{w, u} ha hb hi he).2 h⟩
  obtain ⟨hB, hi, -⟩ := id h
  obtain ⟨a, b, cA, cB, e, ha, hb, he⟩ := exists_stableAlgebras_edges hA hB hi
    (h.preservesSmallColimits fun k => (hi k).1)
  exact ⟨hi, a, b, cA, cB, e, ha, hb, he,
    (isSelfTensorSquare_iff_isColimitCocone.{w, u} ha hb hi he).1 h⟩

/-- Every presentably stable symmetric monoidal infinity-category has a tensor square. -/
theorem exists_isSelfTensorSquare (A : SymmetricMonoidalInfinityCategory.{max u (w + 1)})
    (hA : A.IsPresentablyStableSymmetricMonoidal.{w}) :
    ∃ (B : SymmetricMonoidalInfinityCategory.{max u (w + 1)}) (i : Fin 2 → (A.total ⟶ B.total)),
      A.IsSelfTensorSquare.{w} B i :=
  let ⟨B, i, _, h⟩ := exists_isMultiplication.{w, u} A hA
  ⟨B, i, h.1⟩

end InfinityCat
