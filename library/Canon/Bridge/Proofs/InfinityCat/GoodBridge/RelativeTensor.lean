import Canon.Bridge.Proofs.HigherCat.Morita.Reindexing
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Composite
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.SiftedDelta
import Canon.Bridge.Proofs.InfinityCat.Powers.Fibrations
import Canon.Bridge.Proofs.InfinityCat.Rectification.DeltaSpan
import Canon.Bridge.Proofs.InfinityCat.Rectification.Diagram
import Canon.InfinityCat.Good
import Canon.Lemmas.InfinityCat.CutAxis
import Canon.Lemmas.InfinityCat.GoodOfCompatible

/-!
# Good relative tensor products of a good symmetric monoidal infinity-category

The tensor products coming from a symmetric monoidal infinity-category are compatible tensor
products.  When it is good, the nerve of the opposite of `Δ` being small and sifted, it is
compatible with colimits of simplicial objects, so they have good relative tensor products in
every direction.  Across a span of trivial fibrations this passes to the relative nerve of their
rectified diagram.

See more: Haugseng, *The higher Morita category of E_n-algebras*, Lemma 4.19.

## Main results

* `InfinityCat.IsGood.hasGoodRelativeTensorProducts`
* `InfinityCat.IsGood.forall_hasGoodRelativeTensorProducts`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open HigherCat.Bridge (diagramBase)

namespace InfinityCat

/-- The tensor products coming from a symmetric monoidal infinity-category are compatible tensor
products. -/
theorem IsDeltaOfSymmetric.isDeltaMonoidal {n : ℕ} {C V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {p : C ⟶ NDelta.{u} n} (hp : IsDeltaOfSymmetric q p) (hq : IsSymmetricMonoidal q) :
    IsDeltaMonoidal n p := by
  obtain ⟨t, sq⟩ := hp
  exact isDeltaMonoidal_of_isPullback_cut sq hq

/-- The tensor products coming from a symmetric monoidal infinity-category are an inner
fibration. -/
theorem IsDeltaOfSymmetric.innerFibration {n : ℕ} {C V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {p : C ⟶ NDelta.{u} n} (hp : IsDeltaOfSymmetric q p) (hq : IsSymmetricMonoidal q) :
    SSet.InnerFibration p :=
  (hp.isDeltaMonoidal hq).isCoCartesianFibration.1

variable {n : ℕ} {C D V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The monoidal infinity-category coming from a good symmetric monoidal infinity-category has
good relative tensor products. -/
theorem IsGood.hasGoodRelativeTensorProducts (hq : IsGood q) {r : D ⟶ NDelta.{u + 1} 1}
    (hr : IsDeltaOfSymmetric q r) : HasGoodRelativeTensorProducts r := by
  obtain ⟨t, sq⟩ := hr
  exact hasGoodRelativeTensorProducts_of_isCompatible sq hq.isSymmetricMonoidal
    (fun _ he => IsCoCartesianEdge.app_of_isPullback sq
      hq.isSymmetricMonoidal.isCoCartesianFibration he)
    (hq.compatible _ (small_nDelta 1) (isSifted_nDelta 1))

/-- The tensor products coming from a good symmetric monoidal infinity-category have good
relative tensor products in every direction. -/
theorem IsGood.forall_hasGoodRelativeTensorProducts (hq : IsGood q) {p : C ⟶ NDelta.{u + 1} n}
    (hp : IsDeltaOfSymmetric q p) (k : Fin n) (D : SSet.{u + 1}) (r : D ⟶ NDelta.{u + 1} 1)
    (hr : IsUnderlyingMonoidal p k r) : HasGoodRelativeTensorProducts r :=
  hq.hasGoodRelativeTensorProducts (hp.of_isUnderlyingMonoidal hr)

/-- Across a span of trivial fibrations over the base, goodness in every direction passes to the
other side. -/
theorem IsGood.forall_hasGoodRelativeTensorProducts_of_span (hq : IsGood q)
    {p : C ⟶ NDelta.{u + 1} n} (hp : IsDeltaOfSymmetric q p) {E W : SSet.{u + 1}}
    {p' : W ⟶ NDelta.{u + 1} n} {φ : E ⟶ C} {ψ : E ⟶ W} (hbase : φ ≫ p = ψ ≫ p')
    (tφ : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp φ)
    (tψ : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp ψ) (k : Fin n) (D : SSet.{u + 1})
    (r : D ⟶ NDelta.{u + 1} 1) (hr : IsUnderlyingMonoidal p' k r) :
    HasGoodRelativeTensorProducts r :=
  (forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp tψ p').1 (hbase ▸
    (forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp tφ p).2
      (hq.forall_hasGoodRelativeTensorProducts hp)) k D r hr

end InfinityCat
