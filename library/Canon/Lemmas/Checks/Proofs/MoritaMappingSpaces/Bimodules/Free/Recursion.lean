import Canon.Bridge.Proofs.InfinityCat.Powers.RestrictionDirections
import Canon.Lemmas.Checks.Proofs.HigherCat.GoodRelativeTensor
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Assembly
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.Lifts
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Good

/-!
# The recursion of the higher Morita category of a good infinity-category

The bimodules between two algebras in a good infinity-category with `m + 1` compatible tensor
products form a good one with `m` compatible tensor products.  So the morphisms between two objects
of its higher Morita category form the higher Morita category of these bimodules.

## Main results

* `Checks.MoritaMapping.isGoodDeltaMonoidal_deltaBimodules`
* `Checks.MoritaMapping.isHigherMoritaCategory_mappingSpace_of_isGoodDeltaMonoidal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat InfinityCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C : SSet.{u + 1}} {p : C ⟶ NDelta.{u + 1} (m + 1)}
  {A B : NDelta.{u + 1} (m + 1) ⟶ C}

/-- **The bimodules between two algebras in a good infinity-category are good.** -/
theorem isGoodDeltaMonoidal_deltaBimodules (hp : IsGoodDeltaMonoidal.{u} (m + 1) p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u + 1} (m + 1))) p A)
    (hB : IsDeltaAlg (𝟙 (NDelta.{u + 1} (m + 1))) p B) :
    IsGoodDeltaMonoidal.{u} m (deltaBimodules.proj p A B) :=
  isGoodDeltaMonoidal_proj hp hA hB (isCoCartesianFibration_proj hp hA hB)

/-- The inclusion of one axis is an inclusion of axes. -/
theorem incl_eq_axes {n : ℕ} (σ : Fin 1 ↪ Fin n) : NDelta.incl.{u} (σ 0) = NDelta.axes σ := by
  have h : 𝟭 (DeltaN.{u} 1) = DeltaN.incl 0 := DeltaN.functor_ext fun j => by
    obtain rfl := Subsingleton.elim j 0
    rfl
  exact congrArg (fun F : DeltaN.{u} 1 ⥤ DeltaN.{u} n => nerveMap F.op)
    ((DeltaN.incl_comp_axes σ 0).symm.trans (congrArg (· ⋙ DeltaN.axes.{u} σ) h.symm))

/-- A good infinity-category with compatible tensor products has good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_of_isGoodDeltaMonoidal {n : ℕ} {D : SSet.{u + 1}}
    {q : D ⟶ NDelta.{u + 1} n} (hq : IsGoodDeltaMonoidal.{u} n q) (k : Fin n) (E : SSet.{u + 1})
    (r : E ⟶ NDelta.{u + 1} 1) (hr : IsUnderlyingMonoidal q k r) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨-, t, ht⟩ := hr
  let σ : Fin 1 ↪ Fin n := ⟨fun _ => k, Function.injective_of_subsingleton _⟩
  exact Checks.GoodRelativeTensor.hasGoodRelativeTensorProducts_of_isGoodMonoidal
    (hq.2.1 σ E r ⟨t, incl_eq_axes σ ▸ ht⟩)

/-- **The recursion of the higher Morita category** of a good infinity-category: the morphisms
between the objects given by two algebras form the higher Morita category of the bimodules between
them. -/
theorem isHigherMoritaCategory_mappingSpace_of_isGoodDeltaMonoidal
    {X : NUpleSimplicialSpace.{u + 1} (m + 1 + 1)} (hp : IsGoodDeltaMonoidal.{u} (m + 1) p)
    (P : MoritaPresentation p X) (hA : IsDeltaAlg (𝟙 (NDelta.{u + 1} (m + 1))) p A)
    (hB : IsDeltaAlg (𝟙 (NDelta.{u + 1} (m + 1))) p B)
    {a b : ((underlyingSegal (m + 1 + 1)).obj P.uple).Obj}
    (ha : objMap ((underlyingSegalCounit (m + 1 + 1)).app P.uple ≫ P.toMaps) a = algObj A)
    (hb : objMap ((underlyingSegalCounit (m + 1 + 1)).app P.uple ≫ P.toMaps) b = algObj B) :
    IsHigherMoritaCategory (deltaBimodules.proj p A B)
      (X.mappingSpace (objMap P.toCategory a) (objMap P.toCategory b)) := by
  have hg := isGoodDeltaMonoidal_deltaBimodules hp hA hB
  exact isHigherMoritaCategory_mappingSpace_deltaBimodules P hA hB hg.1
    (hasGoodRelativeTensorProducts_of_isGoodDeltaMonoidal hg) ha hb

end Checks.MoritaMapping

end
