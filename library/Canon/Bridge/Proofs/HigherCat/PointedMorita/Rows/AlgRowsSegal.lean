/-
The Segal conditions of `Γ`-objects of composite algebras in pointed rows.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.AlgDirectionsCompatible
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.PointedSquares
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalRows

/-!
# Composite algebras in pointed rows form uple Segal spaces

A multi-index of a `Γ`-object of composite algebras in rows has three kinds of entries: those of
the shapes of the algebras, that of the maps of algebras and those of the rows.  The values of
the `Γ`-object of composite algebras in the rows of pointed objects of a presentation of a
complete `S` are Segal spaces in each of them, if these rows are compatible with geometric
realizations.

## Main results

* `HigherCat.Bridge.exists_isAlgRows_isNUpleSegal`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace HigherCat.Bridge

/-- The rows of pointed objects of a compatible presentation of a complete `S` have a `Γ`-object
of composite algebras whose values are uple Segal spaces. -/
theorem exists_isAlgRows_isNUpleSegal {n : ℕ} (hn : 1 ≤ n) {m : ℕ}
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)} (hS : IsSymmetricMonoidalComplete S)
    {𝒱 𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u}}
    {U : 𝒱' ⟶ 𝒱} (h : IsRowPresentation π S)
    (hU : ∀ l, IsPointedObjects (π.app l) (π'.app l) (U.app l))
    (hc : IsCompatibleRows (nerve (DeltaCat.{u} 1)ᵒᵖ) π') :
    ∃ Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m),
      IsAlgRows π' n Y ∧ ∀ k, IsNUpleSegal (Y.obj k) := by
  obtain ⟨hπ, Y₀, -, -, -, hY₀, -⟩ := id h
  have hπ' : ∀ l, InfinityCat.IsSymmetricMonoidal (π'.app l) := fun l => (hU l).1
  have := hπ' (op (zeroIndex m))
  have hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱'.obj (op (zeroIndex m))) _⦋1⦌),
      IsCoCartesianEdge (π'.app (op (zeroIndex m))) e →
        IsCoCartesianEdge (π'.app (op l)) ((𝒱'.map (toZero l).op).app _ e) := fun l e he =>
    (hU _).isCoCartesianEdge_map (hU _) (U.naturality (toZero l).op)
      (isCoCartesianEdge_map_toZero hπ hY₀ l) he
  have hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric (π'.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r :=
    fun _ _ hr => hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric hc.1 hr
  obtain ⟨Y, hY⟩ := exists_isAlgRows hπ' hdeg hn hgood
  refine ⟨Y, hY, fun k i K => ?_⟩
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.lastCases with
    | last => exact isSegalSpace_slice_castAdd_last hπ' hdeg hn hgood hY k K
    | cast i => exact isSegalSpace_slice_of_pointedRows hS h hU hc hY k i K
  | right i =>
    exact isSegalSpace_slice_natAdd hπ' hdeg
      (fun l c j => isHomotopyPullback_coreMap_imageFibre_degeneracy_pointed hU hS h c j l)
      (fun i l p q c j =>
        isHomotopyPullback_coreMap_imageFibre_segal_pointed hU hS h c j i l p q)
      hn hgood hY k i K

end HigherCat.Bridge
