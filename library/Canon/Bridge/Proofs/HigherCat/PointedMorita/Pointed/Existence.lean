/-
Existence of pointed Morita categories from that of composite algebras in pointed rows.
-/
import Canon.Bridge.Proofs.HigherCat.Completion.UnderlyingMonoid
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Compatible
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Exists

/-!
# Existence of pointed Morita categories

The pointed rows of compatible rows have good relative tensor products, so a pointed Morita
category is the completion of any uple Segal `Γ`-object of composite algebras in them.  The maps
between rows of pointed objects keep coCartesian edges if those between the rows do.

## Main results

* `InfinityCat.IsPointedObjects.isCoCartesianEdge_map`
* `HigherCat.exists_isPointedMoritaGamma_of_algRows`
-/

universe u v w

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace InfinityCat

variable {X X' Y Y' : SSet.{u}} {q : X ⟶ NFin.{u}} {q' : X' ⟶ NFin.{u}} {U : X' ⟶ X}
  {p : Y ⟶ NFin.{u}} {p' : Y' ⟶ NFin.{u}} {W : Y' ⟶ Y}

/-- A map of pointed objects over a map that keeps coCartesian edges keeps them. -/
theorem IsPointedObjects.isCoCartesianEdge_map (hU : IsPointedObjects q q' U)
    (hW : IsPointedObjects p p' W) {F : X' ⟶ Y'} {F₀ : X ⟶ Y} (hF : F ≫ W = U ≫ F₀)
    (hF₀ : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F₀.app _ e)) {e : X' _⦋1⦌}
    (he : IsCoCartesianEdge q' e) : IsCoCartesianEdge p' (F.app _ e) := by
  obtain ⟨-, hWfun, -, hWall, -⟩ := hW
  rw [← hWfun.1]
  refine (hWall _).comp ?_
  have h := hF₀ _ (hU.2.1.2 e he)
  exact (congrArg (fun φ : X' ⟶ Y => φ.app _ e) hF).symm ▸ h

end InfinityCat

namespace HigherCat

/-- A family of uple Segal spaces of positive degree has a completion of the underlying fold
Segal spaces, member by member. -/
theorem exists_completion_of_pos {N : ℕ} (hN : 0 < N) {J : Type v} [Category.{w} J]
    (Y : J ⥤ NUpleSimplicialSpace.{u} N) (hY : ∀ j, IsNUpleSegal (Y.obj j)) :
    ∃ (B : J ⥤ NUpleSimplicialSpace.{u} N) (i : Y ⋙ underlyingSegal N ⟶ B),
      ∀ j, IsCompletion (i.app j) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨B, i, hi, -⟩ := Bridge.exists_completion_underlyingSegal Y hY
  exact ⟨B, i, hi⟩

/-- A compatible higher category has a pointed Morita category as soon as compatible rows of
pointed objects of its presentations have uple Segal `Γ`-objects of composite algebras. -/
theorem exists_isPointedMoritaGamma_of_algRows {m : ℕ} (n : ℕ)
    (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m))
    (hK : IsCompatibleWithColimitsGamma (nerve (DeltaCat.{u} 1)ᵒᵖ) S)
    (hY : ∀ (𝒱 𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
      (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u})
      (U : 𝒱' ⟶ 𝒱), IsRowPresentation π S →
      (∀ l, IsPointedObjects (π.app l) (π'.app l) (U.app l)) →
      IsCompatibleRows (nerve (DeltaCat.{u} 1)ᵒᵖ) π' →
      ∃ Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m),
        IsAlgRows π' n Y ∧ ∀ k, IsNUpleSegal (Y.obj k)) :
    ∃ Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m), IsPointedMoritaGamma S n Alg := by
  obtain ⟨𝒱, π, hπ, hc⟩ := hK
  obtain ⟨𝒱', π', U, hU⟩ := exists_pointedRows π hπ.1
  obtain ⟨k₀, hk₀⟩ := exists_isStronglyInitial_nDelta.{u}
  obtain ⟨Y, hYalg, hYseg⟩ := hY 𝒱 𝒱' π π' U hπ hU (isCompatibleRows_pointed hk₀ hπ.1 hU hc)
  obtain ⟨B, i, hi⟩ := exists_completion_of_pos (by omega) Y hYseg
  exact ⟨B, 𝒱, 𝒱', π, π', U, hπ, hU,
    fun _ _ hr => hasGoodRelativeTensorProducts_pointed hπ.1 hU hc hr, Y, i, hYalg, hi⟩

end HigherCat
