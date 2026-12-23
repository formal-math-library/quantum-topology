import Canon.DGGPR.StateSpace.Proofs.Closed.Values
import Canon.DGGPR.StateSpace.Proofs.GraphValue.Existence
import Canon.DGGPR.StateSpace.Proofs.Surgery.Unique

/-!
# The values of closed bichrome cobordisms over a modular category

## Main results

* `DGGPR.exists_closedValue`: every admissible one has exactly one value.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory TensorCat

universe v

namespace DGGPR

/-- **Over a modular category every admissible closed bichrome cobordism has exactly one value**,
invariant under diffeomorphisms and multiplicative. -/
theorem exists_closedValue {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] (hC : IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
    {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : IsDualCoend (𝟭 C) F i} {w : F ⊗ F ⟶ 𝟙_ C}
    (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w) {Λ : 𝟙_ C ⟶ F}
    (hΛ : Lyubashenko.IsNonzeroIntegral hF Λ)
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {D δ : k}
    (hR : Lyubashenko.IsRenormalizationPair k θ i Λ D δ) :
    ∃ Z : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty → k,
      (∀ X, X.IsAdmissible → ∀ z, IsClosedValue k θ hF Λ t D δ X z ↔ z = Z X) ∧
      (∀ X X', X.toDecorated.IsDiffeomorphic X'.toDecorated → Z X = Z X') ∧
      ∀ M N X, M.toDecorated.IsGluing N.toDecorated X.toDecorated → Z X = Z M * Z N := by
  obtain ⟨a, rfl⟩ := hC.1.abelian
  have : Nontrivial C := by
    obtain ⟨X, hX⟩ := (inferInstance : Limits.HasZeroObject C)
    exact ⟨X, 𝟙_ C, fun h => Simple.not_isZero (𝟙_ C) (h ▸ hX)⟩
  exact exists_isClosedValue_iff hR
    (fun _ _ _ _ _ _ _ hz hz' => hz.unique hC h1 hθ hu hw hnd hz') fun G hG ⟨r, V, hV, hr⟩ =>
      ⟨V, IsBichrome.exists_isGraphValueAt k hθ hΛ ht hG hV hr⟩

end DGGPR
