/-
The surfaces of the type of a product.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.CommonEnd
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.HasType
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.Types

/-!
# The product of a smoothing with an interval

The type `ClarkMorrisonWalker.DisorientedSurface.product T` is that of the smooth disoriented
surfaces from `T` to `T` which can be glued on every surface that ends at `T` without changing it.

## Main result

* `ClarkMorrisonWalker.SmoothCobordism.hasType_product_iff`
-/

namespace ClarkMorrisonWalker.SmoothCobordism

variable {T : DisorientedSmoothing} {X : SmoothCobordism T T}

/-- **The product with an interval.**  A smooth disoriented surface from `T` to `T` has the type of
the product if and only if no surface changes, up to homeomorphisms relative to the boundary, when a
copy of it is glued on. -/
theorem hasType_product_iff : X.HasType (.product T) ↔
    ∀ (S : DisorientedSmoothing) (M N : SmoothCobordism S T) (X' : SmoothCobordism T T),
      X.Homeomorphic X' → Nonempty (M.Gluing X' N) → N.Homeomorphic M := by
  refine ⟨fun hX S M N X' h ⟨G⟩ => ?_, fun h => ?_⟩
  · obtain ⟨Y, hM⟩ := M.exists_hasType
    exact ((hM.comp (hX.of_homeomorphic h) G).of_isHomeomorphic
      Y.isHomeomorphic_comp_product).homeomorphic hM
  · obtain ⟨Y, hX⟩ := X.exists_hasType
    obtain ⟨P, hP⟩ := exists_smoothCobordism (.product T)
    obtain ⟨P', X', N, hP', hX', G⟩ := P.exists_gluing X
    have hN := ((hP' _ hP).comp (hX' _ hX) G.some).of_isHomeomorphic Y.isHomeomorphic_product_comp
    have hPN := (h T P' N X' (hX.homeomorphic (hX' _ hX)) G)
    exact hX.of_isHomeomorphic ((hN.of_homeomorphic hPN).isHomeomorphic (hP' _ hP))

end ClarkMorrisonWalker.SmoothCobordism
