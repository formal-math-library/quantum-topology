/-
The graphs in one connected manifold span the spaces of every theory of a modular category.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.WeightShift
import Canon.Homfly.GraphBasis.Proofs.Manifold.SpanTop
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Spanning.SpineVectors

/-!
# One manifold spans in every theory

In the theory built from the closed invariant the vectors of the graphs in one connected manifold
span the space of its boundary, when this is connected, whatever the colours of the marked
points.  Every theory of the category is isomorphic to it by a map that carries vectors of
fillings to vectors of the same fillings, so the same holds in it; the weight is immaterial.

## Main results

* `FieldTheoryResults.Orbifold.span_manifoldVectors_eq_top`: graphs in one manifold span.
* `FieldTheoryResults.Orbifold.span_graphVectors_eq_top`: the same at one weight.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory DGGPR DefectTQFT SkeinStructure.GraphBasis

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- **Graphs in one manifold span.**  In every theory of a modular category the vectors of the
fillings with one connected manifold span the space of a connected surface, which is
finite-dimensional. -/
theorem span_manifoldVectors_eq_top (hθ : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) (S : DecoratedSurface C)
    [ConnectedSpace S.surface.carrier]
    (B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    [ConnectedSpace B.carrier] :
    Module.Finite k (Z.obj S) ∧
      Submodule.span k (manifoldVectors Z.map Z.unit B) = ⊤ := by
  classical
  have : Finite (TensorCat.SimpleClass C) := hθ.2.1
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  obtain ⟨obj, map, μ, u, hT, hloc, -, hfin, hval⟩ := exists_graphTheory (C := C) hθ hS hr
    (hasUniqueInvariant (C := C) hθ) (anomaly_ne_zero hθ hS hr) (exists_spansBeside hθ hS hr)
  obtain ⟨a, ha, hloop⟩ := exists_eval_loopExpr_unit (C := C) hθ
  obtain ⟨G, htrade⟩ := exists_hasTradeLaw hθ hS hr hloc.functor hloc.universal hval (𝟙_ C)
  obtain ⟨Φ, hnat, -, hu⟩ := exists_iso_theory hθ hS hr Z hT
  refine ⟨have := hfin S; Module.Finite.equiv (Φ S).toLinearEquiv, ?_⟩
  have h := congrArg (Submodule.map (Φ S).hom.hom)
    (SkeinStructure.GraphBasis.span_manifoldVectors_eq_top hloc htrade ha hloop B (S := S))
  rw [Submodule.map_span, Submodule.map_top,
    LinearMap.range_eq_top.2 (show Function.Surjective (Φ S).hom.hom from
      (Φ S).toLinearEquiv.surjective)] at h
  rw [← h]
  congr 1
  ext x
  have key : ∀ N : DecoratedCobordism DecoratedSurface.empty S,
      (Φ S).hom.hom (SkeinStructure.GraphBasis.fillingVector map u N) =
        SkeinStructure.GraphBasis.fillingVector Z.map Z.unit N := fun N =>
    congrArg (fun f => (ModuleCat.Hom.hom f) (1 : k))
      (show (u.hom ≫ map N) ≫ (Φ S).hom = Z.unit.hom ≫ Z.map N by
        rw [Category.assoc, hnat, ← Category.assoc, hu])
  constructor
  · rintro ⟨T, n, rfl⟩
    exact ⟨_, ⟨T, n, rfl⟩, key _⟩
  · rintro ⟨_, ⟨T, n, rfl⟩, rfl⟩
    exact ⟨T, n, key _⟩

/-- **The graphs in one manifold at one weight span.** -/
theorem span_graphVectors_eq_top (hθ : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) (S : DecoratedSurface C)
    [ConnectedSpace S.surface.carrier]
    (B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    [ConnectedSpace B.carrier] (n : ℤ) :
    Submodule.span k (Set.range fun T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) B =>
      DefectTQFT.fillingVector Z.map Z.unit
        (⟨B, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S)) = ⊤ := by
  refine eq_top_iff.2 ((span_manifoldVectors_eq_top hθ hS hr Z S B).2.ge.trans
    (Submodule.span_le.2 ?_))
  rintro _ ⟨T, m, rfl⟩
  obtain ⟨c, hc⟩ := DefectTQFT.MappingCylinder.exists_weightFactor Z.isGraphTQFT.1
  let M : DecoratedCobordism DecoratedSurface.empty S := ⟨B, T, n⟩
  show (Z.unit.hom ≫ Z.map (DefectTQFT.MappingCylinder.reweight M m)).hom (1 : k) ∈ _
  rw [hc, Linear.comp_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)

end FieldTheoryResults.Orbifold

end
