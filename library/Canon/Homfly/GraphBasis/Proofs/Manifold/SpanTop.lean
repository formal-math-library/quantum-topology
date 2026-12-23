/-
The fillings with one connected manifold span the space of a connected surface.
-/
import Canon.Homfly.GraphBasis.Proofs.Manifold.Chain
import Canon.Homfly.GraphBasis.Proofs.Manifold.ClosedPart
import Canon.Lemmas.SkeinStructure.Interface.UniversalConstruction

/-!
# One manifold spans

A closed part of a filling only multiplies its vector by a number, so the connected fillings
span, and with the law of the trade those with one manifold.

## Main results

* `SkeinStructure.GraphBasis.exists_fillingVector_eq_smul`.
* `SkeinStructure.GraphBasis.span_manifoldVectors_eq_top`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR Set TopologicalSpace

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type w} [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {S : DecoratedSurface C}

/-- **Connected fillings are enough.**  The vector of a filling of a connected surface is a
multiple of that of a connected one. -/
theorem exists_fillingVector_eq_smul (hT : IsLocalTheory θ obj map μ u)
    [ConnectedSpace S.surface.carrier] (W : DecoratedCobordism DecoratedSurface.empty S) :
    ∃ (W₀ : DecoratedCobordism DecoratedSurface.empty S) (c : k),
      ConnectedSpace W₀.toBordismB.carrier ∧
        fillingVector map u W = c • fillingVector map u W₀ := by
  let y₀ : EuclideanHalfSpace 1 × S.surface.carrier :=
    (Manifold.halfLineMk 0, Classical.arbitrary _)
  let x₀ := W.toBordismB.outCollar y₀
  let U : Opens W.toBordismB.carrier := ⟨connectedComponent x₀, isOpen_connectedComponent⟩
  have : PreconnectedSpace (EuclideanHalfSpace 1) :=
    Function.Surjective.connectedSpace (f := Manifold.halfLineMk)
      (fun t => ⟨_, Manifold.halfLineMk_coord t⟩) Manifold.continuous_halfLineMk
      |>.toPreconnectedSpace
  have hout : range W.toBordismB.outCollar ⊆ U :=
    (isPreconnected_range W.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous)
      |>.subset_connectedComponent (mem_range_self y₀)
  obtain ⟨X, W₀, hW₀, hg⟩ :=
    exists_isGluing_closedPart W U isClosed_connectedComponent hout
  refine ⟨W₀, u.inv.hom ((map X).hom (u.hom.hom (1 : k))),
    hW₀ isConnected_connectedComponent, ?_⟩
  set y := (map X).hom (u.hom.hom (1 : k))
  have hy : y = u.inv.hom y • u.hom.hom (1 : k) := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact (congrArg (fun e => e.hom y) u.inv_hom_id).symm
  show (u.hom ≫ map W).hom (1 : k) = _
  rw [hT.functor.map_comp X W₀ W hg]
  show (map W₀).hom y = u.inv.hom y • (map W₀).hom (u.hom.hom (1 : k))
  rw [← map_smul, ← hy]

/-- **The manifold may be fixed.**  The fillings with one connected manifold span the space of a
connected surface. -/
theorem span_manifoldVectors_eq_top (hT : IsLocalTheory θ obj map μ u) {G A : C}
    (htrade : HasTradeLaw map u G A) {a : k} (ha : a ≠ 0)
    (hloop : RibbonDiagramB.eval θ (loopExpr A) =
      a • RibbonDiagramB.eval θ (RibbonDiagramB.id FreeMonoidalCategory.unit))
    [ConnectedSpace S.surface.carrier]
    (B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    [ConnectedSpace B.carrier] :
    Submodule.span k (manifoldVectors map u B) = ⊤ := by
  rw [eq_top_iff, ← IsUniversalConstruction.span_fillings hT.universal S, Submodule.span_le]
  rintro _ ⟨W, rfl⟩
  obtain ⟨W₀, c, hW₀, e⟩ := exists_fillingVector_eq_smul hT W
  show fillingVector map u W ∈ _
  rw [e]
  exact Submodule.smul_mem _ c
    (fillingVector_mem_span_manifoldVectors hT htrade ha hloop B W₀)

end SkeinStructure.GraphBasis

end
