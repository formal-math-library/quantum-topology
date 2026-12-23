/-
Connected fillings lie in the span of the fillings with one manifold.
-/
import Canon.DGGPR.Proofs.StateSpace.UpperBound.SurgeryChain
import Canon.Homfly.GraphBasis.Proofs.Manifold.SurgeryStep
import Canon.Lemmas.CGP.DiffeomorphicEquivalence

/-!
# The manifold of a filling may be fixed

Connected fillings of a connected surface are joined by single surgeries, so with the law of the
trade the vector of every one lies in the span of the vectors of the fillings with one given
connected manifold.

## Main definitions

* `SkeinStructure.GraphBasis.manifoldVectors`.

## Main results

* `SkeinStructure.GraphBasis.fillingVector_mem_span_manifoldVectors`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR Set

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type w} [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}

/-- The vectors of the fillings with the manifold `B`: any graph, any weight. -/
def manifoldVectors
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty) {S : DecoratedSurface C}
    (B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface) :
    Set (obj S) :=
  {x | ∃ (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) B) (n : ℤ),
    x = fillingVector map u (⟨B, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S)}

variable {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The manifold may be fixed.**  The vector of a connected filling lies in the span of the
vectors of the fillings with any given connected manifold. -/
theorem fillingVector_mem_span_manifoldVectors (hT : IsLocalTheory θ obj map μ u) {G A : C}
    (htrade : HasTradeLaw map u G A) {a : k} (ha : a ≠ 0)
    (hloop : RibbonDiagramB.eval θ (loopExpr A) =
      a • RibbonDiagramB.eval θ (RibbonDiagramB.id FreeMonoidalCategory.unit))
    {S : DecoratedSurface C} [Nonempty S.surface.carrier]
    (B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    [ConnectedSpace B.carrier] (W : DecoratedCobordism DecoratedSurface.empty S)
    [ConnectedSpace W.toBordismB.carrier] :
    fillingVector map u W ∈ Submodule.span k (manifoldVectors map u B) := by
  let P : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface → Prop :=
    fun X => ∀ (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) X) (n : ℤ),
      fillingVector map u (⟨X, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S) ∈
        Submodule.span k (manifoldVectors map u B)
  suffices h : P W.toBordismB from h W.graph W.weight
  refine BordismB.induction_surgery (P := P) B W.toBordismB
    (fun V V' e _ _ he hV T n => ?_) (fun V V' τ σ f _ _ h hV T n => ?_)
    fun T n => Submodule.subset_span ⟨T, n, rfl⟩
  · have e' : fillingVector map u (⟨V', T, n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
        fillingVector map u
          (⟨V, T.map e.symm he.symm, n⟩ : DecoratedCobordism DecoratedSurface.empty S) :=
      congrArg (fun m => (u.hom ≫ m).hom (1 : k)) (hT.functor.map_congr _ _
        ⟨e.symm, he.symm, (T.figure_map e.symm he.symm).symm, rfl⟩)
    rw [e']
    exact hV _ n
  · rw [show τ = fun _ => τ 0 from funext fun i => by rw [Subsingleton.elim i 0],
      show σ = fun _ => σ 0 from funext fun i => by rw [Subsingleton.elim i 0]] at h
    obtain ⟨N, c, hN⟩ := exists_filling_before_surgery hT htrade ha hloop h T n
    rw [hN]
    exact Submodule.smul_mem _ c (hV N n)

end SkeinStructure.GraphBasis

end
