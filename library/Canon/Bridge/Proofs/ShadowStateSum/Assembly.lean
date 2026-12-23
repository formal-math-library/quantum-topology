/-
Turaev's shadow formula from the value of one state sum.
-/
import Canon.Bridge.Proofs.Export.Invariant.RTValueFunction
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.ReshetikhinTuraev.Invariant
import Canon.TensorCat.GaussSum
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.BoundarySmoothing
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.IntersectionForm
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.EulerChar
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.LineField
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.StateSum
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.OrientedShadow
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Smoothing.Existence

/-!
# Assembly of the shadow formula

The formula follows from one fact: each normalised state sum is the invariant of every smoothing
of the boundary.  A manifold with a shadow has one with orientable regions; as regions carry line
fields, state sums exist; the Euler characteristics agree and, the invariant of a closed manifold
being unique, the normalised sum depends only on the oriented boundary.

## Main results

* `Geometry.SimplicialComplex.isInvariant_shadowStateSum_of`: the formula from that fact.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat Set
open scoped Manifold

namespace Geometry.SimplicialComplex

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The chosen representatives of the classes of simple objects form a colour family. -/
theorem isColourFamily_out (hF : IsFusion k C) : IsColourFamily (SimpleClass.out (C := C)) := by
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  refine ⟨SimpleClass.finite_of_isFiniteAbelian k C, fun _ => inferInstance, fun S hS => ?_⟩
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso S
  refine ⟨SimpleClass.mk S, ⟨e.symm⟩, fun b ⟨e'⟩ => ?_⟩
  rw [← SimpleClass.mk_out b]
  exact Quotient.sound ⟨e'.symm⟩

/-- **The shadow formula from its input**, the value of a normalised state sum. -/
theorem isInvariant_shadowStateSum_of (θ : 𝟭 C ≅ 𝟭 C) [IsFusion k C] (hC : IsModular k θ)
    (hSimple : ∀ X : C, Simple X → IsSimpleObject k X) (D : k)
    (hD : D ^ 2 = premodularDim k θ) (r : SimpleClass C → k)
    (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out) (hr' : ∀ a, r (SimpleClass.dual k a) = r a)
    (hValue : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
      (W : SimplicialComplex ℝ E) (oW : W.Orientation 4),
      W.IsCombinatorialManifoldWithBoundary 4 → ∀ X : Set E,
        IsFlatSimpleSubpolyhedron X W.space → PolyhedronCollapses W.space X →
          ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
            [IsManifold (𝓡 3) (⊤ : ℕ∞) M] (o : Manifold.Orientation (𝓡 3) M)
            (h : (W.boundary 4).space ≃ₜ M) (z : k),
            oW.IsBoundarySmoothing h o →
              IsShadowStateSum k θ (SimpleClass.out (C := C)) r oW X z →
                ReshetikhinTuraev.IsInvariant k θ D M o
                  (gaussSum k θ (-1) ^ oW.signature *
                    D ^ (-oW.signature - W.eulerChar) * z)) :
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
      (W : SimplicialComplex ℝ E) (oW : W.Orientation 4),
      W.IsCombinatorialManifoldWithBoundary 4 →
        ((∃ X, IsFlatSimpleSubpolyhedron X W.space ∧ PolyhedronCollapses W.space X) →
          ∃ (X : Set E) (T : SimplicialComplex ℝ E), IsFlatSimpleSubpolyhedron X W.space ∧
            PolyhedronCollapses W.space X ∧ T.faces.Finite ∧ T.space = X ∧
              Nonempty T.RegionOrientation) ∧
        ∀ (X : Set E) (T : SimplicialComplex ℝ E),
          IsFlatSimpleSubpolyhedron X W.space → PolyhedronCollapses W.space X →
            T.faces.Finite → T.space = X → Nonempty T.RegionOrientation →
              T.eulerChar = W.eulerChar ∧
              (∃ z, IsShadowStateSum k θ (SimpleClass.out (C := C)) r oW X z) ∧
              (∃ (M : Type) (_ : TopologicalSpace M)
                (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
                (_ : IsManifold (𝓡 3) (⊤ : ℕ∞) M) (o : Manifold.Orientation (𝓡 3) M)
                (h : (W.boundary 4).space ≃ₜ M), oW.IsBoundarySmoothing h o) ∧
              ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
                [IsManifold (𝓡 3) (⊤ : ℕ∞) M] (o : Manifold.Orientation (𝓡 3) M)
                (h : (W.boundary 4).space ≃ₜ M) (z : k),
                oW.IsBoundarySmoothing h o →
                  IsShadowStateSum k θ (SimpleClass.out (C := C)) r oW X z →
                    ReshetikhinTuraev.IsInvariant k θ D M o
                      (gaussSum k θ (-1) ^ oW.signature *
                        D ^ (-oW.signature - W.eulerChar) * z)) ∧
    ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
      [NormedAddCommGroup E'] [NormedSpace ℝ E'] [DecidableEq E']
      (W : SimplicialComplex ℝ E) (oW : W.Orientation 4) (X : Set E)
      (W' : SimplicialComplex ℝ E') (oW' : W'.Orientation 4) (X' : Set E')
      (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) (⊤ : ℕ∞) M] (o : Manifold.Orientation (𝓡 3) M)
      (h : (W.boundary 4).space ≃ₜ M) (h' : (W'.boundary 4).space ≃ₜ M) (z z' : k),
      W.IsCombinatorialManifoldWithBoundary 4 → W'.IsCombinatorialManifoldWithBoundary 4 →
        IsFlatSimpleSubpolyhedron X W.space → PolyhedronCollapses W.space X →
          IsFlatSimpleSubpolyhedron X' W'.space → PolyhedronCollapses W'.space X' →
            oW.IsBoundarySmoothing h o → oW'.IsBoundarySmoothing h' o →
              IsShadowStateSum k θ (SimpleClass.out (C := C)) r oW X z →
                IsShadowStateSum k θ (SimpleClass.out (C := C)) r oW' X' z' →
                  gaussSum k θ (-1) ^ oW.signature * D ^ (-oW.signature - W.eulerChar) * z =
                    gaussSum k θ (-1) ^ oW'.signature *
                      D ^ (-oW'.signature - W'.eulerChar) * z' := by
  refine ⟨fun {E} _ _ _ W oW hW => ⟨exists_shadow_regionOrientation W oW hW, fun X T hX hWX hT hTX hε =>
    ⟨eulerChar_eq_of_polyhedronCollapses hW.1 hT hTX hWX, ?_,
      oW.exists_isBoundarySmoothing hW, fun M _ _ _ o h z => hValue W oW hW X hX hWX M o h z⟩⟩, ?_⟩
  · refine exists_isShadowStateSum k (isColourFamily_out k hC.1.1) hC.1.2 hr (fun i j ⟨e⟩ => ?_) hX hT hTX hε.some fun Y => ?_
    · rw [← hr' i, SimpleClass.dual_eq_of_exactPairing_out k i j ⟨exactPairingCongrRight e⟩]
    · obtain ⟨_, x, hx, rfl⟩ := Y
      exact exists_regionLineField W oW hW hX hx
  · intro E E' _ _ _ _ _ _ W oW X W' oW' X' M _ _ _ o h h' z z' hW hW' hX hWX hX' hWX' hs hs' hz hz'
    have : CompactSpace (W.boundary 4).space := isCompact_iff_compactSpace.1
      (isCompact_space_of_finite_faces (finite_boundary hW.1 4))
    have : CompactSpace M := h.compactSpace
    have : T2Space M := h.t2Space
    obtain ⟨x, hx, -⟩ := Export.exists_forall_isInvariant_iff (o := o) hC hSimple hD
    rw [(hx _).1 (hValue W oW hW X hX hWX M o h z hs hz),
      (hx _).1 (hValue W' oW' hW' X' hX' hWX' M o h' z' hs' hz')]

end Geometry.SimplicialComplex
