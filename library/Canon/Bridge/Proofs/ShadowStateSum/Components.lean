/-
The shadow formula reduces to connected manifolds.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Components.Invariant
import Canon.Bridge.Proofs.ShadowStateSum.Components.Signature
import Canon.Bridge.Proofs.ShadowStateSum.Components.StateSum
import Canon.Homfly.GraphBasis.Proofs.Closed.Anomaly
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# Reduction of the shadow formula to connected manifolds

When the shadow formula holds for every connected manifold it holds for all of them: a manifold in
several components is cut into two pieces, and the signature, the Euler characteristic and the
state sum of a shadow, and the invariant of the smoothed boundary, follow the cut.

## Main results

* `Canon.ShadowRow.isInvariant_of_connected`: the reduction.
-/

open Set Geometry Geometry.SimplicialComplex Canon.GluingSpines CategoryTheory MonoidalCategory
  TensorCat
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.ShadowRow

universe w v u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : k} {r : TensorCat.SimpleClass C → k} [IsFusion k C]

/-- **The shadow formula reduces to connected manifolds.** -/
theorem isInvariant_of_connected (hC : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ)
    (hconn : ∀ (W : SimplicialComplex ℝ E) (oW : W.Orientation 4),
      W.IsCombinatorialManifoldWithBoundary 4 → IsConnected W.space →
        ∀ X : Set E, IsFlatSimpleSubpolyhedron X W.space → PolyhedronCollapses W.space X →
          ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
            [IsManifold (𝓡 3) (⊤ : ℕ∞) M] (o : Manifold.Orientation (𝓡 3) M)
            (h : (W.boundary 4).space ≃ₜ M) (z : k), oW.IsBoundarySmoothing h o →
              IsShadowStateSum k θ (TensorCat.SimpleClass.out (C := C)) r oW X z →
                ReshetikhinTuraev.IsInvariant k θ D M o
                  (TensorCat.gaussSum k θ (-1) ^ oW.signature *
                    D ^ (-oW.signature - W.eulerChar) * z))
    (W : SimplicialComplex ℝ E) (oW : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (X : Set E)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hcol : PolyhedronCollapses W.space X)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) (⊤ : ℕ∞) M] (o : Manifold.Orientation (𝓡 3) M)
    (h : (W.boundary 4).space ≃ₜ M) (z : k) (hs : oW.IsBoundarySmoothing h o)
    (hz : IsShadowStateSum k θ (TensorCat.SimpleClass.out (C := C)) r oW X z) :
    ReshetikhinTuraev.IsInvariant k θ D M o
      (TensorCat.gaussSum k θ (-1) ^ oW.signature * D ^ (-oW.signature - W.eulerChar) * z) := by
  induction hn : W.faces.ncard using Nat.strong_induction_on generalizing W X M z with
  | _ n ih =>
    subst hn
    have hXW : X ⊆ W.space := fun x hx => by
      obtain ⟨g, m, -, -, hg0, hgW, -, -⟩ := hX.2 x hx
      exact hg0 ▸ hgW (mem_image_of_mem g ⟨fun _ => by simp, fun _ => by simp⟩)
    by_cases hc : IsConnected W.space
    · exact hconn W oW hW hc X hX hcol M o h z hs hz
    obtain ⟨A, B, hsp, hWA, hWB⟩ := exists_isSplit hW.1 (hX.1.1.mono hXW) hc
    -- the pieces of the shadow and of its state sum
    obtain ⟨hcolA, hneA⟩ := hsp.polyhedronCollapses hcol
    obtain ⟨hcolB, hneB⟩ := hsp.symm.polyhedronCollapses hcol
    have hF : TensorCat.IsFusion k C := hC.1.1
    obtain ⟨a, rfl⟩ := hF.abelian
    have := hF.monoidalPreadditiveB
    have : MonoidalLinear k C := hF.monoidalLinear
    have : Finite (TensorCat.SimpleClass C) := TensorCat.SimpleClass.finite_of_isFiniteAbelian k C
    obtain ⟨T, hT, hTX⟩ : ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = X := by
      obtain ⟨-, -, -, -, -, T, -, -, -, -, -, hT, hTX, -⟩ := hz
      exact ⟨T, hT, hTX⟩
    obtain ⟨zA, zB, hzA, hzB, rfl⟩ :=
      hsp.exists_isShadowStateSum hXW (hneA hWA) (hneB hWB) hz
    -- the two parts of the smoothing
    have hbW : (W.boundary 4).space ⊆ W.space :=
      iUnion₂_subset fun s hs => W.convexHull_subset_space hs.1
    have hclosed : ∀ {S : Set E}, IsClosed S → IsClosed (h.symm ⁻¹' (Subtype.val ⁻¹' S)) :=
      fun hS => (hS.preimage continuous_subtype_val).preimage h.symm.continuous
    have hcompl : ∀ {A B : Set E}, IsSplit W.space A B →
        (h.symm ⁻¹' (Subtype.val ⁻¹' A))ᶜ = h.symm ⁻¹' (Subtype.val ⁻¹' B) := fun hsp =>
      Set.ext fun y => ⟨(hsp.subset_union (hbW (h.symm y).2)).resolve_left,
        fun hB hA => hsp.disjoint.notMem_of_mem_left hA hB⟩
    let U : TopologicalSpace.Opens M := ⟨h.symm ⁻¹' (Subtype.val ⁻¹' A),
      hcompl hsp.symm ▸ (hclosed hsp.isClosed_right).isOpen_compl⟩
    let V : TopologicalSpace.Opens M := ⟨h.symm ⁻¹' (Subtype.val ⁻¹' B),
      hcompl hsp ▸ (hclosed hsp.isClosed_left).isOpen_compl⟩
    have : CompactSpace (W.boundary 4).space :=
      isCompact_iff_compactSpace.1 ((hW.1.subset fun _ hs => hs.1).isCompact_biUnion fun s _ =>
        s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    have : CompactSpace M := h.compactSpace
    have : T2Space M := h.t2Space
    -- each piece by induction
    have piece : ∀ {A B : Set E} (hsp : IsSplit W.space A B), (W.space ∩ B).Nonempty →
        (X ∩ A).Nonempty → PolyhedronCollapses (W.space ∩ A) (X ∩ A) →
        ∀ (U : TopologicalSpace.Opens M), (∀ x, h x ∈ U ↔ (x : E) ∈ A) → ∀ {z : k},
        IsShadowStateSum k θ (TensorCat.SimpleClass.out (C := C)) r (restrictOrientation oW A) (X ∩ A) z →
        ReshetikhinTuraev.IsInvariant k θ D U (o.restrictOpens U)
          (TensorCat.gaussSum k θ (-1) ^ (restrictOrientation oW A).signature *
            D ^ (-(restrictOrientation oW A).signature - (restrict W A).eulerChar) * z) := by
      intro A B hsp hWB hXA hcolA U hU z hz
      obtain ⟨h', hs'⟩ := hsp.exists_isBoundarySmoothing hs U hU
      subst hTX
      have hTs : IsSplit T.space A B := hsp.mono hXW
      have hTA : (restrict T A).faces.Finite := hT.subset fun _ hs => hs.1
      refine ih _ (hsp.ncard_lt hW.1 hWB) (restrict W A) (restrictOrientation oW A)
        (hsp.isManifold hW) (T.space ∩ A)
        (hsp.isFlatSimpleSubpolyhedron hXW hX hXA ⟨_, hTA, hTs.space_restrict⟩)
        (hsp.space_restrict ▸ hcolA) U (o.restrictOpens U) h' z hs' hz rfl
    have hA := piece hsp hWB (hneA hWA) hcolA U (fun x => by simp [U]) hzA
    have hB := piece hsp.symm hWA (hneB hWB) hcolB V (fun x => by simp [V]) hzB
    have hprod := isInvariant_mul_of_opens k o U V (hcompl hsp).symm hA hB
    -- the normalisation is multiplicative
    have hq := SkeinStructure.GraphBasis.anomaly_ne_zero hC hS hD
    obtain ⟨hD0, hΔ⟩ := div_ne_zero_iff.1 hq
    convert hprod using 1
    rw [hsp.signature_add hW.1 oW, hsp.eulerChar_add hW.1, zpow_add₀ hΔ,
      show ∀ a b c d : ℤ, -(a + b) - (c + d) = (-a - c) + (-b - d) by intros; ring,
      zpow_add₀ hD0]
    ring

end Canon.ShadowRow

end
