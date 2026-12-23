/-
The shadow formula from the pictures of the boundary in rows.
-/
import Canon.Bridge.Proofs.Export.Invariant.RTValueFunction
import Canon.Bridge.Proofs.ShadowStateSum.Components
import Canon.Bridge.Proofs.ShadowStateSum.Descent
import Canon.Bridge.Proofs.ShadowStateSum.Rows.StateSum
import Canon.Bridge.Proofs.ShadowStateSum.Value.Refinement
import Canon.Bridge.Proofs.ShadowStateSum.Value.RegionCount
import Canon.Bridge.Proofs.ShadowStateSum.Value.RowCount
import Canon.Bridge.Proofs.ShadowStateSum.Value.RowInvariant
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.BoundarySmoothing
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.GleamSignature

/-!
# The shadow formula from rows

A state sum on a shadow is the weighted sum of the row of any refinement of its triangulation, so
where the smoothed boundary is pictured in such a row, with framings adding up with the half turns
to the gleams, the normalised state sum is its invariant.  The reductions to finite dimension and
to connected manifolds, and the signature of the gleams, then leave one input: those pictures.

## Main results

* `Canon.ShadowRow.isInvariant_shadowStateSum_of_isPicturedIn`: the formula from pictures.
* `Canon.ShadowRow.isInvariant_connected_of_pictures`: the connected case.
* `Canon.ShadowRow.isInvariant_shadowStateSum_of_pictures`: every case.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Topology Geometry Geometry.SimplicialComplex
  Canon.GluingSpines
open scoped Manifold ContDiff

namespace Canon.ShadowRow

open SlicedTangle Canon.StateSum Link CraneYetter
open ChainMail (closeRow)

attribute [local instance high] instBEqOfDecidableEq

universe w v u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : k} {r : TensorCat.SimpleClass C → k}

open Classical in
/-- **The shadow formula from the pictures in a row.** -/
theorem isInvariant_shadowStateSum_of_isPicturedIn (hC : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (hr : ∀ i, r i ^ 2 = TensorCat.twistScalar k θ i.out)
    {W : SimplicialComplex ℝ E} (oW : W.Orientation 4) (hW : W.faces.Finite) {X : Set E}
    (hX : IsClosedPLSimplePolyhedron X) (hcol : PolyhedronCollapses W.space X)
    {T T' : SimplicialComplex ℝ E} (hTX : T.space = X) (h : IsSurfaceRefinement T' T)
    {ε : T.RegionOrientation} {ε' : T'.RegionOrientation} (hε : IsInducedOrientation ε ε')
    (F : T.GermFrame) (F' : T'.GermFrame) [Fintype (Triangle T')] [Nonempty (Triangle T')]
    [Fintype (RowBlock ε' F')] (hK : IsSpineComplex T')
    {region region' : Finset E → Regions X}
    (hreg : ∀ t ∈ T.faces, t.card = 3 → (region t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))
    (hreg' : ∀ t ∈ T'.faces, t.card = 3 → (region' t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))
    (L : ∀ Y : Regions X, RegionLineField oW X Y.1) {g : Regions X → ℤ}
    (hg : ∀ Y, IsHalfTurnCount (L Y).gleam (g Y)) (n : Triangle T' → ℤ)
    (hgleam : ∀ Y, g Y = ∑ Δ with region' Δ.1 = Y, (2 * n Δ + rowHalves ε' F' Δ))
    (hsign : ∀ [Fintype (Regions X)],
      ∀ q : QuadraticForm ℝ (ShadowSignature.fluxFree h.finite' ε' region'),
      (∀ z, q z = ∑ Y, (L Y).gleam * z.1 Y ^ 2) → oW.signature = (sigPos q : ℤ) - sigNeg q)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    (hpic : ∀ turn : Triangle T' → ℝ → ℝ,
      (∀ Δ, Continuous (turn Δ) ∧ (∀ x ≤ 1 / 4, turn Δ x = 0) ∧ ∀ x, 3 / 4 ≤ x → turn Δ x = n Δ) →
        IsPicturedIn (rowData ε' F' hK n) turn o) :
    ReshetikhinTuraev.IsInvariant k θ D M o
      (TensorCat.gaussSum k θ (-1) ^ oW.signature * D ^ (-oW.signature - W.eulerChar) *
        shadowStateSum k θ (TensorCat.SimpleClass.out (C := C)) r ε F region
          (fun Y => (L Y).surface.eulerChar) g) := by
  have hF : TensorCat.IsFusion k C := hC.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hC.1.2
  have : Canon.IsModularCategory k C := hC.toOtherModular k
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  let := Fintype.ofFinite (Canon.SimpleClass C)
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (hS s.rep inferInstance)
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  have hTX' : T'.space = X := h.space_eq.trans hTX
  subst hTX'
  have := ShadowSignature.finite_regions h.finite' hX
  let := Fintype.ofFinite (Regions T'.space)
  have := finite_threeJoint ε' F' hK
  have := finite_twoJoint ε' F' hK
  let := Fintype.ofFinite (ThreeJoint ε' F')
  let := Fintype.ofFinite (TwoJoint ε' F')
  obtain ⟨ι, _, b, hb⟩ := exists_basis_rowSum_eq_shadowStateSum ε' F' hK
    (fun _ _ _ _ => region_eq_of_regularEdge h.finite' hX hreg') htw n hr (g := g)
    fun Y => by convert hgleam Y
  have hmain := isInvariant_rowData oW h.finite' rfl hX ε' F' hK hreg' htw hS hD n L hg hgleam
    hsign hpic b
  have hbij : ∀ i : TensorCat.SimpleClass C, Function.Bijective (algebraMap k (End i.out)) :=
    fun i => hS i.out inferInstance
  have hr2 : ∀ i, θ.hom.app i.out = r i ^ 2 • 𝟙 i.out := fun i => by
    rw [hr i, TensorCat.twistScalar_smul_id k θ (hbij i)]
  have hr0 : ∀ i, r i ≠ 0 := fun i h0 => TensorCat.twistScalar_ne_zero k θ (hbij i) <| by
    rw [← hr i, h0]; simp
  have hχ : W.eulerChar = T'.eulerChar :=
    (eulerChar_eq_of_polyhedronCollapses hW h.finite' rfl hcol).symm
  rw [← shadowStateSum_refinement hC.1.2 hr2 hr0 h hε hTX hX hreg hreg' F F', hχ,
    funext fun Y => eulerChar_surface_eq_card h.finite' hX hreg' Y (L Y)]
  have hexp : -oW.signature - T'.eulerChar = -oW.signature + Fintype.card (RowJoint ε' F') -
      Fintype.card (Triangle T') - Fintype.card (RowBlock ε' F') := by
    have := card_rowJoint_sub_card ε' F' hK
    omega
  rw [hexp, ← hb]
  convert hmain
  rfl

open Classical in
/-- **The formula for connected manifolds** from the pictures of a smoothed boundary in the row of
a refinement, in the shape that the reduction to connected manifolds asks. -/
theorem isInvariant_connected_of_pictures (hC : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (hgeo : ∀ (W : SimplicialComplex ℝ E) (oW : W.Orientation 4),
      W.IsCombinatorialManifoldWithBoundary 4 → IsConnected W.space → ∀ X : Set E,
      IsFlatSimpleSubpolyhedron X W.space → PolyhedronCollapses W.space X →
      ∀ (T : SimplicialComplex ℝ E) (ε : T.RegionOrientation), T.faces.Finite → T.space = X →
      ∀ (L : ∀ Y : Regions X, RegionLineField oW X Y.1) (g : Regions X → ℤ),
      (∀ Y, IsHalfTurnCount (L Y).gleam (g Y)) →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
        (h : (W.boundary 4).space ≃ₜ M), oW.IsBoundarySmoothing h o →
      ∃ (T' : SimplicialComplex ℝ E) (ε' : T'.RegionOrientation) (F' : T'.GermFrame)
        (_ : Nonempty (Triangle T')) (hK : IsSpineComplex T')
        (region' : Finset E → Regions X) (n : Triangle T' → ℤ),
        IsSurfaceRefinement T' T ∧ IsInducedOrientation ε ε' ∧
        (∀ t ∈ T'.faces, t.card = 3 →
          (region' t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y)) ∧
        ∀ [Fintype (Triangle T')] [Fintype (RowBlock ε' F')],
          (∀ Y, g Y = ∑ Δ with region' Δ.1 = Y, (2 * n Δ + rowHalves ε' F' Δ)) ∧
          ∀ turn : Triangle T' → ℝ → ℝ, (∀ Δ, Continuous (turn Δ) ∧
            (∀ x ≤ 1 / 4, turn Δ x = 0) ∧ ∀ x, 3 / 4 ≤ x → turn Δ x = n Δ) →
              IsPicturedIn (rowData ε' F' hK n) turn o)
    (W : SimplicialComplex ℝ E) (oW : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hconn : IsConnected W.space) (X : Set E)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hcol : PolyhedronCollapses W.space X)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (h : (W.boundary 4).space ≃ₜ M) (z : k) (hs : oW.IsBoundarySmoothing h o)
    (hz : IsShadowStateSum k θ (TensorCat.SimpleClass.out (C := C)) r oW X z) :
    ReshetikhinTuraev.IsInvariant k θ D M o
      (TensorCat.gaussSum k θ (-1) ^ oW.signature * D ^ (-oW.signature - W.eulerChar) * z) := by
  obtain ⟨-, -, hr, -, -, T, ε, F, L, g, region, hT, hTX, hreg, hg, rfl⟩ := hz
  obtain ⟨T', ε', F', _, hK, region', n, href, hε, hreg', hrest⟩ :=
    hgeo W oW hW hconn X hX hcol T ε hT hTX L g hg M o h hs
  have := finite_triangle hK
  have := finite_rowBlock ε' F' hK
  let := Fintype.ofFinite (Triangle T')
  let := Fintype.ofFinite (RowBlock ε' F')
  have hrest := @hrest (Fintype.ofFinite _) (Fintype.ofFinite _)
  have : CompactSpace (W.boundary 4).space :=
    isCompact_iff_compactSpace.1 ((hW.1.subset fun _ hs => hs.1).isCompact_biUnion fun s _ =>
      s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  have : CompactSpace M := h.compactSpace
  have : T2Space M := h.t2Space
  exact isInvariant_shadowStateSum_of_isPicturedIn hC hS hD hr oW hW.1 hX.1 hcol hTX href hε F F'
    hK hreg hreg' L hg n hrest.1
    (fun {_} q hq => ShadowSignature.signature_eq_of_gleams hW hX hcol href.finite'
      (href.space_eq.trans hTX) ε' region' hreg' L q hq) hrest.2

omit [FiniteDimensional ℝ E] in
open Classical in
/-- **The formula in every case** from the pictures of a smoothed boundary in rows, in the shape
that the assembly of the shadow formula asks. -/
theorem isInvariant_shadowStateSum_of_pictures [TensorCat.IsFusion k C]
    (hC : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (hgeo : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [DecidableEq E] (W : SimplicialComplex ℝ E) (oW : W.Orientation 4),
      W.IsCombinatorialManifoldWithBoundary 4 → IsConnected W.space → ∀ X : Set E,
      IsFlatSimpleSubpolyhedron X W.space → PolyhedronCollapses W.space X →
      ∀ (T : SimplicialComplex ℝ E) (ε : T.RegionOrientation), T.faces.Finite → T.space = X →
      ∀ (L : ∀ Y : Regions X, RegionLineField oW X Y.1) (g : Regions X → ℤ),
      (∀ Y, IsHalfTurnCount (L Y).gleam (g Y)) →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
        (h : (W.boundary 4).space ≃ₜ M), oW.IsBoundarySmoothing h o →
      ∃ (T' : SimplicialComplex ℝ E) (ε' : T'.RegionOrientation) (F' : T'.GermFrame)
        (_ : Nonempty (Triangle T')) (hK : IsSpineComplex T')
        (region' : Finset E → Regions X) (n : Triangle T' → ℤ),
        IsSurfaceRefinement T' T ∧ IsInducedOrientation ε ε' ∧
        (∀ t ∈ T'.faces, t.card = 3 →
          (region' t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y)) ∧
        ∀ [Fintype (Triangle T')] [Fintype (RowBlock ε' F')],
          (∀ Y, g Y = ∑ Δ with region' Δ.1 = Y, (2 * n Δ + rowHalves ε' F' Δ)) ∧
          ∀ turn : Triangle T' → ℝ → ℝ, (∀ Δ, Continuous (turn Δ) ∧
            (∀ x ≤ 1 / 4, turn Δ x = 0) ∧ ∀ x, 3 / 4 ≤ x → turn Δ x = n Δ) →
              IsPicturedIn (rowData ε' F' hK n) turn o)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (W : SimplicialComplex ℝ E) (oW : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (X : Set E)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hWX : PolyhedronCollapses W.space X)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) (⊤ : ℕ∞) M] (o : Manifold.Orientation (𝓡 3) M)
    (hM : (W.boundary 4).space ≃ₜ M) (z : k) (hs : oW.IsBoundarySmoothing hM o)
    (hz : IsShadowStateSum k θ (TensorCat.SimpleClass.out (C := C)) r oW X z) :
    ReshetikhinTuraev.IsInvariant k θ D M o
      (TensorCat.gaussSum k θ (-1) ^ oW.signature * D ^ (-oW.signature - W.eulerChar) * z) :=
  isInvariant_of_finiteDimensional hC
    (fun W oW hW X hX hWX M _ _ _ o h z hs hz => isInvariant_of_connected hC hS hD
      (fun W oW hW hc X hX hcol M _ _ _ o h z hs hz =>
        isInvariant_connected_of_pictures hC hS hD hgeo W oW hW hc X hX hcol M o h z hs hz)
      W oW hW X hX hWX M o h z hs hz)
    W oW hW X hX hWX M o hM z hs hz

end Canon.ShadowRow
