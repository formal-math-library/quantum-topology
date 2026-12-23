import Canon.DGGPR.StateSpace.Proofs.Closed.Modular

/-!
# The renormalised invariant of bichrome graphs in closed manifolds

Over a modular category every admissible closed bichrome graph `T` in a closed connected oriented
3-manifold `M` has exactly one renormalised value: the number
`D^(-1-n) δ^(-σ(L)) F'_Λ(L ∪ T)` is the same for all surgery presentations `L` of `M` and all
projective blue edges, and there are such presentations.  This is the invariant `L'(M, T)` of
De Renzi, Gainutdinov, Geer, Patureau-Mirand and Runkel.

## Main results

* `DGGPR.existsUnique_isRenormalizedValueAt`
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB TensorCat

universe v

namespace DGGPR

/-- **The renormalised invariant of a bichrome graph exists and is unique**: over a modular
category an admissible closed bichrome graph in a closed connected 3-manifold has exactly one
renormalised value.

Route: the closed cobordism has a value (`exists_closedValue`), which is that of its graph
(`IsClosedValue.eq_or_exists`), and two values of a graph agree (`IsRenormalizedValueAt.unique`). -/
theorem existsUnique_isRenormalizedValueAt {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] (hC : IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
    {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : IsDualCoend (𝟭 C) F i} {w : F ⊗ F ⟶ 𝟙_ C}
    (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w) {Λ : 𝟙_ C ⟶ F}
    (hΛ : Lyubashenko.IsNonzeroIntegral hF Λ)
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {D δ : k}
    (hR : Lyubashenko.IsRenormalizationPair k θ i Λ D δ)
    (M : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    [ConnectedSpace M.toDecorated.toBordismB.carrier] (hM : M.IsAdmissible)
    {T : InManifold (BichromeColour C) M.toDecorated.toBordismB.orientation}
    (hT : M.toDecorated.HasClosedGraph T) :
    ∃! z : k, ∃ V : C, IsRenormalizedValueAt k θ hF Λ t D δ T V z := by
  have hδ : δ ≠ 0 := by
    obtain ⟨dp, dm, ⟨-, -, -, -, -, -, hp, hm⟩, hD, rfl⟩ := hR
    exact div_ne_zero (fun h => mul_ne_zero hp hm (by rw [← hD, h]; simp)) hm
  obtain ⟨Z, hZ, -, -⟩ := exists_closedValue hC h1 hθ hu hw hnd hΛ ht hR
  obtain ⟨T', V, z, hT', hz, -⟩ := (((hZ M hM _).2 rfl).eq_or_exists hδ).2 ‹_›
  obtain rfl : T' = T := InManifold.ext_figure (hT'.trans hT.symm)
  have : IsEmpty (DecoratedSurface.empty : DecoratedSurface C).blue.surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty (C := C)
  obtain ⟨N, f, hf⟩ := Spanning.exists_closedModel M.toDecorated.toBordismB
  have : ConnectedSpace N.carrier := f.surjective.connectedSpace f.continuous
  exact ⟨z, ⟨V, hz⟩, fun y ⟨W, hy⟩ =>
    (hy.mapDiffeomorph f hf).unique hC h1 hθ hu hw hnd (hz.mapDiffeomorph f hf)⟩

end DGGPR
