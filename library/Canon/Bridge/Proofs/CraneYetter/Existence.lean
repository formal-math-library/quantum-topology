import Canon.Bridge.Proofs.CraneYetter.Invariant
import Canon.Bridge.Proofs.StateSum.FourManifold.ExistsTriangulation
import Canon.Bridge.Proofs.StateSum.FourManifold.VertexLinks
import Canon.Lemmas.Triangulation.FundamentalOrientation
import Canon.Lemmas.Triangulation.TopSimplices
import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality

/-!
# State sums of closed smooth 4-manifolds exist

A triangulation of class `C¹` of a closed oriented 4-manifold is combinatorial and has signs
that give a fundamental cycle, so a pre-modular category over an algebraically closed field of
characteristic zero has a state sum on it.

## Main results

* `CraneYetter.Bridge.exists_isStateSum_of_isOfClass`.
-/

namespace CraneYetter.Bridge

open CategoryTheory TensorCat
open scoped Manifold ContDiff

/-- Every triangulation of class `C¹` of a closed oriented 4-manifold has a state sum. -/
theorem exists_isStateSum_of_isOfClass {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W] [T2Space W]
    [CompactSpace W] [BoundarylessManifold J W] (o : Manifold.Orientation J W)
    (hdim : Module.finrank ℝ E = 4) {T : TriangulationB W} (hT : T.IsOfClass J 1) :
    ∃ z : k, IsStateSum k θ W o T z := by
  have : IsFusion k C := hθ.1
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨R, rfl⟩ := exists_rigidCategory (IsMultitensor.rigid (k := k) (C := C))
  have : Canon.IsFusionCategory k C := IsFusion.toOtherFusionCategory k C
  have : Finite (Canon.SimpleClass C) :=
    Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    hasScalarEnd_other k (IsLocallyFinite.bijective_algebraMap_end k s.rep)
  let _ := toOtherRibbonCategory θ hθ.2
  have : NeZero (Canon.sphericalDim k C) := ⟨Canon.sphericalDim_ne_zero⟩
  obtain ⟨oT, hoT⟩ := hT.exists_orientation_isFundamental o hdim
  exact ⟨_, isStateSum_craneYetterInvariant (hT.isCombinatorialFourManifold hdim) hθ oT
    (oT.isFundamentalCycle_singularChain_iff.2 hoT)⟩

end CraneYetter.Bridge
