import Canon.Bridge.Proofs.CraneYetter.Invariant
import Canon.Bridge.Proofs.CraneYetter.RealisationEuler
import Canon.Bridge.Proofs.CraneYetter.Signature
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Other.Proofs.Lemmas.Category.Modular.ConformedTrivialCentre
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Invariant
import Canon.TensorCat.Centralizer
import Canon.TensorCat.SemisimpleSpherical

/-!
# The state sum of a category with trivial centre

On a triangulated closed oriented 4-manifold the state sum of a ribbon category with trivial
centre has one value, `x ^ χ * y ^ σ`, for a square root `x` of `a₊ a₋` and `y = a₊ / x`.

## Main results

* `CraneYetter.Bridge.isStateSum_iff_eq_zpow_mul_zpow`.
-/

universe w v u

namespace CraneYetter.Bridge

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  [T2Space W] [CompactSpace W] [BoundarylessManifold J W] {o : Manifold.Orientation J W}

/-- Let `C` have trivial centre, `x ^ 2 = a₊ a₋` and `x y = a₊`.  On a triangulation of a closed
oriented 4-manifold with vertex links spheres and signs giving a fundamental cycle the only state
sum is `x ^ χ * y ^ σ`. -/
theorem isStateSum_iff_eq_zpow_mul_zpow {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [R : RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hZ : HasTrivialMugerCenter C) {x y : k}
    (hx : x ^ 2 = gaussSum k θ 1 * gaussSum k θ (-1)) (hy : x * y = gaussSum k θ 1)
    {T : TriangulationB W} (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)
    {oT : T.Orientation 4} (hoT : Manifold.IsFundamentalCycle o oT.singularChain) {s : ℤ}
    (hs : Manifold.IsSignature 1 o s) (z : k) :
    IsStateSum k θ W o T z ↔ z = x ^ AlgebraicTopology.eulerCharacteristic W * y ^ s := by
  have := hC.1
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨R'⟩ := IsMultitensor.rigid (k := k) (C := C)
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  let _ : RigidCategory C :=
    { toRightRigidCategory := R, toLeftRigidCategory := R'.toLeftRigidCategory }
  let _ := toOtherRibbonCategory θ hC.2
  have : Canon.IsFusionCategory k C := IsFusion.toOtherFusionCategory k C
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    hasScalarEnd_other k (hS s.rep inferInstance)
  have hZ' : Canon.HasTrivialMuegerCentre C := hZ
  have hdim := otherSphericalDim_eq k hC.2 hC
  have hp := Canon.sphericalDim_eq_gaussSum_mul_gaussSumInv k C hZ'
  rw [hdim, otherGaussSum_eq k hC.2 hC, otherGaussSumInv_eq k hC.2 hC] at hp
  have hD : x ^ 2 = Canon.sphericalDim k C := hx.trans (hp.symm.trans hdim.symm)
  have : NeZero (Canon.sphericalDim k C) :=
    ⟨Canon.sphericalDim_ne_zero_of_hasTrivialMuegerCentre k C hZ'⟩
  have hx0 : x ≠ 0 := fun h0 => NeZero.ne (Canon.sphericalDim k C) (by rw [← hD, h0]; simp)
  have hy' : y = Canon.gaussSum k C / x := by
    rw [eq_div_iff hx0, mul_comm, hy, otherGaussSum_eq k hC.2 hC]
  have hval : ∀ oT : T.Orientation 4, Manifold.IsFundamentalCycle o oT.singularChain →
      Canon.craneYetterInvariant k C (combinatorialFourManifold T hT oT) =
        x ^ AlgebraicTopology.eulerCharacteristic W * y ^ s := fun oT hoT => by
    rw [Canon.CraneYetter.craneYetterInvariant_eq hZ' hD,
      eulerCharacteristic_combinatorialFourManifold hT oT, eq_signature_of_isSignature hT hoT hs,
      hy', mul_comm]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨oT', hoT', rfl⟩ := exists_eq_craneYetterInvariant hC.2 hT h
    exact hval oT' hoT'
  · rintro rfl
    exact hval oT hoT ▸ isStateSum_craneYetterInvariant hT hC oT hoT

end CraneYetter.Bridge
