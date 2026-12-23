/-
The Rokhlin invariant of a 3-manifold without first homology modulo two.
-/
import Canon.Manifold3.Rokhlin
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.Manifold.SpinTransport
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Mathlib.Data.ZMod.IntUnitsPower

/-!
# The Rokhlin invariant of a homology sphere modulo two

A connected manifold `M` with `H₁(M; ℤ/2) = 0` has at most one spin structure at every base frame,
since spin structures differ by classes of `H¹(M; ℤ/2)`.  So the Rokhlin invariant of a spin
structure of such a 3-manifold is an invariant `μ(M)` of the oriented manifold alone.

## Main results

* `Checks.Rokhlin.subsingleton_spinStructure`: at most one spin structure at every base frame.
* `Checks.Rokhlin.isRokhlinInvariant_iff`: two spin structures, at any two base frames, have the
  same Rokhlin invariants.
-/

open Manifold Manifold3 TensorProduct

universe u

namespace Checks.Rokhlin

/-- A homomorphism to `{1, -1}` of a group whose abelianisation vanishes modulo two is trivial. -/
theorem eq_one_of_subsingleton_tensorProduct {G : Type*} [Group G]
    [Subsingleton (ZMod 2 ⊗[ℤ] Additive (Abelianization G))] (α : G →* ℤˣ) : α = 1 := by
  let a : Additive (Abelianization G) →+ Additive ℤˣ := (Abelianization.lift α).toAdditive
  let f : ZMod 2 ⊗[ℤ] Additive (Abelianization G) →ₗ[ℤ] Additive ℤˣ :=
    TensorProduct.lift (LinearMap.mk₂ ℤ (fun z g => z • a g)
      (fun _ _ _ => add_smul _ _ _) (fun _ _ _ => smul_assoc _ _ _)
      (fun _ _ _ => by rw [map_add, smul_add]) (fun _ _ _ => by rw [map_zsmul, smul_comm]))
  ext g
  have h : f (1 ⊗ₜ Additive.ofMul (Abelianization.of g)) = Additive.ofMul (α g) :=
    (TensorProduct.lift.tmul _ _).trans (one_smul (ZMod 2) _)
  rw [Subsingleton.elim (1 ⊗ₜ Additive.ofMul (Abelianization.of g)) 0, map_zero] at h
  exact congrArg Units.val (Additive.ofMul.injective h.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {o : Manifold.Orientation I M}

/-- A connected manifold without first homology modulo two has at most one spin structure at every
base frame. -/
theorem subsingleton_spinStructure
    (hM : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))).obj (TopCat.of M)))
    (p₀ : OrientedFrameBundle o) : Subsingleton (SpinStructureB o p₀) := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  have : Subsingleton (ZMod 2 ⊗[ℤ] Additive (Abelianization
      (FundamentalGroup M (OrientedFrameBundle.proj p₀)))) :=
    (Hurewicz.hurewiczLinearEquiv (A₀ := ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))
      ULift.moduleEquiv (OrientedFrameBundle.proj p₀)).subsingleton
  refine ⟨fun σ τ => ?_⟩
  obtain ⟨α, rfl⟩ := SpinStructureB.exists_twist_eq σ τ
  rw [eq_one_of_subsingleton_tensorProduct α]
  exact Subtype.ext (MonoidHom.ext fun g => (mul_one (σ.1 g)).symm)

/-- For a connected 3-manifold without first homology modulo two the Rokhlin invariant does not
depend on the spin structure: spin structures at any two base frames have the same invariants. -/
theorem isRokhlinInvariant_iff
    (hM : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))).obj (TopCat.of M)))
    {p₀ p₁ : OrientedFrameBundle o} (σ : SpinStructureB o p₀) (τ : SpinStructureB o p₁)
    (m : ZMod 16) : IsRokhlinInvariant σ m ↔ IsRokhlinInvariant τ m := by
  have key : ∀ {p q : OrientedFrameBundle o} (σ : SpinStructureB o p) (τ : SpinStructureB o q),
      IsRokhlinInvariant σ m → IsRokhlinInvariant τ m := by
    rintro p q σ τ ⟨W, _, _, _, _, oW, j, F, ρ, s, h1, h2, h3, hb, h4, h5⟩
    obtain ⟨γ⟩ := OrientedFrameBundle.joined p q
    have h : σ.transport γ = τ := (subsingleton_spinStructure hM q).elim _ _
    exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, oW, j, F,
      ρ.transport (γ.map F.continuous), s, h1, h2, h3, h ▸ hb.transport γ, h4, h5⟩
  exact ⟨key σ τ, key τ σ⟩

end Checks.Rokhlin
