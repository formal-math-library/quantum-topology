import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Bridge.Proofs.ReshetikhinTuraev.ClosedInvariant
import Canon.Bridge.Proofs.TensorCat.RibbonFusion

/-!
# The Reshetikhin–Turaev invariant over an arbitrary field

For a modular category over any field, in the sense of Turaev, the invariant of closed oriented
three-manifolds is a function which is constant on the classes of orientation-preserving
homeomorphism.  The statement over `ℂ` is `ReshetikhinTuraev.exists_closedInvariant`; here the
field is arbitrary and the homeomorphisms are those of `Manifold.Orientation.HomeomorphPreserves`.

## Main results

* `Export.exists_rtFunction`: the invariant as a function on bundled manifolds.
* `Export.exists_forall_isInvariant_iff`: the single value of a manifold.
* `Export.isInvariant_eq_of_homeomorphPreserves`: values of homeomorphic manifolds are equal.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped Manifold ContDiff

universe w v u

namespace Export

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- For a modular category over a field with split simple objects and a square root `D` of its
dimension, there is a function on closed oriented three-manifolds whose value is the only
Reshetikhin–Turaev invariant and which is equal on orientedly homeomorphic manifolds. -/
theorem exists_rtFunction (hmod : TensorCat.IsModular k θ)
    (hsimple : ∀ X : C, Simple X → IsSimpleObject k X)
    {D : k} (hD : D ^ 2 = TensorCat.premodularDim k θ) :
    ∃ τ : BordismB.ClosedOrientedManifold 3 → k,
      (∀ M z, ReshetikhinTuraev.IsInvariant k θ D M.carrier M.orientation z ↔ z = τ M) ∧
      ∀ (M N : BordismB.ClosedOrientedManifold 3) (h : M.carrier ≃ₜ N.carrier),
        M.orientation.HomeomorphPreserves N.orientation h → τ M = τ N := by
  have hF : TensorCat.IsFusion k C := hmod.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hmod.1.2
  have : Canon.IsModularCategory k C := hmod.toOtherModular k
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (hsimple s.rep inferInstance)
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  have hdim : D ^ 2 = Canon.sphericalDim k C := by
    rw [hD, TensorCat.otherSphericalDim_eq k hmod.1.2 hmod.1]
  rw [← htw] at hmod ⊢
  obtain ⟨τ, hτ, hiso, -, -⟩ :=
    ReshetikhinTuraev.exists_closedInvariant_abelian hdim hmod hsimple
  exact ⟨τ, hτ, fun M N h hh =>
    hiso M N ⟨h, (Manifold.Orientation.homeomorphPreserves_toOther_iff _ _ h).2 hh⟩⟩

variable {D : k} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A closed oriented three-manifold has one invariant `x`, and `x` is the only invariant of
every closed oriented manifold orientedly homeomorphic to it. -/
theorem exists_forall_isInvariant_iff (hmod : TensorCat.IsModular k θ)
    (hsimple : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) :
    ∃ x : k, (∀ y, ReshetikhinTuraev.IsInvariant k θ D M o y ↔ y = x) ∧
      ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
        (o' : Manifold.Orientation (𝓡 3) N) (h : M ≃ₜ N), o.HomeomorphPreserves o' h →
        ∀ y, ReshetikhinTuraev.IsInvariant k θ D N o' y ↔ y = x := by
  obtain ⟨τ, hτ, hiso⟩ := exists_rtFunction hmod hsimple hD
  refine ⟨τ { carrier := M, orientation := o }, fun y => hτ { carrier := M, orientation := o } y,
    fun N _ _ _ _ _ o' h hh y => ?_⟩
  rw [hiso { carrier := M, orientation := o } { carrier := N, orientation := o' } h hh]
  exact hτ { carrier := N, orientation := o' } y

/-- Invariants of orientedly homeomorphic closed manifolds are equal. -/
theorem isInvariant_eq_of_homeomorphPreserves {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o' : Manifold.Orientation (𝓡 3) N} (h : M ≃ₜ N) (hh : o.HomeomorphPreserves o' h) {x y : k}
    (hx : ReshetikhinTuraev.IsInvariant k θ D M o x)
    (hy : ReshetikhinTuraev.IsInvariant k θ D N o' y) : x = y := by
  obtain ⟨z, hM, hN⟩ := exists_forall_isInvariant_iff (o := o) hx.1.1 hx.1.2 hx.2.1
  exact ((hM x).1 hx).trans ((hN N o' h hh y).1 hy).symm

end Export

end
