/-
The cyclic surgery bounds from the distance bound in the lowest universe.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Lemmas.Manifold3.CyclicSurgery.Counting
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Manifold3.BoundarySlope
import Canon.Manifold3.Irreducible
import Mathlib.Topology.Instances.Shrink

/-!
# The cyclic surgery theorem from the lowest universe

A compact manifold and its Dehn fillings are small, so the distance bound only has to be proved
for manifolds and fillings in the lowest universe.  The number of cyclic slopes follows
from the bound.

## Main results

* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_forall`: the bound in every universe.
* `Manifold3.CyclicSurgery.exists_eq_or_eq_neg_of_forall`: at most three cyclic slopes.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

universe u

/-- Homeomorphic spaces have cyclic fundamental groups together. -/
theorem isCyclic_fundamentalGroup_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {x : X} (h : IsCyclic (FundamentalGroup X x)) :
    IsCyclic (FundamentalGroup Y (e x)) :=
  isCyclic_of_surjective
    (FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).toMonoidHom
    (FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).surjective

/-- A filling of a small space along one torus is small. -/
theorem small_of_isDehnFilling {M W : Type*} [TopologicalSpace M] [TopologicalSpace W]
    [Small.{0} M] {T : Unit → Set M} {c : Unit → Circle → M} (h : IsDehnFilling M T c W) :
    Small.{0} W := by
  obtain ⟨-, -, j, g, -, -, -, hcov, -⟩ := h
  refine small_of_surjective (α := M ⊕ closedBall (0 : ℂ) 1 × Circle)
    (f := Sum.elim j (g ())) fun w => ?_
  have hw : w ∈ range j ∪ ⋃ i, range (g i) := hcov.symm ▸ mem_univ w
  rcases hw with ⟨a, rfl⟩ | hw
  · exact ⟨Sum.inl a, rfl⟩
  · obtain ⟨_, a, rfl⟩ := mem_iUnion.1 hw
    exact ⟨Sum.inr a, rfl⟩

section

variable (hmain : ∀ {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M], Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M →
  IsEmpty (SeifertFibration M) → ∀ (T : BoundaryTori M 1) (r₁ r₂ : ℤ × ℤ),
  IsCoprime r₁.1 r₁.2 → IsCoprime r₂.1 r₂.2 →
  ∀ (W₁ : Type) [TopologicalSpace W₁] (W₂ : Type) [TopologicalSpace W₂],
  IsDehnFilling M (fun _ : Unit => range (T.torus 0)) (fun _ => T.curve 0 r₁.1 r₁.2) W₁ →
  IsDehnFilling M (fun _ : Unit => range (T.torus 0)) (fun _ => T.curve 0 r₂.1 r₂.2) W₂ →
  ∀ x₁ : W₁, IsCyclic (FundamentalGroup W₁ x₁) →
  ∀ x₂ : W₂, IsCyclic (FundamentalGroup W₂ x₂) → slopeDistance r₁ r₂ ≤ 1)

include hmain

/-- **The distance bound in every universe.** -/
theorem slopeDistance_le_one_of_forall {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hsf : IsEmpty (SeifertFibration M)) (T : BoundaryTori M 1) (r₁ r₂ : ℤ × ℤ)
    (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    (W₁ : Type u) [TopologicalSpace W₁] (W₂ : Type u) [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) (hc₁ : IsCyclic (FundamentalGroup W₁ x₁))
    (x₂ : W₂) (hc₂ : IsCyclic (FundamentalGroup W₂ x₂)) :
    slopeDistance r₁ r₂ ≤ 1 := by
  have : Small.{0} M := Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 3) M
  have : Small.{0} W₁ := small_of_isDehnFilling hW₁
  have : Small.{0} W₂ := small_of_isDehnFilling hW₂
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ : ChartedSpace (EuclideanHalfSpace 3) (Shrink.{0} M) := e.chartedSpacePullback
  have : IsManifold (𝓡∂ 3) ∞ (Shrink.{0} M) := e.isManifold_pullback (𝓡∂ 3) ∞
  let d : Shrink.{0} M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M := e.diffeomorphPullback (𝓡∂ 3) ∞
  have : CompactSpace (Shrink.{0} M) := e.symm.compactSpace
  have : T2Space (Shrink.{0} M) := e.symm.t2Space
  have : SecondCountableTopology (Shrink.{0} M) := e.secondCountableTopology
  have : ConnectedSpace (Shrink.{0} M) := e.symm.surjective.connectedSpace e.symm.continuous
  have hor : Manifold.IsOrientableB (𝓡∂ 3) (Shrink.{0} M) :=
    Manifold.IsOrientableB.of_diffeomorph (by simp) d.symm hM
  let T₀ : BoundaryTori (Shrink.{0} M) 1 :=
    { torus := fun l => e.symm ∘ T.torus l
      isEmbedding := fun l => e.symm.isEmbedding.comp (T.isEmbedding l)
      disjoint := fun l l' h => absurd (Subsingleton.elim l l') h
      iUnion_range := by
        rw [← d.isLocalDiffeomorph.preimage_boundary (by simp), ← T.iUnion_range]
        simp only [range_comp, ← image_iUnion]
        exact e.toEquiv.image_symm_eq_preimage _ }
  have key : ∀ (r : ℤ × ℤ) (W : Type u) [TopologicalSpace W] [Small.{0} W],
      IsDehnFilling M (fun _ : Unit => range (T.torus 0)) (fun _ => T.curve 0 r.1 r.2) W →
      IsDehnFilling (Shrink.{0} M) (fun _ : Unit => range (T₀.torus 0))
        (fun _ => T₀.curve 0 r.1 r.2) (Shrink.{0} W) := fun r W _ _ h => by
    have h' := (h.of_homeomorph e.symm).of_homeomorph_right (Shrink.homeomorph W)
    rw [show range (T₀.torus 0) = e.symm '' range (T.torus 0) from range_comp e.symm (T.torus 0)]
    exact h'
  exact hmain hor (forall_bicollar_exists_ball_of_homeomorph e.symm hirr)
    ⟨fun S => hsf.false (S.map e)⟩ T₀ r₁ r₂ h₁ h₂ (Shrink.{0} W₁) (Shrink.{0} W₂)
    (key r₁ W₁ hW₁) (key r₂ W₂ hW₂) _
    (isCyclic_fundamentalGroup_of_homeomorph (Shrink.homeomorph W₁) hc₁) _
    (isCyclic_fundamentalGroup_of_homeomorph (Shrink.homeomorph W₂) hc₂)

/-- **At most three cyclic slopes.** -/
theorem exists_eq_or_eq_neg_of_forall {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hsf : IsEmpty (SeifertFibration M)) (T : BoundaryTori M 1) (r : Fin 4 → ℤ × ℤ)
    (hr : ∀ i, IsCoprime (r i).1 (r i).2)
    (hc : ∀ i, ∃ (W : Type u) (_ : TopologicalSpace W) (x : W),
      IsDehnFilling M (fun _ : Unit => range (T.torus 0))
        (fun _ => T.curve 0 (r i).1 (r i).2) W ∧ IsCyclic (FundamentalGroup W x)) :
    ∃ i j, i ≠ j ∧ (r j = r i ∨ r j = -r i) := by
  refine exists_eq_or_eq_neg_of_slopeDistance_le_one r hr fun i j _ => ?_
  obtain ⟨W₁, _, x₁, hW₁, hc₁⟩ := hc i
  obtain ⟨W₂, _, x₂, hW₂, hc₂⟩ := hc j
  exact slopeDistance_le_one_of_forall @hmain hM hirr hsf T _ _ (hr i) (hr j) W₁ W₂ hW₁ hW₂
    x₁ hc₁ x₂ hc₂

end

end Manifold3.CyclicSurgery

end
