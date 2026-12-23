/-
A circle seen in the universal cover.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Manifold3.CutAlongCover
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Manifold.Aspherical
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# A circle in the universal cover

A component over a circle is a periodic curve: it is traced by the lift of the winding, which a
deck transformation moves forward by one turn, and it returns to a fibre only after whole turns.
If it is not compact this is not the identity.

## Main results

* `Canon.IsUniversalCover.exists_periodic_lift`: the curve and the deck transformation.
* `Canon.IsUniversalCover.isCompact_connectedComponentIn`: a component over a compact set with one
  sheet is compact.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter Function
open scoped Real

namespace Canon.IsUniversalCover

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X}

/-- **A component over a circle is a periodic curve.** -/
theorem exists_periodic_lift [LocallyPathConnectedSpace W] (hp : IsUniversalCover p) {J : Set X}
    (e : J ≃ₜ Circle) {w : W} (hw : p w ∈ J) :
    ∃ (θ : ℝ → W) (c : deckTransformations p), Continuous θ ∧ θ 0 = w ∧
      range θ = connectedComponentIn (p ⁻¹' J) w ∧ (∀ s, θ (s + 1) = c • θ s) ∧
      (∀ s s', p (θ s) = p (θ s') → ∃ n : ℤ, s - s' = n) ∧
      (¬ IsCompact (connectedComponentIn (p ⁻¹' J) w) → c ≠ 1) := by
  have := hp.simplyConnectedSpace
  set u : Circle := e ⟨p w, hw⟩
  set ℓ : ℝ → X := fun s => e.symm (u * Circle.exp (2 * π * s))
  have hℓc : Continuous ℓ := continuous_subtype_val.comp (e.symm.continuous.comp (by fun_prop))
  have hℓJ : ∀ s, ℓ s ∈ J := fun s => (e.symm _).2
  have hℓ0 : ℓ 0 = p w := by simp [ℓ, u]
  have hper : ∀ s, ℓ (s + 1) = ℓ s := fun s => by simp [ℓ, mul_add, Circle.exp_add]
  obtain ⟨θ, ⟨hθ0, hθ⟩, -⟩ :=
    hp.isCoveringMap.existsUnique_continuousMap_lifts ⟨ℓ, hℓc⟩ 0 w hℓ0.symm
  have hθ' : ∀ s, p (θ s) = ℓ s := fun s => congrFun hθ s
  obtain ⟨c, hc⟩ := exists_deckTransformation_apply_eq hp.isCoveringMap
    (show p (θ 1) = p w by rw [hθ', ← hℓ0]; simpa using hper 0)
  have hmove : ∀ s, θ (s + 1) = c • θ s := fun s => congrFun
    (hp.isCoveringMap.eq_of_comp_eq (g₁ := fun s => θ (s + 1)) (g₂ := fun s => c • θ s)
      (θ.continuous.comp (by fun_prop)) (c.1.continuous.comp θ.continuous)
      (funext fun s => show p (θ (s + 1)) = p (c • θ s) from
        (hθ' _).trans ((hper s).trans ((hθ' s).symm.trans (c.2 _).symm))) 0
      (show θ (0 + 1) = c • θ 0 by rw [hθ0, zero_add]; exact hc.symm)) s
  have hwJ : w ∈ p ⁻¹' J := hw
  have hrange : range θ = connectedComponentIn (p ⁻¹' J) w := by
    refine Subset.antisymm ((isPreconnected_range θ.continuous).subset_connectedComponentIn
      ⟨0, hθ0⟩ (range_subset_iff.2 fun s => show p (θ s) ∈ J from (hθ' s).symm ▸ hℓJ s))
      fun y hy => ?_
    have : LocallyPathConnectedSpace Circle :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
    have : LocallyPathConnectedSpace ↥(p ⁻¹' J) :=
      (e.isLocalHomeomorph.comp
        (hp.isCoveringMap.restrictPreimage J).isLocalHomeomorph).locallyPathConnectedSpace
    rw [connectedComponentIn_eq_image hwJ] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    rw [← pathComponent_eq_connectedComponent] at hy'
    obtain ⟨γ⟩ := hy'
    -- the angle along the path
    set a : C(unitInterval, Circle) :=
      ⟨fun t => u⁻¹ * e ⟨p (γ t).1, (γ t).2⟩,
        continuous_const.mul (e.continuous.comp ((hp.isCoveringMap.continuous.comp
          (continuous_subtype_val.comp γ.continuous)).subtype_mk _))⟩
    have ha0 : a 0 = Circle.exp 0 := by simp [a, u]
    have : ContractibleSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
    have : LocallyPathConnectedSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    obtain ⟨r, ⟨hr0, hr⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts a 0 0
      ha0.symm
    have heq : (fun t => θ (r t / (2 * π))) = fun t => (γ t).1 := by
      refine hp.isCoveringMap.eq_of_comp_eq (θ.continuous.comp (r.continuous.div_const _))
        (continuous_subtype_val.comp γ.continuous) (funext fun t => ?_) 0 ?_
      · show p (θ (r t / (2 * π))) = p (γ t).1
        have hrt : Circle.exp (r t) = u⁻¹ * e ⟨p (γ t).1, (γ t).2⟩ := congrFun hr t
        rw [hθ']
        show ((e.symm (u * Circle.exp (2 * π * (r t / (2 * π))))) : X) = _
        rw [mul_div_cancel₀ _ (by positivity)]
        simp [hrt]
      · simp [hr0, hθ0]
    exact ⟨r 1 / (2 * π), (congrFun heq 1).trans (congrArg Subtype.val γ.target)⟩
  have hinj : ∀ s s', p (θ s) = p (θ s') → ∃ n : ℤ, s - s' = n := fun s s' h => by
    rw [hθ', hθ'] at h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (mul_left_cancel (e.symm.injective (Subtype.ext h)))
    exact ⟨n, by
      have h2 : 2 * π * (s - s') = 2 * π * n := by linarith
      exact mul_left_cancel₀ Real.two_pi_pos.ne' h2⟩
  refine ⟨θ, c, θ.continuous, hθ0, hrange, hmove, hinj, fun hnc hc1 => hnc ?_⟩
  have hper' : Periodic θ 1 := fun s => by rw [hmove, hc1, one_smul]
  rw [← hrange, ← hper'.image_Icc one_pos 0]
  exact isCompact_Icc.image θ.continuous

/-- **One sheet over a compact set is compact.**  A component over a compact locally path-connected
set that no deck transformation but the identity preserves is compact. -/
theorem isCompact_connectedComponentIn [LocallyPathConnectedSpace W] (hp : IsUniversalCover p)
    {T : Set X} [LocallyPathConnectedSpace T] [T2Space X] (hT : IsCompact T) {w : W} (hw : p w ∈ T)
    (hfree : ∀ c : deckTransformations p, ∀ y ∈ connectedComponentIn (p ⁻¹' T) w,
      c • y ∈ connectedComponentIn (p ⁻¹' T) w → c = 1) :
    IsCompact (connectedComponentIn (p ⁻¹' T) w) := by
  have := hp.simplyConnectedSpace
  have hloc := (hp.isCoveringMap.restrictPreimage T).isLocalHomeomorph
  have : LocallyPathConnectedSpace ↥(p ⁻¹' T) := hloc.locallyPathConnectedSpace
  set K : Set ↥(p ⁻¹' T) := connectedComponent ⟨w, hw⟩ 
  rw [connectedComponentIn_eq_image (show w ∈ p ⁻¹' T from hw)]
  refine IsCompact.image ?_ continuous_subtype_val
  have hK' : connectedComponentIn (p ⁻¹' T) w = Subtype.val '' K :=
    connectedComponentIn_eq_image (show w ∈ p ⁻¹' T from hw)
  set g : K → T := fun y => T.restrictPreimage p y.1
  have hinj : Injective g := fun y y' h => by
    obtain ⟨c, hc⟩ := exists_deckTransformation_apply_eq hp.isCoveringMap
      (show p y.1.1 = p y'.1.1 from congrArg Subtype.val h)
    have h1 : c = 1 := hfree c y'.1.1 (hK' ▸ mem_image_of_mem _ y'.2)
      (by rw [show c • y'.1.1 = y.1.1 from hc]; exact hK' ▸ mem_image_of_mem _ y.2)
    exact Subtype.ext (Subtype.ext (by rw [← hc, h1]; rfl))
  have hemb : IsOpenEmbedding g := .of_continuous_injective_isOpenMap
    (hloc.continuous.comp continuous_subtype_val) hinj
    (hloc.isOpenMap.comp (isOpen_connectedComponent.isOpenMap_subtype_val))
  have hrange : range g = connectedComponent ⟨p w, hw⟩ := by
    have h : Subtype.val '' range g = Subtype.val '' connectedComponent (⟨p w, hw⟩ : T) := by
      rw [← connectedComponentIn_eq_image,
        ← hp.isCoveringMap.image_connectedComponentIn_preimage hw, hK', ← range_comp, ← image_comp]
      rw [image_eq_range]
      rfl
    exact Subtype.val_injective.image_injective h
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  have hc : IsCompact (range g) := hrange ▸ isClosed_connectedComponent.isCompact
  have : CompactSpace K := ⟨hemb.isEmbedding.isCompact_iff.2 (by rwa [image_univ])⟩
  exact isCompact_iff_compactSpace.2 this

end Canon.IsUniversalCover

end
