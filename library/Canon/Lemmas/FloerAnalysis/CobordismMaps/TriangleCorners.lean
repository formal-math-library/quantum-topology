/-
The three corners of a surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTubeOfCobordism
import Mathlib.Algebra.Exact.Basic

/-!
# The corners of a surgery triangle

A surgery triangle gives two dual tubes, and the first tube as dual tube of the second, each read
by its cobordism.  This description is symmetric, so exactness of assigned maps at one corner for
every knot gives exactness at all three corners of every triangle.

## Main definitions

* `FloerAnalysis.DualTube.IsReadBy D W`: `W` is the two-handle cobordism with identification `D`.

## Main results

* `FloerAnalysis.IsSurgeryTriangle.exists_dualTubes`: the three dual tubes of a triangle.
* `FloerAnalysis.exact_of_corner`: one corner for every knot gives three corners.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}

/-- The cobordism `W` is the two-handle cobordism along the tube, and off the closed solid torus
its outgoing end lies over the top by the identification of the dual tube. -/
def DualTube.IsReadBy (D : DualTube X X' T) (W : BasedCobordism X X') : Prop :=
  ∃ c : X.carrier × unitInterval → W.bordism.carrier, W.IsTwoHandle T c ∧
    ∀ y, D.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (D.toBase y, 1)

/-- Only the identification matters. -/
theorem DualTube.IsReadBy.congr {D D' : DualTube X X' T} {W : BasedCobordism X X'}
    (h : D.IsReadBy W) (he : ∀ y, D'.toBase y = D.toBase y) : D'.IsReadBy W := by
  obtain ⟨c, hW, hc⟩ := h
  exact ⟨c, hW, fun y hy => by rw [he] at hy ⊢; exact hc y hy⟩

/-- **The dual tubes of a triangle.** -/
theorem IsSurgeryTriangle.exists_dualTubes {X₀ X₁ : BasedThreeManifold}
    {W₀ : BasedCobordism X X₀} {W₁ : BasedCobordism X₀ X₁} {W₂ : BasedCobordism X₁ X}
    (h : IsSurgeryTriangle T W₀ W₁ W₂) :
    ∃ (hT : T.PreservesOrientation X.orientation) (D₀ : DualTube X X₀ T)
      (D₁ : DualTube X₀ X₁ D₀.tube),
      D₀.IsReadBy W₀ ∧ D₁.IsReadBy W₁ ∧ (DualTube.last hT D₀ D₁).IsReadBy W₂ := by
  obtain ⟨K₀, T₀, K₁, T₁, c₀, c₁, c₂, h₀, d₀, h₁, d₁, h₂, hclose⟩ := h
  let D₀ := DualTube.ofTwoHandle h₀ d₀
  let D₁ : DualTube X₀ X₁ D₀.tube := DualTube.ofTwoHandle h₁ d₁
  refine ⟨h₀.1, D₀, D₁, ⟨c₀, h₀, fun y hy => DualTube.outEnd_ofTwoHandle h₀ d₀ hy⟩,
    ⟨c₁, h₁, fun y hy => DualTube.outEnd_ofTwoHandle h₁ d₁ hy⟩, c₂, h₂, fun x hx => ?_⟩
  have hxT : x ∉ T.closedTube := fun hm =>
    hx (((DualTube.last h₀.1 D₀ D₁).toBase_mem_closedTube_iff x).2 hm)
  have hx₀ : D₀.toBase (D₀.toBase.symm x) ∉ T.closedTube := by rwa [Equiv.apply_symm_apply]
  have hx₁ : D₁.toBase ((DualTube.last h₀.1 D₀ D₁).toBase x) ∉ T₀.closedTube := fun hm =>
    hx ((D₁.toBase_mem_closedTube_iff _).1 hm)
  have e₁ := DualTube.outEnd_ofTwoHandle h₁ d₁ hx₁
  have e₀ := DualTube.outEnd_ofTwoHandle h₀ d₀ hx₀
  refine hclose x hxT (D₀.toBase.symm x) ((DualTube.last h₀.1 D₀ D₁).toBase x)
    (e₀.trans (congrArg (fun z => c₀ (z, 1)) (D₀.toBase.apply_symm_apply x))) (e₁.trans ?_)
  refine congrArg (fun z => c₁ (z, 1)) ?_
  show D₁.toBase ((D₁.toBase.trans D₀.toBase).symm x) = _
  rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]

variable {M : BasedThreeManifold → Type*} [∀ Y, Zero (M Y)]
  (F : ∀ {Y Y' : BasedThreeManifold}, BasedCobordism Y Y' → M Y → M Y')

/-- **One corner gives three**: if for every knot the maps of the last two cobordisms read by its
dual tubes are exact, so are the maps of every triangle at each corner. -/
theorem exact_of_corner
    (hcorner : ∀ {Y Y₀ Y₁ : BasedThreeManifold} {L : Knot.Link (𝓡 3) Y.carrier 1}
      {S : Knot.Tube L} (hS : S.PreservesOrientation Y.orientation) (D₀ : DualTube Y Y₀ S)
      (D₁ : DualTube Y₀ Y₁ D₀.tube) (V₁ : BasedCobordism Y₀ Y₁) (V₂ : BasedCobordism Y₁ Y),
      Y.basepoint ∉ S.closedTube → D₁.IsReadBy V₁ → (DualTube.last hS D₀ D₁).IsReadBy V₂ →
        Exact (F V₁) (F V₂))
    {X₀ X₁ : BasedThreeManifold} {W₀ : BasedCobordism X X₀} {W₁ : BasedCobordism X₀ X₁}
    {W₂ : BasedCobordism X₁ X} (h : IsSurgeryTriangle T W₀ W₁ W₂) :
    Exact (F W₀) (F W₁) ∧ Exact (F W₁) (F W₂) ∧ Exact (F W₂) (F W₀) := by
  obtain ⟨hT, D₀, D₁, r₀, r₁, r₂⟩ := h.exists_dualTubes
  let D₂ := DualTube.last hT D₀ D₁
  obtain ⟨c, hW₀, -⟩ := id r₀
  have hb : X.basepoint ∉ T.closedTube := hW₀.2.1
  have hb₀ := D₀.basepoint_notMem hb
  have hb₁ := D₁.basepoint_notMem hb₀
  refine ⟨hcorner D₁.preservesOrientation D₂ D₀ W₀ W₁ hb₁ r₀ (r₁.congr fun y => ?_),
    hcorner hT D₀ D₁ W₁ W₂ hb r₁ r₂,
    hcorner D₀.preservesOrientation D₁ D₂ W₂ W₀ hb₀ r₂ (r₀.congr fun y => ?_)⟩
  · show (D₀.toBase.trans (D₁.toBase.trans D₀.toBase).symm).symm y = D₁.toBase y
    simp
  · show ((D₁.toBase.trans D₀.toBase).symm.trans D₁.toBase).symm y = D₀.toBase y
    simp

end FloerAnalysis

end
