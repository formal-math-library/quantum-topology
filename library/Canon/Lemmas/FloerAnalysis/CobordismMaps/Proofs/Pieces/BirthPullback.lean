/-
A birth in one side of a piece seen on that side.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.BirthVia
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Cut

/-!
# Births pulled back to a side

A birth whose chart lies in a side of a piece, away from the boundary of the side, is a birth of
the functions pulled back to the side, also after an increasing affine change of the values.

## Main results

* `FloerAnalysis.Piece.IsBirthVia.pullback`: the birth on the side.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold HandleCalculus.BirthModel

noncomputable section

namespace FloerAnalysis.Piece

variable {X X' Y Y' : BasedThreeManifold}

/-- **A birth seen on a side.**  A birth with its chart in the image of a side, at interior points
of the side, is a birth of the two functions pulled back and changed affinely. -/
theorem IsBirthVia.pullback {P : Piece X X'} {f g : P.cob.bordism.carrier → ℝ} {i : ℕ} {a c : ℝ}
    {ψ : OpenPartialHomeomorph P.cob.bordism.carrier (Space 3)}
    (h : IsBirthVia P.cob f g i a c ψ) {Q : Piece Y Y'}
    {j : Q.cob.bordism.carrier → P.cob.bordism.carrier} {S : Set P.cob.bordism.carrier}
    (hj : P.IsSideVia Q j S) (hS : ψ.source ⊆ S)
    (hint : ∀ x, j x ∈ ψ.source → (𝓡∂ 4).IsInteriorPoint x)
    {f' g' : Q.cob.bordism.carrier → ℝ} {α β : ℝ} (hα : 0 < α)
    (hf : ∀ x, f' x = α * f (j x) + β) (hg : ∀ x, g' x = α * g (j x) + β) :
    ∃ (a' c' : ℝ) (ψ' : OpenPartialHomeomorph Q.cob.bordism.carrier (Space 3)),
      IsBirthVia Q.cob f' g' i a' c' ψ' ∧ ψ'.source = j ⁻¹' ψ.source := by
  have : Nonempty Q.cob.bordism.carrier := ⟨Q.cob.bordism.inEnd Y.basepoint⟩
  have hloc : ∀ x, j x ∈ ψ.source → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j x := fun x hx =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (hint x hx)
      (Eventually.of_forall fun y => hj.contMDiff y) (hj.bijective_mfderiv x)
  have hinv : ∀ y ∈ ψ.source, j (invFun j y) = y := fun y hy =>
    invFun_eq (hj.range_eq.ge (hS hy))
  have hto : ContMDiffOn (𝓡∂ 4) (𝓡 4) ∞ (ψ ∘ j) (j ⁻¹' ψ.source) :=
    h.contMDiffOn.comp hj.contMDiff.contMDiffOn subset_rfl
  have hfrom : ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ (invFun j ∘ ψ.symm) ψ.target := fun z hz => by
    have hy := hinv _ (ψ.map_target hz)
    have hl := hloc (invFun j (ψ.symm z)) (by rw [hy]; exact ψ.map_target hz)
    have hev : invFun j =ᶠ[𝓝 (ψ.symm z)] hl.localInverse := by
      refine Eventually.mono (hy ▸ hl.localInverse_eventuallyEq_right) fun w hw => ?_
      have hw' : j (hl.localInverse w) = w := hw
      conv_lhs => rw [← hw']
      exact leftInverse_invFun hj.injective _
    have h1 : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ hl.localInverse (ψ.symm z) := by
      have := hl.localInverse_contMDiffAt
      rwa [hy] at this
    exact ((h1.congr_of_eventuallyEq hev).comp z
      (h.contMDiffOn_symm.contMDiffAt (ψ.open_target.mem_nhds hz))).contMDiffWithinAt
  let ψ' : OpenPartialHomeomorph Q.cob.bordism.carrier (Space 3) :=
    { toFun := ψ ∘ j
      invFun := invFun j ∘ ψ.symm
      source := j ⁻¹' ψ.source
      target := ψ.target
      map_source' := fun x hx => ψ.map_source hx
      map_target' := fun z hz => by
        show j (invFun j (ψ.symm z)) ∈ ψ.source
        rw [hinv _ (ψ.map_target hz)]
        exact ψ.map_target hz
      left_inv' := fun x hx => by
        show invFun j (ψ.symm (ψ (j x))) = x
        rw [ψ.left_inv hx]
        exact leftInverse_invFun hj.injective x
      right_inv' := fun z hz => by
        show ψ (j (invFun j (ψ.symm z))) = z
        rw [hinv _ (ψ.map_target hz), ψ.right_inv hz]
      open_source := ψ.open_source.preimage hj.contMDiff.continuous
      open_target := ψ.open_target
      continuousOn_toFun := hto.continuousOn
      continuousOn_invFun := hfrom.continuousOn }
  refine ⟨α * a, α * c + β, ψ', ⟨h.le, mul_pos hα h.scale_pos, fun x hx => hint x hx, hto, hfrom,
    h.closedBall_subset, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, rfl⟩
  · show f' x = α * a * flat (Canon.morseSign i) (ψ (j x)) + (α * c + β)
    rw [hf, h.eq_flat _ hx]
    ring
  · show g' x = α * a * height (Canon.morseSign i) 0 (ψ (j x)) + (α * c + β)
    rw [hg, h.eq_height _ hx]
    ring
  · rw [hf, hg, h.eq_outside _ hx]

end FloerAnalysis.Piece

end
