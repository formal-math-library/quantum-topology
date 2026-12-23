/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ModelOfLocalDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SphereBall

/-!
# Compact manifolds with a collar as bounding manifolds

A compact oriented manifold with a collar of its boundary `P` is a bounding manifold of `P`, also
when its charts have another model: near the boundary the collar gives charts, and at an interior
point every model of the same dimension does.

## Main results

* `BordismB.exists_bounding_diffeomorph_of_collar`: the bounding manifold, and an
  orientation-preserving diffeomorphism onto it.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H' X]
  [IsManifold J ∞ X]

/-- **A compact oriented manifold with a collar of its whole boundary is a bounding manifold**, over
every model of the boundary. -/
theorem exists_bounding_diffeomorph_of_collar (hd : finrank ℝ E' = finrank ℝ E + 1)
    (oX : Manifold.Orientation J X) {c : EuclideanHalfSpace 1 × P → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod I) J ∞ c) (hci : Injective c)
    (hco : (halfLine.prod o).Reverses oX c) (hb : J.boundary X = c '' {p | p.1.1 0 = 0}) :
    ∃ (B : Bounding I P o) (h : X ≃ₘ^∞⟮J, (𝓡∂ 1).prod I⟯ B.carrier),
      oX.Preserves B.orientation h ∧ ∀ p, B.collar p = h (c p) := by
  obtain ⟨_, _, hid⟩ := Manifold.exists_chartedSpace_of_isLocalDiffeomorphAt
    (J := (𝓡∂ 1).prod I) (I := J) (W := X) fun x => by
      rcases J.isInteriorPoint_or_isBoundaryPoint x with hx | hx
      · exact Manifold.exists_isLocalDiffeomorphAt_of_isInteriorPoint (by simp [hd, add_comm]) hx
      obtain ⟨⟨t, p⟩, -, rfl⟩ := hb.subset hx
      have h1 := ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph t).prodMap
        (Manifold.isLocalDiffeomorphAt_chart_symm (I := I) (k := ∞) (e := chartAt H p)
          (IsManifold.chart_mem_maximalAtlas p) (mem_chart_target H p))
      have h2 := h1.comp _ _ (hc _)
      rw [chartedSpaceSelf_prod] at h2
      exact ⟨_, _, h2, congrArg (fun q => c (t, q)) ((chartAt H p).left_inv (mem_chart_source H p))⟩
  let D : X ≃ₘ^∞⟮(𝓡∂ 1).prod I, J⟯ X := hid.diffeomorphOfBijective bijective_id
  let oB : Manifold.Orientation ((𝓡∂ 1).prod I) X :=
    oX.comap id (hid.contMDiff.of_le (by simp)) fun x =>
      ((hid x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have ho : oB.Preserves oX D := Manifold.Orientation.preserves_comap _ _ _ _
  exact ⟨{
    carrier := X
    orientation := oB
    collar := D.symm ∘ c
    isLocalDiffeomorph_collar := fun p => (hc p).comp _ _ (D.symm.isLocalDiffeomorph _)
    injective_collar := D.symm.injective.comp hci
    reverses_collar := fun p => (ho.diffeomorph_symm (c p)).neg_neg.comp (hco p)
      (D.symm.mdifferentiable (by simp) _) (hc.contMDiff.mdifferentiable (by simp) _)
    boundary_eq := by
      rw [image_comp, ← hb, D.symm.image_boundary (by simp)] }, D.symm, ho.diffeomorph_symm,
    fun _ => rfl⟩

end BordismB
