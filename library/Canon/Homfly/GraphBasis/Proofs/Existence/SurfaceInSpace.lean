/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.SpineComplement

/-!
# The surface of the model handlebody in space

The surface of the model handlebody is read homeomorphically as the surface of the handlebody in
space.

## Main definitions

* `SkeinStructure.GraphBasis.surfaceHomeomorph`: the homeomorphism.
-/

open scoped Manifold ContDiff
open BordismB Set Function DGGPR
open Canon.HandlebodyProfile (rounded)

noncomputable section

namespace SkeinStructure.GraphBasis

variable (G : ℕ)

/-- The surface read in space. -/
theorem toSpace_outEnd (x : (Model.surface G).carrier) :
    Model.toSpace G ((Model.bordism G).outEnd x) =
      Knot.coords3 (Canon.DoubleModel.spaceCollar G (x, 0)) := by
  show Model.toSpace G ((Model.bordism G).outCollar (Manifold.halfLineMk 0, x)) = _
  rw [Model.toSpace_outCollar]
  simp [Manifold.halfLineMk]

/-- The surface goes onto the surface in space. -/
theorem toSpace_outEnd_mem (x : (Model.surface G).carrier) :
    Model.toSpace G ((Model.bordism G).outEnd x) ∈ surfaceInSpace G := by
  rw [toSpace_outEnd]
  have h := Canon.DoubleModel.rounded_spaceCollar G (x, 0)
  rw [← Skein.ofCoords3_coords3 (Canon.DoubleModel.spaceCollar G (x, 0))] at h
  generalize Knot.coords3 (Canon.DoubleModel.spaceCollar G (x, 0)) = p at h ⊢
  rw [Canon.DoubleModel.collarLevel_zero, rounded, Skein.ofCoords3_apply,
    Canon.HandlebodyProfile.profile_congr (q' := !₂[p.1, p.2.1, 0]) (by simp) (by simp)] at h
  simp only [Matrix.cons_val] at h
  show p.2.2 ^ 2 = _
  rw [sheetProfile]
  linarith

/-- Every point of the surface in space is read from the surface. -/
theorem exists_outEnd_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ surfaceInSpace G) :
    ∃ x, Model.toSpace G ((Model.bordism G).outEnd x) = p := by
  have e : rounded G (Skein.ofCoords3 p) = Canon.StandardCollar.level G / 2 := by
    have hp' : p.2.2 ^ 2 = sheetProfile G (p.1, p.2.1) := hp
    rw [rounded, Skein.ofCoords3_apply,
      Canon.HandlebodyProfile.profile_congr (q' := !₂[p.1, p.2.1, 0]) (by simp) (by simp)]
    simp only [Matrix.cons_val]
    rw [sheetProfile] at hp'
    linarith
  have hL := (Canon.StandardCollar.level_spec G).1
  obtain ⟨⟨x, s⟩, hx⟩ := Canon.DoubleModel.exists_spaceCollar_eq G
    (q := Skein.ofCoords3 p) (by linarith) (by linarith)
  have hs : s = 0 := by
    rw [← hx, Canon.DoubleModel.rounded_spaceCollar, ← Canon.DoubleModel.collarLevel_zero] at e
    exact (Canon.DoubleModel.strictMono_collarLevel G).injective e
  subst hs
  exact ⟨x, by rw [toSpace_outEnd, hx, Skein.coords3_ofCoords3]⟩

/-- The surface of the model read in space. -/
def surfaceHomeomorph : (Model.surface G).carrier ≃ₜ surfaceInSpace G :=
  (Equiv.ofBijective (fun x => (⟨_, toSpace_outEnd_mem G x⟩ : surfaceInSpace G))
    ⟨fun x y h => by
      have h' := (Model.injective_toSpace G) (congrArg Subtype.val h)
      exact congrArg Prod.snd ((Model.bordism G).isOpenEmbedding_outCollar.injective h'),
    fun p => by
      obtain ⟨x, hx⟩ := exists_outEnd_eq G p.2
      exact ⟨x, Subtype.ext hx⟩⟩).toHomeomorphOfContinuousClosed
    (((Model.contMDiff_toSpace G).continuous.comp
      (Model.bordism G).outEnd.continuous).subtype_mk _)
    (((Model.contMDiff_toSpace G).continuous.comp
      (Model.bordism G).outEnd.continuous).subtype_mk _).isClosedMap

end SkeinStructure.GraphBasis

end
