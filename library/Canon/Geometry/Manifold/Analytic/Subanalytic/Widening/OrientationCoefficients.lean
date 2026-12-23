import Canon.Geometry.Manifold.Analytic.Subanalytic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.LocallyConstant.Basic

open scoped Manifold Topology
open Set TopologicalSpace Opposite Filter

namespace OrientationWidening

/-- On the model space `ℝ` (its one chart the identity) the orientation cocycle is `1`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered (p. 342).
Catalogue: rt-def-orientation-sheaf.
-/
theorem orientationSign_real (x y : ℝ) : orientationSign 𝓘(ℝ, ℝ) ℝ x y = 1 := by
  have hd : fderivWithin ℝ (extChartAt 𝓘(ℝ, ℝ) x ∘ (extChartAt 𝓘(ℝ, ℝ) y).symm)
      (range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) y y) = ContinuousLinearMap.id ℝ ℝ := by
    rw [show (extChartAt 𝓘(ℝ, ℝ) x ∘ (extChartAt 𝓘(ℝ, ℝ) y).symm) = id from rfl,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ, fderiv_id]
  rw [orientationSign, tangentCoordChange_def, hd]
  simp [ContinuousLinearMap.det]

/-- For any coefficient ring `R`, evaluation at `0` is a bijection from the global sections of
`ω_ℝ ⊗ R` to `R`: a section is locally constant in the one chart of `ℝ`, hence constant.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered (p. 342).
Catalogue: rt-def-orientation-sheaf.
-/
theorem orientationSections_real_eval_bijective (R : Type) [Ring R] :
    Function.Bijective
      (fun s : orientationSections 𝓘(ℝ, ℝ) R (⊤ : Opens ℝ) => s.1 ⟨0, trivial⟩) := by
  have hconst : ∀ s : orientationSections 𝓘(ℝ, ℝ) R (⊤ : Opens ℝ), ∀ y : (⊤ : Opens ℝ),
      s.1 y = s.1 ⟨0, trivial⟩ := by
    intro s y
    have hs : IsLocallyConstant (fun z : ℝ => s.1 ⟨z, trivial⟩) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro z
      exact (s.2 ⟨z, trivial⟩).mono fun w h => by simpa [orientationSign_real] using h trivial
    exact hs.apply_eq_of_preconnectedSpace y.1 0
  refine ⟨fun s t hst => Subtype.ext (funext fun y => (hconst s y).trans
    (hst.trans (hconst t y).symm)), fun c => ⟨⟨fun _ => c, ?_⟩, rfl⟩⟩
  intro x
  exact Eventually.of_forall fun y _ => by simp [orientationSign_real]

/-- The witness: the module of global sections of the declared sheaf `orientationSheaf` on `ℝ`
with coefficients `ZMod 2` (not the source's `ℤ`) is `ℤ/2`: it has exactly two elements, the zero
section and the section `1`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered (p. 342).
Catalogue: rt-def-orientation-sheaf.
-/
theorem card_globalSections_zmod_two :
    Nat.card ((orientationSheaf 𝓘(ℝ, ℝ) ℝ (ZMod 2)).obj.obj (op ⊤)) = 2 := by
  change Nat.card (orientationSections 𝓘(ℝ, ℝ) (ZMod 2) (⊤ : Opens ℝ)) = 2
  rw [Nat.card_eq_of_bijective _ (orientationSections_real_eval_bijective (ZMod 2)),
    Nat.card_zmod]

/-- The dropped assumption fails at the witness: the coefficient ring `ZMod 2` is not `ℤ` (it is
finite, `ℤ` is not), so the sheaf above is not the source's `ω_ℝ`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered (p. 342).
Catalogue: rt-def-orientation-sheaf.
-/
theorem not_nonempty_ringEquiv_zmod_two_int : ¬ Nonempty (ZMod 2 ≃+* ℤ) := by
  rintro ⟨e⟩
  have : Finite ℤ := Finite.of_equiv (ZMod 2) e.toEquiv
  exact not_finite ℤ

/-- The printed case back: with the source's coefficients `ℤ`, the global sections of
`orientationSheaf` on `ℝ` (connected, orientable) are `ℤ`, by evaluation at `0`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered (p. 342).
Catalogue: rt-def-orientation-sheaf.
-/
theorem globalSections_int_eval_bijective :
    Function.Bijective (fun s : (orientationSheaf 𝓘(ℝ, ℝ) ℝ ℤ).obj.obj (op ⊤) =>
      (s : orientationSections 𝓘(ℝ, ℝ) ℤ (⊤ : Opens ℝ)).1 ⟨0, trivial⟩) :=
  orientationSections_real_eval_bijective ℤ

end OrientationWidening
