import Canon.Geometry.Manifold.GenericMap.SheetData
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace GenericMap.WideningProbe.SheetsOverCriticalValue

open Set
open scoped Manifold

/-- The map `x ↦ x²` has exactly one sheet over `ℝ`: `f⁻¹(ℝ) = ℝ` is connected. -/
theorem card_sheets_sq_univ : Nat.card (Sheets (fun x : ℝ => x ^ 2) univ) = 1 := by
  have : PreconnectedSpace ↥((fun x : ℝ => x ^ 2) ⁻¹' univ) :=
    Subtype.preconnectedSpace (by simpa using isPreconnected_univ)
  have : Subsingleton (Sheets (fun x : ℝ => x ^ 2) univ) := ConnectedComponents.subsingleton
  have : Nonempty (Sheets (fun x : ℝ => x ^ 2) univ) :=
    ⟨ConnectedComponents.mk ⟨0, mem_univ _⟩⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

/-- The derivative of `x ↦ x²` at `x`, applied to `v`. -/
theorem fderiv_sq_apply (x v : ℝ) : fderiv ℝ (fun y : ℝ => y ^ 2) x v = v * (2 * x) := by
  rw [(hasDerivAt_pow 2 x).hasFDerivAt.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- The manifold derivative of `x ↦ x²` at `x`, applied to `v`. -/
theorem mfderiv_sq_apply (x v : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun y : ℝ => y ^ 2) x v = (v * (2 * x) : ℝ) := by
  rw [mfderiv_eq_fderiv]
  exact fderiv_sq_apply x v

/-- The set `U = ℝ` is not non-singular for `x ↦ x²`: the critical value `0` lies in `U` (it is a
point of the graphic, the image of the critical set). -/
theorem zero_mem_graphic_sq_inter_univ :
    (0 : ℝ) ∈ Manifold.graphic 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => x ^ 2) ∩ univ := by
  refine ⟨⟨0, ?_, by simp⟩, mem_univ _⟩
  show ¬ ∀ w : ℝ, ∃ v : ℝ, (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun y : ℝ => y ^ 2) 0 v : ℝ) = w
  simp only [mfderiv_sq_apply]
  intro h
  obtain ⟨v, hv⟩ := h 1
  have h01 : v * (2 * 0) = (1 : ℝ) := hv
  norm_num at h01

/-- Over `U = ℝ`, the one element of `Sheets (x ↦ x²) U` holds the two points `1 ≠ -1` over the
same point `1` of `U`: it is no sheet of a product `S × U`. -/
theorem sheets_sq_univ_not_section : ∃ x y : (fun x : ℝ => x ^ 2) ⁻¹' univ, x ≠ y ∧
    x.1 ^ 2 = y.1 ^ 2 ∧
    (ConnectedComponents.mk x : Sheets (fun x : ℝ => x ^ 2) univ) = ConnectedComponents.mk y := by
  have : PreconnectedSpace ↥((fun x : ℝ => x ^ 2) ⁻¹' univ) :=
    Subtype.preconnectedSpace (by simpa using isPreconnected_univ)
  refine ⟨⟨1, mem_univ _⟩, ⟨-1, mem_univ _⟩, ?_, by norm_num, ?_⟩
  · intro h
    have := congrArg Subtype.val h
    norm_num at this
  · exact Subsingleton.elim (α := ConnectedComponents _) _ _

/-- The printed case: `id` over the open interval `(0, 1)`, which holds no critical value, has
exactly one sheet. -/
theorem card_sheets_id_Ioo : Nat.card (Sheets (id : ℝ → ℝ) (Ioo 0 1)) = 1 := by
  have : PreconnectedSpace ↥((id : ℝ → ℝ) ⁻¹' Ioo 0 1) :=
    Subtype.preconnectedSpace (by simpa using isPreconnected_Ioo)
  have : Subsingleton (Sheets (id : ℝ → ℝ) (Ioo 0 1)) := ConnectedComponents.subsingleton
  have : Nonempty (Sheets (id : ℝ → ℝ) (Ioo 0 1)) :=
    ⟨ConnectedComponents.mk ⟨1 / 2, by norm_num⟩⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

/-- In the printed case `(0, 1)` is non-singular for `id`: no critical value lies in it. -/
theorem graphic_id_inter_Ioo : Manifold.graphic 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) ∩ Ioo 0 1 = ∅ := by
  have : Manifold.criticalSet 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) = ∅ := by
    ext x
    simp only [mem_empty_iff_false, iff_false]
    show ¬ ¬ Function.Surjective (mfderiv 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) x)
    rw [mfderiv_id]
    exact fun h => h fun y => ⟨y, rfl⟩
  rw [Manifold.graphic, this, image_empty, empty_inter]

end GenericMap.WideningProbe.SheetsOverCriticalValue
