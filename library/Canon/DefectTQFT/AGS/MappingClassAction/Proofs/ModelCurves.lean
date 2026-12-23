import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ModelSeparating
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height

/-!
# The standard curves on the standard surface

For the orientation of the collar, each standard word of the standard graph is, up to inversion,
the class in the marking of a simple closed curve of the standard surface, the left-handed twist
about which induces the twist about the word.  For the word `1` the curve is the one behind the
last hole.

## Main result

* `DefectTQFT.AGS.exists_modelTwist`
-/

namespace DefectTQFT.AGS

open Set Function
open scoped Manifold ContDiff
open Canon.HandlebodyProfile Canon.StandardSurface Canon.CharacterVariety.HandlebodyDensity
open Canon.SurfaceWord

noncomputable section

variable {g : ℕ}

/-- The word around the cilium is trivial in the marking. -/
theorem modelMarking_boundaryWord : modelMarking g (boundaryWord g) = 1 := by
  rw [← MonoidHom.mem_ker, ker_modelMarking]
  exact Subgroup.subset_normalClosure rfl

/-- The twist about no handle is trivial. -/
theorem twistSeparating_zero (h : 0 ≤ g) : twistSeparating h = 1 := by
  refine MulEquiv.toMonoidHom_injective (hom_ext_handle fun j => ?_)
  obtain ⟨hA, hB⟩ := twistSeparating_apply h j
  simp only [MulEquiv.coe_toMonoidHom, hA, hB, Nat.not_lt_zero, if_false]
  exact ⟨rfl, rfl⟩

/-- The twist about all handles is the conjugation by the word around the cilium. -/
theorem twistSeparating_self : twistSeparating (le_refl g) = MulAut.conj (boundaryWord g) := by
  refine MulEquiv.toMonoidHom_injective (hom_ext_handle fun j => ?_)
  obtain ⟨hA, hB⟩ := twistSeparating_apply (le_refl g) j
  simp only [MulEquiv.coe_toMonoidHom, hA, hB, j.2, if_true, initialBoundary_self,
    MulAut.conj_apply, and_self]

/-- **The standard curves and their twists.** -/
theorem exists_modelTwist (hg : 0 < g) {w₀ : FreeGroup (Fin (2 * g))}
    {T : MulAut (FreeGroup (Fin (2 * g)))}
    (h : (∃ i : Fin g, (i : ℕ) = 0 ∧ w₀ = handleA i ∧ T = twistA i) ∨
      ∃ (m : ℕ) (h : m ≤ g), w₀ = initialBoundary h ∧ T = twistSeparating h) :
    ∃ (δ : Canon.SimpleClosedCurve (𝓡 2) (Surface g))
      (F : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g))),
      _root_.Surface.IsLeftDehnTwist (leftOrientation g) δ.range (QuotientGroup.mk F) ∧
      (F : Surface g ≃ₜ Surface g).Induces (modelMarking g) T ∧
      (Canon.LoopRepresents δ.toFun (modelMarking g w₀) ∨
        Canon.LoopRepresents δ.toFun (modelMarking g w₀)⁻¹) := by
  rcases h with ⟨i, -, rfl, rfl⟩ | ⟨m, hm, rfl, rfl⟩
  · obtain ⟨F, h₁, h₂⟩ := exists_leftTwist_rimCircle i
    refine ⟨rangeCurve g (Nat.lt_succ_self (i : ℕ)) i.2, F, ?_, h₂, .inl ?_⟩
    · rw [range_rangeCurve]
      exact h₁.of_isotopic (isotopic_roundCircle_rimCircle i.2).symm
    · have h := loopRepresents_rangeCurve (g := g) (Nat.lt_succ_self (i : ℕ)) i.2
      rw [prefixProd_succ, inv_mul_cancel_left] at h
      refine h.of_isConj (isConj_iff.2 ⟨prefixProd (loops g).x (i : ℕ), ?_⟩)
      rw [modelMarking, (tupleMarking_handle (loops g) i).1]
  · rcases m.eq_zero_or_pos with rfl | hpos
    · obtain ⟨j, rfl⟩ : ∃ j, g = j + 1 := ⟨g - 1, by omega⟩
      obtain ⟨F, h₁, h₂⟩ := exists_leftTwist_chordCurve (g := j + 1) (i := j) (lt_add_one j)
      have hR := loopRepresents_chordBand_initialBoundary (g := j + 1) (i := j) (lt_add_one j)
      rw [initialBoundary_self, modelMarking_boundaryWord] at hR
      refine ⟨(isAnnularBand_chordBand (lt_add_one j)).parallel 0, F, h₁, ?_, .inl ?_⟩
      · have h := h₂.conj_mul (boundaryWord (j + 1))⁻¹
        rwa [twistSeparating_self, ← map_mul, inv_mul_cancel, map_one, ← twistSeparating_zero hm]
          at h
      · rw [initialBoundary_zero, map_one, ← inv_one]
        exact hR
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      obtain ⟨F, h₁, h₂⟩ := exists_leftTwist_chordCurve (i := j) hm
      exact ⟨(isAnnularBand_chordBand hm).parallel 0, F, h₁, h₂,
        .inr (loopRepresents_chordBand_initialBoundary hm)⟩

end

end DefectTQFT.AGS
