import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.OrientationSubgroup

/-!
# The cusps of a manifold of finite volume, orientable or not

The orientation preserving elements of the group of a complete structure of finite volume form a
group of finite covolume, which has a cusp cover. So the group of the structure contains pairs of
independent translations, and its translates of a compact set and of their horoballs cover `H³`.

## Main results

* `Hyperbolic.CompleteStructure.exists_translations_cover`: the translations and the cover.
-/

noncomputable section

open Set Topology MeasureTheory
open scoped MatrixGroups

namespace Hyperbolic.CompleteStructure

open UpperHalfSpace

variable {Y : Type*} [TopologicalSpace Y]

/-- A complete structure of finite volume, orientable or not, has finitely many pairs of
independent translations in coordinates of horoballs, whose translates cover everything but a
compact set. -/
theorem exists_translations_cover (T : CompleteStructure Y) (hT : T.volume < ⊤) :
    ∃ (n : ℕ) (g : Fin n → SL(2, ℂ)) (a b : Fin n → ℂ) (m l : Fin n → T.Γ),
      (∀ i, LinearIndependent ℝ ![a i, b i]) ∧
      (∀ i p, (m i).1 (g i • p) = g i • shift (a i) p) ∧
      (∀ i p, (l i).1 (g i • p) = g i • shift (b i) p) ∧
      ∃ K, IsCompact K ∧ ∀ p, ∃ γ ∈ T.Γ, γ p ∈ K ∪ ⋃ i, horoball (g i) := by
  obtain ⟨s, -, hs, hsf⟩ := T.exists_isFundamentalDomain_ne_top hT
  have hU := T.isUniformizingGroup
  have hU' := hU.of_le (inf_le_left (b := Canon.UpperHalfSpace3.toIsometryEquiv.range))
  obtain ⟨t, -, ht⟩ := hU'.exists_isFundamentalDomain
  obtain ⟨κ, hκ, ⟨C⟩⟩ := hU'.exists_cuspCover_of_measure_ne_top (fun γ => γ.2.2) ht
    (hU.measure_inf_range_ne_top hs hsf ht)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  let E : κ → ℤ → ℤ → T.Γ := fun i x y =>
    (otherGroupEquiv T.Γ).symm ⟨_, (C.translation_mem i x y).1⟩
  have hE : ∀ i x y, isometryGroupEquiv (E i x y).1 =
      Canon.UpperHalfSpace3.frameTranslation (C.frame i) (x * C.first i + y * C.second i) :=
    fun i x y => congrArg Subtype.val ((otherGroupEquiv T.Γ).apply_symm_apply _)
  have hc : ∀ j, 0 < C.height (e.symm j) := fun j => C.height_pos _
  refine ⟨n, fun j => C.frame (e.symm j) * dilationMatrix _ (hc j),
    fun j => C.first (e.symm j) / (C.height (e.symm j) : ℂ),
    fun j => C.second (e.symm j) / (C.height (e.symm j) : ℂ),
    fun j => E (e.symm j) 1 0, fun j => E (e.symm j) 0 1,
    fun j => linearIndependent_pair_div (C.linearIndependent _) (hc j).ne',
    fun j => apply_mul_dilationMatrix_smul
      (apply_smul_of_frameTranslation ((hE _ 1 0).trans (by simp))) _ _,
    fun j => apply_mul_dilationMatrix_smul
      (apply_smul_of_frameTranslation ((hE _ 0 1).trans (by simp))) _ _,
    toOther ⁻¹' C.core, toOther.toHomeomorph.isCompact_preimage.2 C.isCompact_core, fun p => ?_⟩
  obtain ⟨⟨δ, hδ⟩, hp⟩ := C.exists_smul_mem (toOther p)
  obtain ⟨γ, hγ⟩ := (otherGroupEquiv T.Γ).surjective ⟨δ, hδ.1⟩
  have hγp : (⟨δ, hδ⟩ : (otherGroup T.Γ ⊓ Canon.UpperHalfSpace3.toIsometryEquiv.range :
      Subgroup _)) • toOther p = toOther (γ.1 p) := by
    rw [← otherGroupEquiv_smul, hγ]
    rfl
  rw [hγp] at hp
  refine ⟨γ.1, γ.2, ?_⟩
  rcases hp with hp | ⟨i, hi⟩
  · exact Or.inl hp
  · refine Or.inr (mem_iUnion.2 ⟨e i, ?_⟩)
    rw [mem_horoball_mul_dilationMatrix_iff, e.symm_apply_apply]
    exact hi

end Hyperbolic.CompleteStructure

end
