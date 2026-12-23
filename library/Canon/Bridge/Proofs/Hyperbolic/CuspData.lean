import Canon.Bridge.Proofs.Hyperbolic.CuspCover
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Hyperbolic.CuspBasis
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.CuspSlope
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold

/-!
# The cusps of an orientable manifold of finite volume

A complete structure of finite volume on an orientable space consists of Möbius isometries and
has a cusp basis: the cusp cover that the thick–thin decomposition gives, with every frame scaled
so that its horoball has height one.

## Main results

* `Hyperbolic.CompleteStructure.le_orientationPreserving_of_isOrientableManifold`: the group of
  a structure on an orientable space consists of Möbius isometries.
* `Hyperbolic.CompleteStructure.exists_cuspBasis`: finite volume gives a cusp basis.
* `Hyperbolic.CompleteStructure.exists_cuspBasis_interior`: the same for the interior of an
  orientable manifold with boundary.
-/

noncomputable section

open Set Topology MeasureTheory
open scoped MatrixGroups Manifold ContDiff

namespace Hyperbolic

open UpperHalfSpace
open Canon.UpperHalfSpace3 (frameTranslation translationMatrix toIsometryEquiv)

/-- An isometry that corresponds to the translation by `w` in a frame is that translation in the
coordinate of the frame. -/
theorem apply_smul_of_frameTranslation {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {g : SL(2, ℂ)}
    {w : ℂ} (h : isometryGroupEquiv γ = frameTranslation g w) (p : UpperHalfSpace) :
    γ (g • p) = g • UpperHalfSpace.shift w p := by
  refine toOther.injective ?_
  rw [← isometryGroupEquiv_apply, h, frameTranslation,
    Canon.UpperHalfSpace3.toIsometryEquiv_apply, toOther_smul, toOther_smul, toOther_shift,
    mul_smul, mul_smul, inv_smul_smul]

/-- The horoball of height `c` in a coordinate, read in the other model. -/
theorem mem_horoball_mul_dilationMatrix_iff (g : SL(2, ℂ)) {c : ℝ} (hc : 0 < c)
    (p : UpperHalfSpace) :
    p ∈ horoball (g * dilationMatrix c hc) ↔ c < (g⁻¹ • toOther p).height := by
  rw [horoball_mul_dilationMatrix, ← toOther_smul, toOther_height]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [inv_smul_smul]
    exact hq
  · exact fun h => ⟨g⁻¹ • p, h, smul_inv_smul g p⟩

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- The group of a complete structure on an orientable space consists of Möbius isometries. -/
theorem le_orientationPreserving_of_isOrientableManifold (S : CompleteStructure X)
    (hX : Canon.IsOrientableManifold 3 X) : S.Γ ≤ orientationPreserving := fun γ hγ => by
  obtain ⟨A, hA⟩ := S.exists_toIsometryEquiv_eq hX (otherGroupEquiv S.Γ ⟨γ, hγ⟩)
  exact ⟨A, isometryGroupEquiv.injective ((isometryGroupEquiv_moebius A).trans hA)⟩

/-- A complete structure of finite volume whose group preserves orientation has a cusp basis. -/
theorem exists_cuspBasis_of_le (S : CompleteStructure X) (hΓ : S.Γ ≤ orientationPreserving)
    (hS : S.volume < ⊤) : ∃ n, Nonempty (S.CuspBasis n) := by
  obtain ⟨s, -, hs, hsf⟩ := S.exists_isFundamentalDomain_ne_top hS
  obtain ⟨κ, hκ, ⟨C⟩⟩ := S.isUniformizingGroup.exists_cuspCover_of_measure_ne_top
    (fun δ => by
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
      obtain ⟨A, hA⟩ := hΓ γ.2
      exact ⟨A, (isometryGroupEquiv_moebius A).symm.trans (congrArg isometryGroupEquiv hA)⟩) hs hsf
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  let E : otherGroup S.Γ → S.Γ := (otherGroupEquiv S.Γ).symm
  have hE : ∀ δ, isometryGroupEquiv (E δ).1 = δ.1 := fun δ =>
    congrArg Subtype.val ((otherGroupEquiv S.Γ).apply_symm_apply δ)
  let c : Fin n → ℝ := fun j => C.height (e.symm j)
  have hc : ∀ j, 0 < c j := fun j => C.height_pos _
  let g : Fin n → SL(2, ℂ) := fun j => C.frame (e.symm j) * dilationMatrix (c j) (hc j)
  let m : Fin n → S.Γ := fun j => E (C.translation (e.symm j) 1 0)
  let l : Fin n → S.Γ := fun j => E (C.translation (e.symm j) 0 1)
  have hm : ∀ j p, (m j).1 (g j • p) =
      g j • UpperHalfSpace.shift (C.first (e.symm j) / (c j : ℂ)) p := fun j =>
    apply_mul_dilationMatrix_smul (apply_smul_of_frameTranslation ((hE _).trans
      (by simp [Canon.CuspCover.translation]))) _ _
  have hl : ∀ j p, (l j).1 (g j • p) =
      g j • UpperHalfSpace.shift (C.second (e.symm j) / (c j : ℂ)) p := fun j =>
    apply_mul_dilationMatrix_smul (apply_smul_of_frameTranslation ((hE _).trans
      (by simp [Canon.CuspCover.translation]))) _ _
  refine ⟨n, ⟨⟨m, l, g, fun j => C.first (e.symm j) / (c j : ℂ),
    fun j => C.second (e.symm j) / (c j : ℂ),
    fun j => linearIndependent_pair_div (C.linearIndependent _) (hc j).ne', hm, hl, ?_, ?_⟩⟩⟩
  · rintro i j γ hγ ⟨_, ⟨p, hp, rfl⟩, hq⟩
    rw [mem_horoball_mul_dilationMatrix_iff] at hp hq
    rw [← otherGroupEquiv_smul (Γ := S.Γ) ⟨γ, hγ⟩] at hq
    obtain ⟨hij, x, y, hxy⟩ := C.eq_of_mem _ _ _ _ hp hq
    refine ⟨e.symm.injective hij, ?_⟩
    have hγ' : (⟨γ, hγ⟩ : S.Γ) = m i ^ x * l i ^ y := by
      refine (otherGroupEquiv S.Γ).injective ?_
      rw [map_mul, map_zpow, map_zpow]
      simp only [m, l, E, MulEquiv.apply_symm_apply]
      rw [← C.translation_eq]
      exact Subtype.ext hxy
    have hγ'' : γ = (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ x *
        (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ y :=
      (congrArg Subtype.val hγ').trans ((Subgroup.coe_mul _ _ _).trans
        (congrArg₂ (· * ·) (Subgroup.coe_zpow _ _ _) (Subgroup.coe_zpow _ _ _)))
    exact (mem_closure_pair_iff_exists_zpow_mul_zpow (hm i) (hl i)).2 ⟨x, y, hγ''.symm⟩
  · refine ⟨toOther ⁻¹' C.core, toOther.toHomeomorph.isCompact_preimage.2 C.isCompact_core,
      fun p => ?_⟩
    obtain ⟨δ, hδ⟩ := C.exists_smul_mem (toOther p)
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
    rw [otherGroupEquiv_smul] at hδ
    refine ⟨γ.1, γ.2, ?_⟩
    rcases hδ with hδ | ⟨i, hi⟩
    · exact Or.inl hδ
    · refine Or.inr (mem_iUnion.2 ⟨e i, ?_⟩)
      rw [mem_horoball_mul_dilationMatrix_iff]
      simpa only [c, Equiv.symm_apply_apply] using hi

/-- A complete structure of finite volume on an orientable space has a cusp basis. -/
theorem exists_cuspBasis (S : CompleteStructure X) (hX : Canon.IsOrientableManifold 3 X)
    (hS : S.volume < ⊤) : ∃ n, Nonempty (S.CuspBasis n) :=
  S.exists_cuspBasis_of_le (S.le_orientationPreserving_of_isOrientableManifold hX) hS

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The interior of an orientable manifold with boundary that carries a complete structure is
orientable. -/
theorem isOrientableManifold_interior (S : CompleteStructure ((𝓡∂ 3).interior M))
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) :
    Canon.IsOrientableManifold 3 ((𝓡∂ 3).interior M) := by
  have : Nonempty ((𝓡∂ 3).interior M) := ⟨S.proj (UpperHalfSpace.mk 0 1 one_pos)⟩
  have hopen : IsOpen ((𝓡∂ 3).interior M) := by
    rw [← TopManifold.other_manifoldInterior_eq_modelInterior]
    exact Canon.isOpen_manifoldInterior
  exact (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hor).of_isOpenEmbedding
    hopen.isOpenEmbedding_subtypeVal

/-- A complete structure of finite volume on the interior of an orientable manifold with
boundary consists of Möbius isometries and has a cusp basis. -/
theorem exists_cuspBasis_interior (S : CompleteStructure ((𝓡∂ 3).interior M))
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hS : S.volume < ⊤) :
    S.Γ ≤ orientationPreserving ∧ ∃ n, Nonempty (S.CuspBasis n) :=
  ⟨S.le_orientationPreserving_of_isOrientableManifold (S.isOrientableManifold_interior hor),
    S.exists_cuspBasis (S.isOrientableManifold_interior hor) hS⟩

end CompleteStructure

end Hyperbolic

end
