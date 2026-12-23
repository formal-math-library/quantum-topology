import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram.FinalCone
import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram.SliceOver.Sanity
import Canon.Lemmas.ComparisonTheorems.LimitOfDiagram.FatSlicePullback
import Canon.Lemmas.Checks.ThinSlice
import Canon.Lemmas.InfinityCat.LocalObjects.Calculus

/-!
# The slice over a diagram inside the cone space

For a diagram `F : I ⟶ A` in an ∞-category `A` the slice `A/F` is a deformation retract of the cone
space `SSet.coneSpace F`, and the inclusion is the identity on cones.

## Main results

* `Checks.ThinSlice.exists_retraction`: the same for the slices over an object.
* `Checks.ThinSlice.exists_diagram_retraction`: the slices over a diagram.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  InfinityCat ComparisonTheorems.LimitOfDiagram

namespace Checks.ThinSlice

variable {I A W : SSet.{u}} {F : I ⟶ A}

/-- The slice over an object `y` of an ∞-category is a deformation retract of the fat slice, and the
inclusion sends an object to the edge to `y` that it is. -/
theorem exists_retraction [Quasicategory W] (y : W _⦋0⦌) :
    ∃ (φ : sliceOverVertex y ⟶ altSliceOver (SSet.yonedaEquiv.symm y))
      (ψ : altSliceOver (SSet.yonedaEquiv.symm y) ⟶ sliceOverVertex y)
      (H : altSliceOver (SSet.yonedaEquiv.symm y) ⊗ Δ[1] ⟶ altSliceOver _),
      φ ≫ altSliceOver.forget _ = Export.sliceOverVertexForget y ∧
        ψ ≫ Export.sliceOverVertexForget y = altSliceOver.forget _ ∧
        H ≫ altSliceOver.forget _ = fst _ _ ≫ altSliceOver.forget _ ∧
        φ ≫ ψ = 𝟙 _ ∧ ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = ψ ≫ φ ∧ φ ▷ Δ[1] ≫ H = fst _ _ ≫ φ ∧
        ∀ s : (sliceOverVertex y) _⦋0⦌,
          (SSet.yonedaEquiv.symm s ≫ φ) ▷ Δ[1] ≫ altSliceOver.cocone y =
            snd _ _ ≫ SSet.yonedaEquiv.symm (InfinityFoundations.coneOver s) := by
  obtain ⟨e, he, he'⟩ := exists_sliceOverVertex_iso y
  obtain ⟨φ, hφ, hφ', hm⟩ := exists_inclusion y
  have hπ : LiftsHomotopiesFromOne (Export.sliceOverVertexForget y) := fun B S H g f h₁ h₂ h₃ =>
    let ⟨L, hL, hL', hL''⟩ := exists_homotopy_lift (isRightFibration_sliceOverVertexForget y) S.ι
      H g f h₁ h₂ h₃.symm
    ⟨L, hL', hL'', hL⟩
  have hf : (e.hom ≫ φ) ≫ altSliceOver.forget _ = Export.sliceOverVertexForget y := by
    rw [Category.assoc, hφ', he]
  obtain ⟨ψ, hψ, hψ'⟩ := IsOrth.exists_lift
    ((isOrth_inclusion hφ hπ (altSliceOver.forget _)).iso_comp e) (𝟙 _)
    (by rw [Category.id_comp, hf])
  obtain ⟨H, h₀, h₁, hH, hH'⟩ := IsOrth.exists_homotopy
    ((isOrth_inclusion hφ (LiftsHomotopiesFromOne.altSliceOver_forget y)
      (altSliceOver.forget _)).iso_comp e)
    (𝟙 _) (ψ ≫ e.hom ≫ φ) (Category.id_comp _) (by rw [Category.assoc, hf, hψ'])
    (fst _ _ ≫ e.hom ≫ φ) (Category.assoc _ _ _) (by rw [ι₀_fst_assoc, Category.comp_id])
    (by rw [ι₁_fst_assoc, ← Category.assoc (e.hom ≫ φ), hψ, Category.id_comp])
  refine ⟨e.hom ≫ φ, ψ, H, hf, hψ', hH', hψ, h₀, h₁, hH, fun s => ?_⟩
  rw [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_whiskerRight_assoc, hφ,
    whiskerRight_contraction, he']
  rfl

/-- The natural transformation of a cone, as an edge of `Hom(I, A)`. -/
theorem arrowCylinder_toConeOver (c : (sliceOverDiagram F) _⦋0⦌) :
    arrowCylinder (SSet.yonedaEquiv.symm (toConeOver c)) =
      snd _ _ ≫ SSet.yonedaEquiv.symm (edge c) := by
  have e : (α_ I Δ[0] Δ[1]).inv ≫ lift (snd (I ⊗ Δ[0]) Δ[1]) (fst (I ⊗ Δ[0]) Δ[1]) ≫
      Δ[1] ◁ fst I Δ[0] ≫ (β_ Δ[1] I).hom = I ◁ snd Δ[0] Δ[1] := by
    ext n x <;> rfl
  have h : SSet.yonedaEquiv.symm (toConeOver c) ≫ pullback.fst _ _ =
      curry (fst I Δ[0] ≫ legs c) := by
    rw [toConeOver, Equiv.symm_apply_apply, pullback.lift_fst, const_diagramVertex]
  have h' : uncurry (uncurry (SSet.yonedaEquiv.symm (toConeOver c) ≫ pullback.fst _ _)) =
      Δ[1] ◁ fst I Δ[0] ≫ (β_ Δ[1] I).hom ≫ homotopy c :=
    (congrArg uncurry ((congrArg uncurry h).trans (uncurry_curry _))).trans
      ((uncurry_natural_left _ _).trans (congrArg (Δ[1] ◁ fst I Δ[0] ≫ ·) (uncurry_curry _)))
  refine (congrArg (fun t => curry (_ ≫ _ ≫ t)) h').trans ((curry_eq_iff _ _).2 ?_)
  rw [uncurry_natural_left, ← e]
  rfl

/-- The slice over a diagram in an ∞-category is a deformation retract of the cone space, and on
objects the inclusion keeps the apex and the natural transformation of a cone. -/
theorem exists_diagram_retraction [Quasicategory A] (F : I ⟶ A) :
    ∃ (φ : sliceOverDiagram F ⟶ coneSpace F) (ψ : coneSpace F ⟶ sliceOverDiagram F)
      (H : coneSpace F ⊗ Δ[1] ⟶ coneSpace F), φ ≫ ψ = 𝟙 _ ∧ ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = ψ ≫ φ ∧
        φ ▷ Δ[1] ≫ H = fst _ _ ≫ φ ∧
        ∀ c : (sliceOverDiagram F) _⦋0⦌, φ.app _ c = toConeOver c := by
  obtain ⟨φ, ψ, H, hφ, hψ, hH, hφψ, h₀, h₁, hφH, hs⟩ := exists_retraction (diagramVertex F)
  let p₁ : sliceOverDiagram F ⟶ sliceOverVertex (diagramVertex F) := pullback.fst _ _
  let p₂ : sliceOverDiagram F ⟶ A := pullback.snd _ _
  have sq : IsPullback p₁ p₂ (Export.sliceOverVertexForget _) (constDiagram I A) :=
    IsPullback.of_hasPullback _ _
  let q₂ : coneSpace F ⟶ A := pullback.snd _ _
  have sq' : IsPullback (toFatSlice F) q₂ (altSliceOver.forget _) (constDiagram I A) :=
    isPullback_toFatSlice F
  obtain ⟨φ', h₁₁, h₁₂⟩ := sq'.exists_lift (p₁ ≫ φ) p₂ (by rw [Category.assoc, hφ, sq.w])
  obtain ⟨ψ', h₂₁, h₂₂⟩ := sq.exists_lift (toFatSlice F ≫ ψ) q₂ (by rw [Category.assoc, hψ, sq'.w])
  obtain ⟨H', h₃₁, h₃₂⟩ := sq'.exists_lift (toFatSlice F ▷ Δ[1] ≫ H) (fst _ _ ≫ q₂)
    (by rw [Category.assoc, hH, whiskerRight_fst_assoc, sq'.w, Category.assoc])
  refine ⟨φ', ψ', H', sq.hom_ext ?_ ?_, sq'.hom_ext ?_ ?_, sq'.hom_ext ?_ ?_, sq'.hom_ext ?_ ?_,
    fun c => SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp c φ').symm.trans
      (sq'.hom_ext (altSliceOver.hom_ext_cocone ?_) ?_))⟩
  · rw [Category.assoc, h₂₁, reassoc_of% h₁₁, hφψ, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, h₂₂, h₁₂, Category.id_comp]
  · rw [Category.assoc, h₃₁, ι₀_comp_assoc, h₀, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, h₃₂, ι₀_fst_assoc, Category.id_comp]
  · rw [Category.assoc, h₃₁, ι₁_comp_assoc, h₁, Category.assoc, h₁₁, reassoc_of% h₂₁]
  · rw [Category.assoc, h₃₂, ι₁_fst_assoc, Category.assoc, h₁₂, h₂₂]
  · rw [Category.assoc, h₃₁, ← comp_whiskerRight_assoc, h₁₁, comp_whiskerRight_assoc, hφH,
      whiskerRight_fst_assoc, Category.assoc, h₁₁]
  · rw [Category.assoc, h₃₂, whiskerRight_fst_assoc, Category.assoc, h₁₂]
  · rw [Category.assoc, h₁₁, ← Category.assoc, SSet.yonedaEquiv_symm_comp, hs,
      comp_toFatSlice_cocone, arrowCylinder_toConeOver]
    rfl
  · rw [Category.assoc, h₁₂, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, toConeOver,
      Equiv.symm_apply_apply]
    exact (pullback.lift_snd _ _ _).symm

end Checks.ThinSlice
