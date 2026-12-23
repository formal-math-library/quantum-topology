import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring
import Canon.CategoryTheory.Monoidal.Fusion.DiagonalRingProof.UnitAction

universe w v u

namespace CategoryTheory.IsMultiringCategory

open MonoidalCategory _root_.CategoryTheory.Limits

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [hC : IsMultiringCategory k C]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- A composite `epi ≫ mono` that vanishes forces the middle object to be zero. -/
theorem isZero_of_epi_comp_mono_eq_zero {X Y Z : C} (e : X ⟶ Y) (m : Y ⟶ Z) [Epi e] [Mono m]
    (h : e ≫ m = 0) : IsZero Y :=
  IsZero.of_mono_eq_zero m ((cancel_epi e).1 (by rw [h, comp_zero]))

include hC in
/-- H4 (EGNO Theorem 4.3.1, its core): in a multiring category, `End(𝟙)` has no nonzero
square-zero element. -/
theorem eq_zero_of_comp_self_eq_zero (a : 𝟙_ C ⟶ 𝟙_ C) (ha : a ≫ a = 0) : a = 0 := by
  have hfac : factorThruImage a ≫ image.ι a = a := image.fac a
  have hιπ : image.ι a ≫ factorThruImage a = 0 := by
    apply (cancel_epi (factorThruImage a)).1
    apply (cancel_mono (image.ι a)).1
    simp only [Category.assoc, comp_zero, zero_comp]
    rw [reassoc_of% hfac, hfac, ha]
  have hκ : kernel.ι (factorThruImage a) ≫ a = 0 :=
    calc kernel.ι (factorThruImage a) ≫ a
        = kernel.ι (factorThruImage a) ≫ factorThruImage a ≫ image.ι a := by rw [hfac]
      _ = 0 := by rw [kernel.condition_assoc, zero_comp]
  have h1 : a ▷ kernel (factorThruImage a) = 0 := by
    have h := leftUnitAction_naturality a (kernel.ι (factorThruImage a))
    rw [leftUnitAction_tensorUnit, hκ] at h
    have h' : (λ_ _).inv ≫ a ▷ kernel (factorThruImage a) ≫ (λ_ _).hom = 0 :=
      (cancel_mono (kernel.ι (factorThruImage a))).1 (by rw [← h, zero_comp])
    rw [Iso.inv_comp_eq, comp_zero] at h'
    exact (cancel_mono (λ_ _).hom).1 (h'.trans zero_comp.symm)
  have h2 : image a ◁ a = 0 := by
    have h := rightUnitAction_naturality a (factorThruImage a)
    have ha' : a ≫ factorThruImage a = 0 :=
      calc a ≫ factorThruImage a = (factorThruImage a ≫ image.ι a) ≫ factorThruImage a := by
            rw [hfac]
        _ = 0 := by rw [Category.assoc, hιπ, comp_zero]
    rw [rightUnitAction_tensorUnit, ha'] at h
    have h' : (ρ_ _).inv ≫ image a ◁ a ≫ (ρ_ _).hom = 0 :=
      (cancel_epi (factorThruImage a)).1 (by rw [h, comp_zero])
    rw [Iso.inv_comp_eq, comp_zero] at h'
    exact (cancel_mono (ρ_ _).hom).1 (h'.trans zero_comp.symm)
  have := hC.preservesFiniteColimits_tensorRight (kernel (factorThruImage a))
  have := hC.preservesFiniteLimits_tensorRight (kernel (factorThruImage a))
  have := hC.preservesFiniteColimits_tensorLeft (image a)
  have := hC.preservesFiniteLimits_tensorLeft (image a)
  have hJK : IsZero (image a ⊗ kernel (factorThruImage a)) := by
    have : Epi (factorThruImage a ▷ kernel (factorThruImage a)) :=
      (tensorRight (kernel (factorThruImage a))).map_epi (factorThruImage a)
    have : Mono (image.ι a ▷ kernel (factorThruImage a)) :=
      (tensorRight (kernel (factorThruImage a))).map_mono (image.ι a)
    refine isZero_of_epi_comp_mono_eq_zero (factorThruImage a ▷ _) (image.ι a ▷ _) ?_
    rw [← comp_whiskerRight, hfac, h1]
  have hJJ : IsZero (image a ⊗ image a) := by
    have : Epi (image a ◁ factorThruImage a) := (tensorLeft (image a)).map_epi (factorThruImage a)
    have : Mono (image a ◁ image.ι a) := (tensorLeft (image a)).map_mono (image.ι a)
    refine isZero_of_epi_comp_mono_eq_zero (image a ◁ factorThruImage a) (image a ◁ image.ι a) ?_
    rw [← whiskerLeft_comp, hfac, h2]
  have hJ1 : IsZero (image a ⊗ 𝟙_ C) := by
    have hker : IsZero (kernel ((tensorLeft (image a)).map (factorThruImage a))) :=
      IsZero.of_iso hJK (PreservesKernel.iso (tensorLeft (image a)) (factorThruImage a)).symm
    have hl := kernel.lift_ι ((tensorLeft (image a)).map (factorThruImage a)) (𝟙 _)
      (hJJ.eq_of_tgt _ _)
    rw [hker.eq_of_tgt (kernel.lift _ _ _) 0, zero_comp] at hl
    exact (IsZero.iff_id_eq_zero _).2 hl.symm
  have hJ : IsZero (image a) := IsZero.of_iso hJ1 (ρ_ (image a)).symm
  rw [← hfac, hJ.eq_of_src (image.ι a) 0, comp_zero]

end CategoryTheory.IsMultiringCategory
