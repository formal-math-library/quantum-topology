/-
The ends of a cobordism are surfaces with outer collars in the boundary.
-/
import Canon.FiniteTypeFoundations.Cobordism.Basic
import Canon.Lemmas.FiniteTypeFoundations.StandardSurface
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamSide

/-!
# The top and the bottom of a cobordism

The top and the bottom surface of a cobordism lie in the boundary, and the vertical faces are
outer collars of their boundary circles, so both can serve as seams of a gluing.

## Main results

* `FiniteTypeFoundations.Cobordism.isSeamSide_top`, `isSeamSide_bottom`.
-/

open Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- The top surface is embedded in the model. -/
theorem isEmbedding_modelTop (g f : ℕ) : IsEmbedding (modelTop g f) :=
  IsEmbedding.of_comp (modelTop g f).continuous continuous_subtype_val
    ((Homeomorph.addRight vertical).isEmbedding.comp IsEmbedding.subtypeVal)

/-- The bottom surface is embedded in the model. -/
theorem isEmbedding_modelBottom (g f : ℕ) : IsEmbedding (modelBottom g f) :=
  IsEmbedding.of_comp (modelBottom g f).continuous continuous_subtype_val
    ((Homeomorph.addRight (-vertical)).isEmbedding.comp IsEmbedding.subtypeVal)

/-- The point over a rim point at a height. -/
def rimLift (g : ℕ) (t : C(I, Icc (-1 : ℝ) 1)) :
    C(boundary 2 (standardSurface g) × I, sideFaces) :=
  ⟨fun p => ⟨!₂[(p.1.1 : Space) 0, (p.1.1 : Space) 1, (t p.2 : ℝ)],
      by simpa using (boundary_standardSurface g).subset p.1.2,
      by simpa using abs_le.2 (t p.2).2⟩, by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)) _
    have hv : Continuous fun p : boundary 2 (standardSurface g) × I => ((p.1.1 : Space)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    fin_cases l
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp hv
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp hv
    · exact continuous_subtype_val.comp (t.continuous.comp continuous_snd)⟩

/-- A rim point of the surface has height zero. -/
theorem apply_two_of_mem_boundary {g : ℕ} {x : standardSurface g}
    (hx : x ∈ boundary 2 (standardSurface g)) : (x : Space) 2 = 0 := by
  rw [boundary_standardSurface] at hx
  rcases x.2.2.2.2 with ⟨h, -⟩ | ⟨i, hi⟩
  · exact h
  · have h0 := abs_zero_lt_one (i := i) (q := x)
      (lt_of_le_of_lt (abs_handleCoord_le_of_coreDistSq_le hi.le) (by norm_num))
    have h1 := (bounds_of_coreDistSq_le hi.le).2.2
    exact absurd hx (max_lt h0 (by linarith)).ne

theorem rimLift_injective (g : ℕ) {t : C(I, Icc (-1 : ℝ) 1)} (ht : Function.Injective t) :
    Function.Injective (rimLift g t) := by
  intro p q e
  have e' := fun l => congrArg (fun z : sideFaces => (z : Space) l) e
  refine Prod.ext (Subtype.ext (Subtype.ext (PiLp.ext fun l => ?_))) (ht (Subtype.ext ?_))
  · fin_cases l
    · simpa [rimLift] using e' 0
    · simpa [rimLift] using e' 1
    · exact (apply_two_of_mem_boundary p.1.2).trans (apply_two_of_mem_boundary q.1.2).symm
  · simpa [rimLift] using e' 2

namespace Cobordism

variable (M : Cobordism g f)

/-- The boundary of a cobordism contains the image of the parametrisation. -/
theorem param_mem_boundary (p : modelSurface g f) : M.param p ∈ boundary 3 M.carrier :=
  M.range_param.subset ⟨p, rfl⟩

/-- An end of a cobordism with the vertical faces as outer collar is a seam side. -/
theorem isSeamSide_of_collar {h : ℕ} {a : C(standardSurface h, modelSurface g f)}
    (ha : IsEmbedding a) {t : C(I, Icc (-1 : ℝ) 1)} (ht : Function.Injective t)
    (h0 : ∀ y : boundary 2 (standardSurface h), modelSide g f (rimLift h t (y, 0)) = a y)
    (hmeet : ∀ p x, modelSide g f (rimLift h t p) = a x → p.2 = 0) :
    IsSeamSide (M.param.comp a) where
  isTopologicalManifold_surface := isTopologicalManifold_standardSurface h
  compactSpace_surface := inferInstance
  isTopologicalManifold := M.isTopologicalManifold
  compactSpace := M.compactSpace
  isEmbedding := M.isEmbedding_param.comp ha
  range_subset := range_subset_iff.2 fun x => M.param_mem_boundary (a x)
  exists_outerCollar := by
    refine ⟨(M.param.comp (modelSide g f)).comp (rimLift h t), ?_, ?_, fun y => ?_, ?_⟩
    · have hs : Function.Injective (modelSide g f) := fun p q e =>
        Subtype.ext (congrArg (fun z : modelSurface g f => (z : Space)) e)
      exact M.isEmbedding_param.injective.comp (hs.comp (rimLift_injective h ht))
    · exact range_subset_iff.2 fun p => M.param_mem_boundary _
    · exact congrArg M.param (h0 y)
    · rintro p ⟨x, hx⟩
      exact hmeet p x (M.isEmbedding_param.injective hx).symm

/-- **The top surface is a seam side.** -/
theorem isSeamSide_top : IsSeamSide M.top := by
  let t : C(I, Icc (-1 : ℝ) 1) :=
    ⟨fun s => ⟨1 - (s : ℝ), by linarith [s.2.2], by linarith [s.2.1]⟩,
      (continuous_const.sub continuous_subtype_val).subtype_mk _⟩
  refine M.isSeamSide_of_collar (isEmbedding_modelTop g f) (t := t) ?_ ?_ ?_
  · intro a b e
    have : 1 - (a : ℝ) = 1 - (b : ℝ) := congrArg Subtype.val e
    exact Subtype.ext (by linarith)
  · intro y
    refine Subtype.ext (PiLp.ext fun l => ?_)
    fin_cases l <;> simp [modelSide, modelTop, rimLift, t, vertical, apply_two_of_mem_boundary y.2]
  · intro p x e
    have e2 := congrArg (fun z : modelSurface g f => (z : Space) 2) e
    simp [modelSide, modelTop, rimLift, t, vertical] at e2
    refine Subtype.ext (le_antisymm ?_ p.2.2.1)
    show (p.2 : ℝ) ≤ 0
    linarith [x.2.2.2.1]

/-- **The bottom surface is a seam side.** -/
theorem isSeamSide_bottom : IsSeamSide M.bottom := by
  let t : C(I, Icc (-1 : ℝ) 1) :=
    ⟨fun s => ⟨(s : ℝ) - 1, by linarith [s.2.1], by linarith [s.2.2]⟩,
      (continuous_subtype_val.sub continuous_const).subtype_mk _⟩
  refine M.isSeamSide_of_collar (isEmbedding_modelBottom g f) (t := t) ?_ ?_ ?_
  · intro a b e
    have : (a : ℝ) - 1 = (b : ℝ) - 1 := congrArg Subtype.val e
    exact Subtype.ext (by linarith)
  · intro y
    refine Subtype.ext (PiLp.ext fun l => ?_)
    fin_cases l <;>
      simp [modelSide, modelBottom, rimLift, t, vertical, apply_two_of_mem_boundary y.2]
  · intro p x e
    have e2 := congrArg (fun z : modelSurface g f => (z : Space) 2) e
    simp [modelSide, modelBottom, rimLift, t, vertical] at e2
    refine Subtype.ext (le_antisymm ?_ p.2.2.1)
    have hmax : max |(p.1.1 : Space) 0| |(p.1.1 : Space) 1| = 1 :=
      (boundary_standardSurface f).subset p.1.2
    have e0 := congrArg (fun z : modelSurface g f => (z : Space) 0) e
    have e1 := congrArg (fun z : modelSurface g f => (z : Space) 1) e
    simp [modelSide, modelBottom, rimLift, t, vertical] at e0 e1
    have hxb : x ∈ boundary 2 (standardSurface f) := by
      rw [boundary_standardSurface, mem_ofPred_eq, ← e0, ← e1, hmax]
    have := apply_two_of_mem_boundary hxb
    show (p.2 : ℝ) ≤ 0
    linarith

end Cobordism

end FiniteTypeFoundations

end
