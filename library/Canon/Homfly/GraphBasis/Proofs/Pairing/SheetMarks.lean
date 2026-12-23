/-
Marked points on the upper sheet of the standard handlebody.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Transport
import Canon.Homfly.GraphBasis.Proofs.Existence.Model

/-!
# Marked points on the upper sheet

Over the flat part of the profile the upper sheet of the surface of the standard handlebody is
parametrised by the plane, so a point of the flat part, a vector of the plane, a colour and a
sign give a marked point, and a row of distinct points a decorated surface.

## Main definitions

* `SkeinStructure.GraphBasis.Model.sheetMark`: the marked point over a point of the flat part.
* `SkeinStructure.GraphBasis.Model.markedSurface`: the surface with a row of marked points.

## Main results

* `SkeinStructure.GraphBasis.Model.contMDiffOn_sheetPoint`.
* `SkeinStructure.GraphBasis.Model.injective_mfderiv_sheetPoint`.
-/

open scoped Manifold ContDiff Topology
open Set Function DGGPR
open Canon.RegularFunction (incl)
open Canon.HandlebodyProfile (edge)

noncomputable section

universe u

namespace SkeinStructure.GraphBasis.Model

variable (G : ℕ)

/-- The upper sheet in space. -/
def sheet (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[q.1, q.2, √edge]

/-- The upper sheet is smooth. -/
theorem contDiff_sheet : ContDiff ℝ ∞ sheet := by
  unfold sheet
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- Over the flat part the point of the sheet depends smoothly on the place. -/
theorem contMDiffOn_sheetPoint :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (sheetPoint G) (flat G) := by
  intro q hq
  let U : TopologicalSpace.Opens (ℝ × ℝ) := ⟨flat G, isOpen_flat G⟩
  have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun x : U => sheetPoint G x :=
    Canon.RegularFunction.contMDiff_of_incl <| by
      refine (contDiff_sheet.contMDiff.comp contMDiff_subtype_val).congr fun x => ?_
      exact incl_sheetPoint G x.2
  exact ((contMDiffAt_subtype_iff (x := (⟨q, hq⟩ : U))).1 (h _)).contMDiffWithinAt

/-- Over the flat part it is differentiable. -/
theorem mdifferentiableAt_sheetPoint {q : ℝ × ℝ} (hq : q ∈ flat G) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (sheetPoint G) q :=
  ((contMDiffOn_sheetPoint G).contMDiffAt ((isOpen_flat G).mem_nhds hq)).mdifferentiableAt
    (by simp)

/-- Over the flat part its derivative is injective. -/
theorem injective_mfderiv_sheetPoint {q : ℝ × ℝ} (hq : q ∈ flat G) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (sheetPoint G) q) := by
  have h := mfderiv_comp q
    (Canon.RegularFunction.contMDiff_incl.mdifferentiableAt (x := sheetPoint G q) (by simp))
    (mdifferentiableAt_sheetPoint G hq)
  have e : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (incl ∘ sheetPoint G) q = fderiv ℝ sheet q := by
    rw [Filter.EventuallyEq.mfderiv_eq (f := sheet), mfderiv_eq_fderiv]
    filter_upwards [(isOpen_flat G).mem_nhds hq] with p hp
    exact incl_sheetPoint G hp
  have hs : HasFDerivAt (fun p : ℝ × ℝ => ((sheet p) 0, (sheet p) 1))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := by
    simpa [sheet, Function.id_def] using hasFDerivAt_id (𝕜 := ℝ) q
  intro v w hvw
  have hd : fderiv ℝ sheet q v = fderiv ℝ sheet q w := by
    rw [← e, h]
    exact congrArg (mfderiv (𝓡 2) (𝓡 3) incl (sheetPoint G q)) hvw
  have hd' := (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
    (EuclideanSpace.proj (1 : Fin 3))).hasFDerivAt.comp q
      ((contDiff_sheet.differentiable (by simp)) q).hasFDerivAt).unique hs
  have := congrArg (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
    (EuclideanSpace.proj (1 : Fin 3)))) hd
  exact ((DFunLike.congr_fun hd' v).symm.trans this).trans (DFunLike.congr_fun hd' w)

/-- The Lagrangian subspaces of the model surface. -/
abbrev Lagrangian : Type _ := {L // (surface G).IsLagrangianB L}

variable {C : Type u}

/-- The marked point of the upper sheet over a point of the flat part. -/
def sheetMark (a : {q : ℝ × ℝ // q ∈ flat G}) (v : {v : ℝ × ℝ // v ≠ 0}) (c : C × Bool) :
    MarkedPoint C (surface G) where
  pt := sheetPoint G a
  positive := c.2
  vec := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (sheetPoint G) a v.1
  vec_ne_zero h := v.2 (injective_mfderiv_sheetPoint G a.2 (h.trans (map_zero _).symm))
  colour := c.1

/-- Different places of the flat part give different points of the sheet. -/
theorem sheetPoint_injOn : InjOn (sheetPoint G) (flat G) := fun a ha b hb h => by
  have e := congrArg incl h
  rw [incl_sheetPoint G ha, incl_sheetPoint G hb] at e
  exact Prod.ext (by simpa using congrArg (fun p => p 0) e)
    (by simpa using congrArg (fun p => p 1) e)

/-- A decorated surface on the model surface with a row of marked points of the upper sheet. -/
def markedSurface (l : Lagrangian G) {n : ℕ} (place : Fin n → {q : ℝ × ℝ // q ∈ flat G})
    (hplace : Injective place) (v : {v : ℝ × ℝ // v ≠ 0}) (row : Fin n → C × Bool) :
    DecoratedSurface C where
  surface := surface G
  lagrangian := l.1
  isLagrangian := l.2
  marks := range fun i => sheetMark G (place i) v (row i)
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [hplace (Subtype.ext (sheetPoint_injOn G (place i).2 (place j).2 h))]

/-- Each mark of the row is a mark of the surface. -/
theorem mem_marks_markedSurface (l : Lagrangian G) {n : ℕ}
    (place : Fin n → {q : ℝ × ℝ // q ∈ flat G}) (hplace : Injective place)
    (v : {v : ℝ × ℝ // v ≠ 0}) (row : Fin n → C × Bool) (i : Fin n) :
    sheetMark G (place i) v (row i) ∈ (markedSurface G l place hplace v row).marks :=
  mem_range_self i

end SkeinStructure.GraphBasis.Model

end
