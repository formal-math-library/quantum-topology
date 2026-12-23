/-
Surfaces by genus and number of punctures in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Surface.ClosedHomology
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.StandardSurface
import Canon.Lemmas.Surface.TorusType
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Surface.Basic
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.FiniteType
import Canon.Other.Proofs.Manifold.Surface.FiniteType
import Canon.Bridge.Proofs.Surface.OfType.Core

/-!
# Surfaces by genus and number of punctures in the two parts of the library

`Surface.IsOfType F g 0 p` says that `F` is the standard closed surface of genus `g` in `ℝ³` with
`p` points removed.  `Canon.IsPuncturedClosedSurface g p F` says the same with any closed surface
of genus `g`, read through the first homology, and `Canon.IsFiniteTypeSurface` forgets the two
numbers.

## Main results

* `Surface.isSurfaceOfType_standard`: the standard surface has type `(g, 0)` in the other part of the library.
* `Surface.IsOfType.isPuncturedClosedSurface`, `Surface.IsOfType.isFiniteTypeSurface`: a surface
  of type `(g, 0, p)` is a punctured closed surface, and a surface of finite type, there.
* `Surface.IsOfType.isSurfaceOfType`: the closed case.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {F : Type*} [TopologicalSpace F] {g p : ℕ}

/-- A surface of type `(g, 0, p)` is a closed surface of genus `g` with `p` punctures in the other
part of the library. -/
theorem IsOfType.isPuncturedClosedSurface (h : IsOfType F g 0 p) :
    Canon.IsPuncturedClosedSurface g p F := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  exact ⟨standard g, inferInstance, isSurfaceOfType_standard g, P, hP,
    ⟨e.trans (Homeomorph.setCongr (by simp))⟩⟩

/-- A surface of type `(g, 0, p)`, charted over any model with corners, is a surface of finite
type in the other part of the library. -/
theorem IsOfType.isFiniteTypeSurface {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H F] (h : IsOfType F g 0 p) : Canon.IsFiniteTypeSurface I F := by
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := id h
  exact ⟨h.finrank_eq_two I, standard g, inferInstance, inferInstance,
    isCompact_iff_compactSpace.1 (isCompact_standard g), inferInstance,
    (isSurfaceOfType_standard g).connectedSpace, (isSurfaceOfType_standard g).orientable, P,
    ⟨e.trans (Homeomorph.setCongr (by simp))⟩⟩

/-- A surface of type `(g, 0, 0)` is a surface of type `(g, 0)` in the other part of the library. -/
theorem IsOfType.isSurfaceOfType {S : Type*} [TopologicalSpace S] (h : IsOfType S g 0 0) :
    Canon.IsSurfaceOfType g 0 S := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  obtain rfl := Finset.card_eq_zero.1 hP
  exact (isSurfaceOfType_standard g).of_homeomorph
    (e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))).symm

end Surface
