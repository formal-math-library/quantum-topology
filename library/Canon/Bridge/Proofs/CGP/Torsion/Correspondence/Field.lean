/-
Triangulations and vector fields read on a diffeomorphic copy.
-/
import Canon.EulerStructure.Canonical
import Canon.Bridge.Proofs.CGP.Torsion.ValueField
import Canon.Other.Proofs.Manifold.Torsion.StiefelField
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Triangulations and fields on a copy

A triangulation of class `C¹` and a vector field without zeros are carried to a diffeomorphic
copy in the lowest universe, where they are data of the other part of the library.  Where the field is the
singular field of the triangulation, its copy is the field of Stiefel of the copy.

## Main definitions

* `TriangulationB.copy T e`: the triangulation read on the copy.
* `TriangulationB.otherCopy T e hT`: the same as a smooth triangulation of the other part of the library.

## Main results

* `TriangulationB.stiefelField_otherCopy_eq`: the singular fields agree.
-/

noncomputable section

universe u

open Set Topology
open scoped Manifold ContDiff

variable {M : Type u} [TopologicalSpace M] {N : Type} [TopologicalSpace N]

/-- A triangulation read on a homeomorphic space: the same complex. -/
def TriangulationB.copy (T : TriangulationB M) (e : N ≃ₜ M) : TriangulationB N :=
  TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e.symm)

/-- A triangulation read on a homeomorphic space in the lowest universe, in the other part of the library. -/
def TriangulationB.otherTriangulation (T : TriangulationB M) (e : N ≃ₜ M) :
    Canon.Triangulation N where
  numVertices := T.numVertices
  complex := T.complex
  homeo := T.toHomeomorph.trans e.symm

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The differential of a diffeomorphism undoes that of its inverse. -/
theorem Diffeomorph.mfderiv_symm_mfderiv (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (p : N)
    (v : TangentSpace (𝓡 3) p) :
    mfderiv (𝓡 3) (𝓡 3) e.symm (e p) (mfderiv (𝓡 3) (𝓡 3) e p v) = v := by
  have h := mfderiv_comp p (e.symm.mdifferentiable (by simp) (e p)) (e.mdifferentiable (by simp) p)
  rw [show (e.symm : M → N) ∘ e = id from funext e.symm_apply_apply, mfderiv_id] at h
  exact (congrArg (fun f => f v) h).symm

namespace TriangulationB

variable [Nonempty N] {T : TriangulationB M}

/-- The extended map of the copy, with the coordinates of the triangulation. -/
def copyExtend (T : TriangulationB M) (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) :
    (Fin T.numVertices → ℝ) → N :=
  (T.otherTriangulation e.toHomeomorph).extend

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- On a closed simplex the extended map of the copy is the triangulation followed by the inverse
diffeomorphism. -/
theorem extend_otherTriangulation (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    {g : (Fin T.numVertices → ℝ) → M} {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces)
    (hg : ∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s →
        g y = T.toHomeomorph y) :
    ∀ x ∈ Canon.closedSimplex s, T.copyExtend e x = e.symm (g x) := fun x hx => by
  have h := (T.otherTriangulation e.toHomeomorph).extend_apply ⟨x, mem_biUnion hs hx⟩
  exact h.trans (congrArg e.symm (hg ⟨x, mem_biUnion hs hx⟩ hx).symm)

omit [IsManifold (𝓡 3) ∞ N] in
/-- The extended map of the copy is of class `C¹` on a closed simplex. -/
theorem contMDiffOn_copyExtend (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (hT : T.IsOfClass (𝓡 3) 1)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) 1 (T.copyExtend e) (Canon.closedSimplex s) := by
  obtain ⟨g, hg, hsm, -⟩ := hT.2 s hs
  exact ((e.symm.contMDiff.of_le (by simp)).comp_contMDiffOn hsm).congr
    (T.extend_otherTriangulation e hs hg)

omit [IsManifold (𝓡 3) ∞ N] in
/-- The chosen differential of the extended map of the copy, followed by that of the
diffeomorphism, is a differential of the map of the triangulation. -/
theorem hasMFDerivWithinAt_copyExtend (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (hT : T.IsOfClass (𝓡 3) 1)
    {g : (Fin T.numVertices → ℝ) → M} {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces)
    (hg : ∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s →
        g y = T.toHomeomorph y) {x : Fin T.numVertices → ℝ} (hx : x ∈ Canon.closedSimplex s) :
    HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) g
      (AbstractSimplicialComplex.closedFace s) x
      ((mfderiv (𝓡 3) (𝓡 3) e (T.copyExtend e x)).comp
        (mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) (T.copyExtend e)
          (Canon.closedSimplex s) x)) :=
  ((e.mdifferentiable (by simp) _).hasMFDerivAt.comp_hasMFDerivWithinAt x
    ((T.contMDiffOn_copyExtend e hT hs x hx).mdifferentiableWithinAt
      one_ne_zero).hasMFDerivWithinAt).congr_of_eventuallyEq
    (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy =>
      ((congrArg e (T.extend_otherTriangulation e hs hg y hy)).trans (e.apply_symm_apply _)).symm)
    ((congrArg e (T.extend_otherTriangulation e hs hg x hx)).trans (e.apply_symm_apply _)).symm

omit [IsManifold (𝓡 3) ∞ N] in
/-- The differential of the extended map of the copy is injective along a simplex. -/
theorem injective_mfderivWithin_copyExtend (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (hT : T.IsOfClass (𝓡 3) 1) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces)
    {x : Fin T.numVertices → ℝ} (hx : x ∈ Canon.closedSimplex s) {w : Fin T.numVertices → ℝ}
    (hw : ∑ v, w v = 0) (hw' : ∀ v ∉ s, w v = 0)
    (h0 : mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) (T.copyExtend e)
      (Canon.closedSimplex s) x w = 0) : w = 0 := by
  obtain ⟨g, hg, hsm, hinj⟩ := hT.2 s hs
  exact hinj x hx _ (T.hasMFDerivWithinAt_copyExtend e hT hs hg hx) w hw' hw
    ((congrArg (mfderiv (𝓡 3) (𝓡 3) e (T.copyExtend e x)) h0).trans (map_zero _))

/-- A triangulation of class `C¹` read on a copy, as a smooth triangulation of the other
part of the library. -/
def otherCopy (T : TriangulationB M) (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (hT : T.IsOfClass (𝓡 3) 1) :
    Canon.SmoothTriangulation 3 N where
  toTriangulation := T.otherTriangulation e.toHomeomorph
  contMDiffOn := fun {_} _ hs => T.contMDiffOn_copyExtend e hT hs
  injective_mfderivWithin := fun {_} _ hs _ hx _ hw hw' h0 =>
    T.injective_mfderivWithin_copyExtend e hT hs hx hw hw' h0

/-- Where a field is the singular field of a triangulation, its copy is the singular field of
the copy. -/
theorem stiefelField_otherCopy_eq (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (hT : T.IsOfClass (𝓡 3) 1)
    {u : ∀ x : M, TangentSpace (𝓡 3) x} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    {A : Set M} (h : T.IsCanonicalFieldOn (𝓡 3) u A) {p : N} (hp : e p ∈ A) :
    (T.otherCopy e hT).stiefelField p = SmoothEulerStructure.pullField e u hu p := by
  classical
  obtain ⟨y, hy⟩ := T.toHomeomorph.surjective (e p)
  have hhom : (T.toHomeomorph.symm (e p) : Fin T.numVertices → ℝ) = y := by
    rw [← hy, T.toHomeomorph.symm_apply_apply]
  obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 y.2
  let s : Finset (Fin T.numVertices) :=
    Finset.univ.filter fun v => (y : Fin T.numVertices → ℝ) v ≠ 0
  have hys : (y : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s :=
    ⟨hyt.1, fun v hv => by simpa [s] using hv⟩
  have hst : s ⊆ t := fun v hv => by
    by_contra hvt
    exact (Finset.mem_filter.1 hv).2 (hyt.2 v hvt)
  have hsne : s.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    exact zero_ne_one ((Finset.sum_eq_zero fun w _ =>
      hys.2 w (by rw [h0]; exact Finset.notMem_empty w)).symm.trans hys.1.2)
  have hs : s ∈ T.faces := T.down_closed t ht s hst hsne
  obtain ⟨g, hg, hsm, -⟩ := hT.2 s hs
  have hue := h s hs g hg y hys (hy.symm ▸ hp) _
    (T.hasMFDerivWithinAt_copyExtend e hT hs hg hys)
  have hpe : T.copyExtend e (y : Fin T.numVertices → ℝ) = p := by
    rw [T.extend_otherTriangulation e hs hg _ hys, hg y hys, hy, e.symm_apply_apply]
  let L : (Fin T.numVertices → ℝ) → EuclideanSpace ℝ (Fin 3) := fun x =>
    mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) (T.copyExtend e)
      (Canon.closedSimplex (Finset.univ.filter fun v => x v ≠ 0)) x (Canon.simplexField x)
  show L (T.toHomeomorph.symm (e p) : Fin T.numVertices → ℝ) =
    mfderiv (𝓡 3) (𝓡 3) e.symm (e p) (u (e p))
  have hTy : T.toHomeomorph y = e (T.copyExtend e y) := by rw [hpe, hy]
  rw [hhom, ← hy, hue, hTy]
  exact (Diffeomorph.mfderiv_symm_mfderiv e _ _).symm

end TriangulationB
