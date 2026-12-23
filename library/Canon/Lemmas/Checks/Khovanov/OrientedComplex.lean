/-
The Khovanov complex of an oriented diagram by graded tensor powers.
-/
import Canon.Khovanov.KhovanovComplex
import Canon.Khovanov.KhovanovHomology
import Canon.Khovanov.QuantumGrading
import Canon.Lemmas.Checks.Khovanov.BarNatan
import Canon.Lemmas.Khovanov.DeformedFirstPage

/-!
# The Khovanov complex of an oriented diagram by tensor powers

The library has several versions of the Khovanov complex of an oriented link diagram, all of them
with functions on smoothings with labelled circles.  All are the complex `C(D)` of the graded tensor
powers of `V = R[ε]`, with the product and the coproduct of `V` on the edges of the cube.

## Main results

* `Checks.TensorCube.nonempty_khovanovComplex_iso`: the complex.
* `Checks.TensorCube.nonempty_khovanovHomology_equiv`: its homology.
* `Checks.TensorCube.map_markEquiv_quantumGrading`: the quantum grading.
-/

open Diagram KhovanovB DirectSum TensorProduct
open scoped DualNumber

noncomputable section

namespace ModuleComplex

universe u v

variable {R : Type u} {M M' : Type v} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {d : M →ₗ[R] M} {d' : M' →ₗ[R] M'} {P : ℤ → Submodule R M} {P' : ℤ → Submodule R M'}

/-- An isomorphism of modules with endomorphisms and pieces gives an isomorphism of complexes. -/
theorem nonempty_ofPieces_iso {hP : ∀ i, ∀ x ∈ P i, d x ∈ P (i + 1)}
    {hd : ∀ i, ∀ x ∈ P i, d (d x) = 0} {hP' : ∀ i, ∀ x ∈ P' i, d' x ∈ P' (i + 1)}
    {hd' : ∀ i, ∀ x ∈ P' i, d' (d' x) = 0} (e : M ≃ₗ[R] M') (he : ∀ x, e (d x) = d' (e x))
    (h : ∀ i, (P i).map e.toLinearMap = P' i) :
    Nonempty (ofPieces d P hP hd ≅ ofPieces d' P' hP' hd') := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents
    (fun i => (e.ofSubmodules (P i) (P' i) (h i)).toModuleIso) fun i k hik => ?_⟩
  ext x
  refine Subtype.ext ?_
  refine (ofPieces_d_apply d' P' hP' hd' hik _).trans ?_
  exact (he x.1).symm.trans (congrArg e (ofPieces_d_apply d P hP hd hik x).symm)

end ModuleComplex

namespace Checks.TensorCube

universe u

/-- **The Khovanov complex** is the complex `C(D)` of tensor powers. -/
theorem nonempty_khovanovComplex_iso (D : PD) (o : D.Orientation) (j : ℤ) :
    Nonempty (khovanovComplex D o j ≅ orientedComplex ℤ D o j) :=
  ModuleComplex.nonempty_ofPieces_iso (markEquiv ℤ D) (markEquiv_differential ℤ D) fun i =>
    (map_markEquiv_bracketPiece ℤ D _ _).trans (congrArg (bracketPart ℤ D _) (by ring))

/-- **The Khovanov homology** is the homology of the complex `C(D)` of tensor powers. -/
theorem nonempty_khovanovHomology_equiv (D : PD) (o : D.Orientation) (r m : ℤ) :
    Nonempty (khovanovHomology D o r m ≃ₗ[ℤ] (orientedComplex ℤ D o m).homology r) := by
  have key {a b c : ℤ} (h : b = c) :
      Nonempty (bracketHomology ℤ D a b ≃ₗ[ℤ] bracketHomology ℤ D a c) := h ▸ ⟨.refl ..⟩
  obtain ⟨e⟩ := key (a := r + (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card)
    (sub_add m _ _).symm
  exact ⟨e.trans (homologyEquiv ℤ D o r m).symm⟩

/-- **The quantum grading** is the grading of the tensor powers in `C(D)`. -/
theorem map_markEquiv_quantumGrading (R : Type u) [CommRing R] (D : PD) (o : D.Orientation)
    (j : ℤ) :
    (quantumGrading R D o j).map (markEquiv R D).toLinearMap = ⨆ i, bracketPart R D i
      (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) := by
  have hq (x : EnhancedState D) : x.quantumDegree o = j ↔ x.qDegree =
      j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card := by
    have h : x.quantumDegree o = x.qDegree +
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card := by
      simp only [EnhancedState.quantumDegree, EnhancedState.pDegree, EnhancedState.qDegree,
        EnhancedState.homologicalDegree, EnhancedState.height]
      ring
    omega
  simp_rw [← map_markEquiv_bracketPiece, ← Submodule.map_iSup]
  congr 1
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun i f hf => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.mem_iSup_of_mem x.height fun y hy => ?_
    rw [Pi.basisFun_apply, Pi.single_apply] at hy
    obtain rfl : y = x := by_contra fun h => hy (if_neg h)
    exact ⟨rfl, (hq y).1 hx⟩
  · exact (mem_quantumGrading_iff_forall o).2 fun x hx => (hq x).2 (hf x hx).2

end Checks.TensorCube

end
