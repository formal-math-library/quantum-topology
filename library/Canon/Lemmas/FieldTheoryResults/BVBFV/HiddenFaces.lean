/-
Hidden faces by collapsing graphs.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.Vanishing
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace

/-!
# Hidden faces by collapsing graphs

If the faces where graphs of more than two vertices collapse in the bulk contribute zero, so do all
hidden faces, since those of two vertices cancel in a unimodular theory.  In BF theory each graph of
more than two vertices contributes zero, in split Chern–Simons theory for propagators symmetric up
to smooth forms.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.hiddenFacesVanish_of_bulkFace`: all hidden faces.
* `FieldTheoryResults.BVBFV.ResidualSpace.bulkFace_bf`: the faces of BF theory.
* `FieldTheoryResults.BVBFV.ResidualSpace.bulkFace_splitChernSimons`: those of split Chern–Simons theory.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type} [Fintype ι]

namespace ResidualSpace

/-- **All hidden faces contribute zero** in a unimodular theory if those of more than two vertices
do. -/
theorem hiddenFacesVanish_of_bulkFace [DecidableEq ι] (hn : 1 ≤ n)
    {V : BFLikeTheory n P.M (1 : ι → ℤ)} (hV : V.IsUnimodular)
    (h : ∀ (j : ℕ) (E : Fin (j + 3) → Fin (j + 3) → ℕ) (w : List (ι ⊕ ι))
      (place : Fin w.length → Fin (j + 3)) (x : P.M) (q : ℕ)
      (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))), W.bulkFace V (j := j + 1) E w place x v = 0) :
    HiddenFacesVanish V.toInteraction W.gaugeData
  | 0 => fun w _ hx _ v => hiddenFaceTotal_zero_eq_zero (G := W.gaugeData) hn rfl
      W.smooth_propagator
      (fun _ => ⟨V.satisfiesCME_toInteraction, V.isUnimodular_toInteraction.2 hV⟩) hx w v
  | j + 1 => fun w x hx q v => hiddenFaceTotal_succ_eq_zero_of_graphs j w x v
      ((W.hiddenFacesVanishBeyondTwo_iff_bulkFace V).2 h j w x hx q v)

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **In BF theory the faces of more than two vertices contribute zero.** -/
theorem bulkFace_bf (b : Module.Basis ι ℝ 𝔤) {j : ℕ} (E : Fin (j + 3) → Fin (j + 3) → ℕ)
    (w : List (ι ⊕ ι)) (place : Fin w.length → Fin (j + 3)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    W.bulkFace (BFLikeTheory.bf n P.M b) (j := j + 1) E w place x v = 0 := by
  classical
  refine (W.hiddenFacesVanishBeyondTwo_iff_bulkFace _).1
    (hiddenFacesVanishBeyondTwo_of_integral fun j x hx τ Q hQ q v => ?_) j E w place x q v
  obtain ⟨α, hα, hlim⟩ := exists_interiorEdgeLimit P W.smooth_propagator hx
  have h := fun (ε : ℝ) (hε : ε ≠ 0) => integral_interiorFaceValue_eq_zero hα
    (Nat.le_add_left 1 j) hε (collapseEdges_loopless hQ) (collapseEdges_nodup_snd hQ) v
  refine (hiddenFaceIntegral_bf (hlim (j + 1)) hQ v).trans ?_
  rw [h 1 one_ne_zero, h (-1) (neg_ne_zero.2 one_ne_zero), sub_zero, mul_zero]

/-- **In split Chern–Simons theory the faces of more than two vertices contribute zero** for
propagators that are symmetric up to smooth forms. -/
theorem bulkFace_splitChernSimons [DecidableEq ι] {P : PolarisedManifold 2} (W : ResidualSpace P)
    (hW : IsSymmetricUpToSmooth W.propagator) (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (hB : B.lieInvariant 𝔤)
    (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0) {j : ℕ}
    (E : Fin (j + 3) → Fin (j + 3) → ℕ) (w : List (ι ⊕ ι)) (place : Fin w.length → Fin (j + 3))
    (x : P.M) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (2 + 1))) :
    W.bulkFace (BFLikeTheory.splitChernSimons P.M B e hB he) (j := j + 1) E w place x v = 0 := by
  refine (W.hiddenFacesVanishBeyondTwo_iff_bulkFace _).1
    (hiddenFacesVanishBeyondTwo_of_integral fun j x hx τ Q hQ q v => ?_) j E w place x q v
  exact hiddenFaceIntegral_eq_zero_of_symmetric even_two two_ne_zero rfl W.smooth_propagator hW
    (fun _ _ => rfl) (Nat.le_add_left 1 j) hQ hx v

end ResidualSpace

end FieldTheoryResults.BVBFV

end
