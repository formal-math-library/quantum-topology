/-
Triangulations of labelled stratified bordisms.
-/
import Canon.DefectTQFT.Bord.Bordism
import Canon.Lemmas.DefectTQFT.Bord.Relabel
import Canon.Lemmas.DefectTQFT.SmoothSphere.Labelled
import Canon.Lemmas.OrientedStratified.Labelled.Basic

/-!
# Triangulations of labelled stratified bordisms

A bordism of labelled complexes triangulates a bordism of labelled manifolds with smooth strata when
a homeomorphism of the realisation keeps labels and orientations and is the given one on both ends.

## Main definition

* `DefectTQFT.Prebordism.IsTriangulation`
-/

noncomputable section

universe u v

namespace DefectTQFT

open OrientedStratified StratifiedComplex

/-- The marking by the identity keeps the coordinates. -/
theorem StratifiedComplex.markPoint_id_space {n c : ℕ} {L : Fin (n + 1) → Type v}
    {K : StratifiedComplex L c} (x : K.Space) : markPoint id K.vertexFinset x.1 = x.1 := by
  rw [markPoint_id]
  funext v
  split_ifs with h
  exacts [rfl, (x.2.2.1 v h).symm]

variable {n m : ℕ} {D : DefectData.{v} n} {M N : DefectObj D}
  {X Y : LabelledClosed.{u} (Σ i, D.Label i) m}

/-- The homeomorphism `h` of the realisation of `W` triangulates the labelled bordism `B` together
with the triangulations `a` and `b` of its ends. -/
structure Prebordism.IsTriangulation (W : Prebordism M N) (B : LabelledBord X Y)
    (a : M.complex.Space ≃ₜ X.carrier) (b : N.complex.Space ≃ₜ Y.carrier)
    (h : W.complex.Space ≃ₜ B.carrier) : Prop
    extends IsLabelledTriangulation W.complex B.strat B.label h where
  symm_in : ∀ x, (h.symm (B.inCollar.toFun (a x, halfLineZero))).1 =
    markPoint W.inMap M.complex.vertexFinset x.1
  symm_out : ∀ x, (h.symm (B.outCollar.toFun (b x, halfLineZero))).1 =
    markPoint W.outMap N.complex.vertexFinset x.1

end DefectTQFT
