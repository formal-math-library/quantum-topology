import Canon.Bridge.Proofs.Knot.BridgeNumber
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.LMO.SurgeryExistence
import Canon.Bridge.Proofs.Surgery.CorrespondingMatrix
import Canon.Lemmas.Inertia.QuadraticForm
import Canon.Lemmas.Inertia.Reindex
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaValue
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique

/-!
# Surgery on integer framed links of space and surgery presentations

An integer framed link `Knot.IntFramedLink` of `ℝ³` corresponds to a framed link
`Canon.SpatialFramedLink` when, for a numbering of the components, the link of period `2π` is the
link of period one read by `t ↦ t / 2π` and the integers are the framing numbers.  Corresponding
framed links have the same indices of inertia of the linking matrix.  A result of
`Kirby.IsSurgery` on the one is orientation-preservingly homeomorphic to a manifold that the other
presents, and every presented manifold is a result of `Kirby.IsSurgery` on a Morse link.

## Main results

* `Knot.IntFramedLink.posInertia_eq_sigmaPos`, `Knot.IntFramedLink.negInertia_eq_sigmaNeg`.
* `Kirby.exists_isMorse_isSurgery_of_isSurgeryPresentation`: a presented manifold is a result of
  surgery on a Morse link.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Canon.IntegralForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of the real form of a symmetric integer matrix in the standard basis is the matrix
with real entries. -/
theorem toMatrix_realForm {A : Matrix n n ℤ} (hA : A.IsSymm) :
    (realForm A).toMatrix (Pi.basisFun ℝ n) = A.map (Int.cast : ℤ → ℝ) := by
  have hs : (A.map (Int.cast : ℤ → ℝ)).IsSymm := hA.map _
  simp only [realForm, Matrix.toQuadraticForm', QuadraticForm.toMatrix]
  ext i j
  simp [LinearMap.toMatrix₂_apply, QuadraticMap.associated_apply, Matrix.toLinearMap₂'_apply',
    Matrix.mulVec_add]
  rw [hA.apply i j]
  ring

/-- The positive eigenvalues of a symmetric integer matrix are counted by the positive index of
its real form. -/
theorem posInertia_map_intCast {A : Matrix n n ℤ} (hA : A.IsSymm) :
    (A.map (Int.cast : ℤ → ℝ)).posInertia = sigPos (realForm A) := by
  rw [← toMatrix_realForm hA, QuadraticForm.posInertia_toMatrix]

/-- The negative eigenvalues of a symmetric integer matrix are counted by the negative index of
its real form. -/
theorem negInertia_map_intCast {A : Matrix n n ℤ} (hA : A.IsSymm) :
    (A.map (Int.cast : ℤ → ℝ)).negInertia = sigNeg (realForm A) := by
  rw [← toMatrix_realForm hA, QuadraticForm.negInertia_toMatrix]

end Canon.IntegralForm

namespace Knot.IntFramedLink

variable {k : ℕ}

variable {L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {F : Canon.SpatialFramedLink}
  {e : Fin k ≃ Fin F.numComponents}

/-- Corresponding framed links have linking matrices with the same positive index of inertia. -/
theorem posInertia_eq_sigmaPos (hl : L.toLink = Link.ofPeriodOne F.toLink e)
    (hf : ∀ i, L.framing i = F.framingNumber (e i)) :
    ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia =
      F.sigmaPos :=
  (Matrix.posInertia_map_intCast_eq_of_equiv e _ _ fun a b => by
      rw [linkingMatrix_eq_submatrix hl hf]; rfl).trans
    (Canon.IntegralForm.posInertia_map_intCast F.isSymm_linkingMatrix)

/-- Corresponding framed links have linking matrices with the same negative index of inertia. -/
theorem negInertia_eq_sigmaNeg (hl : L.toLink = Link.ofPeriodOne F.toLink e)
    (hf : ∀ i, L.framing i = F.framingNumber (e i)) :
    ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia =
      F.sigmaNeg :=
  (Matrix.negInertia_map_intCast_eq_of_equiv e _ _ fun a b => by
      rw [linkingMatrix_eq_submatrix hl hf]; rfl).trans
    (Canon.IntegralForm.negInertia_map_intCast F.isSymm_linkingMatrix)

end Knot.IntFramedLink

namespace Kirby

variable {k : ℕ} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {F : Canon.SpatialFramedLink}
  {e : Fin k ≃ Fin F.numComponents}

/-- A manifold presented by a framed link is a result of surgery on a Morse link of space, one
that corresponds to an isotopic framed link presenting the same manifold. -/
theorem exists_isMorse_isSurgery_of_isSurgeryPresentation {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {o : Canon.ManifoldOrientation (𝓡 3) M} {A : Canon.SpatialFramedLink}
    (h : A.IsSurgeryPresentation o) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
        (G : Canon.SpatialFramedLink)
      (e : Fin n ≃ Fin G.numComponents),
      G.IsIsotopic A ∧ G.IsSurgeryPresentation o ∧ G.toLink.IsMorse ∧ L.toLink.IsMorse ∧
        L.toLink = Knot.Link.ofPeriodOne G.toLink e ∧
        (∀ i, L.framing i = G.framingNumber (e i)) ∧
        IsSurgery L.toSphere M (Manifold.Orientation.ofOther o) := by
  obtain ⟨G, hGA, hM⟩ := A.exists_isIsotopic_isMorse
  let L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G.numComponents :=
    ⟨Knot.Link.ofPeriodOne G.toLink (Equiv.refl _), G.framingNumber⟩
  have hG : G.IsSurgeryPresentation o := h.of_isIsotopicUnoriented hGA.isIsotopicUnoriented
  obtain ⟨N, hN, hS⟩ := exists_isSurgeryPresentation_and_isSurgery
    (L := L) (F := G) (e := Equiv.refl _) rfl fun _ => rfl
  obtain ⟨f, hf⟩ := hN.exists_diffeomorph hG
  refine ⟨_, L, G, Equiv.refl _, hGA, hG, hM, ?_, rfl, fun _ => rfl,
    hS.of_diffeomorphic ⟨f, ((Manifold.Orientation.preserves_ofOther_iff _ _ f).2 hf)⟩⟩
  rw [← Knot.Link.isMorse_toPeriodOne_iff]
  exact (Knot.Link.toPeriodOne_ofPeriodOne G.toLink).symm ▸ hM

end Kirby

end
