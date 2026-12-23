import Canon.CobordismSingularities.Proofs.Excision.Product.ProductZone
import Canon.CobordismSingularities.Proofs.Excision.Product.SplitEquation

/-!
# Normal defects and equations follow symmetries

The normal defect of a family follows, near it, an isometry of the fibre space which keeps the
family.  Where a map follows such a change of the fibre space along a fibre, so do the values of
its projected equation and the projection onto the tangent space: this is the equation of a split
map for the split into one piece given by the isometry.

## Main results

* `CobordismSingularities.Product.IsSymmetry.eventually_comm`
* `CobordismSingularities.Product.eqMap_symmetry`, `eqProj_symmetry`
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Product

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near a family its normal defect follows a symmetry of the family. -/
theorem IsSymmetry.eventually_comm [FiniteDimensional ℝ E] {V T : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup T] [NormedSpace ℝ T] {n : ℕ}
    {β : E →L[ℝ] E →L[ℝ] ℝ} {τ : E →L[ℝ] T} {S W : Set (E × V)} {g : E × V → E}
    {L : E ≃L[ℝ] E} (hL : IsSymmetry β τ S L) (hβ : ∀ v, v ≠ 0 → 0 < β v v)
    (hS : IsFibrewiseSubmanifold n S) (h : IsNormalDefect β S g W) {p : E × V} (hp : p ∈ S) :
    ∀ᶠ q in 𝓝 p, (L q.1, q.2) ∈ W ∧ g (L q.1, q.2) = L (g q) := by
  have h' := h.comp_equiv L (β' := β) fun x y ↦ (hL.form x y).symm
  filter_upwards [h'.isOpen.eventually_mem (h'.subset ((hL.mem_iff p.1 p.2).2 hp)),
    h.eventuallyEq hβ hS h' hp (Eventually.of_forall fun q ↦ hL.mem_iff q.1 q.2)] with q hq he
  exact ⟨hq, L.symm_apply_eq.1 he⟩

variable {P : Type*} {f : E × P → E} {L : E ≃L[ℝ] E} {e : E} {p : P}

/-- An isometry splits the space into one piece. -/
theorem isSplitting_symm (hL : ‖(L : E →L[ℝ] E)‖ ≤ 1) (hL' : ‖(L.symm : E →L[ℝ] E)‖ ≤ 1) :
    IsSplitting (ι := Unit) (F := fun _ ↦ E) (fun _ ↦ (L.symm : E →L[ℝ] E))
      (fun _ ↦ (L : E →L[ℝ] E)) :=
  ⟨fun x ↦ by simp, fun _ y ↦ L.apply_symm_apply y,
    fun a b hab ↦ absurd (Subsingleton.elim a b) hab, fun _ ↦ hL', fun _ ↦ hL⟩

/-- Where a map follows `L` near a point, its piece through the point has the jet of the map at
the image. -/
theorem fibreJet_slicePiece_symm (hev : ∀ᶠ x in 𝓝 e, f (L x, p) = L (f (x, p))) :
    fibreJet (slicePiece (ι := Unit) (F := fun _ ↦ E) (fun _ ↦ (L.symm : E →L[ℝ] E))
      (fun _ ↦ (L : E →L[ℝ] E)) f (e, p) ()) (L e, p) = fibreJet f (L e, p) := by
  refine fibreJet_congr_slice (p := p) (p' := p) ?_
  have ht : Tendsto L.symm (𝓝 (L e)) (𝓝 e) := by
    simpa using L.symm.continuous.tendsto (L e)
  filter_upwards [ht.eventually hev] with y hy
  simpa [slicePiece] using hy.symm

variable [TopologicalSpace P] {O : Set (E →L[ℝ] E)} {Q : (E →L[ℝ] E) → E →L[ℝ] E}
  {U : Set (E × P)}

/-- The derivative at the image is the conjugate of the derivative. -/
theorem fibreDeriv_symmetry (hf : IsSmoothAlongFibres f U) (hz : (e, p) ∈ U)
    (hev : ∀ᶠ x in 𝓝 e, f (L x, p) = L (f (x, p))) :
    (L : E →L[ℝ] E).comp ((fibreDeriv f (e, p)).comp (L.symm : E →L[ℝ] E)) =
      fibreDeriv f (L e, p) :=
  (fibreDeriv_slicePiece (i := fun _ : Unit ↦ (L.symm : E →L[ℝ] E))
    (π := fun _ : Unit ↦ (L : E →L[ℝ] E)) (z := (e, p)) hf hz ()).symm.trans
      (congrArg (fun J ↦ J.2.1) (fibreJet_slicePiece_symm hev))

variable (hL : ‖(L : E →L[ℝ] E)‖ ≤ 1) (hL' : ‖(L.symm : E →L[ℝ] E)‖ ≤ 1)
  (hQ : IsSpectralRetraction O Q) (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
  (hz : (e, p) ∈ U) (heO : fibreDeriv f (e, p) ∈ O) (hLO : fibreDeriv f (L e, p) ∈ O)
  (hev : ∀ᶠ x in 𝓝 e, f (L x, p) = L (f (x, p)))
include hL hL' hQ hU hf hz heO hLO hev

/-- Where a map follows an isometry near a point, so does its projected equation there. -/
theorem eqMap_symmetry :
    eqMap Q (fibreJet f (L e, p)) = L (eqMap Q (fibreJet f (e, p))) := by
  have h := (isSplitting_symm hL hL').eqMap_of_slices (z := (e, p)) hQ (fun _ ↦ hQ) hU hf hz
    (fun _ ↦ Eventually.of_forall fun x ↦ by simp) heO fun _ ↦ by
      rw [fibreDeriv_symmetry hf hz hev]
      exact hLO
  simp only [Fintype.sum_unique, PUnit.default_eq_unit, ContinuousLinearEquiv.coe_coe] at h
  rw [fibreJet_slicePiece_symm hev] at h
  rw [h, L.apply_symm_apply]

/-- Where a map follows an isometry near a point, so does the projection onto the tangent space
there. -/
theorem eqProj_symmetry (hu : IsUnit (eqFrame Q (fibreJet f (e, p)))) (v : E) :
    eqProj Q (fibreJet f (L e, p)) (L v) = L (eqProj Q (fibreJet f (e, p)) v) := by
  have h := (isSplitting_symm hL hL').eqProj_of_slices (z := (e, p)) hQ (fun _ ↦ hQ) hU hf hz
    (fun _ ↦ Eventually.of_forall fun x ↦ by simp) heO (fun _ ↦ by
      rw [fibreDeriv_symmetry hf hz hev]
      exact hLO) hu
  rw [h, blockMap_apply]
  simp only [Fintype.sum_unique, PUnit.default_eq_unit, ContinuousLinearEquiv.coe_coe]
  rw [fibreJet_slicePiece_symm hev, L.apply_symm_apply]

end CobordismSingularities.Product
