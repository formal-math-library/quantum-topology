/-
Frames of a product made of a fixed frame of the first factor and a frame of the second.
-/
import Canon.Manifold.FrameBundle
import Canon.Lemmas.Manifold.Orientation.Prod
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Frames along a slice of a product

A positive frame `b` at a point `r` of an oriented manifold `R` and a positive frame of `P` at `y`
make a positive frame of `R × P` at `(r, y)`: the vectors of `b` first.  This is a continuous map
of the frames of `P` to those of the product.

## Main definitions

* `Manifold.OrientedFrameBundle.slice`: the map.

## Main results

* `Manifold.OrientedFrameBundle.slice_inl`, `slice_inr`: its vectors.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold.OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I 1 R]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]
  {oR : Orientation I R} {oP : Orientation J P}

/-- The frame of a product with the vectors of a fixed frame `b` at `r` first. -/
def slice (oP : Orientation J P) (r : R) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I r))
    (hb : b.orientation = oR.toFun r) :
    C(OrientedFrameBundle oP, OrientedFrameBundle (oR.prod oP)) where
  toFun p := ⟨((r, p.1.1), fun k => (equivTangentBundleProd I R J P).symm
      (Sum.elim (fun i => ((⟨r, b i⟩ : TangentBundle I R), (⟨p.1.1, 0⟩ : TangentBundle J P)))
        (fun i => (⟨r, 0⟩, p.1.2 i)) ((_root_.Orientation.finSumFinrankEquiv ℝ E F).symm k))), by
    obtain ⟨c, hc, hv⟩ := p.2
    let bE : Basis (Fin (finrank ℝ E)) ℝ E := b
    let cF : Basis (Fin (finrank ℝ F)) ℝ F := c
    refine ⟨(bE.prod cF).reindex (_root_.Orientation.finSumFinrankEquiv ℝ E F), ?_, fun k => ?_⟩
    · refine (_root_.Orientation.prod_basis_orientation bE cF).symm.trans ?_
      rw [Manifold.Orientation.prod_toFun]
      exact congrArg₂ _ hb hc
    · obtain ⟨l, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ E F).surjective k
      simp only [Equiv.symm_apply_apply]
      cases l with
      | inl i =>
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        refine Eq.trans ?_ ((Basis.reindex_apply _ _ _).trans
          (congrArg (bE.prod cF) (Equiv.symm_apply_apply _ _))).symm
        exact Prod.ext (Basis.prod_apply_inl_fst bE cF i).symm
          (Basis.prod_apply_inl_snd bE cF i).symm
      | inr i =>
        simp only [Sum.elim_inr]
        rw [hv i]
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        refine Eq.trans ?_ ((Basis.reindex_apply _ _ _).trans
          (congrArg (bE.prod cF) (Equiv.symm_apply_apply _ _))).symm
        exact Prod.ext (Basis.prod_apply_inr_fst bE cF i).symm
          (Basis.prod_apply_inr_snd bE cF i).symm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hπ : Continuous fun p : OrientedFrameBundle oP => p.1.1 :=
      continuous_fst.comp continuous_subtype_val
    refine (continuous_const.prodMk hπ).prodMk (continuous_pi fun k => ?_)
    refine (contMDiff_equivTangentBundleProd_symm (I := I) (M := R) (I' := J) (M' := P)
      (n := 0)).continuous.comp ?_
    cases (_root_.Orientation.finSumFinrankEquiv ℝ E F).symm k with
    | inl i =>
      exact continuous_const.prodMk ((Bundle.contMDiff_zeroSection ℝ
        (TangentSpace J : P → Type _) (IB := J) (n := 0)).continuous.comp hπ)
    | inr i =>
      exact continuous_const.prodMk ((continuous_apply i).comp
        (continuous_snd.comp continuous_subtype_val))

variable (r : R) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I r))
  (hb : b.orientation = oR.toFun r) (p : OrientedFrameBundle oP)

@[simp]
theorem proj_slice : proj (slice oP r b hb p) = (r, proj p) :=
  rfl

/-- The first vectors of a slice frame are the fixed ones. -/
theorem slice_inl (i : Fin (finrank ℝ E)) :
    (slice oP r b hb p).1.2 (_root_.Orientation.finSumFinrankEquiv ℝ E F (Sum.inl i)) =
      ⟨(r, proj p), (b i, (0 : F))⟩ := by
  show (equivTangentBundleProd I R J P).symm _ = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The last vectors of a slice frame are those of the frame. -/
theorem slice_inr (i : Fin (finrank ℝ F)) :
    (slice oP r b hb p).1.2 (_root_.Orientation.finSumFinrankEquiv ℝ E F (Sum.inr i)) =
      ⟨(r, proj p), ((0 : E), vec p i)⟩ := by
  obtain ⟨c, hc, hv⟩ := p.2
  show (equivTangentBundleProd I R J P).symm _ = _
  simp only [Equiv.symm_apply_apply, Sum.elim_inr, vec]
  rw [hv i]
  rfl

end Manifold.OrientedFrameBundle

end
