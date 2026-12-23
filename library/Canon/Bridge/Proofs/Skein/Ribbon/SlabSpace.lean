import Canon.Bridge.Proofs.Skein.Ribbon.ShownPicture
import Canon.Bridge.Proofs.Skein.Ribbon.SpaceFrame
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ChartOrientation
import Canon.Skein.Module.RibbonCoefficients

/-!
# The cube as a slab of the space of drawings

The affine map of the cube onto a slab is orientation preserving, so it carries a positive
embedding of space to an orientation preserving chart of space and to an oriented coordinate cube.

## Main definitions and results

* `RibbonSkein.OtherBridge.slabLinear`, `RibbonSkein.OtherBridge.slabInv`: the linear part and
  the inverse of the map.
* `RibbonSkein.OtherBridge.slabSpace`: the chart of space given by a positive embedding.
* `RibbonSkein.OtherBridge.det_slabLinear`: the determinant of three vectors moved to the slab.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon.Skein (IsPositiveEmbedding columnBox)
open RibbonGraphB (det3)


variable {a b : ℝ}

variable (a b) in
/-- The linear part of the map of the cube onto the slab. -/
def slabLinear : (ℝ × ℝ × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)) where
  toFun v := !₂[2 * v.2.1, (b - a) * v.2.2, 2 * v.1]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

@[simp]
theorem slabLinear_apply (v : ℝ × ℝ × ℝ) :
    slabLinear a b v = !₂[2 * v.2.1, (b - a) * v.2.2, 2 * v.1] :=
  rfl

theorem slabChart_eq (p : ℝ × ℝ × ℝ) :
    slabChart a b p = slabLinear a b p + !₂[-1, a, -1] := by
  ext i
  fin_cases i <;> simp [slabChart] <;> ring

theorem contDiff_slabChart : ContDiff ℝ ∞ (slabChart a b) := by
  rw [funext slabChart_eq]
  exact (slabLinear a b).toContinuousLinearMap.contDiff.add contDiff_const

theorem hasFDerivAt_slabChart (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (slabChart a b) (slabLinear a b).toContinuousLinearMap p := by
  rw [funext slabChart_eq]
  exact (slabLinear a b).toContinuousLinearMap.hasFDerivAt.add_const _

theorem fderiv_slabChart (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (slabChart a b) p v = slabLinear a b v := by
  rw [(hasFDerivAt_slabChart p).fderiv]
  rfl

/-- The determinant of three vectors moved to the slab. -/
theorem det_slabLinear (u v w : ℝ × ℝ × ℝ) :
    Matrix.det (Matrix.of ![(slabLinear a b u).ofLp, (slabLinear a b v).ofLp,
      (slabLinear a b w).ofLp]) = 4 * (b - a) * det3 u v w := by
  simp [Matrix.det_fin_three, det3]
  ring

/-- The inverse of the map of the cube onto the slab. -/
def slabInv (a b : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  ((z 2 + 1) / 2, (z 0 + 1) / 2, (z 1 - a) / (b - a))

theorem slabInv_slabChart (h : a ≠ b) (p : ℝ × ℝ × ℝ) : slabInv a b (slabChart a b p) = p := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  ext <;> simp [slabInv, slabChart]
  field_simp

theorem slabChart_slabInv (h : a ≠ b) (z : EuclideanSpace ℝ (Fin 3)) : slabChart a b
    (slabInv a b z) = z := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  ext i
  fin_cases i <;> simp [slabInv, slabChart] <;> field_simp <;> ring

/-- The height of a point of a slab. -/
theorem slabChart_height (p : ℝ × ℝ × ℝ) : slabChart a b p 1 = a + p.2.2 * (b - a) := rfl

theorem slabChart_injective (h : a < b) : Injective (slabChart a b) := fun p q e => by
  rw [← slabInv_slabChart h.ne p, e, slabInv_slabChart h.ne]

theorem slabLinear_surjective (h : a ≠ b) : Surjective (slabLinear a b) := fun z => by
  have hne : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  refine ⟨(z 2 / 2, z 0 / 2, z 1 / (b - a)), ?_⟩
  ext i
  fin_cases i <;> simp <;> field_simp

/-- The closed cube is carried onto the box between the two heights. -/
theorem image_slabChart_Icc (h : a < b) : slabChart a b '' Icc 0 1 = columnBox a b := by
  have hne : 0 < b - a := sub_pos.2 h
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨⟨h1, h2, h3⟩, ⟨h1', h2', h3'⟩⟩ := hp
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h1' h2' h3'
    simp only [columnBox, mem_ofPred_eq, slabChart, mem_Icc, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith
  · rintro ⟨h0, h2, h1, h1'⟩
    refine ⟨slabInv a b z, ?_, slabChart_slabInv h.ne z⟩
    rw [abs_le] at h0 h2
    simp only [slabInv, mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one,
      Prod.snd_one, le_div_iff₀ hne, div_le_iff₀ hne]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {φ : EuclideanSpace ℝ (Fin 3) → M}

theorem mdifferentiableAt_of_isPositiveEmbedding (hφ : IsPositiveEmbedding o.toOther φ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    MDifferentiableAt (𝓡 3) (𝓡 3) φ q :=
  hφ.2.1.mdifferentiableAt (by simp)

theorem mfderiv_comp_slabChart (hφ : IsPositiveEmbedding o.toOther φ) (p v : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (φ ∘ slabChart a b) p v =
      mfderiv (𝓡 3) (𝓡 3) φ (slabChart a b p) (slabLinear a b v) := by
  have hs : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (slabChart a b) p :=
    mdifferentiableAt_iff_differentiableAt.2 ((contDiff_slabChart).differentiable (by simp) p)
  have h := mfderiv_comp p (mdifferentiableAt_of_isPositiveEmbedding hφ (slabChart a b p)) hs
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).trans (congrArg _ (fderiv_slabChart p v))

/-- The cube in the slab of a positive embedding of space, as a chart of space. -/
def slabSpace (hφ : IsPositiveEmbedding o.toOther φ) (h : a < b) : SpaceChart o where
  nhd := univ
  chart := φ ∘ slabChart a b
  isOpen_nhd := isOpen_univ
  contMDiffOn := (hφ.2.1.comp (contMDiff_iff_contDiff.2 contDiff_slabChart)).contMDiffOn
  injOn := (hφ.1.injective.comp
    (LeftInverse.injective (slabInv_slabChart h.ne))).injOn
  preservesAt p _ := by
    have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        RibbonGraphB.spaceOrientation).PreservesAt (Manifold.Orientation.euclidean 3)
          (slabChart a b) p := by
      refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
        RibbonGraphB.finrank_space (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
        (Basis.ofEquivFun RibbonGraphB.spaceCoord) (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        rfl (Basis.orientation_reindex _ _).symm ?_
      have hdet := det_slabLinear (a := a) (b := b) ((1, 0, 0) : ℝ × ℝ × ℝ) (0, 1, 0) (0, 0, 1)
      have hone : det3 ((1, 0, 0) : ℝ × ℝ × ℝ) (0, 1, 0) (0, 0, 1) = 1 := by simp [det3]
      rw [hone, mul_one] at hdet
      have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (slabChart a b) p
          ((Basis.ofEquivFun RibbonGraphB.spaceCoord) i)) =
          fun i => slabLinear a b ((Basis.ofEquivFun RibbonGraphB.spaceCoord) i) := by
        funext i
        rw [mfderiv_eq_fderiv]
        exact fderiv_slabChart p _
      have hval : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          (fun i => slabLinear a b ((Basis.ofEquivFun RibbonGraphB.spaceCoord) i)) =
          4 * (b - a) := by
        obtain ⟨e0, e1, e2⟩ := RibbonGraphB.spaceBasis_apply
        rw [Basis.det_apply, Matrix.det_fin_three]
        simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          EuclideanSpace.basisFun_repr, e0, e1, e2, slabLinear_apply]
        simp
        ring
      refine lt_of_lt_of_eq (show (0 : ℝ) < 4 * (b - a) by linarith) (hval.symm.trans ?_)
      exact congrArg (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det hfun.symm
    have h2 : (Manifold.Orientation.euclidean 3).PreservesAt o φ (slabChart a b p) := by
      refine (Manifold.Orientation.preservesAt_iff_other _ o φ (slabChart a b p)).2 ?_
      show Canon.PreservesOrientation _
        ((Manifold.Orientation.euclidean 3).toOther.orient (slabChart a b p)) _
      rw [Manifold.Orientation.toOther_euclidean]
      exact hφ.preservesOrientation_differential _
    exact Manifold.Orientation.PreservesAt.comp h2 h1
      (mdifferentiableAt_of_isPositiveEmbedding hφ _)
      (mdifferentiableAt_iff_differentiableAt.2 ((contDiff_slabChart).differentiable (by simp) p))

@[simp]
theorem slabSpace_chart (hφ : IsPositiveEmbedding o.toOther φ) (h : a < b) :
    (slabSpace hφ h).chart = φ ∘ slabChart a b :=
  rfl

/-- The cube in the slab is an oriented coordinate cube. -/
theorem isOrientedCube_slabChart (hφ : IsPositiveEmbedding o.toOther φ) (h : a < b) :
    RibbonGraphB.IsOrientedCube o (φ ∘ slabChart a b) :=
  ⟨hφ.2.1.comp (contMDiff_iff_contDiff.2 contDiff_slabChart),
    fun p => (slabSpace hφ h).preservesAt p (mem_univ p),
    (slabSpace hφ h).injOn.mono (subset_univ _)⟩

theorem slabSpace_push (hφ : IsPositiveEmbedding o.toOther φ) (h : a < b) (p v : ℝ × ℝ × ℝ) :
    (slabSpace hφ h).push p v = mfderiv (𝓡 3) (𝓡 3) φ (slabChart a b p) (slabLinear a b v) :=
  mfderiv_comp_slabChart hφ p v

end Chart

end RibbonSkein.OtherBridge
