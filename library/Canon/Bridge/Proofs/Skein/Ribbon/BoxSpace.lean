/-
The box of space that shows a figure.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.SlabSpace
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# The box of space that shows a figure
-/

universe v u w

open CategoryTheory MonoidalCategory Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)
open Canon.Skein (RibbonPicture SpacePicture IsPositiveEmbedding columnBox)
open RibbonGraphB (det3 unitSquare Boundary Diagram Figure IsSameCoupon ManifoldFigure openCube)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞
      M]
  {o : Manifold.Orientation (𝓡 3) M} {φ : (EuclideanSpace ℝ (Fin 3)) → M} (hφ : IsPositiveEmbedding
      o.toOther φ)
  {T T' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
  {A B : Boundary V} {D : Diagram A B}

/-- The two faces and sides are at `-1` and `1`. -/
theorem neg_one_lt_one' : (-1 : ℝ) < 1 := by norm_num

/-- The chart of space whose cube is the box between the heights `-1` and `1`. -/
abbrev boxSpace : SpaceChart o := slabSpace hφ neg_one_lt_one'

omit [IsManifold (𝓡 3) ∞ M] in
/-- Tangent vectors at one point, compared by their values. -/
theorem totalSpace_ext {b b' : TangentBundle (𝓡 3) M} (h : b.proj = b'.proj)
    (h2 : (b.2 : (EuclideanSpace ℝ (Fin 3))) = b'.2) : b = b' :=
  Bundle.TotalSpace.ext h (heq_of_eq h2)

/-- What a shown figure says at a point of a strand in the box. -/
theorem shows_data {F : Figure V} (hshow : ShowsFigure φ (-1) 1 T F) (e : T.1.Strand) {t : ℝ}
    (ht : t ∈ T.1.domain e) {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (hx : T.1.curve e t = (boxSpace hφ).chart p) :
    (∃ z ∈ F.1, z.1 = p) ∧ ∀ z ∈ F.1, z.1 = p → z.2.2.2 = T.1.strandColour e ∧
      ∃ r : ℝ, 0 < r ∧ z.2.1 = r • (boxSpace hφ).pull (T.1.curve e t) (T.1.velocity e t) ∧
        0 < det3 ((boxSpace hφ).pull (T.1.curve e t) (T.1.velocity e t))
          ((boxSpace hφ).pull (T.1.curve e t) (T.1.band e t).2) z.2.2.1 := by
  set Φ := boxSpace hφ with hΦ
  have hxi : T.1.curve e t ∈ Φ.image := ⟨p, mem_univ p, hx.symm⟩
  have hinv : Φ.inv (T.1.curve e t) = p := by rw [hx, Φ.inv_chart (mem_univ p)]
  have hpush : ∀ v : (EuclideanSpace ℝ (Fin 3)), (mfderiv (𝓡 3) (𝓡 3) φ (slabChart (-1) 1 p)
      (slabLinear (-1) 1 (Φ.pull (T.1.curve e t) v)) : (EuclideanSpace ℝ (Fin 3))) = v := fun v =>
          by
    rw [← slabSpace_push hφ neg_one_lt_one' p]
    show Φ.push p (Φ.pull (T.1.curve e t) v) = v
    rw [← hinv]
    exact Φ.push_pull hxi v
  let d : Canon.Skein.RibbonPoint V (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    (⟨slabChart (-1) 1 p, slabLinear (-1) 1 (Φ.pull (T.1.curve e t) (T.1.band e t).2)⟩,
      ⟨slabChart (-1) 1 p, slabLinear (-1) 1 (Φ.pull (T.1.curve e t) (T.1.velocity e t))⟩,
      T.1.strandColour e)
  have hd : d ∈ (spacePicture φ T).ribbons := by
    refine ⟨e, t, ht, 1, one_pos, ?_⟩
    refine Prod.ext (totalSpace_ext hx.symm (hpush _)) (Prod.ext (totalSpace_ext hx.symm ?_) rfl)
    exact (hpush _).trans (one_smul ℝ _).symm
  have hmem : slabChart (-1) 1 p ∈ columnBox (-1) 1 := by
    rw [← image_slabChart_Icc neg_one_lt_one']
    exact mem_image_of_mem _ hp
  refine ⟨?_, fun z hz hzp => ?_⟩
  · have h : slabChart (-1) 1 p ∈
        ((spacePicture φ T).restrict (columnBox (-1) 1)).ribbonSet := ⟨d, ⟨hd, hmem⟩, rfl⟩
    rw [hshow.ribbonSet_eq] at h
    obtain ⟨z, hz, hzp⟩ := h
    exact ⟨z, hz, Function.LeftInverse.injective (slabInv_slabChart neg_one_lt_one'.ne) hzp⟩
  · obtain ⟨hcol, ⟨r, hr, hτ⟩, hdet⟩ :=
      hshow.agree d hd z hz (congrArg (slabChart (-1) 1) hzp.symm)
    have hτ' : z.2.1 = r • Φ.pull (T.1.curve e t) (T.1.velocity e t) := by
      refine LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [RibbonGraphB.finrank_space, finrank_euclideanSpace_fin])
        |>.2 (slabLinear_surjective neg_one_lt_one'.ne) ?_
      rw [map_smul, ← fderiv_slabChart z.1]
      exact hτ
    refine ⟨hcol.symm, r, hr, hτ', ?_⟩
    rw [fderiv_slabChart, det_slabLinear] at hdet
    exact pos_of_mul_pos_right hdet (by norm_num)

/-- Every point of a shown figure is a point of a strand in the box. -/
theorem exists_strand_of_mem {F : Figure V} (hshow : ShowsFigure φ (-1) 1 T F)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} (hz : z ∈ F.1) :
    z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧
      ∃ e, ∃ t ∈ T.1.domain e, T.1.curve e t = (boxSpace hφ).chart z.1 := by
  have h : slabChart (-1) 1 z.1 ∈
      ((spacePicture φ T).restrict (columnBox (-1) 1)).ribbonSet := by
    rw [hshow.ribbonSet_eq]
    exact mem_image_of_mem _ hz
  obtain ⟨d, ⟨⟨e, t, ht, r, hr, hd⟩, hbox⟩, hproj⟩ := h
  change d.framed.proj = slabChart (-1) 1 z.1 at hproj
  refine ⟨?_, e, t, ht, ?_⟩
  · rw [hproj, ← image_slabChart_Icc neg_one_lt_one'] at hbox
    obtain ⟨p, hp, hpz⟩ := hbox
    exact Function.LeftInverse.injective (slabInv_slabChart neg_one_lt_one'.ne) hpz ▸ hp
  · have h2 := congrArg (fun d : Canon.Skein.RibbonPoint V (𝓡 3) M => d.1.proj) hd
    show T.1.curve e t = φ (slabChart (-1) 1 z.1)
    rw [← hproj]
    exact h2.symm

end RibbonSkein.OtherBridge
