import Canon.Geometry.Manifold.Diffeomorph.DiskBundle
import Canon.Lemmas.Manifold.SmoothFiberBundle
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# The total space of a disk bundle

The total space of a `(D^d, ∂)`-bundle over a smooth manifold is a smooth manifold, for the charts
given by the local trivialisations and the charts of the base.

## Main results

* `ComplementaryLemmas.DiskBundle.isManifold_totalSpace`: the total space is a smooth manifold.
-/

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.DiskBundle

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {J : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {d : ℕ}
  (Z : _root_.DiskBundle J B d)

variable {Z} in
/-- Two points of the total space of a disk bundle are equal if they lie in the same fibre and have
the same coordinates there. -/
theorem ext_totalSpace {x y : Z.toFiberBundleCore.TotalSpace} (h : x.proj = y.proj)
    (h' : (show EuclideanSpace ℝ (Fin d) from x.2) = y.2) : x = y := by
  obtain ⟨b, v⟩ := x
  obtain ⟨c, w⟩ := y
  obtain rfl : b = c := h
  exact congrArg _ h'

/-- Changing from one local trivialisation of a disk bundle to another is smooth. -/
theorem contMDiffAt_localTriv_comp_symm (i j : Z.ι) {q : B × EuclideanSpace ℝ (Fin d)}
    (hi : q.1 ∈ Z.baseSet i) (hj : q.1 ∈ Z.baseSet j) :
    ContMDiffAt (J.prod (𝓡 d)) (J.prod (𝓡 d)) ∞
      (Z.toFiberBundleCore.localTriv j ∘
        (Z.toFiberBundleCore.localTriv i).toOpenPartialHomeomorph.symm) q := by
  have hU : (Z.baseSet i ∩ Z.baseSet j) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) ∈ 𝓝 q :=
    (((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet j)).prod isOpen_univ).mem_nhds
      ⟨⟨hi, hj⟩, trivial⟩
  refine (contMDiffAt_fst.prodMk ((Z.contMDiffOn_coordChange i j).contMDiffAt hU))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hU] with q' hq'
  exact congrArg (Prod.mk q'.1) (Z.toFiberBundleCore.coordChange_comp i (Z.indexAt q'.1) j q'.1
    ⟨⟨hq'.1.1, Z.mem_baseSet_at q'.1⟩, hq'.1.2⟩ q'.2)

/-- The total space of a disk bundle over a smooth manifold is a smooth manifold. -/
instance isManifold_totalSpace [IsManifold J ∞ B] :
    IsManifold (J.prod (𝓡 d)) ∞ Z.toFiberBundleCore.TotalSpace := by
  refine isManifold_of_contDiffOn (J.prod (𝓡 d)) ∞ Z.toFiberBundleCore.TotalSpace ?_
  rintro _ _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, c, hc, rfl⟩ ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, c', hc', rfl⟩
  rintro _ ⟨hu, u, rfl⟩
  rw [mem_preimage, (J.prod (𝓡 d)).left_inv] at hu
  obtain ⟨⟨hu1, hu2⟩, hu3, hu4⟩ := hu
  have key := ((contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
    (IsManifold.subset_maximalAtlas hc') (c.map_target hu1) hu4).1
    (contMDiffAt_localTriv_comp_symm Z i j
      ((Z.toFiberBundleCore.mem_localTriv_target i _).1 hu2) hu3)).2
  rw [c.extend_coe, Function.comp_apply, c.right_inv hu1] at key
  exact key.mono inter_subset_right

end ComplementaryLemmas.DiskBundle
