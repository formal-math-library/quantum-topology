/-
The plane of a conical tube and the homology of its complement.
-/
import Canon.Lemmas.CassonGordon.SliceCover.CoverPieces
import Canon.Lemmas.CassonGordon.SliceCover.BranchedHomology
import Canon.Lemmas.CassonGordon.SliceExterior.CutFunction
import Canon.Lemmas.CassonGordon.SliceExterior.RootCover
import Canon.Lemmas.TopManifold.FlatChart
import Mathlib.Analysis.Complex.Circle

/-!
# The plane of a conical tube

The core of a conical tube of a knot is a closed flat plane of `ℝ⁴`.  A map of its complement to
the circle which is the identity on a meridian is bijective on first homology, and the complement
has no homology above degree one.

## Main results

* `Knot.ConicalTube.isClosedEmbedding_plane`, `Knot.ConicalTube.hasFlatChartAt_plane`.
* `Knot.ConicalTube.bijective_map_phase`, `Knot.ConicalTube.subsingleton_homology_compl_plane`.
-/

open Set Metric Function Filter CategoryTheory AlgebraicTopology TopManifold
open SingularHomology (integralH1)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.ConicalTube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : ConicalTube K)

theorem isOpenMap_restrict :
    IsOpenMap (((univ : Set ℂ) ×ˢ ball (0 : ℂ) 1).domRestrict T.toFun) := by
  refine isOpenMap_iff_nhds_le.2 fun q => ?_
  have ho : IsOpen ((univ : Set ℂ) ×ˢ ball (0 : ℂ) 1) := isOpen_univ.prod isOpen_ball
  have hd := (T.contDiffOn.contDiffAt (ho.mem_nhds q.2)).hasStrictFDerivAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h := (show HasStrictFDerivAt T.toFun
      (((LinearEquiv.ofBijective (fderiv ℝ T.toFun q.1).toLinearMap
        (T.bijective_fderiv q.1 q.2)).toContinuousLinearEquiv :
          (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4)) q.1
      from hd).map_nhds_eq_of_equiv
  rw [Set.domRestrict_apply, ← h, ← ho.nhdsWithin_eq q.2, ← map_nhds_subtype_val q, map_map]
  rfl

/-- The tube as a partial homeomorphism. -/
def openPartialHomeomorph : OpenPartialHomeomorph (ℂ × ℂ) (EuclideanSpace ℝ (Fin 4)) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (T.injOn.toPartialEquiv _ _)
    T.contDiffOn.continuousOn T.isOpenMap_restrict (isOpen_univ.prod isOpen_ball)

/-- The core of the tube. -/
def plane (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  T.toFun (Complex.equivRealProdCLM.symm q, 0)

theorem mem_range_plane_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ range T.plane ↔ ∃ z : ℂ, T.toFun (z, 0) = x :=
  ⟨fun ⟨q, hq⟩ => ⟨_, hq⟩, fun ⟨z, hz⟩ => ⟨Complex.equivRealProdCLM z, by
    rw [plane, ContinuousLinearEquiv.symm_apply_apply, hz]⟩⟩

/-- In the tube the plane is the core. -/
theorem apply_mem_range_plane_iff {z w : ℂ} (hw : ‖w‖ < 1) :
    T.toFun (z, w) ∈ range T.plane ↔ w = 0 := by
  rw [mem_range_plane_iff]
  refine ⟨fun ⟨z', hz'⟩ => ?_, fun h => ⟨z, by rw [h]⟩⟩
  exact ((Prod.ext_iff.1 (T.injOn ⟨mem_univ _, mem_ball_self one_pos⟩
    ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩ hz')).2).symm

theorem continuous_plane : Continuous T.plane :=
  T.contDiffOn.continuousOn.comp_continuous
    (Complex.equivRealProdCLM.symm.continuous.prodMk continuous_const)
    fun _ => ⟨mem_univ _, mem_ball_self one_pos⟩

/-- The core is a closed embedding. -/
theorem isClosedEmbedding_plane : Topology.IsClosedEmbedding T.plane := by
  have hi : Injective T.plane := fun a b h => Complex.equivRealProdCLM.symm.injective
    (Prod.ext_iff.1 (T.injOn ⟨mem_univ _, mem_ball_self one_pos⟩
      ⟨mem_univ _, mem_ball_self one_pos⟩ h)).1
  have hp : IsProperMap T.plane := isProperMap_iff_isCompact_preimage.2 ⟨T.continuous_plane,
    fun L hL => by
    obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
    refine ((isCompact_closedBall (0 : ℂ) (max R 1)).image
      Complex.equivRealProdCLM.continuous).of_isClosed_subset
        (hL.isClosed.preimage T.continuous_plane) fun q hq => ?_
    refine ⟨Complex.equivRealProdCLM.symm q, mem_closedBall_zero_iff.2 ?_,
      Complex.equivRealProdCLM.apply_symm_apply q⟩
    by_contra h
    push Not at h
    have h1 : 1 < ‖Complex.equivRealProdCLM.symm q‖ := (le_max_right _ _).trans_lt h
    have h2 := mem_closedBall_zero_iff.1 (hR hq)
    rw [plane, T.norm_apply (by linarith [T.δ_pos]) (by simp)] at h2
    linarith [le_max_left R 1]⟩
  exact .of_continuous_injective_isClosedMap T.continuous_plane hi hp.isClosedMap

/-- The core is flat. -/
theorem hasFlatChartAt_plane (q : ℝ × ℝ) : HasFlatChartAt 4 2 (range T.plane) (T.plane q) := by
  let L : ℂ × ℂ ≃ₜ EuclideanSpace ℝ (Fin 4) :=
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.prodCongr
      Complex.orthonormalBasisOneI.repr.toHomeomorph).trans (euclideanAppend 2 2)
  have hL : ∀ p : ℂ × ℂ, L p ∈ coordPlane 4 2 ↔ p.2 = 0 := fun p =>
    (euclideanAppend_mem_coordPlane _ _).trans Complex.orthonormalBasisOneI.repr.map_eq_zero_iff
  let e := T.openPartialHomeomorph
  have hsrc : ∀ p, p ∈ e.source ↔ ‖p.2‖ < 1 := fun p =>
    ⟨fun h => mem_ball_zero_iff.1 h.2, fun h => ⟨mem_univ _, mem_ball_zero_iff.2 h⟩⟩
  refine ⟨e.symm.transHomeomorph L,
    e.map_source ((hsrc (Complex.equivRealProdCLM.symm q, 0)).2 (by simp)), ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
    refine ⟨(e.symm.transHomeomorph L).map_source hx, ?_⟩
    have hp : e.symm x ∈ e.source := e.map_target hx
    refine (hL _).2 ((T.apply_mem_range_plane_iff (z := (e.symm x).1) ((hsrc _).1 hp)).1 ?_)
    rwa [show T.toFun ((e.symm x).1, (e.symm x).2) = x from e.right_inv hx]
  · rintro ⟨hy, hy2⟩
    refine ⟨e (L.symm y), ⟨e.map_source hy, ?_⟩, ?_⟩
    · exact (T.apply_mem_range_plane_iff ((hsrc _).1 hy)).2
        ((hL _).1 ((congrArg (· ∈ coordPlane 4 2) (L.apply_symm_apply y)).mpr hy2))
    · exact (congrArg L (e.left_inv hy)).trans (L.apply_symm_apply y)

/-- A meridian of the core. -/
def meridian : C(Circle, ↥(range T.plane)ᶜ) :=
  ⟨fun a => ⟨T.toFun (0, (a : ℂ) / 4), fun h => by
    have h' := (T.apply_mem_range_plane_iff (by rw [norm_div, Circle.norm_coe]; norm_num)).1 h
    simp at h'⟩,
  (T.contDiffOn.continuousOn.comp_continuous
    (continuous_const.prodMk (continuous_subtype_val.div_const 4))
    fun a => ⟨mem_univ _, mem_ball_zero_iff.2
      (by rw [norm_div, Circle.norm_coe (a : Circle)]; norm_num)⟩).subtype_mk _⟩

/-- **A map that is the identity on the meridian is bijective on first homology.** -/
theorem bijective_map_phase (u : C(↥(range T.plane)ᶜ, Circle))
    (hu : ∀ a, u (T.meridian a) = a) : Bijective (integralH1.map u) := by
  have hs : Surjective (integralH1.map u) := fun c => by
    refine ⟨integralH1.map T.meridian c, ?_⟩
    rw [← SingularHomology.integralH1.map_comp_apply,
      show u.comp T.meridian = ContinuousMap.id _ from ContinuousMap.ext hu,
      SingularHomology.integralH1.map_id, LinearMap.id_apply]
  obtain ⟨e⟩ := _root_.CassonGordon.nonempty_homology_one_compl_range_plane_addEquiv
    T.isClosedEmbedding_plane T.hasFlatChartAt_plane
    _root_.CassonGordon.isAcyclic_univ_of_contractibleSpace
  let eA := (_root_.CassonGordon.intCoeffEquiv 1 ↥(range T.plane)ᶜ).toAddEquiv.trans e
  let eB := (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).toAddEquiv
  obtain ⟨a₀, ha₀⟩ := hs (eB.symm 1)
  exact ⟨_root_.CassonGordon.injective_of_addEquiv_int eA eB (integralH1.map u).toAddMonoidHom
    (a₀ := a₀) (fun h => one_ne_zero (α := ℤ) (by
      rw [← eB.apply_symm_apply 1, ← ha₀, show integralH1.map u a₀ = 0 from h, map_zero])), hs⟩

/-- The complement of the core has no homology above degree one. -/
theorem subsingleton_homology_compl_plane {k : ℕ} (hk : 2 ≤ k) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(range T.plane)ᶜ)) :=
  _root_.CassonGordon.subsingleton_homology_compl_range_plane T.isClosedEmbedding_plane
    T.hasFlatChartAt_plane _root_.CassonGordon.isAcyclic_univ_of_contractibleSpace hk

end Knot.ConicalTube

end
