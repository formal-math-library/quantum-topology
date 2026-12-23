/-
A regluing of the three-torus along two tori that no orientation survives.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ThreeTorusMaps
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# A reflection of one half of the three-torus

The tori where the third angle is `0` and `π` cut the three-torus into two halves.  Keeping one half
and reflecting the other is a regluing along the two tori with all the properties of Floer's
excision except those that mention orientations.

* `AdditionalLemmas.TorusReflection.isFloerExcision_flip`: the regluing.
* `AdditionalLemmas.TorusReflection.exists_not_preservesAt_flip`: it preserves no orientations.
-/

open Set Topology Module
open scoped Manifold ContDiff
open FarTopology.Excision.TorusModel InstantonWeb

noncomputable section

namespace AdditionalLemmas.TorusReflection

/-- The collars of the tori at the angles `0` and `π`, with both positive sides in the upper
half. -/
def sides (k : Fin 2) (q : (Circle × Circle) × ℝ) : Torus :=
  mk q.1.1 q.1.2 (Circle.exp (if k = 0 then Real.arctan q.2 else Real.pi - Real.arctan q.2))

/-- The reflection of the three-torus that takes the third angle `t` to `π - t`. -/
def reflection (y : Torus) : Torus :=
  mk (angles y).1 (angles y).2.1 (Circle.exp Real.pi * (angles y).2.2⁻¹)

open Classical in
/-- The three-torus with its upper half reflected and the lower one kept. -/
def flip (y : Torus) : Torus := if 0 < ((angles y).2.2 : ℂ).im then reflection y else y

/-- The reflection of the circle keeps the imaginary part. -/
theorem im_exp_pi_mul_inv (u : Circle) :
    ((Circle.exp Real.pi * u⁻¹ : Circle) : ℂ).im = (u : ℂ).im := by
  rw [← Circle.exp_arg u, ← Circle.exp_neg, ← Circle.exp_add, coe_exp_im, coe_exp_im,
    ← sub_eq_add_neg, Real.sin_pi_sub]

/-- The height of a point of a collar has the sign of the coordinate. -/
theorem im_sides (k : Fin 2) (p : Circle × Circle) (s : ℝ) :
    ((angles (sides k (p, s))).2.2 : ℂ).im = Real.sin (Real.arctan s) := by
  rw [sides, angles_mk, coe_exp_im]
  split_ifs
  · rfl
  · exact Real.sin_pi_sub _

/-- The complement of the tori consists of the two open halves. -/
theorem notMem_tori_iff (y : Torus) :
    y ∉ (⋃ k, range fun p => sides k (p, 0)) ↔ ((angles y).2.2 : ℂ).im ≠ 0 := by
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, p, rfl⟩ := mem_iUnion.1 h
    rw [im_sides]
    simp
  · have h1 : (angles y).2.2 = 1 ∨ (angles y).2.2 = Circle.exp Real.pi := by
      by_contra hn
      rw [not_or] at hn
      exact im_ne_zero_of_ne hn.1 hn.2 h
    rcases h1 with h1 | h1
    · refine mem_iUnion.2 ⟨0, ((angles y).1, (angles y).2.1), ?_⟩
      conv_rhs => rw [← mk_angles y]
      simp [sides, h1]
    · refine mem_iUnion.2 ⟨1, ((angles y).1, (angles y).2.1), ?_⟩
      conv_rhs => rw [← mk_angles y]
      simp [sides, h1]

/-- The reflection keeps the first two angles and the height. -/
theorem angles_flip (y : Torus) : (angles (flip y)).1 = (angles y).1 ∧
    (angles (flip y)).2.1 = (angles y).2.1 ∧
      ((angles (flip y)).2.2 : ℂ).im = ((angles y).2.2 : ℂ).im := by
  unfold flip
  split_ifs
  · simp only [reflection, angles_mk, true_and]
    exact im_exp_pi_mul_inv _
  · exact ⟨rfl, rfl, rfl⟩

/-- Reflecting twice changes nothing. -/
theorem flip_flip (y : Torus) : flip (flip y) = y := by
  by_cases h : 0 < ((angles y).2.2 : ℂ).im
  · have h' : 0 < ((angles (flip y)).2.2 : ℂ).im := by rwa [(angles_flip y).2.2]
    rw [flip, if_pos h', flip, if_pos h, reflection, reflection, angles_mk]
    conv_rhs => rw [← mk_angles y]
    simp
  · have h1 : flip y = y := if_neg h
    rw [h1, h1]

/-- The reflection is smooth. -/
theorem contMDiff_reflection : ContMDiff (𝓡 3) (𝓡 3) ∞ reflection := fun _ =>
  contMDiff_mk contMDiff_angle_one.contMDiffAt contMDiff_angle_two.contMDiffAt
    (contMDiff_const.mul contMDiff_angle_three.inv).contMDiffAt

/-- Near a point of the upper half the map is the reflection. -/
theorem flip_eventuallyEq_of_pos {y : Torus} (h : 0 < ((angles y).2.2 : ℂ).im) :
    flip =ᶠ[𝓝 y] reflection := by
  have hc : Continuous fun z : Torus => ((angles z).2.2 : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp contMDiff_angle_three.continuous)
  filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds h)] with z hz
  exact if_pos hz

/-- Near a point of the lower half the map is the identity. -/
theorem flip_eventuallyEq_of_neg {y : Torus} (h : ((angles y).2.2 : ℂ).im < 0) :
    flip =ᶠ[𝓝 y] id := by
  have hc : Continuous fun z : Torus => ((angles z).2.2 : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp contMDiff_angle_three.continuous)
  filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds h)] with z hz
  exact if_neg hz.le.not_gt

/-- The map is continuous off the tori. -/
theorem continuousAt_flip {y : Torus} (h : ((angles y).2.2 : ℂ).im ≠ 0) : ContinuousAt flip y := by
  rcases h.lt_or_gt with h | h
  · exact continuousAt_id.congr (flip_eventuallyEq_of_neg h).symm
  · exact contMDiff_reflection.continuous.continuousAt.congr (flip_eventuallyEq_of_pos h).symm

/-- Keeping one half of the three-torus and reflecting the other is a regluing along two tori. -/
theorem isFloerExcision_flip :
    InstantonFloer.IsFloerExcision ∅ axis ∅ axis sides sides flip := by
  have hmem : ∀ y ∈ (⋃ k, range fun p => sides k (p, 0))ᶜ,
      flip y ∈ (⋃ k, range fun p => sides k (p, 0))ᶜ := fun y hy =>
    (notMem_tori_iff _).2 (by rw [(angles_flip y).2.2]; exact (notMem_tori_iff y).1 hy)
  let e : ((⋃ k, range fun p => sides k (p, 0))ᶜ : Set Torus) ≃ₜ
      ((⋃ k, range fun p => sides k (p, 0))ᶜ : Set Torus) :=
    have hc : Continuous fun y : ((⋃ k, range fun p => sides k (p, 0))ᶜ : Set Torus) =>
        (⟨flip y, hmem y y.2⟩ : ((⋃ k, range fun p => sides k (p, 0))ᶜ : Set Torus)) :=
      (continuous_iff_continuousAt.2 fun y => (continuousAt_flip ((notMem_tori_iff _).1 y.2)).comp
        continuous_subtype_val.continuousAt).subtype_mk _
    { toFun := fun y => ⟨flip y, hmem y y.2⟩
      invFun := fun y => ⟨flip y, hmem y y.2⟩
      left_inv := fun y => Subtype.ext (flip_flip y)
      right_inv := fun y => Subtype.ext (flip_flip y)
      continuous_toFun := hc
      continuous_invFun := hc }
  have hopen : IsOpen (⋃ k, range fun p => sides k (p, 0))ᶜ := by
    have hc : Continuous fun z : Torus => ((angles z).2.2 : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp contMDiff_angle_three.continuous)
    convert isOpen_ne_fun hc continuous_const using 1
    exact Set.ext notMem_tori_iff
  have hside : ∀ k, IsOpenEmbedding (sides k) := fun k => by
    refine isOpenEmbedding_mk (g := fun s => Circle.exp
      (if k = 0 then Real.arctan s else Real.pi - Real.arctan s)) ?_
    by_cases hk : k = 0
    · simpa [hk, heightAngle] using isOpenEmbedding_heightAngle one_pos one_le_two 0
    · have h := (isOpenEmbedding_heightAngle one_pos one_le_two Real.pi).comp
        (Homeomorph.neg ℝ).isOpenEmbedding
      convert h using 1
      funext s
      simp [hk, heightAngle, Circle.exp_add, Circle.exp_neg, div_eq_inv_mul]
  have hdisj : Disjoint (range (sides 0)) (range (sides 1)) := by
    rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨q', hq⟩
    have h := congrArg (fun y => ((angles y).2.2 : ℂ).re) hq
    simp only [sides, angles_mk, coe_exp_re, if_true, one_ne_zero, if_false, Real.cos_pi_sub] at h
    linarith [Real.cos_arctan_pos q.2, Real.cos_arctan_pos q'.2]
  refine ⟨isLinkLocus_axis, isLinkLocus_axis, fun k => ⟨hside k, hside k, rfl⟩, hdisj, hdisj,
    hopen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_, fun k p s hs => ?_,
    fun k p s hs => ?_, (image_empty _).symm, fun y _ => ?_, {(1, 1)}, by simp, fun k => ?_⟩
  · exact Subset.antisymm (image_subset_iff.2 hmem) fun y hy => ⟨flip y, hmem y hy, flip_flip y⟩
  · refine if_neg ?_
    rw [im_sides, Real.sin_arctan]
    exact (div_neg_of_neg_of_pos hs (by positivity)).le.not_gt
  · refine (if_pos ?_).trans ?_
    · rw [im_sides, Real.sin_arctan]
      positivity
    · fin_cases k <;>
        simp [sides, reflection, angles_mk, ← Circle.exp_neg, ← Circle.exp_add, sub_eq_add_neg]
  · simp only [axis, mem_ofPred_eq, (angles_flip y).1, (angles_flip y).2.1]
  · have h : sides k ⁻¹' axis = (({(1, 1)} : Finset (Circle × Circle)) : Set _) ×ˢ univ := by
      ext ⟨⟨a, b⟩, s⟩
      simp [sides, axis, angles_mk]
    exact ⟨h, h⟩

/-- The reflection of the third coordinate at a quarter turn reverses the orientation of space. -/
theorem preservesAt_heightMap_reflection (x : Coord 3) :
    spaceOrientation.PreservesAt (-spaceOrientation) (heightMap fun t => Real.pi - t) x := by
  let w : Fin 3 → ℝ := ![1, 1, -1]
  let L : Coord 3 →ₗ[ℝ] Coord 3 :=
    { toFun := fun v => WithLp.toLp 2 fun k => w k * v k
      map_add' := fun a b => by ext k; simp [mul_add]
      map_smul' := fun a b => by ext k; simp [mul_left_comm] }
  have hL : (heightMap fun t => Real.pi - t) =
      fun z => LinearMap.toContinuousLinearMap L z + EuclideanSpace.single 2 Real.pi := by
    funext z
    ext k
    fin_cases k <;> simp [heightMap, L, w, sub_eq_neg_add]
  refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
    (D := LinearMap.toContinuousLinearMap L) ?_ ?_
  · rw [mfderiv_eq_fderiv, hL]
    exact ((LinearMap.toContinuousLinearMap L).hasFDerivAt.add_const _).fderiv
  · have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L = Matrix.diagonal w := by
      ext i j
      simp [LinearMap.toMatrix_apply, L, Matrix.diagonal_apply]
    show LinearMap.det L < 0
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, h, Matrix.det_diagonal]
    simp [Fin.prod_univ_three, w]

/-- Whatever the orientations of the two copies, somewhere off the tori the regluing does not
preserve them. -/
theorem exists_not_preservesAt_flip (o o' : Manifold.Orientation (𝓡 3) Torus) :
    ∃ y ∉ ⋃ k, range fun p => sides k (p, 0), ¬ o.PreservesAt o' flip y := by
  by_contra! h
  have : ConnectedSpace Torus := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  have hlow : ((angles (mk 1 1 (Circle.exp (-(Real.pi / 2))))).2.2 : ℂ).im < 0 := by
    simp [angles_mk]
  have hid := (h _ ((notMem_tori_iff _).2 hlow.ne)).congr_of_eventuallyEq
    (flip_eventuallyEq_of_neg hlow)
  obtain rfl : o' = o := (o'.eq_or_eq_neg o).resolve_right fun e =>
    (o.preservesAt_id _).not_neg (e ▸ hid)
  let x : Coord 3 := EuclideanSpace.single 2 (Real.pi / 2)
  have hup : 0 < ((angles (cover x)).2.2 : ℂ).im := by
    simp [cover_eq, angles_mk, x]
  have h1 : orientation.PreservesAt orientation reflection (cover x) := by
    have h1 := (h _ ((notMem_tori_iff _).2 hup.ne')).congr_of_eventuallyEq
      (flip_eventuallyEq_of_pos hup)
    rcases o'.eq_or_eq_neg orientation with rfl | rfl
    · exact h1
    · exact Manifold.Orientation.preservesAt_neg_neg_iff.1 h1
  have h2 := (Manifold.Orientation.preservesAt_neg_neg_iff.2 (preservesAt_cover _)).comp
    (preservesAt_heightMap_reflection x) ((contMDiff_cover _).mdifferentiableAt (by simp))
    ((contMDiffAt_heightMap (contDiff_const.sub contDiff_id).contDiffAt).mdifferentiableAt (by simp))
  refine (h1.comp (preservesAt_cover x) ((contMDiff_reflection _).mdifferentiableAt (by simp))
    ((contMDiff_cover x).mdifferentiableAt (by simp))).not_neg (h2.congr_of_eventuallyEq ?_)
  refine Filter.Eventually.of_forall fun z => ?_
  simp [reflection, cover_eq, angles_mk, heightMap, div_eq_mul_inv]

end AdditionalLemmas.TorusReflection

end
