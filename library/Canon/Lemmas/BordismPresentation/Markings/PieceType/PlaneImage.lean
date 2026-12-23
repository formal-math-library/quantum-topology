/-
Images in a surface of compact sets of the plane, and the types of the model pieces.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PlanarDegree
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.PlanarType

/-!
# Embedded compact sets of the plane

A compact set of the plane on which a map is continuous and injective has an image of the same
type; a point is planar in the image exactly when it comes from an interior point, and then the
image is a neighbourhood of it if the ambient space is planar there.

## Main results

* `BordismPresentation.Markings.isPlanarAt_image_iff`,
  `BordismPresentation.Markings.image_mem_nhds`
* `BordismPresentation.Markings.isOfType_holedPlane` and the four model pieces.
-/

open Set Metric Topology
open scoped Pointwise

noncomputable section

namespace BordismPresentation.Markings

open Surface

section Image

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {A : Set ℂ} {g : ℂ → Y}

/-- A map which is continuous and injective on a compact set is a homeomorphism onto the image
of that set. -/
theorem exists_homeomorph_image (hA : IsCompact A) (hc : ContinuousOn g A) (hi : InjOn g A) :
    ∃ e : ↥A ≃ₜ ↥(g '' A), ∀ a : ↥A, (e a : Y) = g a := by
  have : CompactSpace ↥A := isCompact_iff_compactSpace.1 hA
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn g A hi)
    (hc.domRestrict.subtype_mk _), fun a => rfl⟩

/-- The image of a compact set of the plane has the type of the set. -/
theorem isOfType_planeImage (hA : IsCompact A) (hc : ContinuousOn g A) (hi : InjOn g A) {k n p : ℕ}
    (h : IsOfType ↥A k n p) : IsOfType ↥(g '' A) k n p :=
  h.of_homeomorph (exists_homeomorph_image hA hc hi).choose

/-- A point of a closed set of the plane is planar in it exactly when it is interior. -/
theorem isPlanarAt_iff_mem_interior {a : ℂ} (ha : a ∈ A) :
    IsPlanarAt (⟨a, ha⟩ : ↥A) ↔ a ∈ interior A :=
  ⟨fun h => mem_interior_iff_mem_nhds.2
      (IsPlanarAt.mem_nhds_of_subtype ha (isPlanarAt_complex a) h),
    fun h => IsPlanarAt.of_mem_interior h (isPlanarAt_complex a)⟩

/-- A point is planar in the image exactly when it comes from an interior point. -/
theorem isPlanarAt_image_iff (hA : IsCompact A) (hc : ContinuousOn g A) (hi : InjOn g A) {a : ℂ}
    (ha : a ∈ A) :
    IsPlanarAt (⟨g a, mem_image_of_mem g ha⟩ : ↥(g '' A)) ↔ a ∈ interior A := by
  obtain ⟨e, he⟩ := exists_homeomorph_image hA hc hi
  rw [← isPlanarAt_iff_mem_interior ha, ← isPlanarAt_homeomorph_iff e (x := ⟨a, ha⟩),
    show e ⟨a, ha⟩ = ⟨g a, mem_image_of_mem g ha⟩ from Subtype.ext (he _)]

/-- The image of an interior point at a planar point of the space has the image around it. -/
theorem image_mem_nhds (hA : IsCompact A) (hc : ContinuousOn g A) (hi : InjOn g A) {a : ℂ}
    (ha : a ∈ interior A) (hp : IsPlanarAt (g a)) : g '' A ∈ 𝓝 (g a) :=
  IsPlanarAt.mem_nhds_of_subtype _ hp ((isPlanarAt_image_iff hA hc hi (interior_subset ha)).2 ha)

/-- The image of an open set by an injective continuous map into planar points is open. -/
theorem isOpen_image_of_injOn {O : Set ℂ} (hO : IsOpen O) (hc : ContinuousOn g O)
    (hi : InjOn g O) (hp : ∀ a ∈ O, IsPlanarAt (g a)) : IsOpen (g '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds ha)
  exact Filter.mem_of_superset (image_mem_nhds (isCompact_closedBall a r) (hc.mono hrO)
    (hi.mono hrO) (interior_closedBall a hr.ne' ▸ mem_ball_self hr) (hp a ha)) (image_mono hrO)

end Image

/-! ### The model pieces -/

/-- A closed disc of the plane without open discs whose closures are disjoint and inside it is
a disc with holes. -/
theorem isOfType_holedPlane {k : ℕ} {q : ℂ} {R : ℝ} (hR : 0 < R) (c : Fin k → ℂ) (r : Fin k → ℝ)
    (hr : ∀ i, 0 < r i) (hin : ∀ i, dist (c i) q + r i < R)
    (hd : ∀ i j, i ≠ j → r i + r j < dist (c i) (c j)) :
    IsOfType ↥(closedBall q R \ ⋃ i, ball (c i) (r i)) 0 (k + 1) 0 := by
  let L := Complex.orthonormalBasisOneI.repr
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((Homeomorph.addLeft (-q)).trans (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))).trans
      L.toHomeomorph
  have hdist : ∀ x y, dist (e x) (e y) = dist x y / R := fun x y => by
    simp only [e, Homeomorph.trans_apply, LinearIsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.dist_map, Homeomorph.smulOfNeZero_apply, Homeomorph.coe_addLeft]
    rw [dist_smul₀, dist_add_left, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_eq_div]
  have hq : e q = 0 := by simp [e]
  have hball : ∀ x s, e '' ball x s = ball (e x) (s / R) := fun x s => by
    ext v
    obtain ⟨y, rfl⟩ := e.surjective v
    rw [e.injective.mem_set_image, mem_ball, mem_ball, hdist, div_lt_div_iff_of_pos_right hR]
  have hcball : ∀ x s, e '' closedBall x s = closedBall (e x) (s / R) := fun x s => by
    ext v
    obtain ⟨y, rfl⟩ := e.surjective v
    rw [e.injective.mem_set_image, mem_closedBall, mem_closedBall, hdist,
      div_le_div_iff_of_pos_right hR]
  have h := isOfType_closedBall_diff_balls (fun i => e (c i)) (fun i => r i / R)
    (fun i => div_pos (hr i) hR)
    (fun i => closedBall_subset_ball' (by
      rw [← hq, hdist, ← add_div, div_lt_one hR]
      linarith [hin i]))
    (fun i j hij => closedBall_disjoint_closedBall (by
      rw [hdist, ← add_div, div_lt_div_iff_of_pos_right hR]
      exact hd i j hij))
  refine h.of_homeomorph ((e.image _).trans (Homeomorph.setCongr ?_)).symm
  rw [image_sdiff e.injective, hcball, hq, div_self hR.ne', image_iUnion]
  simp only [hball]

/-- The closed annulus `5/6 ≤ |w| ≤ 6/5`. -/
def biAnnulus : Set ℂ := {w | 5 / 6 ≤ ‖w‖ ∧ ‖w‖ ≤ 6 / 5}

/-- The closed annulus is compact. -/
theorem isCompact_biAnnulus : IsCompact biAnnulus :=
  (isCompact_closedBall (0 : ℂ) (6 / 5)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun _ hw => mem_closedBall_zero_iff.2 hw.2

/-- The closed annulus avoids the origin. -/
theorem ne_zero_of_mem_biAnnulus {w : ℂ} (hw : w ∈ biAnnulus) : w ≠ 0 := by
  rintro rfl
  exact absurd hw.1 (by norm_num)

/-- The open annulus `5/6 < |w| < 6/5` is the interior of the closed one. -/
theorem interior_biAnnulus : interior biAnnulus = {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5} := by
  have e : biAnnulus = closedBall (0 : ℂ) (6 / 5) ∩ (ball (0 : ℂ) (5 / 6))ᶜ := by
    ext w
    simp [biAnnulus, and_comm]
  rw [e, interior_inter, interior_closedBall _ (by norm_num), interior_compl,
    closure_ball _ (by norm_num)]
  ext w
  simp [and_comm]

/-- The closed annulus is a surface of genus zero with two circles. -/
theorem isOfType_biAnnulus : IsOfType ↥biAnnulus 0 2 0 :=
  (isOfType_holedPlane (k := 1) (q := 0) (R := 6 / 5) (by norm_num) (fun _ => 0)
      (fun _ => 5 / 6) (fun _ => by norm_num) (fun _ => by norm_num)
      fun i j hij => absurd (Subsingleton.elim i j) hij).of_homeomorph
    (Homeomorph.setCongr (by ext w; simp [biAnnulus, and_comm]))

/-- The cut annulus is compact. -/
theorem isCompact_cutAnnulus : IsCompact cutAnnulus :=
  isCompact_biAnnulus.of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm))))
    fun _ hw => ⟨hw.1, hw.2.1⟩

/-- The cut annulus is a surface of genus zero with three circles. -/
theorem isOfType_cutAnnulus : IsOfType ↥cutAnnulus 0 3 0 :=
  (isOfType_holedPlane (k := 2) (q := 0) (R := 6 / 5) (by norm_num) ![0, Complex.I]
      ![5 / 6, 1 / 10] (fun i => by fin_cases i <;> simp)
      (fun i => by fin_cases i <;> simp <;> norm_num)
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num)).of_homeomorph
    (Homeomorph.setCongr (by
      ext w
      simp [cutAnnulus, dist_eq_norm]
      tauto))

/-- The shrunk pair of pants is compact. -/
theorem isCompact_shrunkPants : IsCompact shrunkPants :=
  (isCompact_closedBall (0 : ℂ) (5 / 3)).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const ((continuous_id.add continuous_const).norm)).inter
        (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm))))
    fun _ hz => mem_closedBall_zero_iff.2 hz.1

/-- The shrunk pair of pants is a surface of genus zero with three circles. -/
theorem isOfType_shrunkPants : IsOfType ↥shrunkPants 0 3 0 :=
  (isOfType_holedPlane (k := 2) (q := 0) (R := 5 / 3) (by norm_num) ![-1, 1]
      ![3 / 5, 3 / 5] (fun i => by fin_cases i <;> simp)
      (fun i => by fin_cases i <;> simp <;> norm_num)
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp [dist_eq_norm] at hij ⊢ <;> norm_num)).of_homeomorph
    (Homeomorph.setCongr (by
      ext w
      simp [shrunkPants, dist_eq_norm]))

/-- The open disc of the cut annulus is a closed disc inside the open annulus. -/
theorem closedBall_I_subset : closedBall Complex.I (1 / 10) ⊆ interior biAnnulus := fun x hx => by
  rw [mem_closedBall, dist_eq_norm] at hx
  have h₁ := norm_add_le (x - Complex.I) Complex.I
  have h₂ := norm_sub_le x (x - Complex.I)
  norm_num at h₁ h₂
  rw [interior_biAnnulus]
  exact ⟨by linarith, by linarith⟩

/-- A closed disc is a surface of genus zero with one circle. -/
theorem isOfType_closedBall_I : IsOfType ↥(closedBall Complex.I (1 / 10)) 0 1 0 :=
  (isOfType_holedPlane (k := 0) (q := Complex.I) (R := 1 / 10) (by norm_num) ![] ![]
      (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0).of_homeomorph
    (Homeomorph.setCongr (by simp))

end BordismPresentation.Markings
