/-
A surface of genus zero as a round disc with round holes.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.Surface.TypeNormalForm
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Topology.PlanarLocalDegree
import Canon.Surface.Marking

/-!
# The planar model of a surface of genus zero

A compact oriented surface of genus zero with `k + 1` boundary circles and one marked point on
each is the disc of radius `R` with `k` round holes of radius `1/2`, whenever the centres of the
holes are symmetric in the imaginary axis and the closed holes are disjoint and inside the disc:
an orientation-preserving homeomorphism of the model onto the surface sends the lowest points of
the circles to the marked points.

The homeomorphism comes from the normal form of a surface with parametrised boundary circles.  If
it reverses orientation, it is composed with the mirror in the imaginary axis.

## Main results

* `BordismPresentation.exists_planarModel`: the model.
* `BordismPresentation.boundary_eq_iUnion_circles`: the boundary read in the model.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Metric Set Function Topology

noncomputable section

namespace BordismPresentation

open Surface

/-! ### The model in the sphere -/

/-- The plane as coordinates of the standard surface of genus zero, scaled by `R`. -/
private def sphereCoord (R : ℝ) (z : ℂ) : standard 0 :=
  stereoPlane (Complex.orthonormalBasisOneI.repr (z / (R : ℂ)))

/-- The unit circle in the two planes. -/
private theorem repr_coe_circle (w : Circle) :
    Complex.orthonormalBasisOneI.repr (w : ℂ) = circlePlane w := by
  ext i
  fin_cases i <;> simp [circlePlane, Complex.orthonormalBasisOneI_repr_apply]

private theorem isOpenEmbedding_sphereCoord {R : ℝ} (hR : 0 < R) :
    IsOpenEmbedding (sphereCoord R) :=
  isOpenEmbedding_stereoPlane.comp (((Homeomorph.mulRight₀ (R : ℂ)⁻¹ (by simpa using hR.ne')).trans
    Complex.orthonormalBasisOneI.repr.toHomeomorph).isOpenEmbedding)

private theorem sphereCoord_apply (R : ℝ) (z : ℂ) :
    sphereCoord R z = stereoPlane (Complex.orthonormalBasisOneI.repr (z / (R : ℂ))) := rfl

private theorem image_sphereCoord_closedBall {R : ℝ} (hR : 0 < R) :
    sphereCoord R '' closedBall 0 R = {q : standard 0 | (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} := by
  rw [← image_stereoPlane_closedBall]
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hR.le, div_le_one hR]
    exact mem_closedBall_zero_iff.1 hz
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(R : ℂ) * Complex.orthonormalBasisOneI.repr.symm v, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
        LinearIsometryEquiv.norm_map]
      exact mul_le_of_le_one_right hR.le (mem_closedBall_zero_iff.1 hv)
    · rw [sphereCoord_apply, mul_div_cancel_left₀ _ (by simpa using hR.ne'),
        LinearIsometryEquiv.apply_symm_apply]

/-- The disc of the sphere over the hole about `c`, its first point over the lowest one. -/
private def holeDisc (R : ℝ) (c : ℂ) (v : EuclideanSpace ℝ (Fin 2)) : standard 0 :=
  sphereCoord R (c + -Complex.I / 2 * Complex.orthonormalBasisOneI.repr.symm v)

/-- The disc of the sphere outside the plane disc, its first point over the lowest one. -/
private def outerDisc (v : EuclideanSpace ℝ (Fin 2)) : standard 0 :=
  stereoUpper (Complex.orthonormalBasisOneI.repr
    (-Complex.I * Complex.orthonormalBasisOneI.repr.symm v))

private theorem isOpenEmbedding_holeDisc {R : ℝ} (hR : 0 < R) (c : ℂ) :
    IsOpenEmbedding (holeDisc R c) :=
  (isOpenEmbedding_sphereCoord hR).comp
    ((Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.trans
      ((Homeomorph.mulLeft₀ (-Complex.I / 2) (by simp)).trans
        (Homeomorph.addLeft c))).isOpenEmbedding)

private theorem isOpenEmbedding_outerDisc : IsOpenEmbedding outerDisc :=
  isOpenEmbedding_stereoUpper.comp
    ((Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.trans
      ((Homeomorph.mulLeft₀ (-Complex.I) (by simp)).trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph)).isOpenEmbedding)

private theorem image_holeDisc (R : ℝ) (c : ℂ) (P : ℝ → Prop) :
    holeDisc R c '' {v | P ‖v‖} = sphereCoord R '' {z | P (2 * ‖z - c‖)} := by
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨_, ?_, rfl⟩
    simpa only [mem_ofPred_eq, add_sub_cancel_left, norm_mul, norm_div, norm_neg, Complex.norm_I,
      Complex.norm_ofNat, LinearIsometryEquiv.norm_map, ← mul_assoc,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using hv
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Complex.orthonormalBasisOneI.repr (2 * Complex.I * (z - c)), ?_, ?_⟩
    · simpa [norm_mul] using hz
    · simp only [holeDisc, LinearIsometryEquiv.symm_apply_apply]
      congr 1
      ring_nf
      rw [Complex.I_sq]
      ring

private theorem image_outerDisc (P : ℝ → Prop) :
    outerDisc '' {v | P ‖v‖} = stereoUpper '' {v | P ‖v‖} := by
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, by simpa only [mem_ofPred_eq, LinearIsometryEquiv.norm_map, norm_mul, norm_neg,
      Complex.norm_I, one_mul] using hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Complex.orthonormalBasisOneI.repr
      (Complex.I * Complex.orthonormalBasisOneI.repr.symm v), by
        simpa only [mem_ofPred_eq, LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_I,
          one_mul] using hv, ?_⟩
    simp only [outerDisc, LinearIsometryEquiv.symm_apply_apply]
    congr 1
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul,
      LinearIsometryEquiv.apply_symm_apply]

private theorem stereoUpper_eq_of_norm {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    stereoUpper v = stereoPlane v := by
  apply Subtype.ext
  show point₃ _ _ _ = ((stereoPlane v : standard 0) : EuclideanSpace ℝ (Fin 3))
  conv_rhs => rw [← point₃_eta (stereoPlane v : EuclideanSpace ℝ (Fin 3))]
  have h0 : (stereoPlane v : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
    simp [stereoPlane, stereo, hv]
  rw [h0, neg_zero]

/-- A holed disc is the complement of a system of open discs of the sphere. -/
private theorem exists_discs {R : ℝ} {a : Finset ℂ} (hR : 0 < R)
    (hin : ∀ z ∈ a, ‖z‖ + 1 / 2 < R) (hdisj : ∀ z ∈ a, ∀ w ∈ a, z ≠ w → 1 < ‖z - w‖) :
    ∃ E : Fin (a.card + 1) → EuclideanSpace ℝ (Fin 2) → standard 0,
      (∀ j, IsOpenEmbedding (E j)) ∧
      (Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1)) ∧
      (⋃ j, E j '' ball 0 1)ᶜ = sphereCoord R '' Planar.holedDisc R a ∧
      (∀ C ∈ Planar.circles R a, ∃ j, sphereCoord R '' C = E j '' sphere 0 1) ∧
      (∀ v ∈ Planar.vertices R a, ∃ j, sphereCoord R v = E j (circlePlane 1)) ∧
      (⋃ j, E j '' sphere 0 1) =
        sphereCoord R '' (Planar.holedDisc R a \ Planar.openHoledDisc R a) := by
  classical
  have hR0 : (R : ℂ) ≠ 0 := by simpa using hR.ne'
  have hinj := (isOpenEmbedding_sphereCoord hR).injective
  let c : Fin a.card → ℂ := fun i => a.equivFin.symm i
  have hc : ∀ i, c i ∈ a := fun i => (a.equivFin.symm i).2
  have hcs : ∀ z ∈ a, ∃ i, c i = z := fun z hz => ⟨a.equivFin ⟨z, hz⟩, by simp [c]⟩
  let E : Fin (a.card + 1) → EuclideanSpace ℝ (Fin 2) → standard 0 :=
    Fin.lastCases (motive := fun _ => EuclideanSpace ℝ (Fin 2) → standard 0) outerDisc
      (fun i => holeDisc R (c i))
  have hEl : E (Fin.last _) = outerDisc := Fin.lastCases_last
  have hEc : ∀ i : Fin a.card, E i.castSucc = holeDisc R (c i) := fun i =>
    Fin.lastCases_castSucc i
  -- the holes in the coordinate
  have hball : ∀ x, holeDisc R x '' ball 0 1 = sphereCoord R '' ball x (1 / 2) := fun x => by
    rw [ball_zero_eq, image_holeDisc R x (· < 1)]
    congr 1
    ext z
    simp [dist_eq_norm]
    constructor <;> intro h <;> linarith
  have hcball : ∀ x, holeDisc R x '' closedBall 0 1 = sphereCoord R '' closedBall x (1 / 2) :=
    fun x => by
    rw [closedBall_zero_eq, image_holeDisc R x (· ≤ 1)]
    congr 1
    ext z
    simp [dist_eq_norm]
    constructor <;> intro h <;> linarith
  have hsph : ∀ x, holeDisc R x '' sphere 0 1 = sphereCoord R '' sphere x (1 / 2) := fun x => by
    rw [sphere_zero_eq, image_holeDisc R x (· = 1)]
    congr 1
    ext z
    simp
    constructor <;> intro h <;> linarith
  have hout : outerDisc '' sphere 0 1 = sphereCoord R '' sphere 0 R := by
    rw [sphere_zero_eq, image_outerDisc (· = 1)]
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(R : ℂ) * Complex.orthonormalBasisOneI.repr.symm v, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
          LinearIsometryEquiv.norm_map, show ‖v‖ = 1 from hv, mul_one]
      · rw [sphereCoord_apply, mul_div_cancel_left₀ _ hR0, LinearIsometryEquiv.apply_symm_apply,
          stereoUpper_eq_of_norm hv]
    · rintro ⟨z, hz, rfl⟩
      have h1 : ‖Complex.orthonormalBasisOneI.repr (z / (R : ℂ))‖ = 1 := by
        simp_all [abs_of_pos hR, hR.ne']
      exact ⟨_, h1, stereoUpper_eq_of_norm h1⟩
  have hlow : ∀ i, holeDisc R (c i) '' closedBall 0 1 ⊆
      {q : standard 0 | (q : EuclideanSpace ℝ (Fin 3)) 2 < 0} := fun i => by
    rw [hcball, ← image_stereoPlane_ball]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hR.le, div_lt_one hR]
    have h1 := hin _ (hc i)
    have h2 := norm_le_norm_add_norm_sub' z (c i)
    have h3 : ‖z - c i‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using hz
    linarith
  have hup : outerDisc '' closedBall 0 1 ⊆
      {q : standard 0 | 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2} := by
    rw [closedBall_zero_eq, image_outerDisc (· ≤ 1), ← closedBall_zero_eq,
      image_stereoUpper_closedBall]
  refine ⟨E, fun j => ?_, fun i j hij => ?_, ?_, ?_, ?_, ?_⟩
  · cases j using Fin.lastCases with
    | last => rw [hEl]; exact isOpenEmbedding_outerDisc
    | cast i => rw [hEc]; exact isOpenEmbedding_holeDisc hR _
  · cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j =>
        rw [hEl, hEc]
        exact disjoint_left.2 fun q h h' => by
          have h1 : 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2 := hup h
          have h2 : (q : EuclideanSpace ℝ (Fin 3)) 2 < 0 := hlow j h'
          linarith
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        rw [hEl, hEc]
        exact disjoint_left.2 fun q h h' => by
          have h1 : 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2 := hup h'
          have h2 : (q : EuclideanSpace ℝ (Fin 3)) 2 < 0 := hlow i h
          linarith
      | cast j =>
        rw [hEc, hEc, hcball, hcball, disjoint_image_iff hinj]
        have hne : c i ≠ c j := fun h =>
          hij (congrArg _ (a.equivFin.symm.injective (Subtype.ext h)))
        exact closedBall_disjoint_closedBall (by
          rw [dist_eq_norm]; linarith [hdisj _ (hc i) _ (hc j) hne])
  · have hupper : E (Fin.last _) '' ball 0 1 = (sphereCoord R '' closedBall 0 R)ᶜ := by
      rw [hEl, ball_zero_eq, image_outerDisc (· < 1), ← ball_zero_eq, image_stereoUpper_ball,
        image_sphereCoord_closedBall hR]
      ext q
      simp
    ext q
    constructor
    · intro hq
      simp only [mem_compl_iff, mem_iUnion, not_exists] at hq
      obtain ⟨z, hz, rfl⟩ := not_not.1 (hupper ▸ hq (Fin.last _))
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      simp only [mem_iUnion, not_exists]
      intro w hw hzw
      obtain ⟨i, rfl⟩ := hcs w hw
      exact hq i.castSucc (by rw [hEc, hball]; exact mem_image_of_mem _ hzw)
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      intro j
      cases j using Fin.lastCases with
      | last => rw [hupper]; exact not_not.2 (mem_image_of_mem _ hz)
      | cast i =>
        rw [hEc, hball, hinj.mem_set_image]
        exact fun h => hz' (mem_iUnion₂.2 ⟨_, hc i, h⟩)
  · rintro C (rfl | ⟨z, hz, rfl⟩)
    · exact ⟨Fin.last _, by rw [hEl, hout]⟩
    · obtain ⟨i, rfl⟩ := hcs z hz
      exact ⟨i.castSucc, by rw [hEc, hsph]⟩
  · rintro v (rfl | ⟨z, hz, rfl⟩)
    · refine ⟨Fin.last _, ?_⟩
      simp only [hEl, outerDisc, ← repr_coe_circle, Circle.coe_one,
        LinearIsometryEquiv.symm_apply_apply, mul_one]
      rw [stereoUpper_eq_of_norm (by simp), sphereCoord_apply]
      congr 2
      field_simp
    · obtain ⟨i, rfl⟩ := hcs z hz
      refine ⟨i.castSucc, ?_⟩
      simp only [hEc, holeDisc, ← repr_coe_circle, Circle.coe_one,
        LinearIsometryEquiv.symm_apply_apply, mul_one]
      congr 1
      ring
  · refine subset_antisymm (iUnion_subset fun j => ?_) ?_
    · cases j using Fin.lastCases with
      | last =>
        rw [hEl, hout]
        refine image_mono fun z hz => ⟨⟨sphere_subset_closedBall hz, ?_⟩, fun h => ?_⟩
        · simp only [mem_iUnion, not_exists]
          intro w hw hzw
          have h1 := norm_le_norm_add_norm_sub' z w
          rw [mem_sphere_zero_iff_norm] at hz
          rw [mem_ball, dist_eq_norm] at hzw
          linarith [hin w hw]
        · exact (mem_ball_zero_iff.1 h.1).ne (mem_sphere_zero_iff_norm.1 hz)
      | cast i =>
        rw [hEc, hsph]
        refine image_mono fun z hz => ⟨⟨?_, ?_⟩, fun h => ?_⟩
        · rw [mem_closedBall_zero_iff]
          have h1 := norm_le_norm_add_norm_sub' z (c i)
          rw [mem_sphere, dist_eq_norm] at hz
          linarith [hin _ (hc i)]
        · simp only [mem_iUnion, not_exists]
          intro w hw hzw
          rcases eq_or_ne w (c i) with rfl | hne
          · exact (mem_ball.1 hzw).ne (mem_sphere.1 hz)
          · have h1 := dist_triangle_left w (c i) z
            rw [mem_sphere] at hz
            rw [mem_ball] at hzw
            rw [dist_eq_norm w (c i)] at h1
            linarith [hdisj w hw _ (hc i) hne]
        · exact h.2 (mem_iUnion₂.2 ⟨_, hc i, sphere_subset_closedBall hz⟩)
    · rintro _ ⟨z, ⟨⟨hz, hz'⟩, hzo⟩, rfl⟩
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
      · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1
          (not_not.1 fun h => hzo ⟨mem_ball_zero_iff.2 hlt, h⟩)
        obtain ⟨i, rfl⟩ := hcs w hw
        refine mem_iUnion.2 ⟨i.castSucc, ?_⟩
        rw [hEc, hsph]
        refine mem_image_of_mem _ (le_antisymm (mem_closedBall.1 hzw) (not_lt.1 fun h => ?_))
        exact hz' (mem_iUnion₂.2 ⟨_, hc i, h⟩)
      · refine mem_iUnion.2 ⟨Fin.last _, ?_⟩
        rw [hEl, hout]
        exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 heq)
where
  ball_zero_eq : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 = {v | (· < 1) ‖v‖} := by ext; simp
  closedBall_zero_eq : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = {v | (· ≤ 1) ‖v‖} := by
    ext; simp
  sphere_zero_eq : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 = {v | (· = 1) ‖v‖} := by ext; simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [FiniteDimensional ℝ E] in
/-- The normal form of an e-surface: a homeomorphism onto a prescribed complement of discs sends
each marked point to the first point of its circle. -/
private theorem exists_homeomorph_marked (X : ESurface I S) {n : ℕ} (hS : IsOfType S 0 n 0)
    {D : Fin n → EuclideanSpace ℝ (Fin 2) → standard 0} (hD : ∀ j, IsOpenEmbedding (D j))
    (hDd : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) :
    ∃ F : S ≃ₜ ↥(⋃ j, D j '' ball 0 1)ᶜ,
      (∀ x, x ∈ I.boundary S ↔ (F x : standard 0) ∈ ⋃ j, D j '' sphere 0 1) ∧
      (∀ j, IsBoundaryCircle I (F ⁻¹' (Subtype.val ⁻¹' (D j '' sphere 0 1)))) ∧
      ∀ j x, (F x : standard 0) = D j (circlePlane 1) → x ∈ X.markedPoints := by
  classical
  have hMp : ∀ x : standard 0, IsPlanarAt x := fun x => StandardModel.exists_chart 0 x
  have hbd : ∀ (F : S ≃ₜ ↥(⋃ j, D j '' ball 0 1)ᶜ) x,
      x ∈ I.boundary S ↔ (F x : standard 0) ∈ ⋃ j, D j '' sphere 0 1 := fun F x => by
    rw [boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two, mem_ofPred_eq,
      ← isPlanarAt_homeomorph_iff F,
      not_isPlanarAt_compl_iUnion_iff hMp (fun j => (hD j).continuous)]
  have hcl : ∀ j, IsClosed (D j '' sphere 0 1) := fun j =>
    ((isCompact_sphere 0 1).image (hD j).continuous).isClosed
  have hsd : Pairwise (Disjoint on fun j => D j '' sphere 0 1) := fun i j hij =>
    (hDd hij).mono (image_mono sphere_subset_closedBall) (image_mono sphere_subset_closedBall)
  have hsc : ∀ j, D j '' sphere 0 1 ⊆ (⋃ j, D j '' ball 0 1)ᶜ := fun j => by
    have h := circles_subset_compl_discs D ∅ (fun j => (hD j).injective) hDd
      (fun j => disjoint_empty _)
    rw [union_empty] at h
    exact (subset_iUnion (fun j => D j '' sphere 0 1) j).trans h
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank]
    simp
  -- a first homeomorphism, without parametrisations
  obtain ⟨F₀, -, -⟩ := IsOfType.exists_homeomorph_compl_discs_of_circles (k := 0) (m := n)
    (by rwa [Nat.zero_add]) (γ := fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) ⟨Homeomorph.refl (standard 0)⟩
    (E := D ∘ Fin.cast (Nat.zero_add n)) (fun j => hD _)
    (fun i j hij => hDd ((Fin.cast_injective _).ne hij))
  have hre : (⋃ j, (D ∘ Fin.cast (Nat.zero_add n)) j '' ball 0 1) = ⋃ j, D j '' ball 0 1 :=
    (finCongr (Nat.zero_add n)).surjective.iUnion_comp (g := fun j => D j '' ball 0 1)
  let F₁ : S ≃ₜ ↥(⋃ j, D j '' ball 0 1)ᶜ := F₀.trans (Homeomorph.setCongr (by rw [hre]))
  -- each of its circles is a boundary component
  have hcomp : ∀ (F : S ≃ₜ ↥(⋃ j, D j '' ball 0 1)ᶜ) (j) (x : S),
      (F x : standard 0) ∈ D j '' sphere 0 1 →
        connectedComponentIn (I.boundary S) x =
          F ⁻¹' (Subtype.val ⁻¹' (D j '' sphere 0 1)) := by
    intro F j x hx
    have hxb : x ∈ I.boundary S := (hbd F x).2 (mem_iUnion.2 ⟨j, hx⟩)
    refine subset_antisymm ?_ ?_
    · have h := FinitePieces.subset_of_inter_nonempty hcl hsd
        ((isPreconnected_connectedComponentIn (F := I.boundary S) (x := x)).image
          (fun y => (F y : standard 0)) (continuous_subtype_val.comp F.continuous).continuousOn)
        (by
          rintro _ ⟨y, hy, rfl⟩
          exact (hbd F y).1 (connectedComponentIn_subset _ _ hy))
        ⟨_, mem_image_of_mem _ (mem_connectedComponentIn hxb), hx⟩
      exact fun y hy => h (mem_image_of_mem (fun y => (F y : standard 0)) hy)
    · refine IsPreconnected.subset_connectedComponentIn ?_ hx
        fun y hy => (hbd F y).2 (mem_iUnion.2 ⟨j, hy⟩)
      refine F.isPreconnected_preimage.2 ?_
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (hsc j)]
      exact ((isConnected_sphere hrank 0 zero_le_one).image _
        (hD j).continuous.continuousOn).isPreconnected
  have hcircle : ∀ (F : S ≃ₜ ↥(⋃ j, D j '' ball 0 1)ᶜ) (j),
      IsBoundaryCircle I (F ⁻¹' (Subtype.val ⁻¹' (D j '' sphere 0 1))) := by
    intro F j
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 2)))).2
      zero_le_one
    set x : S := F.symm ⟨D j v, hsc j (mem_image_of_mem _ hv)⟩
    have hx : (F x : standard 0) ∈ D j '' sphere 0 1 := by
      rw [F.apply_symm_apply]
      exact mem_image_of_mem _ hv
    exact ⟨x, (hbd F x).2 (mem_iUnion.2 ⟨j, hx⟩), (hcomp F j x hx).symm⟩
  -- parametrise the circles from their marked points
  have hp : ∀ j, ∃ w : Circle, ∀ x : S,
      (F₁ x : standard 0) = D j (circlePlane w) → x ∈ X.markedPoints := by
    intro j
    obtain ⟨y, hy, hyc⟩ := hcircle F₁ j
    obtain ⟨p, ⟨hp1, hp2⟩, -⟩ := X.existsUnique_markedPoint y hy
    rw [← hyc] at hp2
    obtain ⟨v, hv, hvp⟩ := hp2
    obtain ⟨w, rfl⟩ : v ∈ range circlePlane := by rwa [range_circlePlane]
    refine ⟨w, fun x hx => ?_⟩
    rwa [show x = p from F₁.injective (Subtype.ext (hx.trans hvp))]
  choose w hw using hp
  let γ : Fin n → Circle → S := fun j z =>
    F₁.symm ⟨D j (circlePlane (w j * z)),
      hsc j ⟨_, mem_sphere_zero_iff_norm.2 (norm_circlePlane _), rfl⟩⟩
  have hγv : ∀ j z, (F₁ (γ j z) : standard 0) = D j (circlePlane (w j * z)) := fun j z => by
    simp [γ]
  obtain ⟨F, ε, hF⟩ := IsOfType.exists_homeomorph_compl_discs_of_circles (k := n) (m := 0)
    hS (γ := γ)
    (fun j => F₁.symm.continuous.comp (Continuous.subtype_mk
      ((hD j).continuous.comp (continuous_circlePlane.comp (continuous_const.mul continuous_id)))
      _))
    (fun j z z' h => mul_left_cancel (injective_circlePlane ((hD j).injective
      (by rw [← hγv, ← hγv, h]))))
    (fun j z => by
      have h := (hbd F₁ (γ j z)).2 (mem_iUnion.2 ⟨j, by
        rw [hγv]; exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_circlePlane _), rfl⟩⟩)
      rwa [boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two] at h)
    (fun i j hij => disjoint_left.2 (by
      rintro _ ⟨z, rfl⟩ ⟨z', h⟩
      have hij' : Disjoint (D i '' sphere 0 1) (D j '' sphere 0 1) := hsd hij
      refine absurd (a := (F₁ (γ i z) : standard 0) ∈ D j '' sphere 0 1) ?_
        (Set.disjoint_left.1 hij' ?_)
      · rw [← h, hγv]; exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_circlePlane _), rfl⟩
      · rw [hγv]; exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_circlePlane _), rfl⟩))
    ⟨Homeomorph.refl (standard 0)⟩ (E := D) hD hDd
  refine ⟨F, hbd F, hcircle F, fun j x hx => ?_⟩
  refine hw j x ?_
  have h := hF j 1
  rw [one_zpow] at h
  simp only [Fin.castAdd_zero, Fin.cast_eq_self] at h
  rw [show x = γ j 1 from F.injective (Subtype.ext (hx.trans h.symm)), hγv, mul_one]

/-! ### The model -/

/-- The mirror in the imaginary axis carries a symmetric holed disc, its interior, its circles
and their lowest points onto themselves. -/
private theorem mirror_symmetric {R : ℝ} {a : Finset ℂ} (hsymm : ∀ z ∈ a, -conj z ∈ a) :
    (∀ z, -conj z ∈ Planar.holedDisc R a ↔ z ∈ Planar.holedDisc R a) ∧
      (∀ z, -conj z ∈ Planar.openHoledDisc R a ↔ z ∈ Planar.openHoledDisc R a) ∧
      (∀ C ∈ Planar.circles R a, (fun z => -conj z) '' C ∈ Planar.circles R a) ∧
      ∀ v ∈ Planar.vertices R a, -conj v ∈ Planar.vertices R a := by
  have hM : ∀ z : ℂ, -conj (-conj z) = z := fun z => by simp
  have hd : ∀ z w : ℂ, dist (-conj z) w = dist z (-conj w) := fun z w => by
    rw [dist_eq_norm, dist_eq_norm, ← Complex.norm_conj (z - -conj w), ← norm_neg]
    congr 1
    simp
    ring
  refine ⟨fun z => ?_, fun z => ?_, ?_, ?_⟩
  · simp only [Planar.holedDisc, mem_sdiff, mem_closedBall_zero_iff, norm_neg, Complex.norm_conj,
      mem_iUnion, mem_ball, hd, exists_prop]
    refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩ <;> rintro ⟨w, hw, h⟩
    · exact ⟨_, hsymm w hw, h⟩
    · exact ⟨_, hsymm w hw, by rwa [hM]⟩
  · simp only [Planar.openHoledDisc, mem_sdiff, mem_ball_zero_iff, norm_neg, Complex.norm_conj,
      mem_iUnion, mem_closedBall, hd, exists_prop]
    refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩ <;> rintro ⟨w, hw, h⟩
    · exact ⟨_, hsymm w hw, h⟩
    · exact ⟨_, hsymm w hw, by rwa [hM]⟩
  · have himg : ∀ (x : ℂ) (r : ℝ), (fun z => -conj z) '' sphere x r = sphere (-conj x) r :=
        fun x r => by
      ext q
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_sphere, hd, hM]
        exact hz
      · intro hq
        exact ⟨-conj q, by rwa [mem_sphere, hd], hM q⟩
    rintro C (rfl | ⟨x, hx, rfl⟩)
    · exact Or.inl (by rw [himg]; simp)
    · exact Or.inr ⟨_, hsymm x hx, (himg x _).symm⟩
  · rintro v (rfl | ⟨x, hx, rfl⟩)
    · exact Or.inl (by simp)
    · refine Or.inr ⟨_, hsymm x hx, ?_⟩
      simp only [map_sub, map_div₀, Complex.conj_I, map_ofNat]
      ring

/-- **The planar model.**  A compact oriented surface of genus zero with one boundary circle more
than the symmetric set `a` has elements is the disc of radius `R` with holes about `a`: a map
bijective and continuous on the model carries the circles onto boundary circles, the boundary
onto the boundary, the lowest points to marked points, and preserves orientation inside. -/
theorem exists_planarModel [T2Space S] (X : ESurface I S) {R : ℝ} {a : Finset ℂ} (hR : 0 < R)
    (hin : ∀ z ∈ a, ‖z‖ + 1 / 2 < R) (hdisj : ∀ z ∈ a, ∀ w ∈ a, z ≠ w → 1 < ‖z - w‖)
    (hsymm : ∀ z ∈ a, -conj z ∈ a) (hS : IsOfType S 0 (a.card + 1) 0) :
    ∃ ψ : ℂ → S, ContinuousOn ψ (Planar.holedDisc R a) ∧
      BijOn ψ (Planar.holedDisc R a) univ ∧
      (∀ z ∈ Planar.holedDisc R a, ψ z ∈ I.boundary S ↔ z ∉ Planar.openHoledDisc R a) ∧
      (∀ C ∈ Planar.circles R a, IsBoundaryCircle I (ψ '' C)) ∧
      MapsTo ψ (Planar.vertices R a) X.markedPoints ∧
      ∀ z ∈ Planar.openHoledDisc R a, PreservesOrientationAt X.orientation ψ z := by
  classical
  obtain ⟨D, hD, hDd, hcompl, hcirc, hvert, hbdry⟩ := exists_discs hR hin hdisj
  obtain ⟨F, hFb, hFc, hFm⟩ := exists_homeomorph_marked X hS hD hDd
  have hinj := (isOpenEmbedding_sphereCoord hR).injective
  obtain ⟨x₀⟩ := hS.nonempty
  let ψ : ℂ → S := fun z =>
    if h : sphereCoord R z ∈ (⋃ j, D j '' ball 0 1)ᶜ then F.symm ⟨_, h⟩ else x₀
  have hψv : ∀ z ∈ Planar.holedDisc R a, (F (ψ z) : standard 0) = sphereCoord R z := fun z hz => by
    have h : sphereCoord R z ∈ (⋃ j, D j '' ball 0 1)ᶜ := hcompl ▸ mem_image_of_mem _ hz
    simp only [ψ, dif_pos h, F.apply_symm_apply]
  have hsub : Planar.openHoledDisc R a ⊆ Planar.holedDisc R a :=
    sdiff_subset_sdiff ball_subset_closedBall (iUnion₂_mono fun w _ => ball_subset_closedBall)
  have hcs : ∀ C ∈ Planar.circles R a, C ⊆ Planar.holedDisc R a := fun C hC z hz => by
    obtain ⟨j, hj⟩ := hcirc C hC
    obtain ⟨z', ⟨hz', -⟩, e⟩ := hbdry ▸ mem_iUnion.2 ⟨j, hj ▸ mem_image_of_mem _ hz⟩
    rwa [← hinj e]
  have hvs : ∀ v ∈ Planar.vertices R a, v ∈ Planar.holedDisc R a := fun v hv => by
    obtain ⟨j, hj⟩ := hvert v hv
    have h : sphereCoord R v ∈ D j '' sphere 0 1 :=
      hj ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (norm_circlePlane 1))
    obtain ⟨z', ⟨hz', -⟩, e⟩ := hbdry ▸ mem_iUnion.2 ⟨j, h⟩
    rwa [← hinj e]
  have hc : ContinuousOn ψ (Planar.holedDisc R a) := by
    rw [F.isInducing.continuousOn_iff, Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (isOpenEmbedding_sphereCoord hR).continuous.continuousOn.congr hψv
  have hb : BijOn ψ (Planar.holedDisc R a) univ := by
    refine ⟨mapsTo_univ _ _, fun z hz w hw e => hinj ?_, fun x _ => ?_⟩
    · rw [← hψv z hz, ← hψv w hw, e]
    · have hx : (F x : standard 0) ∈ sphereCoord R '' Planar.holedDisc R a := by
        rw [← hcompl]; exact (F x).2
      obtain ⟨z, hz, e⟩ := hx
      exact ⟨z, hz, F.injective (Subtype.ext ((hψv z hz).trans e))⟩
  have hbd : ∀ z ∈ Planar.holedDisc R a,
      ψ z ∈ I.boundary S ↔ z ∉ Planar.openHoledDisc R a := fun z hz => by
    rw [hFb, hψv z hz, hbdry, hinj.mem_set_image, mem_sdiff]
    exact and_iff_right hz
  have hC : ∀ C ∈ Planar.circles R a, IsBoundaryCircle I (ψ '' C) := fun C hC => by
    obtain ⟨j, hj⟩ := hcirc C hC
    convert hFc j using 1
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      show (F (ψ z) : standard 0) ∈ D j '' sphere 0 1
      rw [hψv z (hcs C hC hz), ← hj]
      exact mem_image_of_mem _ hz
    · intro hx
      obtain ⟨z, hz, e⟩ := hj.symm ▸ hx
      exact ⟨z, hz, F.injective (Subtype.ext ((hψv z (hcs C hC hz)).trans e))⟩
  have hv : MapsTo ψ (Planar.vertices R a) X.markedPoints := fun v hv => by
    obtain ⟨j, hj⟩ := hvert v hv
    exact hFm j _ ((hψv v (hvs v hv)).trans hj)
  have hopen : IsOpen (Planar.openHoledDisc R a) :=
    isOpen_ball.sdiff ((a.finite_toSet.isClosed_biUnion fun w _ => isClosed_closedBall))
  have hcirc' : IsPreconnected (Planar.openHoledDisc R a) := by
    have : ConnectedSpace (I.interior S) := (hS.interior I X.finrank_eq_two).connectedSpace
    have hI : IsPreconnected (I.interior S) :=
      (isConnected_iff_connectedSpace.2 this).isPreconnected
    have him : sphereCoord R '' Planar.openHoledDisc R a =
        (fun x => (F x : standard 0)) '' I.interior S := by
      ext q
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨ψ z, ?_, hψv z (hsub hz)⟩
        rw [← ModelWithCorners.compl_boundary, mem_compl_iff, hbd z (hsub hz), not_not]
        exact hz
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hb.surjOn (mem_univ x)
        refine ⟨z, ?_, (hψv z hz).symm⟩
        rwa [← ModelWithCorners.compl_boundary, mem_compl_iff, hbd z hz, not_not] at hx
    rw [← (isOpenEmbedding_sphereCoord hR).isInducing.isPreconnected_image, him]
    exact hI.image _ (continuous_subtype_val.comp F.continuous).continuousOn
  -- choose the sign
  rcases (Planar.openHoledDisc R a).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
  · exact ⟨ψ, hc, hb, hbd, hC, hv, by simp [he]⟩
  rcases preservesOrientationAt_or_conj X.finrank_eq_two X.orientation hopen (hc.mono hsub)
    (hb.injOn.mono hsub) hz₀ with h | h
  · exact ⟨ψ, hc, hb, hbd, hC, hv, fun z hz => preservesOrientationAt_of_isPreconnected
      X.finrank_eq_two hopen (hc.mono hsub) (hb.injOn.mono hsub) hcirc' Subset.rfl hz₀ h hz⟩
  obtain ⟨m1, m2, m3, m4⟩ := mirror_symmetric (R := R) hsymm
  let φ : ℂ → S := fun z => ψ (-conj z)
  have hM : ∀ z : ℂ, -conj (-conj z) = z := fun z => by simp
  have hφc : ContinuousOn φ (Planar.holedDisc R a) :=
    hc.comp Complex.continuous_conj.neg.continuousOn fun z hz => (m1 z).2 hz
  have hφb : BijOn φ (Planar.holedDisc R a) univ :=
    hb.comp ⟨fun z hz => (m1 z).2 hz,
      fun z _ w _ e => (starRingEnd ℂ).injective (neg_injective e),
      fun z hz => ⟨-conj z, (m1 z).2 hz, hM z⟩⟩
  have hφo : PreservesOrientationAt X.orientation φ (-conj z₀) := by
    have hn : IsOrientationPreservingAt (fun w : ℂ => -w) (-conj z₀) :=
      Complex.isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_id _).neg (by norm_num)
        (Filter.Eventually.of_forall fun _ => continuous_neg.continuousAt)
    have h' : PreservesOrientationAt X.orientation (ψ ∘ conj) (-(-conj z₀)) := by
      rwa [neg_neg]
    refine (h'.comp_right (g := fun w : ℂ => -w) hn).congr ?_
    exact Filter.Eventually.of_forall fun w => by simp [φ]
  refine ⟨φ, hφc, hφb, fun z hz => (hbd _ ((m1 z).2 hz)).trans (not_congr (m2 z)),
    fun C hC' => ?_, fun v hv' => hv (m4 v hv'), fun z hz => ?_⟩
  · rw [show φ '' C = ψ '' ((fun z => -conj z) '' C) from (image_image _ _ _).symm]
    exact hC _ (m3 C hC')
  · exact preservesOrientationAt_of_isPreconnected X.finrank_eq_two hopen (hφc.mono hsub)
      (hφb.injOn.mono hsub) hcirc' Subset.rfl ((m2 z₀).2 hz₀) hφo hz

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- In a planar model the boundary of the surface consists of the images of the circles. -/
theorem boundary_eq_iUnion_circles {R : ℝ} {a : Finset ℂ} {ψ : ℂ → S}
    (hb : BijOn ψ (Planar.holedDisc R a) univ)
    (hbd : ∀ z ∈ Planar.holedDisc R a, ψ z ∈ I.boundary S ↔ z ∉ Planar.openHoledDisc R a)
    (hC : ∀ C ∈ Planar.circles R a, IsBoundaryCircle I (ψ '' C)) :
    I.boundary S = ⋃ C ∈ Planar.circles R a, ψ '' C := by
  refine subset_antisymm (fun x hx => ?_) (iUnion₂_subset fun C h => ?_)
  · obtain ⟨z, hz, rfl⟩ := hb.surjOn (mem_univ x)
    have h := (hbd z hz).1 hx
    rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with hlt | heq
    · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (not_not.1 fun h' => h ⟨mem_ball_zero_iff.2 hlt, h'⟩)
      exact mem_iUnion₂.2 ⟨_, Or.inr ⟨w, hw, rfl⟩, mem_image_of_mem _ (le_antisymm
        (mem_closedBall.1 hzw) (not_lt.1 fun h' => hz.2 (mem_iUnion₂.2 ⟨w, hw, h'⟩)))⟩
    · exact mem_iUnion₂.2 ⟨_, Or.inl rfl, mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 heq)⟩
  · obtain ⟨x, -, e⟩ := hC C h
    exact e ▸ connectedComponentIn_subset _ _

end BordismPresentation
