/-
The cap which closes a connected sum of a plane and a sphere at the puncture.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.Shrink
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.PlaneChart

/-!
# The cap at the puncture

In stereographic coordinates about a point `o` of the sphere, inversion in a circle is a linear
map of the coordinates about the antipode.  So a plane punctured at `0`, sent into the sphere by
an inversion, extends smoothly over `0` by the antipode.

## Main results

* `DiscEmbedding.planeChart_zero`: the chart is centred at its point.
* `DiscEmbedding.exists_capMap`: the extension.
-/

open Set Function Metric HandleCalculus.Wall
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace DiscEmbedding

/-- The sphere chart as an explicit map into space. -/
theorem exists_planeChart_eq (o : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ ν : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (o : EuclideanSpace ℝ (Fin 3)))ᗮ, ∀ z : ℂ,
      (planeChart o z : EuclideanSpace ℝ (Fin 3)) =
        (‖z‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (ν z : EuclideanSpace ℝ (Fin 3)) +
          (‖z‖ ^ 2 + 4)⁻¹ • (4 - ‖z‖ ^ 2) • (o : EuclideanSpace ℝ (Fin 3)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-o))).repr
  have hspan : (ℝ ∙ ((-o : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)))ᗮ = (ℝ ∙ (o : EuclideanSpace ℝ (Fin 3)))ᗮ := by
    rw [coe_neg_sphere, ← neg_singleton, Submodule.span_neg]
  refine ⟨(toPlane.trans U.symm).trans (LinearIsometryEquiv.ofEq _ _ hspan), fun z => ?_⟩
  have hn : ‖(U.symm (toPlane z) : EuclideanSpace ℝ (Fin 3))‖ = ‖z‖ := by
    rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  change ((stereographic' 2 (-o)).symm (toPlane z) : EuclideanSpace ℝ (Fin 3)) = _
  rw [stereographic'_symm_apply]
  dsimp only
  change (‖(U.symm (toPlane z) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + 4)⁻¹ • (4 : ℝ) •
      (U.symm (toPlane z) : EuclideanSpace ℝ (Fin 3)) +
    (‖(U.symm (toPlane z) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + 4)⁻¹ •
      (‖(U.symm (toPlane z) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 - 4) •
        (-(o : EuclideanSpace ℝ (Fin 3))) = _
  rw [hn, smul_neg (_ - _ : ℝ), ← neg_smul, neg_sub]
  rfl

/-- The chart is centred at its point. -/
theorem planeChart_zero (o : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : planeChart o 0 = o := by
  obtain ⟨ν, hν⟩ := exists_planeChart_eq o
  refine Subtype.ext ?_
  rw [hν]
  simp [smul_smul]

/-- A coordinate of the sphere about a point is one about the antipode after inversion. -/
theorem exists_planeChart_neg (o : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z : ℂ, z ≠ 0 →
      planeChart (-o) ((4 / ‖z‖ ^ 2) • L z) = planeChart o z := by
  obtain ⟨ν, hν⟩ := exists_planeChart_eq o
  obtain ⟨η, hη⟩ := exists_planeChart_eq (-o)
  have hspan : (ℝ ∙ (o : EuclideanSpace ℝ (Fin 3)))ᗮ =
      (ℝ ∙ ((-o : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)))ᗮ := by
    rw [coe_neg_sphere, ← neg_singleton, Submodule.span_neg]
  refine ⟨(ν.trans (LinearIsometryEquiv.ofEq _ _ hspan)).trans η.symm, fun z hz => Subtype.ext ?_⟩
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [hη, hν, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by positivity),
    map_smul, LinearIsometryEquiv.trans_apply, η.apply_symm_apply, LinearIsometryEquiv.trans_apply,
    Submodule.coe_smul, LinearIsometryEquiv.coe_ofEq_apply, coe_neg_sphere]
  have h1 : ((4 / ‖z‖ ^ 2 * ‖z‖) ^ 2 + 4)⁻¹ * 4 * (4 / ‖z‖ ^ 2) = (‖z‖ ^ 2 + 4)⁻¹ * 4 := by
    field_simp
    ring
  have h2 : ((4 / ‖z‖ ^ 2 * ‖z‖) ^ 2 + 4)⁻¹ * (4 - (4 / ‖z‖ ^ 2 * ‖z‖) ^ 2) * -1 =
      (‖z‖ ^ 2 + 4)⁻¹ * (4 - ‖z‖ ^ 2) := by
    field_simp
    ring
  simp only [smul_smul, ← neg_one_smul ℝ (o : EuclideanSpace ℝ (Fin 3))]
  simp only [← mul_assoc, h1, h2]

/-- **The cap.**  An inversion followed by the chart about `o` extends over `0` by a linear map
followed by the chart about `-o`. -/
theorem exists_capMap (o : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {c : ℝ} (hc : 0 < c)
    {κ : ℂ → ℂ} (hκ : (∀ x : ℂ, κ x = (c : ℂ) / x) ∨ ∀ x : ℂ, κ x = (c : ℂ) / conj x) :
    ∃ μ : ℂ ≃L[ℝ] ℂ, (∀ x : ℂ, x ≠ 0 → planeChart (-o) (μ x) = planeChart o (κ x)) ∧
      ∀ r > (0 : ℝ),
        BijOn (fun x => planeChart (-o) (μ x)) (ball 0 r)
          (planeChart o '' closedBall 0 (c / r))ᶜ := by
  obtain ⟨L, hL⟩ := exists_planeChart_neg o
  obtain ⟨S, hS⟩ : ∃ S : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ x : ℂ, x ≠ 0 → κ x = (c / ‖x‖ ^ 2) • S x := by
    rcases hκ with h | h
    · refine ⟨Complex.conjLIE, fun x hx => ?_⟩
      rw [h, Complex.conjLIE_apply, Complex.real_smul, eq_comm, eq_div_iff hx, mul_assoc,
        mul_comm (conj x), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      field_simp [norm_ne_zero_iff.2 hx]
    · refine ⟨LinearIsometryEquiv.refl ℝ ℂ, fun x hx => ?_⟩
      rw [h, LinearIsometryEquiv.coe_refl, id_eq, Complex.real_smul, eq_comm,
        eq_div_iff ((map_ne_zero _).2 hx), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      field_simp [norm_ne_zero_iff.2 hx]
  let μ : ℂ ≃L[ℝ] ℂ := (S.trans L).toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (4 / c : ℝ) (by positivity)))
  have hμ : ∀ x, μ x = (4 / c) • L (S x) := fun x => rfl
  have key : ∀ x : ℂ, x ≠ 0 → planeChart (-o) (μ x) = planeChart o (κ x) := fun x hx => by
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hx' : κ x ≠ 0 := by
      rw [hS x hx]
      exact smul_ne_zero (by positivity) ((S.map_eq_zero_iff).not.2 hx)
    rw [← hL _ hx', hS x hx, hμ, map_smul, smul_smul, norm_smul, LinearIsometryEquiv.norm_map,
      Real.norm_of_nonneg (by positivity : 0 ≤ c / ‖x‖ ^ 2)]
    congr 2
    field_simp
  have hnorm : ∀ x : ℂ, x ≠ 0 → ‖κ x‖ = c / ‖x‖ := fun x hx => by
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    rw [hS x hx, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine ⟨μ, key, fun r hr => ⟨fun x hx => ?_,
    ((injective_planeChart (-o)).comp μ.injective).injOn, fun y hy => ?_⟩⟩
  · rintro ⟨z, hz, he⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · simp only [map_zero, planeChart_zero] at he
      exact planeChart_ne o z he
    · simp only [key x hx0] at he
      obtain rfl := injective_planeChart o he
      rw [mem_closedBall_zero_iff, hnorm x hx0,
        div_le_div_iff_of_pos_left hc (norm_pos_iff.2 hx0) hr] at hz
      exact (mem_ball_zero_iff.1 hx).not_ge hz
  · rcases eq_or_ne y (-o) with rfl | hyo
    · exact ⟨0, mem_ball_self hr, by simp [planeChart_zero]⟩
    obtain ⟨z, rfl⟩ : ∃ z, planeChart o z = y := ⟨_, planeChart_planeCoord hyo⟩
    have hz : c / r < ‖z‖ := not_le.1 fun h => hy ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((by positivity : 0 < c / r).trans hz)
    have hinv : κ (κ z) = z := by
      rcases hκ with h | h
      · rw [h, h]
        field_simp [Complex.ofReal_ne_zero.2 hc.ne']
      · rw [h, h, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
        field_simp [Complex.ofReal_ne_zero.2 hc.ne']
    have hne : κ z ≠ 0 := by
      rw [hS z hz0]
      exact smul_ne_zero (div_pos hc (by positivity)).ne' ((S.map_eq_zero_iff).not.2 hz0)
    refine ⟨κ z, mem_ball_zero_iff.2 ?_, ?_⟩
    · rw [hnorm z hz0, div_lt_iff₀ (norm_pos_iff.2 hz0)]
      rw [div_lt_iff₀ hr] at hz
      linarith
    · show planeChart (-o) (μ (κ z)) = planeChart o z
      rw [key _ hne, hinv]

end DiscEmbedding
