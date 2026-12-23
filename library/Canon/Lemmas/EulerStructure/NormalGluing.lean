import Canon.EulerStructure.Smooth
import Canon.Lemmas.EulerStructure.Locus.TubeReplace
import Canon.Lemmas.EulerStructure.TorusFieldHomology
import Canon.Lemmas.EulerStructure.TubeDistinguished
import Canon.Lemmas.Manifold.TangentExtension

/-!
# Gluing fields in normal form

Fields without zeros on the exterior and on the solid tori of a tube which are in normal form along
the boundary tori are glued to a field without zeros.

## Main results

* `Knot.Tube.exists_isGluedField_of_normal`
-/

open Manifold3.IsChargeStructure Metric Set SmoothEulerStructure
open scoped ContDiff Manifold

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L)
  {u₀ u₁ : ∀ x : M, TangentSpace (𝓡 3) x}

/-- **Gluing fields in normal form** along the boundary tori of a tube. -/
theorem exists_isGluedField_of_normal
    (h₀ : ContinuousOn (fun x => (⟨x, u₀ x⟩ : TangentBundle (𝓡 3) M)) T.exterior)
    (h₁ : ContinuousOn (fun x => (⟨x, u₁ x⟩ : TangentBundle (𝓡 3) M)) T.closedTube)
    (hne₀ : ∀ x ∈ T.exterior, u₀ x ≠ 0) (hne₁ : ∀ x ∈ T.closedTube, u₁ x ≠ 0)
    (hn₀ : ∀ i (p : ℝ × ℝ × ℝ), p.2.2 ∈ Icc (0 : ℝ) (1 / 2) →
      u₀ (seam T i p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam T i) p (0, 0, 1))
    (hn₁ : ∀ i (p : ℝ × ℝ × ℝ), p.2.2 ∈ Icc (1 / 2 : ℝ) 1 →
      u₁ (seam T i p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam T i) p (0, 0, -1)) :
    ∃ G : ∀ x : M, TangentSpace (𝓡 3) x, IsRelativeVectorField (𝓡 3) G ∧
      IsGluedField T u₀ u₁ G := by
  classical
  -- the angle of the turn across the boundary tori
  let θ : ℝ → ℝ := fun r => Real.pi * max 0 (min 1 (3 / 2 - r))
  have hθ : Continuous θ := by fun_prop
  obtain ⟨c, hc, hcin, hcoff⟩ := T.exists_replace 2 (A := univ) (f := fun _ => (1 : ℝ))
    continuousOn_const (fun _ p => Real.cos (θ ‖p.2‖)) (fun _ => (by fun_prop :
      Continuous fun p : ℝ × ℂ => Real.cos (θ ‖p.2‖)).continuousOn) (fun _ _ _ => rfl)
    (fun _ p hp _ => by
      have : θ ‖p.2‖ = 0 := by rw [hp]; norm_num [θ]
      rw [this, Real.cos_zero])
  rw [continuousOn_univ] at hc
  let S : ∀ x : M, TangentSpace (𝓡 3) x :=
    T.profileField 2 (fun _ r => (Real.sin (θ r), 0)) fun _ => 0
  have hS : Continuous fun x => (⟨x, S x⟩ : TangentBundle (𝓡 3) M) := by
    refine (T.continuous_profileField (Z := Unit) (r := 3 / 2) (R := 2)
      (F := fun _ _ r => (Real.sin (θ r), 0)) (by norm_num) (fun _ => by fun_prop)
      (Manifold.continuous_tangent_zero continuous_id) fun z i p hp _ => ?_).comp
        (Continuous.prodMk_right ())
    have h1 : profileVec (fun r => (Real.sin (θ r), (0 : ℂ))) p = 0 := by
      have : θ ‖p.2‖ = 0 := by
        simp only [θ]
        rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]
      simp [profileVec, this]
    rw [h1]
    exact (map_zero _).symm
  let G : ∀ x : M, TangentSpace (𝓡 3) x := fun x =>
    if x ∈ T.exterior then c x • u₀ x + S x else -c x • u₁ x + S x
  -- the coefficients on the shell
  have hnorm : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) 1 →
      ‖(polarMap (3 / 2) (-1) p).2‖ = 3 / 2 - p.2.2 := fun p hp => by
    show ‖((3 / 2 + -1 * p.2.2 : ℝ) : ℂ) * Complex.exp (p.2.1 * Complex.I)‖ = _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hp.2])]
    ring
  have hseam : ∀ i (p : ℝ × ℝ × ℝ), p.2.2 ∈ Icc (0 : ℝ) 1 →
      c (seam T i p) = Real.cos (Real.pi * p.2.2) ∧ (S (seam T i p) : EuclideanSpace ℝ (Fin 3)) =
        Real.sin (Real.pi * p.2.2) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam T i) p (1, 0, 0) := by
    intro i p hp
    have hn := hnorm p hp
    have h1 : θ ‖(polarMap (3 / 2) (-1) p).2‖ = Real.pi * p.2.2 := by
      simp only [θ, hn, sub_sub_cancel]
      rw [min_eq_right hp.2, max_eq_right hp.1]
    rw [Knot.SphereTube.seam_eq_polar]
    refine ⟨(hcin i _ (by rw [hn]; linarith [hp.1])).trans (by rw [h1]), ?_⟩
    dsimp only
    rw [T.mfderiv_comp_polarMap, fderiv_polarMap, T.smul_mfderiv_apply]
    refine (T.profileField_apply i _ (by rw [hn]; linarith [hp.1])).trans ?_
    rw [profileVec, h1]
    simp
  -- off the shell the field is the given one
  have hoff : ∀ x, (∀ i (p : ℝ × ℝ × ℝ), p.2.2 ∈ Icc (0 : ℝ) 1 → x ≠ seam T i p) →
      S x = 0 ∧ (x ∈ T.exterior → c x = 1) ∧ (x ∈ T.closedTube → c x = -1) := by
    intro x hx
    have hq : ∀ i (q : ℝ × ℂ), T i q = x → ‖q.2‖ < 1 / 2 ∨ 3 / 2 < ‖q.2‖ := by
      rintro i q rfl
      by_contra! h
      refine hx i (q.1, Complex.arg q.2, 3 / 2 - ‖q.2‖) ⟨by linarith, by linarith⟩ ?_
      rw [Knot.SphereTube.seam_eq_polar]
      refine congrArg (T i) (Prod.ext rfl ?_)
      show q.2 = ((3 / 2 + -1 * (3 / 2 - ‖q.2‖) : ℝ) : ℂ) *
        Complex.exp (Complex.arg q.2 * Complex.I)
      rw [show 3 / 2 + -1 * (3 / 2 - ‖q.2‖) = ‖q.2‖ by ring, Complex.norm_mul_exp_arg_mul_I]
    have hin : ∀ r : ℝ, r < 1 / 2 → θ r = Real.pi := fun r hr => by
      simp only [θ]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    have hout : ∀ r : ℝ, 3 / 2 < r → θ r = 0 := fun r hr => by
      simp only [θ]
      rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]
    refine ⟨T.profileField_eq fun i p _ hp => ?_, fun hE => ?_, fun hC => ?_⟩
    · have h1 : profileVec (fun r => (Real.sin (θ r), (0 : ℂ))) p = 0 := by
        rcases hq i p hp with h | h
        · simp [profileVec, hin _ h]
        · simp [profileVec, hout _ h]
      rw [h1]
      exact (map_zero _).symm
    · by_cases h : ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ ≤ 2 ∧ T i q = x
      · obtain ⟨i, q, hq2, rfl⟩ := h
        have h1 := T.apply_mem_exterior_iff.1 hE
        rw [hcin i q hq2, hout _ ((hq i q rfl).resolve_left (by linarith)), Real.cos_zero]
      · push Not at h
        exact hcoff x h
    · obtain ⟨i, ⟨q, ⟨-, hq1⟩, rfl⟩⟩ := mem_iUnion.1 hC
      have h1 := mem_closedBall_zero_iff.1 hq1
      rw [hcin i q (by linarith), hin _ ((hq i q rfl).resolve_right (by linarith)), Real.cos_pi]
  have hwall : ∀ x ∈ T.exterior, x ∈ T.closedTube → c x = 0 := fun x hE hC => by
    obtain ⟨i, ⟨q, ⟨-, hq1⟩, rfl⟩⟩ := mem_iUnion.1 hC
    have h1 : ‖q.2‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 hq1) (T.apply_mem_exterior_iff.1 hE)
    rw [hcin i q (by linarith), h1, show θ 1 = Real.pi / 2 by norm_num [θ]; ring,
      Real.cos_pi_div_two]
  have hG₀ : ∀ x ∈ T.exterior, G x = c x • u₀ x + S x := fun x hx => if_pos hx
  have hG₁ : ∀ x ∈ T.closedTube, G x = -c x • u₁ x + S x := fun x hx => by
    by_cases hE : x ∈ T.exterior
    · rw [hG₀ x hE, hwall x hE hx, neg_zero, zero_smul, zero_smul]
    · exact if_neg hE
  have hE : ∀ i (p : ℝ × ℝ × ℝ), p.2.2 ∈ Icc (0 : ℝ) (1 / 2) → seam T i p ∈ T.exterior :=
    fun i p hp => by
      rw [Knot.SphereTube.seam_eq_polar]
      exact T.apply_mem_exterior_iff.2 ((hnorm p ⟨hp.1, by linarith [hp.2]⟩).ge.trans'
        (by linarith [hp.2]))
  have hC : ∀ i (p : ℝ × ℝ × ℝ), p.2.2 ∈ Icc (1 / 2 : ℝ) 1 → seam T i p ∈ T.closedTube :=
    fun i p hp => by
      rw [Knot.SphereTube.seam_eq_polar]
      exact T.apply_mem_closedTube_iff.2 ((hnorm p ⟨by linarith [hp.1], hp.2⟩).le.trans
        (by linarith [hp.1]))
  have hcover : ∀ x, x ∈ T.exterior ∨ x ∈ T.closedTube := fun x => by
    by_cases h : x ∈ T.openTube
    · exact Or.inr (T.closure_openTube ▸ subset_closure h)
    · exact Or.inl h
  have hgl : IsGluedField T u₀ u₁ G := by
    refine ⟨fun i p hp => ⟨hn₀ i p hp, ?_⟩, fun i p hp => ⟨hn₁ i p hp, ?_⟩, fun x hx => ?_⟩
    · obtain ⟨h1, h2⟩ := hseam i p ⟨hp.1, by linarith [hp.2]⟩
      rw [hG₀ _ (hE i p hp), h1, h2]
    · obtain ⟨h1, h2⟩ := hseam i p ⟨by linarith [hp.1], hp.2⟩
      rw [hG₁ _ (hC i p hp), h1, h2]
    · obtain ⟨h1, h2, h3⟩ := hoff x hx
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [hG₀ x h, h2 h, h1, one_smul, add_zero]
      · rw [hG₁ x h, h3 h, h1, neg_neg, one_smul, add_zero]
  refine ⟨G, ⟨?_, fun x => ?_, ?_⟩, hgl⟩
  · have h : ContinuousOn (fun x => (⟨x, G x⟩ : TangentBundle (𝓡 3) M))
        (T.exterior ∪ T.closedTube) := by
      refine ContinuousOn.union_of_isClosed ?_ ?_ T.isClosed_exterior T.isClosed_closedTube
      · refine (Manifold.continuousOn_tangent_smul_add_smul h₀ hS.continuousOn hc.continuousOn
          (continuousOn_const (c := (1 : ℝ)))).congr fun x hx => ?_
        simp only [hG₀ x hx, one_smul]
      · refine (Manifold.continuousOn_tangent_smul_add_smul h₁ hS.continuousOn hc.neg.continuousOn
          (continuousOn_const (c := (1 : ℝ)))).congr fun x hx => ?_
        simp only [hG₁ x hx, one_smul]
        rfl
    rwa [show T.exterior ∪ T.closedTube = univ from eq_univ_of_forall hcover,
      continuousOn_univ] at h
  · by_cases hx : ∃ i, ∃ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) 1 ∧ x = seam T i p
    · obtain ⟨i, p, hp, rfl⟩ := hx
      have hinj := T.mfderiv_comp_polarMap_injective i (a := 3 / 2) (b := -1) (by norm_num)
        (p := p) (by linarith [hp.2])
      rw [← Knot.SphereTube.seam_eq_polar] at hinj
      have key : G (seam T i p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam T i) p
          (Real.sin (Real.pi * p.2.2), 0, Real.cos (Real.pi * p.2.2)) := by
        set D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam T i) p
        rcases le_total p.2.2 (1 / 2) with h | h
        · rw [(hgl.1 i p ⟨hp.1, h⟩).2, hn₀ i p ⟨hp.1, h⟩]
          show Real.cos (Real.pi * p.2.2) • D (0, 0, 1) + Real.sin (Real.pi * p.2.2) • D (1, 0, 0) =
            D _
          rw [← map_smul, ← map_smul, ← map_add]
          simp
        · rw [(hgl.2.1 i p ⟨h, hp.2⟩).2, hn₁ i p ⟨h, hp.2⟩]
          show -Real.cos (Real.pi * p.2.2) • D (0, 0, -1) +
            Real.sin (Real.pi * p.2.2) • D (1, 0, 0) = D _
          rw [← map_smul, ← map_smul, ← map_add]
          simp
      intro h0
      have h1 := hinj ((key.symm.trans h0).trans (map_zero _).symm)
      have h2 := Real.sin_sq_add_cos_sq (Real.pi * p.2.2)
      rw [show Real.sin (Real.pi * p.2.2) = 0 from congrArg Prod.fst h1,
        show Real.cos (Real.pi * p.2.2) = 0 from congrArg (fun q => q.2.2) h1] at h2
      norm_num at h2
    · push Not at hx
      rcases hcover x with h | h
      · rw [(hgl.2.2 x hx).1 h]
        exact hne₀ x h
      · rw [(hgl.2.2 x hx).2 h]
        exact hne₁ x h
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact fun x hx => absurd hx (notMem_empty x)

end Knot.Tube
