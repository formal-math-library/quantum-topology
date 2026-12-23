/-
Flows slide two points of a knot to any two others along it.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Canon.Lemmas.Manifold.TangentOrbits

/-!
# Sliding points along a knot

The field `(1 - cos θ) ∂_θ` of the circle rests at `1` and has one other orbit, the curve
`t ↦ π + 2 arctan t`.  Along a knot it extends to a field of the manifold, whose flow keeps the
knot, rests at one of its points and moves every other one to every other one.

## Main results

* `FloerAnalysis.MOV.exists_slideFlow`: that flow.
* `FloerAnalysis.MOV.exists_slide_knot`: two points of a knot are slid to its points at `1` and
  `-1`.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis.MOV

private local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

/-- The velocity of the rotation of the circle. -/
private def rotation (z : Circle) : EuclideanSpace ℝ (Fin 1) :=
  GraphSplitting.velocity (n := 1) (fun s w => Circle.exp s * w) z

private theorem contMDiff_exp_mul : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) ∞
    fun q : ℝ × Circle => Circle.exp q.1 * q.2 :=
  (contMDiff_circleExp.comp contMDiff_fst).mul contMDiff_snd

/-- The velocity of a curve of angles. -/
private theorem hasMFDerivAt_exp_mul (c : Circle) {θ : ℝ → ℝ} {a t : ℝ} (h : HasDerivAt θ a t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s => Circle.exp (θ s) * c) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (a • rotation (Circle.exp (θ t) * c))) := by
  set z := Circle.exp (θ t) * c
  let F : ℝ × Circle → Circle := fun q => Circle.exp q.1 * q.2
  have hF : HasMFDerivAt (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) F (θ t - θ t, z)
      (differential (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) F (0, z)) := by
    rw [sub_self]
    exact (contMDiff_exp_mul.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := hF.comp t ((h.sub_const (θ t)).hasFDerivAt.hasMFDerivAt.prodMk
    (hasMFDerivAt_const z t))
  refine (h1.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)).congr_of_eventuallyEq
    (.of_forall fun s => ?_)
  · change differential (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) F (0, z) ((1 : ℝ) • a, 0) =
      (1 : ℝ) • a • rotation z
    rw [one_smul, one_smul, show ((a, 0) : ℝ × EuclideanSpace ℝ (Fin 1)) = a • (1, 0) by simp,
      map_smul]
    rfl
  · show Circle.exp (θ s) * c = Circle.exp (θ s - θ t) * (Circle.exp (θ t) * c)
    rw [← mul_assoc, ← Circle.exp_add, sub_add_cancel]

/-- The curve on the circle which leaves `c` and comes back to it. -/
private def slide (c : Circle) (s : ℝ) : Circle := Circle.exp (π + 2 * Real.arctan s) * c

private theorem exists_slide_eq {c z : Circle} (h : z ≠ c) : ∃ s, slide c s = z := by
  have hp : Circle.exp π = -1 := Circle.ext (by simp)
  set w : Circle := -(z * c⁻¹) with hw
  have hlt : Complex.arg w < π := lt_of_le_of_ne (Complex.arg_le_pi _) fun e => h <| by
    have h1 := Circle.exp_arg w
    rw [e, hp, hw, neg_inj] at h1
    exact (mul_inv_eq_one.1 h1.symm)
  refine ⟨Real.tan (Complex.arg w / 2), ?_⟩
  rw [slide, Real.arctan_tan (by linarith [Complex.neg_pi_lt_arg (w : ℂ)]) (by linarith),
    mul_div_cancel₀ _ two_ne_zero, Circle.exp_add, Circle.exp_arg, hp, hw]
  simp

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}

/-- Some flow rests at a point of a knot and moves the others along it, each to each. -/
theorem exists_slideFlow (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) (c : Circle) :
    ∃ (X : M.carrier → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → M.carrier → M.carrier),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧
        IsFlowOf φ X ∧ (∀ t, φ t (K c) = K c) ∧ (∀ t, φ t '' range K = range K) ∧
          ∀ z ≠ c, ∀ w ≠ c, ∃ t, φ t (K z) = K w := by
  have hi := hK.isEmbeddedSubmanifold
  let u : Circle → EuclideanSpace ℝ (Fin 1) := fun z =>
    (1 - ((z * c⁻¹ : Circle) : ℂ).re) • rotation z
  have hu : ContMDiff (𝓡 1) (𝓡 1).tangent ∞ fun z => (⟨z, u z⟩ : TangentBundle (𝓡 1) Circle) := by
    refine ContMDiff.smul_section (f := fun z : Circle => 1 - ((z * c⁻¹ : Circle) : ℂ).re) ?_
      (GraphSplitting.contMDiff_velocity contMDiff_exp_mul fun z => by simp)
    have hre : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun z : Circle => (z : ℂ).re :=
      Complex.reCLM.contDiff.contMDiff.comp contMDiff_coe_sphere
    exact contMDiff_const.sub (hre.comp (contMDiff_id.mul contMDiff_const))
  obtain ⟨X, hX, hXK⟩ := Manifold.exists_contMDiff_extension
    (isCompact_range hi.contMDiff.continuous).isClosed hi.exists_localRetraction
    (v := fun z => differential (𝓡 1) (𝓡 3) K z (u z))
    ((hi.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hu)
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX
  have hc : ∀ t, φ t (K c) = K c := fun t => hφ.eq_self_of_field_eq_zero hX (by
    rw [hXK]
    simp only [u, mul_inv_cancel, Circle.coe_one, Complex.one_re, sub_self, zero_smul, map_zero]) t
  have hs : ∀ s t, φ t (K (slide c s)) = K (slide c (t + s)) := fun s t => by
    have hd : IsMIntegralCurve (I := 𝓡 3) (fun t => K (slide c (t + s))) fun x => X x := fun t => by
      have h1 : HasDerivAt (fun t => π + 2 * Real.arctan (t + s)) (2 * (1 / (1 + (t + s) ^ 2))) t :=
        (((Real.hasDerivAt_arctan (t + s)).comp_add_const t s).const_mul 2).const_add π
      have h2 := ((hi.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).comp t
        (hasMFDerivAt_exp_mul c h1)
      refine h2.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      change differential (𝓡 1) (𝓡 3) K (slide c (t + s)) ((1 : ℝ) • (2 * (1 / (1 + (t + s) ^ 2))) •
        rotation (slide c (t + s))) = (1 : ℝ) • X (K (slide c (t + s)))
      rw [one_smul, one_smul, hXK]
      congr 2
      rw [slide, mul_inv_cancel_right, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_comm π,
        Real.cos_add_pi, Real.cos_two_mul, Real.cos_sq_arctan]
      ring
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hX.of_le (by simp))
      (hφ.isIntegralCurve _) hd (by simp [hφ.map_zero])) t
  have hmem : ∀ t z, φ t (K z) ∈ range K := fun t z => by
    rcases eq_or_ne z c with rfl | hz
    · exact ⟨z, (hc t).symm⟩
    · obtain ⟨s, rfl⟩ := exists_slide_eq hz
      exact ⟨_, (hs s t).symm⟩
  refine ⟨X, φ, hX, hφ, hc, fun t => Subset.antisymm ?_ ?_, fun z hz w hw => ?_⟩
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact hmem t z
  · rintro _ ⟨z, rfl⟩
    exact ⟨φ (-t) (K z), hmem (-t) z, hφ.apply_neg t _⟩
  · obtain ⟨a, rfl⟩ := exists_slide_eq hz
    obtain ⟨b, rfl⟩ := exists_slide_eq hw
    exact ⟨b - a, by rw [hs, sub_add_cancel]⟩

/-- A point of a knot is slid to any other one with a third point fixed. -/
theorem exists_slide_knot_fixing (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {c z w : Circle} (hz : z ≠ c) (hw : w ≠ c) :
    ∃ P : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, P '' range K = range K ∧ P (K c) = K c ∧
      P (K z) = K w ∧ (∀ U, IsFlowMovableKeeping (range K) U (P '' U)) ∧
      Manifold.IsSmoothlyIsotopicRefl P := by
  obtain ⟨X, φ, hX, hφ, hc, hS, hzw⟩ := exists_slideFlow hK c
  obtain ⟨t, ht⟩ := hzw z hz w hw
  have hφt : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M.carrier => φ (q.1 * t) q.2 :=
    hφ.contMDiff.comp
      (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨hφ.timeDiffeo t, hS t, hc t, ht, fun U => Relation.ReflTransGen.single
    ⟨fun s => φ (s * t), fun x => t • X x, hX.const_smul_section,
      ⟨hφt, fun x => ?_, fun a b x => ?_, fun x => (hφ.isIntegralCurve x).comp_mul t⟩,
      fun s => hS _, ?_⟩,
    .of_family (Ψ := fun s => hφ.timeDiffeo (s * t)) hφt (fun x => ?_) fun x => ?_⟩
  · rw [zero_mul, hφ.map_zero]
  · rw [add_mul, hφ.map_add]
  · show φ (1 * t) '' U = φ t '' U
    rw [one_mul]
  · show φ (0 * t) x = x
    rw [zero_mul, hφ.map_zero]
  · show φ (1 * t) x = φ t x
    rw [one_mul]

/-- Two points of a knot are slid along it to its points at `1` and `-1`. -/
theorem exists_slide_knot {K : Circle → M.carrier}
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) {a b : Circle} (hab : a ≠ b) :
    ∃ P : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, P '' range K = range K ∧ P (K a) = K 1 ∧
      P (K b) = K (-1) ∧ (∀ U, IsFlowMovableKeeping (range K) U (P '' U)) ∧
      Manifold.IsSmoothlyIsotopicRefl P := by
  have hne : (-1 : Circle) ≠ 1 := fun e => by
    have := congrArg (fun u : Circle => (u : ℂ).re) e
    simp at this
    linarith
  obtain ⟨P₁, h₁, ha, hm₁, hi₁⟩ : ∃ P : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      P '' range K = range K ∧ P (K a) = K 1 ∧
        (∀ U, IsFlowMovableKeeping (range K) U (P '' U)) ∧
        Manifold.IsSmoothlyIsotopicRefl P := by
    rcases eq_or_ne a 1 with rfl | ha
    · exact ⟨Diffeomorph.refl _ _ _, by simp, rfl, fun U => by
        simpa using IsFlowMovableKeeping.refl (range K) U, .refl⟩
    obtain ⟨c, hca, hc1⟩ : ∃ c : Circle, c ≠ a ∧ c ≠ 1 := by
      by_cases h : a = -1
      · refine ⟨Circle.exp (Real.pi / 2), fun e => ?_, fun e => ?_⟩
        all_goals
          have := congrArg (fun u : Circle => (u : ℂ).im) e
          simp [h, Circle.coe_exp] at this
      · exact ⟨-1, Ne.symm h, hne⟩
    obtain ⟨P, h₁, -, h₂, h₃, h₄⟩ := exists_slide_knot_fixing hK hca.symm hc1.symm
    exact ⟨P, h₁, h₂, h₃, h₄⟩
  obtain ⟨b', hb'⟩ : P₁ (K b) ∈ range K := h₁ ▸ mem_image_of_mem P₁ (mem_range_self b)
  have hb1 : b' ≠ 1 := fun e =>
    hab (hK.isEmbedding.injective (P₁.injective (ha.trans (e ▸ hb'))))
  obtain ⟨P₂, h₂, h2one, h2b, hm₂, hi₂⟩ := exists_slide_knot_fixing hK hb1 hne
  refine ⟨P₁.trans P₂, ?_, ?_, ?_, fun U => ?_, hi₁.trans hi₂⟩
  · rw [Diffeomorph.coe_trans, image_comp, h₁, h₂]
  · rw [Diffeomorph.coe_trans, comp_apply, ha, h2one]
  · rw [Diffeomorph.coe_trans, comp_apply, ← hb', h2b]
  · rw [Diffeomorph.coe_trans, image_comp]
    exact (hm₁ U).trans (hm₂ _)

end FloerAnalysis.MOV

end
