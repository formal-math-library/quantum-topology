/-
A neat curve in the disc is the zero set of one smooth function.
-/
import Canon.BarNatan.CylinderCobordism
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SpaceLevels
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# The function of a smoothing

A compact curve in the closed unit disc, smooth and transverse to the unit circle, is the part in
the disc of the zero set of one smooth function on the plane, whose derivative does not vanish on
the vectors tangent to the circle.  The curve is continued a little beyond the circle by its local
functions; a slightly larger open disc is diffeomorphic to the plane, and there a closed
hypersurface is one zero set.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_function_of_ball`: a closed set which is a hypersurface inside
  a ball is one regular zero set on every smaller ball.
* `ComparisonTheorems.WehrliEmbedded.exists_function`: the function of a smoothing.
-/

open Set Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open BarNatan.CylinderCobordism FurtherNotions

/-- Two regular functions with the same zeros near a point have the same tangent vectors there. -/
theorem fderiv_apply_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) (h0 : g p = 0)
    (h : ∀ᶠ x in 𝓝 p, f x = 0 ↔ g x = 0) (hdg : fderiv ℝ g p ≠ 0) {v : E}
    (hv : fderiv ℝ f p v ≠ 0) : fderiv ℝ g p v ≠ 0 := by
  intro hv0
  have hf0 : f p = 0 := h.self_of_nhds.2 h0
  have hext : IsLocalExtrOn g {x | f x = f p} p := by
    refine Or.inl ?_
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with x hx hx'
    rw [h0, hx.1 (hx'.trans hf0)]
  obtain ⟨a, b, hab, hsum⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d
    (hf.hasStrictFDerivAt (by simp)) (hg.hasStrictFDerivAt (by simp))
  have h1 : a * fderiv ℝ f p v + b * fderiv ℝ g p v = 0 := by
    simpa using DFunLike.congr_fun hsum v
  rw [hv0, mul_zero, add_zero, mul_eq_zero] at h1
  have ha := h1.resolve_right hv
  subst ha
  rw [zero_smul, zero_add, smul_eq_zero] at hsum
  exact hab (Prod.ext rfl (hsum.resolve_right hdg))

/-- A closed set which is a hypersurface inside a ball is, on a smaller ball, the zero set of one
smooth function with nonzero differential. -/
theorem exists_function_of_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hc : IsClosed S)
    (hS : IsHypersurface (S ∩ ball 0 R)) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x, ‖x‖ < r → (x ∈ S ↔ g x = 0) ∧ (x ∈ S → fderiv ℝ g x ≠ 0) := by
  set e := OpenPartialHomeomorph.univBall (0 : E) R
  have hes : e.source = univ := OpenPartialHomeomorph.univBall_source 0 R
  have het : e.target = ball 0 R := OpenPartialHomeomorph.univBall_target 0 (hr.trans hrR)
  have heR : ∀ x, e x ∈ ball (0 : E) R := fun x => het ▸ e.map_source (hes ▸ mem_univ x)
  have he : ContDiff ℝ ∞ e := OpenPartialHomeomorph.contDiff_univBall
  have he' : ContDiffOn ℝ ∞ e.symm (ball 0 R) := OpenPartialHomeomorph.contDiffOn_univBall_symm
  have hleft : ∀ x, e.symm (e x) = x := fun x => e.left_inv (hes ▸ mem_univ x)
  have hright : ∀ x ∈ ball (0 : E) R, e (e.symm x) = x := fun x hx => e.right_inv (het ▸ hx)
  have hsurj : ∀ x, Function.Surjective (fderiv ℝ e x) := fun x => by
    have h1 : (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E := by
      rw [← fderiv_comp x ((he'.contDiffAt (isOpen_ball.mem_nhds (heR x))).differentiableAt
        (by simp)) (he.differentiable (by simp) x), show (e.symm ∘ e : E → E) = id from
        funext hleft, fderiv_id]
    exact (LinearMap.injective_iff_surjective (f := (fderiv ℝ e x : E →ₗ[ℝ] E))).1
      (Function.LeftInverse.injective (g := fderiv ℝ e.symm (e x)) fun v =>
        DFunLike.congr_fun h1 v)
  have hpre : e ⁻¹' (S ∩ ball 0 R) = e ⁻¹' S := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, heR x⟩⟩
  obtain ⟨G, hG⟩ := IsHypersurface.exists_isSubmersiveLevelSet (hpre ▸ hS.preimage he hsurj)
    (hc.preimage he.continuous)
  set χ : ContDiffBump (0 : E) := ⟨r, (r + R) / 2, hr, by linarith⟩
  have hball : ball (0 : E) r ⊆ ball 0 R := ball_subset_ball hrR.le
  have heq : ∀ x ∈ ball (0 : E) r, (fun x => χ x * G (e.symm x)) =ᶠ[𝓝 x] fun x => G (e.symm x) :=
    fun x hx => by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  have hGe : ContDiffOn ℝ ∞ (fun x => G (e.symm x)) (ball 0 R) := hG.contDiff.comp_contDiffOn he'
  refine ⟨fun x => χ x * G (e.symm x), contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ ball (0 : E) R
    · exact χ.contDiff.contDiffAt.mul (hGe.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hx' : x ∈ (closedBall (0 : E) ((r + R) / 2))ᶜ := fun h => hx
        (closedBall_subset_ball (by linarith) h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
      rw [χ.zero_of_le_dist (not_le.1 fun h => hy h).le, zero_mul]
  · have hx' : x ∈ ball (0 : E) r := mem_ball_zero_iff.2 hx
    have hmem : x ∈ S ↔ G (e.symm x) = 0 := by
      rw [← hG.mem_iff, mem_preimage, hright x (hball hx')]
    refine ⟨hmem.trans (by rw [(heq x hx').self_of_nhds]), fun hxS h0 => ?_⟩
    rw [(heq x hx').fderiv_eq] at h0
    have h1 : fderiv ℝ G (e.symm x) = 0 := by
      have h2 : fderiv ℝ ((fun x => G (e.symm x)) ∘ e) (e.symm x) = 0 := by
        rw [fderiv_comp _ (by
          rw [hright x (hball hx')]
          exact (hGe.contDiffAt (isOpen_ball.mem_nhds (hball hx'))).differentiableAt (by simp))
          (he.differentiable (by simp) _), hright x (hball hx'), h0, ContinuousLinearMap.zero_comp]
      rwa [show (fun x => G (e.symm x)) ∘ e = G from funext fun y => congrArg G (hleft y)] at h2
    obtain ⟨v, hv⟩ := hG.surjective_fderiv (e.symm x) ((hG.mem_iff _).2 (hmem.1 hxS)) 1
    rw [h1] at hv
    exact zero_ne_one hv

/-- A smoothing is continued a little beyond the unit circle. -/
theorem exists_extension {B O : Set ℂ} (hO : IsSmoothing B O) :
    ∃ (S : Set ℂ) (R : ℝ), 1 < R ∧ IsClosed S ∧ (∀ z, ‖z‖ ≤ 1 → (z ∈ S ↔ z ∈ O)) ∧
      ∀ z ∈ S, ‖z‖ < R → ∃ (U : Set ℂ) (f : ℂ → ℝ), IsOpen U ∧ z ∈ U ∧ ContDiff ℝ ∞ f ∧
        (∀ x ∈ U, x ∈ S ↔ f x = 0) ∧ ∃ v, IsTangentToDisc z v ∧ fderiv ℝ f z v ≠ 0 := by
  obtain ⟨hB, hc, hsub, hneat, hsph⟩ := hO
  have hBO : ∀ b ∈ B, b ∈ O ∧ ‖b‖ = 1 := fun b hb => by
    rw [← hsph] at hb
    exact ⟨hb.1, mem_sphere_zero_iff_norm.1 hb.2⟩
  choose! U f hU hpU hf hv heq using hneat
  have hmem : ∀ p ∈ O, ∀ z ∈ U p, ‖z‖ ≤ 1 → (z ∈ O ↔ f p z = 0) := fun p hp z hz hz1 => by
    have := Set.ext_iff.1 (heq p hp) z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff] at this
    tauto
  -- small disjoint balls about the ends
  obtain ⟨r, hr, hrU, hrd⟩ : ∃ r : ℝ, 0 < r ∧ (∀ b ∈ B, closedBall b r ⊆ U b) ∧
      ∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ 2 * r → b = b' := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b ∈ B, closedBall b r ⊆ U b :=
      (eventually_all_finite hB).2 fun b hb => nhdsWithin_le_nhds
        (eventually_closedBall_subset ((hU b (hBO b hb).1).mem_nhds (hpU b (hBO b hb).1)))
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ 2 * r → b = b' :=
      (eventually_all_finite hB).2 fun b hb => (eventually_all_finite hB).2 fun b' hb' => by
        rcases eq_or_ne b b' with h | h
        · exact Eventually.of_forall fun _ _ => h
        · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (half_pos (dist_pos.2 h)))]
            with r hr hr'
          linarith
    obtain ⟨r, h, h', hr⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨r, hr, h, h'⟩
  set P : Set ℂ := ⋃ b ∈ B, closedBall b r ∩ ({z | 1 ≤ ‖z‖} ∩ f b ⁻¹' {0})
  have hPc : IsClosed P := hB.isClosed_biUnion fun b hb => isClosed_closedBall.inter
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_singleton.preimage (hf b (hBO b hb).1).continuous))
  have hP : ∀ z, z ∈ P ↔ ∃ b ∈ B, z ∈ closedBall b r ∧ 1 ≤ ‖z‖ ∧ f b z = 0 := fun z => by
    simp only [P, mem_iUnion₂, exists_prop]
    rfl
  have hkey : ∀ b ∈ B, ∀ z ∈ closedBall b r, (z ∈ O ∪ P ↔ f b z = 0) := fun b hb z hz => by
    constructor
    · rintro (h | h)
      · exact (hmem b (hBO b hb).1 z (hrU b hb hz) (mem_closedBall_zero_iff.1 (hsub h))).1 h
      · obtain ⟨b', hb', hz', -, h0⟩ := (hP z).1 h
        have : dist b b' ≤ 2 * r := by
          have := dist_triangle_left b b' z
          linarith [mem_closedBall.1 hz, mem_closedBall.1 hz']
        rwa [hrd b hb b' hb' this]
    · intro h
      rcases le_total ‖z‖ 1 with h1 | h1
      · exact Or.inl ((hmem b (hBO b hb).1 z (hrU b hb hz) h1).2 h)
      · exact Or.inr ((hP z).2 ⟨b, hb, hz, h1, h⟩)
  have hdisc : ∀ z, ‖z‖ ≤ 1 → (z ∈ O ∪ P ↔ z ∈ O) := fun z hz => by
    refine ⟨fun h => h.elim id fun h => ?_, Or.inl⟩
    obtain ⟨b, hb, hzb, -, h0⟩ := (hP z).1 h
    exact (hmem b (hBO b hb).1 z (hrU b hb hzb) hz).2 h0
  have hcirc : ∀ z ∈ O ∪ P, ‖z‖ = 1 → z ∈ B := fun z hz hz1 => by
    rw [← hsph]
    exact ⟨(hdisc z hz1.le).1 hz, mem_sphere_zero_iff_norm.2 hz1⟩
  -- the continuation leaves the balls far from the circle
  obtain ⟨R, hR, hRP⟩ : ∃ R : ℝ, 1 < R ∧ ∀ b ∈ B, ∀ z ∈ sphere b r, 1 ≤ ‖z‖ → f b z = 0 →
      R ≤ ‖z‖ := by
    have h1 : ∀ᶠ R in 𝓝[>] (1 : ℝ), ∀ b ∈ B, ∀ z ∈ sphere b r, 1 ≤ ‖z‖ → f b z = 0 → R ≤ ‖z‖ := by
      refine (eventually_all_finite hB).2 fun b hb => ?_
      set K : Set ℂ := sphere b r ∩ ({z | 1 ≤ ‖z‖} ∩ f b ⁻¹' {0})
      have hK : IsCompact K := (isCompact_sphere b r).inter_right
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_singleton.preimage (hf b (hBO b hb).1).continuous))
      have hK1 : (1 : ℝ) ∉ norm '' K := by
        rintro ⟨z, ⟨hz, -, h0⟩, hz1⟩
        have hzB : z ∈ B := hcirc z ((hkey b hb z (sphere_subset_closedBall hz)).2 h0) hz1
        have h2 : z = b := hrd z hzB b hb (by rw [mem_sphere.1 hz]; linarith)
        rw [h2, mem_sphere, dist_self] at hz
        exact hr.ne hz
      obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1
        (hK.image continuous_norm).isClosed.isOpen_compl 1 hK1
      filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + ε by linarith)] with R hR z hz hz1 h0
      by_contra hlt
      refine hεK (a := ‖z‖) ?_ ⟨z, ⟨hz, hz1, h0⟩, rfl⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hR.2, not_le.1 hlt]
    obtain ⟨R, h, hR⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨R, hR, h⟩
  refine ⟨O ∪ P, R, hR, hc.isClosed.union hPc, hdisc, fun z hz hzR => ?_⟩
  rcases lt_or_ge ‖z‖ 1 with h1 | h1
  · have hzO : z ∈ O := (hdisc z h1.le).1 hz
    refine ⟨U z ∩ ball 0 1, f z, (hU z hzO).inter isOpen_ball, ⟨hpU z hzO, mem_ball_zero_iff.2 h1⟩,
      hf z hzO, fun x hx => ?_, hv z hzO z (hpU z hzO)⟩
    have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx.2).le
    rw [hdisc x hx1, hmem z hzO x hx.1 hx1]
  · obtain ⟨b, hb, hzb⟩ : ∃ b ∈ B, z ∈ ball b r := by
      rcases h1.eq_or_lt with h1 | h1
      · exact ⟨z, hcirc z hz h1.symm, mem_ball_self hr⟩
      · obtain ⟨b, hb, hzb, h2, h0⟩ := (hP z).1 (hz.resolve_left fun h =>
          absurd (mem_closedBall_zero_iff.1 (hsub h)) (not_le.2 h1))
        refine ⟨b, hb, mem_ball.2 (lt_of_le_of_ne hzb fun h => ?_)⟩
        exact absurd (hRP b hb z h h2 h0) (not_le.2 hzR)
    exact ⟨ball b r, f b, isOpen_ball, hzb, hf b (hBO b hb).1,
      fun x hx => hkey b hb x (ball_subset_closedBall hx),
      hv b (hBO b hb).1 z (hrU b hb (ball_subset_closedBall hzb))⟩

/-- **A smoothing is the zero set of one function**, regular along the unit circle as well. -/
theorem exists_function {B O : Set ℂ} (hO : IsSmoothing B O) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, ‖z‖ ≤ 1 → (z ∈ O ↔ g z = 0)) ∧
      ∀ z ∈ O, ∃ v, IsTangentToDisc z v ∧ fderiv ℝ g z v ≠ 0 := by
  obtain ⟨S, R, hR, hSc, hSO, hS⟩ := exists_extension hO
  have hyp : IsHypersurface (S ∩ ball 0 R) := fun z hz => by
    obtain ⟨U, f, hU, hzU, hf, hfS, v, -, hv⟩ := hS z hz.1 (mem_ball_zero_iff.1 hz.2)
    exact ⟨U ∩ ball 0 R, f, hU.inter isOpen_ball, ⟨hzU, hz.2⟩, hf.contDiffOn,
      fun x hx => ⟨fun h => (hfS x hx.1).1 h.1, fun h => ⟨(hfS x hx.1).2 h, hx.2⟩⟩,
      fun h => hv (by rw [h]; rfl)⟩
  have hR' : 1 < (1 + R) / 2 := by linarith
  obtain ⟨g, hg, hgS⟩ := exists_function_of_ball (r := (1 + R) / 2) (by linarith) (by linarith)
    hSc hyp
  have hz1 : ∀ z ∈ O, ‖z‖ ≤ 1 := fun z hz => mem_closedBall_zero_iff.1 (hO.2.2.1 hz)
  refine ⟨g, hg, fun z hz => (hSO z hz).symm.trans (hgS z (hz.trans_lt hR')).1, fun z hz => ?_⟩
  have hzS := (hSO z (hz1 z hz)).2 hz
  obtain ⟨U, f, hU, hzU, hf, hfS, v, hvt, hv⟩ := hS z hzS ((hz1 z hz).trans_lt hR)
  obtain ⟨h1, h2⟩ := hgS z ((hz1 z hz).trans_lt hR')
  refine ⟨v, hvt, fderiv_apply_ne_zero hf.contDiffAt hg.contDiffAt (h1.1 hzS) ?_ (h2 hzS) hv⟩
  filter_upwards [hU.mem_nhds hzU, isOpen_ball.mem_nhds (mem_ball_zero_iff.2
    ((hz1 z hz).trans_lt hR'))] with x hx hx'
  rw [← hfS x hx, (hgS x (mem_ball_zero_iff.1 hx')).1]

end ComparisonTheorems.WehrliEmbedded
