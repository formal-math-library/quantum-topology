/-
Curves in the annulus given by local equations.
-/
import Canon.Bordism.Higher.Submanifold
import Canon.Lemmas.AnnularIsotopy.AnnulusSegments
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Curves in the annulus given by local equations

A smooth curve in the plane is given near each of its points by one real equation with a nonzero
derivative.  Such equations also describe the curves in the annulus between two rectangles that
cross its boundary in the marked points.

## Main results

* `ComparisonTheorems.AnnularIsotopy.isSubmanifold_of_scalar`,
  `ComparisonTheorems.AnnularIsotopy.exists_scalar_of_isSubmanifold`: curves by real equations.
* `ComparisonTheorems.AnnularIsotopy.exists_isSubmanifold_of_equations`: a set that near each of its
  points consists of the regular zeros of a smooth function in the annulus, and that meets the
  boundary of the annulus transversally in the marked points, is the part in the annulus of a
  smooth curve of the plane.
* `ComparisonTheorems.AnnularIsotopy.isShading_sign`: the sign of a function with regular zeros changes
  across its zeros.
-/

open Set HigherBord PlanarAlgebra
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-! ### Curves in the plane by one real equation -/

section Scalar

variable {M : Set ℂ} {p : ℂ} {g : ℂ → ℝ}

/-- A real function with a nonzero derivative is a local equation of the set of its zeros. -/
theorem isLocalEquation_of_scalar (hg : ContDiff ℝ ∞ g) (h : fderiv ℝ g p ≠ 0)
    (hM : ∀ᶠ z in 𝓝 p, z ∈ M ↔ g z = 0) : IsLocalEquation M p (fun z (_ : Fin 1) => g z) := by
  have hd : HasFDerivAt (fun z (_ : Fin 1) => g z)
      (ContinuousLinearMap.pi fun _ : Fin 1 => fderiv ℝ g p) p :=
    hasFDerivAt_pi.2 fun _ => (hg.differentiable (by simp) p).hasFDerivAt
  refine ⟨contDiff_pi.2 fun _ => hg, ?_, ?_⟩
  · rw [hd.fderiv]
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ g p v ≠ 0 := by
      by_contra h'
      push Not at h'
      exact h (ContinuousLinearMap.ext h')
    intro w
    refine ⟨(w 0 / fderiv ℝ g p v) • v, funext fun i => ?_⟩
    rw [map_smul, Pi.smul_apply, ContinuousLinearMap.pi_apply, smul_eq_mul, div_mul_cancel₀ _ hv,
      Subsingleton.elim i 0]
  · obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hM
    refine ⟨U, hUo, hpU, ?_⟩
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, funext_iff, Pi.zero_apply]
    exact ⟨fun hz => ⟨fun _ => (hU z hz.2).1 hz.1, hz.2⟩, fun hz => ⟨(hU z hz.2).2 (hz.1 0), hz.2⟩⟩

/-- A set that near each of its points is the set of the zeros of a real function with a nonzero
derivative is a smooth curve. -/
theorem isSubmanifold_of_scalar
    (h : ∀ p ∈ M, ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧ ∀ᶠ z in 𝓝 p, z ∈ M ↔ g z = 0) :
    IsSubmanifold 1 M := by
  intro p hp
  obtain ⟨g, hg, hd, hM⟩ := h p hp
  exact ⟨1, _, by simp [Complex.finrank_real_complex], isLocalEquation_of_scalar hg hd hM⟩

/-- The height is regular on a curve where the derivative of an equation of the curve does not
vanish on horizontal vectors. -/
theorem isSubmersiveOnAt_im_of_scalar (hp : p ∈ M) (hg : ContDiff ℝ ∞ g) (h : fderiv ℝ g p 1 ≠ 0)
    (hM : ∀ᶠ z in 𝓝 p, z ∈ M ↔ g z = 0) : IsSubmersiveOnAt 1 M Complex.imLm ⊤ p := by
  have h0 : fderiv ℝ g p ≠ 0 := fun h' => h (by rw [h']; rfl)
  have hd : HasFDerivAt (fun z (_ : Fin 1) => g z)
      (ContinuousLinearMap.pi fun _ : Fin 1 => fderiv ℝ g p) p :=
    hasFDerivAt_pi.2 fun _ => (hg.differentiable (by simp) p).hasFDerivAt
  refine ⟨hp, 1, _, by simp [Complex.finrank_real_complex], isLocalEquation_of_scalar hg h0 hM,
    fun _ _ => trivial, fun w _ => ?_⟩
  refine ⟨w • Complex.I - (w * fderiv ℝ g p Complex.I / fderiv ℝ g p 1) • (1 : ℂ), ?_, by simp⟩
  rw [hd.fderiv, map_sub, map_smul, map_smul]
  ext i
  simp [h]

/-- A submanifold of dimension one of the plane has a real equation near each of its points. -/
theorem exists_scalar_of_isSubmanifold (hM : IsSubmanifold 1 M) (hp : p ∈ M) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧ ∀ᶠ z in 𝓝 p, z ∈ M ↔ g z = 0 := by
  obtain ⟨c, F, hc, hF, hs, U, hU, hpU, hMU⟩ := hM p hp
  obtain rfl : c = 1 := by rw [Complex.finrank_real_complex] at hc; omega
  have hd : HasFDerivAt (fun z => F z 0)
      ((ContinuousLinearMap.proj 0).comp (fderiv ℝ F p)) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.comp p
      (hF.differentiable (by simp) p).hasFDerivAt
  refine ⟨fun z => F z 0, contDiff_pi.1 hF 0, fun h => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hs 1
    have h1 : fderiv ℝ F p v 0 = 0 := by
      have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hd.fderiv.symm.trans h)
      simpa using this
    rw [hv] at h1
    exact one_ne_zero h1
  · filter_upwards [hU.mem_nhds hpU] with z hz
    have h1 := Set.ext_iff.1 hMU z
    simp only [mem_inter_iff, hz, and_true, mem_preimage, mem_singleton_iff] at h1
    rw [h1]
    exact ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h⟩

/-- Where the height is regular on a curve, the curve has a real equation whose derivative does not
vanish on horizontal vectors. -/
theorem exists_scalar_of_isSubmersiveOnAt (h : IsSubmersiveOnAt 1 M Complex.imLm ⊤ p) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p 1 ≠ 0 ∧ ∀ᶠ z in 𝓝 p, z ∈ M ↔ g z = 0 := by
  obtain ⟨hp, c, F, hc, ⟨hF, hs, U, hU, hpU, hMU⟩, -, hT⟩ := h
  obtain rfl : c = 1 := by rw [Complex.finrank_real_complex] at hc; omega
  have hd : HasFDerivAt (fun z => F z 0)
      ((ContinuousLinearMap.proj 0).comp (fderiv ℝ F p)) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.comp p
      (hF.differentiable (by simp) p).hasFDerivAt
  refine ⟨fun z => F z 0, contDiff_pi.1 hF 0, fun h => ?_, ?_⟩
  · have h1 : fderiv ℝ F p 1 = 0 := by
      rw [hd.fderiv] at h
      ext i
      rw [Subsingleton.elim i 0]
      exact h
    obtain ⟨e, he, he'⟩ := hT 1 trivial
    obtain ⟨v, hv⟩ := hs 1
    have h2 : v = v.re • (1 : ℂ) + v.im • (e - e.re • (1 : ℂ)) := by
      have h3 : e.im = 1 := he'
      apply Complex.ext <;> simp [h3]
    rw [h2, map_add, map_smul, map_smul, map_sub, map_smul, h1, he] at hv
    have := congrFun hv 0
    simp at this
  · filter_upwards [hU.mem_nhds hpU] with z hz
    have h1 := Set.ext_iff.1 hMU z
    simp only [mem_inter_iff, hz, and_true, mem_preimage, mem_singleton_iff] at h1
    rw [h1]
    exact ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h⟩

/-- A function that vanishes at the points just behind `p` in the direction `v` has the derivative
zero in this direction. -/
theorem fderiv_apply_eq_zero {v : ℂ} (hg : DifferentiableAt ℝ g p) (h0 : g p = 0)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, g (p + t • v) = 0) : fderiv ℝ g p v = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • v) := by simpa using hg.hasFDerivAt
  have h3 := (h2.comp_hasDerivAt (0 : ℝ) h1).hasDerivWithinAt (s := Ioi 0)
  exact (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ h3
    ((hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr_of_eventuallyEq h (by simpa using h0))

end Scalar

/-! ### The marked points -/

variable {j k : ℕ}

/-- A marked point lies inside a horizontal edge of one of the two boundary rectangles. -/
theorem eventually_add_mem_frontier {p : ℂ} (hp : p ∈ annulusMarks j k) :
    ∀ᶠ t : ℝ in 𝓝 0, p + t ∈ frontier (annulus j k) := by
  have hcont : ∀ x : ℝ, Filter.Tendsto (fun t : ℝ => x + t) (𝓝 0) (𝓝 x) := fun x => by
    have : Continuous fun t : ℝ => x + t := by fun_prop
    simpa using this.tendsto 0
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rcases mem_annulusMarks.1 hp with ⟨⟨i, h1, h2, h3⟩, h⟩ | ⟨⟨i, h1, h2, h3⟩, h⟩
  · have h4 : 0 < p.re := by rw [h3]; exact_mod_cast h1
    have h5 : p.re < j + 1 := by rw [h3]; exact_mod_cast Nat.lt_succ_of_le h2
    filter_upwards [(hcont _).eventually (Ioo_mem_nhds h4 h5)] with t ht
    rw [mem_frontier_annulus, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero]
    refine Or.inr ⟨⟨ht.1.le, ht.2.le⟩, ?_, Or.inr (Or.inr h)⟩
    rcases h with h | h <;> simp [h]
  · have h6 : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h7 : (i : ℝ) ≤ k := by exact_mod_cast h2
    have h4 : -(1 / 2) < p.re := by rw [h3]; nlinarith
    have h5 : p.re < (j + 2) * (k + 1) - 1 / 2 := by rw [h3]; nlinarith
    filter_upwards [(hcont _).eventually (Ioo_mem_nhds h4 h5)] with t ht
    rw [mem_frontier_annulus, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero]
    refine Or.inl ⟨⟨ht.1.le, ht.2.le⟩, ?_, Or.inr (Or.inr h)⟩
    rcases h with h | h <;> rw [h] <;> constructor <;> linarith

/-! ### Sets with local equations in the annulus -/

/-- Let `T` be a set that near each of its points consists of the zeros in the annulus of a smooth
function with nonzero derivative, and that meets the boundary of the annulus exactly in the marked
points, where these derivatives do not vanish on horizontal vectors.  Then `T` is the part in the
annulus of a smooth curve of the plane that meets the boundary of the annulus in the same way. -/
theorem exists_isSubmanifold_of_equations {T : Set ℂ}
    (hfr : T ∩ frontier (annulus j k) = annulusMarks j k)
    (h : ∀ p ∈ T, ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧
      (p ∈ annulusMarks j k → fderiv ℝ g p 1 ≠ 0) ∧
      ∀ᶠ q in 𝓝 p, q ∈ T ↔ q ∈ annulus j k ∧ g q = 0) :
    ∃ M, IsSubmanifold 1 M ∧ M ∩ annulus j k = T ∧
      M ∩ frontier (annulus j k) = annulusMarks j k ∧
      ∀ p ∈ annulusMarks j k, IsSubmersiveOnAt 1 M Complex.imLm ⊤ p := by
  have hA : IsClosed (annulus j k) := isClosed_annulus j k
  have hTA : T ⊆ annulus j k := fun p hp => by
    obtain ⟨g, -, -, -, hg⟩ := h p hp
    exact (hg.self_of_nhds.1 hp).1
  have hmT : annulusMarks j k ⊆ T := fun p hp => (hfr.ge hp).1
  choose! g hg hd hm hT using h
  obtain ⟨V, hV, hdisj⟩ := (finite_annulusMarks j k).t2_separation
  have hW : ∀ p ∈ annulusMarks j k, ∃ W, IsOpen W ∧ p ∈ W ∧ W ⊆ V p ∧ ∀ q ∈ W,
      (q ∈ T ↔ q ∈ annulus j k ∧ g p q = 0) ∧ fderiv ℝ (g p) q ≠ 0 := fun p hp => by
    have h1 : ∀ᶠ q in 𝓝 p, fderiv ℝ (g p) q ≠ 0 :=
      ((hg p (hmT hp)).continuous_fderiv (by simp)).continuousAt.eventually_ne (hd p (hmT hp))
    obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1
      ((hT p (hmT hp)).and (h1.and ((hV p).2.mem_nhds (hV p).1)))
    exact ⟨W, hWo, hpW, fun q hq => (hW q hq).2.2, fun q hq => ⟨(hW q hq).1, (hW q hq).2.1⟩⟩
  choose! W hWo hpW hWV hWT using hW
  let M : Set ℂ := T ∪ {q | ∃ p ∈ annulusMarks j k, q ∈ W p ∧ g p q = 0}
  have hMA : M ∩ annulus j k = T := by
    refine Subset.antisymm ?_ fun q hq => ⟨Or.inl hq, hTA hq⟩
    rintro q ⟨hq | ⟨p, hp, hqW, hq0⟩, hqA⟩
    · exact hq
    · exact (hWT p hp q hqW).1.2 ⟨hqA, hq0⟩
  have hMW : ∀ p ∈ annulusMarks j k, ∀ q ∈ W p, q ∈ M ↔ g p q = 0 := fun p hp q hq => by
    refine ⟨?_, fun h => Or.inr ⟨p, hp, hq, h⟩⟩
    rintro (hqT | ⟨p', hp', hqW, hq0⟩)
    · exact ((hWT p hp q hq).1.1 hqT).2
    · obtain rfl : p = p' := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj hp hp' hne) (hWV p hp hq) (hWV p' hp' hqW)
      exact hq0
  refine ⟨M, isSubmanifold_of_scalar ?_, hMA, ?_, fun p hp => ?_⟩
  · intro q hq
    by_cases hqW : ∃ p ∈ annulusMarks j k, q ∈ W p
    · obtain ⟨p, hp, hqW⟩ := hqW
      exact ⟨g p, hg p (hmT hp), (hWT p hp q hqW).2, by
        filter_upwards [(hWo p hp).mem_nhds hqW] with z hz using hMW p hp z hz⟩
    · have hqT : q ∈ T := hq.resolve_right fun ⟨p, hp, hqp, _⟩ => hqW ⟨p, hp, hqp⟩
      have hqi : q ∈ interior (annulus j k) := by
        by_contra hqi
        have hqm : q ∈ annulusMarks j k := hfr ▸ ⟨hqT, subset_closure (hTA hqT), hqi⟩
        exact hqW ⟨q, hqm, hpW q hqm⟩
      refine ⟨g q, hg q hqT, hd q hqT, ?_⟩
      filter_upwards [isOpen_interior.mem_nhds hqi, hT q hqT] with z hz hz'
      have hzA := interior_subset hz
      have h1 := Set.ext_iff.1 hMA z
      simp only [mem_inter_iff, hzA, and_true] at h1
      rw [h1, hz']
      exact ⟨fun h => h.2, fun h => ⟨hzA, h⟩⟩
  · rw [← hfr, ← hMA, inter_assoc, inter_eq_self_of_subset_right hA.frontier_subset]
  · exact isSubmersiveOnAt_im_of_scalar (Or.inl (hmT hp)) (hg p (hmT hp)) (hm p (hmT hp) hp) (by
      filter_upwards [(hWo p hp).mem_nhds (hpW p hp)] with z hz using hMW p hp z hz)

/-- Near a zero at which a function changes along a line in the set `U`, it takes values of both
signs in `U`. -/
theorem mem_closure_pos_and_neg {g : ℂ → ℝ} {p v : ℂ} {U : Set ℂ} (hg : DifferentiableAt ℝ g p)
    (h0 : g p = 0) (hv : fderiv ℝ g p v ≠ 0) (hU : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ U) :
    p ∈ closure {q ∈ U | 0 < g q} ∧ p ∈ closure {q ∈ U | g q < 0} := by
  have hcont : Filter.Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
    have : Continuous fun t : ℝ => p + t • v := by fun_prop
    simpa using this.tendsto 0
  have hline : HasDerivAt (fun t : ℝ => g (p + t • v)) (fderiv ℝ g p v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have h2 : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • v) := by
      simpa using hg.hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hslope := hasDerivAt_iff_tendsto_slope.1 hline
  have hval : ∀ t : ℝ, slope (fun t : ℝ => g (p + t • v)) 0 t = t⁻¹ * g (p + t • v) := fun t => by
    simp [slope_def_field, h0, div_eq_inv_mul]
  have hside : ∀ s : Set ℝ, s ⊆ {0}ᶜ → (𝓝[s] (0 : ℝ)).NeBot → ∀ P : ℝ → Prop,
      (∀ t ∈ s, 0 < fderiv ℝ g p v * (t⁻¹ * g (p + t • v)) → P (g (p + t • v))) →
      p ∈ closure {q ∈ U | P (g q)} := fun s hs hne P hP => by
    refine mem_closure_of_tendsto (hcont.mono_left (nhdsWithin_le_nhds (s := s))) ?_
    have h1 : ∀ᶠ t in 𝓝[s] (0 : ℝ), 0 < fderiv ℝ g p v * (t⁻¹ * g (p + t • v)) := by
      have h2 := (hslope.const_mul (fderiv ℝ g p v)).eventually
        (lt_mem_nhds (mul_self_pos.2 hv))
      filter_upwards [h2.filter_mono (nhdsWithin_mono 0 hs)] with t ht
      rwa [hval] at ht
    filter_upwards [h1, hU.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h2 h3 h4
    exact ⟨h3, hP t h4 h2⟩
  have hp : (𝓝[Ioi 0] (0 : ℝ)).NeBot := inferInstance
  have hn : (𝓝[Iio 0] (0 : ℝ)).NeBot := inferInstance
  have hps : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun t ht => (ne_of_gt ht : t ≠ 0)
  have hns : Iio (0 : ℝ) ⊆ {0}ᶜ := fun t ht => (ne_of_lt ht : t ≠ 0)
  rcases hv.lt_or_gt with h | h
  · refine ⟨hside _ hns hn (0 < ·) fun t ht h1 => ?_, hside _ hps hp (· < 0) fun t ht h1 => ?_⟩
    · have h2 := neg_of_mul_pos_right h1 h.le
      exact pos_of_mul_neg_right h2 (inv_nonpos.2 (le_of_lt ht))
    · have h2 := neg_of_mul_pos_right h1 h.le
      exact neg_of_mul_neg_right h2 (inv_nonneg.2 (le_of_lt ht))
  · refine ⟨hside _ hps hp (0 < ·) fun t ht h1 => ?_, hside _ hns hn (· < 0) fun t ht h1 => ?_⟩
    · have h2 := pos_of_mul_pos_right h1 h.le
      exact pos_of_mul_pos_right h2 (inv_nonneg.2 (le_of_lt ht))
    · have h2 := pos_of_mul_pos_right h1 h.le
      exact neg_of_mul_pos_right h2 (inv_nonpos.2 (le_of_lt ht))

/-- The annulus `A_{j,k}` is compact. -/
theorem isCompact_annulus (j k : ℕ) : IsCompact (annulus j k) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_annulus j k) ?_
  rw [annulus_eq_diff]
  exact ((Metric.isBounded_Icc _ _).reProdIm (Metric.isBounded_Icc _ _)).subset sdiff_subset

/-- The sign of a function with regular zeros is a checkerboard shading of what its zeros leave of
the annulus, if at marked points the function changes in the horizontal direction. -/
theorem isShading_sign {G : ℂ → ℝ} (hG : ContinuousOn G (annulus j k))
    (hfr : ∀ p ∈ frontier (annulus j k), G p = 0 → p ∈ annulusMarks j k)
    (hreg : ∀ p ∈ annulus j k, G p = 0 → ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧
      (p ∈ annulusMarks j k → fderiv ℝ g p 1 ≠ 0) ∧ ∀ᶠ q in 𝓝 p, q ∈ annulus j k → G q = g q) :
    ContinuousOn (fun z => decide (0 < G z)) (annulus j k \ {z ∈ annulus j k | G z = 0}) ∧
      ∀ p ∈ {z ∈ annulus j k | G z = 0}, ∀ c,
        p ∈ closure {q ∈ annulus j k \ {z ∈ annulus j k | G z = 0} | decide (0 < G q) = c} := by
  refine ⟨fun z hz => ?_, fun p hp c => ?_⟩
  · have hz0 : G z ≠ 0 := fun h => hz.2 ⟨hz.1, h⟩
    have hGz : ContinuousWithinAt G (annulus j k \ {z ∈ annulus j k | G z = 0}) z :=
      (hG z hz.1).mono sdiff_subset
    rcases hz0.lt_or_gt with h | h
    · refine (continuousWithinAt_const (b := false)).congr_of_eventuallyEq ?_
        (decide_eq_false h.not_gt)
      filter_upwards [hGz.eventually (gt_mem_nhds h)] with w hw using decide_eq_false hw.not_gt
    · refine (continuousWithinAt_const (b := true)).congr_of_eventuallyEq ?_ (decide_eq_true h)
      filter_upwards [hGz.eventually (lt_mem_nhds h)] with w hw using decide_eq_true hw
  · obtain ⟨g, hg, hd, hm, hGg⟩ := hreg p hp.1 hp.2
    have hg0 : g p = 0 := (hGg.self_of_nhds hp.1).symm.trans hp.2
    obtain ⟨v, hv, hU⟩ : ∃ v, fderiv ℝ g p v ≠ 0 ∧ ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ annulus j k := by
      by_cases hpm : p ∈ annulusMarks j k
      · refine ⟨1, hm hpm, ?_⟩
        filter_upwards [eventually_add_mem_frontier hpm] with t ht
        exact (isClosed_annulus j k).frontier_subset (by simpa using ht)
      · obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ g p v ≠ 0 := by
          by_contra h
          push Not at h
          exact hd (ContinuousLinearMap.ext h)
        refine ⟨v, hv, ?_⟩
        have hpi : annulus j k ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 (by
          by_contra h
          exact hpm (hfr p ⟨subset_closure hp.1, h⟩ hp.2))
        have hcont : Filter.Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
          have : Continuous fun t : ℝ => p + t • v := by fun_prop
          simpa using this.tendsto 0
        exact hcont.eventually hpi
    have hcont : Filter.Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
      have : Continuous fun t : ℝ => p + t • v := by fun_prop
      simpa using this.tendsto 0
    have hcl := mem_closure_pos_and_neg (U := {q ∈ annulus j k | G q = g q})
      (hg.differentiable (by simp) p) hg0 hv (by
        filter_upwards [hU, hcont.eventually hGg] with t h1 h2 using ⟨h1, h2 h1⟩)
    cases c
    · refine closure_mono ?_ hcl.2
      rintro q ⟨⟨hqA, hq⟩, hq0⟩
      rw [← hq] at hq0
      exact ⟨⟨hqA, fun h => hq0.ne h.2⟩, decide_eq_false hq0.not_gt⟩
    · refine closure_mono ?_ hcl.1
      rintro q ⟨⟨hqA, hq⟩, hq0⟩
      rw [← hq] at hq0
      exact ⟨⟨hqA, fun h => hq0.ne' h.2⟩, decide_eq_true hq0⟩

end ComparisonTheorems.AnnularIsotopy
