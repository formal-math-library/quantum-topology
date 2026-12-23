/-
The relative intersection number with a cylinder as a number of zeros.
-/
import Canon.Lemmas.EmbeddedContact.IndexLimits.Symmetry
import Canon.Lemmas.EmbeddedContact.SurfaceClass.CylinderCount

/-!
# Moving the cylinder over a closed orbit to a curve beside it

The relative intersection number of a surface with the cylinder over a closed orbit is the number of
intersections with the cylinder over a curve beside the orbit.  This curve is free as long as it is
near the orbit, moved a short way, so that it may have regular intersections only.

## Main results

* `EmbeddedContact.HasIntersectionNumber.beside`: the curves beside an orbit may be changed.
* `EmbeddedContact.HasRelativeIntersection.eventually_eq_count`: the relative intersection number is
  the number of points over a curve beside the orbit.
-/

open Filter Manifold3 Set SignedZeros Topology
open Canon.Models.RiemannSphereOnePoint
open scoped ContDiff Manifold Real

noncomputable section

namespace EmbeddedContact

attribute [local instance] sphereChartedSpace

/-- The points of a punctured surface over a closed set that misses its ends form a compact set. -/
theorem isCompact_setOf_snd_mem {M D : Type*} [TopologicalSpace M] [TopologicalSpace D]
    [CompactSpace D] [T1Space D] {A : Finset D} {f : D → ℝ × M} (hf : ContinuousOn f (A : Set D)ᶜ)
    {σ : D → ℤˣ} {C : D → Set M} (hC : ∀ p ∈ A, TendsToEnd (fun _ => f) p (σ p) (C p)) {K : Set M}
    (hK : IsClosed K) (hd : ∀ p ∈ A, Disjoint (C p) K) :
    IsCompact {z ∈ (A : Set D)ᶜ | (f z).2 ∈ K} := by
  refine (isClosed_of_closure_subset fun z hz => ?_).isCompact
  have hf' : ∃ᶠ x in 𝓝 z, x ∈ {z ∈ (A : Set D)ᶜ | (f z).2 ∈ K} := mem_closure_iff_frequently.1 hz
  by_cases hzA : z ∈ A
  · refine absurd ?_ hf'
    have h1 := (hC z hzA).near (hK.isOpen_compl.mem_nhdsSet.2 (hd z hzA).subset_compl_right)
    filter_upwards [eventually_nhdsWithin_iff.1 h1] with x hx hxK
    exact hx (fun e => hxK.1 (by rw [e]; exact hzA)) 0 (left_mem_Icc.2 zero_le_one) hxK.2
  · refine ⟨hzA, ?_⟩
    by_contra hzK
    refine absurd ?_ hf'
    have h1 : ContinuousAt f z :=
      hf.continuousAt (A.finite_toSet.isClosed.isOpen_compl.mem_nhds hzA)
    filter_upwards [h1.snd.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hzK)] with x hx hxK
    exact hx hxK.2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {γ γ' : ℝ → M}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {P : ℝ → M → M} {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {N : Set M}
  {κ η : M → ℂ} {u : Parametrisation M} {q : ℤ}

/-- **The curves beside an orbit** may be changed as long as they miss the ends of the surface. -/
theorem HasIntersectionNumber.beside [T2Space M] (hα : IsContactForm o α) (hγ : IsReebOrbit α γ T)
    (hΨ : IsOrbitTube α γ T Ψ) {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [CompactSpace D]
    [T2Space D] [IsManifold 𝓘(ℂ) ω D] {A : Finset D} {f : D → ℝ × M}
    (hf : ContinuousOn f (A : Set D)ᶜ) {σ : D → ℤˣ} {C : D → Set M}
    (hC : ∀ p ∈ A, TendsToEnd (fun _ => f) p (σ p) (C p) ∧ IsCompact (C p)) {w₀ w₁ : ℂ}
    (hd : ∀ w ∈ segment ℝ w₀ w₁, ∀ θ, ∀ p ∈ A, Ψ (θ, w) ∉ C p) {Q : M → M}
    (hQ : ∀ t, Q (γ (T * t)) = Ψ (t, w₀)) {q : ℤ}
    (h : HasIntersectionNumber α ((A : Set D)ᶜ ×ˢ (orbitCylinder γ T).interior) f
      ((orbitCylinder γ T).moved Q) q) :
    HasIntersectionNumber α ((A : Set D)ᶜ ×ˢ (orbitCylinder γ T).interior) f
      (fun x => cylinderPoint Ψ (chartZero x, w₁)) q := by
  have : T2Space (orbitCylinder γ T).Domain := inferInstanceAs (T2Space (OnePoint ℂ))
  have : CompactSpace (orbitCylinder γ T).Domain := inferInstanceAs (CompactSpace (OnePoint ℂ))
  have : IsManifold 𝓘(ℂ) ω (orbitCylinder γ T).Domain := sphere_isManifold
  let w (t : ℝ) : ℂ := (1 - t) • w₀ + t • w₁
  let c (t : ℝ) : ℝ := (1 - t) * (T / (2 * π)) + t
  let H (t : ℝ) (x : (orbitCylinder γ T).Domain) : ℝ × M :=
    (c t * (cylinderPoint Ψ (chartZero x, w t)).1, (cylinderPoint Ψ (chartZero x, w t)).2)
  have hw {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : w t ∈ segment ℝ w₀ w₁ :=
    ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel _ _, rfl⟩
  have hS : IsCompact (Ψ '' (univ ×ˢ segment ℝ w₀ w₁)) :=
    hΨ.isCompact_image (convexHull_pair (𝕜 := ℝ) w₀ w₁ ▸ (toFinite _).isCompact_convexHull ℝ)
  have hends (x) (hx : x ∈ (orbitCylinder γ T).punctures) :
      ∃ τ, (orbitCylinder γ T).IsEnd α x τ (range γ) 1 := by
    rcases mem_punctures_orbitCylinder.1 hx with rfl | rfl
    exacts [⟨_, isEnd_orbitCylinder_infty hγ⟩, ⟨_, isEnd_orbitCylinder_zero hγ⟩]
  choose! τ hτ using hends
  have hT := hγ.1
  have hH {t : ℝ} {ξ : ℂ} : H t (ξ : OnePoint ℂ) =
      (c t * Real.log ‖ξ‖, Ψ (ξ.arg / (2 * π), w t)) := by
    simp only [H, chartZero_coe, cylinderPoint, logPoint, Complex.log_re, Complex.log_im]
  have h0 : HasIntersectionNumber α ((A : Set D)ᶜ ×ˢ (orbitCylinder γ T).interior) f (H 0) q := by
    refine h.congr (fun _ _ => rfl) fun r hr => ?_
    obtain ⟨ξ, hξ, he⟩ := mem_interior_orbitCylinder.1 hr.2
    rw [← he, hH]
    refine Prod.ext (by simp [c, Parametrisation.moved, orbitCylinder]) ?_
    refine Eq.trans (congrArg Q ?_) ((hQ (ξ.arg / (2 * π))).trans (by simp [w]))
    show γ (T / (2 * π) * ξ.arg) = _
    rw [div_mul_eq_mul_div, mul_div_assoc]
  have h1 := h0.of_tendsToEnd (G := fun _ => f) (H := H) (A := A)
    (A' := (orbitCylinder γ T).punctures) (C' := fun _ => Ψ '' (univ ×ˢ segment ℝ w₀ w₁))
    (hf.comp continuousOn_snd fun r hr => hr.2) ?_ hC (σ' := τ)
    (fun p hp => ⟨⟨fun R => ?_, fun {N} hN => ?_⟩, hS⟩) fun p hp p' hp' _ => ?_
  · refine h1.congr (fun _ _ => rfl) fun r hr => ?_
    simp [H, c, w]
  · have h2 : ContinuousOn
        (fun r : ℝ × (orbitCylinder γ T).Domain => ((chartZero r.2, w r.1) : ℂ × ℂ))
        (Icc 0 1 ×ˢ ((orbitCylinder γ T).punctures : Set (orbitCylinder γ T).Domain)ᶜ) := by
      refine (chartZero.continuousOn.comp continuousOn_snd fun r hr => ?_).prodMk
        (Continuous.continuousOn (by fun_prop))
      obtain ⟨ξ, -, he⟩ := mem_interior_orbitCylinder.1 hr.2
      rw [chartZero_source, ← he]
      exact mem_range_self ξ
    have h3 := continuousOn_cylinderPoint hΨ.contMDiff hΨ.map_add_one h2 fun r hr => by
      obtain ⟨ξ, hξ, he⟩ := mem_interior_orbitCylinder.1 hr.2
      rw [← he]
      exact (chartZero_coe ξ).symm ▸ hξ
    exact ((Continuous.continuousOn (by fun_prop)).mul h3.fst).prodMk h3.snd
  · let m := min (T / (2 * π)) 1
    have hm : 0 < m := lt_min (div_pos hT Real.two_pi_pos) one_pos
    have h2 : ∀ᶠ x in 𝓝[≠] p, x ∈ (orbitCylinder γ T).interior :=
      nhdsNE_le_cofinite p (orbitCylinder γ T).punctures.finite_toSet.compl_mem_cofinite
    filter_upwards [h2, ((hτ p hp).tendsToEnd hα).height (T / (2 * π) * (|R| / m))]
      with x hx h3 t ht
    obtain ⟨ξ, hξ, rfl⟩ := mem_interior_orbitCylinder.1 hx
    have h4 : T / (2 * π) * (|R| / m) < (τ p : ℤ) * (T / (2 * π) * Real.log ‖ξ‖) := h3 0 (by simp)
    have h5 : |R| / m < (τ p : ℤ) * Real.log ‖ξ‖ := by
      refine lt_of_mul_lt_mul_left ?_ (div_pos hT Real.two_pi_pos).le
      linarith
    have h6 : m ≤ c t := by
      have h7 := mul_le_mul_of_nonneg_left (min_le_left (T / (2 * π)) 1) (sub_nonneg.2 ht.2)
      have h8 := mul_le_mul_of_nonneg_left (min_le_right (T / (2 * π)) 1) ht.1
      linarith
    rw [hH]
    calc R ≤ m * (|R| / m) := by rw [mul_div_cancel₀ _ hm.ne']; exact le_abs_self R
      _ < m * ((τ p : ℤ) * Real.log ‖ξ‖) := mul_lt_mul_of_pos_left h5 hm
      _ ≤ c t * ((τ p : ℤ) * Real.log ‖ξ‖) :=
        mul_le_mul_of_nonneg_right h6 ((by positivity : 0 ≤ |R| / m).trans h5.le)
      _ = (τ p : ℤ) * (c t * Real.log ‖ξ‖) := by ring
  · have h2 : ∀ᶠ x in 𝓝[≠] p, x ∈ (orbitCylinder γ T).interior :=
      nhdsNE_le_cofinite p (orbitCylinder γ T).punctures.finite_toSet.compl_mem_cofinite
    filter_upwards [h2] with x hx t ht
    obtain ⟨ξ, hξ, rfl⟩ := mem_interior_orbitCylinder.1 hx
    rw [hH]
    exact subset_of_mem_nhdsSet hN ⟨(_, w t), ⟨mem_univ _, hw ht⟩, rfl⟩
  · rw [disjoint_left]
    rintro _ hx ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩
    exact hd w hw θ p hp hx

/-- **The relative intersection number with a cylinder** is the number of points of the surface over
a curve beside the orbit. -/
theorem HasRelativeIntersection.eventually_eq_count [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hγ : IsReebOrbit α γ T)
    (h : HasRelativeIntersection α ψ u (orbitCylinder γ T) q) (hP : IsMotion P ψ)
    (hΨ : IsOrbitTube α γ T Ψ) (hΨP : ∀ θ a : ℝ, Ψ (θ, a) = P a (γ (T * θ)))
    (hc : IsTubeChart γ Ψ ρ N κ η) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ w in 𝓝 (ε : ℂ),
      (∀ z ∈ u.interior, (u.map z).2 ∈ N → η (u.map z).2 = w →
        jacobianSign (fun z => chartAt ℂ z) (fun z => η (u.map z).2 - w) z ≠ 0) →
      q = count (fun z => chartAt ℂ z) (fun z => η (u.map z).2 - w)
        {z ∈ u.interior | (u.map z).2 ∈ N} := by
  obtain ⟨σ, C, hC⟩ := h.1.exists_ends hα
  have hψγ : IsFrameOn α ψ (range γ) := by
    obtain ⟨_, _, _, h1, h2, -⟩ := h.2.1.2.2.2.2 _ (mem_punctures_orbitCylinder.2 (.inl rfl))
    exact (h1.unique (isEnd_orbitCylinder_infty hγ)).2.1 ▸ h2
  obtain ⟨hu1, hu2, hu3, hus, -⟩ := id h.1
  obtain ⟨hv1, -, hv3, -⟩ := id h.2.1
  have h0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
  filter_upwards [h.eventually_hasIntersectionNumber hα hJ he hP,
    h0.eventually (hc.eventually_volume_pos hα hΨ).eventually_nhds,
    (Finset.eventually_all u.punctures).2 fun p hp =>
      hP.eventually_notMem hα (hC p hp).2.1 ⟨γ, T, hγ, rfl⟩ hψγ] with ε h3 h4 h5
  have hCc : IsClosed (⋃ p ∈ u.punctures, C p) :=
    (u.punctures.isCompact_biUnion fun p hp => (hC p hp).1.2).isClosed
  have h6 : ∀ᶠ w in 𝓝 (ε : ℂ), ∀ θ, Ψ (θ, w) ∉ ⋃ p ∈ u.punctures, C p :=
    hΨ.eventually_forall_mem hCc.isOpen_compl fun θ hθ => by
      obtain ⟨p, hp, h6⟩ := mem_iUnion₂.1 hθ
      rw [hΨP] at h6
      exact h5 p hp _ (mem_range_self _) h6
  obtain ⟨r, hr, h7⟩ := Metric.eventually_nhds_iff_ball.1 h6
  filter_upwards [h4, Metric.ball_mem_nhds _ hr] with w hw hwr hreg
  have h8 := HasIntersectionNumber.beside hα hγ hΨ hus.continuousOn (fun p hp => (hC p hp).1)
    (w₀ := ε) (w₁ := w) (fun w' hw' θ p hp hx => h7 w' ((convex_ball _ _).segment_subset
      (Metric.mem_ball_self hr) hwr hw') θ (mem_biUnion hp hx)) (Q := P ε)
    (fun t => (hΨP t ε).symm) h3.2
  have h9 := hc.hasIntersectionNumber_cylinder hΨ (hΨ.shift hγ.1.ne' hw.2) hw.1.1 hw.1.2
    u.isOpen_interior hus ?_ hreg
  · exact HasIntersectionNumber.unique hα he (u.isOpen_interior.prod
      (orbitCylinder γ T).isOpen_interior) ((hus.continuousOn.comp continuousOn_fst fun r hr =>
        hr.1).prodMk (ContinuousOn.comp (g := fun x => cylinderPoint Ψ (chartZero x, w))
          (fun x hx => (contMDiffAt_cylinder hΨ hx).continuousAt.continuousWithinAt)
            continuousOn_snd fun r hr => hr.2)) h8 h9
  · have h10 := isCompact_setOf_snd_mem hus.continuousOn (fun p hp => (hC p hp).1.1)
      (hΨ.isCompact_image (isCompact_singleton (x := w))).isClosed fun p hp => disjoint_left.2 (by
        rintro _ hx ⟨⟨θ, _⟩, ⟨-, rfl⟩, rfl⟩
        exact h7 _ hwr θ (mem_biUnion hp hx))
    rw [← hc.setOf_mem_eq_image (by rintro _ rfl; exact hw.1)] at h10
    exact h10

end EmbeddedContact
