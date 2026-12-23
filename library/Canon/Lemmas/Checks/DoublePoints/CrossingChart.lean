/-
Coordinates near a double point of a singular link in which its two strands are axes.
-/
import Canon.Lemmas.Checks.DoublePoints.Shrink
import Canon.Lemmas.Clasper.TreeSurgery.GenericTranslation
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Coordinates at a double point

Two smooth curves that meet in an interior point of a 3-manifold with independent velocities are,
near that point, the first two axes of positively oriented coordinates.  At a double point of a
singular link this gives coordinates in which its two strands are axes.

## Main results

* `Checks.DoublePoints.exists_coordinates`: the coordinates of two curves.
* `Checks.DoublePoints.exists_isCrossingChart`: the coordinates at a double point.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Clasper Filter

noncomputable section

namespace Checks.DoublePoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {a c : ℕ} {P : Fin a × Bool → M}

omit [FiniteDimensional ℝ E] in
/-- Two independent tangent vectors of a 3-manifold begin a positively oriented frame. -/
theorem exists_isPositiveFrame (o : Manifold.Orientation I M) (p : M) (h3 : finrank ℝ E = 3)
    {v₀ v₁ : E} (hv : LinearIndependent ℝ ![v₀, v₁]) : ∃ w, IsPositiveFrame o p ![v₀, v₁, w] := by
  obtain ⟨w, hw⟩ := exists_linearIndependent_snoc_of_lt_finrank hv (by omega)
  have e : Fin.snoc ![v₀, v₁] w = ![v₀, v₁, w] := funext fun i => by fin_cases i <;> rfl
  rw [e] at hw
  rcases isPositiveFrame_or_neg o p h3 hw with h | h
  · exact ⟨w, h⟩
  · exact ⟨-w, h.neg (neg_neg (o.toFun p)).symm⟩

/-- **Coordinates of two curves.**  Two smooth curves that meet in an interior point are, near that
point, the first two axes of coordinates, if their velocities and the vector `w` form a basis; the
vector `w` is then the third coordinate vector. -/
theorem exists_coordinates {p : M} (hp : p ∈ I.interior M) (h3 : finrank ℝ E = 3) {α β : ℝ → M}
    {t₀ s₀ : ℝ} (hα : ∀ᶠ t in 𝓝 t₀, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ α t)
    (hβ : ∀ᶠ s in 𝓝 s₀, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ β s) (hαp : α t₀ = p) (hβp : β s₀ = p) {w : E}
    (hw : LinearIndependent ℝ (![mfderiv 𝓘(ℝ, ℝ) I α t₀ (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) I β s₀ (1 : ℝ),
      w] : Fin 3 → E)) :
    ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      ContMDiffOn I (𝓡 3) ∞ φ φ.source ∧ ContMDiffOn (𝓡 3) I ∞ φ.symm φ.target ∧
      φ.source ⊆ I.interior M ∧ p ∈ φ.source ∧ φ p = 0 ∧
      (∀ i, coordVector I φ i 0 = (![mfderiv 𝓘(ℝ, ℝ) I α t₀ (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) I β s₀ (1 : ℝ), w] : Fin 3 → E) i) ∧
      (∀ᶠ t in 𝓝 t₀, (t - t₀) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ φ.target ∧
        α t = φ.symm ((t - t₀) • EuclideanSpace.single 0 1)) ∧
      ∀ᶠ s in 𝓝 s₀, (s - s₀) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ φ.target ∧
        β s = φ.symm ((s - s₀) • EuclideanSpace.single 1 1) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : ∀ {κ : ℝ → M} {r₀ : ℝ}, (∀ᶠ r in 𝓝 r₀, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ κ r) → κ r₀ = p →
      (∀ᶠ r in 𝓝 (0 : ℝ), κ (r₀ + r) ∈ (extChartAt I p).source ∧
        ContDiffAt ℝ ∞ (fun r => extChartAt I p (κ (r₀ + r))) r) ∧
      HasDerivAt (fun r => extChartAt I p (κ (r₀ + r))) (mfderiv 𝓘(ℝ, ℝ) I κ r₀ (1 : ℝ)) 0 := by
    intro κ r₀ hκ hκp
    have hs : Tendsto (fun r : ℝ => r₀ + r) (𝓝 0) (𝓝 r₀) := by
      simpa using (continuous_const_add r₀).tendsto (0 : ℝ)
    subst hκp
    have hκ₀ := hκ.self_of_nhds
    have hsrc : ∀ᶠ r in 𝓝 r₀, κ r ∈ (extChartAt I (κ r₀)).source :=
      hκ₀.continuousAt.eventually_mem (extChartAt_source_mem_nhds _)
    constructor
    · filter_upwards [hs.eventually hsrc, hs.eventually hκ] with r hr hr'
      refine ⟨hr, contMDiffAt_iff_contDiffAt.1 ?_⟩
      exact (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hr)).comp r
        (hr'.comp r (contDiff_const.add contDiff_id).contMDiff.contMDiffAt)
    · have h1 : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I (κ r₀)) (κ r₀)
          (ContinuousLinearMap.id ℝ E) := by
        have := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (κ r₀))).hasMFDerivAt
        rwa [mfderiv_extChartAt_self] at this
      have h2 : HasFDerivAt (extChartAt I (κ r₀) ∘ κ)
          (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) I κ r₀) r₀ :=
        hasMFDerivAt_iff_hasFDerivAt.1 (h1.comp r₀ (hκ₀.mdifferentiableAt hn).hasMFDerivAt)
      have h3 : HasDerivAt (fun r => r₀ + r) 1 (0 : ℝ) := (hasDerivAt_id _).const_add r₀
      have h4 := (show HasFDerivAt (extChartAt I (κ r₀) ∘ κ)
        (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) I κ r₀) (r₀ + 0) by rwa [add_zero]
        ).comp_hasDerivAt (0 : ℝ) h3
      exact h4
  obtain ⟨hα', hdα⟩ := hd hα hαp
  obtain ⟨hβ', hdβ⟩ := hd hβ hβp
  set ψ := extChartAt I p with hψ
  set u : E := mfderiv 𝓘(ℝ, ℝ) I α t₀ (1 : ℝ) with hu
  set v : E := mfderiv 𝓘(ℝ, ℝ) I β s₀ (1 : ℝ) with hv
  let π : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hπ : ∀ i, Tendsto (π i) (𝓝 0) (𝓝 0) := fun i => by
    simpa using (π i).continuous.tendsto 0
  let G : EuclideanSpace ℝ (Fin 3) → E := fun z =>
    ψ (α (t₀ + π 0 z)) + ψ (β (s₀ + π 1 z)) - ψ p + π 2 z • w
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E :=
    (π 0).smulRight u + (π 1).smulRight v + (π 2).smulRight w
  have hD : ∀ z, D z = z 0 • u + z 1 • v + z 2 • w := fun _ => rfl
  have hG0 : G 0 = ψ p := by simp [G, hαp, hβp]
  have hGd : HasFDerivAt G D 0 := by
    have h1 : HasFDerivAt (fun z => ψ (α (t₀ + π 0 z))) ((π 0).smulRight u) 0 := by
      have h := hdα.hasFDerivAt
      rw [show (0 : ℝ) = π 0 0 by simp] at h
      refine (h.comp 0 (π 0).hasFDerivAt).congr_fderiv ?_
      ext z
      simp
    have h2 : HasFDerivAt (fun z => ψ (β (s₀ + π 1 z))) ((π 1).smulRight v) 0 := by
      have h := hdβ.hasFDerivAt
      rw [show (0 : ℝ) = π 1 0 by simp] at h
      refine (h.comp 0 (π 1).hasFDerivAt).congr_fderiv ?_
      ext z
      simp
    exact ((h1.add h2).sub_const _).add ((π 2).hasFDerivAt.smul_const w)
  have hGs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ G z := by
    filter_upwards [(hπ 0).eventually hα', (hπ 1).eventually hβ'] with z h1 h2
    exact (((h1.2.comp z (π 0).contDiff.contDiffAt).add (h2.2.comp z (π 1).contDiff.contDiffAt)).sub
      contDiffAt_const).add ((π 2).contDiff.contDiffAt.smul contDiffAt_const)
  have hpt : ψ p ∈ interior ψ.target := ModelWithCorners.isInteriorPoint_iff.1 hp
  have hGt : ∀ᶠ z in 𝓝 0, G z ∈ interior ψ.target :=
    hGd.continuousAt.eventually_mem (isOpen_interior.mem_nhds (hG0.symm ▸ hpt))
  have hψs : ∀ y ∈ interior ψ.target, ContMDiffAt 𝓘(ℝ, E) I ∞ ψ.symm y := fun y hy =>
    (contMDiffOn_extChartAt_symm p).contMDiffAt (mem_interior_iff_mem_nhds.1 hy)
  have hf : ∀ᶠ z in 𝓝 0, ContMDiffAt (𝓡 3) I ∞ (ψ.symm ∘ G) z := by
    filter_upwards [hGs, hGt] with z h1 h2
    exact (hψs _ h2).comp z h1.contMDiffAt
  have hψd : HasMFDerivAt 𝓘(ℝ, E) I ψ.symm (ψ p) (ContinuousLinearMap.id ℝ E) := by
    have h := ((hψs _ hpt).mdifferentiableAt hn).hasMFDerivAt
    rwa [← mfderivWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.1 hpt)
      (extChartAt_target_subset_range p)), mfderivWithin_range_extChartAt_symm] at h
  have hfd : mfderiv (𝓡 3) I (ψ.symm ∘ G) 0 = D :=
    ((show HasMFDerivAt 𝓘(ℝ, E) I ψ.symm (G 0) (ContinuousLinearMap.id ℝ E) from
      hG0.symm ▸ hψd).comp 0 hGd.hasMFDerivAt).mfderiv
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun z hz => ?_
    have h := Fintype.linearIndependent_iff.1 hw (fun i => z i) (by
      simpa [Fin.sum_univ_three, hD] using hz)
    ext i
    simpa using h i
  have hbij : Bijective (mfderiv (𝓡 3) I (ψ.symm ∘ G) 0) := by
    rw [hfd]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E)) (by simp [h3])).1 hinj⟩
  obtain ⟨Ψ, h0, hΨ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv hn
    BoundarylessManifold.isInteriorPoint hf hbij
  have hΨ0 : Ψ 0 = p := by
    rw [← hΨ h0, comp_apply, hG0]
    exact extChartAt_to_inv p
  have hax : ∀ (i : Fin 3) {κ : ℝ → M} {r₀ : ℝ}, (∀ᶠ r in 𝓝 0, κ (r₀ + r) ∈ ψ.source) →
      (∀ r : ℝ, G (r • EuclideanSpace.single i 1) = ψ (κ (r₀ + r))) →
      ∀ᶠ t in 𝓝 r₀, (t - r₀) • EuclideanSpace.single i (1 : ℝ) ∈ Ψ.source ∧
        κ t = Ψ ((t - r₀) • EuclideanSpace.single i 1) := fun i κ r₀ hκ hG => by
    have ht : Tendsto (fun t => t - r₀) (𝓝 r₀) (𝓝 0) := by
      simpa using (continuous_sub_right r₀).tendsto r₀
    have ht' : Tendsto (fun t => (t - r₀) • EuclideanSpace.single i (1 : ℝ)) (𝓝 r₀) (𝓝 0) := by
      simpa using ht.smul_const (EuclideanSpace.single i (1 : ℝ))
    filter_upwards [ht.eventually hκ, ht'.eventually_mem (Ψ.open_source.mem_nhds h0)] with t h1 h2
    refine ⟨h2, ?_⟩
    rw [add_sub_cancel] at h1
    have h3 := (hG (t - r₀)).trans (by rw [add_sub_cancel])
    exact ((ψ.left_inv h1).symm.trans (congrArg ψ.symm h3.symm)).trans (hΨ h2)
  refine ⟨Ψ.toOpenPartialHomeomorph.symm, Ψ.contMDiffOn_invFun, Ψ.contMDiffOn_toFun, ?_, ?_, ?_,
    fun i => ?_, ?_, ?_⟩
  · intro q hq
    have hz := Ψ.toOpenPartialHomeomorph.map_target hq
    have := ((Ψ.isLocalDiffeomorphAt _ _ _ hz).isInteriorPoint_iff hn).1
      BoundarylessManifold.isInteriorPoint
    rwa [show Ψ (Ψ.toOpenPartialHomeomorph.symm q) = q from
      Ψ.toOpenPartialHomeomorph.right_inv hq] at this
  · rw [← hΨ0]
    exact Ψ.toOpenPartialHomeomorph.map_source h0
  · rw [← hΨ0]
    exact Ψ.toOpenPartialHomeomorph.left_inv h0
  · have h1 : mfderiv (𝓡 3) I Ψ 0 = D := by
      rw [← hfd]
      exact (hΨ.symm.eventuallyEq_of_mem (Ψ.open_source.mem_nhds h0)).mfderiv_eq
    refine (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] E =>
      A (EuclideanSpace.single i (1 : ℝ))) h1).trans ((hD _).trans ?_)
    fin_cases i <;> simp
  · exact hax 0 (hα'.mono fun _ h => h.1) fun r => by simp [G, π, hβp]
  · exact hax 1 (hβ'.mono fun _ h => h.1) fun r => by simp [G, π, hαp]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A strand of a singular link that is an axis of coordinates near a parameter runs along it. -/
theorem eventually_isAlong {γ : SingularLink I M P c}
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hφ : ContMDiffOn (𝓡 3) I ∞ φ.symm φ.target) {i : Fin 3} {x₀ : CurveParam a c}
    (hx₀ : coord x₀ ∈ componentDomain (componentOf x₀))
    (h : ∀ᶠ t in 𝓝 (coord x₀), (t - coord x₀) • EuclideanSpace.single i (1 : ℝ) ∈ φ.target ∧
      (γ.curves ∘ component (componentOf x₀)) t =
        φ.symm ((t - coord x₀) • EuclideanSpace.single i 1)) :
    ∀ᶠ x in 𝓝 x₀, IsAlong γ φ i x := by
  filter_upwards [eventually_componentOf x₀,
    continuous_coord.continuousAt.eventually (h.eventually_nhds.and
      ((isOpen_componentDomain _).mem_nhds hx₀))] with x hx ⟨h1, h2⟩
  obtain ⟨h3, h4⟩ := h1.self_of_nhds
  have hc : component (componentOf x₀) (coord x) = x := by rw [← hx, component_componentOf]
  refine ⟨coord x - coord x₀, 1, ?_, one_pos, ?_⟩
  · rw [← φ.right_inv h3, ← h4, comp_apply, hc]
  · have h5 : HasDerivAt (fun t => (t - coord x₀) • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) (coord x) := by
      simpa using ((hasDerivAt_id (coord x)).sub_const (coord x₀)).smul_const
        (EuclideanSpace.single i (1 : ℝ))
    have h6 := (hφ.contMDiffAt (φ.open_target.mem_nhds h3)).mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    rw [one_smul]
    conv_lhs => rw [← hc]
    have h7 : γ.curves ∘ component (componentOf x₀) =ᶠ[𝓝 (coord x)]
        φ.symm ∘ fun t => (t - coord x₀) • EuclideanSpace.single i 1 := h1.mono fun t ht => ht.2
    rw [velocity_component γ.arc_contMDiff h2, h7.mfderiv_eq]
    refine (mfderiv_comp_apply (coord x) h6 h5.differentiableAt.mdifferentiableAt (1 : ℝ)).trans
      (congrArg (mfderiv (𝓡 3) I φ.symm _) ?_)
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ (fun t : ℝ => (t - coord x₀) • EuclideanSpace.single i (1 : ℝ)) (coord x) 1 = _
    exact fderiv_apply_one_eq_deriv.trans h5.deriv

/-- **Coordinates at a double point**: positively oriented coordinates in which the two strands of
the singular link through the double point are the first two axes. -/
theorem exists_isCrossingChart (h3 : finrank ℝ E = 3) (o : Manifold.Orientation I M)
    (γ : SingularLink I M P c) {p : M} (hp : p ∈ γ.doublePoints) :
    ∃ x₀ y₀ φ, ¬ SameParam x₀ y₀ ∧ γ.curves x₀ = p ∧ γ.curves y₀ = p ∧
      IsCrossingChart o γ p x₀ y₀ φ := by
  obtain ⟨x₀, y₀, hxy, hx, hy⟩ := (γ.mem_doublePoints p).1 hp
  have hi := γ.doublePoint_mem_interior hp
  have hx₀ := coord_mem_componentDomain γ.isProper (x := x₀) (hx.symm ▸ hi)
  have hy₀ := coord_mem_componentDomain γ.isProper (x := y₀) (hy.symm ▸ hi)
  have hsm : ∀ x : CurveParam a c, coord x ∈ componentDomain (componentOf x) →
      ∀ᶠ t in 𝓝 (coord x), ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (γ.curves ∘ component (componentOf x)) t :=
    fun x hx => by
      filter_upwards [(isOpen_componentDomain _).mem_nhds hx] with t ht
      exact (contMDiffOn_component γ.arc_contMDiff γ.circle_contMDiff _).contMDiffAt
        ((isOpen_componentDomain _).mem_nhds ht)
  have hvel : ∀ x : CurveParam a c, coord x ∈ componentDomain (componentOf x) →
      velocity I γ.curves x =
        mfderiv 𝓘(ℝ, ℝ) I (γ.curves ∘ component (componentOf x)) (coord x) (1 : ℝ) := fun x hx => by
    conv_lhs => rw [← component_componentOf x]
    exact velocity_component γ.arc_contMDiff hx
  obtain ⟨w, hw⟩ := exists_isPositiveFrame o p h3
    (γ.linearIndependent_velocity x₀ y₀ hxy (hx.trans hy.symm))
  rw [hvel x₀ hx₀, hvel y₀ hy₀] at hw
  obtain ⟨φ, h1, h2, hs, hpφ, h0, hv, hα, hβ⟩ := exists_coordinates hi h3 (hsm x₀ hx₀) (hsm y₀ hy₀)
    (by rw [comp_apply, component_componentOf, hx]) (by rw [comp_apply, component_componentOf, hy])
    hw.linearIndependent
  exact ⟨x₀, y₀, φ, hxy, hx, hy, h1, h2, hs, hpφ, h0, by rwa [funext hv],
    eventually_isAlong h2 hx₀ hα, eventually_isAlong h2 hy₀ hβ⟩

end Checks.DoublePoints
