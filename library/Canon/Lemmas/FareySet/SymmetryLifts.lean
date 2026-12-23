/-
Orientation-preserving homeomorphisms of the surface are symmetries of its Farey set.
-/
import Canon.FareySet.SurfaceSymmetry
import Canon.FareySet.IdealTriangulation
import Canon.QuantumTeichmuller.ModularGroupoid
import Canon.Lemmas.QuantumTrace.Orientation.LiftOrder
import Canon.Lemmas.QuantumTrace.Bridge.Transport
import Canon.Lemmas.FareySet.DiscModel
import Canon.Lemmas.FareySet.Faces
import Canon.Lemmas.FareySet.LiftTranslates
import Canon.Lemmas.Surface.FlatCover.LiftStretch
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Lifts of orientation-preserving homeomorphisms to the Farey set

Let the cyclic order of the Farey set of a triangulated surface be counterclockwise for the
orientation `o`.  In the drawing of the universal cover in the disc every positive parametrisation
preserves orientation, so a lift of a homeomorphism that preserves `o` carries positively drawn
faces to positively drawn faces, and its permutation of the cusps preserves the cyclic order.

## Main results

* `FareySet.isOrientationPreservingAt_drawing`: positive parametrisations in the drawing.
* `FareySet.IdealTriangulation.sbtw_angle_iff_of_localSign`: two drawings of the universal cover
  with the same local signs have the same cyclic order.
* `FareySet.IdealTriangulation.sbtw_map_iff_of_localSign`: a criterion to preserve the cyclic
  order.
* `FareySet.IdealTriangulation.sbtw_map_iff_of_lift`: a lift preserves the cyclic order.
* `FareySet.IdealTriangulation.exists_isSymmetryOver`: the symmetry of the Farey set.
-/

open scoped Manifold Topology ComplexConjugate
open Filter Set

namespace Complex

/-- If `k ∘ g` and `g` preserve orientation at `x`, so does the continuous injective `k` at
`g x`; nothing is asked of the injectivity of `g`. -/
theorem isOrientationPreservingAt_of_comp {g k : ℂ → ℂ} {V : Set ℂ} {x : ℂ} (hV : IsOpen V)
    (hk : ContinuousOn k V) (hki : InjOn k V) (hgx : g x ∈ V)
    (hg : IsOrientationPreservingAt g x) (hkg : IsOrientationPreservingAt (k ∘ g) x) :
    IsOrientationPreservingAt k (g x) :=
  (isOrientationPreservingAt_or_conj hV hk hki hgx).resolve_right fun h =>
    not_isOrientationPreservingAt_conj hkg (h.comp hg)

/-- Through a continuous injective map `k`, two maps with derivatives at their points that differ
by a linear map of positive determinant preserve orientation together. -/
theorem isOrientationPreservingAt_comp_of_hasFDerivAt {c c' k : ℂ → ℂ} {a b : ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hk : ContinuousOn k V) (hki : InjOn k V) (hab : c a = c' b) (ha : c a ∈ V)
    (hc : ∀ᶠ z in 𝓝 a, ContinuousAt c z) (hc' : ∀ᶠ z in 𝓝 b, ContinuousAt c' z)
    {L L' : ℂ ≃L[ℝ] ℂ} (hL : HasFDerivAt c (L : ℂ →L[ℝ] ℂ) a)
    (hL' : HasFDerivAt c' (L' : ℂ →L[ℝ] ℂ) b)
    (hdet : 0 < (L : ℂ →L[ℝ] ℂ).det * (L' : ℂ →L[ℝ] ℂ).det)
    (h : IsOrientationPreservingAt (k ∘ c) a) : IsOrientationPreservingAt (k ∘ c') b := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hdet.ne') with hneg | hpos
  · have hdc : ∀ (M : ℂ ≃L[ℝ] ℂ), (M : ℂ →L[ℝ] ℂ).det < 0 →
        0 < ((conjCLE : ℂ →L[ℝ] ℂ).comp (M : ℂ →L[ℝ] ℂ)).det := fun M hM => by
      rw [ContinuousLinearMap.det] at hM ⊢
      rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      refine mul_pos_of_neg_of_neg ?_ hM
      show LinearMap.det (conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) < 0
      simp [← LinearEquiv.coe_det, Complex.linearEquiv_det_conjLIE]
    have hd : ∀ (e : ℂ → ℂ) (x : ℂ) (M : ℂ ≃L[ℝ] ℂ), (∀ᶠ z in 𝓝 x, ContinuousAt e z) →
        HasFDerivAt e (M : ℂ →L[ℝ] ℂ) x → (M : ℂ →L[ℝ] ℂ).det < 0 →
          IsOrientationPreservingAt (fun z => conj (e z)) x := fun e x M he hM hdM =>
      isOrientationPreservingAt_of_hasFDerivAt
        ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hM)
        (he.mono fun z hz => continuous_conj.continuousAt.comp hz) (hdc M hdM)
    have hneg' : (L' : ℂ →L[ℝ] ℂ).det < 0 := neg_of_mul_pos_right (by linarith) hneg.le
    have hkc : IsOrientationPreservingAt (fun z => k (conj z)) (conj (c a)) := by
      refine isOrientationPreservingAt_of_comp (g := fun z => conj (c z))
        (k := fun z => k (conj z)) (hV.preimage continuous_conj) ?_ ?_ ?_
        (hd c a L hc hL hneg) (h.congr (Eventually.of_forall fun z => ?_))
      · exact hk.comp continuous_conj.continuousOn fun z hz => hz
      · exact fun z hz w hw he => (starRingEnd ℂ).injective (hki hz hw he)
      · show conj (conj (c a)) ∈ V
        rwa [conj_conj]
      · simp
    refine ((show IsOrientationPreservingAt (fun z => k (conj z)) (conj (c' b)) from
      hab ▸ hkc).comp (g := fun z => conj (c' z)) (hd c' b L' hc' hL' hneg')).congr
        (Eventually.of_forall fun z => ?_)
    simp
  · have hpos' : 0 < (L' : ℂ →L[ℝ] ℂ).det := pos_of_mul_pos_right hdet hpos.le
    have hk' := isOrientationPreservingAt_of_comp hV hk hki ha
      (isOrientationPreservingAt_of_hasFDerivAt hL hc hpos) h
    rw [hab] at hk'
    exact hk'.comp (isOrientationPreservingAt_of_hasFDerivAt hL' hc' hpos')

end Complex

namespace FareySet

variable {S E : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  [TopologicalSpace E] {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}

/-- A map that preserves orientation at a point of a surface is differentiable there. -/
theorem mdifferentiableAt_of_preservesAt_complex {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) 1 M] {o₁ : Manifold.Orientation 𝓘(ℝ, ℂ) M} {f : M → S}
    {x : M} (h : o₁.PreservesAt o f x) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x := by
  by_contra hd
  obtain ⟨A, hA, -⟩ := h
  have h1 := hA (1 : ℂ)
  rw [mfderiv_zero_of_not_mdifferentiableAt hd] at h1
  exact one_ne_zero (α := ℂ) (A.map_eq_zero_iff.1 h1)

/-- **Positive parametrisations in the drawing.** If the injective drawing `h` reads one positive
parametrisation at a point of the cover with local degree one, it reads every positive
parametrisation at that point with local degree one. -/
theorem isOrientationPreservingAt_drawing {p : E → S} (hp : IsLocalHomeomorph p) {h : E → ℂ}
    (hc : Continuous h) (hi : Function.Injective h) {g : ℂ → E} {b : ℂ}
    (hloc : ∃ (σ : ℂ → E) (a : ℂ), σ a = g b ∧ (∀ᶠ z in 𝓝 a, ContinuousAt σ z) ∧
      DiscModel.plane.PreservesAt o (p ∘ σ) a ∧ IsOrientationPreservingAt (h ∘ σ) a)
    (hg : ∀ᶠ z in 𝓝 b, ContinuousAt g z)
    (hgo : DiscModel.plane.PreservesAt o (p ∘ g) b) : IsOrientationPreservingAt (h ∘ g) b := by
  obtain ⟨σ, a, hσa, hσ, hσo, hop⟩ := hloc
  obtain ⟨P, hP, hPp⟩ := hp (g b)
  set x := p (g b) with hx
  set Q : OpenPartialHomeomorph ℂ E := (chartAt ℂ x).symm.trans P.symm with hQ
  have hxs : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  -- a parametrisation read in the chart
  have hread : ∀ (γ : ℂ → E) (z : ℂ), γ z = g b → (∀ᶠ w in 𝓝 z, ContinuousAt γ w) →
      DiscModel.plane.PreservesAt o (p ∘ γ) z →
      (h ∘ γ =ᶠ[𝓝 z] (h ∘ Q) ∘ fun w => chartAt ℂ x (p (γ w))) ∧
        chartAt ℂ x (p (γ z)) ∈ Q.source ∧
        (∀ᶠ w in 𝓝 z, ContinuousAt (fun w => chartAt ℂ x (p (γ w))) w) ∧
        ∃ (L : ℂ ≃L[ℝ] ℂ) (oV : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))),
          HasFDerivAt (fun w => chartAt ℂ x (p (γ w))) (L : ℂ →L[ℝ] ℂ) z ∧
          _root_.Orientation.map _ L.toLinearEquiv (DiscModel.plane.toFun z) = oV ∧
          o.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oV) (chartAt ℂ x) x := by
    intro γ z hγz hγ hγo
    have hpz : p (γ z) = x := by rw [hγz]
    have hγc : ContinuousAt γ z := hγ.self_of_nhds
    have hsrc : ∀ᶠ w in 𝓝 z, γ w ∈ P.source ∧ p (γ w) ∈ (chartAt ℂ x).source := by
      refine (hγc.eventually (P.open_source.mem_nhds ?_)).and ((hp.continuous.continuousAt.comp
        hγc).eventually ((chartAt ℂ x).open_source.mem_nhds ?_))
      · rwa [hγz]
      · rwa [Function.comp_apply, hpz]
    refine ⟨hsrc.mono fun w hw => ?_, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply, hQ, OpenPartialHomeomorph.coe_trans]
      rw [(chartAt ℂ x).left_inv hw.2, congrFun hPp (γ w), P.left_inv hw.1]
    · obtain ⟨h1, h2⟩ := hsrc.self_of_nhds
      simp only [hQ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        Set.mem_inter_iff, Set.mem_preimage, (chartAt ℂ x).left_inv h2]
      exact ⟨(chartAt ℂ x).map_source h2, congrFun hPp (γ z) ▸ P.map_source h1⟩
    · filter_upwards [hγ, hsrc] with w hw1 hw2
      exact ContinuousAt.comp (g := chartAt ℂ x) ((chartAt ℂ x).continuousAt hw2.2)
          (ContinuousAt.comp (g := p) hp.continuous.continuousAt hw1)
    · have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x) x :=
        mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hxs
      have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x) x) :=
        (mdifferentiable_chart x).mfderiv_bijective hxs
      obtain ⟨oV, hoV⟩ : ∃ oV, o.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oV)
          (chartAt ℂ x) x :=
        (Manifold.Orientation.preservesAt_or_neg o DiscModel.plane hbij).elim
          (fun h => ⟨_, h⟩) fun h => ⟨-(DiscModel.plane.toFun z), h⟩
      have hγd := mdifferentiableAt_of_preservesAt_complex hγo
      obtain ⟨B, hB, hBo⟩ := Manifold.Orientation.PreservesAt.comp
        (show o.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oV) (chartAt ℂ x)
          ((p ∘ γ) z) by rwa [Function.comp_apply, hpz]) hγo
        (by rwa [Function.comp_apply, hpz]) hγd
      have hcd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => chartAt ℂ x (p (γ w))) z :=
        (show MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x) ((p ∘ γ) z) by
          rwa [Function.comp_apply, hpz]).comp z hγd
      refine ⟨LinearEquiv.toContinuousLinearEquiv (B : ℂ ≃ₗ[ℝ] ℂ), oV, ?_,
        (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hBo, hoV⟩
      refine (hasMFDerivAt_iff_hasFDerivAt.1 hcd.hasMFDerivAt).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun v => (hB v).symm
  obtain ⟨eσ, hσV, hσc, L, oV, hL, hLo, hoV⟩ := hread σ a hσa hσ hσo
  obtain ⟨eg, -, hgc, L', oV', hL', hLo', hoV'⟩ := hread g b rfl hg hgo
  have hVV : oV = oV' := by
    obtain ⟨A, hA, hAo⟩ := hoV
    obtain ⟨A', hA', hAo'⟩ := hoV'
    have hAA : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
    subst hAA
    exact hAo.symm.trans hAo'
  have hdet : 0 < (L : ℂ →L[ℝ] ℂ).det * (L' : ℂ →L[ℝ] ℂ).det := by
    have h1 : _root_.Orientation.map _ (L.toLinearEquiv.trans L'.toLinearEquiv.symm)
        (DiscModel.plane.toFun b) = DiscModel.plane.toFun b := by
      rw [hVV] at hLo
      have h2 : _root_.Orientation.map _ L.toLinearEquiv (DiscModel.plane.toFun b) = oV' := hLo
      conv_rhs => rw [← (_root_.Orientation.map _ L'.toLinearEquiv).symm_apply_apply
        (DiscModel.plane.toFun b)]
      rw [hLo', ← h2]
      induction DiscModel.plane.toFun b using Module.Ray.ind with | h v hv => rfl
    have h3 := (_root_.Orientation.map_eq_iff_det_pos _ _ (by simp)).1 h1
    have h4 : (L : ℂ →L[ℝ] ℂ).det = (L' : ℂ →L[ℝ] ℂ).det *
        LinearMap.det (L.toLinearEquiv.trans L'.toLinearEquiv.symm : ℂ →ₗ[ℝ] ℂ) := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
      congr 1
      ext v; simp
    rw [h4, mul_right_comm]
    exact mul_pos (mul_self_pos.2 (LinearEquiv.isUnit_det' L'.toLinearEquiv).ne_zero) h3
  refine (Complex.isOrientationPreservingAt_comp_of_hasFDerivAt (k := h ∘ Q) Q.open_source
    (hc.comp_continuousOn Q.continuousOn) (fun u hu v hv huv => Q.injOn hu hv (hi huv)) ?_ hσV
    hσc hgc hL hL' hdet (hop.congr eσ)).congr eg.symm
  rw [hσa]

namespace IdealTriangulation

variable {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S] in
/-- **Two drawings of the universal cover with the same local signs have the same cyclic order.**
Let `h` draw the universal cover in the disc with the cusps at the angles `θ`, in their cyclic
order, and let `h'` be another drawing with the cusps at different angles `θ'`.  If every
parametrisation of the cover is read by both with the same local sign, the angles `θ'` are in the
cyclic order of the cusps. -/
theorem sbtw_angle_iff_of_localSign (T : IdealTriangulation G p cusp ι) {h h' : E → ℂ}
    {θ θ' : C → Real.Angle} (hc : Continuous h) (hi : Function.Injective h) (hlt : ∀ e, ‖h e‖ < 1)
    (hlim : ∀ c, Tendsto h (cusp c) (𝓝 ((θ c).toCircle : ℂ)))
    (hθ : ∀ a b c, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c)) (hc' : Continuous h')
    (hi' : Function.Injective h') (hlt' : ∀ e, ‖h' e‖ < 1)
    (hlim' : ∀ c, Tendsto h' (cusp c) (𝓝 ((θ' c).toCircle : ℂ))) (hθ' : Function.Injective θ')
    (hsign : ∀ (g : ℂ → E) (U : Set ℂ), IsOpen U → ContinuousOn g U → InjOn g U → ∀ w ∈ U,
      Complex.localSign (fun z => h' (g z)) w = Complex.localSign (fun z => h (g z)) w)
    (a b c : C) : sbtw (θ' a) (θ' b) (θ' c) ↔ sbtw a b c := by
  have hθi := angle_injective_of_sbtw_iff hθ T.exists_three
  obtain ⟨n, T₀, π, -, -, -, -, hL⟩ := T.exists_surface
  refine (isLabelling T).sbtw_map_iff_of_forall_isCorner (h := θ') fun v x y hvxy => ?_
  obtain ⟨L, hLc, hLp, hv, hx, hy⟩ := hL v x y hvxy
  generalize π (v, x, y) = fk at hLp hv hx hy
  obtain ⟨f, k⟩ := fk
  suffices key : ∀ u : Fin 3 → C, (∀ j, Tendsto L (vertexFilter j) (cusp (u j))) →
      sbtw (u 0) (u 1) (u 2) → sbtw (θ' (u 0)) (θ' (u 1)) (θ' (u 2)) by
    have hord : sbtw v x y := hvxy.1
    fin_cases k
    · exact key ![v, x, y] (fun j => by fin_cases j <;> assumption) hord
    · exact (key ![y, v, x] (fun j => by fin_cases j <;> assumption)
        hord.cyclic_right).cyclic_left
    · exact (key ![x, y, v] (fun j => by fin_cases j <;> assumption)
        hord.cyclic_left).cyclic_right
  intro u hu hs
  have hne : u 0 ≠ u 1 ∧ u 1 ≠ u 2 ∧ u 0 ≠ u 2 :=
    ⟨fun e => sbtw_irrefl_left (e ▸ hs), fun e => sbtw_irrefl_right (e ▸ hs),
      fun e => sbtw_irrefl_left_right (e ▸ hs)⟩
  set D : Set ℂ := {w | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} with hD
  have hDo : IsOpen D :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  obtain ⟨w, hw⟩ : D.Nonempty := ⟨⟨1 / 4, 1 / 4⟩, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨-, hAi⟩ := T₀.continuousOn_injOn_lift f hi (hc.comp hLc) hLp
  have hiff := T₀.localSign_lift_eq_one_iff_sbtw f (p := p) hi hlt (hc.comp hLc) hLp
    (θ := fun j => θ (u j)) (hθi.ne hne.1) (hθi.ne hne.2.1) (hθi.ne hne.2.2)
    (fun j => (hlim _).comp (hu j)) hw.1 hw.2.1 hw.2.2
  have hiff' := T₀.localSign_lift_eq_one_iff_sbtw f (p := p) hi' hlt' (hc'.comp hLc) hLp
    (θ := fun j => θ' (u j)) (hθ'.ne hne.1) (hθ'.ne hne.2.1) (hθ'.ne hne.2.2)
    (fun j => (hlim' _).comp (hu j)) hw.1 hw.2.1 hw.2.2
  have hs' := hsign (fun w => L (Surface.complexTriangle w)) D hDo
    (hLc.comp_continuousOn (Surface.continuousOn_complexTriangle.mono
      fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2⟩)) (fun u hu v hv e => hAi hu hv (congrArg h e)) w hw
  exact hiff'.1 (hs'.trans (hiff.2 ((hθ _ _ _).1 hs)))

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S] in
/-- A lift which keeps the local signs of parametrisations in the drawing preserves the cyclic
order of the cusps. -/
theorem sbtw_map_iff_of_localSign (T : IdealTriangulation G p cusp ι) {h : E → ℂ}
    {θ : C → Real.Angle} (hc : Continuous h) (hi : Function.Injective h) (hlt : ∀ e, ‖h e‖ < 1)
    (hlim : ∀ c, Tendsto h (cusp c) (𝓝 ((θ c).toCircle : ℂ)))
    (hθ : ∀ a b c, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c)) {Ψ : E ≃ₜ E} {Φ : Equiv.Perm C}
    (hΦ : ∀ c, Filter.map Ψ (cusp c) = cusp (Φ c))
    (hsign : ∀ (g : ℂ → E) (U : Set ℂ), IsOpen U → ContinuousOn g U → InjOn g U → ∀ w ∈ U,
      Complex.localSign (fun z => h (Ψ (g z))) w = Complex.localSign (fun z => h (g z)) w)
    (a b c : C) : sbtw (Φ a) (Φ b) (Φ c) ↔ sbtw a b c := by
  rw [hθ]
  exact sbtw_angle_iff_of_localSign T hc hi hlt hlim hθ (h' := fun e => h (Ψ e))
    (θ' := fun c => θ (Φ c)) (hc.comp Ψ.continuous) (hi.comp Ψ.injective) (fun e => hlt _)
    (fun c => (hlim (Φ c)).comp (hΦ c ▸ tendsto_map))
    ((angle_injective_of_sbtw_iff hθ T.exists_three).comp Φ.injective) hsign a b c

/-- **A lift of an orientation-preserving homeomorphism preserves the cyclic order.** -/
theorem sbtw_map_iff_of_lift (T : IdealTriangulation G p cusp ι)
    (ho : InducesOrientation o p cusp) {φ : S ≃ₜ S} (hφ : o.Preserves o φ) {Ψ : E ≃ₜ E}
    (hΨ : ∀ e, p (Ψ e) = φ (p e)) {Φ : Equiv.Perm C} (hΦ : ∀ c, Filter.map Ψ (cusp c) = cusp (Φ c))
    (a b c : C) : sbtw (Φ a) (Φ b) (Φ c) ↔ sbtw a b c := by
  obtain ⟨h, θ, hc, hi, hlt, hlim, hθ, hloc⟩ := ho
  have hp : IsLocalHomeomorph p := T.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph
  refine sbtw_map_iff_of_localSign T hc hi hlt hlim hθ hΦ (fun g D hDo hgc hgi w hw => ?_) a b c
  set A : ℂ → ℂ := fun w => h (g w) with hA
  set B : ℂ → ℂ := fun w => h (Ψ (g w)) with hB
  have hAc : ContinuousOn A D := hc.comp_continuousOn hgc
  have hAi : InjOn A D := fun u hu v hv huv => hgi hu hv (hi huv)
  have hBc : ContinuousOn B D := (hc.comp Ψ.continuous).comp_continuousOn hgc
  have hBi : InjOn B D := fun u hu v hv huv => hgi hu hv (Ψ.injective (hi huv))
  have hV : IsOpen (A '' D) := Complex.isOpen_image_of_continuousOn_of_injOn hDo hAc hAi
  set κ : ℂ → ℂ := fun z => B (Function.invFunOn A D z) with hκ
  have hinv : ∀ z ∈ A '' D, Function.invFunOn A D z ∈ D := fun z hz => Function.invFunOn_mem hz
  have hκc : ContinuousOn κ (A '' D) :=
    hBc.comp (Complex.continuousOn_invFunOn_image_of_isOpen hDo hAc hAi) hinv
  have hκi : InjOn κ (A '' D) := fun z hz z' hz' he => by
    have h1 := hBi (hinv z hz) (hinv z' hz') he
    rw [← Function.invFunOn_eq hz, h1, Function.invFunOn_eq hz']
  have hκA : ∀ z ∈ D, κ (A z) = B z := fun z hz => congrArg B (hAi.leftInvOn_invFunOn hz)
  -- the change of drawing preserves orientation
  obtain ⟨σ, a, hσa, hσ, hσo, hop⟩ := hloc (g w)
  have hmove : IsOrientationPreservingAt (h ∘ (Ψ ∘ σ)) a := by
    refine isOrientationPreservingAt_drawing hp hc hi (hloc _)
      (hσ.mono fun z hz => Ψ.continuous.continuousAt.comp hz) ?_
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ ((p ∘ σ) a) :=
      mdifferentiableAt_of_preservesAt_complex (hφ _)
    rw [show p ∘ Ψ ∘ σ = φ ∘ (p ∘ σ) from funext fun z => hΨ (σ z)]
    exact (hφ _).comp hσo hd (mdifferentiableAt_of_preservesAt_complex hσo)
  have hha : (h ∘ σ) a = A w := congrArg h hσa
  have hκop : IsOrientationPreservingAt κ (A w) := by
    rw [← hha]
    refine Complex.isOrientationPreservingAt_of_comp hV hκc hκi ?_ hop (hmove.congr ?_)
    · rw [hha]
      exact mem_image_of_mem A hw
    · have hev : ∀ᶠ z in 𝓝 a, (h ∘ σ) z ∈ A '' D :=
        (hc.continuousAt.comp hσ.self_of_nhds).eventually
          (hV.mem_nhds (by rw [hha]; exact mem_image_of_mem A hw))
      filter_upwards [hev] with z hz
      obtain ⟨u, hu, huz⟩ := hz
      show h (Ψ (σ z)) = κ ((h ∘ σ) z)
      rw [← huz, hκA u hu, hB]
      exact congrArg (fun e => h (Ψ e)) (hi huz).symm
  show Complex.localSign B w = Complex.localSign A w
  have e : B =ᶠ[𝓝 w] κ ∘ A :=
    (hDo.eventually_mem hw).mono fun z hz => (hκA z hz).symm
  rw [Complex.localSign_congr e, Complex.localSign_comp hDo hAc hAi hV hκc hκi hw
    (mem_image_of_mem A hw)]
  rw [show Complex.localSign κ (A w) = 1 from if_pos hκop, one_mul]

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S] in
/-- A lift of a homeomorphism of the surface permutes the cusps. -/
theorem exists_perm_cusp (T : IdealTriangulation G p cusp ι) {φ : S ≃ₜ S} {Ψ : E ≃ₜ E}
    (hΨ : ∀ e, p (Ψ e) = φ (p e)) :
    ∃ Φ : Equiv.Perm C, ∀ c, Filter.map Ψ (cusp c) = cusp (Φ c) := by
  have hΨ' : ∀ e, φ.symm (p e) = p (Ψ.symm e) := fun e => by
    rw [φ.symm_apply_eq, ← hΨ, Ψ.apply_symm_apply]
  choose d hd using T.exists_tendsto_cusp φ Ψ fun e => (hΨ e).symm
  choose d' hd' using T.exists_tendsto_cusp φ.symm Ψ.symm hΨ'
  have hid : ∀ {c c' : C}, Tendsto id (cusp c) (cusp c') → c = c' := fun {c c'} h => by
    by_contra hne
    have := T.cusp_neBot c
    exact tendsto_id.not_tendsto (T.disjoint_cusp _ _ hne) h
  have h1 : ∀ c, d' (d c) = c := fun c => (hid <| by
    simpa [Ψ.symm_comp_self] using (hd' (d c)).comp (hd c)).symm
  have h2 : ∀ c, d (d' c) = c := fun c => (hid <| by
    simpa [Ψ.self_comp_symm] using (hd (d' c)).comp (hd' c)).symm
  refine ⟨⟨d, d', h1, h2⟩, fun c => le_antisymm (hd c) ?_⟩
  calc cusp (d c) = Filter.map Ψ (Filter.map Ψ.symm (cusp (d c))) := by
        rw [Filter.map_map, Ψ.self_comp_symm, Filter.map_id]
    _ ≤ Filter.map Ψ (cusp (d' (d c))) := Filter.map_mono (hd' (d c))
    _ = Filter.map Ψ (cusp c) := by rw [h1]

/-- **An orientation-preserving homeomorphism of the surface induces a symmetry of the Farey
set.** -/
theorem exists_isSymmetryOver (T : IdealTriangulation G p cusp ι)
    (ho : InducesOrientation o p cusp) {φ : S ≃ₜ S} (hφ : o.Preserves o φ) :
    ∃ Φ : orderNormalizer G C, IsSymmetryOver p cusp φ Φ := by
  have hp := T.isQuotientCoveringMap
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  have := hp.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨Ψ, -, hΨ, -⟩ := hp.exists_lift_homeomorph φ
  obtain ⟨Φ, hΦ⟩ := T.exists_perm_cusp hΨ
  have hΨ' : ∀ e, φ.symm (p e) = p (Ψ.symm e) := fun e => by
    rw [φ.symm_apply_eq, ← hΨ, Ψ.apply_symm_apply]
  have hΦ' : ∀ c, Filter.map Ψ.symm (cusp c) = cusp (Φ.symm c) := fun c => by
    conv_lhs => rw [← Φ.apply_symm_apply c, ← hΦ, Filter.map_map, Homeomorph.symm_comp_self,
      Filter.map_id]
  refine ⟨⟨Φ, fun a b c => ?_, fun g => T.exists_smul_cusp_eq φ Ψ (fun e => (hΨ e).symm) hΦ g,
    fun g' => ?_⟩, Ψ, hΨ, hΦ⟩
  · rw [btw_iff_not_sbtw, btw_iff_not_sbtw, sbtw_map_iff_of_lift T ho hφ hΨ hΦ]
  · obtain ⟨g, hg⟩ := T.exists_smul_cusp_eq φ.symm Ψ.symm hΨ' hΦ' g'
    refine ⟨g, fun x => Φ.symm.injective ?_⟩
    rw [Φ.symm_apply_apply, hg, Φ.symm_apply_apply]

end IdealTriangulation

end FareySet
