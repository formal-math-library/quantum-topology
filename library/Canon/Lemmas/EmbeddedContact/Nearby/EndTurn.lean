/-
The complex structure of the normal planes of a surface at its ends in tubes.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphEnd
import Canon.Lemmas.EmbeddedContact.Nearby.TermOperator
import Canon.Lemmas.EmbeddedContact.Nearby.TranslationSign
import Canon.Lemmas.EmbeddedContact.Nearby.TurnDerivative

/-!
# Normal planes at the ends of a surface

A surface that is complex for an almost complex structure is a graph over a holomorphic curve, and
at a puncture it is near a cylinder over a closed orbit. There the complex structure of its normal
planes tends to the standard one, and its derivative becomes complex linear.

## Main results

* `EmbeddedContact.IsTubeEnd.tendsto_normalStructure`: the structure on the normal discs at an end.
* `EmbeddedContact.tendsto_graphTurn`: the derivative of the complex structure of the normal planes.
-/

universe u

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes FloerAnalysis Filter
open Function Manifold3 Metric Set
open Manifold (IsLocalAddition)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- Limits along a filter on which a real function is bounded. -/
theorem tendsto_of_forall_inf_comap {Z W : Type*} {F : Filter Z} {f : Z → ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hf : ∀ z, f z ∈ K) {g : Z → W} {l : Filter W}
    (h : ∀ t, Tendsto g (F ⊓ comap f (𝓝 t)) l) : Tendsto g F l := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  obtain ⟨t, -, ht⟩ := hK.ultrafilter_le_nhds' (U.map f) (Filter.mem_map.2 (univ_mem' hf))
  exact (h t).mono_left (le_inf hU (map_le_iff_le_comap.1 ht))

/-- Structures in frames near those of a cylinder. -/
private theorem tendsto_framedStructure {Z : Type*} {F : Filter Z}
    {G : Z → ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {K : Z → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    {K₀ : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {c u : ℂ} (hc : c ≠ 0) (hu : u ≠ 0)
    (hG : Tendsto G F (𝓝 (cylinderFrame c u))) (hK : Tendsto K F (𝓝 K₀))
    (hK₀ : ∀ x, K₀ x = (-x.2.1, x.1, I * x.2.2)) :
    Tendsto (fun z => (G z).inverse.comp ((K z).comp (G z))) F
      (𝓝 (I • ContinuousLinearMap.id ℝ (ℂ × ℂ))) := by
  have hL := (isInvertible_cylinderFrame hc hu).1
  have h1 : (cylinderFrame c u).inverse.comp (K₀.comp (cylinderFrame c u)) =
      I • .id ℝ (ℂ × ℂ) := by
    refine ContinuousLinearMap.ext fun x => hL.injective ((hL.self_apply_inverse _).trans ?_)
    change K₀ (cylinderFrame c u x) = cylinderFrame c u (I * x.1, I * x.2)
    rw [hK₀, cylinderFrame_apply, cylinderFrame_apply]
    simp [mul_left_comm _ I]
  have h2 : ContinuousAt (fun x : (ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ) × (ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) =>
      x.1.inverse.comp (x.2.comp x.1)) (cylinderFrame c u, K₀) :=
    (ContinuousAt.comp (g := ContinuousLinearMap.inverse) (f := Prod.fst)
      (hL.contDiffAt_map_inverse (n := 0)).continuousAt continuousAt_fst).clm_comp
        (continuousAt_snd.clm_comp continuousAt_fst)
  rw [← h1]
  exact h2.tendsto.comp (hG.prodMk_nhds hK)

section Coordinates

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} {p : v.Domain}

/-- The derivative of a function along the vector field, in a coordinate. -/
private theorem mfderiv_field {κ : ℂ → v.Domain} {b : ℂ → ℂ} {Ω : Set ℂ}
    (hκ : IsCoordinate v Y κ b Ω) {ζ : ℂ} (hζ : ζ ∈ Ω) (hb : ‖b ζ‖ = 1) {g : v.Domain → ℂ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (κ ζ)) (a : ℂ) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (κ ζ)) (Y (κ ζ) * a) =
      fderiv ℝ (g ∘ κ) ζ (b ζ * a) := by
  have h1 := (hg.hasMFDerivAt.comp ζ ((hκ.contMDiffOn.contMDiffAt
    (hκ.isOpen.mem_nhds hζ)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h2 : b ζ * a * (conj (b ζ) * Y (κ ζ)) = Y (κ ζ) * a := by
    have h3 : b ζ * conj (b ζ) = 1 := by simp [mul_conj', hb]
    linear_combination Y (κ ζ) * a * h3
  rw [← h2, ← hκ.mfderiv_apply hζ, ← mfderiv_eq_fderiv]
  exact (DFunLike.congr_fun h1 (b ζ * a)).symm

/-- Points near an end are given by their coordinates. -/
private theorem eventually_endMap_endCoordinate (p : v.Domain) (s : ℤˣ) (R t : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ z in 𝓝[≠] p ⊓ comap (fun z => (endCoordinate v p s z).im) (𝓝 t),
      endMap v p s (endCoordinate v p s z) = z ∧ R < s * (endCoordinate v p s z).re ∧
        |(endCoordinate v p s z).im - t| < ρ := by
  have h1 : ∀ᶠ z in 𝓝[≠] p, endMap v p s (endCoordinate v p s z) = z ∧
      R < s * (endCoordinate v p s z).re := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_re_endCoordinate p s).eventually_gt_atTop R,
      nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
      with z h1 h2 h3
    exact ⟨endMap_endCoordinate s h3 h1, h2⟩
  have h2 : Tendsto (fun z => (endCoordinate v p s z).im)
      (𝓝[≠] p ⊓ comap (fun z => (endCoordinate v p s z).im) (𝓝 t)) (𝓝 t) :=
    tendsto_comap.mono_left inf_le_right
  filter_upwards [h1.filter_mono inf_le_left, h2.eventually (ball_mem_nhds t hρ)] with z h3 h4
  exact ⟨h3.1, h3.2, h4⟩

/-- The derivative of a function in the coordinate of an end. -/
private theorem tendsto_fderiv_comp_endMap [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hY : IsSurfaceField v σ l Y) (hp : p ∈ v.punctures) {f : v.Domain → ℂ}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior)
    (hf0 : Tendsto (fieldJet Y f) (𝓝[≠] p) (𝓝 0)) (t : ℝ) :
    Tendsto (fun z => fderiv ℝ (f ∘ endMap v p (σ p)) (endCoordinate v p (σ p) z))
      (𝓝[≠] p ⊓ comap (fun z => (endCoordinate v p (σ p) z).im) (𝓝 t)) (𝓝 0) := by
  obtain ⟨R, hκ, -⟩ := exists_isCoordinate_end hY hp (P := fun _ => True) (.of_forall fun _ => ⟨⟩)
  refine squeeze_zero_norm' ?_ ((mul_zero (2 : ℝ)) ▸
    (tendsto_zero_iff_norm_tendsto_zero.1 (hf0.mono_left inf_le_left)).const_mul 2)
  filter_upwards [eventually_endMap_endCoordinate p (σ p) R t one_pos] with z ⟨hz, hζ, _⟩
  generalize endCoordinate v p (σ p) z = ζ at hz hζ ⊢
  subst hz
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  set b := exp (2 * Real.pi * l p * ζ.im * I)
  have hb : ‖b‖ = 1 := by
    simp only [b]
    rw [norm_exp]
    simp
  have h1 : b * (conj b * x) = x := by
    rw [← mul_assoc, mul_conj', hb]
    simp
  rw [← h1, ← mfderiv_field hκ hζ hb ((hf.contMDiffAt (isOpen_punctured.mem_nhds
    (hκ.mem_interior hζ))).mdifferentiableAt (by simp)), mfderiv_mul_eq, h1]
  have h2 : ‖conj b * x‖ = ‖x‖ := by simp [hb]
  have h3 := (norm_fst_le (fieldJet Y f (endMap v p (σ p) ζ)).2).trans (norm_snd_le _)
  have h4 := (norm_snd_le (fieldJet Y f (endMap v p (σ p) ζ)).2).trans (norm_snd_le _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, ← h2]
  calc _ ≤ ‖conj b * x‖ * ‖fieldJet Y f (endMap v p (σ p) ζ)‖ +
        ‖conj b * x‖ * ‖fieldJet Y f (endMap v p (σ p) ζ)‖ := by
        gcongr
        · exact abs_re_le_norm _
        · exact abs_im_le_norm _
    _ = _ := by ring

end Coordinates

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {E : TangentBundle (𝓡 3) M → M} {τ ρ θ : ℝ} {Ψ : ℝ × ℂ → M}
  {H : ℝ × ℂ → ℝ} {m : ℕ} {u : ℝ → ℂ} {p : v.Domain} {X : M → ℝ × Space →L[ℝ] ℝ × Space}

/-- **The structure on the normal discs at an end.** -/
theorem IsTubeEnd.tendsto_normalStructure [CompactSpace M] [T2Space M]
    (he : IsTubeEnd α J v σ e Ψ (m * τ) θ u p) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) (hΨ : IsContactTube α τ ρ Ψ H) (hτ : 0 < τ)
    (hΨJ : ∀ (t : ℝ) (w : ℂ), J (Ψ (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I * w)) (hp : p ∈ v.punctures)
    (hX : IsInvariantStructure X) (hX₀ : ∀ t, X (Ψ (t, 0)) = complexStructure α J (Ψ (t, 0)))
    {f : v.Domain → ℂ} (hf : Tendsto f (𝓝[≠] p) (𝓝 0)) :
    Tendsto (fun z => normalStructure α J X E v e Y z (f z)) (𝓝[≠] p)
      (𝓝 (I • ContinuousLinearMap.id ℝ (ℂ × ℂ))) := by
  refine tendsto_of_forall_inf_comap isCompact_Icc (im_endCoordinate_mem v p (σ p)) fun t => ?_
  set F := 𝓝[≠] p ⊓ comap (fun z => (endCoordinate v p (σ p) z).im) (𝓝 t)
  have hi := he.isEnd hΨ hτ hp
  have hu := (he.contDiff_frame hα hn hJ hv hΨ hτ hΨJ hp).2.2
  obtain ⟨hW, ψ, k, b, hψ, hframe, hbψ, hub⟩ := he
  obtain ⟨C, Q, G, hQG⟩ := exists_tubeDiscs hα hn hJ hE hv hΨ hτ hΨJ hψ hframe hbψ hp hi hW t
  rw [← hub] at hQG
  set s := m * τ * t + θ
  set L := cylinderFrame ((m * τ : ℝ) * exp (2 * Real.pi * l p * t * I)) (u t)
  have h1 (ε : ℝ) (hε : 0 < ε) : ∀ᶠ z in F, ‖Q z (f z) - (s, 0)‖ ≤ ε ∧ ‖G z (f z) - L‖ ≤ ε ∧
      normalStructure α J X E v e Y z (f z) =
        (G z (f z)).inverse.comp ((tubeStructure X Ψ (Q z (f z))).comp (G z (f z))) := by
    obtain ⟨κ, hκ, h1⟩ := hQG ε hε
    filter_upwards [h1, (hf.mono_left inf_le_left).norm.eventually_lt_const
      (norm_zero.trans_lt hκ)] with z h2 h3
    obtain ⟨-, h4, h5, -, -, -, h6⟩ := h2 _ h3
    exact ⟨h4, h5, h6 X⟩
  have hQ : Tendsto (fun z => Q z (f z)) F (𝓝 (s, 0)) := Metric.tendsto_nhds.2 fun ε hε => by
    filter_upwards [h1 _ (half_pos hε)] with z hz
    rw [dist_eq_norm]
    exact hz.1.trans_lt (half_lt_self hε)
  have hG : Tendsto (fun z => G z (f z)) F (𝓝 L) := Metric.tendsto_nhds.2 fun ε hε => by
    filter_upwards [h1 _ (half_pos hε)] with z hz
    rw [dist_eq_norm]
    exact hz.2.1.trans_lt (half_lt_self hε)
  have hK : ContinuousAt (tubeStructure X Ψ) (s, 0) := (contDiffAt_tubeStructure hX.contDiffOn
    hΨ.contMDiffOn (hΨ.norm_axis_lt s) (isInvertible_tubeDeriv_axis hα hΨ s)).continuousAt
  refine Tendsto.congr' ((h1 1 one_pos).mono fun z hz => hz.2.2.symm) (tendsto_framedStructure
    (mul_ne_zero (ofReal_ne_zero.2 (mul_pos (Nat.cast_pos.2 hi.1) hτ).ne') (exp_ne_zero _))
    (norm_ne_zero_iff.1 ((hu t).trans_ne one_ne_zero)) hG (hK.tendsto.comp hQ) fun x => ?_)
  refine Eq.trans ?_ (tubeStructure_axis hα hΨ hJ hΨJ s x)
  simp only [tubeStructure, hX₀]

/-- The tangent planes of a complex surface, in the coordinates given by the curve and its normal
discs. -/
private theorem normalStructure_graph {f : v.Domain → ℂ} {z : v.Domain} (hY : Y z ≠ 0)
    (hG : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun q : v.Domain × ℂ => (constantMove α J E v e q.2).map q.1) (z, f z))
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
    (hD : (normalDeriv α J E v e Y z (f z)).IsInvertible)
    (hX : ∀ h, ∃ h', let u := moved E v (frameSection α J v e f ())
      X (u.map z).2 (curveDeriv u z h) = curveDeriv u z h') :
    let L (a : ℂ) := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (Y z * a)
    let S := normalStructure α J X E v e Y z (f z)
    (S (1, L 1)).2 = L (S (1, L 1)).1 := by
  intro L S
  obtain ⟨h', h1⟩ := hX (Y z * 1)
  have h2 : S (1, L 1) = (h' / Y z, L (h' / Y z)) := by
    refine hD.injective ((hD.self_apply_inverse _).trans ?_)
    have h3 := curveDeriv_moved (Y := Y) hG hf 1
    have h4 := curveDeriv_moved (Y := Y) hG hf (h' / Y z)
    rw [mul_div_cancel₀ _ hY] at h4
    refine Eq.trans (congrArg (X ((constantMove α J E v e (f z)).map z).2) h3.symm)
      (h1.trans (h4.trans ?_))
    simp only [L, mul_div_cancel₀ _ hY]
  rw [h2]

/-- **The complex structure of the normal planes** of a surface at an end. -/
theorem tendsto_graphTurn [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) (hp : p ∈ v.punctures) (hX : IsInvariantStructure X)
    {f : v.Domain → ℂ} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior)
    (hf0 : Tendsto (fieldJet Y f) (𝓝[≠] p) (𝓝 0))
    (hfX : HasComplexPlanes X (moved E v (frameSection α J v e f ())))
    (hN : ∀ g : v.Domain → ℂ, Tendsto g (𝓝[≠] p) (𝓝 0) →
      Tendsto (fun z => normalStructure α J X E v e Y z (g z)) (𝓝[≠] p)
        (𝓝 (I • ContinuousLinearMap.id ℝ (ℂ × ℂ)))) (w : ℂ) :
    let j := graphTurn α J X E v e Y f
    let D (z : v.Domain) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => j z w) z
    Tendsto (fun z => j z (D z (Y z)) - D z (Y z *
      (normalStructure α J X E v e Y z (f z) (1, (fieldJet Y f z).2.1)).1)) (𝓝[≠] p) (𝓝 0) := by
  intro j D
  obtain ⟨-, hT2, -, hman, hvs, -⟩ := id hv.isCurve
  refine tendsto_of_forall_inf_comap isCompact_Icc (im_endCoordinate_mem v p (σ p)) fun t => ?_
  set 𝓕 := 𝓝[≠] p ⊓ comap (fun z => (endCoordinate v p (σ p) z).im) (𝓝 t)
  have hs : Tendsto (fun z => (endCoordinate v p (σ p) z).im) 𝓕 (𝓝 t) :=
    tendsto_comap.mono_left inf_le_right
  obtain ⟨r, x₀, S₀, ρ, hr, hρ, hbox⟩ := exists_isNormalBox_end hα hn hJ hE hv hp t
  have hf1 : Tendsto f (𝓝[≠] p) (𝓝 0) := (continuous_fst.tendsto _).comp hf0
  obtain ⟨R, hκ, hκr⟩ := exists_isCoordinate_end hv.isSurfaceField hp (P := fun z => ‖f z‖ < r)
    (hf1.norm.eventually_lt_const (norm_zero.trans_lt hr))
  set κ := endMap v p (σ p)
  set Ω := {ζ : ℂ | S₀ < σ p * ζ.re ∧ |ζ.im - t| < ρ}
  set Ω' := Ω ∩ {ζ : ℂ | R < σ p * ζ.re}
  have hΩ : IsOpen Ω := by
    obtain ⟨_, h1, -⟩ := hbox.exists_isCoordinate
    exact h1.isOpen
  have hΩ' : IsOpen Ω' := hΩ.inter hκ.isOpen
  have hΩF : ∀ᶠ z in 𝓕, κ (endCoordinate v p (σ p) z) = z ∧ endCoordinate v p (σ p) z ∈ Ω' := by
    filter_upwards [eventually_endMap_endCoordinate p (σ p) (max S₀ R) t hρ] with z hz
    exact ⟨hz.1, ⟨(le_max_left _ _).trans_lt hz.2.1, hz.2.2⟩, (le_max_right _ _).trans_lt hz.2.1⟩
  -- the turns of the vector field
  let β (s : ℝ) : ℂ := exp (2 * Real.pi * l p * s * I)
  have hβ : ContDiff ℝ ∞ β := ((contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const).cexp
  have hβ1 (s : ℝ) : ‖β s‖ = 1 := by
    simp only [β]
    rw [norm_exp]
    simp
  let b (ζ : ℂ) : ℂ := β ζ.im
  have hb : ContDiff ℝ ∞ b := hβ.comp imCLM.contDiff
  have hb' (ζ : ℂ) : fderiv ℝ b ζ = (fderiv ℝ β ζ.im).comp imCLM :=
    ((hβ.differentiable (by simp) _).hasFDerivAt.comp ζ imCLM.hasFDerivAt).fderiv
  -- the function and the structures in the coordinate
  let N (x : ℂ × ℂ) := normalStructure α J X E v e Y (κ x.1) x.2
  let S (ζ : ℂ) := N (ζ, f (κ ζ))
  have hfκ : ContDiffOn ℝ ∞ (f ∘ κ) {ζ | R < σ p * ζ.re} := hκ.contDiffOn_comp hf
  have hNU := hbox.hasUniformDerivBounds_normalStructure_of_contDiffOn (ι := Unit)
    (hX.contDiffOn x₀)
  have hS : ContDiffOn ℝ ∞ S Ω' := (hNU.1 ()).comp
    (contDiffOn_id.prodMk (hfκ.mono inter_subset_right))
      fun ζ hζ => ⟨hζ.1, mem_ball_zero_iff.2 (hκr ζ hζ.2)⟩
  have hL {ζ : ℂ} (hζ : ζ ∈ Ω') (a : ℂ) : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (κ ζ))
      (Y (κ ζ) * a) = fderiv ℝ (f ∘ κ) ζ (b ζ * a) :=
    mfderiv_field hκ hζ.2 (hβ1 _) ((hf.contMDiffAt (isOpen_punctured.mem_nhds
      (hκ.mem_interior hζ.2))).mdifferentiableAt (by simp)) a
  have hL1 {ζ : ℂ} (hζ : ζ ∈ Ω') :
      (fieldJet Y f (κ ζ)).2.1 = fderiv ℝ (f ∘ κ) ζ (b ζ * 1) := by
    rw [← hL hζ, mul_one]
    rfl
  let j' (ζ a : ℂ) : ℂ := (S ζ (0, a)).2 - fderiv ℝ (f ∘ κ) ζ (b ζ * (S ζ (0, a)).1)
  have hj {ζ : ℂ} (hζ : ζ ∈ Ω') (a : ℂ) : j (κ ζ) a = j' ζ a := by
    simp only [j']
    rw [← hL hζ]
    rfl
  have hj' : ContDiffOn ℝ ∞ (fun ζ => j' ζ w) Ω' := by
    have h1 := hS.clm_apply (contDiffOn_const (c := ((0 : ℂ), w)))
    exact h1.snd.sub (((hfκ.fderiv_of_isOpen hκ.isOpen (m := ∞) (by simp)).mono
      inter_subset_right).clm_apply (hb.contDiffOn.mul h1.fst))
  have hD {ζ : ℂ} (hζ : ζ ∈ Ω') (a : ℂ) :
      D (κ ζ) (Y (κ ζ) * a) = fderiv ℝ (fun ζ => j' ζ w) ζ (b ζ * a) := by
    have h1 : ((fun z => j z w) ∘ κ) =ᶠ[𝓝 ζ] fun ζ => j' ζ w :=
      mem_of_superset (hΩ'.mem_nhds hζ) fun ζ hζ => hj hζ w
    rw [← h1.fderiv_eq]
    exact mfderiv_field hκ hζ.2 (hβ1 _) ((hκ.contMDiffAt hζ.2 ((hj'.contDiffAt
      (hΩ'.mem_nhds hζ)).congr_of_eventuallyEq h1)).mdifferentiableAt (by simp)) a
  have hf' : Tendsto (fderiv ℝ (f ∘ κ)) (𝓕.map (endCoordinate v p (σ p))) (𝓝 0) :=
    tendsto_map'_iff.2 (tendsto_fderiv_comp_endMap hv.isSurfaceField hp hf hf0 t)
  have hmain := tendsto_turn_fderiv (F := f ∘ κ) (y := b) (S := S)
    (𝓕 := 𝓕.map (endCoordinate v p (σ p))) (y₀ := β t) (y₁ := (fderiv ℝ β t).comp imCLM)
    ?_ hf' (tendsto_map'_iff.2 ((hβ.continuous.tendsto t).comp hs))
    (tendsto_map'_iff.2 (Tendsto.congr (fun z => (hb' _).symm)
      ((((hβ.continuous_fderiv (by simp)).clm_comp continuous_const).tendsto t).comp hs))) ?_ ?_ w
  · refine Tendsto.congr' ?_ (tendsto_map'_iff.1 hmain)
    filter_upwards [hΩF] with z ⟨hz, hzΩ⟩
    rw [comp_apply]
    generalize endCoordinate v p (σ p) z = ζ at hz hzΩ ⊢
    subst hz
    have h1 := hD hzΩ 1
    rw [mul_one, mul_one] at h1
    rw [hL1 hzΩ, h1, hD hzΩ, hj hzΩ]
  · refine eventually_map.2 ?_
    filter_upwards [hΩF] with z ⟨_, hzΩ⟩
    have hn := hΩ'.mem_nhds hzΩ
    refine ⟨((hfκ.mono inter_subset_right).contDiffAt hn).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)), hb.differentiable (by simp) _,
      (hS.contDiffAt hn).differentiableAt (by simp), ?_⟩
    filter_upwards [hn] with ζ hζ
    have hζi := hκ.mem_interior hζ.2
    have h1 := normalStructure_graph (hv.isSurfaceField.ne_zero _ hζi)
      ((hbox.contMDiffAt_constantMove hvs hζ.1 (hκr ζ hζ.2)).mdifferentiableAt (by simp))
      ((hf.contMDiffAt (isOpen_punctured.mem_nhds hζi)).mdifferentiableAt (by simp))
      (hbox.isInvertible_normalDeriv hζ.1 (hκr ζ hζ.2)) (hfX _ hζi)
    simp only [hL hζ] at h1
    exact h1
  · refine tendsto_map'_iff.2 (((hN f hf1).mono_left inf_le_left).congr' ?_)
    filter_upwards [hΩF] with z ⟨hz, hzΩ⟩
    simp only [comp_apply, S, N, hz]
  · have hU : IsOpen (Ω ×ˢ ball (0 : ℂ) r) := hΩ.prod isOpen_ball
    have hUc : Convex ℝ (Ω ×ˢ ball (0 : ℂ) r) := by
      have h1 : Ω = (fun ζ : ℂ => σ p * ζ.re) ⁻¹' Ioi S₀ ∩ imCLM ⁻¹' ball t ρ := rfl
      rw [h1]
      exact (((convex_Ioi S₀).linear_preimage ((σ p : ℝ) • reCLM.toLinearMap)).inter
        ((convex_ball t ρ).linear_preimage imCLM.toLinearMap)).prod (convex_ball 0 r)
    obtain ⟨C, hC, hNC⟩ := hNU.exists_bounds_two hU.uniqueDiffOn hU hUc subset_rfl
    have hσ (ζ x : ℂ) : σ p * ζ.re ≤ σ p * (ζ + x).re + ‖x‖ := by
      have := abs_le.1 (abs_re_le_norm x)
      rcases Int.units_eq_one_or (σ p) with h | h <;> simp [h] <;> linarith
    refine tendsto_fderiv_graph (N := N) (F := f ∘ κ) (N₀ := I • .id ℝ (ℂ × ℂ))
      (U := Ω ×ˢ ball 0 r) (ρ := min 1 (min (ρ / 2) r)) (by positivity) hC (fun x hx => ?_) ?_
      (fun ε hε => ?_) ?_ hf' ?_
    · obtain ⟨h1, -, h2, h3⟩ := hNC () x hx
      refine ⟨h1, h2, fun y hy => ?_⟩
      rw [norm_sub_rev, norm_sub_rev x]
      exact (h3 y hy).2
    · refine eventually_map.2 ?_
      filter_upwards [eventually_endMap_endCoordinate p (σ p) (S₀ + 1) t (half_pos hρ)]
        with z ⟨_, h1, h2⟩ x hx
      generalize endCoordinate v p (σ p) z = ζ at h1 h2 hx
      rw [mem_ball, dist_eq_norm, lt_min_iff, lt_min_iff] at hx
      have h3 := norm_fst_le (x - (ζ, 0))
      have h4 := norm_snd_le (x - (ζ, 0))
      have h5 := hσ ζ (x.1 - ζ)
      have h6 := abs_im_le_norm (x.1 - ζ)
      rw [add_sub_cancel] at h5
      simp at h3 h4 h5 h6
      refine ⟨⟨by linarith, ?_⟩, mem_ball_zero_iff.2 (by linarith)⟩
      have h7 := abs_sub_le x.1.im ζ.im t
      linarith
    · obtain ⟨R', hR'⟩ := exists_endMap (σ p) ((tendsto_iff_norm_sub_tendsto_zero.1
        (hN 0 tendsto_const_nhds)).eventually_le_const hε)
      refine eventually_map.2 ?_
      filter_upwards [eventually_endMap_endCoordinate p (σ p) (R' + 1) t one_pos]
        with z ⟨_, h1, _⟩ x hx
      have h2 := hσ (endCoordinate v p (σ p) z) x
      rw [lt_min_iff] at hx
      exact (hR' (endCoordinate v p (σ p) z + x) (by linarith)).2.2
    · refine tendsto_map'_iff.2 ((hf1.mono_left inf_le_left).congr' ?_)
      filter_upwards [hΩF] with z ⟨hz, _⟩
      rw [comp_apply, comp_apply, hz]
    · refine eventually_map.2 ?_
      filter_upwards [hΩF] with z ⟨_, hzΩ⟩
      exact (hfκ.contDiffAt (hκ.isOpen.mem_nhds hzΩ.2)).differentiableAt (by simp)

end EmbeddedContact
