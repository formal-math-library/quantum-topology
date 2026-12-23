/-
The potential of the normal operator of a curve in a frame.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.AdaptedTube
import Canon.Lemmas.FloerApplications.Taubes.Frames.EndHeight
import Canon.Lemmas.FloerApplications.Taubes.Frames.NormalLimit
import Canon.Lemmas.FloerApplications.Taubes.Frames.TurnedLoop
import Canon.Lemmas.FloerApplications.Taubes.Surface.Ends

/-!
# The potential of the normal operator

In a frame of the normal bundle of an immersed curve the normal operator is an operator on functions
whose potential converges at each puncture to that of the operator of the end.

## Main results

* `FarFloer.Taubes.exists_isSurfacePotential_normalOperator`: the potential.
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold3 Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-- Limits of the same family are equal. -/
private theorem eq_of_nhdsSet_diagonal {X ι : Type*} [TopologicalSpace X] [T2Space X] {l : Filter ι}
    [l.NeBot] {y : ι → X} {a b : X} (ha : ∀ W ∈ 𝓝ˢ (diagonal X), ∀ᶠ i in l, (y i, a) ∈ W)
    (hb : ∀ W ∈ 𝓝ˢ (diagonal X), ∀ᶠ i in l, (y i, b) ∈ W) : a = b := by
  by_contra hab
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
  have hW : U ×ˢ U ∪ V ×ˢ V ∪ ({a, b}ᶜ : Set X) ×ˢ ({a, b}ᶜ : Set X) ∈ 𝓝ˢ (diagonal X) := by
    refine (((hU.prod hU).union (hV.prod hV)).union ?_).mem_nhdsSet.2 ?_
    · exact (toFinite {a, b}).isClosed.isOpen_compl.prod (toFinite {a, b}).isClosed.isOpen_compl
    · rintro ⟨x, x'⟩ (rfl : x = x')
      by_cases hx : x ∈ ({a, b} : Set X)
      · rcases hx with rfl | rfl
        · exact Or.inl (Or.inl ⟨haU, haU⟩)
        · exact Or.inl (Or.inr ⟨hbV, hbV⟩)
      · exact Or.inr ⟨hx, hx⟩
  obtain ⟨i, h1, h2⟩ := ((ha _ hW).and (hb _ hW)).exists
  have h3 : y i ∈ U := by
    rcases h1 with (h | h) | h
    · exact h.1
    · exact (disjoint_left.1 hUV haU h.2).elim
    · exact (h.2 (Or.inl rfl)).elim
  have h4 : y i ∈ V := by
    rcases h2 with (h | h) | h
    · exact (disjoint_left.1 hUV h.2 hbV).elim
    · exact h.1
    · exact (h.2 (Or.inr rfl)).elim
  exact disjoint_left.1 hUV h3 h4

/-- Properties near a line hold for points that come close to a compact part of it. -/
private theorem eventually_of_tendsto_sub {ι : Type*} {l : Filter ι} {P : ℝ × ℂ → Prop}
    (hP : ∀ t : ℝ, ∀ᶠ q in 𝓝 ((t, 0) : ℝ × ℂ), P q) {t : ι → ℝ} {q : ι → ℝ × ℂ} {a b : ℝ}
    (ht : ∀ᶠ i in l, t i ∈ Icc a b) (hq : Tendsto (fun i => q i - (t i, 0)) l (𝓝 0)) :
    ∀ᶠ i in l, P (q i) := by
  have hs : IsCompact ((fun t : ℝ => ((t, 0) : ℝ × ℂ)) '' Icc a b) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, h⟩ := hs.exists_thickening_subset_open (isOpen_interior (s := {q | P q})) (by
    rintro _ ⟨t, -, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (hP t))
  filter_upwards [ht, Metric.tendsto_nhds.1 hq δ hδ] with i h1 h2
  rw [dist_zero_right, ← dist_eq_norm] at h2
  exact interior_subset (h (Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ h1, h2⟩))

variable {M : Type u}

theorem im_endCoordinate_mem (v : Parametrisation M) (p : v.Domain) (s : ℤˣ) (z : v.Domain) :
    (endCoordinate v p s z).im ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  have h1 : (endCoordinate v p s z).im =
      -((s : ℤ) / (2 * Real.pi) * arg (chartAt ℂ p z - chartAt ℂ p p)) := by
    rw [endCoordinate, show -(((s : ℤ) : ℂ) / (2 * Real.pi)) =
      ((-((s : ℤ) / (2 * Real.pi)) : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul, log_im, neg_mul]
  have h2 : |((s : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  rw [mem_Icc, ← abs_le, h1, abs_neg, abs_mul, abs_div, h2,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  exact (abs_arg_le_pi _).trans_eq (by ring)

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {σ : v.Domain → ℤˣ} {k l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ}
  {p : v.Domain}

/-- The trajectory to which an end converges runs in the orbit of the end. -/
theorem flow_mem_of_isEnd [T2Space M] {s : ℤˣ} {C : Set M} {m : ℕ} (hC : v.IsEnd α p s C m)
    {φ : ℝ → M → M} {x : M} {τ θ : ℝ} (hτ : 0 < τ) (hW : ∀ W ∈ 𝓝ˢ (diagonal M),
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ, ((v.map (v.endPoint p s (r, t))).2, φ (τ * (t + θ)) x) ∈ W)
    (t : ℝ) : φ t x ∈ C := by
  obtain ⟨-, γ, T, c, -, hγ, -, hW'⟩ := hC
  have h := eq_of_nhdsSet_diagonal (l := 𝓝[>] (0 : ℝ))
    (fun W hWd => (hW' W hWd).mono fun r h => h (t / τ - θ))
    fun W hWd => (hW W hWd).mono fun r h => h (t / τ - θ)
  rw [sub_add_cancel, mul_div_cancel₀ _ hτ.ne'] at h
  exact hγ ▸ h ▸ mem_range_self _

/-- The coordinates near an orbit and the section `ψ` near the orbit. -/
private theorem eventually_fieldInCoordinates {γ : ℝ → M} {T : ℝ} {Ψ : ℝ × ℂ → M}
    {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK : IsTube (complexStructure α J) γ T Ψ K)
    {W : ℝ × ℂ → ℝ × ℂ} (hW : ∀ q, Function.Bijective (modelDeriv Ψ q) →
      ContDiffAt ℝ ∞ W q ∧ ∀ᶠ q' in 𝓝 q, modelDeriv Ψ q' (W q') = ψ (Ψ q')) (t : ℝ) :
    ∀ᶠ q in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ W q ∧
      ∀ᶠ q in 𝓝 q, (tubeDeriv T Ψ q).comp (K q) =
        (complexStructure α J (Ψ q)).comp (tubeDeriv T Ψ q) ∧ modelDeriv Ψ q (W q) = ψ (Ψ q) := by
  have h1 : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × ℂ), (tubeDeriv T Ψ q).comp (K q) =
      (complexStructure α J (Ψ q)).comp (tubeDeriv T Ψ q) :=
    ((continuous_snd.tendsto ((t, 0) : ℝ × ℂ)).eventually hK.eventually_comp).mono fun q h => h q.1
  filter_upwards [Manifold.eventually_bijective_mfderiv (hK.contMDiff.contMDiffAt.of_le (by simp))
    (hK.bijective_modelDeriv t), h1.eventually_nhds] with q h2 h3
  exact ⟨(hW q h2).1, h3.and (hW q h2).2⟩

/-- **The limit of the potential at a puncture** in a frame that turns `k p` times. -/
theorem tendsto_framePotential [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (he : IsSmoothAlong v e v.interior)
    (he0 : ∀ᶠ z in 𝓝[≠] p, e z ≠ 0) (hek : ∀ᶠ z in 𝓝[≠] p, e z = complexLine α J (v.map z).2
      (normalPart α J v z (0, ψ (v.map z).2)) (endTurn v p (σ p) (k p) z))
    (hX : IsSurfaceField v σ l X) (hp : p ∈ v.punctures) {φ : ℝ → M → M} (hφ : IsReebFlow α φ)
    {x : M} {τ θ : ℝ} (hτ : 0 < τ) (hx : φ τ x = x)
    (h1 : ∀ t, Manifold.extDeriv (𝓡 3) α (φ t x) ![ψ (φ t x), J (φ t x) (ψ (φ t x))] = 1)
    (hW : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ((v.map (v.endPoint p (σ p) (r, t))).2, φ (τ * (t + θ)) x) ∈ W) :
    IsSymmetricLoop (turnedLoop (k p) fun t => asymptoticPotential α J ψ φ x τ (t + θ)) ∧
    Tendsto (fun z => endTurn v p (σ p) (l p) z • framePotential α J v e X z -
      turnedLoop (k p) (fun t => asymptoticPotential α J ψ φ x τ (t + θ))
        (endCoordinate v p (σ p) z).im) (𝓝[≠] p) (𝓝 0) := by
  have : T2Space v.Domain := hv.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  have hψ0 : IsFrameOn α ψ (range fun t => φ t x) := by
    rintro _ ⟨t, rfl⟩
    refine ⟨hψα _, fun h => zero_ne_one (α := ℝ) ?_⟩
    rw [← h1 t]
    exact ((Manifold.extDeriv (𝓡 3) α (φ t x)).map_coord_zero 0 h).symm
  have hper : Function.Periodic (fun t => φ t x) τ := fun t => by
    dsimp only
    rw [flow_add hα hφ, hx]
  obtain ⟨Ψ, K, hK, hd⟩ := exists_isTube_frame hα hJ hψ hψα hτ (hφ.2.2 x) hper h1
  have hS (t : ℝ) := asymptoticPotential_eq hα hJ hφ hψ0 hK hd t
  simp only [hS]
  refine ⟨isSymmetricLoop_turnedLoop (isSymmetricLoop_comp_add hK.isTubeStructure.isSymmetricLoop θ)
    _, ?_⟩
  obtain ⟨U, R, hU⟩ := exists_isEndLift hα hn hJ hv hτ (hφ.2.2 x) hK hW
  obtain ⟨W, hW⟩ := exists_fieldInCoordinates hψ hK.contMDiff
  have hg := eventually_fieldInCoordinates hK hW
  have hKs := hK.isTubeStructure
  have hW0 (t : ℝ) : W (t, 0) = (0, 1) := by
    refine (hK.bijective_modelDeriv t).1 ((hg t).self_of_nhds.2.self_of_nhds.2.trans ?_)
    rw [hd, hK.map_zero]
    have h2 (v w : Space) : v = (1 : ℝ) • v + (0 : ℝ) • w := by rw [one_smul, zero_smul, add_zero]
    exact h2 _ _
  have hF0 (t : ℝ) (c : ℂ) : fieldMultiple K W (t, 0) c = (0, 0, c) := by
    rw [fieldMultiple_apply, hW0, hKs.apply_normal]
    ext <;> simp
  have hF (t : ℝ) : ContDiffAt ℝ ∞ (fieldMultiple K W) (t, 0) :=
    contDiffAt_fieldMultiple hKs.contDiff (hg t).self_of_nhds.1
  set ζ := endCoordinate v p (σ p)
  have hζ : Tendsto ζ (𝓝[≠] p) (comap (fun ζ : ℂ => (σ p : ℤ) * ζ.re) atTop) :=
    tendsto_comap_iff.2 (tendsto_re_endCoordinate p (σ p))
  obtain ⟨a₀, ha₀⟩ := hU.exists_tendsto
  have hq : Tendsto (fun z => (U (ζ z)).2 - ((ζ z).im + θ, 0)) (𝓝[≠] p) (𝓝 0) :=
    (continuous_snd.tendsto' (0 : ℝ × ℝ × ℂ) 0 rfl).comp (ha₀.comp hζ)
  have ht : ∀ᶠ z in 𝓝[≠] p, (ζ z).im + θ ∈ Icc (-(1 / 2) + θ) (1 / 2 + θ) :=
    .of_forall fun z => ⟨add_le_add_left (im_endCoordinate_mem v p _ z).1 _,
      add_le_add_left (im_endCoordinate_mem v p _ z).2 _⟩
  obtain ⟨hN, hinv⟩ := tendsto_normalCoefficient hF0 hKs.contDiff hF ht hq
    (hU.tendsto_fderiv.comp hζ)
  have hgood := eventually_of_tendsto_sub hg ht hq
  -- the coordinate of the end
  have h2 : ∀ᶠ z in 𝓝[≠] p, (∀ᶠ y in 𝓝 z, e y = complexLine α J (v.map y).2
      (normalPart α J v y (0, ψ (v.map y).2)) (endTurn v p (σ p) (k p) y)) ∧
        (∀ᶠ y in 𝓝 z, normalPart α J v y (e y) = e y) ∧
          Function.Injective (curveDeriv v z) ∧ e z ≠ 0 := by
    have hi := eventually_injective_curveDeriv hα hJ hn hv hp
    have hen : ∀ᶠ y in 𝓝[≠] p, normalPart α J v y (e y) = e y := by
      filter_upwards [hek, hi, eventually_mem_interior p] with y h h3 h4
      have h5 := hv.2.2.2.2.2.1 y h4
      rw [h, normalPart_complexLine hα hJ h5, normalPart_normalPart hα hJ h5 fun h =>
        one_ne_zero (α := ℂ) (h3 (h.trans (map_zero _).symm))]
    filter_upwards [eventually_eventually_nhdsWithin.2 (hek.and hen), self_mem_nhdsWithin, hi, he0]
      with z h hz h3 h4
    rw [isOpen_compl_singleton.nhdsWithin_eq hz] at h
    exact ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2, h3, h4⟩
  obtain ⟨R₁, hE, hR₁⟩ := exists_isCoordinate_end hX hp h2
  obtain ⟨R₂, hR₂⟩ := exists_endMap (p := p) (P := fun _ => True) (σ p) (by simp)
  refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp hN)
  filter_upwards [hgood, hinv, (tendsto_re_endCoordinate p (σ p)).eventually_gt_atTop R,
    (tendsto_re_endCoordinate p (σ p)).eventually_gt_atTop R₁,
    (tendsto_re_endCoordinate p (σ p)).eventually_gt_atTop R₂, self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
    with z h3 h4 h5 h6 h7 h8 h9
  have hz : endMap v p (σ p) (ζ z) = z := endMap_endCoordinate (σ p) h9 h8
  have hk : ∀ᶠ ζ' in 𝓝 (ζ z), endTurn v p (σ p) (k p) (endMap v p (σ p) ζ') =
      exp (2 * Real.pi * k p * ζ'.im * I) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_re)).mem_nhds h7]
      with ζ' h
    exact endTurn_endMap _ (hR₂ ζ' h).1
  obtain ⟨h10, h11, h12, h13⟩ := hR₁ _ h6
  have key := framePotential_endMap hα hJ hv h12 hψ he h11 h13 hE h6 hU h5 hK.contMDiff
    hKs.contDiff hKs.apply_apply h3.1 h3.2 hk h10 h4
  rw [hz] at key
  set N := normalCoefficient K (fieldMultiple K W) (U (ζ z)).2 (fderiv ℝ U (ζ z))
  have hu : ‖exp (2 * Real.pi * k p * (ζ z).im * I)‖ = 1 := norm_endTurn (v := v) (p := p) (k p) z
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c => ?_
  have h10 : (endTurn v p (σ p) (l p) z • framePotential α J v e X z - turnedLoop (k p)
      (fun t => normalTerm K (t + θ)) (ζ z).im) c = (exp (2 * Real.pi * k p * (ζ z).im * I))⁻¹ *
        (N - normalTerm K ((ζ z).im + θ)) (exp (2 * Real.pi * k p * (ζ z).im * I) * c) := by
    rw [sub_apply, smul_apply, turnedLoop_apply, smul_eq_mul, exp_neg, sub_apply]
    refine (congrArg (· - _) (key c)).trans ?_
    push_cast
    ring
  rw [h10, norm_mul, norm_inv, hu, inv_one, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  rw [norm_mul, hu, one_mul]
  rfl

/-- **The potential of the normal operator** in a frame of the normal bundle. -/
theorem exists_isSurfacePotential_normalOperator [CompactSpace M] [T2Space M] {C : v.Domain → Set M}
    {m : v.Domain → ℕ} (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    (hi : ∀ z ∈ v.interior, Function.Injective (curveDeriv v z))
    (hC : ∀ p ∈ v.punctures, v.IsEnd α p (σ p) (C p) (m p) ∧
      ∀ y ∈ C p, Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)] = 1)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (he : IsLineFrame α J ψ v (normalPart α J v) σ k e) (hX : IsSurfaceField v σ l X)
    {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {x : v.Domain → M} {τ θ : v.Domain → ℝ}
    (hx : ∀ p ∈ v.punctures, 0 < τ p ∧ φ (τ p) (x p) = x p ∧ ∀ W ∈ 𝓝ˢ (diagonal M),
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
        ((v.map (v.endPoint p (σ p) (r, t))).2, φ (τ p * (t + θ p)) (x p)) ∈ W) :
    ∃ T, IsSurfacePotential v σ l T
        (fun p => turnedLoop (k p) fun t => asymptoticPotential α J ψ φ (x p) (τ p) (t + θ p)) ∧
      ∀ (b : v.Domain → ℝ) (f : v.Domain → ℂ), ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior →
        normalOperator α J (fun _ : Unit => v) (fun _ => b) (frameSection α J v e f) =
          frameForm α J v e X (surfaceOperator v X
            (fun z => T z - (b z / 2) • (T z + mulI.comp ((T z).comp mulI))) f) := by
  have : T2Space v.Domain := hv.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  have h2 (p : v.Domain) (hp : p ∈ v.punctures) := tendsto_framePotential hα hn hJ hv hψ hψα
    he.isSmoothAlong ((eventually_mem_interior p).mono he.ne_zero) (he.eventually_eq p hp) hX hp hφ
    (hx p hp).1 (hx p hp).2.1 (fun t => (hC p hp).2 _
      (flow_mem_of_isEnd (hC p hp).1 (hx p hp).1 (hx p hp).2.2 t)) (hx p hp).2.2
  exact ⟨framePotential α J v e X, ⟨contMDiffOn_framePotential hα hJ hv.2.2.2.2.2.1 he.isSmoothAlong
    he.ne_zero hv.2.2.2.2.1 hX.contDiffOn, fun p hp => (h2 p hp).1, fun p hp => (h2 p hp).2⟩,
    fun b f hf => normalOperator_frameSection hα hJ hv.2.2.2.2.2.1 he.isSmoothAlong he.ne_zero hi
      he.apply_eq hX.ne_zero b hf⟩

end FarFloer.Taubes
