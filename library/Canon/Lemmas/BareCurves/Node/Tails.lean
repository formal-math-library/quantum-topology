/-
Lemmas only: surfaces with tails near a curve with sheets.
-/
import Canon.Lemmas.BareCurves.Node.SheetMotion
import Canon.Lemmas.BareCurves.Node.TailPlanes
import Canon.Lemmas.BareCurves.Persistence

/-!
# Surfaces with tails

A curve with a node has a smooth family of surfaces with tails near it, with one surface for each
time and each pair of tails.

## Main results

* `BareCurves.exists_isTailed`: the surfaces with tails.
* `BareCurves.exists_isHolomorphic`: the complex structure of their domain changes in a small set.
-/

open Filter Function Manifold Metric Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} (hσ : σ.IsLagrangianEmbedding (𝓡 3) i) {u : BareMap (range i)}
  (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {s : ℤˣ}

include hσ hu

variable {J' : ℝ → EndoField E X} {t₀ : ℝ} (hJ : IsSmoothFamily J' t₀) {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → u.carrier}
  (h : HasSheets J' i t₀ u.toFun φ U Ω κ)

include hJ h

/-- **Surfaces off a node** are determined by the time and the tails. -/
theorem exists_isTailed (hσJ : σ.IsTamed (J' t₀)) (hs : HasSignFor (J' t₀) i closes u.toFun s)
    (ε : Fin n → ℂ) :
    ∃ O ∈ 𝓝 (t₀, 0, 0), ∃ w : ℝ × Series × Series → u.carrier → X, w (t₀, 0, 0) = u.toFun ∧
      ContMDiffOn (𝓘(ℝ, ℝ × Series × Series).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
        (fun q : (ℝ × Series × Series) × u.carrier => w q.1 q.2) (O ×ˢ univ) ∧
      (∀ e ∈ O, IsTailed J' i φ U Ω κ ε e (w e)) ∧
      ∀ᶠ q in 𝓝 (t₀, 0, 0) ×ˢ nearTangent E u.toFun, IsTailed J' i φ U Ω κ ε q.1 q.2 →
        ∃ θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier, w q.1 ∘ θ = q.2 ∧
          ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → θ (κ k a) = κ k a := by
  have hsu := hs.contMDiff
  obtain ⟨J'', hJ'', h0, hT⟩ := exists_tailStructures hsu hu hJ hs.1 h ε
  obtain ⟨O, hO, w, hw₀, hw, hwO, hwu⟩ := exists_persistence hσ hu (e₀ := (t₀, 0, 0)) hJ''
    (h0 ▸ hσJ) (h0 ▸ hs) isOpen_univ fun p => ⟨p, mem_connectedComponent, mem_univ p⟩
  have hsw {O : Set (ℝ × Series × Series)} {w : ℝ × Series × Series → u.carrier → X}
      (hw : ContMDiffOn (𝓘(ℝ, ℝ × Series × Series).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
        (fun q : (ℝ × Series × Series) × u.carrier => w q.1 q.2) (O ×ˢ univ)) {e} (he : O ∈ 𝓝 e) :
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w e) := fun p =>
    (hw.contMDiffAt (x := (e, p)) (prod_mem_nhds he univ_mem)).comp p
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hwt {w : ℝ × Series × Series → u.carrier → X} (hw₀ : w (t₀, 0, 0) = u.toFun)
      {O : Set (ℝ × Series × Series)} (hO : O ∈ 𝓝 (t₀, 0, 0))
      (hw : ContMDiffOn (𝓘(ℝ, ℝ × Series × Series).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
        (fun q : (ℝ × Series × Series) × u.carrier => w q.1 q.2) (O ×ˢ univ)) :
      Tendsto (fun e => (e, w e)) (𝓝 (t₀, 0, 0)) (𝓝 (t₀, 0, 0) ×ˢ nearTangent E u.toFun) :=
    tendsto_id.prodMk (hw₀ ▸ tendsto_nearTangent hO hw)
  -- the first coordinates of the sheets
  obtain ⟨O₁, hO₁, hO₁U⟩ : ∃ O₁ ∈ 𝓝 (t₀, (0 : Series), (0 : Series)), ∀ e ∈ O₁, e ∈ O ∧
      ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 39 / 20 → (e.1, w e (κ k a)) ∈ U := by
    refine ⟨_, ?_, fun e he => he⟩
    filter_upwards [(hwt hw₀ hO hw).eventually hT, eventually_mem_nhds_iff.2 hO] with e he he'
      using ⟨mem_of_mem_nhds he', fun k a ha ha' => ((he (hsw hw he')).2.1 k a ha ha').1⟩
  have hg (k) : ContDiffOn ℝ ∞ (fun q : (ℝ × Series × Series) × ℂ => φ q.1.1 (w q.1 (κ k q.2)) 0)
      (O₁ ×ˢ (Ω ∩ ball 0 (39 / 20))) :=
    contDiffOn_pi.1 (h.contDiffOn_sheet_of_mem (hw.mono (prod_mono_left fun e he =>
      (hO₁U e he).1)) k inter_subset_left fun e he a ha =>
        (hO₁U e he).2 k a ha.1 (mem_ball_zero_iff.1 ha.2).le) 0
  obtain ⟨O₂, hO₂, ρ, hρ, hρ₀, hρO⟩ := h.exists_motion hsu hO₁ hg
    (fun k a ha => by rw [hw₀, h.apply_zero k a ha]) fun k e he a ha ha' hai =>
      (h.isFlatChart.mem_range_iff _ ((hO₁U e he).2 k a ha ha'.le)).1
        ((hwO e (hO₁U e he).1).2.1 ((h.mem_boundary_iff k a ha).2 hai)) 0
  let w' (e : ℝ × Series × Series) (p : u.carrier) : X := w e (ρ e p)
  have hw'₀ : w' (t₀, 0, 0) = u.toFun := funext fun p => by simp only [w', hρ₀, hw₀]
  have hw' : ContMDiffOn (𝓘(ℝ, ℝ × Series × Series).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : (ℝ × Series × Series) × u.carrier => w' q.1 q.2) ((O ∩ O₂) ×ˢ univ) :=
    hw.comp (contMDiffOn_fst.prodMk (hρ.mono (prod_mono_left inter_subset_right)))
      fun q hq => ⟨hq.1.1, mem_univ _⟩
  have hplane := eventually_hasComplexPlaneAt hJ'' hsu hu (h0 ▸ hs.1)
  have hTw : ∀ᶠ e in 𝓝 (t₀, (0 : Series), (0 : Series)), O ∩ O₂ ∈ 𝓝 e ∧
      IsTailed J' i φ U Ω κ ε e (w' e) := by
    filter_upwards [eventually_mem_nhds_iff.2 (inter_mem hO hO₂),
      (hwt hw'₀ (inter_mem hO hO₂) hw').eventually (hplane.and hT)] with e he he'
    obtain ⟨heO, heO₂⟩ := mem_of_mem_nhds he
    refine ⟨he, (he'.2 (hsw hw' he)).2.2.2 ⟨he'.1 fun p v =>
      ((hwO e heO).1 (ρ e p)).mem_range_comp v, fun p hp => (hwO e heO).2.1
        ((BorderedRiemannSurface.apply_mem_boundary_iff (ρ e) p).2 hp), fun k a ha ha' => ?_⟩⟩
    obtain ⟨b, -, hb, hb'⟩ := hρO e heO₂ k a ha ha'
    exact (congrArg (fun p => φ e.1 (w e p) 0) hb).trans hb'
  refine ⟨_, hTw, w', hw'₀, fun q hq => ?_, fun e he => he.2, ?_⟩
  · exact (hw' q ⟨mem_of_mem_nhds hq.1.1, mem_univ _⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hq.1.1 univ_mem))
  have hstart : ∀ᶠ q in 𝓝 (t₀, (0 : Series), (0 : Series)) ×ˢ nearTangent E u.toFun, ∀ k, ∀ x,
      w' q.1 x = q.2 (κ k 1) → ∃ b ∈ Ω, ‖b‖ < 15 / 8 ∧ x = κ k b :=
    (((tendsto_snd.comp (hwt hw'₀ (inter_mem hO hO₂) hw')).comp tendsto_fst).prodMk
      tendsto_snd).eventually (h.eventually_exists_of_eq hsu)
  filter_upwards [hwu, hT, tendsto_fst.eventually hTw, hstart] with ⟨e, f⟩ h1 h2 h3 h4 hf
  simp only at h1 h2 h3 h4 hf ⊢
  obtain ⟨θ, hθ⟩ := h1 hf.contMDiff ((h2 hf.contMDiff).2.2.1 hf).1 hf.mapsTo
  have hθ' (p) : w' e ((ρ e).symm (θ p)) = f p :=
    (congrArg (w e) ((ρ e).apply_symm_apply (θ p))).trans (congrFun hθ p)
  refine ⟨θ.trans (ρ e).symm, funext hθ', fun k a ha ha' => ?_⟩
  have h7 := h.eq_of_comp_eq (k := k) (θ.trans (ρ e).symm).continuous (h3.2.apply_zero k) hθ'
    (R := 29 / 16) (r := 29 / 16) (by norm_num) (by norm_num) (fun b hb hb' => ?_)
      (h4 k _ (hθ' (κ k 1))) ha (ha'.trans_lt (by norm_num))
  · rw [hf.apply_zero k a ha (ha'.trans_lt (by norm_num))] at h7
    exact h7.2
  · rw [hf.apply_zero k b hb (hb'.trans (by norm_num))]
    exact hb'.le

/-- **The complex structure** of a surface with tails may be changed in a given small open set
only. -/
theorem exists_isHolomorphic (hσJ : σ.IsTamed (J' t₀))
    (hs : HasSignFor (J' t₀) i closes u.toFun s) (ε : Fin n → ℂ) {W : Set u.carrier} (hW : IsOpen W)
    (hW' : ∀ p, ∃ q ∈ connectedComponent p, q ∈ W)
    (hWκ : ∀ k, ∀ a ∈ Ω, ‖a‖ < 19 / 10 → κ k a ∉ W)
    {𝒰 : Set (u.carrier → X)} (h𝒰 : 𝒰 ∈ nearTangent E u.toFun) :
    ∀ᶠ q in 𝓝 (t₀, 0, 0) ×ˢ nearTangent E u.toFun, IsTailed J' i φ U Ω κ ε q.1 q.2 →
      ∃ θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier, q.2 ∘ θ ∈ 𝒰 ∧
        (∀ p ∉ W, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → θ p ≠ κ k a) → ∀ v,
          curveDeriv (E := E) (q.2 ∘ θ) p (turn v) =
            structureAt (J' q.1.1) (q.2 (θ p)) (curveDeriv (q.2 ∘ θ) p v)) ∧
        ∀ k, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (interior Ω ∩ ball 0 (9 / 5)) ∧
          ∀ a ∈ Ω, ‖a‖ < 9 / 5 → f a ∈ Ω ∧ θ (κ k a) = κ k (f a) := by
  have hsu := hs.contMDiff
  obtain ⟨J'', hJ'', h0, hT⟩ := exists_tailStructures hsu hu hJ hs.1 h ε
  obtain ⟨O, hO, w, hw₀, hw, hwO, hwu⟩ := exists_persistence hσ hu (e₀ := (t₀, 0, 0)) hJ''
    (h0 ▸ hσJ) (h0 ▸ hs) hW hW'
  have hwt : Tendsto (fun e => (e, w e)) (𝓝 (t₀, 0, 0))
      (𝓝 (t₀, 0, 0) ×ˢ nearTangent E u.toFun) := tendsto_id.prodMk (hw₀ ▸ tendsto_nearTangent hO hw)
  have hstart : ∀ᶠ q in 𝓝 (t₀, (0 : Series), (0 : Series)) ×ˢ nearTangent E u.toFun, ∀ k, ∀ x,
      q.2 x = w q.1 (κ k 1) → ∃ b ∈ Ω, ‖b‖ < 15 / 8 ∧ x = κ k b :=
    (tendsto_snd.prodMk ((tendsto_snd.comp hwt).comp tendsto_fst)).eventually
      (h.eventually_exists_of_eq hsu)
  filter_upwards [hwu, hT, tendsto_fst.eventually (hwt.eventually hT), hstart,
    tendsto_fst.eventually (eventually_mem_nhds_iff.2 hO),
    tendsto_fst.eventually ((tendsto_snd.comp hwt).eventually h𝒰)] with ⟨e, f⟩ h1 h2 h3 h4 h5 h6 hf
  simp only [comp_apply] at h1 h2 h3 h4 h5 h6 hf ⊢
  have hwe : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w e) := fun p =>
    (hw.contMDiffAt (x := (e, p)) (prod_mem_nhds h5 univ_mem)).comp p
      (contMDiffAt_const.prodMk contMDiffAt_id)
  replace h2 := h2 hf.contMDiff
  replace h3 := (h3 hwe).2.1
  obtain ⟨θ, hθ⟩ := h1 hf.contMDiff (h2.2.2.1 hf).1 hf.mapsTo
  have hθ' (p) : f (θ.symm p) = w e p :=
    (congrFun hθ (θ.symm p)).symm.trans (congrArg (w e) (θ.apply_symm_apply p))
  have hθ'' : f ∘ θ.symm = w e := funext hθ'
  refine ⟨θ.symm, hθ''.symm ▸ h6, fun p hp hp' v => ?_, fun k =>
    ⟨fun a => φ e.1 (w e (κ k a)) 0, fun a ha => ?_, fun a ha ha' => ?_⟩⟩
  · have h7 := h2.1 _ hp'
    rw [hθ'] at h7
    rw [hθ'', hθ']
    exact ((hwO e (mem_of_mem_nhds h5)).2.2 p hp v).trans
      (congrArg (fun L : E →L[ℝ] E => L (curveDeriv (w e) p v)) h7)
  · have ha1 := interior_subset ha.1
    have ha2 := mem_ball_zero_iff.1 ha.2
    obtain ⟨h7, -, h8⟩ := h3 k a ha1 (ha2.le.trans (by norm_num))
    obtain ⟨h9, h10⟩ := h.fderivWithin_apply k ha1 (hwe.mdifferentiableAt (by simp)) h7
    refine (HasFDerivWithinAt.complexOfReal (hasFDerivWithinAt_pi'.1 h9.hasFDerivWithinAt 0)
      ?_).differentiableWithinAt.mono (inter_subset_left.trans interior_subset)
    refine (congrFun (h10 Complex.I) 0).trans (Eq.trans ?_
      (congrArg (Complex.I * ·) (congrFun (h10 1) 0)).symm)
    have h11 := h.mfderivWithin_I_mul hsu hs.1 k ha1 1
    rw [mul_one] at h11
    let d : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ e.1) (w e (κ k a))
    have h12 := (hwO e (mem_of_mem_nhds h5)).2.2 _ (hWκ k a ha1 (ha2.trans (by norm_num)))
      (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (κ k) Ω a (1 : ℂ))
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) =>
      d (curveDeriv (w e) (κ k a) v) 0) h11).trans ((congrArg (fun v => d v 0) h12).trans (h8 _))
  · exact h.eq_of_comp_eq (k := k) θ.symm.continuous (hf.apply_zero k) hθ' (R := 9 / 5)
      (r := 181 / 100) (by norm_num) (by norm_num) (fun b hb hb' => by
        have h7 := norm_sub_norm_le (φ e.1 (w e (κ k b)) 0) b
        linarith [(h3 k b hb (hb'.le.trans (by norm_num))).2.1]) (h4 k _ (hθ' (κ k 1))) ha ha'

end BareCurves
