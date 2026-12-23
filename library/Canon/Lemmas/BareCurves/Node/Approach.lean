/-
Lemmas only: the smoothings of a node tend to the nodal curve.
-/
import Canon.Lemmas.BareCurves.HolomorphicParts
import Canon.Lemmas.BareCurves.NearCurves
import Canon.Lemmas.BareCurves.Node.NearIdentity
import Canon.Lemmas.BareCurves.Node.NearPoints
import Canon.Lemmas.BareCurves.Node.Tailless
import Canon.Lemmas.BareCurves.Node.Tails
import Canon.Lemmas.BareCurves.Value.Parts

/-!
# Smoothings of a node

Off the node the smoothings of a nodal curve are surfaces near the curve, and they are holomorphic
for the complex structure of the curve after a small change of their parametrisation.

## Main result

* `BareCurves.tendsto_around_of_path`: they tend to the nodal curve in the sense of
  `BareMap.exactApproach`.
-/

open Filter Function Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {J' : ℝ → EndoField E X} {t₀ : ℝ} {u : BareMap (range i)}
  [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X]
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ}
  {κ : Fin n → ℂ → u.carrier} {ε : Fin n → ℂ}

/-- The smoothings `v r` of a node tend to the nodal curve. -/
theorem tendsto_around_of_path (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hJ : IsSmoothFamily J' t₀) (hσ : σ.IsTamed (J' t₀))
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {s : ℤˣ}
    (hs : HasSignFor (J' t₀) i closes u.toFun s) (h : HasSheets J' i t₀ u.toFun φ U Ω κ)
    {e : ℝ → ℝ × Series × Series} (he : Tendsto e (𝓝[>] 0) (𝓝 (t₀, 0, 0))) {w : ℝ → u.carrier → X}
    (hw : Tendsto w (𝓝[>] 0) (nearTangent E u.toFun))
    (hwT : ∀ᶠ r in 𝓝[>] 0, IsTailed J' i φ U Ω κ ε (e r) (w r)) {path : ℝ → u.carrier → X}
    (hp0 : path 0 = u.toFun) (hps : ∀ p, (∀ k, p ≠ κ k 0) → ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2))
      𝓘(ℝ, E) ∞ (fun q : ℝ × u.carrier => path q.1 q.2) (0, p))
    (hpw : ∀ᶠ r in 𝓝[>] 0, ∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) → path r p = w r p)
    (hpJ : ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ r in 𝓝[>] 0,
      IsCurveOn (J' (e r).1) (range i) (path r) {p | ∀ k, ∀ a ∈ Ω, p = κ k a → δ < ‖a‖} ∧
        InjOn (path r) {p | ∀ k, ∀ a ∈ Ω, p = κ k a → δ < ‖a‖})
    (hp : ∀ V : Set X, IsOpen V → (∀ k, u.toFun (κ k 0) ∈ V) → ∃ δ > 0, ∀ᶠ r in 𝓝[>] 0,
      ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ δ → r ≤ ‖a‖ ^ 2 → path r (κ k a) ∈ V) {v : ℝ → BareMap (range i)}
    {f : ∀ r, u.carrier → (v r).carrier} (hv : ∀ᶠ r in 𝓝[>] 0,
      (v r).IsHolomorphic (fun _ => J' (e r).1) ∧ IsClean E (v r) ∧
        SurjOn (f r) {p | ∀ k, ∀ a ∈ Ω, p = κ k a → r ≤ ‖a‖ ^ 2} univ ∧
        ∀ p, (∀ k, ∀ a ∈ Ω, p = κ k a → r ≤ ‖a‖ ^ 2) → (v r).toFun (f r p) = path r p) :
    Tendsto (fun r => ((e r).1, v r)) (𝓝[>] 0) (around t₀ u) := by
  obtain ⟨O₁, hO₁, w₁, hw₁, hw₁s, -⟩ := exists_isTailed hi hu hJ h hσ hs ε
  have hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun := fun p => hw₁ ▸
    (hw₁s.contMDiffAt (x := ((t₀, 0, 0), p)) (prod_mem_nhds hO₁ univ_mem)).comp p
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have h0 : (0 : ℂ) ∈ Ω := by rcases h.domain with rfl | rfl <;> simp [halfDisc]
  have ht : Tendsto (fun r => (e r).1) (𝓝[>] 0) (𝓝 t₀) := (continuous_fst.tendsto _).comp he
  intro F hF
  -- points in each component, away from the sheets
  have h1 (p : u.carrier) :
      ∃ q ∈ connectedComponent p, ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 19 / 10 → κ k a ≠ q := by
    by_cases! hp : ∃ k, ∃ a ∈ Ω, ‖a‖ ≤ 19 / 10 ∧ κ k a = p
    · obtain ⟨k, a, ha, -, rfl⟩ := hp
      have h1 : ‖(39 / 20 : ℂ)‖ = 39 / 20 := by norm_num
      have h2 : (39 / 20 : ℂ) ∈ Ω := by
        rcases h.domain with rfl | rfl
        · exact ⟨by norm_num, by rw [h1]; norm_num⟩
        · rw [mem_ball_zero_iff, h1]; norm_num
      refine ⟨κ k (39 / 20), (h.convex.isPreconnected.image _
        (h.contMDiffOn k).continuousOn).subset_connectedComponent ⟨a, ha, rfl⟩ ⟨_, h2, rfl⟩, ?_⟩
      intro l b hb hb' hlb
      rw [(h.eq_and_eq hb h2 hlb).2, h1] at hb'
      norm_num at hb'
    · exact ⟨p, mem_connectedComponent, hp⟩
  choose m hm hm' using h1
  obtain ⟨P₀, hP₀⟩ := exists_finset_connectedComponent (S := u.carrier)
  have hfin := finite_iUnion fun k => finite_apply_eq (hus.mdifferentiable (by simp)) hu
    (u.toFun (κ k 0))
  classical
  let P := P₀.image m ∪ hfin.toFinset
  have h1 : {q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier | (q.1, q.2.1) ∈ F} ∈
      𝓝 t₀ ×ˢ u.exactApproach P := mem_map.1 (mem_iSup.1 hF P)
  obtain ⟨T, hT, A, hA, hTA⟩ := mem_prod_iff.1 h1
  obtain ⟨⟨W, Γ⟩, ⟨⟨hW, hPW⟩, hΓ, huΓ⟩, hWA⟩ := (hasBasis_approach u P).mem_iff.1 hA
  have hκW (k : Fin n) (p : u.carrier) (hp : u.toFun p = u.toFun (κ k 0)) : p ∈ W :=
    hPW (Finset.mem_union_right _ (hfin.mem_toFinset.2 (mem_iUnion.2 ⟨k, hp⟩)))
  -- the complex structure changes in `W₀`
  obtain ⟨W₀, hW₀, hPW₀, hWW₀, -⟩ := exists_open_between_and_isCompact_closure
    (P₀.image m).finite_toSet.isCompact
    (hW.inter (h.isClosed_sheets (s := 19 / 10) (by norm_num)).isOpen_compl)
    (subset_inter (fun p hp => hPW (Finset.mem_union_left _ hp)) fun p hp ⟨k, a, ha, ha', hk⟩ => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
      exact hm' q k a ha ha' hk)
  -- small discs
  obtain ⟨δ, hδ, hδ1, hδW, hδΓ⟩ : ∃ δ > 0, δ ≤ 1 / 2 ∧ (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 2 * δ → κ k a ∈ W) ∧
      ∀ᶠ r in 𝓝[>] 0, ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ δ → r ≤ ‖a‖ ^ 2 → ∃ l, (κ l 0, path r (κ k a)) ∈ Γ := by
    obtain ⟨δ₀, hδ₀, h2⟩ := hp {y | ∃ l, (κ l 0, y) ∈ Γ} (by
      simp only [ofPred_exists]
      exact isOpen_iUnion fun l => hΓ.preimage (by fun_prop)) fun k => ⟨k, huΓ _⟩
    obtain ⟨δ₁, hδ₁, h3⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_all.2 fun k =>
      ((h.contMDiffOn k).continuousOn 0 h0).eventually_mem (hW.mem_nhds (hκW k _ rfl)))
    refine ⟨min δ₀ (min (δ₁ / 3) (1 / 2)), by positivity,
      (min_le_right _ _).trans (min_le_right _ _),
      fun k a ha ha' => h3 ⟨mem_ball_zero_iff.2 ?_, ha⟩ k, h2.mono fun r hr k a ha ha' =>
        hr k a ha (ha'.trans (min_le_left _ _))⟩
    have h4 := (min_le_right δ₀ (min (δ₁ / 3) (1 / 2))).trans (min_le_left _ _)
    linarith
  have hΛ := h.eventually_exists_homeomorph ht hp0 hps hδ (by
    filter_upwards [hpw, hwT] with r h2 h3 k a ha ha' ha''
    rw [h2 _ fun l b hb hb' hk => ha'.not_ge ((h.eq_and_eq ha hb hk).2 ▸ hb')]
    exact h3.apply_zero k a ha ha'') (by
    filter_upwards [hpJ (δ / 4) ⟨by positivity, by linarith⟩] with r h2 k a ha ha' hai
    refine h2.1.mem _ (fun l b hb hk => ?_) ((h.mem_boundary_iff k a ha).2 hai)
    rw [← (h.eq_and_eq ha hb hk).2]
    linarith)
  -- parts of surfaces near `u` that are close to the centres
  have hK₁ (k : Fin n) := h.eventually_of_apply_eq hus hw (h.isCompact (s := 2 * δ) (by linarith))
    (k := k) (b := fun _ a => a) (fun a ha => ha.1) (fun a _ => tendsto_snd.mono_right
      (nhdsWithin_mono _ fun a ha => ha.1)) (R := fun p _ _ => p ∈ W) fun a ha p hp' =>
        tendsto_fst.eventually (hW.mem_nhds (by
          by_cases ha0 : a = 0
          · exact hκW k p (ha0 ▸ hp')
          · exact h.eq_of_eq k a ha.1 ha0 p hp' ▸ hδW k a ha.1 ha.2))
  have hpath (k : Fin n) {a : ℂ} (ha : a ∈ Ω) (ha0 : a ≠ 0) {C : Set ℂ} (hC : C ⊆ Ω) :
      Tendsto (fun q : ℝ × ℂ => path q.1 (κ k q.2)) (𝓝[>] 0 ×ˢ 𝓝[C] a) (𝓝 (u.toFun (κ k a))) := by
    have h2 := (hps (κ k a) fun l hl => ha0 (h.eq_and_eq ha h0 hl).2).continuousAt.tendsto
    rw [hp0, nhds_prod_eq] at h2
    exact h2.comp ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMap
      (((h.contMDiffOn k).continuousOn a ha).tendsto.mono_left (nhdsWithin_mono _ hC)))
  let C := {a ∈ Ω | ‖a‖ ≤ 7 / 4} ∩ {a | δ ≤ ‖a‖}
  have hC : C ⊆ Ω := fun a ha => ha.1.1
  have h3 {a : ℂ} (ha : a ∈ C) : a ≠ 0 := norm_pos_iff.1 (hδ.trans_le ha.2)
  -- the sheets of the path, parametrised by the first coordinate
  have hK₂ (k : Fin n) := h.eventually_of_apply_eq hus hw (C := C)
    ((h.isCompact (by norm_num)).inter_right (isClosed_le continuous_const continuous_norm))
    (k := k) (b := fun r a => φ (e r).1 (path r (κ k a)) 0) hC
    (R := fun p r a => (p, path r (κ k a)) ∈ Γ ∧ p ∈ κ k '' (Ω ∩ ball 0 (9 / 5))) (fun a ha => by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h4 := ((continuous_apply 0).tendsto _).comp
          ((h.isFlatChart.contMDiffOn.contMDiffAt (h.isFlatChart.isOpen.mem_nhds
            (h.mem k a ha.1.1).1)).continuousAt.tendsto.comp ((ht.comp tendsto_fst).prodMk_nhds
              (hpath k ha.1.1 (h3 ha) hC)))
        rwa [h.apply_zero k a ha.1.1] at h4
      · filter_upwards [tendsto_fst.eventually hΛ, tendsto_snd.eventually self_mem_nhdsWithin]
          with q ⟨Λ, Φ, _, h4⟩ h5
        rw [(((h4 k).2 q.2 h5.1.1).2.2 h5.2 (h5.1.2.trans_lt (by norm_num))).2.1]
        exact ((h4 k).1 _).2 h5.1.1) fun a ha p hp' => by
      obtain rfl := h.eq_of_eq k a ha.1.1 (h3 ha) p hp'
      filter_upwards [(tendsto_fst.prodMk_nhds ((hpath k ha.1.1 (h3 ha) hC).comp
        tendsto_snd)).eventually (hΓ.mem_nhds (huΓ _)), tendsto_fst.eventually
          ((h.isOpen_image k (isOpen_ball (ε := 9 / 5))).mem_nhds ⟨a, ⟨ha.1.1, mem_ball_zero_iff.2
            (ha.1.2.trans_lt (by norm_num))⟩, rfl⟩)] with q h4 h5 using ⟨h4, h5⟩
  have hK₃ : ∀ᶠ w' in nearTangent E u.toFun, ∀ p, (p, w' p) ∈ Γ := by
    have h4 := isCompact_univ.mem_prod_nhdsSet_of_forall (l := nearTangent E u.toFun)
      (s := {q : (u.carrier → X) × u.carrier | (q.2, q.1 q.2) ∈ Γ}) fun p _ =>
        (tendsto_snd.prodMk_nhds (TendsC1.tendsto ((tendsto_nearTangent_iff hus).1 tendsto_id)
          (mem_univ p))).eventually (hΓ.mem_nhds (huΓ p))
    rwa [nhdsSet_univ, mem_prod_top] at h4
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1
    (eventually_all.2 fun k => (hK₁ k).and (hK₂ k))
  have hθ := exists_isHolomorphic hi hu hJ h hσ hs ε hW₀
    (fun p => by
      obtain ⟨q, hq, hqP⟩ := hP₀ p
      exact ⟨m q, connectedComponent_eq hq ▸ hm q, hPW₀ (Finset.mem_image_of_mem m hqP)⟩)
    (fun k a ha ha' hW => (hWW₀ (subset_closure hW)).2 ⟨k, a, ha, ha'.le, rfl⟩) (hpa.and hK₃)
  obtain ⟨O₂, hO₂, hJ₂, -⟩ := id hJ
  have hδr : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ δ ^ 2 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity))
  rw [mem_map]
  filter_upwards [(he.prodMk hw).eventually hθ, hwT, hΛ, hpw, hpJ δ ⟨hδ, by linarith⟩, hδΓ, hv, hpb,
    ht.eventually (hT : ∀ᶠ t in 𝓝 t₀, t ∈ T), hδr, ht.eventually hO₂]
    with r hrθ hrw hrΛ hrp hrJ hrΓ hrv hrb hrT hrδ hr₂
  have hrJ' := hJ₂ _ hr₂
  obtain ⟨θ, ⟨hθa, hθΓ⟩, hθJ, hθf⟩ := hrθ hrw
  obtain ⟨Λ, Φ, hΛ₁, hΛ₂⟩ := hrΛ
  obtain ⟨hvJ, hvc, hvs, hvp⟩ := hrv
  have hr := hab hθa hrb
  -- the part of the path off small discs is an open part of `v r`
  let O' : Opens u.carrier := ⟨{p | ∀ k, ∀ a ∈ Ω, p = κ k a → δ < ‖a‖}, by
    convert (h.isClosed_sheets (s := δ) (by linarith)).isOpen_compl using 1
    exact ext fun p => ⟨fun h ⟨k, a, ha, ha', hk⟩ => (h k a ha hk.symm).not_ge ha',
      fun h k a ha hk => not_le.1 fun ha' => h ⟨k, a, ha, ha', hk.symm⟩⟩⟩
  have hfv (x : u.carrier) (hx : x ∈ O') : (v r).toFun (f r x) = path r x :=
    hvp x fun k a ha hk => hrδ.trans (pow_le_pow_left₀ hδ.le (hx k a ha hk).le 2)
  obtain ⟨hf₁, hf₂⟩ := hvc.isLocalDiffeomorph (O := O') hrJ.1 hrJ.2 hfv
  let ψ (p : u.carrier) : (v r).carrier := f r (Λ.symm (θ p))
  have h4 (p : u.carrier) (k : Fin n) (a : ℂ) (ha : a ∈ C) (hp : Λ.symm (θ p) = κ k a) :
      (p, path r (κ k a)) ∈ Γ ∧ p ∈ κ k '' (Ω ∩ ball 0 (9 / 5)) := by
    refine (hr k).2 p a ha (congrArg (w r) ?_)
    rw [(((hΛ₂ k).2 a (hC ha)).2.2 ha.2 (ha.1.2.trans_lt (by norm_num))).2.1,
      ← ((hΛ₂ k).2 a (hC ha)).1, ← hp, Λ.apply_symm_apply]
  have h5 (p : u.carrier) (hp : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → Λ.symm (θ p) ≠ κ k a) :
      Λ.symm (θ p) = θ p := by
    have h6 := hΛ₁ _ hp
    rwa [Λ.apply_symm_apply, eq_comm] at h6
  have h6 (p : u.carrier) (hp : Λ.symm (θ p) ∈ O') : (p, path r (Λ.symm (θ p))) ∈ Γ := by
    by_cases h7 : ∃ k, ∃ a ∈ Ω, ‖a‖ ≤ 7 / 4 ∧ Λ.symm (θ p) = κ k a
    · obtain ⟨k, a, ha, ha', hk⟩ := h7
      exact hk ▸ (h4 p k a ⟨⟨ha, ha'⟩, (hp k a ha hk).le⟩ hk).1
    · push Not at h7
      rw [hrp _ h7, h5 p h7]
      exact hθΓ p
  let O : Opens u.carrier := ⟨θ ⁻¹' {p | ∃ k, ∃ a ∈ Ω, ‖a‖ ≤ 2 * δ ∧ κ k a = p}ᶜ ∩ (closure W₀)ᶜ,
    ((h.isClosed_sheets (by linarith)).isOpen_compl.preimage θ.continuous).inter
      isClosed_closure.isOpen_compl⟩
  have hO (p : u.carrier) (hp : p ∈ O) : Λ.symm (θ p) ∈ O' := fun k a ha hk => by
    by_contra! h7
    refine hp.1 ⟨k, Φ k a, ((hΛ₂ k).1 a).2 ha, ((hΛ₂ k).2 a ha).2.1.trans (by linarith), ?_⟩
    rw [← ((hΛ₂ k).2 a ha).1, ← hk, Λ.apply_symm_apply]
  have hWO : Wᶜ ⊆ (O : Set u.carrier) := fun p hp => by
    refine ⟨?_, fun h7 => hp (hWW₀ h7).1⟩
    rintro ⟨k, a, ha, ha', hk⟩
    exact hp ((hr k).1 p a ⟨ha, ha'⟩ (congrArg (w r) hk.symm))
  have h7 : IsOpenEmbedding fun p : O => ψ p := by
    refine hf₁.comp (g := fun x : O' => f r x) (f := fun p : O => ⟨Λ.symm (θ p), hO p p.2⟩) ?_
    exact .of_comp _ O'.isOpenEmbedding' ((Λ.symm.isOpenEmbedding.comp
      θ.toHomeomorph.isOpenEmbedding).comp O.isOpenEmbedding')
  have h8 (p : u.carrier) (hp : p ∈ O) (hpi : p ∈ (𝓡∂ 2).interior u.carrier) :
      ψ p ∈ (𝓡∂ 2).interior (v r).carrier ∧ MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ p ∧ ∀ b,
        surfaceDeriv ψ p (turn b) = turn (surfaceDeriv ψ p b) := by
    have hx := hO p hp
    have hψ : ContinuousAt ψ p :=
      (continuousOn_iff_continuous_domRestrict.2 h7.continuous).continuousAt (O.isOpen.mem_nhds hp)
    have hθp := (BorderedRiemannSurface.apply_mem_interior_iff θ p).2 hpi
    have hψi (hxi : Λ.symm (θ p) ∈ (𝓡∂ 2).interior u.carrier) :
        ψ p ∈ (𝓡∂ 2).interior (v r).carrier := by
      refine ((hf₂ ⟨_, hx⟩).isInteriorPoint_iff (by simp)).1 ?_
      change _ ∈ (𝓡∂ 2).interior O'
      rwa [ModelWithCorners.interior_open]
    have hvd := hvc.1.mdifferentiable (by simp)
    by_cases hxk : ∃ k, ∃ a ∈ Ω, ‖a‖ ≤ 7 / 4 ∧ Λ.symm (θ p) = κ k a
    · obtain ⟨k, a, ha, ha', hxa⟩ := hxk
      have haC : a ∈ C := ⟨⟨ha, ha'⟩, (hx k a ha hxa).le⟩
      obtain ⟨-, c, ⟨hc, hc'⟩, hcp⟩ := h4 p k a haC hxa
      obtain ⟨F, hF, hF'⟩ := hθf k
      have hθΦ : θ p = κ k (Φ k a) := by
        rw [← ((hΛ₂ k).2 a ha).1, ← hxa, Λ.apply_symm_apply]
      have hbi {a : ℂ} (ha : a ∈ Ω) : κ k a ∈ (𝓡∂ 2).interior u.carrier ↔ a ∈ interior Ω := by
        rw [← not_iff_not, ← h.mem_boundary_iff k a ha, ← ModelWithCorners.compl_interior]
        rfl
      have hci : c ∈ interior Ω := (hbi hc).1 (hcp ▸ hpi)
      have hai : a ∈ interior Ω := by
        rw [← show Φ k ⁻¹' Ω = Ω from ext (hΛ₂ k).1, ← (Φ k).preimage_interior]
        exact (hbi (((hΛ₂ k).1 a).2 ha)).1 (hθΦ ▸ hθp)
      have hd (d : ℂ) (hd : d ∈ Ω) (hd₁ : δ < ‖d‖) (hd₂ : ‖d‖ < 15 / 8) :
          φ (e r).1 ((v r).toFun (f r (κ k d))) 0 = Φ k d := by
        rw [hfv _ fun l b hb hk => (h.eq_and_eq hd hb hk).2 ▸ hd₁]
        exact (((hΛ₂ k).2 d hd).2.2 hd₁.le hd₂).2.1
      have hB : IsOpen ({d : ℂ | δ < ‖d‖} ∩ {d | ‖d‖ < 15 / 8}) :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have haB : a ∈ {d : ℂ | δ < ‖d‖} ∩ {d | ‖d‖ < 15 / 8} :=
        ⟨hx k a ha hxa, ha'.trans_lt (by norm_num)⟩
      have hvJ' (y : (v r).carrier) (b : EuclideanSpace ℝ (Fin 2)) :=
        hvJ.curveDeriv_turn (p := y) (hrJ'.comp_self _) b
      have hvψ : (v r).toFun (ψ p) = path r (κ k a) := (hfv _ hx).trans (congrArg _ hxa)
      have hvU : ((e r).1, (v r).toFun (ψ p)) ∈ U := by
        rw [hvψ]
        exact (((hΛ₂ k).2 a ha).2.2 haC.2 (ha'.trans_lt (by norm_num))).1
      refine ⟨hψi ?_, h.isFlatChart.surfaceDeriv_turn (u := u.toFun) (v := (v r).toFun) hψ
        (t₀ := t₀) (hcp ▸ (h.mem k c hc).1) hvU (hus.mdifferentiable (by simp) p) (hvd _) (hs.1 _)
        (hvJ' _) ?_ (f := F) ?_ ?_⟩
      · rw [hxa]
        exact (hbi ha).2 hai
      · have hψa : ψ p = f r (κ k a) := congrArg (f r) hxa
        have h9 := (h.isFlatChart.curveDeriv_turn hvU (hvd _) (hvJ' _) 0).1
        have h10 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (f r) (Λ.symm (θ p)) :=
          contMDiffAt_subtype_iff.1 (hf₂ ⟨_, hx⟩).contMDiffAt
        rw [hxa] at h10
        rw [hψa] at h9 ⊢
        refine injective_curveDeriv_of_comp (c := fun d => f r (κ k d)) (a := a) h9
          ((h10.mdifferentiableAt (by simp)).comp a (((h.contMDiffOn k).contMDiffAt
            (mem_interior_iff_mem_nhds.1 hai)).mdifferentiableAt (by simp)))
          ((((hΛ₂ k).2 a ha).2.2 haC.2 haB.2).2.2 hai) ?_
        filter_upwards [mem_interior_iff_mem_nhds.1 hai, hB.mem_nhds haB] with d h11 h12
        exact hd d h11 h12.1 h12.2
      · rw [← hcp, h.apply_zero k c hc]
        exact hF.differentiableAt ((isOpen_interior.inter isOpen_ball).mem_nhds ⟨hci, hc'⟩)
      · filter_upwards [(h.isOpen_image k isOpen_ball).mem_nhds ⟨c, ⟨hc, hc'⟩, hcp⟩,
          (Λ.symm.continuous.comp θ.continuous).continuousAt.eventually_mem
            ((h.isOpen_image k hB).mem_nhds ⟨a, ⟨ha, haB⟩, hxa.symm⟩)] with q hq hq'
        obtain ⟨c', ⟨hc₁, hc₂⟩, rfl⟩ := hq
        obtain ⟨d, ⟨hd₁, hd₂⟩, hdq⟩ := hq'
        obtain ⟨hF₁, hF₂⟩ := hF' c' hc₁ (mem_ball_zero_iff.1 hc₂)
        rw [h.apply_zero k c' hc₁, show ψ (κ k c') = f r (κ k d) from congrArg (f r) hdq.symm,
          hd d hd₁ hd₂.1 hd₂.2]
        have h9 : κ k (Φ k d) = κ k (F c') := by
          rw [← hF₂, ← ((hΛ₂ k).2 d hd₁).1, hdq]
          exact Λ.apply_symm_apply _
        exact (h.eq_and_eq (((hΛ₂ k).1 d).2 hd₁) hF₁ h9).2
    · push Not at hxk
      have h10 := h5 p hxk
      have h9 : ∀ᶠ q in 𝓝 p, (v r).toFun (ψ q) = w r (θ q) := by
        filter_upwards [θ.continuous.continuousAt.eventually_mem ((h.isClosed_sheets (s := 7 / 4)
          (by norm_num)).isOpen_compl.mem_nhds fun ⟨k, a, ha, ha', hk⟩ =>
            hxk k a ha ha' (h10.trans hk.symm))] with q hq
        have h11 (k) (a) (ha : a ∈ Ω) (ha' : ‖a‖ ≤ 7 / 4) : θ q ≠ κ k a := fun hk =>
          hq ⟨k, a, ha, ha', hk.symm⟩
        change (v r).toFun (f r (Λ.symm (θ q))) = _
        rw [(congrArg Λ.symm (hΛ₁ _ h11)).symm.trans (Λ.symm_apply_apply _), hfv _ fun k a ha hk =>
          not_le.1 fun h => h11 k a ha (by linarith) hk, hrp _ h11]
      refine ⟨hψi (by rwa [h10]), surfaceDeriv_turn_of_comp (g := (v r).toFun) (k := w r ∘ θ)
        (J := structureAt (J' (e r).1) ((v r).toFun (ψ p))) hψ (hvd _)
        (hvc.2.2.1 _) ((hrw.contMDiff.comp θ.contMDiff).mdifferentiable (by simp) p) h9
        (fun b => hvJ.curveDeriv_turn (hrJ'.comp_self _) b) fun b => ?_⟩
      rw [hθJ p (fun h => hp.2 (subset_closure h)) (fun k a ha ha' => h10 ▸ hxk k a ha ha') b,
        h9.self_of_nhds]
  have h9 : BareMap.IsExactOff W Γ ψ := by
    refine ⟨⟨O, hWO, h7, isHolomorphic_coe h7.continuous h8⟩, fun p hp => ?_, fun q hq => ?_⟩
    · have h10 := h6 p (hO p (hWO hp))
      rwa [← hfv _ (hO p (hWO hp))] at h10
    · obtain ⟨x, hx, rfl⟩ := hvs (mem_univ q)
      by_cases hxO : x ∈ O'
      · have h10 : Λ.symm (θ (θ.symm (Λ x))) = x := by
          rw [θ.apply_symm_apply, Λ.symm_apply_apply]
        refine ⟨θ.symm (Λ x), by_contra fun h => hq ⟨_, h, congrArg (f r) h10⟩, ?_⟩
        have h11 := h6 (θ.symm (Λ x)) (h10.symm ▸ hxO)
        rwa [h10, ← hfv x hxO] at h11
      · obtain ⟨k, a, ha, rfl, ha'⟩ : ∃ k, ∃ a ∈ Ω, x = κ k a ∧ ‖a‖ ≤ δ := by
          by_contra! h10
          exact hxO h10
        obtain ⟨l, hl⟩ := hrΓ k a ha ha' (hx k a ha rfl)
        exact ⟨κ l 0, hκW l _ rfl, by rwa [hvp _ hx]⟩
  exact hTA (mk_mem_prod (b := ⟨v r, ψ⟩) hrT (hWA h9))

end BareCurves
