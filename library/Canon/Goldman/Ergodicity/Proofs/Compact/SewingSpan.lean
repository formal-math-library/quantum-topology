/-
The twist rates over two handles with values on one maximal torus span.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.SewingCovector
import Canon.Lemmas.Goldman.Symplectic.SmoothLocus

/-!
# The rates of the sewing twists span

Let `b` be regular in the torus `exp t` and let `(c, e)` vary in a fibre of the commutator with
`c e c⁻¹` regular in the same torus at `p`.  Along the fibre the conjugates `c e c⁻¹` move in all
directions modulo `t`: the equation for their velocities has a solution because its right hand
side is orthogonal to the vectors of `t` fixed by the other letter.  So by the covector lemma a
covector killing the rates `ζ - Ad b⁻¹ ζ`, `ζ` fixed by `b⁻¹ c e c⁻¹`, lies in `t`.  When this
holds for all neighbouring tori it is central.

## Main results

* `Goldman.CompactErgodicity.exists_fibre_velocity`: the velocities of the conjugates.
* `Goldman.CompactErgodicity.mem_of_orthogonal_rates`: the covector lies in `t`.
* `Goldman.CompactErgodicity.chartAd_mem_of_orthogonal_twistRates`: the same for the twist.
-/

open Filter Function Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E}

omit [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] in
include hB hsym hpos in
/-- What `1 - Ad h` gives on `t` after projection: every right hand side of the form
`z - Ad h z` is reached from `t`, up to the orthogonal of `t`. -/
theorem exists_mem_orthogonal_sub_chartAd (h : G) (z : E) :
    ∃ τ ∈ t, ∀ v ∈ t, Bc ((z + τ) - chartAd 𝓘(ℝ, E) h (z + τ)) v = 0 := by
  let f : E →ₗ[ℝ] Dual ℝ t :=
    ((Bc.toLinearMap₁₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ).compl₂ t.subtype) ∘ₗ
      (LinearMap.id - (chartAd 𝓘(ℝ, E) h).toLinearMap)
  have hf : ∀ x (v : t), f x v = Bc (x - chartAd 𝓘(ℝ, E) h x) v := fun x v => rfl
  let T : t →ₗ[ℝ] Dual ℝ t := f ∘ₗ t.subtype
  have hfix : ∀ τ ∈ T.ker, chartAd 𝓘(ℝ, E) h (τ : E) = τ := fun τ hτ => by
    refine by_contra fun hne => (hpos _ (sub_ne_zero.2 fun h => hne h.symm)).ne' ?_
    have h1 : Bc ((τ : E) - chartAd 𝓘(ℝ, E) h τ) τ = 0 := by
      rw [← hf, show f τ = 0 from LinearMap.mem_ker.1 hτ, LinearMap.zero_apply]
    have h2 := hB h τ τ
    simp only [map_sub, sub_apply] at h1 ⊢
    linarith [h2, hsym (τ : E) (chartAd 𝓘(ℝ, E) h τ)]
  have hann : ∀ x, f x ∈ T.ker.dualAnnihilator := fun x =>
    (Submodule.mem_dualAnnihilator _).2 fun τ hτ => by
      have h2 := hB h x τ
      rw [hfix τ hτ] at h2
      simp [hf, h2]
  have hrange : T.range = T.ker.dualAnnihilator := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨τ, rfl⟩
      exact hann τ
    · have h1 := T.finrank_range_add_finrank_ker
      have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq T.ker
      omega
  obtain ⟨τ, hτ⟩ : -f z ∈ T.range := hrange ▸ Submodule.neg_mem _ (hann z)
  refine ⟨τ, τ.2, fun v hv => ?_⟩
  have h := DFunLike.congr_fun (eq_neg_iff_add_eq_zero.1 hτ) ⟨v, hv⟩
  change f τ ⟨v, hv⟩ + f z ⟨v, hv⟩ = 0 at h
  rw [hf, hf] at h
  simp only [map_add, map_sub, add_apply, sub_apply] at h ⊢
  linarith

omit [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] in
include hB hpos in
/-- Every vector is a vector fixed by `Ad g` plus a difference `q - Ad g q`. -/
theorem exists_fixed_add_sub_chartAd (g : G) (v : E) :
    ∃ h q : E, chartAd 𝓘(ℝ, E) g h = h ∧ v = h + (q - chartAd 𝓘(ℝ, E) g q) := by
  let D : E →ₗ[ℝ] E := LinearMap.id - (chartAd 𝓘(ℝ, E) g).toLinearMap
  have hd : Disjoint D.ker D.range := disjoint_iff_inf_le.2 fun y hy => by
    obtain ⟨hy1, x, rfl⟩ := hy
    refine (Submodule.mem_bot ℝ).2 (by_contra fun hne => (hpos _ hne).ne' ?_)
    have h := hB g x (D x)
    rw [show chartAd 𝓘(ℝ, E) g (D x) = D x from (sub_eq_zero.1 (LinearMap.mem_ker.1 hy1)).symm] at h
    simp [D] at h ⊢
    linarith
  have hc : D.ker ⊔ D.range = ⊤ :=
    Submodule.eq_top_of_disjoint _ _ (by rw [← D.finrank_range_add_finrank_ker, add_comm]) hd
  obtain ⟨h, hh, _, ⟨q, rfl⟩, hv⟩ :=
    Submodule.mem_sup.1 (hc.symm ▸ Submodule.mem_top : v ∈ D.ker ⊔ D.range)
  exact ⟨h, q, (sub_eq_zero.1 (LinearMap.mem_ker.1 hh)).symm, hv.symm⟩

omit [T2Space G] [CompactSpace G] in
include hB hsym hpos in
/-- **Velocities of the conjugates along a fibre of the commutator.**  If `c e c⁻¹` fixes exactly
`t`, then for every `x` some variation `(α, ε)` of `(c, e)` that keeps the commutator moves
`c e c⁻¹` at a rate equal to `x` modulo `t`. -/
theorem exists_fibre_velocity {c e : G}
    (hy : ∀ v, chartAd 𝓘(ℝ, E) (c * e * c⁻¹) v = v ↔ v ∈ t) (x : E) :
    ∃ α ε : E, α - chartAd 𝓘(ℝ, E) (c * e * c⁻¹) α +
        (chartAd 𝓘(ℝ, E) c ε - chartAd 𝓘(ℝ, E) ⁅c, e⁆ ε) = 0 ∧
      α - chartAd 𝓘(ℝ, E) (c * e * c⁻¹) α + chartAd 𝓘(ℝ, E) c ε - x ∈ t := by
  set h := c * ⁅c, e⁆⁻¹
  obtain ⟨τ, hτ, horth⟩ := exists_mem_orthogonal_sub_chartAd Bc hB hsym hpos (t := t) h x
  obtain ⟨v, α, hvfix, hv⟩ := exists_fixed_add_sub_chartAd Bc hB hpos (c * e * c⁻¹)
    ((x + τ) - chartAd 𝓘(ℝ, E) h (x + τ))
  have hv0 : v = 0 := by_contra fun hne => (hpos v hne).ne' <| by
    have h1 := horth v ((hy v).1 hvfix)
    have h2 := hB (c * e * c⁻¹) α v
    rw [hvfix] at h2
    rw [hv, map_add, map_sub, add_apply, sub_apply] at h1
    linarith
  rw [hv0, zero_add] at hv
  have hm : ∀ z, chartAd 𝓘(ℝ, E) ⁅c, e⁆ (chartAd 𝓘(ℝ, E) ⁅c, e⁆⁻¹ z) = z := fun z =>
    chartAd_apply_inv _ _ z
  refine ⟨α, chartAd 𝓘(ℝ, E) ⁅c, e⁆⁻¹ (x + τ), ?_, ?_⟩
  · rw [hm, ← ContinuousLinearMap.comp_apply, ← chartAd_mul, ← hv]
    abel
  · rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul, ← hv, sub_add_cancel, add_sub_cancel_left]
    exact hτ

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The velocity of a conjugate `c e c⁻¹`. -/
theorem rightLogDeriv_conj {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {c e : P → G}
    {p : P} (hc : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ c p) (he : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ e p)
    (u : P) : rightLogDeriv 𝓘(ℝ, E) (fun q => c q * e q * (c q)⁻¹) p u =
      rightLogDeriv 𝓘(ℝ, E) c p u - chartAd 𝓘(ℝ, E) (c p * e p * (c p)⁻¹)
        (rightLogDeriv 𝓘(ℝ, E) c p u) +
        chartAd 𝓘(ℝ, E) (c p) (rightLogDeriv 𝓘(ℝ, E) e p u) := by
  have hce : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => c q * e q) p := hc.mul he
  have hci : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => (c q)⁻¹) p := hc.inv
  have hi : rightLogDeriv 𝓘(ℝ, E) (fun q => (c q)⁻¹) p =
      -(chartAd 𝓘(ℝ, E) (c p)⁻¹ ∘L rightLogDeriv 𝓘(ℝ, E) c p) := by
    have h := rightLogDeriv_mul 𝓘(ℝ, E) hci hc
    simp only [inv_mul_cancel, rightLogDeriv_const] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hAd : ∀ (g k : G) v, chartAd 𝓘(ℝ, E) (g * k) v =
      chartAd 𝓘(ℝ, E) g (chartAd 𝓘(ℝ, E) k v) := fun g k v => by rw [chartAd_mul]; rfl
  rw [rightLogDeriv_mul 𝓘(ℝ, E) hce hci, rightLogDeriv_mul 𝓘(ℝ, E) hc he, hi]
  simp [← hAd]
  abel

variable (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)

include hB hsym hpos habel hmax in
/-- **The covector lies in `t`.**  Let `b` fix exactly `t`, let `(c, e)` run through a family with
constant commutator whose velocities at `p` are all of the kernel of the linearised commutator,
with `c e c⁻¹` fixing exactly `t` at `p`, and let `κ` kill the rates `ζ - Ad b⁻¹ ζ`, `ζ` fixed by
`b⁻¹ c e c⁻¹`, on a set that is dense near `p`.  Then `κ` lies in `t`. -/
theorem mem_of_orthogonal_rates {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : G} (hb : ∀ v, chartAd 𝓘(ℝ, E) b v = v ↔ v ∈ t) {c e : P → G} {p : P}
    (hc : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ c q)
    (he : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ e q)
    (hy : ∀ v, chartAd 𝓘(ℝ, E) (c p * e p * (c p)⁻¹) v = v ↔ v ∈ t)
    (hfull : ∀ α ε : E, α - chartAd 𝓘(ℝ, E) (c p * e p * (c p)⁻¹) α +
      (chartAd 𝓘(ℝ, E) (c p) ε - chartAd 𝓘(ℝ, E) ⁅c p, e p⁆ ε) = 0 →
      ∃ u, rightLogDeriv 𝓘(ℝ, E) c p u = α ∧ rightLogDeriv 𝓘(ℝ, E) e p u = ε)
    {κ : E} (hκ : ∀ᶠ q in 𝓝 p, q ∈ closure {r |
      ∀ ζ, chartAd 𝓘(ℝ, E) (b⁻¹ * (c r * e r * (c r)⁻¹)) ζ = ζ →
        Bc κ (ζ - chartAd 𝓘(ℝ, E) b⁻¹ ζ) = 0}) : κ ∈ t := by
  let w : E := κ - chartAd 𝓘(ℝ, E) b κ
  let η : P → G := fun q => b⁻¹ * (c q * e q * (c q)⁻¹)
  have hrate : ∀ ζ, Bc w ζ = Bc κ (ζ - chartAd 𝓘(ℝ, E) b⁻¹ ζ) := fun ζ => by
    have h := hB b κ (chartAd 𝓘(ℝ, E) b⁻¹ ζ)
    rw [chartAd_apply_inv] at h
    simp [w, h]
  have hAd : ∀ (g k : G) v, chartAd 𝓘(ℝ, E) (g * k) v =
      chartAd 𝓘(ℝ, E) g (chartAd 𝓘(ℝ, E) k v) := fun g k v => by rw [chartAd_mul]; rfl
  have hbinv : ∀ v ∈ t, chartAd 𝓘(ℝ, E) b⁻¹ v = v := fun v hv => by
    conv_lhs => rw [← (hb v).2 hv, ← hAd, inv_mul_cancel, chartAd_one]
    rfl
  have hηs : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ η q := by
    filter_upwards [hc, he] with q hcq heq
    exact contMDiffAt_const.mul ((hcq.mul heq).mul hcq.inv)
  have hvel : ∀ u, rightLogDeriv 𝓘(ℝ, E) η p u = chartAd 𝓘(ℝ, E) b⁻¹
      (rightLogDeriv 𝓘(ℝ, E) c p u - chartAd 𝓘(ℝ, E) (c p * e p * (c p)⁻¹)
        (rightLogDeriv 𝓘(ℝ, E) c p u) +
        chartAd 𝓘(ℝ, E) (c p) (rightLogDeriv 𝓘(ℝ, E) e p u)) := fun u => by
    have hyd : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => c q * e q * (c q)⁻¹) p :=
      (hc.self_of_nhds.mul he.self_of_nhds).mul hc.self_of_nhds.inv
    show rightLogDeriv 𝓘(ℝ, E) (fun q => b⁻¹ * (c q * e q * (c q)⁻¹)) p u = _
    rw [rightLogDeriv_mul 𝓘(ℝ, E) (x := fun _ : P => b⁻¹) contMDiffAt_const hyd,
      rightLogDeriv_const, zero_add, ContinuousLinearMap.comp_apply,
      rightLogDeriv_conj hc.self_of_nhds he.self_of_nhds]
  have hw0 : w = 0 := by
    refine eq_zero_of_forall_orthogonal_fixed Bc hB hsym hpos habel hmax (p := p) hηs
      (fun v hv => by rw [hAd, (hy v).2 hv, hbinv v hv]) (fun x => ?_) (fun v hv => ?_) ?_
    · obtain ⟨α, ε, h0, hmem⟩ := exists_fibre_velocity Bc hB hsym hpos hy (chartAd 𝓘(ℝ, E) b x)
      obtain ⟨u, hu₁, hu₂⟩ := hfull α ε h0
      refine ⟨u, ?_⟩
      have h2 := hbinv _ hmem
      rw [map_sub, ← hAd, inv_mul_cancel, chartAd_one, ContinuousLinearMap.id_apply] at h2
      rw [hvel, hu₁, hu₂, h2]
      exact hmem
    · rw [hrate, hbinv v hv, sub_self, map_zero]
    · refine hκ.mono fun q hq => closure_mono ?_ hq
      intro r hr ζ hζ
      rw [hrate]
      exact hr ζ hζ
  exact (hb κ).1 (sub_eq_zero.1 hw0).symm

include hB hsym hpos habel hmax in
/-- **The twist rates span.**  The rate of the twist along `y = b⁻¹ c e c⁻¹` in the commutator of
`(a, b)` is `Ad ⁅a, b⁆ (ζ - Ad b ζ)`, `ζ` fixed by `y`.  A covector killing these rates at a dense
set of members is moved into `t` by `Ad ⁅a, b⁆⁻¹`. -/
theorem chartAd_mem_of_orthogonal_twistRates {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b : G} (hb : ∀ v, chartAd 𝓘(ℝ, E) b v = v ↔ v ∈ t) {c e : P → G} {p : P}
    (hc : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ c q)
    (he : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ e q)
    (hy : ∀ v, chartAd 𝓘(ℝ, E) (c p * e p * (c p)⁻¹) v = v ↔ v ∈ t)
    (hfull : ∀ α ε : E, α - chartAd 𝓘(ℝ, E) (c p * e p * (c p)⁻¹) α +
      (chartAd 𝓘(ℝ, E) (c p) ε - chartAd 𝓘(ℝ, E) ⁅c p, e p⁆ ε) = 0 →
      ∃ u, rightLogDeriv 𝓘(ℝ, E) c p u = α ∧ rightLogDeriv 𝓘(ℝ, E) e p u = ε)
    {κ : E} (hκ : ∀ᶠ q in 𝓝 p, q ∈ closure {r |
      ∀ ζ, chartAd 𝓘(ℝ, E) (b⁻¹ * (c r * e r * (c r)⁻¹)) ζ = ζ →
        Bc κ (chartAd 𝓘(ℝ, E) ⁅a, b⁆ (ζ - chartAd 𝓘(ℝ, E) b ζ)) = 0}) :
    chartAd 𝓘(ℝ, E) ⁅a, b⁆⁻¹ κ ∈ t := by
  set m := ⁅a, b⁆
  have hAd : ∀ (g k : G) v, chartAd 𝓘(ℝ, E) (g * k) v =
      chartAd 𝓘(ℝ, E) g (chartAd 𝓘(ℝ, E) k v) := fun g k v => by rw [chartAd_mul]; rfl
  set κ' := chartAd 𝓘(ℝ, E) (m * b)⁻¹ κ
  have hκ' : κ' ∈ t := by
    refine mem_of_orthogonal_rates Bc hB hsym hpos habel hmax hb hc he hy hfull
      (hκ.mono fun q hq => closure_mono ?_ hq)
    intro r hr ζ hζ
    have h := hr ζ hζ
    have h2 := hB (m * b) κ' (ζ - chartAd 𝓘(ℝ, E) b⁻¹ ζ)
    rw [chartAd_apply_inv, map_sub (chartAd 𝓘(ℝ, E) (m * b)), ← hAd, mul_inv_cancel_right,
      hAd] at h2
    rw [map_sub, map_sub] at h
    rw [map_sub] at h2
    linarith
  have hm : chartAd 𝓘(ℝ, E) m⁻¹ κ = chartAd 𝓘(ℝ, E) b κ' := by
    rw [← hAd]
    congr 2
    group
  rw [hm, (hb κ').2 hκ']
  exact hκ'

omit [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] in
include habel hmax in
/-- Conjugates of maximal abelian subspaces are maximal abelian. -/
theorem maximalAbelian_map (g : G) :
    (∀ x ∈ t.map (chartAd 𝓘(ℝ, E) g).toLinearMap, ∀ y ∈ t.map (chartAd 𝓘(ℝ, E) g).toLinearMap,
        structureForm 𝓘(ℝ, E) G x y = 0) ∧
      ∀ y, (∀ x ∈ t.map (chartAd 𝓘(ℝ, E) g).toLinearMap, structureForm 𝓘(ℝ, E) G x y = 0) →
        y ∈ t.map (chartAd 𝓘(ℝ, E) g).toLinearMap := by
  refine ⟨?_, fun y hy => ⟨chartAd 𝓘(ℝ, E) g⁻¹ y, hmax _ fun x hx => ?_, chartAd_apply_inv _ g y⟩⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    show structureForm 𝓘(ℝ, E) G (chartAd 𝓘(ℝ, E) g x) (chartAd 𝓘(ℝ, E) g y) = 0
    rw [← chartAd_structureForm, habel x hx y hy, map_zero]
  · have h := congrArg (chartAd 𝓘(ℝ, E) g⁻¹) (hy _ ⟨x, hx, rfl⟩)
    change chartAd 𝓘(ℝ, E) g⁻¹ (structureForm 𝓘(ℝ, E) G (chartAd 𝓘(ℝ, E) g x) y) = _ at h
    rwa [chartAd_structureForm, map_zero,
      show chartAd 𝓘(ℝ, E) g⁻¹ (chartAd 𝓘(ℝ, E) g x) = x by
        simpa using chartAd_apply_inv 𝓘(ℝ, E) g⁻¹ x] at h

end Goldman.CompactErgodicity
