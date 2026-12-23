/-
The rates of the sewing twists span the values of a box.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.SewingTori
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.HandleDifferential

/-!
# The sewing rates in a box

Let all handles `(a, b)` of the base point of a box have `a b a⁻¹` regular in one torus `exp t`.
Turning a handle to `(a b a⁻¹ a⁻¹ (a b a⁻¹)⁻¹, a b⁻¹ a⁻¹)` keeps its commutator, so two
neighbouring handles are sewn along `y = (a b a⁻¹) (c d c⁻¹)`.  Near the base point every
nearby torus carries values of both handles, so a covector killing the rates of this twist on a
dense part of the slice is central.  A functional on the second coordinate of the box is a tuple
of covectors of the commutators; when each difference of neighbours is central the functional
vanishes, as the product of the commutators is constant.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_velocity_turn`: the turned handle fills its kernel.
* `Goldman.CompactErgodicity.Orbit.exists_nhds_forall_pairRates_mem_center`: one pair.
* `Goldman.CompactErgodicity.Orbit.exists_nhds_forall_functional_eq_zero`: the rates span.
-/

open Filter Function Module Set Metric LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- Turning a handle does not change its commutator. -/
theorem commutatorElement_turn {Γ : Type*} [Group Γ] (a b : Γ) :
    ⁅a * b * a⁻¹ * a⁻¹ * (a * b * a⁻¹)⁻¹, a * b⁻¹ * a⁻¹⁆ = ⁅a, b⁆ := by
  simp only [commutatorElement_def]
  group

/-- If a family of pairs has all of the kernel of the linearised commutator as velocities, so has
the turned family. -/
theorem exists_velocity_turn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a b : P → G}
    {p : P} (ha : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ a p) (hb : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ b p)
    (hfull : ∀ α ε : E, handleMap (chartAdRep 𝓘(ℝ, E)) (a p) (b p) (α, ε) = 0 →
      ∃ u, rightLogDeriv 𝓘(ℝ, E) a p u = α ∧ rightLogDeriv 𝓘(ℝ, E) b p u = ε)
    {α ε : E} (h : handleMap (chartAdRep 𝓘(ℝ, E))
      (a p * b p * (a p)⁻¹ * (a p)⁻¹ * (a p * b p * (a p)⁻¹)⁻¹) (a p * (b p)⁻¹ * (a p)⁻¹)
        (α, ε) = 0) :
    ∃ u, rightLogDeriv 𝓘(ℝ, E)
        (fun q => a q * b q * (a q)⁻¹ * (a q)⁻¹ * (a q * b q * (a q)⁻¹)⁻¹) p u = α ∧
      rightLogDeriv 𝓘(ℝ, E) (fun q => a q * (b q)⁻¹ * (a q)⁻¹) p u = ε := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hAd : ∀ (g k : G) y, chartAd 𝓘(ℝ, E) (g * k) y =
      chartAd 𝓘(ℝ, E) g (chartAd 𝓘(ℝ, E) k y) := fun g k y => by rw [chartAd_mul]; rfl
  -- the velocities `δ` of `a b a⁻¹` and `x`, `y` of `a`, `b` that give `α`, `ε`
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = -chartAd 𝓘(ℝ, E) (a p * b p * (a p)⁻¹) ε := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = chartAd 𝓘(ℝ, E) (a p * (a p * b p * (a p)⁻¹)⁻¹) (δ -
      chartAd 𝓘(ℝ, E) (a p * b p * (a p)⁻¹ * (a p)⁻¹ * (a p * b p * (a p)⁻¹)⁻¹) δ - α) :=
    ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = chartAd 𝓘(ℝ, E) (a p)⁻¹
      (δ - x + chartAd 𝓘(ℝ, E) (a p * b p * (a p)⁻¹) x) := ⟨_, rfl⟩
  have hker : handleMap (chartAdRep 𝓘(ℝ, E)) (a p) (b p) (x, y) = 0 := by
    rw [← h]
    subst hy hx hδ
    simp [handleMap, chartAdRep_apply, ← hAd, commutatorElement_def, mul_assoc]
    abel
  obtain ⟨u, hua, hub⟩ := hfull x y hker
  have hu : ∀ {c : P → G}, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ c p →
      rightLogDeriv 𝓘(ℝ, E) (fun q => (c q)⁻¹) p u =
        -chartAd 𝓘(ℝ, E) (c p)⁻¹ (rightLogDeriv 𝓘(ℝ, E) c p u) := fun {c} hc => by
    have h := DFunLike.congr_fun (rightLogDeriv_mul 𝓘(ℝ, E) hc.inv hc) u
    simp only [inv_mul_cancel, rightLogDeriv_const, zero_apply,
      add_apply, ContinuousLinearMap.comp_apply] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hd : rightLogDeriv 𝓘(ℝ, E) (fun q => a q * b q * (a q)⁻¹) p u = δ := by
    rw [rightLogDeriv_conj ha hb, hua, hub]
    subst hy
    simp [← hAd]
  refine ⟨u, ?_, ?_⟩
  · rw [rightLogDeriv_conj (c := fun q => a q * b q * (a q)⁻¹) (e := fun q => (a q)⁻¹)
      ((ha.mul hb).mul ha.inv) ha.inv, hu ha, hd, hua]
    subst hx
    simp [← hAd, mul_assoc]
  · rw [rightLogDeriv_conj (e := fun q => (b q)⁻¹) ha hb.inv, hu hb, hua, hub]
    subst hy hx hδ
    simp [← hAd, mul_assoc]
    abel

variable [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)

include hB hsym hpos habel hmax in
/-- **One pair.**  Let `(a, b)` and `(c, d)` be families over a slice space and the values with
constant commutator along the slices, all of the kernels as velocities there, and `a b a⁻¹` and
`c d c⁻¹` fixing exactly `t` at `0`.  For values near `0` a covector killing the rates of the
sewing twist on an open set dense in a fixed neighbourhood of the slices is central. -/
theorem exists_nhds_forall_pairRates_mem_center {P K : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] {a b c d : P × K → G}
    (hs : ∀ᶠ z in 𝓝 (0 : P × K),
      ContMDiffAt 𝓘(ℝ, P × K) 𝓘(ℝ, E) ∞ a z ∧ ContMDiffAt 𝓘(ℝ, P × K) 𝓘(ℝ, E) ∞ b z ∧
        ContMDiffAt 𝓘(ℝ, P × K) 𝓘(ℝ, E) ∞ c z ∧ ContMDiffAt 𝓘(ℝ, P × K) 𝓘(ℝ, E) ∞ d z)
    (hconst : ∀ᶠ z in 𝓝 (0 : P × K), ⁅a z, b z⁆ = ⁅a (0, z.2), b (0, z.2)⁆)
    (hfull₁ : ∀ᶠ z in 𝓝 (0 : P × K), ∀ α ε : E,
      handleMap (chartAdRep 𝓘(ℝ, E)) (a z) (b z) (α, ε) = 0 → ∃ u : P,
        rightLogDeriv 𝓘(ℝ, E) a z (u, 0) = α ∧ rightLogDeriv 𝓘(ℝ, E) b z (u, 0) = ε)
    (hfull₂ : ∀ᶠ z in 𝓝 (0 : P × K), ∀ α ε : E,
      handleMap (chartAdRep 𝓘(ℝ, E)) (c z) (d z) (α, ε) = 0 → ∃ u : P,
        rightLogDeriv 𝓘(ℝ, E) c z (u, 0) = α ∧ rightLogDeriv 𝓘(ℝ, E) d z (u, 0) = ε)
    (h₁ : ∀ v, chartAd 𝓘(ℝ, E) (a 0 * b 0 * (a 0)⁻¹) v = v ↔ v ∈ t)
    (h₂ : ∀ v, chartAd 𝓘(ℝ, E) (c 0 * d 0 * (c 0)⁻¹) v = v ↔ v ∈ t)
    {V : Set (P × P)} (hV : V ∈ 𝓝 0) :
    ∀ᶠ μ in 𝓝 (0 : K), ∀ O : Set (P × P), IsOpen O → V ⊆ closure O → ∀ κ : E,
      (∀ x ∈ O, ∀ ζ, chartAd 𝓘(ℝ, E) (a (x.1, μ) * b (x.1, μ) * (a (x.1, μ))⁻¹ *
          (c (x.2, μ) * d (x.2, μ) * (c (x.2, μ))⁻¹)) ζ = ζ →
        Bc κ (chartAd 𝓘(ℝ, E) ⁅a (x.1, μ), b (x.1, μ)⁆
          (ζ - chartAd 𝓘(ℝ, E) (a (x.1, μ) * (b (x.1, μ))⁻¹ * (a (x.1, μ))⁻¹) ζ)) = 0) →
      κ ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨N, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  obtain ⟨ex, hex, hexs, hex0, -, -, -, hexvel⟩ :=
    exists_smooth_exponential (E := E) (φ := ι) hι hinj
  have hexd := rightLogDeriv_exp_zero hexs hexvel
  have hAd : ∀ (g k : G) y, chartAd 𝓘(ℝ, E) (g * k) y =
      chartAd 𝓘(ℝ, E) g (chartAd 𝓘(ℝ, E) k y) := fun g k y => by rw [chartAd_mul]; rfl
  -- the torus coordinate of a handle moves in the directions of its slice
  have hcoord : ∀ {p q : P × K → G}, ContMDiffAt 𝓘(ℝ, P × K) 𝓘(ℝ, E) ∞ p 0 →
      ContMDiffAt 𝓘(ℝ, P × K) 𝓘(ℝ, E) ∞ q 0 →
      (∀ α ε : E, handleMap (chartAdRep 𝓘(ℝ, E)) (p 0) (q 0) (α, ε) = 0 → ∃ u : P,
        rightLogDeriv 𝓘(ℝ, E) p 0 (u, 0) = α ∧ rightLogDeriv 𝓘(ℝ, E) q 0 (u, 0) = ε) →
      (∀ v, chartAd 𝓘(ℝ, E) (p 0 * q 0 * (p 0)⁻¹) v = v ↔ v ∈ t) →
      ∃ v : P × K → E, ContDiffAt ℝ ∞ v 0 ∧ v 0 = 0 ∧ (∀ z, ∀ y ∈ t, Bc (v z) y = 0) ∧
        (∀ x, (∀ y ∈ t, Bc x y = 0) → ∃ u ∈ {u : P × K | u.2 = 0}, fderiv ℝ v 0 u = x) ∧
        ∀ᶠ z in 𝓝 0, ∀ y, chartAd 𝓘(ℝ, E) (p z * q z * (p z)⁻¹) y = y ↔
          chartAd 𝓘(ℝ, E) (ex (v z))⁻¹ y ∈ t := fun {p q} hp hq hf h0 => by
    refine exists_torusCoordinate Bc hB hpos habel hι hinj hex hexs hex0 hexd
      ((hp.mul hq).mul hp.inv) h0 fun x => ?_
    obtain ⟨α, ε, hαε, hmem⟩ := exists_fibre_velocity Bc hB hsym hpos h0 x
    obtain ⟨u, hu₁, hu₂⟩ := hf α ε (by
      simpa [handleMap, chartAdRep_apply, ← hAd, mul_assoc] using hαε)
    refine ⟨(u, 0), rfl, ?_⟩
    show rightLogDeriv 𝓘(ℝ, E) (fun z => p z * q z * (p z)⁻¹) 0 (u, 0) - x ∈ t
    rw [rightLogDeriv_conj hp hq, hu₁, hu₂]
    exact hmem
  obtain ⟨ha0, hb0, hc0, hd0⟩ := hs.self_of_nhds
  obtain ⟨v₁, hv₁s, hv₁0, hv₁o, -, hv₁t⟩ := hcoord ha0 hb0 hfull₁.self_of_nhds h₁
  obtain ⟨v₂, hv₂s, hv₂0, hv₂o, hv₂d, hv₂t⟩ := hcoord hc0 hd0 hfull₂.self_of_nhds h₂
  let W : Submodule ℝ E :=
    { carrier := {x | ∀ y ∈ t, Bc x y = 0}
      add_mem' := fun hu hv y hy => by simp [hu y hy, hv y hy]
      zero_mem' := fun y _ => by simp
      smul_mem' := fun r u hu y hy => by simp [hu y hy] }
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  let pW : E →L[ℝ] W := LinearMap.toContinuousLinearMap (W.projectionOnto W' hW')
  have hpW : ∀ x (hx : x ∈ W), pW x = ⟨x, hx⟩ := fun x hx =>
    Submodule.projectionOnto_apply_left hW' ⟨x, hx⟩
  have hpW' : ∀ x : W, pW (x : E) = x := fun x => hpW x x.2
  -- the coordinate of the second handle and the value are open at `0`
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hopen := ((pW.hasStrictFDerivAt.comp 0 (hv₂s.hasStrictFDerivAt (by simp))).prodMk
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := P) (F := K))).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.2 fun x => by
        obtain ⟨⟨u, -⟩, rfl, hu⟩ := hv₂d
          (((x.1 - pW (fderiv ℝ v₂ 0 (0, x.2))) : W) : E)
          (x.1 - pW (fderiv ℝ v₂ 0 (0, x.2))).2
        refine ⟨(u, x.2), ?_⟩
        have hsplit : fderiv ℝ v₂ 0 (u, x.2) = fderiv ℝ v₂ 0 (u, 0) + fderiv ℝ v₂ 0 (0, x.2) := by
          rw [← map_add]; simp
        ext1
        · simp [hsplit, hu, hpW']
        · simp)
  obtain ⟨U₀, hU₀, hU₀o, h0U⟩ := _root_.mem_nhds_iff.1
    (((hs.and hconst).and (hfull₁.and hfull₂)).and (hv₁t.and hv₂t))
  obtain ⟨V', hV', hV'o, h0V⟩ := _root_.mem_nhds_iff.1 hV
  have hin : Continuous fun μ : K => ((0 : P), μ) := continuous_const.prodMk continuous_id
  have hhit : ∀ᶠ μ in 𝓝 (0 : K), ∃ z ∈ U₀ ∩ (fun z : P × K => ((0 : P), z.1)) ⁻¹' V',
      z.2 = μ ∧ pW (v₂ z) = pW (v₁ (0, μ)) := by
    have hmem : U₀ ∩ (fun z : P × K => ((0 : P), z.1)) ⁻¹' V' ∈ 𝓝 (0 : P × K) :=
      inter_mem (hU₀o.mem_nhds h0U) ((hV'o.preimage
        (continuous_const.prodMk continuous_fst)).mem_nhds h0V)
    have h := image_mem_map (m := fun z : P × K => (pW (v₂ z), z.2)) hmem
    rw [show Filter.map (fun z : P × K => (pW (v₂ z), z.2)) (𝓝 0) = 𝓝 ((0 : W), (0 : K)) by
      simpa [hv₂0] using hopen] at h
    have ht : Tendsto (fun μ : K => (pW (v₁ (0, μ)), μ)) (𝓝 0) (𝓝 ((0 : W), (0 : K))) := by
      have h1 : ContinuousAt (fun μ : K => v₁ (0, μ)) 0 :=
        ContinuousAt.comp (g := v₁) hv₁s.continuousAt hin.continuousAt
      have h2 := ((pW.continuous.continuousAt.comp h1).prodMk continuousAt_id).tendsto
      have h3 : v₁ ((0 : P), (0 : K)) = 0 := hv₁0
      simpa [h3, Function.comp_def] using h2
    filter_upwards [ht.eventually h] with μ ⟨z, hz, heq⟩
    exact ⟨z, hz, (Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
  filter_upwards [hhit, hin.continuousAt.eventually (hU₀o.mem_nhds h0U)]
    with μ ⟨⟨q₂, μ'⟩, ⟨hq₂U, hq₂V⟩, hμ', hpv⟩ hq₁U
  obtain rfl : μ = μ' := hμ'.symm
  intro O hO hOd κ hκ
  have hveq : v₂ (q₂, μ) = v₁ (0, μ) := by
    simpa [hpW _ (hv₂o _), hpW _ (hv₁o _)] using hpv
  obtain ⟨habel', hmax'⟩ := maximalAbelian_map habel hmax (ex (v₁ (0, μ)))
  have hset : ∀ z, z ∈ t.map (chartAd 𝓘(ℝ, E) (ex (v₁ (0, μ)))).toLinearMap ↔
      chartAd 𝓘(ℝ, E) (ex (v₁ (0, μ)))⁻¹ z ∈ t := fun z =>
    ⟨fun ⟨y, hy, h⟩ => by
        rw [← h]
        show chartAd 𝓘(ℝ, E) (ex (v₁ (0, μ)))⁻¹ (chartAd 𝓘(ℝ, E) (ex (v₁ (0, μ))) y) ∈ t
        rwa [← hAd, inv_mul_cancel, chartAd_one],
      fun h => ⟨_, h, chartAd_apply_inv _ _ z⟩⟩
  -- along a slice
  have hsl : ∀ {p : P × K → G} {q : P}, ContMDiffAt 𝓘(ℝ, P × K) 𝓘(ℝ, E) ∞ p (q, μ) →
      ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun r => p (r, μ)) q ∧ ∀ u,
        rightLogDeriv 𝓘(ℝ, E) (fun r => p (r, μ)) q u = rightLogDeriv 𝓘(ℝ, E) p (q, μ) (u, 0) :=
    fun {p q} hp => by
    have hf : HasFDerivAt (fun r : P => (r, μ)) (ContinuousLinearMap.inl ℝ P K) q :=
      hasFDerivAt_prodMk_left q μ
    refine ⟨hp.comp q (contDiff_id.prodMk contDiff_const).contDiffAt.contMDiffAt, fun u => ?_⟩
    rw [rightLogDeriv_comp 𝓘(ℝ, E) (f := fun r : P => (r, μ)) hp hf.differentiableAt, hf.fderiv]
    simp
  have hev : ∀ (q : P), (q, μ) ∈ U₀ → ∀ᶠ r in 𝓝 q, (r, μ) ∈ U₀ := fun q hq =>
    (continuous_id.prodMk continuous_const).continuousAt.eventually (hU₀o.mem_nhds hq)
  have hsU := fun {z} (hz : z ∈ U₀) => (hU₀ hz).1.1.1
  obtain ⟨has, hbs, -, -⟩ := hsU hq₁U
  obtain ⟨-, -, hcs, hds⟩ := hsU hq₂U
  refine mem_centerSubmodule_of_orthogonal_pairRates Bc hB hsym hpos habel' hmax'
    (a := fun r => a (r, μ) * b (r, μ) * (a (r, μ))⁻¹ * (a (r, μ))⁻¹ *
      (a (r, μ) * b (r, μ) * (a (r, μ))⁻¹)⁻¹)
    (b := fun r => a (r, μ) * (b (r, μ))⁻¹ * (a (r, μ))⁻¹) (p₁ := 0)
    (c := fun r => c (r, μ)) (e := fun r => d (r, μ)) (p₂ := q₂) (O := O)
    (((hsl has).1.mul (hsl hbs).1.inv).mul (hsl has).1.inv) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hO ?_ ?_
  · filter_upwards [hev 0 hq₁U] with r hr
    rw [commutatorElement_turn, commutatorElement_turn, (hU₀ hr).1.1.2]
  · exact fun α ε h => exists_velocity_turn (hsl has).1 (hsl hbs).1 (fun x y hxy => by
      obtain ⟨u, hu₁, hu₂⟩ := (hU₀ hq₁U).1.2.1 x y hxy
      exact ⟨u, by rw [(hsl has).2, hu₁], by rw [(hsl hbs).2, hu₂]⟩) h
  · intro v
    rw [hset, ← (hU₀ hq₁U).2.1 v,
      show a (0, μ) * (b (0, μ))⁻¹ * (a (0, μ))⁻¹ = (a (0, μ) * b (0, μ) * (a (0, μ))⁻¹)⁻¹ by
        group]
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> conv_lhs => rw [← h]
    · rw [chartAd_apply_inv]
    · rw [← hAd, inv_mul_cancel, chartAd_one]
      rfl
  · exact (hev q₂ hq₂U).mono fun r hr => (hsl (hsU hr).2.2.1).1
  · exact (hev q₂ hq₂U).mono fun r hr => (hsl (hsU hr).2.2.2).1
  · filter_upwards [hev q₂ hq₂U] with r hr α ε h
    obtain ⟨u, hu₁, hu₂⟩ := (hU₀ hr).1.2.2 α ε h
    exact ⟨u, by rw [(hsl (hsU hr).2.2.1).2, hu₁], by rw [(hsl (hsU hr).2.2.2).2, hu₂]⟩
  · intro v
    rw [hset, ← hveq]
    exact (hU₀ hq₂U).2.2 v
  · exact Eventually.mono (hV'o.mem_nhds hq₂V) fun x hx => hOd (hV' hx)
  · intro x hx ζ hζ
    rw [commutatorElement_turn]
    refine hκ x hx ζ ?_
    convert hζ using 3
    group

variable [ConnectedSpace G] {π : Type*} [Group π] {g k l : ℕ} (e : π ≃* SurfaceGroup g)
  {τ : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l) → (π →* G)}
  {M : Fin g → EuclideanSpace ℝ (Fin l) → G} {δ : ℝ}

include hB hsym hpos habel hmax in
/-- **The sewing rates span.**  In a box whose base point has every `a b a⁻¹` fixing exactly `t`,
let `μ` be a value near `0` and let a functional on the values kill the rates of the sewing twists
of all neighbouring handles on open sets dense in the slice over `μ`.  Then it is zero. -/
theorem exists_nhds_forall_functional_eq_zero (hδ : 0 < δ)
    (hsm : ∀ γ, ∀ z ∈ ball 0 δ, ContMDiffAt
      𝓘(ℝ, (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) 𝓘(ℝ, E) ∞
      (fun q => τ q γ) z)
    (hvel : ∀ z ∈ ball 0 δ, ∀ u : π → E,
      (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ z a) (u b)) →
        ∃! w, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) z w = u γ)
    (hM : ∀ z ∈ ball 0 δ, ∀ i,
      ⁅genValues e (τ z) (.inl i), genValues e (τ z) (.inr i)⁆ = M i z.2)
    (hdet : ∀ z ∈ ball 0 δ, ∀ z' ∈ ball 0 δ, z.2 = z'.2 → ∀ i, z.1 i = z'.1 i →
      genValues e (τ z) (.inl i) = genValues e (τ z') (.inl i) ∧
        genValues e (τ z) (.inr i) = genValues e (τ z') (.inr i))
    (hker : ∀ z ∈ ball 0 δ, ∀ i, ∀ p : E × E,
      handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i)) (genValues e (τ z) (.inr i))
          p = 0 →
        ∃! w : EuclideanSpace ℝ (Fin k),
          (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z (Pi.single i w, 0),
            rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z (Pi.single i w, 0)) = p)
    (ht : ∀ i v, chartAd 𝓘(ℝ, E) (genValues e (τ 0) (.inl i) * genValues e (τ 0) (.inr i) *
      (genValues e (τ 0) (.inl i))⁻¹) v = v ↔ v ∈ t) :
    ∀ᶠ μ in 𝓝 (0 : EuclideanSpace ℝ (Fin l)), ∀ f : EuclideanSpace ℝ (Fin l) →ₗ[ℝ] ℝ,
      (∀ i j : Fin g, (j : ℕ) = i + 1 → ∃ O : Set (Fin g → EuclideanSpace ℝ (Fin k)),
        IsOpen O ∧ ball 0 δ ⊆ closure O ∧
        ∀ w ∈ O, (w, μ) ∈ ball 0 δ → ∀ ζ,
          chartAd 𝓘(ℝ, E) (genValues e (τ (w, μ)) (.inl i) * genValues e (τ (w, μ)) (.inr i) *
            (genValues e (τ (w, μ)) (.inl i))⁻¹ * (genValues e (τ (w, μ)) (.inl j) *
              genValues e (τ (w, μ)) (.inr j) * (genValues e (τ (w, μ)) (.inl j))⁻¹)) ζ = ζ →
          ∃ ξ, f ξ = 0 ∧
            rightLogDeriv 𝓘(ℝ, E) (M i) μ ξ = chartAd 𝓘(ℝ, E) (M i μ)
              (ζ - chartAd 𝓘(ℝ, E) (genValues e (τ (w, μ)) (.inl i) *
                (genValues e (τ (w, μ)) (.inr i))⁻¹ * (genValues e (τ (w, μ)) (.inl i))⁻¹) ζ) ∧
            rightLogDeriv 𝓘(ℝ, E) (M j) μ ξ = -(ζ - chartAd 𝓘(ℝ, E)
              (genValues e (τ (w, μ)) (.inl i) * (genValues e (τ (w, μ)) (.inr i))⁻¹ *
                (genValues e (τ (w, μ)) (.inl i))⁻¹) ζ) ∧
            ∀ m, m ≠ i → m ≠ j → rightLogDeriv 𝓘(ℝ, E) (M m) μ ξ = 0) →
      f = 0 := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let hand : Fin g → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) →L[ℝ]
      ((Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) := fun i =>
    ((ContinuousLinearMap.single ℝ (fun _ : Fin g => EuclideanSpace ℝ (Fin k)) i).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  have hhand : ∀ i z, hand i z = (Pi.single i z.1, z.2) := fun i z => rfl
  have hsingle : ∀ i (q : EuclideanSpace ℝ (Fin k)), ‖q‖ < δ →
      ‖(Pi.single i q : Fin g → EuclideanSpace ℝ (Fin k))‖ < δ := fun i q hq => by
    rw [pi_norm_lt_iff hδ]
    intro l
    rcases eq_or_ne l i with rfl | h
    · rwa [Pi.single_eq_same]
    · rwa [Pi.single_eq_of_ne h, norm_zero]
  have hball : ∀ i, ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) δ,
      hand i z ∈ ball 0 δ := fun i z hz => by
    rw [hhand]
    simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz ⊢
    exact ⟨hsingle i _ hz.1, hz.2⟩
  -- one pair
  have hpair : ∀ i j : Fin g, i ≠ j → ∀ᶠ μ in 𝓝 (0 : EuclideanSpace ℝ (Fin l)),
      ∀ O : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)), IsOpen O →
        ball 0 δ ⊆ closure O → ∀ κ : E, (∀ x ∈ O, ∀ ζ,
          chartAd 𝓘(ℝ, E) (genValues e (τ (hand i (x.1, μ))) (.inl i) *
            genValues e (τ (hand i (x.1, μ))) (.inr i) *
              (genValues e (τ (hand i (x.1, μ))) (.inl i))⁻¹ *
            (genValues e (τ (hand j (x.2, μ))) (.inl j) *
              genValues e (τ (hand j (x.2, μ))) (.inr j) *
              (genValues e (τ (hand j (x.2, μ))) (.inl j))⁻¹)) ζ = ζ →
          Bc κ (chartAd 𝓘(ℝ, E) ⁅genValues e (τ (hand i (x.1, μ))) (.inl i),
              genValues e (τ (hand i (x.1, μ))) (.inr i)⁆
            (ζ - chartAd 𝓘(ℝ, E) (genValues e (τ (hand i (x.1, μ))) (.inl i) *
              (genValues e (τ (hand i (x.1, μ))) (.inr i))⁻¹ *
              (genValues e (τ (hand i (x.1, μ))) (.inl i))⁻¹) ζ)) = 0) →
        κ ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G := by
    intro i j hij
    have hev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)),
        z ∈ ball 0 δ := ball_mem_nhds 0 hδ
    have hs : ∀ m z, z ∈ ball 0 δ → ∀ s, ContMDiffAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) 𝓘(ℝ, E) ∞
        (fun q => genValues e (τ (hand m q)) s) z := fun m z hz s =>
      (hsm _ _ (hball m z hz)).comp z (hand m).contDiff.contDiffAt.contMDiffAt
    have hfull : ∀ m z, z ∈ ball 0 δ → ∀ α ε : E,
        handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ (hand m z)) (.inl m))
          (genValues e (τ (hand m z)) (.inr m)) (α, ε) = 0 →
        ∃ u : EuclideanSpace ℝ (Fin k),
          rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ (hand m q)) (.inl m)) z (u, 0) = α ∧
          rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ (hand m q)) (.inr m)) z (u, 0) = ε := by
      intro m z hz α ε h
      obtain ⟨u, hu, -⟩ := hker _ (hball m z hz) m (α, ε) h
      refine ⟨u, ?_, ?_⟩ <;>
        rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := fun q => genValues e (τ q) _) (hsm _ _ (hball m z hz))
          (hand m).differentiableAt, (hand m).fderiv, ContinuousLinearMap.comp_apply, hhand]
      exacts [congrArg Prod.fst hu, congrArg Prod.snd hu]
    refine exists_nhds_forall_pairRates_mem_center Bc hB hsym hpos habel hmax
      (a := fun z => genValues e (τ (hand i z)) (.inl i))
      (b := fun z => genValues e (τ (hand i z)) (.inr i))
      (c := fun z => genValues e (τ (hand j z)) (.inl j))
      (d := fun z => genValues e (τ (hand j z)) (.inr j))
      (hev.mono fun z hz => ⟨hs i z hz _, hs i z hz _, hs j z hz _, hs j z hz _⟩)
      (hev.mono fun z hz => ?_) (hev.mono fun z hz => hfull i z hz)
      (hev.mono fun z hz => hfull j z hz) (by simpa only [map_zero] using ht i)
      (by simpa only [map_zero] using ht j) (ball_mem_nhds 0 hδ)
    rw [hM _ (hball i z hz), hM _ (hball i (0, z.2) ?_)]
    · rfl
    · simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz ⊢
      exact ⟨by simpa using hδ, hz.2⟩
  have hall : ∀ᶠ μ in 𝓝 (0 : EuclideanSpace ℝ (Fin l)), ∀ i j : Fin g, i ≠ j → _ :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 (hpair i j)
  filter_upwards [hall, ball_mem_nhds 0 hδ] with μ hμ hμδ f hf
  have hz₀ : ((0 : Fin g → EuclideanSpace ℝ (Fin k)), μ) ∈ ball 0 δ := by
    simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hμδ ⊢
    exact ⟨by simpa using hδ, hμδ⟩
  set z₀ : ((Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) := (0, μ) 
  -- the values of the commutators near `μ`
  have hMev : ∀ i, (fun z => ⁅genValues e (τ z) (.inl i), genValues e (τ z) (.inr i)⁆)
      =ᶠ[𝓝 z₀] fun z => M i z.2 :=
    fun i => eventually_of_mem (isOpen_ball.mem_nhds hz₀) fun z hz => hM z hz i
  have hM0ev : ∀ i, M i =ᶠ[𝓝 μ] fun m => ⁅genValues e (τ (0, m)) (.inl i),
      genValues e (τ (0, m)) (.inr i)⁆ := fun i =>
    ((continuous_const.prodMk continuous_id).continuousAt.eventually (hMev i)).mono
      fun m hm => hm.symm
  have hin : ContDiffAt ℝ ∞ (fun m => ((0 : Fin g → EuclideanSpace ℝ (Fin k)), m)) μ :=
    contDiffAt_const.prodMk contDiffAt_id
  have hgs : ∀ s, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) 𝓘(ℝ, E) ∞
      (fun m => genValues e (τ (0, m)) s) μ := fun s =>
    (hsm _ _ hz₀).comp μ hin.contMDiffAt
  have hMs : ∀ i, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) 𝓘(ℝ, E) ∞ (M i) μ := fun i => by
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (hM0ev i)
    simp only [commutatorElement_def]
    exact (((hgs _).mul (hgs _)).mul (hgs _).inv).mul (hgs _).inv
  have hdM : ∀ i (v : ((Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l))),
      rightLogDeriv 𝓘(ℝ, E) (M i) μ v.2 =
      handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z₀) (.inl i)) (genValues e (τ z₀) (.inr i))
        (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z₀ v,
          rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z₀ v) := fun i v => by
    refine Eq.trans ?_ (rightLogDeriv_commutator (a := fun q => genValues e (τ q) (.inl i))
      (b := fun q => genValues e (τ q) (.inr i)) (hsm _ _ hz₀) (hsm _ _ hz₀) v)
    rw [rightLogDeriv_congr _ (hMev i),
      rightLogDeriv_comp 𝓘(ℝ, E) (y := M i) (f := Prod.snd) (hMs i) differentiableAt_snd,
      fderiv_snd]
    rfl
  have hcen : ∀ i ξ, ∀ c ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G,
      Bc c (rightLogDeriv 𝓘(ℝ, E) (M i) μ ξ) = 0 := fun i ξ c hc => by
    rw [hdM i (0, ξ)]
    exact range_handleMap_le_orthogonal_center Bc hB hsym hpos ⟨_, rfl⟩ c hc
  -- the derivative of the commutators is injective
  let T : EuclideanSpace ℝ (Fin l) →ₗ[ℝ] Fin g → E :=
    LinearMap.pi fun i => (rightLogDeriv 𝓘(ℝ, E) (M i) μ).toLinearMap
  have hT : Injective T := by
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
    choose w hw using fun i => (hker z₀ hz₀ i
      (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z₀ (0, ξ),
        rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z₀ (0, ξ))
      (by rw [← hdM i (0, ξ)]; exact congrFun hξ i)).exists
    -- a handle does not move with the coordinate of another
    have hoff : ∀ i s, (s = .inl i ∨ s = .inr i) → ∀ m, m ≠ i → ∀ u,
        rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) s) z₀
          (Pi.single m u, 0) = 0 := by
      intro i s hs m hm u
      let line : ℝ →L[ℝ] ((Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) :=
        (1 : ℝ →L[ℝ] ℝ).smulRight (Pi.single m u, 0)
      have hline : HasFDerivAt (fun r : ℝ => z₀ + line r) line 0 := line.hasFDerivAt.const_add z₀
      have hc := DFunLike.congr_fun (rightLogDeriv_comp 𝓘(ℝ, E)
        (y := fun q => genValues e (τ q) s) (f := fun r : ℝ => z₀ + line r)
        (by rw [map_zero, add_zero]; exact hsm _ _ hz₀) hline.differentiableAt) 1
      rw [rightLogDeriv_congr _ (y := fun _ : ℝ => genValues e (τ z₀) s) (by
        filter_upwards [hline.continuousAt.eventually
          (show ∀ᶠ y in 𝓝 (z₀ + line 0), y ∈ ball 0 δ by
            simpa using isOpen_ball.eventually_mem hz₀)] with r hr
        obtain ⟨h1, h2⟩ := hdet _ hr _ hz₀ (by simp [line, z₀]) i
          (by simp [line, z₀, Pi.single_eq_of_ne (Ne.symm hm)])
        rcases hs with rfl | rfl
        exacts [h1, h2]), rightLogDeriv_const, hline.fderiv] at hc
      simpa [line] using hc.symm
    have hsum : ∀ i s, (s = .inl i ∨ s = .inr i) →
        rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) s) z₀ (w, 0) =
          rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) s) z₀
            (Pi.single i (w i), 0) := by
      intro i s hs
      rw [show ((w, 0) : ((Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l))) =
          ∑ m, (Pi.single m (w m), 0) by
        ext1 <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single w], map_sum,
        Finset.sum_eq_single i (fun m _ hm => hoff i s hs m hm _) (by simp)]
    set v : ((Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) :=
      (w, 0) - (0, ξ)
    have hv : ∀ s, rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) s) z₀ v = 0 := by
      intro s
      rw [map_sub, sub_eq_zero]
      rcases s with i | i
      · exact (hsum i _ (.inl rfl)).trans (congrArg Prod.fst (hw i))
      · exact (hsum i _ (.inr rfl)).trans (congrArg Prod.snd (hw i))
    have hv0 : v = 0 := by
      refine (hvel z₀ hz₀ (fun _ => 0) fun a b => by simp).unique (fun γ => ?_) fun γ => by simp
      have hc : ∀ a b : SurfaceGroup g,
          rightLogDeriv 𝓘(ℝ, E) (fun q => τ q (e.symm (a * b))) z₀ v =
            rightLogDeriv 𝓘(ℝ, E) (fun q => τ q (e.symm a)) z₀ v +
              adjointSurfaceRep (τ z₀) e a
                (rightLogDeriv 𝓘(ℝ, E) (fun q => τ q (e.symm b)) z₀ v) := fun a b => by
        rw [show (fun q => τ q (e.symm (a * b))) = fun q => τ q (e.symm a * e.symm b) by
          rw [map_mul]]
        exact DFunLike.congr_fun
          (rightLogDeriv_map_mul 𝓘(ℝ, E) (fun γ => hsm γ z₀ hz₀) _ _) v
      simpa using congrFun (surfaceCocycle_ext (ρ := adjointSurfaceRep (τ z₀) e (E := E))
        (u := fun x => rightLogDeriv 𝓘(ℝ, E) (fun q => τ q (e.symm x)) z₀ v) (v := fun _ => 0) hc
        (fun a b => by simp) fun i => ⟨hv (.inl i), hv (.inr i)⟩) (e γ)
    simpa [v] using congrArg Prod.snd hv0
  -- so the functional is a tuple of covectors
  obtain ⟨r, hr⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hT)
  have hrep : Surjective (Bc.toLinearMap₁₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1
      ((injective_iff_map_eq_zero _).2 fun x hx => by_contra fun hne =>
        (hpos x hne).ne' (DFunLike.congr_fun hx x))
  choose lam hlam using fun i => hrep (f ∘ₗ r ∘ₗ LinearMap.single ℝ (fun _ : Fin g => E) i)
  have hfs : ∀ ξ, f ξ = ∑ i, Bc (lam i) (rightLogDeriv 𝓘(ℝ, E) (M i) μ ξ) := fun ξ => by
    have h1 : f ξ = f (r (T ξ)) := congrArg f (LinearMap.congr_fun hr ξ).symm
    conv_lhs => rw [h1, ← Finset.univ_sum_single (T ξ)]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (LinearMap.congr_fun (hlam i) _).symm
  have hnext : ∀ i j : Fin g, (j : ℕ) = i + 1 →
      lam i - chartAd 𝓘(ℝ, E) (M i μ) (lam j) ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G := by
    intro i j hij
    have hne : i ≠ j := fun h => by rw [h] at hij; omega
    obtain ⟨O, hO, hOd, hOk⟩ := hf i j hij
    let proj : (Fin g → EuclideanSpace ℝ (Fin k)) →L[ℝ]
        EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) :=
      (ContinuousLinearMap.proj i).prod (ContinuousLinearMap.proj j)
    refine hμ i j hne (proj '' (O ∩ ball 0 δ))
      (proj.isOpenMap (fun x => ⟨Pi.single i x.1 + Pi.single j x.2, by
        simp [proj, hne, hne.symm]⟩) _ (hO.inter isOpen_ball)) (fun x hx => ?_) _ ?_
    · have hw : Pi.single i x.1 + Pi.single j x.2 ∈
          ball (0 : Fin g → EuclideanSpace ℝ (Fin k)) δ := by
        simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hx ⊢
        rw [pi_norm_lt_iff hδ]
        intro m
        rcases eq_or_ne m i with rfl | hmi
        · simpa [hne] using hx.1
        rcases eq_or_ne m j with rfl | hmj
        · simpa [hne.symm] using hx.2
        · simpa [hmi, hmj] using hδ
      exact image_closure_subset_closure_image proj.continuous
        ⟨_, closure_mono (inter_comm _ _).subset (isOpen_ball.inter_closure ⟨hw, hOd hw⟩),
          by simp [proj, hne, hne.symm]⟩
    rintro _ ⟨w, ⟨hwO, hwb⟩, rfl⟩ ζ hζ
    have hwμ : (w, μ) ∈
        ball (0 : ((Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l))) δ := by
      simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hwb hμδ ⊢
      exact ⟨hwb, hμδ⟩
    have hat : ∀ m, genValues e (τ (hand m (w m, μ))) (.inl m) = genValues e (τ (w, μ)) (.inl m) ∧
        genValues e (τ (hand m (w m, μ))) (.inr m) = genValues e (τ (w, μ)) (.inr m) := fun m =>
      hdet _ (hball m _ (by
        simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hwμ ⊢
        exact ⟨(norm_le_pi_norm w m).trans_lt hwμ.1, hwμ.2⟩)) _ hwμ rfl m (by simp [hhand])
    simp only [proj, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
      (hat i).1, (hat i).2, (hat j).1, (hat j).2] at hζ ⊢
    obtain ⟨ξ, hξ, h₁, h₂, h₃⟩ := hOk w hwO hwμ ζ hζ
    rw [hfs, Finset.sum_eq_add i j hne (fun m _ hm => by rw [h₃ m hm.1 hm.2, map_zero])
      (by simp) (by simp), h₁, h₂, map_neg] at hξ
    rw [hM _ hwμ, map_sub Bc, sub_apply, hB]
    linarith
  -- transported to the start, all covectors agree modulo the centre
  let pre : ℕ → EuclideanSpace ℝ (Fin l) → G := fun n m => commutatorPrefix
    (fun i => genValues e (τ (0, m)) (.inl i))
    (fun i => genValues e (τ (0, m)) (.inr i)) n
  have hpre : ∀ n, n ≤ g → ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) 𝓘(ℝ, E) ∞ (pre n) μ := by
    intro n hn
    induction n with
    | zero => simpa [pre] using contMDiffAt_const
    | succ n ih =>
      refine ((ih (by omega)).mul (hMs ⟨n, by omega⟩)).congr_of_eventuallyEq ?_
      filter_upwards [hM0ev ⟨n, by omega⟩] with m hm
      show pre (n + 1) m = pre n m * M ⟨n, _⟩ m
      rw [hm]
      exact commutatorPrefix_succ _ _ ⟨n, by omega⟩
  have hpre' : ∀ i : Fin g, pre (i + 1) μ = pre i μ * M i μ := fun i => by
    rw [(hM0ev i).self_of_nhds]
    exact commutatorPrefix_succ _ _ i
  have hstep : ∀ (i : Fin g) ξ, rightLogDeriv 𝓘(ℝ, E) (pre (i + 1)) μ ξ =
      rightLogDeriv 𝓘(ℝ, E) (pre i) μ ξ +
        chartAd 𝓘(ℝ, E) (pre i μ) (rightLogDeriv 𝓘(ℝ, E) (M i) μ ξ) := fun i ξ => by
    rw [rightLogDeriv_congr _ (show pre (i + 1) =ᶠ[𝓝 μ] fun m => pre i m * M i m from
      (hM0ev i).mono fun m hm => by
        show _ = pre i m * M i m
        rw [hm]
        exact commutatorPrefix_succ _ _ i),
      rightLogDeriv_mul 𝓘(ℝ, E) (hpre i i.isLt.le) (hMs i)]
    rfl
  refine LinearMap.ext fun ξ => ?_
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [hfs]
  set Λ₀ := chartAd 𝓘(ℝ, E) (pre 0 μ) (lam ⟨0, hg⟩)
  have hAd : ∀ (x y : G) u, chartAd 𝓘(ℝ, E) (x * y) u =
      chartAd 𝓘(ℝ, E) x (chartAd 𝓘(ℝ, E) y u) := fun x y u => by rw [chartAd_mul]; rfl
  have hΛ : ∀ n (hn : n < g), chartAd 𝓘(ℝ, E) (pre n μ) (lam ⟨n, hn⟩) - Λ₀ ∈
      Goldman.centerSubmodule 𝓘(ℝ, E) G := by
    intro n hn
    induction n with
    | zero => simp [Λ₀]
    | succ n ih =>
      have hc := chartAd_mem_centerSubmodule 𝓘(ℝ, E) (pre n μ)
        (hnext ⟨n, by omega⟩ ⟨n + 1, hn⟩ rfl)
      rw [map_sub, ← hAd, ← hpre' ⟨n, by omega⟩] at hc
      simpa using sub_mem (ih (by omega)) hc
  have hzero : pre g =ᶠ[𝓝 μ] fun _ => (1 : G) := Eventually.of_forall fun m => by
    have h := map_commutatorPrefix ((τ (0, m)).comp e.symm.toMonoidHom)
      (surfaceA g) (surfaceB g) g
    rw [commutatorPrefix_surface, map_one] at h
    exact h.symm
  have hterm : ∀ i : Fin g, Bc (lam i) (rightLogDeriv 𝓘(ℝ, E) (M i) μ ξ) =
      Bc Λ₀ (rightLogDeriv 𝓘(ℝ, E) (pre (i + 1)) μ ξ - rightLogDeriv 𝓘(ℝ, E) (pre i) μ ξ) := by
    intro i
    rw [hstep, add_sub_cancel_left, ← hB (pre i μ) (lam i),
      ← sub_add_cancel (chartAd 𝓘(ℝ, E) (pre i μ) (lam i)) Λ₀, map_add Bc, add_apply,
      ← chartAd_apply_of_mem_centerSubmodule 𝓘(ℝ, E) (hΛ i i.isLt) (pre i μ), hB,
      hcen i ξ _ (hΛ i i.isLt), zero_add]
  rw [hfs, Finset.sum_congr rfl fun i _ => hterm i, ← map_sum,
    Fin.sum_univ_eq_sum_range (fun n => rightLogDeriv 𝓘(ℝ, E) (pre (n + 1)) μ ξ -
      rightLogDeriv 𝓘(ℝ, E) (pre n) μ ξ),
    Finset.sum_range_sub fun n => rightLogDeriv 𝓘(ℝ, E) (pre n) μ ξ,
    rightLogDeriv_congr _ hzero,
    show pre 0 = fun _ => (1 : G) from funext fun m => commutatorPrefix_zero _ _]
  simp

end Goldman.CompactErgodicity.Orbit
