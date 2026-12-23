/-
The fibres of a product of commutators over small sets of the quotient by the centre.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.AdjointDefect
import Canon.Goldman.Ergodicity.Proofs.Compact.FibreCovering
import Canon.Goldman.Ergodicity.Proofs.Compact.LocalSublevel
import Canon.Goldman.Ergodicity.Proofs.Compact.SecondVariation
import Canon.Lemmas.Goldman.Ergodicity.RelatorLaw

/-!
# Fibres over small sets modulo the centre

Let `d s u = dim - tr (Ad (s⁻¹ u))`, which is half the square of a distance of `Ad s` and `Ad u`.
Below a threshold the composite of `d s` with a product of commutators has no traps,
so every component of one of its small sublevels meets its zero set in a connected set.  As small
sublevels of two centres are nested, every component of the preimage of a small ball meets the
fibre over every point of the ball, modulo the centre, in one non-empty connected set.

## Main results

* `Goldman.CompactErgodicity.exists_nhds_isConnected_adjointDefect_lt`: no traps.
* `Goldman.CompactErgodicity.exists_isConnected_component_inter_zero`: zeros in small sublevels.
* `Goldman.CompactErgodicity.exists_isConnected_component_inter_fibre`: fibres in small balls.
-/

open Filter Function LieGroup LieGroup.ChartCalculus Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (B : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b, B a b = B b a) (hpos : ∀ a, a ≠ 0 → 0 < B a a)

section Algebra

include hB hsym hpos

omit [FiniteDimensional ℝ E] in
/-- The adjoint defect of `s⁻¹ u` is half the squared distance of the adjoint actions. -/
theorem exists_basis_adjointDefect_eq [FiniteDimensional ℝ E] :
    ∃ v : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E, ∀ s u : G,
      2 * adjointDefect E (s⁻¹ * u) = ∑ i,
        B (chartAd 𝓘(ℝ, E) u (v i) - chartAd 𝓘(ℝ, E) s (v i))
          (chartAd 𝓘(ℝ, E) u (v i) - chartAd 𝓘(ℝ, E) s (v i)) / B (v i) (v i) := by
  obtain ⟨v, hv⟩ := exists_basis_forall_trace_eq B hsym hpos
  refine ⟨v, fun s u => ?_⟩
  rw [adjointDefect, hv,
    show (Module.finrank ℝ E : ℝ) = ∑ _i : Fin (Module.finrank ℝ E), (1 : ℝ) by simp,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne := (hpos _ (v.ne_zero i)).ne'
  rw [chartAd_mul, ContinuousLinearMap.comp_apply]
  nth_rw 1 [← hB s]
  rw [chartAd_apply_inv]
  simp only [map_sub, sub_apply, hB, hsym (chartAd 𝓘(ℝ, E) s (v i)) (chartAd 𝓘(ℝ, E) u (v i))]
  field_simp
  ring

/-- The adjoint defect is symmetric and satisfies the triangle inequality of a squared distance. -/
theorem adjointDefect_triangle (r s u : G) :
    adjointDefect E (s⁻¹ * u) ≤ 2 * adjointDefect E (r⁻¹ * s) + 2 * adjointDefect E (r⁻¹ * u) := by
  obtain ⟨v, hv⟩ := exists_basis_adjointDefect_eq B hB hsym hpos
  have key : 2 * adjointDefect E (s⁻¹ * u) ≤
      2 * (2 * adjointDefect E (r⁻¹ * s)) + 2 * (2 * adjointDefect E (r⁻¹ * u)) := by
    rw [hv, hv, hv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (hpos _ (v.ne_zero i)).le
    set p := chartAd 𝓘(ℝ, E) s (v i) - chartAd 𝓘(ℝ, E) r (v i)
    set q := chartAd 𝓘(ℝ, E) u (v i) - chartAd 𝓘(ℝ, E) r (v i)
    rw [show chartAd 𝓘(ℝ, E) u (v i) - chartAd 𝓘(ℝ, E) s (v i) = q - p by simp [p, q]]
    have h0 : 0 ≤ B (p + q) (p + q) := by
      rcases eq_or_ne (p + q) 0 with h | h
      · simp [h]
      · exact (hpos _ h).le
    simp only [map_add, map_sub, add_apply, sub_apply, hsym q p] at h0 ⊢
    linarith
  linarith

/-- The adjoint defect is symmetric. -/
theorem adjointDefect_inv_mul_comm (s u : G) :
    adjointDefect E (s⁻¹ * u) = adjointDefect E (u⁻¹ * s) := by
  obtain ⟨v, hv⟩ := exists_basis_adjointDefect_eq B hB hsym hpos
  have key : 2 * adjointDefect E (s⁻¹ * u) = 2 * adjointDefect E (u⁻¹ * s) := by
    rw [hv, hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show chartAd 𝓘(ℝ, E) u (v i) - chartAd 𝓘(ℝ, E) s (v i) =
      -(chartAd 𝓘(ℝ, E) s (v i) - chartAd 𝓘(ℝ, E) u (v i)) by abel]
    simp only [map_neg, neg_apply, neg_neg]
  linarith

omit hsym in
/-- A functional that kills the centre and the brackets is zero. -/
theorem eq_zero_of_apply_structureForm_eq_zero (ν : E →L[ℝ] ℝ)
    (hz : ∀ z ∈ centerSubmodule 𝓘(ℝ, E) G, ν z = 0)
    (hbr : ∀ a b, ν (structureForm 𝓘(ℝ, E) G a b) = 0) : ν = 0 := by
  let Ψ₀ : E →ₗ[ℝ] E →L[ℝ] ℝ := B.toLinearMap
  have hinj : Injective Ψ₀ := by
    refine (injective_iff_map_eq_zero _).2 fun X hX => by_contra fun hne => ?_
    exact (hpos X hne).ne' (DFunLike.congr_fun hX X)
  obtain ⟨n, hn⟩ := (Ψ₀.linearEquivOfInjective hinj (by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq, Module.finrank_linearMap,
      Module.finrank_self, mul_one])).surjective ν
  have hn' : ∀ X, ν X = B n X := fun X => (DFunLike.congr_fun hn X).symm
  have hcent : n ∈ centerSubmodule 𝓘(ℝ, E) G := by
    rw [mem_centerSubmodule]
    intro a
    by_contra hne
    refine (hpos _ hne).ne' ?_
    have h := structureForm_invariant 𝓘(ℝ, E) B hB a n (structureForm 𝓘(ℝ, E) G a n)
    rw [← hn', hbr, add_zero] at h
    exact h
  refine ContinuousLinearMap.ext fun X => ?_
  rw [hn', show n = 0 from by_contra fun hne => (hpos n hne).ne' ((hn' n).symm.trans (hz n hcent))]
  simp

end Algebra

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The translated chart of a power of the group is open at its base point. -/
theorem exists_translatedChart {ι : Type*} [Fintype ι] [IsTopologicalGroup G] (x₀ : ι → G) :
    let T : Set (ι → E) := {ξ | ∀ i, ξ i ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).target}
    let ψ : (ι → E) → ι → G := fun ξ i => x₀ i * param 𝓘(ℝ, E) G (ξ i)
    let ξ₀ : ι → E := fun _ => origin 𝓘(ℝ, E) G
    T ∈ 𝓝 ξ₀ ∧ ContinuousOn ψ T ∧ ψ ξ₀ = x₀ ∧ ∀ W ∈ 𝓝 ξ₀, ψ '' W ∈ 𝓝 x₀ := by
  intro T ψ ξ₀
  have hT : ∀ᶠ ξ : ι → E in 𝓝 ξ₀, ∀ i, ξ i ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).target := by
    refine eventually_all.2 fun i => ?_
    exact ((continuous_apply i).tendsto ξ₀).eventually
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)).mem_nhds (mem_extChartAt_target 1))
  have hψ : ∀ i, ContinuousOn (fun ξ : ι → E => x₀ i * param 𝓘(ℝ, E) G (ξ i)) T := fun i =>
    (continuous_const_mul (x₀ i)).comp_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (1 : G)).comp
        (continuous_apply i).continuousOn fun ξ hξ => hξ i)
  refine ⟨hT, continuousOn_pi.2 hψ, funext fun i => by simp [ψ, ξ₀], fun W hW => ?_⟩
  have hi : ∀ i, ContinuousAt (fun x : ι → G => (x₀ i)⁻¹ * x i) x₀ := fun i =>
    ((continuous_const_mul (x₀ i)⁻¹).comp (continuous_apply i)).continuousAt
  have h1 : ∀ᶠ x : ι → G in 𝓝 x₀,
      ∀ i, (x₀ i)⁻¹ * x i ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source :=
    eventually_all.2 fun i => (inv_mul_cancel (x₀ i) ▸ (hi i).tendsto).eventually
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G))
  have h2 : Tendsto (fun (x : ι → G) i => chart 𝓘(ℝ, E) G ((x₀ i)⁻¹ * x i)) (𝓝 x₀) (𝓝 ξ₀) :=
    tendsto_pi_nhds.2 fun i => (continuousAt_extChartAt (I := 𝓘(ℝ, E)) (1 : G)).tendsto.comp
      (inv_mul_cancel (x₀ i) ▸ (hi i).tendsto)
  filter_upwards [h1, h2.eventually hW] with x hx hxW
  exact ⟨_, hxW, funext fun i => by simp [ψ, (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv (hx i)]⟩

variable [CompactSpace G] [T2Space G] [ConnectedSpace G] {g : ℕ}

include hB hpos in
/-- Where the defect from `s` has a slope, its differential does not kill all brackets. -/
theorem exists_fderiv_bracket_ne_zero [IsTopologicalGroup G] {s u₀ : G}
    (hX : ∃ X, adjointSlope E (s⁻¹ * u₀) X ≠ 0) :
    ∃ a b, fderiv ℝ (fun a => adjointDefect E (s⁻¹ * (param 𝓘(ℝ, E) G a * u₀))) (origin 𝓘(ℝ, E) G)
      (structureForm 𝓘(ℝ, E) G a b) ≠ 0 := by
  set o := origin 𝓘(ℝ, E) G
  have hp : ∀ᶠ a in 𝓝 o, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (param 𝓘(ℝ, E) G) a :=
    Eventually.mono ((isOpen_extChartAt_target (1 : G)).mem_nhds (mem_extChartAt_target 1))
      fun a ha => contMDiffAt_param _ ha
  have hd : ∀ X, fderiv ℝ (fun a => adjointDefect E (s⁻¹ * (param 𝓘(ℝ, E) G a * u₀))) o X =
      adjointSlope E (s⁻¹ * u₀) (chartAd 𝓘(ℝ, E) s⁻¹ X) := fun X => by
    rw [fderiv_adjointDefect_comp (y := fun a => s⁻¹ * (param 𝓘(ℝ, E) G a * u₀))
        (hp.mono fun a ha => contMDiffAt_const.mul (ha.mul contMDiffAt_const)),
      param_origin, one_mul,
      rightLogDeriv_mul 𝓘(ℝ, E) (x := fun _ => s⁻¹) (y := fun a => param 𝓘(ℝ, E) G a * u₀)
        contMDiffAt_const (hp.self_of_nhds.mul contMDiffAt_const),
      rightLogDeriv_mul_const 𝓘(ℝ, E) hp.self_of_nhds]
    simp [rightLogDeriv, LieGroup.ChartCalculus.logDeriv_const, o,
      show logDeriv 𝓘(ℝ, E) (param 𝓘(ℝ, E) G) (origin 𝓘(ℝ, E) G) = ContinuousLinearMap.id ℝ E
        from chartLogDeriv_origin 𝓘(ℝ, E) (G := G)]
  by_contra hcon
  push Not at hcon
  obtain ⟨X, hX⟩ := hX
  have hK0 := eq_zero_of_apply_structureForm_eq_zero B hB hpos _ (fun z hz => ?_) hcon
  · refine hX ?_
    have h := DFunLike.congr_fun hK0 (chartAd 𝓘(ℝ, E) s X)
    rw [hd] at h
    rwa [← ContinuousLinearMap.comp_apply (chartAd 𝓘(ℝ, E) s⁻¹), ← chartAd_mul,
      inv_mul_cancel, (mem_center_iff_chartAd_eq_id (E := E) 1).1 (one_mem _)] at h
  · rw [hd, chartAd_apply_of_mem_centerSubmodule 𝓘(ℝ, E) hz, adjointSlope,
      show structureForm 𝓘(ℝ, E) G z = 0 from ContinuousLinearMap.ext fun a => by
        rw [structureForm_swap, (mem_centerSubmodule 𝓘(ℝ, E)).1 hz]
        simp]
    simp

include hB hsym hpos in
/-- **No traps**: where the defect of the product of commutators from `s` is positive
and small, small neighbourhoods meet its strict sublevel in connected sets. -/
theorem exists_nhds_isConnected_adjointDefect_lt (hg : 1 ≤ g) :
    ∃ c > 0, ∀ (s : G) (x₀ : Fin g ⊕ Fin g → G),
      0 < adjointDefect E (s⁻¹ * FreeGroup.lift x₀ (freeRelator g)) →
      adjointDefect E (s⁻¹ * FreeGroup.lift x₀ (freeRelator g)) < c →
      ∀ O ∈ 𝓝 x₀, ∃ W ∈ 𝓝 x₀, W ⊆ O ∧
        IsConnected (W ∩ {x | adjointDefect E (s⁻¹ * FreeGroup.lift x (freeRelator g)) <
          adjointDefect E (s⁻¹ * FreeGroup.lift x₀ (freeRelator g))}) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨c, hc, hslope⟩ := exists_adjointSlope_ne_zero B hB hsym hpos
  refine ⟨c, hc, fun s x₀ h0 hlt O hO => ?_⟩
  set u₀ := FreeGroup.lift x₀ (freeRelator g)
  set ξ₀ := basePoint 𝓘(ℝ, E) g G
  set K : E → ℝ := fun a => adjointDefect E (s⁻¹ * (param 𝓘(ℝ, E) G a * u₀))
  have hK : ContDiffAt ℝ 2 K (origin 𝓘(ℝ, E) G) :=
    (contDiffAt_adjointDefect_comp (contMDiffAt_const.mul ((contMDiffAt_param _
      (mem_extChartAt_target (1 : G))).mul contMDiffAt_const))).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨hT, hψ, hψ0, hopen⟩ := exists_translatedChart (E := E) x₀
  set ψ : (Fin g ⊕ Fin g → E) → Fin g ⊕ Fin g → G := fun ξ i => x₀ i * param 𝓘(ℝ, E) G (ξ i)
  set k : (Fin g ⊕ Fin g → E) → ℝ := fun ξ =>
    adjointDefect E (s⁻¹ * FreeGroup.lift (ψ ξ) (freeRelator g))
  have hF := (eventually_contMDiffAt_translatedFamily 𝓘(ℝ, E) x₀).self_of_nhds.2 (freeRelator g)
  have hk2 : ContDiffAt ℝ 2 k ξ₀ :=
    (contDiffAt_adjointDefect_comp (contMDiffAt_const.mul hF)).of_le (WithTop.coe_le_coe.2 le_top)
  have hne := exists_fderiv_bracket_ne_zero B hB hpos (hslope _ h0 hlt)
  have hneg : fderiv ℝ k ξ₀ = 0 → ∃ Q : Submodule ℝ (Fin g ⊕ Fin g → E),
      1 < Module.finrank ℝ Q ∧ ∀ q ∈ Q, q ≠ 0 → fderiv ℝ (fderiv ℝ k) ξ₀ q q < 0 :=
    exists_negative_submodule_comp B hsym hpos hB hg x₀
      (F := fun u => adjointDefect E (s⁻¹ * u)) hK hne
  have h := exists_nhds_isConnected_lt_comp
    (h := fun x => adjointDefect E (s⁻¹ * FreeGroup.lift x (freeRelator g))) (ψ := ψ) (a := ξ₀)
    hT hψ (fun W hW => hψ0 ▸ hopen W hW) (k := k) (fun ξ _ => rfl)
    (fun O' hO' => exists_nhds_isConnected_lt_of_regular_or_neg hk2 hneg hO') (O := O)
    (hψ0 ▸ hO)
  rw [show ψ ξ₀ = x₀ from hψ0] at h
  exact h

include hB hsym hpos in
/-- **Zeros in small sublevels**: each component of a small sublevel of the defect from `t` meets
the zero set in a connected set. -/
theorem exists_isConnected_component_inter_zero (hg : 1 ≤ g) :
    ∃ c > 0, ∀ (t : G) (r : ℝ), r ≤ c → ∀ x : Fin g ⊕ Fin g → G,
      adjointDefect E (t⁻¹ * FreeGroup.lift x (freeRelator g)) < r →
      IsConnected (connectedComponentIn
          {z | adjointDefect E (t⁻¹ * FreeGroup.lift z (freeRelator g)) < r} x ∩
        {z | adjointDefect E (t⁻¹ * FreeGroup.lift z (freeRelator g)) = 0}) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
  obtain ⟨c, hc, hloc⟩ := exists_nhds_isConnected_adjointDefect_lt B hB hsym hpos (g := g) hg
  have hcont : Continuous fun z : Fin g ⊕ Fin g → G => FreeGroup.lift z (freeRelator g) := by
    simp only [lift_freeRelator_eq_commutatorMap]
    exact (WittenVolume.continuous_commutatorMap g).comp (by fun_prop)
  have hδ : ∀ t, Continuous fun z : Fin g ⊕ Fin g → G =>
      adjointDefect E (t⁻¹ * FreeGroup.lift z (freeRelator g)) :=
    fun t => continuous_adjointDefect.comp ((continuous_const_mul t⁻¹).comp hcont)
  have hnn := adjointDefect_nonneg B hB hsym hpos
  refine ⟨c, hc, fun t r hr x hx => ?_⟩
  set δ := fun z : Fin g ⊕ Fin g → G => adjointDefect E (t⁻¹ * FreeGroup.lift z (freeRelator g))
  have hmono : ∀ {a b : ℝ}, a < r → b < r → (a / (r - a) < b / (r - b) ↔ a < b) :=
    fun ha hb => by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      constructor <;> intro h <;>
        nlinarith [(hnn (t⁻¹ * FreeGroup.lift x (freeRelator g))).trans_lt hx]
  have h := isConnected_connectedComponentIn_inter_preimage (f := δ) (y := (0 : ℝ))
    (h := fun z => δ z / (r - δ z)) (isOpen_lt (hδ t) continuous_const) hx
    ((hδ t).continuousOn.div (continuous_const.sub (hδ t)).continuousOn
      fun z (hz : δ z < r) => by linarith)
    (fun z (hz : δ z < r) => div_nonneg (hnn _) (by linarith))
    (fun z (hz : δ z < r) => by simp [div_eq_zero_iff, (sub_pos.2 hz).ne'])
    (fun C => ?_) (fun z (hz : δ z < r) hpos' W hW => ?_)
  · exact h
  · rcases lt_or_ge C 0 with hC | hC
    · have : {z ∈ {z | δ z < r} | δ z / (r - δ z) ≤ C} = ∅ :=
        eq_empty_of_forall_notMem fun z hz =>
          hC.not_ge ((div_nonneg (hnn _) (sub_pos.2 hz.1).le).trans hz.2)
      rw [this]
      exact isCompact_empty
    · have hr0 : 0 < r := (hnn _).trans_lt hx
      have : {z ∈ {z | δ z < r} | δ z / (r - δ z) ≤ C} = {z | δ z ≤ r * C / (1 + C)} := by
        ext z
        simp only [mem_ofPred_eq, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + C)]
        constructor
        · rintro ⟨hz, hz'⟩
          rw [div_le_iff₀ (sub_pos.2 hz)] at hz'
          linarith
        · intro hz
          have hz' : δ z < r := by nlinarith
          exact ⟨hz', by rw [div_le_iff₀ (sub_pos.2 hz')]; linarith⟩
      rw [this]
      exact (isClosed_le (hδ t) continuous_const).isCompact
  · have hz0 : 0 < δ z := (hnn _).lt_of_ne fun h0 => hpos'.ne' (by simp [← h0, δ])
    obtain ⟨W', hW', hW'O, hW'c⟩ := hloc t z hz0 (hz.trans_le hr) (W ∩ {z | δ z < r})
      (inter_mem hW ((isOpen_lt (hδ t) continuous_const).mem_nhds hz))
    refine ⟨W', hW', hW'O.trans inter_subset_left, ?_⟩
    convert hW'c using 1
    ext w
    exact and_congr_right fun hw => hmono (hW'O hw).2 hz

include hB hsym hpos in
/-- **Fibres in small balls**: every component of the preimage of a small ball modulo the centre
meets the fibre over each point of the ball in one connected set. -/
theorem exists_isConnected_component_inter_fibre (hg : 1 ≤ g) :
    ∃ ε > 0, ∀ (s : G) (ε' : ℝ), 0 < ε' → ε' ≤ ε → ∀ x : Fin g ⊕ Fin g → G,
      adjointDefect E (s⁻¹ * FreeGroup.lift x (freeRelator g)) < ε' →
      ∀ t : G, adjointDefect E (s⁻¹ * t) < ε' →
        IsConnected (connectedComponentIn
            {z | adjointDefect E (s⁻¹ * FreeGroup.lift z (freeRelator g)) < ε'} x ∩
          {z | adjointDefect E (t⁻¹ * FreeGroup.lift z (freeRelator g)) = 0}) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨c, hc, key⟩ := exists_isConnected_component_inter_zero B hB hsym hpos (g := g) hg
  refine ⟨c / 16, by positivity, fun s ε' hε' hε'c x hx t ht => ?_⟩
  set U := {z : Fin g ⊕ Fin g → G | adjointDefect E (s⁻¹ * FreeGroup.lift z (freeRelator g)) < ε'}
  set U' := {z : Fin g ⊕ Fin g → G |
    adjointDefect E (t⁻¹ * FreeGroup.lift z (freeRelator g)) < c / 4}
  set V := {z : Fin g ⊕ Fin g → G | adjointDefect E (s⁻¹ * FreeGroup.lift z (freeRelator g)) < c}
  have hUU' : U ⊆ U' := fun z (hz : _ < ε') => by
    have := adjointDefect_triangle B hB hsym hpos s t (FreeGroup.lift z (freeRelator g))
    show _ < c / 4
    linarith
  have hU'V : U' ⊆ V := fun z (hz : _ < c / 4) => by
    have := adjointDefect_triangle B hB hsym hpos t s (FreeGroup.lift z (freeRelator g))
    rw [adjointDefect_inv_mul_comm B hB hsym hpos t s] at this
    show _ < c
    linarith
  have hUV : U ⊆ V := fun z (hz : _ < ε') => show _ < c by linarith
  have hx' : x ∈ U' := hUU' hx
  obtain ⟨⟨z₁, hz₁, hz₁0⟩, hZ⟩ := key t (c / 4) (by linarith) x hx'
  set Z := connectedComponentIn U' x ∩
    {z | adjointDefect E (t⁻¹ * FreeGroup.lift z (freeRelator g)) = 0}
  have hZU : Z ⊆ U := fun z hz => by
    have hcz : t⁻¹ * FreeGroup.lift z (freeRelator g) ∈ Subgroup.center G :=
      (adjointDefect_eq_zero_iff B hB hsym hpos).1 hz.2
    show adjointDefect E (s⁻¹ * FreeGroup.lift z (freeRelator g)) < ε'
    rw [← mul_inv_cancel_left t (FreeGroup.lift z (freeRelator g)), ← mul_assoc, adjointDefect,
      chartAd_mul, (mem_center_iff_chartAd_eq_id (E := E) _).1 hcz, ContinuousLinearMap.comp_id]
    exact ht
  set C := connectedComponentIn U x
  set C₁ := connectedComponentIn U z₁
  have hz₁U : z₁ ∈ U := hZU ⟨hz₁, hz₁0⟩
  obtain ⟨⟨p, hpC, hp0⟩, -⟩ := key s ε' (hε'c.trans (by linarith)) x hx
  obtain ⟨⟨q, hqC, hq0⟩, -⟩ := key s ε' (hε'c.trans (by linarith)) z₁ hz₁U
  obtain ⟨-, hbig⟩ := key s c le_rfl x (hUV hx)
  have hpV : p ∈ connectedComponentIn V x := connectedComponentIn_mono x hUV hpC
  have hqV : q ∈ connectedComponentIn V x := by
    rw [connectedComponentIn_eq (connectedComponentIn_mono x hU'V hz₁)]
    exact connectedComponentIn_mono z₁ hUV hqC
  have hqp : q ∈ connectedComponentIn U p :=
    hbig.subset_connectedComponentIn ⟨hpV, hp0⟩
      (fun z hz => show adjointDefect E _ < ε' by rw [hz.2]; exact hε') ⟨hqV, hq0⟩
  have hCC₁ : C₁ = C := by
    show connectedComponentIn U z₁ = connectedComponentIn U x
    rw [connectedComponentIn_eq hqC, ← connectedComponentIn_eq hqp, ← connectedComponentIn_eq hpC]
  have hsub : Z ⊆ C :=
    hCC₁ ▸ hZ.subset_connectedComponentIn ⟨hz₁, hz₁0⟩ hZU
  have heq : C ∩ {z | adjointDefect E (t⁻¹ * FreeGroup.lift z (freeRelator g)) = 0} = Z :=
    Subset.antisymm (fun z hz => ⟨connectedComponentIn_mono x hUU' hz.1, hz.2⟩)
      fun z hz => ⟨hsub hz, hz.2⟩
  rw [heq]
  exact ⟨⟨z₁, hz₁, hz₁0⟩, hZ⟩

end Goldman.CompactErgodicity
