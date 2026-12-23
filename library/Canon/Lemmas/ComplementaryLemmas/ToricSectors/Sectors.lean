import Canon.Lemmas.ComplementaryLemmas.ToricSectors.Hidden
import Canon.Lemmas.ComplementaryLemmas.ToricSectors.System

/-!
# Charges tell the superselection sectors of the toric code apart

In the toric code a charge is hidden by a region when every ball of the scale of locality that sees
the charge meets the region. If a state carries excitations in regions, each of its charges is
hidden by exactly one of them, and the total charge that the region of an excitation hides is kept
by local operations near the region and away from it. So it belongs to the superselection sector,
and an electric charge, a magnetic charge, both together and none at all are in four different
sectors.

## Main definitions

* `ComplementaryLemmas.ToricSectors.sectorCharge`: the electric and the magnetic charge of a sector.
* `ComplementaryLemmas.ToricSectors.chargeAt`: the excitation with given charges at a site.

## Main results

* `ComplementaryLemmas.ToricSectors.chargeOf_step`: local operations keep the charge of an excitation.
* `ComplementaryLemmas.ToricSectors.sectorOf_chargeAt_injective`: there are at least four sectors.
-/

noncomputable section

open ToricCode Quantum InnerProductSpace Superselection Metric

namespace ComplementaryLemmas.ToricSectors

variable {L : ℕ} [NeZero L]

/-- The charge that an operator with values `1` and `-1` sees in a state. -/
def charge (t : Bool) (v : ZMod L × ZMod L) (ψ : Register L) : ZMod 2 :=
  open scoped Classical in if check L t v ψ = ψ then 0 else 1

theorem check_pauli_apply {Ω : Register L} (hΩ : IsChargeFree Ω) (t : Bool) (v : ZMod L × ZMod L)
    (x : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2) :
    check L t v (pauli x Ω) = bitSign (pattern L t v ⬝ᵥ x t) • pauli x Ω := by
  rw [← mul_apply_eq_comp, check_mul_pauli, smul_apply, mul_apply_eq_comp, hΩ.check_apply]

theorem norm_pauli_apply (x : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2) (ψ : Register L) :
    ‖pauli x ψ‖ = ‖ψ‖ := by
  rw [pauli, pauliString, mul_apply_eq_comp, norm_pauliXString_apply, norm_pauliZString_apply]

theorem charge_pauli_apply {Ω : Register L} (hΩ : IsChargeFree Ω) (t : Bool) (v : ZMod L × ZMod L)
    (x : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2) :
    charge t v (pauli x Ω) = pattern L t v ⬝ᵥ x t := by
  have h0 : pauli x Ω ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_pauli_apply, hΩ.1]; exact one_ne_zero)
  rw [charge, check_pauli_apply hΩ]
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (pattern L t v ⬝ᵥ x t) with h | h
  · rw [h, bitSign_zero, one_smul, if_pos rfl]
  · rw [h, bitSign_one, if_neg]
    rw [neg_smul, one_smul, neg_eq_iff_add_eq_zero, ← two_smul ℂ, smul_eq_zero]
    simp [h0]

/-! ### Charges and regions -/

/-- The region `D` hides a place: it meets every ball of `k` steps that contains the pattern. -/
def Hides (k : ℕ) (D : Set (Site L)) (t : Bool) (v : ZMod L × ZMod L) : Prop :=
  v ∈ hidden k (Site.mk ⁻¹' D) t

variable {k : ℕ} {hk : 1 ≤ k} {hL : 4 * k + 4 ≤ L} {Ω : Register L} {hΩ : IsChargeFree Ω}

theorem mem_halo {D : Set (Site L)} {s : Site L} :
    s ∈ (system k hk hL Ω hΩ).halo D ↔ ∃ d ∈ Site.mk ⁻¹' D, steps s.vertex d ≤ k :=
  ⟨fun ⟨d, hd, h⟩ => ⟨d.vertex, hd, mem_closedBall_scale.mp h⟩,
    fun ⟨d, hd, h⟩ => ⟨⟨d⟩, hd, mem_closedBall_scale.mpr h⟩⟩

/-- The pattern of a hidden place lies in the halo of the region. -/
theorem Hides.mem_halo {D : Set (Site L)} {t : Bool} {v : ZMod L × ZMod L} (h : Hides k D t v)
    {e : ZMod L × ZMod L × Fin 2} (he : pattern L t v e ≠ 0) :
    siteOf e ∈ (system k hk hL Ω hΩ).halo D :=
  ToricSectors.mem_halo.mpr (h _ fun e' he' => (inBall_pattern he e' he').trans hk)

omit [NeZero L] in
theorem exists_pattern_ne_zero (hL : 2 ≤ L) (t : Bool) (v : ZMod L × ZMod L) :
    ∃ e, pattern L t v e ≠ 0 :=
  (subset_meeting hL t {v} rfl).imp fun _ h => h.1

omit [NeZero L] in
/-- The centres of two balls that contain a pattern are at most twice the radius apart. -/
theorem steps_le_of_inBall (hL : 2 ≤ L) {t : Bool} {v c c' : ZMod L × ZMod L}
    (h : InBall c k (pattern L t v)) (h' : InBall c' k (pattern L t v)) : steps c c' ≤ 2 * k := by
  obtain ⟨e, he⟩ := exists_pattern_ne_zero hL t v
  have h1 := h e he
  have h2 := h' e he
  have h3 := steps_triangle c (e.1, e.2.1) c'
  rw [steps_comm] at h1
  omega

/-- Where a state carries excitations in some regions, each of its charges is hidden by a region. -/
theorem exists_hides {ψ : Register L} {𝒟 : Finset (Set (Site L))}
    (h : (system k hk hL Ω hΩ).CarriesExcitations ψ 𝒟) {t : Bool} {v : ZMod L × ZMod L}
    (hv : charge t v ψ ≠ 0) : ∃ D ∈ 𝒟, Hides k D t v := by
  obtain ⟨⟨x, rfl⟩, hfar, hvac⟩ := h
  rw [charge_pauli_apply hΩ] at hv
  have key (c) (hc : InBall c k (pattern L t v)) :
      ∃ D ∈ 𝒟, ∃ d ∈ Site.mk ⁻¹' D, steps c d ≤ k := by
    by_contra hcon
    push Not at hcon
    have h1 := hvac ⟨c⟩ (fun D hD => Set.disjoint_left.mpr fun d hd hdD =>
      (hcon D hD d.vertex hdD).not_ge (by rw [steps_comm]; exact mem_closedBall_scale.mp hd))
      (check L t v) (check_mem fun e he => mem_closedBall_scale.mpr (hc e he))
    change ⟪pauli x Ω, check L t v (pauli x Ω)⟫_ℂ = ⟪Ω, check L t v Ω⟫_ℂ at h1
    rw [check_pauli_apply hΩ, (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hv, bitSign_one,
      hΩ.check_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      norm_pauli_apply, hΩ.1] at h1
    norm_num at h1
  have hv0 : InBall v k (pattern L t v) := fun e he => (steps_le_one_of_pattern he).trans hk
  obtain ⟨D, hD, d, hd, hdv⟩ := key v hv0
  refine ⟨D, hD, fun c hc => ?_⟩
  obtain ⟨E, hE, e, he, hec⟩ := key c hc
  by_cases hDE : E = D
  · exact ⟨e, hDE ▸ he, hec⟩
  · have h2 := hfar hE hD hDE ⟨c⟩ (mem_halo.mpr ⟨e, he, hec⟩) ⟨v⟩ (mem_halo.mpr ⟨d, hd, hdv⟩)
    have h3 := steps_le_of_inBall (by omega) hc hv0
    have h4 : ((steps c v : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast h3
    rw [dist_eq_steps] at h2
    change 2 * (k + 1 / 2 : ℝ) < _ at h2
    linarith

/-- An operator on a region keeps the charges whose patterns lie outside the region. -/
theorem charge_eq_of_apply {ψ ψ' : Register L} (hψ : ψ ∈ (system k hk hL Ω hΩ).states)
    (hψ' : ψ' ∈ (system k hk hL Ω hΩ).states) {O : Register L →L[ℂ] Register L} (h : O ψ = ψ')
    {A : Set (Site L)} (hO : O ∈ regionOperators A) {t : Bool} {v : ZMod L × ZMod L}
    (hv : ∀ e, pattern L t v e ≠ 0 → siteOf e ∉ A) : charge t v ψ' = charge t v ψ := by
  obtain ⟨x, rfl⟩ := hψ
  obtain ⟨x', rfl⟩ := hψ'
  have hc : Commute O (check L t v) :=
    commute_of_disjoint (disjoint_compl_right (a := A)) hO (check_mem hv)
  have h0 : pauli x' Ω ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_pauli_apply, hΩ.1]; exact one_ne_zero)
  have h1 := check_pauli_apply hΩ t v x'
  dsimp only at h
  rw [← h, ← mul_apply_eq_comp, ← hc.eq, mul_apply_eq_comp, check_pauli_apply hΩ, map_smul, h] at h1
  rw [charge_pauli_apply hΩ, charge_pauli_apply hΩ]
  have h2 := smul_left_injective ℂ h0 h1
  revert h2
  generalize pattern L t v ⬝ᵥ x t = a
  generalize pattern L t v ⬝ᵥ x' t = b
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) b with rfl | rfl <;>
      simp [bitSign] <;> norm_num

/-- The charges of a state add up to zero. -/
theorem sum_charge_eq_zero {ψ : Register L} (hψ : ψ ∈ (system k hk hL Ω hΩ).states) (t : Bool) :
    ∑ v, charge t v ψ = 0 := by
  obtain ⟨x, rfl⟩ := hψ
  simp only [charge_pauli_apply hΩ]
  exact sum_pattern_dotProduct t (x t)

open scoped Classical in
/-- The charge of an excitation: the sum of the charges that its region hides. -/
def chargeOf (e : Excitation (system k hk hL Ω hΩ)) (t : Bool) : ZMod 2 :=
  ∑ v with Hides k e.region t v, charge t v e.state

theorem state_mem (e : Excitation (system k hk hL Ω hΩ)) :
    e.state ∈ (system k hk hL Ω hΩ).states :=
  e.carries.choose_spec.2.1.1

open scoped Classical in
/-- In a neighbourhood of a region, the charges whose patterns meet the neighbourhood are those that
the region hides. -/
theorem sum_charge_eq {ψ : Register L} {𝒟 : Finset (Set (Site L))}
    (h : (system k hk hL Ω hΩ).CarriesExcitations ψ 𝒟) {D N : Set (Site L)}
    (hN : (system k hk hL Ω hΩ).IsNeighbourhood 𝒟 D N) (t : Bool) :
    ∑ v with ∃ e, pattern L t v e ≠ 0 ∧ siteOf e ∈ N, charge t v ψ =
      ∑ v with Hides k D t v, charge t v ψ := by
  rw [← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := Finset.univ.filter _)]
  refine Finset.sum_congr (Finset.ext fun v => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_left fun hv => ⟨fun ⟨e, he, heN⟩ => ?_, fun hD => ?_⟩
  · obtain ⟨E, hE, hEv⟩ := exists_hides h hv
    by_cases hED : E = D
    · exact hED ▸ hEv
    · exact absurd heN (Set.disjoint_left.mp (hN.2 E hE hED) (hEv.mem_halo he))
  · obtain ⟨e, he⟩ := exists_pattern_ne_zero (by omega) t v
    exact ⟨e, he, hN.1 (hD.mem_halo he)⟩

/-- Local operations keep the charge of an excitation. -/
theorem chargeOf_step {e e' : Excitation (system k hk hL Ω hΩ)} (h : e.Step e') :
    chargeOf e = chargeOf e' := by
  classical
  funext t
  obtain ⟨𝒟, 𝒟', O, N, ⟨-, h⟩, ⟨-, h'⟩, -, hO, hN, ⟨hON, hN'⟩ | ⟨hON, hD⟩⟩ := h
  · rw [chargeOf, chargeOf, ← sum_charge_eq h hN, ← sum_charge_eq h' hN']
    have key := fun ψ (hψ : ψ ∈ (system k hk hL Ω hΩ).states) =>
      Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v => ∃ e, pattern L t v e ≠ 0 ∧ siteOf e ∈ N) (fun v => charge t v ψ) |>.trans
          (sum_charge_eq_zero hψ t)
    have h1 := (key _ (state_mem e)).trans (key _ (state_mem e')).symm
    refine add_right_cancel (h1.trans (congrArg _ (Finset.sum_congr rfl fun v hv => ?_)))
    refine charge_eq_of_apply (state_mem e) (state_mem e') hO hON fun q hq hqN => ?_
    exact (Finset.mem_filter.mp hv).2 ⟨q, hq, hqN⟩
  · rw [chargeOf, chargeOf, hD]
    refine Finset.sum_congr rfl fun v hv => ?_
    refine (charge_eq_of_apply (state_mem e) (state_mem e') hO hON fun q hq hqN => ?_).symm
    exact hqN (hN.1 ((Finset.mem_filter.mp hv).2.mem_halo hq))

/-- Where the state looks like the vacuum there is no charge. -/
theorem chargeOf_eq_zero {e : Excitation (system k hk hL Ω hΩ)} (h : e.IsVacuumLike) :
    chargeOf e = 0 := by
  classical
  funext t
  obtain ⟨𝒟, h, hfar⟩ := h
  refine Finset.sum_eq_zero fun v hv => by_contra fun hne => ?_
  obtain ⟨E, hE, hEv⟩ := exists_hides h hne
  obtain ⟨q, hq⟩ := exists_pattern_ne_zero (by omega) t v
  have h1 := hfar E hE _ ((Finset.mem_filter.mp hv).2.mem_halo hq) _ (hEv.mem_halo hq)
  rw [dist_self] at h1
  linarith [(system k hk hL Ω hΩ).scale_pos]

/-- The charge of a superselection sector. -/
def sectorCharge : SuperselectionSector (system k hk hL Ω hΩ) → Bool → ZMod 2 :=
  Quotient.lift chargeOf fun _ _ h =>
    invariant_eq_of_sectorOf_eq chargeOf 0 chargeOf_step chargeOf_eq_zero (Quotient.sound h)

/-! ### Excitations with given charges -/

theorem isDefinite_pauli_apply (hΩ : IsChargeFree Ω)
    (x : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2) : IsDefinite (pauli x Ω) := by
  refine ⟨by rw [norm_pauli_apply, hΩ.1], fun t v => ?_⟩
  rw [check_pauli_apply hΩ]
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (pattern L t v ⬝ᵥ x t) with h | h
  · rw [h, bitSign_zero, one_smul]
    exact .inl rfl
  · rw [h, bitSign_one, neg_smul, one_smul]
    exact .inr rfl

omit [NeZero L] in
/-- A region hides the places whose patterns meet it. -/
theorem hides_of_mem {D : Set (Site L)} {t : Bool} {v : ZMod L × ZMod L}
    {e : ZMod L × ZMod L × Fin 2} (he : pattern L t v e ≠ 0) (hD : siteOf e ∈ D) :
    Hides k D t v :=
  fun c hc => ⟨(e.1, e.2.1), hD, by rw [steps_comm]; exact hc e he⟩

/-- A state carries excitations in regions that are far apart and hide all its charges. -/
theorem carriesExcitations_pauli {x : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2}
    {𝒟 : Finset (Set (Site L))}
    (hfar : (𝒟 : Set (Set (Site L))).Pairwise (system k hk hL Ω hΩ).FarApart)
    (h : ∀ t v, pattern L t v ⬝ᵥ x t ≠ 0 → ∃ D ∈ 𝒟, Hides k D t v) :
    (system k hk hL Ω hΩ).CarriesExcitations (pauli x Ω) 𝒟 := by
  refine ⟨⟨x, rfl⟩, hfar, fun c hc O hO => ?_⟩
  refine inner_apply_eq_of_noChargeIn (k := k) (c := c.vertex) (by omega)
    (fun e he => mem_closedBall_scale.mp (mem_edgesOver.mp he)) hO (isDefinite_pauli_apply hΩ x)
    hΩ.isDefinite (fun t v hv => ?_) (hΩ.noChargeIn _ _)
  have h0 : pattern L t v ⬝ᵥ x t = 0 := by
    by_contra hne
    obtain ⟨D, hD, hDv⟩ := h t v hne
    obtain ⟨d, hd, hdc⟩ := hDv c.vertex hv
    exact Set.disjoint_left.mp (hc D hD) (mem_closedBall_scale.mpr
      (show steps d c.vertex ≤ k by rwa [steps_comm])) hd
  rw [check_pauli_apply hΩ, h0, bitSign_zero, one_smul]

/-- Any two places are the charges of a chain. -/
theorem exists_chain_between (t : Bool) (v w : ZMod L × ZMod L) :
    ∃ b : ZMod L × ZMod L × Fin 2 → ZMod 2,
      ∀ u, pattern L t u ⬝ᵥ b = (Pi.single v 1 + Pi.single w 1 : ZMod L × ZMod L → ZMod 2) u := by
  have h (a : ZMod L) : -(L : ℤ) ≤ a.valMinAbs ∧ a.valMinAbs ≤ L := by
    have := ZMod.natAbs_valMinAbs_le a
    omega
  obtain ⟨b, -, hb⟩ := joined_box (t := t) (m := -L) (n := L) w (by omega) (by omega) (v := v)
    ⟨(v.1 - w.1).valMinAbs, (v.2 - w.2).valMinAbs, h _, h _, by simp⟩
  exact ⟨b, hb⟩

/-- Regions with more than four times the scale between them are far apart. -/
theorem farApart_of_steps {D E : Set (Site L)}
    (h : ∀ d ∈ D, ∀ e ∈ E, 4 * k + 2 ≤ steps d.vertex e.vertex) :
    (system k hk hL Ω hΩ).FarApart D E := by
  intro v hv w hw
  obtain ⟨d, hd, hdv⟩ := mem_halo.mp hv
  obtain ⟨e, he, hew⟩ := mem_halo.mp hw
  have h1 := h _ hd _ he
  have h2 := steps_triangle d v.vertex e
  have h3 := steps_triangle v.vertex w.vertex e
  rw [steps_comm] at hdv
  have h4 : 2 * k + 2 ≤ steps v.vertex w.vertex := by
    change 4 * k + 2 ≤ steps d e at h1
    omega
  have h5 : (2 * k + 2 : ℝ) ≤ steps v.vertex w.vertex := by exact_mod_cast h4
  rw [dist_eq_steps]
  change 2 * (k + 1 / 2 : ℝ) < _
  linarith

/-- A chain with charges of kind `t` at `v` and `w` alone. -/
def between (t : Bool) (v w : ZMod L × ZMod L) : ZMod L × ZMod L × Fin 2 → ZMod 2 :=
  (exists_chain_between t v w).choose

theorem pattern_between (t : Bool) (v w u : ZMod L × ZMod L) :
    pattern L t u ⬝ᵥ between t v w =
      (Pi.single v 1 + Pi.single w 1 : ZMod L × ZMod L → ZMod 2) u :=
  (exists_chain_between t v w).choose_spec u

/-- The strings that put the charges `a` at `v` and at `w`. -/
def pair (a : Bool → ZMod 2) (v w : ZMod L × ZMod L) :
    Bool → ZMod L × ZMod L × Fin 2 → ZMod 2 := fun t => a t • between t v w

theorem pattern_pair (a : Bool → ZMod 2) (t : Bool) (v w u : ZMod L × ZMod L) :
    pattern L t u ⬝ᵥ pair a v w t =
      (Pi.single v (a t) + Pi.single w (a t) : ZMod L × ZMod L → ZMod 2) u := by
  rw [pair, dotProduct_smul, pattern_between, ← Pi.smul_apply, smul_add, ← Pi.single_smul,
    ← Pi.single_smul, smul_eq_mul, mul_one]

theorem farApart_symm {D E : Set (Site L)} (h : (system k hk hL Ω hΩ).FarApart D E) :
    (system k hk hL Ω hΩ).FarApart E D :=
  fun x hx y hy => by rw [dist_comm]; exact h y hy x hx

open scoped Classical in
/-- A state carries excitations in two regions that hide its charges, one of them in a ball that is
far apart from the other. The region in the ball is localized. -/
theorem carries_pair {D R : Set (Site L)} {c : Site L} {r : ℝ} (hD : D ⊆ closedBall c r)
    (hR : (system k hk hL Ω hΩ).FarApart (closedBall c r) R)
    {x : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2}
    (h : ∀ t v, pattern L t v ⬝ᵥ x t ≠ 0 → Hides k D t v ∨ Hides k R t v) :
    D ∈ ({D, R} : Finset (Set (Site L))) ∧
      (system k hk hL Ω hΩ).CarriesExcitations (pauli x Ω) {D, R} ∧
      (system k hk hL Ω hΩ).IsLocalized {D, R} D := by
  have hDR : (system k hk hL Ω hΩ).FarApart D R := fun v hv w hw => by
    obtain ⟨d, hd, h⟩ := hv
    exact hR v ⟨d, hD hd, h⟩ w hw
  refine ⟨by simp, carriesExcitations_pauli ?_ fun t v hv => ?_, c, r, hD, fun E hE hne => ?_⟩
  · rw [Finset.coe_insert, Finset.coe_singleton]
    exact Set.pairwise_pair.mpr fun _ => ⟨hDR, farApart_symm hDR⟩
  · rcases h t v hv with h | h
    exacts [⟨D, by simp, h⟩, ⟨R, by simp, h⟩]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with rfl | rfl
    exacts [absurd rfl hne, hR]

omit [NeZero L] in
/-- A site hides the places of its own. -/
theorem hides_singleton (t : Bool) (v : ZMod L × ZMod L) (hL : 2 ≤ L) : Hides k {⟨v⟩} t v := by
  obtain ⟨e, he, hv⟩ := subset_meeting hL t {v} rfl
  exact hides_of_mem he (congrArg Site.mk hv)

/-- The charges `a` at the site `v`, with their partners at a far site `w`, as an excitation at
`v`. -/
def chargeAt (a : Bool → ZMod 2) (v w : ZMod L × ZMod L) (h : 4 * k + 2 ≤ steps v w) :
    Excitation (system k hk hL Ω hΩ) :=
  ⟨(pauli (pair a v w) Ω, {⟨v⟩}), _, by
    classical
    refine carries_pair (R := {⟨w⟩}) (c := ⟨v⟩) (r := 0) (by simp) ?_ fun t u hu => ?_
    · refine farApart_of_steps fun d hd e he => ?_
      obtain rfl : e = ⟨w⟩ := he
      have h1 : (steps d.vertex v : ℝ) ≤ 0 := hd
      have h2 : steps d.vertex v = 0 := by exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _)
      have h3 := steps_triangle v d.vertex w
      rw [steps_comm v d.vertex, h2, zero_add] at h3
      exact h.trans h3
    · rw [pattern_pair] at hu
      by_cases hv : u = v
      · subst hv
        exact .inl (hides_singleton t u (by omega))
      · by_cases hw : u = w
        · subst hw
          exact .inr (hides_singleton t u (by omega))
        · rw [Pi.add_apply, Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hw, add_zero] at hu
          exact absurd rfl hu⟩

/-- The excitation has the charge that it was given. -/
theorem chargeOf_chargeAt (a : Bool → ZMod 2) (v w : ZMod L × ZMod L)
    (h : 4 * k + 2 ≤ steps v w) :
    chargeOf (chargeAt a v w h : Excitation (system k hk hL Ω hΩ)) = a := by
  classical
  funext t
  have hw : ¬Hides k {⟨v⟩} t w := fun hw => by
    obtain ⟨d, hd, hdw⟩ := hw w fun e he => (steps_le_one_of_pattern he).trans hk
    obtain rfl : d = v := congrArg Site.vertex hd
    rw [steps_comm] at hdw
    omega
  change ∑ u with Hides k {⟨v⟩} t u, charge t u (pauli (pair a v w) Ω) = a t
  simp only [charge_pauli_apply hΩ, pattern_pair]
  rw [Finset.sum_eq_single v]
  · rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne, add_zero]
    rintro rfl
    exact hw (hides_singleton t v (by omega))
  · intro u hu huv
    rw [Pi.add_apply, Pi.single_eq_of_ne huv, zero_add, Pi.single_eq_of_ne]
    rintro rfl
    exact hw (Finset.mem_filter.mp hu).2
  · intro hv
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hides_singleton t v (by omega)⟩) hv

/-- Excitations with different charges belong to different sectors. So there are at least four
superselection sectors: that of the vacuum and those of an electric charge, a magnetic charge and
both together. -/
theorem sectorOf_chargeAt_injective (v w : ZMod L × ZMod L) (h : 4 * k + 2 ≤ steps v w) :
    Function.Injective fun a => sectorOf (chargeAt a v w h : Excitation (system k hk hL Ω hΩ)) :=
  fun a b hab => by
    rw [← chargeOf_chargeAt (hk := hk) (hL := hL) (hΩ := hΩ) a v w h,
      ← chargeOf_chargeAt (hk := hk) (hL := hL) (hΩ := hΩ) b v w h]
    exact congrArg sectorCharge hab

end ComplementaryLemmas.ToricSectors

end
