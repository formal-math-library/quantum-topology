import Canon.Lemmas.ComplementaryLemmas.ToricSectors.Hidden
import Canon.Lemmas.ComplementaryLemmas.ToricSectors.Sectors

/-!
# The toric code has exactly four superselection sectors

The region of an excitation lies in a ball that is far from the regions of the other excitations.
Chains of Pauli operators near the ball and far from it collect the charges near the ball at one
site and their partners at another one, and move them to any place, all without a change of the
sector. So the sector is given by the total electric and the total magnetic charge near the ball.

## Main results

* `ComplementaryLemmas.ToricSectors.exists_sectorOf_eq`: every excitation has the type of charges at a
  site.
* `ComplementaryLemmas.ToricSectors.bijective_sectorCharge`: a sector is the same as its two charges.
* `ComplementaryLemmas.ToricSectors.card_superselectionSector`: there are exactly four sectors.
-/

noncomputable section

open ToricCode Quantum InnerProductSpace Superselection Metric

namespace ComplementaryLemmas.ToricSectors

variable {L : ℕ} [NeZero L]

variable {k : ℕ} {hk : 1 ≤ k} {hL : 4 * k + 4 ≤ L} {Ω : Register L} {hΩ : IsChargeFree Ω}

/-- The sites so far from the ball of radius `r` around `x` that they are far apart from it. -/
def outer (k : ℕ) (x : ZMod L × ZMod L) (r : ℕ) : Set (Site L) :=
  {s | r + 4 * k + 1 < steps s.vertex x}

omit [NeZero L] in
theorem mem_closedBall_natCast {s : Site L} {x : ZMod L × ZMod L} {r : ℕ} :
    s ∈ closedBall (⟨x⟩ : Site L) r ↔ steps s.vertex x ≤ r := by
  rw [mem_closedBall, dist_eq_steps]
  exact_mod_cast Iff.rfl

theorem farApart_outer (x : ZMod L × ZMod L) (r : ℕ) :
    (system k hk hL Ω hΩ).FarApart (closedBall ⟨x⟩ r) (outer k x r) := by
  refine farApart_of_steps fun d hd e he => ?_
  have h1 := mem_closedBall_natCast.mp hd
  have h2 : r + 4 * k + 1 < steps e.vertex x := he
  have h3 := steps_triangle e.vertex d.vertex x
  rw [steps_comm e.vertex d.vertex] at h3
  omega

/-- The charges that the strings `y` make are near the ball of radius `r` around `x` or far from it.
-/
def IsSplit (k : ℕ) (x : ZMod L × ZMod L) (r : ℕ)
    (y : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2) : Prop :=
  ∀ t v, pattern L t v ⬝ᵥ y t ≠ 0 → Hides k (closedBall ⟨x⟩ r) t v ∨ Hides k (outer k x r) t v

/-- The excitation in a ball with the charges of the strings `y`. -/
def excitation (x : ZMod L × ZMod L) (r : ℕ) (y : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2)
    (h : IsSplit k x r y) : Excitation (system k hk hL Ω hΩ) :=
  ⟨(pauli y Ω, closedBall ⟨x⟩ r), _, carries_pair subset_rfl (farApart_outer x r) h⟩

theorem disjoint_halo {D E : Set (Site L)} (h : (system k hk hL Ω hΩ).FarApart D E) :
    Disjoint ((system k hk hL Ω hΩ).halo E) ((system k hk hL Ω hΩ).halo D) :=
  Set.disjoint_left.mpr fun v hE hD => by
    have := h v hD v hE
    rw [dist_self] at this
    linarith [(system k hk hL Ω hΩ).scale_pos]

open scoped Classical in
theorem isNeighbourhood_halo {D R : Set (Site L)} (h : (system k hk hL Ω hΩ).FarApart D R) :
    (system k hk hL Ω hΩ).IsNeighbourhood {D, R} D ((system k hk hL Ω hΩ).halo D) := by
  refine ⟨subset_rfl, fun E hE hne => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl
  exacts [absurd rfl hne, disjoint_halo h]

/-- An operator at a site that takes one state to another keeps the sector, near the ball and away
from it. -/
theorem sectorOf_excitation_eq {x : ZMod L × ZMod L} {r : ℕ}
    {y y' : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2} (h : IsSplit k x r y) (h' : IsSplit k x r y')
    {O : Register L →L[ℂ] Register L} {q : Site L} (hO : O ∈ regionOperators {q})
    (hy : O (pauli y Ω) = pauli y' Ω) :
    sectorOf (excitation x r y h : Excitation (system k hk hL Ω hΩ)) =
      sectorOf (excitation x r y' h') := by
  classical
  have hc {y} (h : IsSplit k x r y) := carries_pair (hk := hk) (hL := hL) (hΩ := hΩ) subset_rfl
    (farApart_outer x r) h
  have hN := isNeighbourhood_halo (farApart_outer (hk := hk) (hL := hL) (hΩ := hΩ) x r)
  refine sectorOf_eq_of_step ⟨_, _, O, _, ⟨(hc h).1, (hc h).2.1⟩, ⟨(hc h').1, (hc h').2.1⟩,
    ⟨q, regionOperators_mono ?_ hO⟩, hy, hN, ?_⟩
  · exact Set.singleton_subset_iff.mpr (mem_closedBall_self (system k hk hL Ω hΩ).scale_pos.le)
  · by_cases hq : q ∈ (system k hk hL Ω hΩ).halo (closedBall ⟨x⟩ r)
    · exact .inl ⟨regionOperators_mono (Set.singleton_subset_iff.mpr hq) hO, hN⟩
    · exact .inr ⟨regionOperators_mono (Set.singleton_subset_iff.mpr hq) hO, rfl⟩

/-- The single qubit that a pattern with one edge marks. -/
theorem pauli_single_mem (t : Bool) (e : ZMod L × ZMod L × Fin 2) :
    pauli (Pi.single t (Pi.single e 1)) ∈ regionOperators {siteOf e} := by
  rw [mem_regionOperators, pauli, supportedOn_pauliString_iff]
  intro i hi
  have hie : i ≠ e := fun h => hi (mem_edgesOver.mpr (h ▸ rfl))
  have key (s : Bool) :
      (Pi.single t (Pi.single e 1) : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2) s i = 0 := by
    by_cases h : s = t
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hie]
    · rw [Pi.single_eq_of_ne h, Pi.zero_apply]
  exact ⟨key true, key false⟩

/-- Applying two Pauli strings in turn. -/
theorem pauli_add_apply (x y : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2) (ψ : Register L) :
    pauli (x + y) ψ = bitSign (x false ⬝ᵥ y true) • pauli x (pauli y ψ) := by
  have h : pauli x * pauli y = bitSign (x false ⬝ᵥ y true) • pauli (x + y) :=
    pauliString_mul _ _ _ _
  rw [← mul_apply_eq_comp, h, smul_apply, smul_smul, bitSign_mul_self, one_smul]

/-- The charges after one more qubit is flipped. -/
theorem pattern_add_single (t s : Bool) (v : ZMod L × ZMod L)
    (y : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2) (b : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    pattern L s v ⬝ᵥ (Pi.single t b + y : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2) s =
      (if s = t then pattern L s v ⬝ᵥ b else 0) + pattern L s v ⬝ᵥ y s := by
  rw [Pi.add_apply, dotProduct_add]
  by_cases h : s = t
  · subst h
    rw [Pi.single_eq_same, if_pos rfl]
  · rw [Pi.single_eq_of_ne h, if_neg h, dotProduct_zero]

/-- Chains with ends near the ball or far from it keep charges there. -/
theorem IsSplit.add {x : ZMod L × ZMod L} {r : ℕ} {y : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2}
    (h : IsSplit k x r y) {t : Bool} {b : ZMod L × ZMod L × Fin 2 → ZMod 2}
    (hb : ∀ v, pattern L t v ⬝ᵥ b ≠ 0 →
      Hides k (closedBall ⟨x⟩ r) t v ∨ Hides k (outer k x r) t v) :
    IsSplit k x r (Pi.single t b + y) := by
  intro s v hv
  rw [pattern_add_single] at hv
  by_cases hy : pattern L s v ⬝ᵥ y s = 0
  · rw [hy, add_zero] at hv
    by_cases hs : s = t
    · subst hs
      exact hb v (by rwa [if_pos rfl] at hv)
    · exact absurd (if_neg hs) hv
  · exact h s v hy

/-- Flipping qubits whose charges are near the ball or far from it keeps the sector. -/
theorem sectorOf_excitation_add {x : ZMod L × ZMod L} {r : ℕ} {t : Bool}
    {b : ZMod L × ZMod L × Fin 2 → ZMod 2}
    (hb : ∀ e, b e ≠ 0 → ∀ v, pattern L t v e ≠ 0 →
      Hides k (closedBall ⟨x⟩ r) t v ∨ Hides k (outer k x r) t v)
    {y : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2} (h : IsSplit k x r y) :
    ∃ h' : IsSplit k x r (Pi.single t b + y),
      sectorOf (excitation x r y h : Excitation (system k hk hL Ω hΩ)) =
        sectorOf (excitation x r _ h') := by
  have key (T : Finset (ZMod L × ZMod L × Fin 2)) (hT : ∀ e ∈ T, b e ≠ 0) :
      ∃ h' : IsSplit k x r (Pi.single t (∑ e ∈ T, Pi.single e 1) + y),
        sectorOf (excitation x r y h : Excitation (system k hk hL Ω hΩ)) =
          sectorOf (excitation x r _ h') := by
    induction T using Finset.cons_induction with
    | empty =>
      rw [Finset.sum_empty, Pi.single_zero, zero_add]
      exact ⟨h, rfl⟩
    | cons e T he ih =>
      obtain ⟨h1, h2⟩ := ih fun e' he' => hT e' (Finset.mem_cons_of_mem he')
      rw [Finset.sum_cons, Pi.single_add, add_assoc]
      set y' : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2 :=
        Pi.single t (∑ e ∈ T, Pi.single e 1) + y
      set b' : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2 := Pi.single t (Pi.single e 1) with hb'
      have h3 : IsSplit k x r (b' + y') := h1.add fun v hv =>
        hb e (hT e (Finset.mem_cons_self e T)) v (by rwa [dotProduct_single_one] at hv)
      have hO : bitSign (b' false ⬝ᵥ y' true) • pauli b' ∈ regionOperators {siteOf e} :=
        SMulMemClass.smul_mem _ (pauli_single_mem t e)
      exact ⟨h3, h2.trans (sectorOf_excitation_eq h1 h3 hO (by rw [smul_apply, ← pauli_add_apply]))⟩
  have h1 := key (Finset.univ.filter fun e => b e ≠ 0) fun e he => (Finset.mem_filter.mp he).2
  have h3 : ∑ e with b e ≠ 0, Pi.single e 1 = b := by
    conv_rhs => rw [← Finset.univ_sum_single b, ← Finset.sum_filter_add_sum_filter_not _ (b · ≠ 0)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (¬b · ≠ 0)), add_zero]
    · exact Finset.sum_congr rfl fun e he => by
        rw [(by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ (Finset.mem_filter.mp he).2]
    · intro e he
      rw [not_not.mp (Finset.mem_filter.mp he).2, Pi.single_zero]
  rwa [h3] at h1

/-- The patterns of the other kind make no charges. -/
theorem pattern_dotProduct_pattern (t : Bool) (v w : ZMod L × ZMod L) :
    pattern L t v ⬝ᵥ pattern L (!t) w = 0 := by
  cases t
  · exact starVec_dotProduct_faceVec L v w
  · rw [dotProduct_comm]
    exact starVec_dotProduct_faceVec L w v

/-- Vertex and face operators do not change the state of the vacuum, so that patterns of the other
kind can be added to the strings. -/
theorem sectorOf_excitation_add_patterns {x : ZMod L × ZMod L} {r : ℕ} (t : Bool)
    (T : Finset (ZMod L × ZMod L)) {y : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2}
    (h : IsSplit k x r y) :
    ∃ h' : IsSplit k x r (y + Pi.single t (∑ v ∈ T, pattern L (!t) v)),
      sectorOf (excitation x r y h : Excitation (system k hk hL Ω hΩ)) =
        sectorOf (excitation x r _ h') := by
  have h0 : IsSplit k x r (y + Pi.single t (∑ v ∈ T, pattern L (!t) v)) := by
    rw [add_comm]
    refine h.add fun v hv => absurd ?_ hv
    rw [dotProduct_sum]
    exact Finset.sum_eq_zero fun w _ => pattern_dotProduct_pattern t v w
  have h1 : pauli (Pi.single t (∑ v ∈ T, pattern L (!t) v)) Ω = Ω := by
    have h2 : pauli (Pi.single t (∑ v ∈ T, pattern L (!t) v)) =
        string (!t) (∑ v ∈ T, pattern L (!t) v) := by
      rw [string_eq_pauliString, pauli]
      cases t <;> simp
    rw [h2]
    exact string_sum_apply _ _ _ fun v _ => by rw [← check_eq_string, hΩ.check_apply]
  refine ⟨h0, sectorOf_excitation_eq h h0 (q := ⟨x⟩) (O := bitSign (y false ⬝ᵥ
    (Pi.single t (∑ v ∈ T, pattern L (!t) v) : Bool → _) true) • 1)
    (SMulMemClass.smul_mem _ (one_mem _)) ?_⟩
  rw [pauli_add_apply, h1, smul_apply, one_apply_eq_self]

omit [NeZero L] in
theorem preimage_closedBall (x : ZMod L × ZMod L) (r : ℕ) :
    Site.mk ⁻¹' closedBall (⟨x⟩ : Site L) r = {u | steps u x ≤ r} :=
  Set.ext fun _ => mem_closedBall_natCast

open scoped Classical in
/-- Adding a chain that makes an even number of charges near the ball keeps the sector. -/
theorem sectorOf_excitation_add_chain {x : ZMod L × ZMod L} {r : ℕ} (hr : 2 * r + 8 * k + 4 ≤ L)
    {t : Bool} {b : ZMod L × ZMod L × Fin 2 → ZMod 2}
    (hb : ∀ v, pattern L t v ⬝ᵥ b ≠ 0 →
      Hides k (closedBall ⟨x⟩ r) t v ∨ Hides k (outer k x r) t v)
    (h0 : ∑ v with Hides k (closedBall ⟨x⟩ r) t v, pattern L t v ⬝ᵥ b = 0)
    {y : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2} (h : IsSplit k x r y) :
    ∃ h' : IsSplit k x r (Pi.single t b + y),
      sectorOf (excitation x r y h : Excitation (system k hk hL Ω hΩ)) =
        sectorOf (excitation x r _ h') := by
  obtain ⟨x₀, hx₀⟩ := exists_lt_natAbs (k := r + 4 * k + 1) (by omega) x.1
  obtain ⟨y₀, hy₀⟩ := exists_lt_natAbs (k := r + 4 * k + 1) (by omega) x.2
  have hG (v) : Hides k (closedBall ⟨x⟩ r) t v ↔ v ∈ hidden k {u | steps u x ≤ r} t := by
    rw [Hides, preimage_closedBall]
  have hR (v) : Hides k (outer k x r) t v ↔ v ∈ meeting t {u | r + 4 * k + 1 < steps u x} := by
    rw [← hidden_outside (k := k) hk (by omega) (by omega)]
    rfl
  simp only [hG, hR] at hb h0
  have hGR : Disjoint (hidden k {u | steps u x ≤ r} t)
      (meeting t {u | r + 4 * k + 1 < steps u x}) := by
    refine Set.disjoint_left.mpr fun v hv ⟨e, he, hu⟩ => ?_
    obtain ⟨d, hd, hdv⟩ := hv v fun e he => (steps_le_one_of_pattern he).trans hk
    have h1 := steps_le_one_of_pattern he
    have h2 := steps_triangle (e.1, e.2.1) v x
    have h3 := steps_triangle v d x
    have h4 : steps d x ≤ r := hd
    have h5 : r + 4 * k + 1 < steps (e.1, e.2.1) x := hu
    omega
  have hsub : {v : ZMod L × ZMod L | v.1 = x₀ ∨ v.2 = y₀} ⊆
      meeting t {u | r + 4 * k + 1 < steps u x} := by
    refine subset_trans ?_ (subset_meeting (by omega) t _)
    rintro v (rfl | rfl)
    exacts [lt_steps_iff.mpr (.inl hx₀), lt_steps_iff.mpr (.inr hy₀)]
  obtain ⟨b₁, b₂, T, h1, h2, rfl⟩ := exists_near_far hGR (g := x) (r := (x₀, y₀))
    (fun v hv => joined_hidden_ball hk (by omega) x hv)
    (fun v hv => joined_meeting (by omega) x hv (hsub (.inl rfl))) hsub hb h0
  obtain ⟨h3, h3'⟩ := sectorOf_excitation_add (hk := hk) (hL := hL) (hΩ := hΩ) (t := t)
    (b := b₁ + b₂) (fun e he v hv => by
      rw [hG, hR]
      exact (ne_zero_or_of_add he).imp (fun h => h1 e h v hv) (fun h => h2 e h v hv)) h
  obtain ⟨h4, h4'⟩ := sectorOf_excitation_add_patterns (hk := hk) (hL := hL) (hΩ := hΩ) t T h3
  have h5 (u w : ZMod L × ZMod L × Fin 2 → ZMod 2) :
      Pi.single t u + y + Pi.single t w = Pi.single t (u + w) + y := by
    rw [Pi.single_add]
    abel
  rw [← h5]
  exact ⟨h4, h3'.trans h4'⟩

open scoped Classical in
/-- The sector depends on nothing but the total charges near the ball. -/
theorem sectorOf_excitation_eq_of_sum_eq {x : ZMod L × ZMod L} {r : ℕ} (hr : 2 * r + 8 * k + 4 ≤ L)
    {y y' : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2} (h : IsSplit k x r y) (h' : IsSplit k x r y')
    (hy : ∀ t, ∑ v with Hides k (closedBall ⟨x⟩ r) t v, pattern L t v ⬝ᵥ y t =
      ∑ v with Hides k (closedBall ⟨x⟩ r) t v, pattern L t v ⬝ᵥ y' t) :
    sectorOf (excitation x r y h : Excitation (system k hk hL Ω hΩ)) =
      sectorOf (excitation x r y' h') := by
  have hb (t) (v) (hv : pattern L t v ⬝ᵥ (y t + y' t) ≠ 0) :
      Hides k (closedBall ⟨x⟩ r) t v ∨ Hides k (outer k x r) t v := by
    rw [dotProduct_add] at hv
    by_cases h0 : pattern L t v ⬝ᵥ y t = 0
    · exact h' t v (by rwa [h0, zero_add] at hv)
    · exact h t v h0
  have h0 (t) : ∑ v with Hides k (closedBall ⟨x⟩ r) t v, pattern L t v ⬝ᵥ (y t + y' t) = 0 := by
    simp only [dotProduct_add, Finset.sum_add_distrib, hy, ZModModule.add_self]
  obtain ⟨h1, h1'⟩ := sectorOf_excitation_add_chain (hk := hk) (hL := hL) (hΩ := hΩ) hr (hb false)
    (h0 false) h
  obtain ⟨h2, h2'⟩ := sectorOf_excitation_add_chain (hk := hk) (hL := hL) (hΩ := hΩ) hr (hb true)
    (h0 true) h1
  have h3 : Pi.single true (y true + y' true) +
      (Pi.single false (y false + y' false) + y) = y' := by
    funext t
    have h4 (u w : ZMod L × ZMod L × Fin 2 → ZMod 2) : u + w + u = w := by
      rw [add_comm u, add_assoc, ZModModule.add_self, add_zero]
    cases t <;> simp [h4]
  rw [h1', h2']
  simp only [h3]

omit [NeZero L] in
theorem Hides.mono {D E : Set (Site L)} (h : D ⊆ E) {t : Bool} {v : ZMod L × ZMod L}
    (hv : Hides k D t v) : Hides k E t v :=
  fun c hc => (hv c hc).imp fun _ hd => ⟨h hd.1, hd.2⟩

open scoped Classical in
/-- An excitation can be moved to a ball that contains its region and is far from the others. -/
theorem sectorOf_eq_sectorOf_excitation {x : ZMod L × ZMod L} {r : ℕ} {D : Set (Site L)}
    (hD : D ⊆ closedBall ⟨x⟩ r) {y : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2}
    (h : ∀ t v, pattern L t v ⬝ᵥ y t ≠ 0 → Hides k D t v ∨ Hides k (outer k x r) t v)
    (e : Excitation (system k hk hL Ω hΩ)) (he : e.1 = (pauli y Ω, D)) :
    ∃ h' : IsSplit k x r y, sectorOf e = sectorOf (excitation x r y h') := by
  have h' : IsSplit k x r y := fun t v hv => (h t v hv).imp_left (Hides.mono hD)
  have hR := farApart_outer (hk := hk) (hL := hL) (hΩ := hΩ) x r
  have hN : (system k hk hL Ω hΩ).IsNeighbourhood {D, outer k x r} D
      ((system k hk hL Ω hΩ).halo (closedBall ⟨x⟩ r)) := by
    refine ⟨fun v ⟨d, hd, h⟩ => ⟨d, hD hd, h⟩, fun E hE hne => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with rfl | rfl
    exacts [absurd rfl hne, disjoint_halo hR]
  have hc := carries_pair hD hR h
  have hc' := carries_pair subset_rfl hR h'
  refine ⟨h', sectorOf_eq_of_step ⟨{D, outer k x r}, _, 1,
    (system k hk hL Ω hΩ).halo (closedBall ⟨x⟩ r), ?_, ⟨hc'.1, hc'.2.1⟩, ⟨⟨x⟩, one_mem _⟩, ?_, ?_,
    .inl ⟨one_mem _, isNeighbourhood_halo hR⟩⟩⟩
  · rw [Excitation.state, Excitation.region, he]
    exact ⟨hc.1, hc.2.1⟩
  · rw [one_apply_eq_self, Excitation.state, he]
    rfl
  · rw [Excitation.region, he]
    exact hN

/-- The charges at a place of the ball and at a place far from it, moved to the ball. -/
theorem sectorOf_chargeAt_eq {x v w : ZMod L × ZMod L} {r : ℕ} (hv : steps v x ≤ r)
    (hw : r + 4 * k + 1 < steps w x) (a : Bool → ZMod 2) (h : 4 * k + 2 ≤ steps v w) :
    ∃ h' : IsSplit k x r (pair a v w),
      sectorOf (chargeAt a v w h : Excitation (system k hk hL Ω hΩ)) =
        sectorOf (excitation x r _ h') := by
  refine sectorOf_eq_sectorOf_excitation (D := {⟨v⟩}) ?_ (fun t u hu => ?_) _ rfl
  · exact Set.singleton_subset_iff.mpr (mem_closedBall_natCast.mpr hv)
  · rw [pattern_pair] at hu
    by_cases hv : u = v
    · subst hv
      exact .inl (hides_singleton t u (by omega))
    · by_cases hw' : u = w
      · subst hw'
        exact .inr ((hides_singleton t u (by omega)).mono (Set.singleton_subset_iff.mpr hw))
      · rw [Pi.add_apply, Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hw', add_zero] at hu
        exact absurd rfl hu

open scoped Classical in
/-- The charges of the pair near the ball. -/
theorem sum_pattern_pair (hk : 1 ≤ k) (hL : 2 ≤ L) {x v w : ZMod L × ZMod L} {r : ℕ}
    (hv : steps v x ≤ r) (hw : r + 4 * k + 1 < steps w x) (a : Bool → ZMod 2) (t : Bool) :
    ∑ u with Hides k (closedBall ⟨x⟩ r) t u, pattern L t u ⬝ᵥ pair a v w t = a t := by
  have hv' : Hides k (closedBall ⟨x⟩ r) t v := (hides_singleton t v hL).mono
    (Set.singleton_subset_iff.mpr (mem_closedBall_natCast.mpr hv))
  have hw' : ¬Hides k (closedBall ⟨x⟩ r) t w := fun h => by
    obtain ⟨d, hd, hdw⟩ := h w fun e he => (steps_le_one_of_pattern he).trans hk
    have h1 := steps_triangle w d x
    have h2 : steps d x ≤ r := mem_closedBall_natCast.mp hd
    omega
  simp only [pattern_pair]
  rw [Finset.sum_eq_single v]
  · rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne, add_zero]
    rintro rfl
    exact hw' hv'
  · intro u hu huv
    rw [Pi.add_apply, Pi.single_eq_of_ne huv, zero_add, Pi.single_eq_of_ne]
    rintro rfl
    exact hw' (Finset.mem_filter.mp hu).2
  · exact fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩) h

/-- Charges can be moved within a ball, and their partners far from the ball. -/
theorem sectorOf_chargeAt_eq_of_ball {x v v' w w' : ZMod L × ZMod L} {r : ℕ}
    (hr : 2 * r + 8 * k + 4 ≤ L) (hv : steps v x ≤ r) (hw : r + 4 * k + 1 < steps w x)
    (hv' : steps v' x ≤ r) (hw' : r + 4 * k + 1 < steps w' x) (a : Bool → ZMod 2)
    (h : 4 * k + 2 ≤ steps v w) (h' : 4 * k + 2 ≤ steps v' w') :
    sectorOf (chargeAt a v w h : Excitation (system k hk hL Ω hΩ)) =
      sectorOf (chargeAt a v' w' h') := by
  classical
  obtain ⟨h1, h2⟩ := sectorOf_chargeAt_eq (hk := hk) (hL := hL) (hΩ := hΩ) hv hw a h
  obtain ⟨h1', h2'⟩ := sectorOf_chargeAt_eq (hk := hk) (hL := hL) (hΩ := hΩ) hv' hw' a h'
  rw [h2, h2', sectorOf_excitation_eq_of_sum_eq hr h1 h1' fun t => ?_]
  rw [sum_pattern_pair hk (by omega) hv hw, sum_pattern_pair hk (by omega) hv' hw']

/-- The sector of given charges does not depend on their place. -/
theorem sectorOf_chargeAt_eq_sectorOf_chargeAt (hr : 8 * k + 6 ≤ L) (a : Bool → ZMod 2)
    {v w v' w' : ZMod L × ZMod L} (h : 4 * k + 2 ≤ steps v w) (h' : 4 * k + 2 ≤ steps v' w') :
    sectorOf (chargeAt a v w h : Excitation (system k hk hL Ω hΩ)) =
      sectorOf (chargeAt a v' w' h') := by
  have hd (v : ZMod L × ZMod L) : steps (v.1 + ((4 * k + 3 : ℕ) : ZMod L), v.2) v = 4 * k + 3 := by
    rw [steps_eq]
    simp only [add_sub_cancel_left, sub_self]
    rw [ZMod.valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]
    exact Nat.max_eq_left (by simp)
  have hf (v : ZMod L × ZMod L) : 4 * k + 2 ≤ steps v (v.1 + ((4 * k + 3 : ℕ) : ZMod L), v.2) := by
    rw [steps_comm, hd]
    omega
  let f (v : ZMod L × ZMod L) : SuperselectionSector (system k hk hL Ω hΩ) :=
    sectorOf (chargeAt a v (v.1 + ((4 * k + 3 : ℕ) : ZMod L), v.2) (hf v))
  have h0 {v w : ZMod L × ZMod L} (h : 4 * k + 2 ≤ steps v w) :
      sectorOf (chargeAt a v w h : Excitation (system k hk hL Ω hΩ)) = f v :=
    sectorOf_chargeAt_eq_of_ball (r := 0) (x := v) (by omega) (steps_self v).le
      (by rw [steps_comm]; omega) (steps_self v).le (by rw [hd]; omega) a _ _
  have h1 (v v' : ZMod L × ZMod L) (hv : steps v' v ≤ 1) : f v' = f v := by
    have h2 : 4 * k + 2 ≤ steps v' (v.1 + ((4 * k + 3 : ℕ) : ZMod L), v.2) := by
      have h3 := steps_triangle v v' (v.1 + ((4 * k + 3 : ℕ) : ZMod L), v.2)
      have h4 := hd v
      rw [steps_comm] at h4
      rw [steps_comm] at hv
      omega
    rw [← h0 h2]
    exact sectorOf_chargeAt_eq_of_ball (r := 1) (x := v) (by omega) hv (by rw [hd]; omega)
      (by simp) (by rw [hd]; omega) a _ _
  have h2 (v : ZMod L × ZMod L) : f v = f 0 := by
    have h3 := natAbs_valMinAbs_one_le (L := L)
    have h4 := eq_of_shift_invariant (fun x => f (x, v.2))
      (fun x => h1 _ _ (by simp [steps_le_iff, h3])) v.1
    have h5 := eq_of_shift_invariant (fun y => f (0, y))
      (fun y => h1 _ _ (by simp [steps_le_iff, h3])) v.2
    exact h4.trans h5
  rw [h0, h0, h2, h2 v']

/-! ### All excitations -/

/-- A region far apart from the ball lies in the far part. -/
theorem subset_outer {x : ZMod L × ZMod L} {r : ℕ} {E : Set (Site L)}
    (h : (system k hk hL Ω hΩ).FarApart (closedBall ⟨x⟩ r) E) : E ⊆ outer k x r := by
  intro e he
  by_contra hlt
  have h1 : steps e.vertex x ≤ r + 4 * k + 1 := not_lt.mp hlt
  obtain ⟨u, hu, heu⟩ := exists_steps_between (v := e.vertex) (w := x) (m := r + 3 * k + 1) (n := k)
    (by omega)
  obtain ⟨w, hw, huw⟩ := exists_steps_between (v := u) (w := x) (m := r + k) (n := 2 * k + 1)
    (by omega)
  obtain ⟨d, hd, hwd⟩ := exists_steps_between hw
  have h2 := h ⟨w⟩ (mem_halo.mpr ⟨d, mem_closedBall_natCast.mpr hd, hwd⟩) ⟨u⟩
    (mem_halo.mpr ⟨e.vertex, he, by rwa [steps_comm]⟩)
  have h3 : (steps w u : ℝ) ≤ 2 * k + 1 := by
    rw [steps_comm]
    exact_mod_cast huw
  rw [dist_eq_steps] at h2
  change 2 * (k + 1 / 2 : ℝ) < _ at h2
  linarith

/-- The state of an excitation is a Pauli string on the vacuum, and its charges are hidden by the
region or by the far part of a ball around the region. -/
theorem exists_eq_pauli (e : Excitation (system k hk hL Ω hΩ)) (he : e.region.Nonempty) :
    ∃ (x : ZMod L × ZMod L) (r : ℕ) (y : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2),
      e.1 = (pauli y Ω, e.region) ∧ e.region ⊆ closedBall ⟨x⟩ r ∧
        ∀ t v, pattern L t v ⬝ᵥ y t ≠ 0 → Hides k e.region t v ∨ Hides k (outer k x r) t v := by
  obtain ⟨𝒟, hD, hc, x, r, hr, hE⟩ := e.carries
  obtain ⟨y, hy⟩ := state_mem e
  obtain ⟨d, hd⟩ := he
  have hr0 : 0 ≤ r := dist_nonneg.trans (hr hd)
  have hball : closedBall x r = closedBall ⟨x.vertex⟩ (⌊r⌋₊ : ℝ) := by
    ext s
    rw [mem_closedBall_natCast, mem_closedBall, dist_eq_steps, Nat.le_floor_iff hr0]
  rw [hball] at hr hE
  refine ⟨x.vertex, ⌊r⌋₊, y, Prod.ext hy.symm rfl, hr, fun t v hv => ?_⟩
  obtain ⟨E, hE', hEv⟩ := exists_hides hc (t := t) (v := v) (by rwa [← hy, charge_pauli_apply hΩ])
  by_cases h : E = e.region
  · exact .inl (h ▸ hEv)
  · exact .inr (hEv.mono (subset_outer (hE E hE' h)))

/-- The vacuum with any region is in the trivial sector. -/
theorem sectorOf_eq_trivialSector_of_state {e : Excitation (system k hk hL Ω hΩ)}
    (he : e.state = Ω) : sectorOf e = trivialSector (system k hk hL Ω hΩ) :=
  sectorOf_eq_trivialSector ⟨∅, ⟨by rw [he]; exact (system k hk hL Ω hΩ).vacuum_mem, by simp,
    fun _ _ _ _ => by rw [he]; rfl⟩, by simp⟩

theorem pauli_zero_apply (ψ : Register L) : pauli 0 ψ = ψ := by
  simp [pauli, pauliString_zero]

/-- When the ball is so large that nothing is far from it, the excitation is in the trivial sector.
-/
theorem sectorOf_eq_trivialSector_of_lt {x : ZMod L × ZMod L} {r : ℕ} (hr : L < 2 * r + 8 * k + 4)
    {y : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2} {e : Excitation (system k hk hL Ω hΩ)}
    (he : e.1 = (pauli y Ω, e.region))
    (h : ∀ t v, pattern L t v ⬝ᵥ y t ≠ 0 → Hides k e.region t v ∨ Hides k (outer k x r) t v) :
    sectorOf e = trivialSector (system k hk hL Ω hΩ) := by
  have hsteps (v w : ZMod L × ZMod L) : steps v w ≤ L / 2 :=
    steps_le_iff.mpr ⟨ZMod.natAbs_valMinAbs_le _, ZMod.natAbs_valMinAbs_le _⟩
  have hempty {t v} : ¬Hides k (outer k x r) t v := fun hv => by
    obtain ⟨d, hd, -⟩ := hv v fun e he => (steps_le_one_of_pattern he).trans hk
    have h1 : r + 4 * k + 1 < steps d x := hd
    have h2 := hsteps d x
    omega
  have hall (t v) : Hides k (closedBall ⟨x⟩ L) t v := (hides_singleton t v (by omega)).mono
    (Set.singleton_subset_iff.mpr (mem_closedBall_natCast.mpr ((hsteps v x).trans (by omega))))
  obtain ⟨h1, h1'⟩ := sectorOf_eq_sectorOf_excitation (r := L)
    (fun s _ => mem_closedBall_natCast.mpr ((hsteps _ x).trans (by omega)))
    (fun t v hv => (h t v hv).imp_right fun h => absurd h hempty) e he
  obtain ⟨h2, h2'⟩ := sectorOf_excitation_add (hk := hk) (hL := hL) (hΩ := hΩ) (t := false)
    (b := y false) (fun _ _ v _ => .inl (hall _ v)) h1
  obtain ⟨h3, h3'⟩ := sectorOf_excitation_add (hk := hk) (hL := hL) (hΩ := hΩ) (t := true)
    (b := y true) (fun _ _ v _ => .inl (hall _ v)) h2
  have h4 : Pi.single true (y true) + (Pi.single false (y false) + y) = 0 := by
    funext t
    cases t <;> simp [ZModModule.add_self]
  rw [h1', h2', h3']
  refine sectorOf_eq_trivialSector_of_state ?_
  change pauli _ Ω = Ω
  rw [h4, pauli_zero_apply]

omit [NeZero L] in
/-- A ball smaller than the torus has a place far from it. -/
theorem exists_lt_steps {m : ℕ} (hm : 2 * m + 2 ≤ L) (x : ZMod L × ZMod L) :
    ∃ w, m < steps w x :=
  (exists_lt_natAbs hm x.1).imp' (fun a => (a, x.2)) fun _ h => lt_steps_iff.mpr (.inl h)

/-- Every excitation has the type of charges at one site. -/
theorem exists_sectorOf_eq (hL' : 8 * k + 4 ≤ L) (e : Excitation (system k hk hL Ω hΩ)) :
    ∃ (a : Bool → ZMod 2) (v w : ZMod L × ZMod L) (h : 4 * k + 2 ≤ steps v w),
      sectorOf e = sectorOf (chargeAt a v w h) := by
  classical
  have htriv (he : sectorOf e = trivialSector (system k hk hL Ω hΩ)) :
      ∃ (a : Bool → ZMod 2) (v w : ZMod L × ZMod L) (h : 4 * k + 2 ≤ steps v w),
        sectorOf e = sectorOf (chargeAt a v w h) := by
    obtain ⟨w, hw⟩ := exists_lt_steps (m := 4 * k + 1) (by omega) (0 : ZMod L × ZMod L)
    refine ⟨0, 0, w, by rw [steps_comm]; omega,
      he.trans (sectorOf_eq_trivialSector_of_state ?_).symm⟩
    have h0 : pair 0 0 w = 0 := funext fun t => zero_smul _ _
    change pauli _ Ω = Ω
    rw [h0, pauli_zero_apply]
  rcases e.region.eq_empty_or_nonempty with he | he
  · obtain ⟨𝒟, -, hc, -⟩ := e.carries
    refine htriv (sectorOf_eq_trivialSector ⟨𝒟, hc, fun E _ v hv => ?_⟩)
    obtain ⟨d, hd, -⟩ := mem_halo.mp hv
    rw [he] at hd
    exact hd.elim
  · obtain ⟨x, r, y, hy, hr, h⟩ := exists_eq_pauli e he
    rcases Nat.lt_or_ge L (2 * r + 8 * k + 4) with hbig | hsmall
    · exact htriv (sectorOf_eq_trivialSector_of_lt hbig hy h)
    · obtain ⟨w, hw⟩ := exists_lt_steps (m := r + 4 * k + 1) (by omega) x
      have hx : steps x x ≤ r := by rw [steps_self]; exact r.zero_le
      let a (t) := ∑ v with Hides k (closedBall ⟨x⟩ r) t v, pattern L t v ⬝ᵥ y t
      obtain ⟨h1, h2⟩ := sectorOf_eq_sectorOf_excitation hr h e hy
      obtain ⟨h3, h4⟩ := sectorOf_chargeAt_eq (hk := hk) (hL := hL) (hΩ := hΩ) hx hw a
        (by rw [steps_comm]; omega)
      refine ⟨a, x, w, by rw [steps_comm]; omega, ?_⟩
      rw [h2, h4]
      exact sectorOf_excitation_eq_of_sum_eq hsmall h1 h3 fun t =>
        (sum_pattern_pair hk (by omega) hx hw a t).symm

/-- On a torus that is large compared with the scale, a superselection sector of the toric code is
the same as an electric and a magnetic charge. -/
theorem bijective_sectorCharge (hL' : 8 * k + 6 ≤ L) : Function.Bijective
    (sectorCharge : SuperselectionSector (system k hk hL Ω hΩ) → Bool → ZMod 2) := by
  have hcharge {a v w h} : sectorCharge (sectorOf (chargeAt a v w h :
      Excitation (system k hk hL Ω hΩ))) = a := chargeOf_chargeAt a v w h
  constructor
  · intro s s' hs
    induction s using Quotient.inductionOn with | _ e
    induction s' using Quotient.inductionOn with | _ e'
    obtain ⟨a, v, w, h, he⟩ := exists_sectorOf_eq (by omega) e
    obtain ⟨a', v', w', h', he'⟩ := exists_sectorOf_eq (by omega) e'
    change sectorCharge (sectorOf e) = sectorCharge (sectorOf e') at hs
    change sectorOf e = sectorOf e'
    rw [he, he', hcharge, hcharge] at hs
    rw [he, he', ← hs]
    exact sectorOf_chargeAt_eq_sectorOf_chargeAt hL' a h h'
  · intro a
    obtain ⟨w, hw⟩ := exists_lt_steps (m := 4 * k + 1) (by omega) (0 : ZMod L × ZMod L)
    exact ⟨sectorOf (chargeAt a 0 w (by rw [steps_comm]; omega)), hcharge⟩

/-- The toric code has exactly four superselection sectors. -/
theorem card_superselectionSector (hL' : 8 * k + 6 ≤ L) :
    Nat.card (SuperselectionSector (system k hk hL Ω hΩ)) = 4 := by
  rw [Nat.card_congr (Equiv.ofBijective _ (bijective_sectorCharge hL'))]
  simp

end ComplementaryLemmas.ToricSectors

end
