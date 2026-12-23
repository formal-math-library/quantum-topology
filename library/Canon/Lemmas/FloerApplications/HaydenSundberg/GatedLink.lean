/-
Smooth links cut by gates into pieces that follow polygons.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RunsAlong

/-!
# Links cut by gates

The points of a link are covered by closed pieces, cyclically ordered in families, two of which
meet only at a gate between neighbours.  If over two neighbours the link advances in a direction
in which the gate before and the gate after follow each other, then each family is one component,
which passes its gates once in their order.  So the link runs along any polygons whose edges
advance likewise and whose cells contain the pieces.

## Main results

* `FarFloer.HaydenSundberg.exists_runsAlong_of_gates`.
-/

open Set Filter
open scoped Topology Manifold InnerProductSpace ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Residues with difference a multiple of the period index the same member. -/
theorem eq_of_periodic_of_dvd {α : Type*} {N : ℕ} {f : ℤ → α} (hf : ∀ k, f (k + N) = f k)
    {k l : ℤ} (h : (N : ℤ) ∣ l - k) : f l = f k := by
  obtain ⟨z, hz⟩ := h
  have hp : Function.Periodic f (N : ℤ) := hf
  have := hp.int_mul z k
  simp only [Int.cast_id] at this
  rwa [show k + z * (N : ℤ) = l by linarith] at this

/-- Edges that are not apart differ by at most one, up to the period. -/
theorem dvd_of_not_edgesApart {N : ℕ} {k l : ℤ} (h : ¬ EdgesApart N k l) :
    (N : ℤ) ∣ l - k ∨ (N : ℤ) ∣ l - k - 1 ∨ (N : ℤ) ∣ l - k + 1 := by
  simp only [EdgesApart, not_forall, not_le] at h
  obtain ⟨z, hz⟩ := h
  rw [abs_lt] at hz
  have : l - k - z * N = 0 ∨ l - k - z * N = 1 ∨ l - k - z * N = -1 := by omega
  rcases this with h | h | h
  exacts [.inl ⟨z, by linarith⟩, .inr (.inl ⟨z, by linarith⟩), .inr (.inr ⟨z, by linarith⟩)]

section

variable {n m : ℕ} {N : Fin n → ℕ} {v : Fin n → ℤ → E3} {C A : Fin n → ℤ → Set E3}
  {g w : Fin n → ℤ → E3} {L : Knot.Link 𝓘(ℝ, E3) E3 m}

/-- A component advances strictly on an interval inside a piece. -/
theorem inner_lt_of_forall_mem
    (hdir : ∀ i k j t, L j t ∈ A i k ∪ A i (k + 1) → 0 < ⟪deriv (L j) t, w i k⟫_ℝ)
    {i : Fin n} {k : ℤ} {j : Fin m} {s t : ℝ} (hst : s < t)
    (h : ∀ r ∈ Icc s t, L j r ∈ A i k) : ⟪L j s, w i k⟫_ℝ < ⟪L j t, w i k⟫_ℝ :=
  Knot.inner_lt_inner_of_deriv_pos ((L.contDiff j).differentiable (by simp)) hst
    fun r hr => hdir i k j r (.inl (h r hr))

variable (hN : ∀ i, 4 ≤ N i) (hAN : ∀ i k, A i (k + N i) = A i k)
  (hgN : ∀ i k, g i (k + N i) = g i k) (hclosed : ∀ i k, IsClosed (A i k))
  (hAC : ∀ i k, A i k ⊆ C i k)
  (hd : ∀ i i' k k', (i ≠ i' ∨ EdgesApart (N i) k k') → Disjoint (C i k) (C i' k'))
  (hcover : ∀ x ∈ L.carrier, ∃ i k, x ∈ A i k)
  (hgate : ∀ i k, g i k ∈ L.carrier ∧ g i k ∈ A i k ∧ g i k ∈ A i (k + 1))
  (hadj : ∀ i k, ∀ x ∈ L.carrier, x ∈ A i k → x ∈ A i (k + 1) → x = g i k)
  (horder : ∀ i k, ⟪g i (k - 1), w i k⟫_ℝ < ⟪g i k, w i k⟫_ℝ)
  (hdir : ∀ i k j t, L j t ∈ A i k ∪ A i (k + 1) → 0 < ⟪deriv (L j) t, w i k⟫_ℝ)

include hN hAN hclosed hcover in
/-- Just after a parameter the component is in pieces that contain its point there only. -/
theorem eventually_mem_of_mem (j : Fin m) (b : ℝ) :
    ∀ᶠ s in 𝓝[>] b, ∃ i k, L j s ∈ A i k ∧ L j b ∈ A i k := by
  have hev : ∀ᶠ s in 𝓝[>] b, ∀ a : Σ i : Fin n, Fin (N i),
      L j s ∈ A a.1 (a.2 : ℕ) → L j b ∈ A a.1 (a.2 : ℕ) := by
    refine eventually_all.2 fun a => ?_
    by_cases hb : L j b ∈ A a.1 (a.2 : ℕ)
    · exact Eventually.of_forall fun _ _ => hb
    · filter_upwards [nhdsWithin_le_nhds (((hclosed _ _).isOpen_compl.preimage
        (L.contDiff j).continuous).mem_nhds hb)] with s hs h
      exact absurd h hs
  filter_upwards [hev] with s hs
  obtain ⟨i, k, hk⟩ := hcover _ (Knot.Link.apply_mem_carrier L j s)
  have h0 := hN i
  have hlt : (k % N i).toNat < N i := by
    have := Int.emod_lt_of_pos k (show (0 : ℤ) < N i by omega)
    omega
  have he : A i k = A i ((k % N i).toNat : ℕ) := by
    refine eq_of_periodic_of_dvd (hAN i) ?_
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.dvd_self_sub_emod
  rw [he] at hk
  exact ⟨i, _, hk, hs ⟨i, ⟨_, hlt⟩⟩ hk⟩

include hAN hAC hd hadj in
/-- A point in two different pieces is the gate between them. -/
theorem eq_gate_of_mem {i i' : Fin n} {k k' : ℤ} {x : E3} (hx : x ∈ L.carrier)
    (h : x ∈ A i k) (h' : x ∈ A i' k') :
    i' = i ∧ (A i' k' = A i k ∨ (A i' k' = A i (k + 1) ∧ x = g i k) ∨
      (A i' k' = A i (k - 1) ∧ x = g i (k - 1))) := by
  obtain rfl : i' = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hd i i' k k' (.inl (Ne.symm hne))) (hAC _ _ h) (hAC _ _ h')
  refine ⟨rfl, ?_⟩
  have hnot : ¬ EdgesApart (N i') k k' := fun hap =>
    Set.disjoint_left.1 (hd i' i' k k' (.inr hap)) (hAC _ _ h) (hAC _ _ h')
  rcases dvd_of_not_edgesApart hnot with hz | hz | hz
  · exact .inl (eq_of_periodic_of_dvd (hAN i') hz)
  · have e : A i' k' = A i' (k + 1) :=
      eq_of_periodic_of_dvd (hAN i') (by rwa [show k' - (k + 1) = k' - k - 1 by ring])
    exact .inr (.inl ⟨e, hadj i' k x hx h (e ▸ h')⟩)
  · have e : A i' k' = A i' (k - 1) :=
      eq_of_periodic_of_dvd (hAN i') (by rwa [show k' - (k - 1) = k' - k + 1 by ring])
    exact .inr (.inr ⟨e, hadj i' (k - 1) x hx (e ▸ h') (by rwa [sub_add_cancel])⟩)

include hN hAN hclosed hAC hd hcover hadj hdir in
/-- From any parameter in a piece the component stays in it up to one of its two gates. -/
theorem exists_forward {i : Fin n} {k : ℤ} {j : Fin m} {t : ℝ} (ht : L j t ∈ A i k) :
    ∃ b, t ≤ b ∧ b < t + 2 * Real.pi ∧ (∀ s ∈ Icc t b, L j s ∈ A i k) ∧
      (L j b = g i (k - 1) ∨ L j b = g i k) := by
  set T := {s | t ≤ s ∧ ∀ r ∈ Icc t s, L j r ∈ A i k}
  have htT : t ∈ T := ⟨le_rfl, fun r hr => by rwa [le_antisymm hr.2 hr.1]⟩
  have hbdd : ∀ s ∈ T, s < t + 2 * Real.pi := fun s hs => by
    by_contra hle
    push Not at hle
    have := inner_lt_of_forall_mem hdir (lt_add_of_pos_right t Real.two_pi_pos)
      fun r hr => hs.2 r ⟨hr.1, hr.2.trans hle⟩
    rw [L.periodic j t] at this
    exact lt_irrefl _ this
  have hB : BddAbove T := ⟨t + 2 * Real.pi, fun s hs => (hbdd s hs).le⟩
  set b := sSup T
  have htb : t ≤ b := le_csSup hB htT
  have hmem : ∀ r ∈ Icc t b, L j r ∈ A i k := by
    intro r hr
    rcases hr.2.lt_or_eq with hlt | heq
    · obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup ⟨t, htT⟩ hlt
      exact hs.2 r ⟨hr.1, hrs.le⟩
    · rw [heq]
      have hc : IsClosed {r | L j r ∈ A i k} :=
        (hclosed i k).preimage (L.contDiff j).continuous
      refine closure_minimal (fun s (hs : s ∈ T) => hs.2 s ⟨hs.1, le_rfl⟩) hc ?_
      exact csSup_mem_closure ⟨t, htT⟩ hB
  refine ⟨b, htb, hbdd b ⟨htb, hmem⟩, hmem, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨ε, hε, hev⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (eventually_mem_of_mem hN hAN hclosed hcover j b)
  have hmore : ε ∈ T := by
    refine ⟨htb.trans hε.le, fun r hr => ?_⟩
    rcases le_or_gt r b with hrb | hrb
    · exact hmem r ⟨hr.1, hrb⟩
    obtain ⟨i', k', hr', hb'⟩ := hev ⟨hrb, hr.2⟩
    obtain ⟨rfl, h⟩ := eq_gate_of_mem hAN hAC hd hadj (Knot.Link.apply_mem_carrier L j b)
      (hmem b ⟨htb, le_rfl⟩) hb'
    rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
    exacts [h ▸ hr', absurd h hne.2, absurd h hne.1]
  exact not_lt.2 (le_csSup hB hmore) hε

include hN hAN hclosed hAC hd hcover hgate hadj horder hdir in
/-- From a gate the component runs through the next piece to the next gate. -/
theorem exists_next_gate {i : Fin n} {k : ℤ} {j : Fin m} {t : ℝ} (ht : L j t = g i k) :
    ∃ b, t < b ∧ b < t + 2 * Real.pi ∧ (∀ s ∈ Icc t b, L j s ∈ A i (k + 1)) ∧
      L j b = g i (k + 1) := by
  obtain ⟨hgc, hgk, hgk'⟩ := hgate i k
  have hd0 : 0 < ⟪deriv (L j) t, w i k⟫_ℝ := hdir i k j t (.inl (ht ▸ hgk))
  have hcont : Continuous fun s => ⟪deriv (L j) s, w i k⟫_ℝ :=
    ((L.contDiff j).continuous_deriv (by simp)).inner continuous_const
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((eventually_mem_of_mem hN hAN hclosed hcover j t).and
      ((nhdsWithin_le_nhds ((isOpen_lt continuous_const hcont).mem_nhds hd0))))
  -- just after the gate the component has left the piece before it
  have hafter : ∀ s ∈ Ioc t ε, L j s ∈ A i (k + 1) := by
    intro s hs
    obtain ⟨⟨i', k', hs', ht'⟩, -⟩ := hsub hs
    obtain ⟨rfl, h⟩ := eq_gate_of_mem hAN hAC hd hadj (Knot.Link.apply_mem_carrier L j t)
      (ht ▸ hgk) ht'
    rcases h with h | ⟨h, -⟩ | ⟨-, h⟩
    · exfalso
      rw [h] at hs'
      have hlt : ⟪L j t, w i' k⟫_ℝ < ⟪L j s, w i' k⟫_ℝ :=
        Knot.inner_lt_inner_of_deriv_pos ((L.contDiff j).differentiable (by simp)) hs.1 fun r hr =>
          hr.1.lt_or_eq.elim (fun hlt => (hsub ⟨hlt, hr.2.trans hs.2⟩).2)
            fun he => he ▸ hd0
      obtain ⟨b, hsb, -, hb, hbv⟩ := exists_forward hN hAN hclosed hAC hd hcover hadj hdir hs'
      have hle : ⟪L j s, w i' k⟫_ℝ ≤ ⟪L j b, w i' k⟫_ℝ :=
        hsb.lt_or_eq.elim (fun hlt => (inner_lt_of_forall_mem hdir hlt hb).le)
          fun he => (congrArg (fun r => ⟪L j r, w i' k⟫_ℝ) he).le
      rcases hbv with hbv | hbv <;> rw [hbv] at hle <;> rw [ht] at hlt <;>
        linarith [horder i' k]
    · rwa [h] at hs'
    · exfalso
      have := horder i' k
      rw [← ht, h] at this
      exact lt_irrefl _ this
  have hεA : ∀ s ∈ Icc t ε, L j s ∈ A i (k + 1) := fun s hs =>
    hs.1.lt_or_eq.elim (fun h => hafter s ⟨h, hs.2⟩) fun h => by rw [← h, ht]; exact hgk'
  obtain ⟨b, hεb, -, hb, hbv⟩ :=
    exists_forward hN hAN hclosed hAC hd hcover hadj hdir (hafter ε ⟨hε, le_rfl⟩)
  have htb : t < b := lt_of_lt_of_le hε hεb
  have hall : ∀ s ∈ Icc t b, L j s ∈ A i (k + 1) := fun s hs =>
    (le_or_gt s ε).elim (fun h => hεA s ⟨hs.1, h⟩) fun h => hb s ⟨h.le, hs.2⟩
  have hlt := inner_lt_of_forall_mem hdir htb hall
  rw [ht] at hlt
  refine ⟨b, htb, ?_, hall, ?_⟩
  · by_contra hle
    push Not at hle
    have := inner_lt_of_forall_mem hdir (lt_add_of_pos_right t Real.two_pi_pos)
      fun r hr => hall r ⟨hr.1, hr.2.trans hle⟩
    rw [L.periodic j t] at this
    exact lt_irrefl _ this
  · rcases hbv with hbv | hbv
    · rw [hbv, show k + 1 - 1 = k by ring] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact hbv

end

/-- **A link cut by gates runs along polygons.**  Its components correspond to the families of
pieces, and each runs along the polygon of its family in the cells. -/
theorem exists_runsAlong_of_gates {n m : ℕ} {N : Fin n → ℕ} (hN : ∀ i, 4 ≤ N i)
    {v : Fin n → ℤ → E3} {C A : Fin n → ℤ → Set E3} {g w : Fin n → ℤ → E3}
    (hAN : ∀ i k, A i (k + N i) = A i k) (hgN : ∀ i k, g i (k + N i) = g i k)
    (hclosed : ∀ i k, IsClosed (A i k)) (hAC : ∀ i k, A i k ⊆ C i k)
    (hd : ∀ i i' k k', (i ≠ i' ∨ EdgesApart (N i) k k') → Disjoint (C i k) (C i' k'))
    (L : Knot.Link 𝓘(ℝ, E3) E3 m) (hcover : ∀ x ∈ L.carrier, ∃ i k, x ∈ A i k)
    (hgate : ∀ i k, g i k ∈ L.carrier ∧ g i k ∈ A i k ∧ g i k ∈ A i (k + 1))
    (hadj : ∀ i k, ∀ x ∈ L.carrier, x ∈ A i k → x ∈ A i (k + 1) → x = g i k)
    (hedge : ∀ i k, 0 < ⟪v i (k + 1) - v i k, w i k⟫_ℝ ∧
      0 < ⟪v i (k + 2) - v i (k + 1), w i k⟫_ℝ)
    (horder : ∀ i k, ⟪g i (k - 1), w i k⟫_ℝ < ⟪g i k, w i k⟫_ℝ)
    (hdir : ∀ i k j t, L j t ∈ A i k ∪ A i (k + 1) → 0 < ⟪deriv (L j) t, w i k⟫_ℝ) :
    ∃ (σ : Fin n ≃ Fin m) (e : Fin n → ℤ → ℝ),
      ∀ i, RunsAlong (N i) (v i) (C i) (e i) (L (σ i)) := by
  have hpar : ∀ i, ∃ j t, L j t = g i 0 := fun i => by
    obtain ⟨j, t, ht⟩ := Set.mem_iUnion.1 (hgate i 0).1
    exact ⟨j, t, ht⟩
  choose j₀ t₀ h₀ using hpar
  choose next hlt hnear hmem hval using fun i k t (ht : L (j₀ i) t = g i k) =>
    exists_next_gate hN hAN hclosed hAC hd hcover hgate hadj horder hdir ht
  -- the parameters of the gates
  let step : ∀ (i : Fin n) (q : ℕ), {t : ℝ // L (j₀ i) t = g i q} := fun i q =>
    Nat.rec (motive := fun q => {t : ℝ // L (j₀ i) t = g i q}) ⟨t₀ i, by simpa using h₀ i⟩
      (fun q p => ⟨next i q p.1 p.2, by rw [hval]; push_cast; rfl⟩) q
  let T : Fin n → ℕ → ℝ := fun i q => (step i q).1
  have hT : ∀ i q, L (j₀ i) (T i q) = g i q := fun i q => (step i q).2
  have hTlt : ∀ i q, T i q < T i (q + 1) := fun i q => hlt i q _ (step i q).2
  have hTnear : ∀ i q, T i (q + 1) < T i q + 2 * Real.pi := fun i q => hnear i q _ (step i q).2
  have hTmem : ∀ i (q : ℕ), ∀ s ∈ Icc (T i q) (T i (q + 1)),
      L (j₀ i) s ∈ A i ((q : ℤ) + 1) := fun i q => hmem i q _ (step i q).2
  have hmono : ∀ i, StrictMono (T i) := fun i => strictMono_nat_of_lt_succ (hTlt i)
  -- once round
  have hround : ∀ i, T i (N i) = T i 0 + 2 * Real.pi := by
    intro i
    obtain ⟨-, z, hz⟩ := L.injective' (j₀ i) (j₀ i) (T i (N i)) (T i 0) (by
      rw [hT, hT]; simpa using hgN i 0)
    have hpos : T i 0 < T i (N i) := hmono i (lt_of_lt_of_le (by norm_num) (hN i))
    have hz1 : (1 : ℤ) ≤ z := by
      have : (0 : ℝ) < z := by nlinarith [Real.two_pi_pos]
      exact_mod_cast this
    rcases hz1.lt_or_eq with hz2 | hz2
    swap
    · rw [← hz2, Int.cast_one, one_mul] at hz
      linarith
    exfalso
    set s := T i 0 + 2 * Real.pi
    have hs : L (j₀ i) s = g i 0 := by
      rw [show s = T i 0 + 2 * Real.pi from rfl, L.periodic, hT]; simp
    have hsN : s < T i (N i) := by
      have : (2 : ℝ) ≤ z := by exact_mod_cast hz2
      nlinarith [Real.two_pi_pos]
    -- a place between two gates
    have hex : ∃ q, s ≤ T i (q + 1) := ⟨N i - 1, by
      rw [show N i - 1 + 1 = N i by have := hN i; omega]; exact hsN.le⟩
    set q := Nat.find hex
    have hq : s ≤ T i (q + 1) := Nat.find_spec hex
    have hq' : T i q < s := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0]; exact lt_add_of_pos_right _ Real.two_pi_pos
      · have := not_le.1 (Nat.find_min hex (show q - 1 < q by omega))
        rwa [show q - 1 + 1 = q by omega] at this
    have hqN : q + 1 ≤ N i := by
      by_contra hc
      exact Nat.find_min hex (show N i - 1 < q by have := hN i; omega) (by
        rw [show N i - 1 + 1 = N i by have := hN i; omega]; exact hsN.le)
    have hA := hTmem i q s ⟨hq'.le, hq⟩
    rw [hs] at hA
    -- only two pieces contain the gate
    have hap : ∀ k, g i 0 ∈ A i k → ¬ EdgesApart (N i) k ((q : ℤ) + 1) := fun k hk hap =>
      Set.disjoint_left.1 (hd i i _ _ (.inr hap)) (hAC _ _ hk) (hAC _ _ hA)
    have key : ∀ x : ℤ, (N i : ℤ) ∣ x → -(N i : ℤ) < x → x < 2 * N i → x = 0 ∨ x = N i := by
      rintro x ⟨a, rfl⟩ h1 h2
      have h3 : -1 < a := by nlinarith
      have h4 : a < 2 := by nlinarith
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp
    have hcases : q = 0 ∨ q + 1 = N i := by
      have h4 := hN i
      rcases dvd_of_not_edgesApart (hap 0 (hgate i 0).2.1) with ha | ha | ha <;>
        rcases dvd_of_not_edgesApart (hap 1 (by simpa using (hgate i 0).2.2)) with hb | hb | hb <;>
        rcases key _ ha (by omega) (by omega) with e1 | e1 <;>
        rcases key _ hb (by omega) (by omega) with e2 | e2 <;> omega
    rcases hcases with h0 | h0
    · have hlt0 := inner_lt_of_forall_mem hdir (show T i 0 < s from
        lt_add_of_pos_right _ Real.two_pi_pos) fun r hr => hTmem i 0 r
          ⟨hr.1, hr.2.trans (by simpa [h0] using hq)⟩
      rw [hT, hs] at hlt0
      simp at hlt0
    · have hNq : (q : ℤ) + 1 = N i := by exact_mod_cast h0
      have hlt0 := inner_lt_of_forall_mem hdir hsN fun r hr =>
        hTmem i q r ⟨hq'.le.trans hr.1, h0.symm ▸ hr.2⟩
      rw [hT, hs, show g i (N i) = g i 0 by simpa using hgN i 0] at hlt0
      exact lt_irrefl _ hlt0
  -- the parameters at all whole numbers
  let E : Fin n → ℤ → ℝ := fun i k =>
    T i (k % N i).toNat + (k / N i : ℤ) * (2 * Real.pi)
  have hE : ∀ i k, ∃ (q : ℕ) (z : ℤ), q < N i ∧ k = q + z * N i ∧
      E i k = T i q + z * (2 * Real.pi) ∧ E i (k + 1) = T i (q + 1) + z * (2 * Real.pi) := by
    intro i k
    have h4 : (0 : ℤ) < N i := by have := hN i; omega
    have h1 := Int.emod_nonneg k h4.ne'
    have h2 := Int.emod_lt_of_pos k h4
    have h3 := Int.emod_add_mul_ediv k (N i)
    refine ⟨(k % N i).toNat, k / N i, by omega, by
      rw [Int.toNat_of_nonneg h1, mul_comm]; exact h3.symm, rfl, ?_⟩
    have hk1 : k + 1 = (k % N i + 1) + N i * (k / N i) := by linarith
    rcases lt_or_eq_of_le (show k % N i + 1 ≤ N i by omega) with h5 | h5
    · have e1 : (k + 1) % N i = k % N i + 1 := by
        rw [hk1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) h5]
      have e2 : (k + 1) / N i = k / N i := by
        rw [hk1, Int.add_mul_ediv_left _ _ h4.ne', Int.ediv_eq_zero_of_lt (by omega) h5, zero_add]
      show T i _ + _ = _
      rw [e1, e2, Int.toNat_add h1 zero_le_one]
      rfl
    · have e1 : (k + 1) % N i = 0 := by
        rw [hk1, h5, Int.add_mul_emod_self_left, Int.emod_self]
      have e2 : (k + 1) / N i = k / N i + 1 := by
        rw [hk1, h5, Int.add_mul_ediv_left _ _ h4.ne', Int.ediv_self h4.ne', add_comm]
      show T i _ + _ = _
      rw [e1, e2, show (k % N i).toNat + 1 = N i by omega, hround]
      push_cast
      ring
  have hEA : ∀ i k, ∀ t ∈ Icc (E i k) (E i (k + 1)), L (j₀ i) t ∈ A i (k + 1) := by
    intro i k t ht
    obtain ⟨q, z, -, rfl, e1, e2⟩ := hE i k
    rw [e1, e2] at ht
    have := hTmem i q (t - z * (2 * Real.pi)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [(L.periodic (j₀ i)).sub_int_mul_eq z] at this
    rwa [eq_of_periodic_of_dvd (hAN i) (k := (q : ℤ) + 1)
      (show (N i : ℤ) ∣ (q + z * N i + 1 : ℤ) - (q + 1) from ⟨z, by ring⟩)]
  have hj : Function.Bijective j₀ := by
    refine ⟨fun i i' he => ?_, fun j => ?_⟩
    · have h4 : (0 : ℤ) < N i := by have := hN i; omega
      obtain ⟨z, hz⟩ : ∃ z : ℤ, t₀ i' + z * (2 * Real.pi) ∈
          Icc (T i 0) (T i 0 + 2 * Real.pi) := by
        refine ⟨⌈(T i 0 - t₀ i') / (2 * Real.pi)⌉, ?_⟩
        have h1 := (div_le_iff₀ Real.two_pi_pos).1 (Int.le_ceil ((T i 0 - t₀ i') / (2 * Real.pi)))
        have h2 := Int.ceil_lt_add_one ((T i 0 - t₀ i') / (2 * Real.pi))
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ Real.two_pi_pos] at h2
        constructor <;> linarith
      have hex : ∃ q, t₀ i' + z * (2 * Real.pi) ≤ T i (q + 1) := ⟨N i - 1, by
        rw [show N i - 1 + 1 = N i by omega, hround]; exact hz.2⟩
      have hq' : T i (Nat.find hex) ≤ t₀ i' + z * (2 * Real.pi) := by
        rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
        · rw [h0]; exact hz.1
        · have := not_le.1 (Nat.find_min hex (show Nat.find hex - 1 < _ by omega))
          rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
          exact this.le
      have hA := hTmem i _ _ ⟨hq', Nat.find_spec hex⟩
      rw [he, (L.periodic (j₀ i')).int_mul z, h₀ i'] at hA
      exact (eq_gate_of_mem hAN hAC hd hadj (hgate i' 0).1 (hgate i' 0).2.1 hA).1
    · obtain ⟨i, k, hk⟩ := hcover _ (Knot.Link.apply_mem_carrier L j 0)
      obtain ⟨b, -, -, -, hb⟩ := exists_forward hN hAN hclosed hAC hd hcover hadj hdir hk
      obtain ⟨l, hl⟩ : ∃ l, L j b = g i l := hb.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
      obtain ⟨q, z, -, rfl, -⟩ := hE i l
      have hgl : g i (q + z * N i) = g i q :=
        eq_of_periodic_of_dvd (hgN i) ⟨z, by ring⟩
      exact ⟨i, ((L.injective' j (j₀ i) b (T i q) (by rw [hl, hgl, hT])).1).symm⟩
  refine ⟨Equiv.ofBijective j₀ hj, fun i k => E i (k - 1), fun i => ?_⟩
  refine ⟨fun k => ?_, fun k => ?_, fun k t ht => ?_, fun k => ?_⟩
  · obtain ⟨q, z, -, -, e1, e2⟩ := hE i (k - 1)
    show E i (k - 1) < E i (k + 1 - 1)
    rw [show k + 1 - 1 = k - 1 + 1 by ring, e1, e2]
    linarith [hTlt i q]
  · have h4 : (N i : ℤ) ≠ 0 := by have := hN i; omega
    show E i (k + N i - 1) = E i (k - 1) + 2 * Real.pi
    simp only [E]
    rw [show k + (N i : ℤ) - 1 = k - 1 + N i by ring, Int.add_emod_right,
      Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self h4]
    push_cast
    ring
  · have := hEA i (k - 1) t (by simpa [sub_add_cancel] using ht)
    rw [sub_add_cancel] at this
    exact hAC i k this
  · refine ⟨w i k, (hedge i k).1, (hedge i k).2, fun t ht => hdir i k _ t ?_⟩
    rcases le_total t (E i k) with h | h
    · refine .inl ?_
      have := hEA i (k - 1) t ⟨ht.1, by rwa [sub_add_cancel]⟩
      rwa [sub_add_cancel] at this
    · refine .inr (hEA i k t ⟨h, ?_⟩)
      simpa [show k + 2 - 1 = k + 1 by ring] using ht.2

end FarFloer.HaydenSundberg

end
