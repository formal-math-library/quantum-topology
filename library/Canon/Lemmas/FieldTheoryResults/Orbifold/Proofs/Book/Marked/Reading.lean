/-
Loops of configurations read a word with a set of the first page at rest.
-/
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Braid.ConfLoop.Discretise
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Section

/-!
# Reading a word out of a set

A loop of configurations is approximated as closely as wanted by a loop that reads a word.  If
its points at the angle `0` are the slots, it is therefore homotopic to the loop of a closed braid
by a homotopy whose points at the angle `0` stay near the slots, out of any closed set that misses
them.

## Main results

* `FieldTheoryResults.Orbifold.exists_close_readsOn`: the approximation.
* `FieldTheoryResults.Orbifold.restHomotopic_strandPos_of_readsOn`: from reading to the closed braid.
* `FieldTheoryResults.Orbifold.readsOn_comp_monotone`: monotone changes of the angle.
* `FieldTheoryResults.Orbifold.exists_restHomotopic_strandPos`: the loop of a closed braid.
-/

open Set Function
open Braid Braid.ClosedBraid
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {A : Type*} {N : ℕ}

/-- **A loop that reads a word, close to a given one.** -/
theorem exists_close_readsOn {π : Equiv.Perm A} {r z : A → ℝ → ℝ} (hc : IsConfLoop π r z)
    (ι : A ≃ Fin N) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : A ≃ Fin N) (w : List (Fin (N - 1) × Bool)) (r' z' : A → ℝ → ℝ),
      IsConfLoop π r' z' ∧ ReadsOn r' z' w e 0 (2 * Real.pi) ∧
        ∀ a θ, |r' a θ - r a θ| < ε ∧ |z' a θ - z a θ| < ε := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : IsEmpty A := ι.isEmpty
    exact ⟨ι, [], r, z, hc, ⟨by positivity, fun θ _ a => isEmptyElim a⟩, fun a => isEmptyElim a⟩
  have : Finite A := Finite.of_equiv _ ι.symm
  obtain ⟨δ, hδ, hsep⟩ := hc.exists_separation
  obtain ⟨m₀, hm₀, hm₀le⟩ := hc.exists_pos_le
  obtain ⟨c, hc0, hcε, hcδ, hcm⟩ :
      ∃ c : ℝ, 0 < c ∧ 2 * c ≤ ε ∧ 2 * c ≤ δ / 2 ∧ 2 * c ≤ m₀ / 2 := by
    refine ⟨min ε (min δ m₀) / 4, by positivity, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left ε (min δ m₀), min_le_right ε (min δ m₀), min_le_left δ m₀,
        min_le_right δ m₀]
  obtain ⟨η, hη, hmod⟩ := hc.exists_modulus hc0
  obtain ⟨m, hm2, hmη⟩ := exists_rounds hη hN
  have hm0 : 0 < m := by omega
  set M := m * N with hM
  set h := 2 * Real.pi / ((M : ℝ) + 2) with hh_def
  have hMr : (M : ℝ) = m * N := by push_cast [hM]; rfl
  have hh : 0 < h := by positivity
  have h2π : h * ((M : ℝ) + 2) = 2 * Real.pi := by rw [hh_def]; field_simp
  -- the samples: the radii are moved a little, so that all are distinct
  let t : ℕ → ℝ := fun k => h * ((k : ℝ) * N + 1)
  obtain ⟨p, hpinj, hp⟩ :=
    exists_injective_close (fun x : Fin m × A => r x.2 (t x.1)) hc0
  let P : ℕ → A → ℝ := fun k a =>
    if hk : k < m then p (⟨k, hk⟩, a) else p (⟨0, hm0⟩, π a)
  let Q : ℕ → A → ℝ := fun k a => if k < m then z a (t k) else z (π a) (t 0)
  have hPlt : ∀ k (hk : k < m) a, P k a = p (⟨k, hk⟩, a) := fun k hk a => dif_pos hk
  have hPm : ∀ a, P m a = P 0 (π a) := fun a => by
    simp only [P, dif_neg (lt_irrefl m), dif_pos hm0]
  have hQm : ∀ a, Q m a = Q 0 (π a) := fun a => by
    simp only [Q, if_neg (lt_irrefl m), if_pos hm0]
  have hP0inj : Injective (P 0) := fun a b hab => by
    rw [hPlt 0 hm0, hPlt 0 hm0] at hab
    exact congrArg Prod.snd (hpinj hab)
  have hPend : ∀ k < m, ∀ a b, a ≠ b → P (k + 1) a ≠ P k b ∧ P (k + 1) a ≠ P (k + 1) b := by
    intro k hk a b hab
    rcases Nat.lt_or_ge (k + 1) m with hlt | hge
    · simp only [P, dif_pos hlt, dif_pos hk, ne_eq, hpinj.eq_iff, Prod.mk.injEq, Fin.mk.injEq]
      exact ⟨fun h => by omega, fun h => hab h.2⟩
    · rw [show k + 1 = m by omega, hPm, hPm, hPlt 0 hm0, hPlt 0 hm0, hPlt k hk]
      simp only [ne_eq, hpinj.eq_iff, Prod.mk.injEq, Fin.mk.injEq]
      exact ⟨fun h => by omega, fun h => hab (π.injective h.2)⟩
  have hnear : ∀ j ≤ m, ∀ a θ, |θ - h * ((j : ℝ) * N + 1)| ≤ h * ((N : ℝ) + 1) →
      |P j a - r a θ| < 2 * c ∧ |Q j a - z a θ| < 2 * c := by
    intro j hj a θ hθ
    have p1 : 0 ≤ h * (N : ℝ) := mul_nonneg hh.le (Nat.cast_nonneg _)
    have close : ∀ {x X u v : ℝ}, |x - X| < c → |u - v| < c → v = X → |x - u| < 2 * c :=
      fun {x X u v} h₁ h₂ e => by
        subst e
        rw [abs_lt] at *
        constructor <;> linarith
    rcases Nat.lt_or_ge j m with hlt | hge
    · have hmod' := hmod a θ (t j) (hθ.trans (by linarith))
      simp only [Q, if_pos hlt, hPlt j hlt]
      exact ⟨close (hp (⟨j, hlt⟩, a)) hmod'.1 rfl,
        by rw [abs_sub_comm]; linarith [hmod'.2]⟩
    · obtain rfl : j = m := le_antisymm hj hge
      have hsh : ∀ f : A → ℝ → ℝ, (∀ a θ, f a (θ + 2 * Real.pi) = f (π a) θ) →
          f a (h * ((M : ℝ) + 3)) = f (π a) (t 0) := fun f hf => by
        rw [← hf]
        congr 1
        simp only [t, Nat.cast_zero, zero_mul, zero_add]
        linarith
      have hmod' := hmod a θ (h * ((M : ℝ) + 3)) (by
        rw [← hMr] at hθ
        rw [abs_le] at *
        constructor <;> linarith [hθ.1, hθ.2])
      rw [hsh r hc.shift_r, hsh z hc.shift_z] at hmod'
      rw [hPm, hPlt 0 hm0]
      simp only [Q, if_neg (lt_irrefl _)]
      exact ⟨close (hp (⟨0, hm0⟩, π a)) hmod'.1 rfl,
        by rw [abs_sub_comm]; linarith [hmod'.2]⟩
  -- the loop through the samples, one strand moving at a time
  let g : (ℕ → A → ℝ) → A → ℝ → ℝ := fun S a => stair h (fun T => roundValue ι S T a) M
  have hends : ∀ S : ℕ → A → ℝ, (∀ a, S m a = S 0 (π a)) → ∀ a,
      (∀ θ ≤ 0, g S a θ = S 0 a) ∧ ∀ θ, 2 * Real.pi ≤ θ → g S a θ = S 0 (π a) := by
    refine fun S hS a => ⟨fun θ hθ => ?_, fun θ hθ => ?_⟩
    · simp only [g]
      rw [stair_of_le hh _ M (hθ.trans hh.le), roundValue_zero]
    · simp only [g]
      rw [stair_of_ge hh _ M (by linarith), hM, roundValue_mul, hS]
  have hagree : ∀ S : ℕ → A → ℝ, (∀ a, S m a = S 0 (π a)) →
      ∀ a, ∀ θ ∈ Icc 0 (2 * Real.pi), monodromyExtend π (g S) a θ = g S a θ :=
    fun S hS a θ hθ => monodromyExtend_of_mem_Icc
      (fun b => by rw [(hends S hS b).2 _ le_rfl, (hends S hS (π b)).1 0 le_rfl]) a hθ
  have hclose : ∀ (S : ℕ → A → ℝ) (F : A → ℝ → ℝ), (∀ a, S m a = S 0 (π a)) →
      (∀ a θ, F a (θ + 2 * Real.pi) = F (π a) θ) →
      (∀ j ≤ m, ∀ a θ, |θ - h * ((j : ℝ) * N + 1)| ≤ h * ((N : ℝ) + 1) → |S j a - F a θ| < 2 * c) →
      ∀ a θ, |monodromyExtend π (g S) a θ - F a θ| < 2 * c := fun S F hS hF hSF a θ => by
    refine forall_of_forall_Ico_single (π := π)
      (P := fun a θ => |monodromyExtend π (g S) a θ - F a θ| < 2 * c)
      (fun a θ => by simp only [monodromyExtend_add_two_pi, hF]) (fun θ hθ a => ?_) θ a
    have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨hθ.1, hθ.2.le⟩
    rw [hagree S hS a θ hθ']
    refine abs_stair_sub_lt hh (f := F a)
      (fun T hT θ' hθ'' => abs_roundValue_sub_lt ι hh hSF (hM ▸ hT) a hθ'') ?_
    rwa [h2π]
  have hsm : ∀ (S : ℕ → A → ℝ), (∀ a, S m a = S 0 (π a)) →
      ∀ a, ContDiff ℝ ∞ (monodromyExtend π (g S) a) := fun S hS =>
    contDiff_monodromyExtend (fun a => contDiff_stair _ _ _) (fun a => S 0 a)
      (fun a => (hends S hS a).1) fun a => (hends S hS a).2
  have hr' := hclose P r hPm hc.shift_r fun j hj a θ hθ => (hnear j hj a θ hθ).1
  have hz' := hclose Q z hQm hc.shift_z fun j hj a θ hθ => (hnear j hj a θ hθ).2
  have hc' : IsConfLoop π (monodromyExtend π (g P)) (monodromyExtend π (g Q)) :=
    (ConfHomotopic.of_close hc hsep (hsm P hPm) (hsm Q hQm)
      (fun a θ => by linarith [hm₀le a θ, (abs_lt.1 (hr' a θ)).1])
      (monodromyExtend_add_two_pi π _) (monodromyExtend_add_two_pi π _)
      (fun a θ => (hr' a θ).trans_le hcδ) (fun a θ => (hz' a θ).trans_le hcδ)).isConfLoop_right
  obtain ⟨e, he⟩ := exists_slots_of_injective ι hP0inj
  obtain ⟨w, hw⟩ := exists_readsOn_stair (X := fun T a => roundValue ι P T a)
    (Y := fun T a => roundValue ι Q T a) hh M e
    (fun a b hab => by
      rw [roundValue_zero, roundValue_zero]
      exact he a b hab)
    (fun T hT => by
      have hmodlt : T % N < N := Nat.mod_lt T hN
      have hk : T / N < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← hM])
      refine ⟨ι.symm ⟨T % N, hmodlt⟩, fun b hb => ?_, fun b hb => ?_⟩
      · have hb' : (ι b : ℕ) ≠ T % N := fun hcon =>
          hb ((Equiv.eq_symm_apply ι).2 (Fin.ext hcon))
        rw [roundValue_succ, if_neg hb', roundValue_succ, if_neg hb']
        exact ⟨rfl, rfl⟩
      · rw [roundValue_succ, if_pos (by simp)]
        have hne := hPend (T / N) hk (ι.symm ⟨T % N, hmodlt⟩) b (Ne.symm hb)
        rcases roundValue_eq_or ι P T b with h1 | h1
        · rw [h1]
          exact hne.1.symm
        · rw [h1]
          exact hne.2.symm)
    (fun θ hθ a b hab hr hz => by
      rw [h2π] at hθ
      exact hab (hc'.inj θ a b (by rw [hagree P hPm a θ hθ, hagree P hPm b θ hθ]; exact hr)
        (by rw [hagree Q hQm a θ hθ, hagree Q hQm b θ hθ]; exact hz)))
  rw [h2π] at hw
  exact ⟨e, w, _, _, hc',
    hw.congr (fun θ hθ a => hagree P hPm a θ hθ) (fun θ hθ a => hagree Q hQm a θ hθ),
    fun a θ => ⟨(hr' a θ).trans_le hcε, (hz' a θ).trans_le hcε⟩⟩

/-- Strands that start in their slots keep their numbers. -/
theorem eq_refl_of_order {n : ℕ} {x : Fin n → ℝ} {e : Fin n ≃ Fin n}
    (he : ∀ a b, e a < e b → x b < x a) (hx : ∀ a b, a < b → x b < x a) : e = Equiv.refl (Fin n) := by
  have hmono : StrictMono e := fun a b hab => by
    rcases lt_trichotomy (e a) (e b) with h | h | h
    · exact h
    · exact absurd (e.injective h) hab.ne
    · exact absurd (he b a h) (not_lt.2 (hx a b hab).le)
  exact Equiv.ext fun a => congrFun
    ((hmono.range_inj strictMono_id).1 (by simp [e.surjective.range_eq])) a

/-- A loop that reads a word from the slots in their order has the permutation of the word. -/
theorem strandPerm_eq_of_readsOn {n : ℕ} {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    {w : List (Fin (n - 1) × Bool)} (hc : IsConfLoop π r z)
    (hread : ReadsOn r z w (Equiv.refl (Fin n)) 0 (2 * Real.pi)) : strandPerm w = π := by
  ext a
  have h1 := ReadsOn.monodromy_eq hc hread a
  have h2 := ReadsOn.monodromy_eq (isConfLoop_strandPos w) (readsOn_strandPos w) a
  rw [Equiv.refl_apply] at h1 h2
  rw [h1, h2]

/-- A loop that reads a word is homotopic to the loop of its closed braid out of a set that the
segments from its points at the angle `0` to the slots miss. -/
theorem restHomotopic_strandPos_of_readsOn {n : ℕ} {S : Set (ℝ × ℝ)} {π : Equiv.Perm (Fin n)}
    {r z : Fin n → ℝ → ℝ} {w : List (Fin (n - 1) × Bool)} (hc : IsConfLoop π r z)
    (hread : ReadsOn r z w (Equiv.refl (Fin n)) 0 (2 * Real.pi))
    (h0 : ∀ k : Fin n, ∀ u ∈ Icc (0 : ℝ) 1,
      ((1 - u) * r k 0 + u * ((n : ℝ) - k.val), (1 - u) * z k 0 + u * 0) ∉ S) :
    RestHomotopic S π r z (fun k θ => (strandPos w k θ).1) (fun k θ => (strandPos w k θ).2) := by
  have hcw := isConfLoop_strandPos w
  rw [strandPerm_eq_of_readsOn hc hread] at hcw
  -- the reparametrised loop of the braid has the pattern of the loop
  obtain ⟨φ, hφ, hφ0, hφ1, hφp⟩ := ReadsOn.exists_reparam hread (readsOn_strandPos w)
  obtain ⟨Φ, hΦ, hΦs, hΦe⟩ := exists_reparam_extension hφ hφ0 hφ1
  have hΦ0 : Φ 0 = 0 := by rw [hΦe 0 ⟨le_rfl, by positivity⟩, hφ0 0 le_rfl]
  have hw0 : ∀ k : Fin n, (strandPos w k 0).1 = n - k.val ∧ (strandPos w k 0).2 = 0 := fun k => by
    simp [strandPos, strand_zero, pagePos]
  have hoff0 : ∀ k, ((strandPos w k 0).1, (strandPos w k 0).2) ∉ S := fun k => by
    simpa [(hw0 k).1, (hw0 k).2] using h0 k 1 ⟨zero_le_one, le_rfl⟩
  have hc'' := hcw.comp_reparam hΦ hΦs
  refine (RestHomotopic.of_pattern hc hc'' (fun θ a b hab => ?_) fun k u hu => ?_).trans
    (RestHomotopic.comp_reparam hcw hoff0 hΦ hΦs hΦ0).symm
  · refine forall_of_forall_Ico (π := π) (P := fun a b θ =>
      0 < (r a θ - r b θ) * ((strandPos w a (Φ θ)).1 - (strandPos w b (Φ θ)).1) ∨
      0 < (z a θ - z b θ) * ((strandPos w a (Φ θ)).2 - (strandPos w b (Φ θ)).2))
      (fun a b θ => ?_) (fun θ hθ a b hab => ?_) θ a b hab
    · simp only [hc.shift_r, hc.shift_z, hc''.shift_r, hc''.shift_z]
    · have := hφp θ ⟨hθ.1, hθ.2.le⟩ a b hab
      rw [← hΦe θ hθ] at this
      exact this
  · rw [hΦ0, (hw0 k).1, (hw0 k).2]
    exact h0 k u hu

/-- A monotone change of the angle does not change the word that is read. -/
theorem readsOn_comp_monotone {r z r' z' : A → ℝ → ℝ} {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφm : Monotone φ) (hr : ∀ a θ, r' a θ = r a (φ θ)) (hz : ∀ a θ, z' a θ = z a (φ θ)) :
    ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β : ℝ}, α < β →
      ReadsOn r z w e (φ α) (φ β) → ReadsOn r' z' w e α β
  | [], e, α, β, hab, h =>
    ⟨hab, fun θ hθ a b h' => by rw [hr, hr]; exact h.2 _ ⟨hφm hθ.1, hφm hθ.2⟩ a b h'⟩
  | l :: w, e, α, β, hab, ⟨t, s, h1, h2, h3, h4, h5, h6⟩ => by
    obtain ⟨t', ht', rfl⟩ := intermediate_value_Icc hab.le hφc.continuousOn
      ⟨h1.le, (h2.trans h3).le⟩
    obtain ⟨s', hs', rfl⟩ := intermediate_value_Icc ht'.2 hφc.continuousOn ⟨h2.le, h3.le⟩
    have lt : ∀ {x y : ℝ}, φ x < φ y → x < y := fun h => hφm.reflect_lt h
    refine ⟨t', s', lt h1, lt h2, lt h3, fun θ hθ a b h' => ?_, fun θ hθ => ?_,
      readsOn_comp_monotone hφc hφm hr hz (lt h3) h6⟩
    · rw [hr, hr]
      exact h4 _ ⟨hφm hθ.1, hφm hθ.2⟩ a b h'
    · simp only [hr, hz]
      exact h5 _ ⟨hφm hθ.1, hφm hθ.2⟩

/-- **The loop of a closed braid.**  A loop of configurations that starts in the slots is homotopic
to the loop of the closed braid of a word, with the points at the angle `0` out of a closed set
that misses the slots. -/
theorem exists_restHomotopic_strandPos {n : ℕ} {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (hc : IsConfLoop π r z)
    (h0 : ∀ k, (r k 0, z k 0) = pagePos n (k.val : ℂ))
    (hoff : ∀ k : Fin n, pagePos n (k.val : ℂ) ∉ S) :
    ∃ w : List (Fin (n - 1) × Bool), strandPerm w = π ∧ RestHomotopic S π r z
      (fun k θ => (strandPos w k θ).1) (fun k θ => (strandPos w k θ).2) := by
  obtain ⟨δ, hδ, hsep⟩ := hc.exists_separation
  have hdS : ∀ k : Fin n, ∃ d > 0, Metric.ball (pagePos n (k.val : ℂ)) d ⊆ Sᶜ :=
    fun k => Metric.isOpen_iff.1 hS.isOpen_compl _ (hoff k)
  choose d hd hball using hdS
  obtain ⟨d₀, hd₀, hd₀le⟩ := exists_pos_le_of_finite d hd
  obtain ⟨ε, hε, hεd, hεδ, hε2⟩ : ∃ ε > 0, ε ≤ d₀ ∧ ε ≤ δ / 2 ∧ ε ≤ 1 / 2 :=
    ⟨min d₀ (min (δ / 2) (1 / 2)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨e, w, r', z', hc', hread, hclose⟩ := exists_close_readsOn hc (Equiv.refl _) hε
  have hrk : ∀ k : Fin n, r k 0 = n - k.val ∧ z k 0 = 0 := fun k => by
    have h := h0 k
    simp only [pagePos, Complex.natCast_re, Complex.natCast_im, neg_zero, Prod.mk.injEq] at h
    exact h
  -- segments near the slots miss `S`
  have hnear : ∀ (k : Fin n) (x y : ℝ), |x - r k 0| < ε → |y - z k 0| < ε → (x, y) ∉ S := by
    intro k x y hx hy
    refine hball k ?_
    rw [Metric.mem_ball, ← h0 k, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (hx.trans_le (hεd.trans (hd₀le k))) (hy.trans_le (hεd.trans (hd₀le k)))
  have habs : ∀ {x X u : ℝ}, u ∈ Icc (0 : ℝ) 1 → |x - X| < ε → |(1 - u) * X + u * x - X| < ε :=
    fun {x X u} hu hx => by
      rw [show (1 - u) * X + u * x - X = u * (x - X) by ring, abs_mul, abs_of_nonneg hu.1]
      nlinarith [abs_nonneg (x - X), hu.2]
  -- the order at the angle `0`
  obtain rfl : e = Equiv.refl (Fin n) :=
    eq_refl_of_order (x := fun a => r' a 0) hread.idle_start fun a b hab => by
      have h1 : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast hab
      linarith [(abs_lt.1 (hclose a 0).1).1, (abs_lt.1 (hclose b 0).1).2, (hrk a).1, (hrk b).1]
  refine ⟨w, strandPerm_eq_of_readsOn hc' hread,
    (RestHomotopic.of_pattern hc hc' (fun θ a b hab => ?_) fun a u hu =>
      hnear a _ _ (habs hu (hclose a 0).1) (habs hu (hclose a 0).2)).trans
    (restHomotopic_strandPos_of_readsOn hc' hread fun k u hu => hnear k _ _ ?_ ?_)⟩
  · have key : ∀ x y ea eb : ℝ, δ ≤ |x| → |ea| < ε → |eb| < ε → y = x + ea - eb → 0 < x * y := by
      intro x y ea eb hx hea heb hy
      have h1 := abs_lt.1 hea
      have h2 := abs_lt.1 heb
      rcases abs_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg hx2 (by linarith)
    rcases hsep θ a b hab with h | h
    · exact Or.inl (key _ _ (r' a θ - r a θ) (r' b θ - r b θ) h (hclose a θ).1 (hclose b θ).1
        (by ring))
    · exact Or.inr (key _ _ (z' a θ - z a θ) (z' b θ - z b θ) h (hclose a θ).2 (hclose b θ).2
        (by ring))
  · rw [← (hrk k).1]
    have := habs (u := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (hclose k 0).1
    convert this using 2
    ring
  · rw [(hrk k).2]
    have := habs (u := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (hclose k 0).2
    rw [(hrk k).2] at this
    convert this using 2
    ring

end FieldTheoryResults.Orbifold

end
