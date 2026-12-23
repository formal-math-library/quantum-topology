/-
A Humphries system of meridians and upper circles on the standard surface.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.RingCrossing
import Canon.Bridge.Proofs.Skein.GenusTwo.TwistStable
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem
import Canon.Bridge.Proofs.Surface.SmoothLoop
import Canon.Lemmas.Surface.SmoothLoop
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType
import Canon.Surface.SmoothLoop

/-!
# A standard Humphries system

On the standard surface of genus `g` the curves across the first two holes, the curves between
neighbouring holes and the circles of the upper sheet round the single holes form a Humphries
system.

## Main results

* `WRT.exists_standardHumphriesSystem`: the system.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace WRT

open Canon Canon.StandardSurface Canon.HandlebodyProfile RegularFunction
open _root_.Surface (humphriesIndices humphriesMeets)

/-- **A standard Humphries system.**  Each of its curves is the curve across a hole, the curve
between two neighbouring holes, or the circle of the upper sheet round one hole. -/
theorem exists_standardHumphriesSystem {g : ℕ} (hg : 1 ≤ g) :
    ∃ c : ℕ → Set (HandlebodyProfile.Surface g), _root_.Surface.IsHumphriesSystem g c ∧
      ∀ i ∈ humphriesIndices g, ∃ γ : SimpleClosedCurve (𝓡 2) (HandlebodyProfile.Surface g),
        γ.range = c i ∧ _root_.Surface.IsSmoothLoop (𝓡 2) (c i) ∧
        ((∃ k, ∃ hk : k < g, γ.range = (arcCurve g true hk).range) ∨
          (∃ k, k + 1 < g ∧ γ.range = gapSet g k) ∨
          ∃ k, k < g ∧ γ.range =
            {p | 0 < incl p 2 ∧ sqDist k (k + 1) (plane p) = innerRadius k (k + 1) ^ 2}) := by
  classical
  have hex : ∀ n, ∃ γ : SimpleClosedCurve (𝓡 2) (HandlebodyProfile.Surface g),
      (2 ≤ n → n % 2 = 1 → n / 2 < g → γ.range = gapSet g (n / 2 - 1)) ∧
      (2 ≤ n → n % 2 = 0 → ∀ hk : n / 2 - 1 + 1 ≤ g,
        γ = (isAnnularBand_twistRing (Nat.lt_add_one (n / 2 - 1)) hk).parallel (-(1 / 2))) ∧
      (∀ hk : 1 < g, n = 0 → γ = arcCurve g true hk) ∧
      (n = 1 → γ = arcCurve g true hg) := by
    intro n
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · by_cases h : 1 < g
        · exact ⟨arcCurve g true h, by omega, by omega, fun _ _ => rfl, by omega⟩
        · exact ⟨arcCurve g true hg, by omega, by omega, fun hk => absurd hk h, fun _ => rfl⟩
      · exact ⟨arcCurve g true hg, by omega, by omega, by omega, fun _ => rfl⟩
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · by_cases hk : n / 2 - 1 + 1 ≤ g
      · exact ⟨(isAnnularBand_twistRing (Nat.lt_add_one (n / 2 - 1)) hk).parallel (-(1 / 2)),
          by omega, fun _ _ _ => rfl, by omega, by omega⟩
      · exact ⟨arcCurve g true hg, by omega, fun _ _ h => absurd h hk, by omega, by omega⟩
    · by_cases hk : n / 2 < g
      · obtain ⟨γ, hγ, -⟩ := exists_gapCurve (g := g) (k := n / 2 - 1) (by omega)
        exact ⟨γ, fun _ _ _ => hγ, by omega, by omega, by omega⟩
      · exact ⟨arcCurve g true hg, fun _ _ h => absurd h hk, by omega, by omega, by omega⟩
  choose c hgap hring hzero hone using hex
  have hidx : ∀ n ∈ humphriesIndices g, n ≤ 2 * g ∧ (n = 0 → 1 < g) := fun n hn => by
    unfold _root_.Surface.humphriesIndices at hn
    split_ifs at hn <;> simp at hn <;> omega
  -- the three kinds of curves
  have arc : ∀ n ∈ humphriesIndices g, n < 2 →
      ∃ hk : 1 - n < g, c n = arcCurve g true hk := fun n hn h => by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exact ⟨(hidx 0 hn).2 rfl, hzero 0 ((hidx 0 hn).2 rfl) rfl⟩
    · obtain rfl : n = 1 := by omega
      exact ⟨hg, hone 1 rfl⟩
  have gap : ∀ n ∈ humphriesIndices g, 2 ≤ n → n % 2 = 1 →
      n / 2 - 1 + 1 < g ∧ (c n).range = gapSet g (n / 2 - 1) := fun n hn h h' =>
    ⟨by have := (hidx n hn).1; omega, hgap n h h' (by have := (hidx n hn).1; omega)⟩
  have round : ∀ n ∈ humphriesIndices g, 2 ≤ n → n % 2 = 0 → ∃ hk : n / 2 - 1 + 1 ≤ g,
      c n = (isAnnularBand_twistRing (Nat.lt_add_one (n / 2 - 1)) hk).parallel (-(1 / 2)) :=
    fun n hn h h' =>
      have hk : n / 2 - 1 + 1 ≤ g := by have := (hidx n hn).1; omega
      ⟨hk, hring n h h' hk⟩
  let P : ℕ → ℕ → Prop := fun i j => (humphriesMeets i j →
    (c i).IsTransverse (c j) ∧ ((c i).range ∩ (c j).range).ncard = 1) ∧
    (i ≠ j → ¬humphriesMeets i j → Disjoint (c i).range (c j).range)
  have hsymm : ∀ i j, P i j → P j i := fun i j h => by
    have hc : ∀ {a b}, humphriesMeets a b → humphriesMeets b a := by
      unfold _root_.Surface.humphriesMeets; omega
    exact ⟨fun hm => ⟨(h.1 (hc hm)).1.symm, inter_comm (c i).range _ ▸ (h.1 (hc hm)).2⟩,
      fun hne hn => (h.2 hne.symm fun hm => hn (hc hm)).symm⟩
  have hcast : ∀ {a b : ℕ}, a < b → (a : ℝ) + 1 ≤ b := fun h => by exact_mod_cast h
  have hP : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, P i j := by
    suffices h : ∀ i j, i < j → i ∈ humphriesIndices g → j ∈ humphriesIndices g → P i j by
      intro i hi j hj
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact h i j hij hi hj
      · exact ⟨fun h => by unfold _root_.Surface.humphriesMeets at h; omega,
          fun h => absurd rfl h⟩
      · exact hsymm j i (h j i hij hj hi)
    intro i j hij hi hj
    simp only [P, _root_.Surface.humphriesMeets]
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · obtain ⟨hki, hci⟩ := arc i hi hi2
      rw [hci]
      rcases Nat.lt_or_ge j 2 with hj2 | hj2
      · obtain ⟨hkj, hcj⟩ := arc j hj hj2
        refine ⟨fun h => by omega, fun _ _ => disjoint_left.2 fun p hp hq => ?_⟩
        have e1 := (arcCurve_coord hki hp).1
        have e2 := (arcCurve_coord hkj (hcj ▸ hq)).1
        simp only [holeAbscissa] at e1 e2
        have := hcast (show 1 - j < 1 - i by omega)
        linarith
      rcases Nat.mod_two_eq_zero_or_one j with hj' | hj'
      · obtain ⟨hkj, hcj⟩ := round j hj hj2 hj'
        rw [hcj]
        refine ⟨fun h => ?_, fun _ h => ?_⟩
        · obtain ⟨ht, h1⟩ := crossing_parallel_arcCurve (k := 1 - i)
            (Nat.lt_add_one (j / 2 - 1)) hkj (-(1 / 2)) (by omega) (by omega)
          exact ⟨ht.symm, inter_comm (SimpleClosedCurve.range
            ((isAnnularBand_twistRing (Nat.lt_add_one (j / 2 - 1)) hkj).parallel _)) _ ▸ h1⟩
        · exact (disjoint_parallel_arcCurve (Nat.lt_add_one (j / 2 - 1)) hkj _ hki (by omega)
            true).symm
      · obtain ⟨hkj, hcj⟩ := gap j hj hj2 hj'
        refine ⟨fun h => by omega, fun _ _ => disjoint_left.2 fun p hp hq => ?_⟩
        have e1 := (arcCurve_coord hki hp).1
        obtain ⟨h1, h2⟩ := (hcj.subset hq).2
        simp only [holeAbscissa] at e1 h1 h2
        rcases le_or_gt (1 - i) (j / 2 - 1) with h | h
        · have : ((1 - i : ℕ) : ℝ) ≤ ((j / 2 - 1 : ℕ) : ℝ) := by exact_mod_cast h
          linarith
        · linarith [hcast h]
    · have hj2 : 2 ≤ j := by omega
      rcases Nat.mod_two_eq_zero_or_one i with hi' | hi' <;>
        rcases Nat.mod_two_eq_zero_or_one j with hj' | hj'
      · obtain ⟨hki, hci⟩ := round i hi hi2 hi'
        obtain ⟨hkj, hcj⟩ := round j hj hj2 hj'
        refine ⟨fun h => by omega, fun _ _ => disjoint_left.2 fun p hp hq => ?_⟩
        rw [hci, range_parallel_twistRing (Nat.lt_add_one (i / 2 - 1)) hki] at hp
        rw [hcj, range_parallel_twistRing (Nat.lt_add_one (j / 2 - 1)) hkj] at hq
        have e1 := hp.2
        have e2 := hq.2
        rw [(twistRadius_half _ _).2] at e1 e2
        simp only [sqDist, innerRadius, centreBetween] at e1 e2
        push_cast at e1 e2
        have := hcast (show i / 2 - 1 < j / 2 - 1 by omega)
        set a : ℝ := ↑(i / 2 - 1)
        set b : ℝ := ↑(j / 2 - 1)
        nlinarith [sq_nonneg ((plane p).2), 
          sq_nonneg (((plane p).1 - 3 * (a + 1)) + ((plane p).1 - 3 * (b + 1))),
          mul_le_mul (show (1 : ℝ) ≤ b - a by linarith) (show (1 : ℝ) ≤ b - a by linarith)
            zero_le_one (by linarith)]
      · obtain ⟨hki, hci⟩ := round i hi hi2 hi'
        obtain ⟨hkj, hcj⟩ := gap j hj hj2 hj'
        rw [hci]
        exact ⟨fun h => crossing_parallel_gapCurve
            (Nat.lt_add_one (i / 2 - 1)) hki _ (by omega) hcj,
          fun _ h => disjoint_parallel_gapCurve
            (Nat.lt_add_one (i / 2 - 1)) hki _ (by omega) (by omega) hcj⟩
      · obtain ⟨hki, hci⟩ := gap i hi hi2 hi'
        obtain ⟨hkj, hcj⟩ := round j hj hj2 hj'
        rw [hcj]
        refine ⟨fun h => ?_, fun _ h =>
          (disjoint_parallel_gapCurve
            (Nat.lt_add_one (j / 2 - 1)) hkj _ (by omega) (by omega) hci).symm⟩
        obtain ⟨ht, h1⟩ := crossing_parallel_gapCurve (Nat.lt_add_one (j / 2 - 1)) hkj (-(1 / 2))
          (by omega) hci
        exact ⟨ht.symm, inter_comm (SimpleClosedCurve.range
            ((isAnnularBand_twistRing (Nat.lt_add_one (j / 2 - 1)) hkj).parallel _)) _ ▸ h1⟩
      · obtain ⟨hki, hci⟩ := gap i hi hi2 hi'
        obtain ⟨hkj, hcj⟩ := gap j hj hj2 hj'
        refine ⟨fun h => by omega, fun _ _ => disjoint_left.2 fun p hp hq => ?_⟩
        obtain ⟨h1, h2⟩ := (hci.subset hp).2
        obtain ⟨h3, h4⟩ := (hcj.subset hq).2
        simp only [holeAbscissa] at h1 h2 h3 h4
        linarith [hcast (show i / 2 - 1 < j / 2 - 1 by omega)]
  have : ConnectedSpace (HandlebodyProfile.Surface g) :=
    (StandardSurface.isSurfaceOfType g).connectedSpace
  let T : ClosedOrientedManifold 2 := StandardCollar.surface g
  have : ConnectedSpace T.carrier := (StandardSurface.isSurfaceOfType g).connectedSpace
  refine ⟨fun i => (c i).range, ⟨fun i hi => ⟨?_, ?_⟩, fun i hi j hj h => ?_,
    fun i hi j hj hne h => (hP i hi j hj).2 hne h⟩, fun i hi => ⟨c i, rfl,
      Skein.isSmoothLoop_range_curve (c i), ?_⟩⟩
  · exact (Skein.isSmoothLoop_range_curve (c i)).isSimpleClosedCurve
  · obtain ⟨j, hj, hij⟩ : ∃ j ∈ humphriesIndices g, humphriesMeets i j := by
      refine ⟨if i = 0 then 4 else if i % 2 = 1 then i + 1 else i - 1, ?_, ?_⟩ <;>
      · simp only [_root_.Surface.humphriesIndices, _root_.Surface.humphriesMeets] at hi ⊢
        split_ifs at hi ⊢ <;> simp at hi ⊢ <;> omega
    exact ClosedOrientedManifold.isConnected_compl_of_isTransverse T
      ((hP i hi j hj).1 hij).1 ((hP i hi j hj).1 hij).2
  · exact _root_.Surface.Transversality.crossOnce_of_isTransverse (StandardCollar.orientation g)
      ((hP i hi j hj).1 h).1 ((hP i hi j hj).1 h).2
  · rcases Nat.lt_or_ge i 2 with h | h
    · obtain ⟨hk, e⟩ := arc i hi h
      exact .inl ⟨_, hk, congrArg SimpleClosedCurve.range e⟩
    rcases Nat.mod_two_eq_zero_or_one i with h' | h'
    · obtain ⟨hk, e⟩ := round i hi h h'
      refine .inr (.inr ⟨_, hk, ?_⟩)
      rw [e, range_parallel_twistRing (Nat.lt_add_one (i / 2 - 1)) hk, (twistRadius_half _ _).2]
    · exact .inr (.inl ⟨_, gap i hi h h'⟩)

end WRT

end
