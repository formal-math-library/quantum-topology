/-
Two families of closed curves whose double points lie outside the unit disc and agree there.
-/
import Canon.Diagram.Plane
import Canon.Diagram.PlaneIsotopy
import Canon.Lemmas.Analysis.ArcInverse
import Canon.Lemmas.Analysis.SignedZeroCount
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscArcs

/-!
# Matching families of curves across a disc

Two families of closed curves agree near the points at which they are outside the open unit disc,
cross the circle transversally and have their double points outside the closed disc.  Inside the
disc they are systems of disjoint chords with the same ends, so a motion with compact support in
the disc carries the chords of the first onto those of the second, and the curves then differ by
changes of parameter that fix everything outside.

## Main results

* `Diagram.ChordData.exists_chord`: the chord through an inner point.
* `Diagram.ChordData.exists_motion`: the motion and the changes of parameter.
-/

open Complex Set Filter Function Metric
open scoped Topology ContDiff Manifold

noncomputable section

namespace Diagram

variable {k : ℕ}

/-- The two families agree near their points outside the open disc, have their double points
outside the closed disc and cross the circle transversally; every curve leaves the disc. -/
structure ChordData (U V : Fin k → ℝ → ℂ) : Prop where
  /-- The first family is smooth. -/
  contDiff_left : ∀ i, ContDiff ℝ ∞ (U i)
  /-- The second family is smooth. -/
  contDiff_right : ∀ i, ContDiff ℝ ∞ (V i)
  /-- The first family is periodic. -/
  periodic_left : ∀ i, Periodic (U i) (2 * Real.pi)
  /-- The second family is periodic. -/
  periodic_right : ∀ i, Periodic (V i) (2 * Real.pi)
  /-- The first family is immersed. -/
  immersed_left : ∀ i t, deriv (U i) t ≠ 0
  /-- The second family is immersed. -/
  immersed_right : ∀ i t, deriv (V i) t ≠ 0
  /-- The double points of the first family lie outside. -/
  double_left : ∀ i j s t, U i s = U j t → SameParam i j s t ∨ 1 < ‖U i s‖
  /-- The double points of the second family lie outside. -/
  double_right : ∀ i j s t, V i s = V j t → SameParam i j s t ∨ 1 < ‖V i s‖
  /-- Outside they agree. -/
  agree : ∀ i t, 1 ≤ ‖U i t‖ ∨ 1 ≤ ‖V i t‖ → U i =ᶠ[𝓝 t] V i
  /-- Every curve leaves the disc. -/
  leaves : ∀ i, ∃ t, 1 < ‖U i t‖
  /-- The circle is crossed transversally. -/
  transverse : ∀ i t, ‖U i t‖ = 1 → deriv (fun x => normSq (U i x)) t ≠ 0

namespace ChordData

variable {U V : Fin k → ℝ → ℂ}

/-- An open interval of inner parameters between two parameters on the circle. -/
def IsChord (U : Fin k → ℝ → ℂ) (i : Fin k) (a b : ℝ) : Prop :=
  a < b ∧ ‖U i a‖ = 1 ∧ ‖U i b‖ = 1 ∧ ∀ t ∈ Ioo a b, ‖U i t‖ < 1

variable (h : ChordData U V)
include h

/-- Shifting an agreement by a period. -/
theorem agree_shift {i : Fin k} {t : ℝ} (n : ℤ) (ht : U i =ᶠ[𝓝 t] V i) :
    U i =ᶠ[𝓝 (t + n * (2 * Real.pi))] V i := by
  have hlim : Tendsto (fun s : ℝ => s - n * (2 * Real.pi)) (𝓝 (t + n * (2 * Real.pi))) (𝓝 t) :=
    (continuous_id.sub continuous_const).tendsto' _ _ (by simp)
  filter_upwards [hlim.eventually ht] with s hs
  rwa [((h.periodic_left i).int_mul n).sub_eq, ((h.periodic_right i).int_mul n).sub_eq] at hs

/-- Both families are inside at the same parameters. -/
theorem norm_right_lt_iff (i : Fin k) (t : ℝ) : ‖V i t‖ < 1 ↔ ‖U i t‖ < 1 := by
  constructor <;> intro h1 <;> by_contra h2
  · rw [(h.agree i t (Or.inl (not_lt.1 h2))).eq_of_nhds] at h2
    exact h2 h1
  · rw [← (h.agree i t (Or.inr (not_lt.1 h2))).eq_of_nhds] at h2
    exact h2 h1

/-- Through every inner parameter runs a chord. -/
theorem exists_chord {i : Fin k} {t : ℝ} (ht : ‖U i t‖ < 1) :
    ∃ a b, IsChord U i a b ∧ t ∈ Ioo a b := by
  have hc : Continuous fun s => ‖U i s‖ := (h.contDiff_left i).continuous.norm
  obtain ⟨t₀, ht₀⟩ := h.leaves i
  have hπ := Real.two_pi_pos
  have hper : ∀ n : ℤ, ‖U i (t₀ + n * (2 * Real.pi))‖ = ‖U i t₀‖ := fun n =>
    congrArg norm ((h.periodic_left i).int_mul n t₀)
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hπ t₀ t
  rw [zsmul_eq_mul] at hn
  have hout : 1 ≤ ‖U i (t₀ + n * (2 * Real.pi))‖ := by rw [hper]; exact ht₀.le
  have hout' : 1 ≤ ‖U i (t₀ + (n - 1 : ℤ) * (2 * Real.pi))‖ := by rw [hper]; exact ht₀.le
  obtain ⟨b, ⟨hb, hb1⟩, hbmin⟩ := (isCompact_Icc (a := t)
      (b := t₀ + n * (2 * Real.pi))).of_isClosed_subset
    (isClosed_Icc.inter (isClosed_Ici.preimage hc)) inter_subset_left |>.exists_isLeast
    ⟨_, ⟨hn.1, le_rfl⟩, hout⟩
  obtain ⟨a, ⟨ha, ha1⟩, hamax⟩ := (isCompact_Icc (a := t₀ + (n - 1 : ℤ) * (2 * Real.pi))
      (b := t)).of_isClosed_subset
    (isClosed_Icc.inter (isClosed_Ici.preimage hc)) inter_subset_left |>.exists_isGreatest
    ⟨_, ⟨le_rfl, by push_cast; linarith [hn.2]⟩, hout'⟩
  have hat : a < t := ha.2.lt_of_ne fun he => absurd (he ▸ ha1 : 1 ≤ ‖U i t‖) (not_le.2 ht)
  have htb : t < b := hb.1.lt_of_ne fun he => absurd (he ▸ hb1 : 1 ≤ ‖U i t‖) (not_le.2 ht)
  have hin : ∀ s ∈ Ioo a b, ‖U i s‖ < 1 := by
    intro s hs
    by_contra hs1
    rcases le_or_gt t s with hts | hts
    · exact absurd (hbmin ⟨⟨hts, hs.2.le.trans hb.2⟩, not_lt.1 hs1⟩) (not_le.2 hs.2)
    · exact absurd (hamax ⟨⟨ha.1.trans hs.1.le, hts.le⟩, not_lt.1 hs1⟩) (not_le.2 hs.1)
  have hend : ∀ c ∈ closure (Ioo a b), ‖U i c‖ ≤ 1 := fun c hc' =>
    le_on_closure (fun s hs => (hin s hs).le) hc.continuousOn continuousOn_const hc'
  rw [closure_Ioo (hat.trans htb).ne] at hend
  exact ⟨a, b, ⟨hat.trans htb, le_antisymm (hend a (left_mem_Icc.2 (hat.trans htb).le)) ha1,
    le_antisymm (hend b (right_mem_Icc.2 (hat.trans htb).le)) hb1, hin⟩, hat, htb⟩

/-- A chord is shorter than a period. -/
theorem lt_two_pi {i : Fin k} {a b : ℝ} (hab : IsChord U i a b) : b - a < 2 * Real.pi := by
  obtain ⟨t₀, ht₀⟩ := h.leaves i
  by_contra hle
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t₀ a
  rw [zsmul_eq_mul] at hn
  have e : ‖U i (t₀ + n * (2 * Real.pi))‖ = ‖U i t₀‖ :=
    congrArg norm ((h.periodic_left i).int_mul n t₀)
  rcases hn.1.eq_or_lt with h1 | h1
  · rw [← h1, hab.2.1] at e
    linarith
  · linarith [hab.2.2.2 _ ⟨h1, by linarith [hn.2]⟩]

omit h in
/-- Two chords with a common inner parameter are one. -/
theorem IsChord.unique {i : Fin k} {a b a' b' t : ℝ} (h₁ : IsChord U i a b)
    (h₂ : IsChord U i a' b') (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo a' b') : a = a' ∧ b = b' := by
  constructor
  · rcases lt_trichotomy a a' with hl | hl | hl
    · linarith [h₁.2.2.2 a' ⟨hl, ht'.1.trans ht.2⟩, h₂.2.1]
    · exact hl
    · linarith [h₂.2.2.2 a ⟨hl, ht.1.trans ht'.2⟩, h₁.2.1]
  · rcases lt_trichotomy b b' with hl | hl | hl
    · linarith [h₂.2.2.2 b ⟨ht'.1.trans ht.2, hl⟩, h₁.2.2.1]
    · exact hl
    · linarith [h₁.2.2.2 b' ⟨ht.1.trans ht'.2, hl⟩, h₂.2.2.1]

/-- Two closed chords with a common point are one. -/
theorem chord_unique {i : Fin k} {a b a' b' t : ℝ} (h₁ : IsChord U i a b)
    (h₂ : IsChord U i a' b') (ht : t ∈ Icc a b) (ht' : t ∈ Icc a' b') : a = a' ∧ b = b' := by
  have hd : ∀ {c : ℝ}, ‖U i c‖ = 1 → deriv (fun x => normSq (U i x) - 1) c ≠ 0 := fun hc => by
    rw [deriv_sub_const]
    exact h.transverse i _ hc
  -- the function is negative on one side only of a point on the circle
  have hside : ∀ {c : ℝ}, ‖U i c‖ = 1 →
      ¬ ((∀ᶠ s in 𝓝[<] c, ‖U i s‖ < 1) ∧ ∀ᶠ s in 𝓝[>] c, ‖U i s‖ < 1) := by
    rintro c hc ⟨hl, hr⟩
    have h0 : normSq (U i c) - 1 = 0 := by rw [normSq_eq_norm_sq, hc]; ring
    obtain ⟨hsl, hsr⟩ := SignedZeroCount.eventually_sign (g := fun x => normSq (U i x) - 1) h0
      (hd hc)
    obtain ⟨s, hs, hs1⟩ := (hsl.and hl).exists
    obtain ⟨u, hu, hu1⟩ := (hsr.and hr).exists
    have hneg : ∀ {x : ℝ}, ‖U i x‖ < 1 → ¬ 0 < normSq (U i x) - 1 := fun {x} hx => by
      rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg (U i x)]
    rcases lt_or_gt_of_ne (hd hc) with hn | hp
    · exact hneg hs1 (hs.1.2 hn)
    · exact hneg hu1 (hu.1.2 hp)
  have hleft : ∀ {a₀ b₀ : ℝ}, IsChord U i a₀ b₀ → ∀ᶠ s in 𝓝[>] a₀, ‖U i s‖ < 1 :=
    fun hab => eventually_of_mem (Ioo_mem_nhdsGT hab.1) hab.2.2.2
  have hright : ∀ {a₀ b₀ : ℝ}, IsChord U i a₀ b₀ → ∀ᶠ s in 𝓝[<] b₀, ‖U i s‖ < 1 :=
    fun hab => eventually_of_mem (Ioo_mem_nhdsLT hab.1) hab.2.2.2
  rcases ht.1.eq_or_lt with e1 | e1 <;> rcases ht'.1.eq_or_lt with e2 | e2
  · obtain rfl : a = a' := e1.trans e2.symm
    have hm : a < min b b' := lt_min h₁.1 h₂.1
    exact h₁.unique h₂ (t := (a + min b b') / 2)
      ⟨by linarith, by linarith [min_le_left b b']⟩ ⟨by linarith, by linarith [min_le_right b b']⟩
  · rcases ht'.2.eq_or_lt with e3 | e3
    · obtain rfl : a = b' := e1.trans e3
      exact (hside h₁.2.1 ⟨hright h₂, hleft h₁⟩).elim
    · linarith [h₂.2.2.2 t ⟨e2, e3⟩, e1 ▸ h₁.2.1]
  · rcases ht.2.eq_or_lt with e3 | e3
    · obtain rfl : a' = b := e2.trans e3
      exact (hside h₂.2.1 ⟨hright h₁, hleft h₂⟩).elim
    · linarith [h₁.2.2.2 t ⟨e1, e3⟩, e2 ▸ h₂.2.1]
  · rcases ht.2.eq_or_lt with e3 | e3 <;> rcases ht'.2.eq_or_lt with e4 | e4
    · obtain rfl : b = b' := e3.symm.trans e4
      have hm : max a a' < b := max_lt h₁.1 h₂.1
      exact h₁.unique h₂ (t := (max a a' + b) / 2)
        ⟨by linarith [le_max_left a a'], by linarith⟩
        ⟨by linarith [le_max_right a a'], by linarith⟩
    · linarith [h₂.2.2.2 t ⟨e2, e4⟩, e3 ▸ h₁.2.2.1]
    · linarith [h₁.2.2.2 t ⟨e1, e3⟩, e4 ▸ h₂.2.2.1]
    · exact h₁.unique h₂ ⟨e1, e3⟩ ⟨e2, e4⟩

/-- A translate of a chord is a chord. -/
theorem chord_shift {i : Fin k} {a b : ℝ} (hab : IsChord U i a b) (n : ℤ) :
    IsChord U i (a + n * (2 * Real.pi)) (b + n * (2 * Real.pi)) := by
  have hp : ∀ s, U i (s + n * (2 * Real.pi)) = U i s := (h.periodic_left i).int_mul n
  refine ⟨by linarith [hab.1], by rw [hp]; exact hab.2.1, by rw [hp]; exact hab.2.2.1,
    fun s hs => ?_⟩
  rw [← sub_add_cancel s (n * (2 * Real.pi)), hp]
  exact hab.2.2.2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The first end of a chord, taken in one period, is one of finitely many parameters. -/
theorem finite_starts :
    {c : Fin k × ℝ | c.2 ∈ Icc 0 (2 * Real.pi) ∧ ∃ b, IsChord U c.1 c.2 b}.Finite := by
  have hz : ∀ i, {s ∈ Icc (0 : ℝ) (2 * Real.pi) | normSq (U i s) - 1 = 0}.Finite := fun i => by
    refine SignedZeroCount.finite_zeros (g := fun s => normSq (U i s) - 1) ?_ fun s _ hs => ?_
    · exact ((continuous_normSq.comp (h.contDiff_left i).continuous).sub
        continuous_const).continuousOn
    · rw [deriv_sub_const]
      refine h.transverse i s ?_
      rw [normSq_eq_norm_sq] at hs
      nlinarith [norm_nonneg (U i s)]
  refine ((finite_univ (α := Fin k)).biUnion fun i _ => (hz i).image (Prod.mk i)).subset ?_
  rintro ⟨i, s⟩ ⟨hs, b, hb⟩
  exact mem_biUnion (mem_univ i) ⟨s, ⟨hs, by rw [normSq_eq_norm_sq, hb.2.1]; ring⟩, rfl⟩

/-- **The chords are matched.**  A motion with compact support in the open disc carries each
curve of the first family onto the curve of the second with the same number, up to a change of
parameter that fixes the parameters outside the disc. -/
theorem exists_motion :
    ∃ (T : Canon.LinkMotion 𝓘(ℝ, ℂ) ℂ) (K : Set ℂ) (χ : Fin k → ℝ → ℝ),
      IsCompact K ∧ K ⊆ ball 0 1 ∧ (∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧
      (∀ i, IsCircleReparam (χ i)) ∧ (∀ i t, T.toFun 1 (U i t) = V i (χ i t)) ∧
      ∀ i t, 1 ≤ ‖U i t‖ → χ i t = t := by
  classical
  have hπ := Real.two_pi_pos
  -- the chords
  set S := {c : Fin k × ℝ | c.2 ∈ Ico 0 (2 * Real.pi) ∧ ∃ b, IsChord U c.1 c.2 b}
  have hS : S.Finite := h.finite_starts.subset fun c hc => ⟨Ico_subset_Icc_self hc.1, hc.2⟩
  have := hS.fintype
  set e := (Fintype.equivFin S).symm
  set st : Fin (Fintype.card S) → ℝ := fun j => (e j).1.2 with hst
  set cp : Fin (Fintype.card S) → Fin k := fun j => (e j).1.1 with hcp
  choose en hen using fun j => (e j).2.2
  change ∀ j, IsChord U (cp j) (st j) (en j) at hen
  set r : Fin (Fintype.card S) → ℝ → ℝ := fun j s => st j + s * (en j - st j) with hr
  set u : Fin (Fintype.card S) → ℝ → ℂ := fun j s => U (cp j) (r j s)
  set v : Fin (Fintype.card S) → ℝ → ℂ := fun j s => V (cp j) (r j s)
  have hlen : ∀ j, 0 < en j - st j := fun j => sub_pos.2 (hen j).1
  have hrIcc : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, r j s ∈ Icc (st j) (en j) := fun j s hs =>
    ⟨by simp only [hr]; nlinarith [hs.1, hlen j], by simp only [hr]; nlinarith [hs.2, hlen j]⟩
  have hrIoo : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, r j s ∈ Ioo (st j) (en j) := fun j s hs =>
    ⟨by simp only [hr]; nlinarith [hs.1, hlen j], by simp only [hr]; nlinarith [hs.2, hlen j]⟩
  have hends : ∀ j, U (cp j) (st j) = V (cp j) (st j) ∧ U (cp j) (en j) = V (cp j) (en j) :=
    fun j => ⟨(h.agree _ _ (Or.inl (hen j).2.1.ge)).eq_of_nhds,
      (h.agree _ _ (Or.inl (hen j).2.2.1.ge)).eq_of_nhds⟩
  have hclosed : ∀ j, ∀ t ∈ Icc (st j) (en j), ‖U (cp j) t‖ ≤ 1 ∧ ‖V (cp j) t‖ ≤ 1 := by
    intro j t ht
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1, ← (hends j).1, (hen j).2.1]
      exact ⟨le_rfl, le_rfl⟩
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2, ← (hends j).2, (hen j).2.2.1]
      exact ⟨le_rfl, le_rfl⟩
    exact ⟨((hen j).2.2.2 t ⟨h1, h2⟩).le,
      ((h.norm_right_lt_iff _ t).2 ((hen j).2.2.2 t ⟨h1, h2⟩)).le⟩
  -- both families of chords are injective and disjoint
  have hinj : ∀ (W : Fin k → ℝ → ℂ), (W = U ∨ W = V) → ∀ j j', ∀ t ∈ Icc (st j) (en j),
      ∀ t' ∈ Icc (st j') (en j'), W (cp j) t = W (cp j') t' → j = j' ∧ t = t' := by
    intro W hW j j' t ht t' ht' heq
    have hsame : SameParam (cp j) (cp j') t t' := by
      rcases hW with rfl | rfl
      · exact (h.double_left _ _ _ _ heq).resolve_right (not_lt.2 (hclosed j t ht).1)
      · exact (h.double_right _ _ _ _ heq).resolve_right (not_lt.2 (hclosed j t ht).2)
    obtain ⟨hc, n, hn⟩ := hsame
    have hshift := h.chord_shift (hen j') n
    rw [← hc] at hshift
    obtain ⟨e1, -⟩ := h.chord_unique (hen j) hshift ht
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    have hn0 : n = 0 := by
      have a1 := (e j).2.1
      have a2 := (e j').2.1
      change st j ∈ Ico 0 (2 * Real.pi) at a1
      change st j' ∈ Ico 0 (2 * Real.pi) at a2
      have h1 : (n : ℝ) < 1 := by nlinarith [a1.2, a2.1]
      have h2 : (-1 : ℝ) < n := by nlinarith [a1.1, a2.2]
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    subst hn0
    simp only [Int.cast_zero, zero_mul, add_zero] at hn e1
    exact ⟨e.injective (Subtype.ext (Prod.ext hc e1)), sub_eq_zero.1 hn⟩
  have harc : ∀ (W : Fin k → ℝ → ℂ), (W = U ∨ W = V) → ∀ j,
      Canon.PlaneCurves.IsSmoothDiscArc fun s => W (cp j) (r j s) := by
    intro W hW j
    have hsm : ContDiff ℝ ∞ (W (cp j)) := by
      rcases hW with rfl | rfl
      exacts [h.contDiff_left _, h.contDiff_right _]
    have hagree : ∀ t, ‖U (cp j) t‖ = 1 → W (cp j) =ᶠ[𝓝 t] U (cp j) := fun t ht => by
      rcases hW with rfl | rfl
      exacts [EventuallyEq.rfl, (h.agree _ t (Or.inl ht.ge)).symm]
    have hne : ∀ t, deriv (W (cp j)) t ≠ 0 := by
      rcases hW with rfl | rfl
      exacts [h.immersed_left _, h.immersed_right _]
    have hrd : ∀ s, HasDerivAt (r j) (en j - st j) s := fun s => by
      simpa [hr] using ((hasDerivAt_id s).mul_const (en j - st j)).const_add (st j)
    have hr0 : r j 0 = st j := by simp [hr]
    have hr1 : r j 1 = en j := by simp [hr]
    refine ⟨⟨(hsm.continuous.comp (by fun_prop)).continuousOn, fun s hs s' hs' he => ?_, ?_, ?_,
      fun s hs => ?_⟩, ⟨univ, isOpen_univ, subset_univ _, ?_⟩, fun s _ => ?_, fun s hs => ?_⟩
    · have := (hinj W hW j j _ (hrIcc j s hs) _ (hrIcc j s' hs') he).2
      simp only [hr, add_right_inj, mul_eq_mul_right_iff] at this
      exact this.resolve_right (hlen j).ne'
    · show ‖W (cp j) (r j 0)‖ = 1
      rw [hr0, (hagree _ (hen j).2.1).eq_of_nhds, (hen j).2.1]
    · show ‖W (cp j) (r j 1)‖ = 1
      rw [hr1, (hagree _ (hen j).2.2.1).eq_of_nhds, (hen j).2.2.1]
    · rw [mem_ball_zero_iff]
      rcases hW with rfl | rfl
      · exact (hen j).2.2.2 _ (hrIoo j s hs)
      · exact (h.norm_right_lt_iff _ _).2 ((hen j).2.2.2 _ (hrIoo j s hs))
    · exact (hsm.comp (by fun_prop)).contDiffOn
    · rw [show deriv (fun x => W (cp j) (r j x)) s = _ from
        (HasDerivAt.scomp s ((hsm.differentiable (by simp) _).hasDerivAt) (hrd s)).deriv]
      exact smul_ne_zero (hlen j).ne' (hne _)
    · have hon : ‖U (cp j) (r j s)‖ = 1 := by
        rcases hs with rfl | rfl
        · rw [hr0, (hen j).2.1]
        · rw [hr1, (hen j).2.2.1]
      have hU : DifferentiableAt ℝ (fun x => normSq (U (cp j) x)) (r j s) :=
        differentiableAt_of_deriv_ne_zero (h.transverse _ _ hon)
      have e1 : (fun x => normSq (W (cp j) (r j x))) =ᶠ[𝓝 s]
          fun x => normSq (U (cp j) (r j x)) :=
        ((hrd s).continuousAt.eventually (hagree _ hon)).mono fun x hx => by simp only [hx]
      rw [e1.deriv_eq, show deriv (fun x => normSq (U (cp j) (r j x))) s = _ from
        (hU.hasDerivAt.scomp s (hrd s)).deriv]
      exact smul_ne_zero (hlen j).ne' (h.transverse _ _ hon)
  -- away from a smaller disc the chords are the same
  set Z : Fin k → Set ℝ := fun i =>
    Icc 0 (2 * Real.pi) ∩ {t | U i =ᶠ[𝓝 t] V i}ᶜ with hZdef
  have hZ : ∀ i, IsCompact (Z i) := fun i =>
    isCompact_Icc.inter_right isOpen_setOfPred_eventually_nhds.isClosed_compl
  set M := ⋃ i, U i '' Z i ∪ V i '' Z i
  have hM : IsClosed M := isClosed_iUnion_of_finite fun i =>
    (((hZ i).image (h.contDiff_left i).continuous).union
      ((hZ i).image (h.contDiff_right i).continuous)).isClosed
  have hMball : M ⊆ ball 0 1 := by
    refine iUnion_subset fun i => union_subset ?_ ?_ <;> rintro _ ⟨t, ⟨-, ht⟩, rfl⟩ <;>
      rw [mem_ball_zero_iff] <;> by_contra h1
    · exact ht (h.agree i t (Or.inl (not_lt.1 h1)))
    · exact ht (h.agree i t (Or.inr (not_lt.1 h1)))
  obtain ⟨ρ, hρ, hMρ⟩ := exists_lt_subset_ball hM hMball
  have hfar : ∀ i t, ρ < ‖U i t‖ ∨ ρ < ‖V i t‖ → U i =ᶠ[𝓝 t] V i := by
    intro i t ht
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hπ t 0
    rw [zsmul_eq_mul, zero_add] at hn
    by_contra hne
    have hmem : t + n * (2 * Real.pi) ∈ Z i := ⟨Ico_subset_Icc_self hn, fun hev => hne <| by
      have := h.agree_shift (-n) hev
      rwa [Int.cast_neg, neg_mul, add_neg_cancel_right] at this⟩
    have e1 : U i (t + n * (2 * Real.pi)) = U i t := (h.periodic_left i).int_mul n t
    have e2 : V i (t + n * (2 * Real.pi)) = V i t := (h.periodic_right i).int_mul n t
    have m1 := hMρ (mem_iUnion.2 ⟨i, Or.inl ⟨_, hmem, rfl⟩⟩)
    have m2 := hMρ (mem_iUnion.2 ⟨i, Or.inr ⟨_, hmem, rfl⟩⟩)
    rw [e1, mem_ball_zero_iff] at m1
    rw [e2, mem_ball_zero_iff] at m2
    rcases ht with ht | ht <;> linarith
  obtain ⟨T, K, hK, hKball, hfix, hT⟩ := Canon.PlaneCurves.exists_motion_discArcs
    (u := u) (v := v) (harc U (Or.inl rfl)) (harc V (Or.inr rfl))
    (fun j j' hjj => Set.disjoint_left.2 <| by
      rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
      exact hjj (hinj U (Or.inl rfl) j' j _ (hrIcc j' s' hs') _ (hrIcc j s hs) he).1.symm)
    (fun j j' hjj => Set.disjoint_left.2 <| by
      rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
      exact hjj (hinj V (Or.inr rfl) j' j _ (hrIcc j' s' hs') _ (hrIcc j s hs) he).1.symm)
    (fun j => by simp [u, v, hr, (hends j).1])
    (fun j => by
      show V (cp j) (r j 1) = U (cp j) (r j 1)
      rw [show r j 1 = en j by simp [hr], (hends j).2]) hρ
    (by
      ext z
      simp only [Set.mem_sdiff, mem_iUnion, mem_closedBall_zero_iff, not_le]
      constructor <;> rintro ⟨⟨j, s, hs, rfl⟩, hz⟩ <;> refine ⟨⟨j, s, hs, ?_⟩, hz⟩
      · exact (hfar _ _ (Or.inl hz)).eq_of_nhds.symm
      · exact (hfar _ _ (Or.inr hz)).eq_of_nhds)
  -- the points of the circle and beyond do not move, and the disc is kept
  have houter : ∀ z : ℂ, 1 ≤ ‖z‖ → T.toFun 1 z = z := fun z hz => hfix 1 z fun hzK => by
    have := mem_ball_zero_iff.1 (hKball hzK)
    linarith
  have hinner : ∀ z : ℂ, ‖z‖ < 1 → ‖T.toFun 1 z‖ < 1 := fun z hz => by
    by_contra hn
    have h1 := (LeftInverse.injective (T.left_inv 1)) (houter _ (not_lt.1 hn))
    rw [h1] at hn
    exact hn hz
  -- the chord of an inner parameter
  have hchord : ∀ i t, ‖U i t‖ < 1 → ∃ j, ∃ n : ℤ, cp j = i ∧
      t ∈ Ioo (st j + n * (2 * Real.pi)) (en j + n * (2 * Real.pi)) := by
    intro i t ht
    obtain ⟨a, b, hab, htab⟩ := h.exists_chord ht
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hπ a 0
    rw [zsmul_eq_mul, zero_add] at hn
    have hab' := h.chord_shift hab n
    obtain ⟨j, hj⟩ := e.surjective (⟨(i, a + n * (2 * Real.pi)), hn, _, hab'⟩ : S)
    have hj1 : cp j = i := by simp only [hcp, hj]
    have hj2 : st j = a + n * (2 * Real.pi) := by simp only [hst, hj]
    have hj3 : en j = b + n * (2 * Real.pi) := by
      refine (h.chord_unique (hj1 ▸ hen j) hab' (t := st j) ⟨le_rfl, (hen j).1.le⟩ ?_).2
      rw [hj2]
      exact ⟨le_rfl, hab'.1.le⟩
    refine ⟨j, -n, hj1, ?_, ?_⟩ <;> push_cast <;> linarith [htab.1, htab.2]
  -- the change of parameter
  let Good : Fin k → ℝ → ℝ → Prop := fun i t s =>
    V i s = T.toFun 1 (U i t) ∧
      ((1 ≤ ‖U i t‖ → s = t) ∧ (‖U i t‖ < 1 → ∀ w ∈ uIcc t s, ‖U i w‖ < 1))
  have hself : ∀ i t, V i t = T.toFun 1 (U i t) → Good i t t := fun i t e1 =>
    ⟨e1, fun _ => rfl, fun h1 w hw => by
      rw [uIcc_self, mem_singleton_iff] at hw
      rwa [hw]⟩
  have hgood : ∀ i t, ∃! s, Good i t s := by
    intro i t
    rcases le_or_gt 1 ‖U i t‖ with ht | ht
    · refine ⟨t, hself i t ?_, fun s hs => hs.2.1 ht⟩
      rw [houter _ ht, (h.agree i t (Or.inl ht)).eq_of_nhds]
    obtain ⟨j, n, rfl, htj⟩ := hchord i t ht
    set δ := (n : ℝ) * (2 * Real.pi)
    have hshift := h.chord_shift (hen j) n
    obtain ⟨s₀, hs₀, hv⟩ : T.toFun 1 (U (cp j) t) ∈ v j '' Icc 0 1 := by
      rw [← hT j]
      refine mem_image_of_mem _ ⟨(t - δ - st j) / (en j - st j), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith [htj.1]) (hlen j).le
      · rw [div_le_one (hlen j)]
        linarith [htj.2]
      · show U (cp j) (r j _) = _
        simp only [hr, div_mul_cancel₀ _ (hlen j).ne']
        rw [show st j + (t - δ - st j) = t - δ by ring]
        exact ((h.periodic_left _).int_mul n).sub_eq t
    have hs₀' : r j s₀ ∈ Ioo (st j) (en j) := by
      have hlt := hinner _ ht
      rw [← hv] at hlt
      refine ⟨(hrIcc j s₀ hs₀).1.lt_of_ne fun he => ?_, (hrIcc j s₀ hs₀).2.lt_of_ne fun he => ?_⟩
      · simp only [v, ← he, ← (hends j).1, (hen j).2.1, lt_irrefl] at hlt
      · simp only [v, he, ← (hends j).2, (hen j).2.2.1, lt_irrefl] at hlt
    refine ⟨r j s₀ + δ, ⟨?_, fun h1 => absurd h1 (not_le.2 ht), fun _ w hw => hshift.2.2.2 w
      ((ordConnected_Ioo.uIcc_subset htj ⟨by linarith [hs₀'.1], by linarith [hs₀'.2]⟩) hw)⟩, ?_⟩
    · show V (cp j) (r j s₀ + n * (2 * Real.pi)) = _
      rw [← hv]
      exact (h.periodic_right (cp j)).int_mul n (r j s₀)
    rintro s ⟨hs, -, hseg⟩
    have hsin : s ∈ Ioo (st j + δ) (en j + δ) := by
      constructor <;> by_contra hle <;> rw [not_lt] at hle
      · linarith [hseg ht (st j + δ) (mem_uIcc.2 (Or.inr ⟨hle, htj.1.le⟩)), hshift.2.1]
      · linarith [hseg ht (en j + δ) (mem_uIcc.2 (Or.inl ⟨htj.2.le, hle⟩)), hshift.2.2.1]
    have := (hinj V (Or.inr rfl) j j (r j s₀) (hrIcc j s₀ hs₀) (s - δ)
      ⟨by linarith [hsin.1], by linarith [hsin.2]⟩ (by
        show v j s₀ = V (cp j) (s - n * (2 * Real.pi))
        rw [((h.periodic_right _).int_mul n).sub_eq, hv, hs])).2
    linarith
  choose χ hχ hχu using hgood
  have hχeq : ∀ i t, T.toFun 1 (U i t) = V i (χ i t) := fun i t => (hχ i t).1.symm
  have hχout : ∀ i t, 1 ≤ ‖U i t‖ → χ i t = t := fun i t => (hχ i t).2.1
  have hper : ∀ i t, χ i (t + 2 * Real.pi) = χ i t + 2 * Real.pi := by
    intro i t
    refine (hχu i _ _ ?_).symm
    obtain ⟨h1, h2, h3⟩ := hχ i t
    refine ⟨by rw [h.periodic_right i (χ i t), h.periodic_left i t, h1],
      fun h4 => by rw [h2 (by rwa [h.periodic_left i t] at h4)], fun h4 w hw => ?_⟩
    rw [h.periodic_left i t] at h4
    rw [← sub_add_cancel w (2 * Real.pi), h.periodic_left i]
    refine h3 h4 _ ?_
    rcases mem_uIcc.1 hw with hw | hw
    · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
  have hid : ∀ i t, 1 ≤ ‖U i t‖ → χ i =ᶠ[𝓝 t] fun s => s := by
    intro i t ht
    have hTid : ∀ᶠ z in 𝓝 (U i t), T.toFun 1 z = z := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (show U i t ∉ K from fun hk => by
        have := mem_ball_zero_iff.1 (hKball hk)
        linarith)] with z hz using hfix 1 z hz
    filter_upwards [h.agree i t (Or.inl ht),
      (h.contDiff_left i).continuous.continuousAt.eventually hTid] with s hs hs'
    exact (hχu i s s (hself i s (by rw [hs', hs]))).symm
  have hsmooth : ∀ i, ContDiff ℝ ∞ (χ i) := fun i => contDiff_iff_contDiffAt.2 fun t => by
    rcases le_or_gt 1 ‖U i t‖ with ht | ht
    · exact contDiffAt_id.congr_of_eventuallyEq (hid i t ht)
    obtain ⟨j, n, rfl, htj⟩ := hchord i t ht
    have hv := harc V (Or.inr rfl) j
    obtain ⟨σ, hσ, hσv⟩ := ArcInverse.exists_contDiff_leftInverse
      (c := fun s => V (cp j) (r j s)) ((h.contDiff_right _).comp (by simp only [hr]; fun_prop))
      hv.injOn hv.deriv_ne
    have hT1 : ContDiff ℝ ∞ (T.toFun 1) := contMDiff_iff_contDiff.1 (T.contMDiff_toFun_apply 1)
    refine ((contDiff_const (c := st j + n * (2 * Real.pi))).add
      ((hσ.comp (hT1.comp (h.contDiff_left (cp j)))).mul
        (contDiff_const (c := en j - st j)))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds htj] with s hs
    have hshift := h.chord_shift (hen j) n
    have hin := hshift.2.2.2 s hs
    obtain ⟨h1, -, h3⟩ := hχ (cp j) s
    have hmem : χ (cp j) s ∈ Ioo (st j + n * (2 * Real.pi)) (en j + n * (2 * Real.pi)) := by
      constructor <;> by_contra hle <;> rw [not_lt] at hle
      · linarith [h3 hin _ (mem_uIcc.2 (Or.inr ⟨hle, hs.1.le⟩)), hshift.2.1]
      · linarith [h3 hin _ (mem_uIcc.2 (Or.inl ⟨hs.2.le, hle⟩)), hshift.2.2.1]
    set τ := (χ (cp j) s - n * (2 * Real.pi) - st j) / (en j - st j)
    have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hmem.1]) (hlen j).le,
      by rw [div_le_one (hlen j)]; linarith [hmem.2]⟩
    have hστ := hσv τ hτ
    simp only [hr, τ, div_mul_cancel₀ _ (hlen j).ne'] at hστ
    rw [show st j + (χ (cp j) s - n * (2 * Real.pi) - st j) = χ (cp j) s - n * (2 * Real.pi) by
      ring, ((h.periodic_right _).int_mul n).sub_eq, h1] at hστ
    show χ (cp j) s = st j + n * (2 * Real.pi) + σ (T.toFun 1 (U (cp j) s)) * (en j - st j)
    rw [hστ, div_mul_cancel₀ _ (hlen j).ne']
    ring
  have hpos : ∀ i t, 0 < deriv (χ i) t := by
    intro i
    have hne : ∀ t, deriv (χ i) t ≠ 0 := fun t h0 => by
      have hTd : Differentiable ℝ (T.toFun 1) :=
        (contMDiff_iff_contDiff.1 (T.contMDiff_toFun_apply 1)).differentiable (by simp)
      have e1 : (fun s => T.toFun 1 (U i s)) = fun s => V i (χ i s) := funext (hχeq i)
      have d1 : HasDerivAt (fun s => T.toFun 1 (U i s))
          (fderiv ℝ (T.toFun 1) (U i t) (deriv (U i) t)) t :=
        (hTd _).hasFDerivAt.comp_hasDerivAt t
          (((h.contDiff_left i).differentiable (by simp) t).hasDerivAt)
      have d2 : HasDerivAt (fun s => V i (χ i s)) (deriv (χ i) t • deriv (V i) (χ i t)) t :=
        (((h.contDiff_right i).differentiable (by simp) _).hasDerivAt).scomp t
          (((hsmooth i).differentiable (by simp) t).hasDerivAt)
      rw [e1] at d1
      have := d1.unique d2
      rw [h0, zero_smul] at this
      refine h.immersed_left i t (T.injective_mfderiv 1 (U i t) ?_)
      rw [mfderiv_eq_fderiv]
      exact this.trans (map_zero _).symm
    obtain ⟨t₀, ht₀⟩ := h.leaves i
    have hone : deriv (χ i) t₀ = 1 := by
      rw [(hid i t₀ ht₀.le).deriv_eq, deriv_id'']
    intro t
    by_contra hle
    obtain ⟨s, hs⟩ := intermediate_value_univ t t₀ ((hsmooth i).continuous_deriv (by simp))
      (show (0 : ℝ) ∈ Icc (deriv (χ i) t) (deriv (χ i) t₀) from
        ⟨not_lt.1 hle, by rw [hone]; exact zero_le_one⟩)
    exact hne s hs
  exact ⟨T, K, χ, hK, hKball, hfix, fun i => ⟨hsmooth i, hper i, hpos i⟩, hχeq, hχout⟩

end ChordData

end Diagram
