/-
Layered spheres are standard.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Levels
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Cap
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Glue
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Prism
import Canon.Diagram.MoveBound
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The descent

In each gap there are more test heights than ends of parts.  A sphere that crosses a test height
where no part ends is cut there.  Otherwise it lies about one level, where the polygons are nested
or apart, and is a prism or loses one.  Either way the parts cross fewer test heights or get fewer,
and the cost of a glue is a fixed power.

## Main statements

* `LowDimensionalTopology.Tower.Layering.isStandardSphere_of_prisms`: a clean sphere is standard if prisms
  are.
* `LowDimensionalTopology.Tower.Layering.isStandardSphere_fullSpan`: so is the surface of a whole layering.
-/

open Set Jordan Metric Diagram

noncomputable section

namespace LowDimensionalTopology.Tower.Layering

variable {D : Layering} {σ τ : Fin D.tubeCount → Option (ℝ × ℝ)} {e : Fin D.tubeCount}
  {r : ℝ × ℝ}

/-- The test heights in a gap: one more of them than ends of parts. -/
def testLevel (D : Layering) (g : Fin D.gapCount) (k : Fin (2 * D.tubeCount + 1)) : ℝ :=
  D.level g + ((k : ℝ) + 1) / (2 * D.tubeCount + 2) * (D.level (g + 1) - D.level g)

/-- The pairs of a part and a test height inside it. -/
def crossings (D : Layering) (σ : Fin D.tubeCount → Option (ℝ × ℝ)) :
    Finset (Fin D.tubeCount × Fin (2 * D.tubeCount + 1)) := by
  classical
  exact Finset.univ.filter fun p => ∃ r ∈ σ p.1,
    r.1 < D.testLevel (D.gap p.1) p.2 ∧ D.testLevel (D.gap p.1) p.2 < r.2

/-- The tubes with a part. -/
def active (D : Layering) (σ : Fin D.tubeCount → Option (ℝ × ℝ)) : Finset (Fin D.tubeCount) := by
  classical
  exact Finset.univ.filter fun e => ∃ r, r ∈ σ e

/-- The measure that drops at each cut. -/
def weight (D : Layering) (σ : Fin D.tubeCount → Option (ℝ × ℝ)) : ℕ :=
  (D.crossings σ).card * (D.tubeCount + 1) + (D.active σ).card

theorem testLevel_mem (g : Fin D.gapCount) (k : Fin (2 * D.tubeCount + 1)) :
    D.level g < D.testLevel g k ∧ D.testLevel g k < D.level (g + 1) := by
  have hw : 0 < D.level (g + 1) - D.level g := sub_pos.2 (D.strictMono_level (Nat.lt_succ_self _))
  have hk : ((k : ℝ) + 1) ≤ 2 * D.tubeCount + 1 := by
    exact_mod_cast Nat.succ_le_iff.2 k.isLt
  have hd : (0 : ℝ) < 2 * D.tubeCount + 2 := by positivity
  have h0 : 0 < ((k : ℝ) + 1) / (2 * D.tubeCount + 2) := by positivity
  have h1 : ((k : ℝ) + 1) / (2 * D.tubeCount + 2) < 1 := by
    rw [div_lt_one hd]
    linarith
  constructor <;> simp only [testLevel] <;> nlinarith [mul_pos h0 hw, mul_lt_mul_of_pos_right h1 hw]

theorem testLevel_ne_level (g : Fin D.gapCount) (k : Fin (2 * D.tubeCount + 1)) (i : ℕ) :
    D.level i ≠ D.testLevel g k := by
  intro h
  have h₁ := D.strictMono_level.lt_iff_lt.1 ((testLevel_mem g k).1.trans_eq h.symm)
  have h₂ := D.strictMono_level.lt_iff_lt.1 (h.trans_lt (testLevel_mem g k).2)
  omega

theorem testLevel_injective (g : Fin D.gapCount) : Function.Injective (D.testLevel g) := by
  intro a b h
  have hw : (D.level (g + 1) - D.level g) ≠ 0 :=
    (sub_pos.2 (D.strictMono_level (Nat.lt_succ_self _))).ne'
  simp only [testLevel, add_right_inj] at h
  have := mul_right_cancel₀ hw h
  rw [div_left_inj' (by positivity), add_left_inj] at this
  exact Fin.ext (by exact_mod_cast this)

/-- In each gap some test height is no end of a part. -/
theorem exists_free_testLevel (σ : Fin D.tubeCount → Option (ℝ × ℝ)) (g : Fin D.gapCount) :
    ∃ k, ∀ e, e ∉ D.starts σ (D.testLevel g k) ∧ e ∉ D.stops σ (D.testLevel g k) := by
  classical
  by_contra hne
  push Not at hne
  have h : ∀ k, ∃ p : Fin D.tubeCount × Bool, ∃ r ∈ σ p.1,
      (if p.2 then r.1 else r.2) = D.testLevel g k := by
    intro k
    obtain ⟨e, he⟩ := hne k
    by_cases h : e ∈ D.starts σ (D.testLevel g k)
    · obtain ⟨r, hr, h'⟩ := D.mem_starts.1 h
      exact ⟨(e, true), r, hr, by simpa using h'⟩
    · obtain ⟨r, hr, h'⟩ := D.mem_stops.1 (he h)
      exact ⟨(e, false), r, hr, by simpa using h'⟩
  choose f hf using h
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨r₁, hr₁, h₁⟩ := hf a
    obtain ⟨r₂, hr₂, h₂⟩ := hf b
    rw [hab] at hr₁ h₁
    cases Option.mem_unique hr₁ hr₂
    exact testLevel_injective g (h₁.symm.trans h₂)
  have := Fintype.card_le_of_injective f hinj
  simp [Fintype.card_prod] at this
  omega

theorem active_subset_of_isPartOf (h : IsPartOf τ σ) : D.active τ ⊆ D.active σ := by
  intro e he
  simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  obtain ⟨q, hq⟩ := he
  obtain ⟨r, hr, -⟩ := h e q hq
  exact ⟨r, hr⟩

theorem crossings_subset_of_isPartOf (h : IsPartOf τ σ) : D.crossings τ ⊆ D.crossings σ := by
  intro p hp
  simp only [crossings, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  obtain ⟨q, hq, h₁, h₂⟩ := hp
  obtain ⟨r, hr, h₃, h₄⟩ := h _ q hq
  exact ⟨r, hr, h₃.trans_lt h₁, h₂.trans_le h₄⟩

/-- The weight drops when a part no longer crosses a test height. -/
theorem weight_lt_of_not_cross (h : IsPartOf τ σ) {k : Fin (2 * D.tubeCount + 1)} (hr : r ∈ σ e)
    (h₁ : r.1 < D.testLevel (D.gap e) k) (h₂ : D.testLevel (D.gap e) k < r.2)
    (hτ : ∀ q ∈ τ e, ¬ (q.1 < D.testLevel (D.gap e) k ∧ D.testLevel (D.gap e) k < q.2)) :
    D.weight τ < D.weight σ := by
  classical
  have hlt : (D.crossings τ).card < (D.crossings σ).card := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      (crossings_subset_of_isPartOf h)).2 ⟨(e, k), ?_, ?_⟩)
    · simp only [crossings, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨r, hr, h₁, h₂⟩
    · simp only [crossings, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨q, hq, h'⟩
      exact hτ q hq h'
  have hact : (D.active τ).card ≤ D.tubeCount := by
    simpa using Finset.card_le_univ (D.active τ)
  have := Nat.mul_le_mul_right (D.tubeCount + 1) (Nat.succ_le_iff.2 hlt)
  rw [Nat.succ_mul] at this
  simp only [weight]
  omega

/-- The weight drops when a part goes away. -/
theorem weight_lt_of_none (h : IsPartOf τ σ) (hr : r ∈ σ e) (hτ : ∀ q, q ∉ τ e) :
    D.weight τ < D.weight σ := by
  classical
  refine Nat.add_lt_add_of_le_of_lt
    (Nat.mul_le_mul_right _ (Finset.card_le_card (crossings_subset_of_isPartOf h))) ?_
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
    (active_subset_of_isPartOf h)).2 ⟨e, ?_, ?_⟩)
  · simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨r, hr⟩
  · simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    exact hτ

/-- All parts lie about one level if none crosses a chosen free test height of its gap. -/
theorem exists_common_level (hσ : D.IsSpan σ) (hconn : IsPreconnected (D.body σ))
    (k : Fin D.gapCount → Fin (2 * D.tubeCount + 1))
    (hk : ∀ g e, e ∉ D.starts σ (D.testLevel g (k g)) ∧ e ∉ D.stops σ (D.testLevel g (k g)))
    (hno : ∀ g e, ∀ r ∈ σ e, D.testLevel g (k g) ∉ Icc r.1 r.2) :
    ∃ i, ∀ e, ∀ r ∈ σ e, ((D.gap e : ℕ) = i ∧ r.2 < D.testLevel (D.gap e) (k (D.gap e))) ∨
      ((D.gap e : ℕ) + 1 = i ∧ D.testLevel (D.gap e) (k (D.gap e)) < r.1) := by
  classical
  set idx : Fin D.tubeCount → ℕ := fun e =>
    if ∃ r ∈ σ e, r.2 < D.testLevel (D.gap e) (k (D.gap e)) then (D.gap e : ℕ) else D.gap e + 1
  have hidx : ∀ e, ∀ r ∈ σ e,
      ((D.gap e : ℕ) = idx e ∧ r.2 < D.testLevel (D.gap e) (k (D.gap e))) ∨
      ((D.gap e : ℕ) + 1 = idx e ∧ D.testLevel (D.gap e) (k (D.gap e)) < r.1) := by
    intro e r hr
    rcases lt_or_ge r.2 (D.testLevel (D.gap e) (k (D.gap e))) with h | h
    · exact .inl ⟨(if_pos ⟨r, hr, h⟩).symm, h⟩
    · refine .inr ⟨(if_neg ?_).symm, lt_of_not_ge fun h' => hno (D.gap e) e r hr ⟨h', h⟩⟩
      rintro ⟨q, hq, hlt⟩
      cases Option.mem_unique hq hr
      exact hlt.not_ge h
  have hpoint : ∀ e, ∀ r ∈ σ e, ∀ h ∈ Icc r.1 r.2, ∃ x ∈ D.body σ, x 2 = h := by
    intro e r hr h hh
    obtain ⟨z, hz⟩ := (isJordanCurve_polygon (hσ.mem_gap hr hh)).nonempty
    exact ⟨atLevel h z, atLevel_mem_body.2 (.inl ⟨e, r, hr, hh, hz⟩), atLevel_apply_two h z⟩
  have hle : ∀ e e', ∀ r ∈ σ e, ∀ r' ∈ σ e', idx e' ≤ idx e := by
    intro e e' r hr r' hr'
    by_contra hlt
    push Not at hlt
    have hG : idx e < D.gapCount := by
      have h₁ := (D.gap e').isLt
      rcases hidx e' r' hr' with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    set g : Fin D.gapCount := ⟨idx e, hG⟩
    have hbelow : r.1 < D.testLevel g (k g) := by
      refine (hσ e r hr).2.1.trans ?_
      rcases hidx e r hr with ⟨h, h'⟩ | ⟨h, -⟩
      · rwa [show D.gap e = g from Fin.ext h] at h'
      · exact (hσ e r hr).2.2.trans_lt ((congrArg D.level h).trans_lt (testLevel_mem g (k g)).1)
    have habove : D.testLevel g (k g) < r'.1 := by
      have hmono : ∀ j : ℕ, idx e + 1 ≤ j → D.testLevel g (k g) < D.level j := fun j hj =>
        (testLevel_mem g (k g)).2.trans_le (D.strictMono_level.monotone hj)
      rcases hidx e' r' hr' with ⟨h, -⟩ | ⟨h, h'⟩
      · exact (hmono _ (by omega)).trans_le (hσ e' r' hr').1
      · by_cases hg : (D.gap e' : ℕ) = idx e
        · rwa [show D.gap e' = g from Fin.ext hg] at h'
        · exact (hmono _ (by omega)).trans_le (hσ e' r' hr').1
    obtain ⟨x, hx, hx2⟩ := hpoint e r hr r.1 (left_mem_Icc.2 (hσ e r hr).2.1.le)
    obtain ⟨y, hy, hy2⟩ := hpoint e' r' hr' r'.1 (left_mem_Icc.2 (hσ e' r' hr').2.1.le)
    obtain ⟨w, hw, hw2⟩ := hconn.intermediate_value hx hy (f := fun x : Space3 => x 2)
      (by fun_prop) (show D.testLevel g (k g) ∈ Icc (x 2) (y 2) from
        ⟨hx2 ▸ hbelow.le, hy2 ▸ habove.le⟩)
    obtain ⟨t, z, rfl⟩ := exists_atLevel w
    simp only [atLevel_apply_two] at hw2
    subst hw2
    rcases atLevel_mem_body.1 hw with ⟨a, q, hq, hq', -⟩ | hz
    · exact hno g a q hq hq'
    · simp [cap_eq_empty (hk g)] at hz
  by_cases hne : ∃ e r, r ∈ σ e
  · obtain ⟨e₁, r₁, hr₁⟩ := hne
    refine ⟨idx e₁, fun e r hr => ?_⟩
    rw [show idx e₁ = idx e from le_antisymm (hle e e₁ r hr r₁ hr₁) (hle e₁ e r₁ hr₁ r hr)]
    exact hidx e r hr
  · exact ⟨0, fun e r hr => absurd ⟨e, r, hr⟩ hne⟩

/-- The polygons at a level of tubes that touch it are nested or apart. -/
theorem laminar_at_level (i : ℕ) {e e' : Fin D.tubeCount}
    (he : (D.gap e : ℕ) = i ∨ (D.gap e : ℕ) + 1 = i)
    (he' : (D.gap e' : ℕ) = i ∨ (D.gap e' : ℕ) + 1 = i) :
    inside (D.polygon e' (D.level i)) ⊆ inside (D.polygon e (D.level i)) ∨
      inside (D.polygon e (D.level i)) ⊆ inside (D.polygon e' (D.level i)) ∨
        Disjoint (inside (D.polygon e (D.level i))) (inside (D.polygon e' (D.level i))) := by
  classical
  have hmem : ∀ a : Fin D.tubeCount, (D.gap a : ℕ) = i ∨ (D.gap a : ℕ) + 1 = i →
      D.level i ∈ Icc (D.level (D.gap a)) (D.level (D.gap a + 1)) := by
    rintro a (h | h)
    · exact ⟨(congrArg D.level h).le, D.strictMono_level.monotone (by omega)⟩
    · exact ⟨D.strictMono_level.monotone (by omega), (congrArg D.level h).ge⟩
  have hJ := fun a ha => isJordanCurve_polygon (hmem a ha)
  rcases eq_or_ne e e' with rfl | hne
  · exact .inl Subset.rfl
  by_cases hg : D.gap e = D.gap e'
  · exact laminar_of_disjoint (hJ e he) (hJ e' he')
      (D.disjoint e' e hne.symm hg.symm _ (hmem e' he'))
  -- the family that avoids the window
  have key : ∀ a b : Fin D.tubeCount,
      (if D.upperFree i then (D.gap a : ℕ) = i else (D.gap a : ℕ) + 1 = i) →
      (if D.upperFree i then (D.gap b : ℕ) + 1 = i else (D.gap b : ℕ) = i) →
      inside (D.polygon b (D.level i)) ⊆ inside (D.polygon a (D.level i)) ∨
      inside (D.polygon a (D.level i)) ⊆ inside (D.polygon b (D.level i)) ∨
        Disjoint (inside (D.polygon a (D.level i))) (inside (D.polygon b (D.level i))) := by
    intro a b ha hb
    have haor : (D.gap a : ℕ) = i ∨ (D.gap a : ℕ) + 1 = i := by split_ifs at ha <;> tauto
    have hbor : (D.gap b : ℕ) = i ∨ (D.gap b : ℕ) + 1 = i := by split_ifs at hb <;> tauto
    refine laminar_of_window (C := ⋃ c ∈ Finset.univ.filter
      (fun c : Fin D.tubeCount => c ≠ a ∧ D.gap c = D.gap a), D.polygon c (D.level i))
      (hJ a haor) (hJ b hbor) (D.convex_window i) (D.isCompact_window i)
      (D.interior_window_nonempty i) (D.avoid_window a i ha)
      ((Finset.isCompact_biUnion _ fun c _ => isCompact_polygon).isClosed) ?_ fun z hz => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, disjoint_iUnion_left]
      rintro c ⟨hca, hgap⟩
      exact D.disjoint c a hca hgap _ (hgap ▸ hmem a haor)
    · by_cases hzW : z ∈ D.window i
      · exact .inl (.inl hzW)
      have hsame : ∃ c, D.gap c = D.gap a ∧ z ∈ D.polygon c (D.level i) := by
        split_ifs at ha hb with hu
        · obtain ⟨c, hc, hz'⟩ := (D.eq_off_window i z hzW).2 ⟨b, hb, hz⟩
          exact ⟨c, Fin.ext (hc.trans ha.symm), hz'⟩
        · obtain ⟨c, hc, hz'⟩ := (D.eq_off_window i z hzW).1 ⟨b, hb, hz⟩
          exact ⟨c, Fin.ext (by omega), hz'⟩
      obtain ⟨c, hc, hz'⟩ := hsame
      by_cases hca : c = a
      · exact .inl (.inr (hca ▸ hz'))
      · exact .inr (mem_iUnion₂.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, hca, hc⟩, hz'⟩)
  have hswap : ∀ {A B : Set ℂ}, B ⊆ A ∨ A ⊆ B ∨ Disjoint A B → A ⊆ B ∨ B ⊆ A ∨ Disjoint B A :=
    fun h => h.elim (fun h => .inr (.inl h)) (fun h => h.elim .inl fun h => .inr (.inr h.symm))
  rcases he with he | he <;> rcases he' with he' | he'
  · exact absurd (Fin.ext (he.trans he'.symm)) hg
  · cases hu : D.upperFree i
    · exact hswap (key e' e (by simp [hu, he']) (by simp [hu, he]))
    · exact key e e' (by simp [hu, he]) (by simp [hu, he'])
  · cases hu : D.upperFree i
    · exact key e e' (by simp [hu, he]) (by simp [hu, he'])
    · exact hswap (key e' e (by simp [hu, he']) (by simp [hu, he]))
  · exact absurd (Fin.ext (by omega)) hg

/-- A sphere has a part. -/
theorem active_nonempty (hU : Nonempty (D.body σ ≃ₜ sphere (0 : Space3) 1)) :
    (D.active σ).Nonempty := by
  classical
  obtain ⟨φ⟩ := hU
  obtain ⟨x, hx⟩ := φ.symm ⟨EuclideanSpace.single 0 1, by simp⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hnone : ∀ e r, r ∉ σ e := fun e r hr => by
    have : e ∈ D.active σ := Finset.mem_filter.2 ⟨Finset.mem_univ _, r, hr⟩
    simp [hne] at this
  obtain ⟨t, z, rfl⟩ := exists_atLevel x
  rcases atLevel_mem_body.1 hx with ⟨e, r, hr, -⟩ | hz
  · exact hnone e r hr
  · have : D.cap σ t = ∅ := cap_eq_empty fun e =>
      ⟨fun h => (D.mem_starts.1 h).elim fun r h => hnone e r h.1,
        fun h => (D.mem_stops.1 h).elim fun r h => hnone e r h.1⟩
    simp [this] at hz

/-- Two glued standard spheres within a bound are standard within a fixed power of it. -/
theorem glue_le {B M K₁ K₂ KA : ℕ} (hB : 4 ≤ B) (hM : 1 ≤ M) (h₁ : K₁ ≤ B ^ M) (h₂ : K₂ ≤ B ^ M)
    (h₃ : KA ≤ B) : (K₁ + K₂ + KA + 2) ^ 1000 ≤ B ^ (2000 * M) := by
  have hB' : B ≤ B ^ M := Nat.le_self_pow (by omega) B
  have h : K₁ + K₂ + KA + 2 ≤ (B ^ M) ^ 2 := by
    have : 4 * B ^ M ≤ B ^ M * B ^ M := Nat.mul_le_mul_right _ (hB.trans hB')
    rw [sq]
    omega
  have key : ∀ N, (K₁ + K₂ + KA + 2) ^ N ≤ B ^ (M * 2 * N) := fun N => by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left h N
  exact (key 1000).trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- A clean sphere is standard if the prisms of the parts are, within a power of their bound. -/
theorem isStandardSphere_of_prisms {B : ℕ} (hB : 4 ≤ B)
    (hcap : ∀ e, (D.cornerCount e + 2) ^ 4 ≤ B)
    (hprism : ∀ e (r : ℝ × ℝ), D.level (D.gap e) ≤ r.1 → r.1 < r.2 →
      r.2 ≤ D.level (D.gap e + 1) → IsStandardSphere B (D.prism e r))
    (n : ℕ) : ∀ σ, D.IsSpan σ → D.IsClean σ → D.weight σ ≤ n →
      Nonempty (D.body σ ≃ₜ sphere (0 : Space3) 1) →
      IsStandardSphere (B ^ 2000 ^ n) (D.body σ) := by
  classical
  induction n with
  | zero =>
    intro σ _ _ hw hU
    have := (active_nonempty hU).card_pos
    simp only [weight] at hw
    omega
  | succ n ih =>
    intro σ hσ hc hw hU
    have hone : 1 ≤ 2000 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have hBn : B ≤ B ^ 2000 ^ n := Nat.le_self_pow (by omega) B
    have hBsucc : B ≤ B ^ 2000 ^ (n + 1) :=
      Nat.le_self_pow (pow_ne_zero _ (by norm_num)) B
    -- glueing two smaller spheres along a cell
    have hglue : ∀ (e : Fin D.tubeCount) (t : ℝ) (X₁ X₂ : Set Space3) (K₁ K₂ : ℕ),
        t ∈ Icc (D.level (D.gap e)) (D.level (D.gap e + 1)) →
        IsDiscWithRim X₁ (atLevel t '' D.polygon e t) →
        IsDiscWithRim X₂ (atLevel t '' D.polygon e t) →
        X₁ ∩ X₂ = atLevel t '' D.polygon e t →
        X₁ ∩ atLevel t '' cell (D.polygon e t) = atLevel t '' D.polygon e t →
        X₂ ∩ atLevel t '' cell (D.polygon e t) = atLevel t '' D.polygon e t →
        IsStandardSphere K₁ (X₁ ∪ atLevel t '' cell (D.polygon e t)) →
        IsStandardSphere K₂ (X₂ ∪ atLevel t '' cell (D.polygon e t)) →
        K₁ ≤ B ^ 2000 ^ n → K₂ ≤ B ^ 2000 ^ n → X₁ ∪ X₂ = D.body σ →
        IsStandardSphere (B ^ 2000 ^ (n + 1)) (D.body σ) := by
      intro e t X₁ X₂ K₁ K₂ ht h₁ h₂ h₁₂ hA₁ hA₂ hS₁ hS₂ hK₁ hK₂ hun
      obtain ⟨b, hb⟩ := exists_isStraightened_cap (D.isSimple e t ht) t
      rw [← hun, pow_succ' 2000 n]
      exact (isStandardSphere_union hb h₁ h₂ h₁₂ hA₁ hA₂ hS₁ hS₂).mono
        (glue_le hB hone hK₁ hK₂ (hcap e))
    have hsphere : ∀ (e : Fin D.tubeCount) (t : ℝ) (X : Set Space3),
        t ∈ Icc (D.level (D.gap e)) (D.level (D.gap e + 1)) →
        IsDiscWithRim X (atLevel t '' D.polygon e t) →
        X ∩ atLevel t '' cell (D.polygon e t) = atLevel t '' D.polygon e t →
        Nonempty (↥(X ∪ atLevel t '' cell (D.polygon e t)) ≃ₜ sphere (0 : Space3) 1) := by
      intro e t X ht hX hA
      obtain ⟨b, hb⟩ := exists_isStraightened_cap (D.isSimple e t ht) t
      exact hX.nonempty_homeomorph_union (isDiscWithRim_of_isStraightened hb) hA
    by_cases hcut : ∃ g k, (∀ e, e ∉ D.starts σ (D.testLevel g k) ∧
        e ∉ D.stops σ (D.testLevel g k)) ∧
        ∃ e, ∃ r ∈ σ e, D.testLevel g k ∈ Icc r.1 r.2
    · obtain ⟨g, k, hfree, e₁, r₁, hr₁, ht₁⟩ := hcut
      set t := D.testLevel g k
      have hlev := testLevel_ne_level (D := D) g k
      set s := Finset.univ.filter fun e => ∃ r ∈ σ e, t ∈ Icc r.1 r.2
      have hs : ∀ {e}, e ∈ s → ∃ r ∈ σ e, t ∈ Icc r.1 r.2 := fun h => (Finset.mem_filter.1 h).2
      obtain ⟨e₀, he₀, hfree₀⟩ := exists_free_inside (s := s) (J := fun e => D.polygon e t)
        ⟨e₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, r₁, hr₁, ht₁⟩⟩
        (fun e he => by
          obtain ⟨r, hr, hrt⟩ := hs he
          exact isJordanCurve_polygon (hσ.mem_gap hr hrt))
        (fun e he e' he' => by
          obtain ⟨r, hr, hrt⟩ := hs he
          obtain ⟨r', hr', hrt'⟩ := hs he'
          rcases eq_or_ne e e' with rfl | hne
          · exact .inl Subset.rfl
          · exact laminar_of_disjoint (isJordanCurve_polygon (hσ.mem_gap hr hrt))
              (isJordanCurve_polygon (hσ.mem_gap hr' hrt'))
              (hσ.disjoint_polygon hlev hne.symm hr' hrt' hr hrt))
      obtain ⟨r, hr, hrt⟩ := hs he₀
      have hlow : r.1 < t := lt_of_le_of_ne hrt.1 fun h =>
        (hfree e₀).1 (D.mem_starts.2 ⟨r, hr, h⟩)
      have hhigh : t < r.2 := lt_of_le_of_ne hrt.2 fun h =>
        (hfree e₀).2 (D.mem_stops.2 ⟨r, hr, h.symm⟩)
      obtain ⟨σ₁, σ₂, X₁, X₂, ⟨hσ₁, hc₁, hb₁, hp₁, hx₁⟩, ⟨hσ₂, hc₂, hb₂, hp₂, hx₂⟩, hD₁, hD₂,
          hun, hint, hA₁, hA₂⟩ :=
        exists_cut_at_height hσ hc hU hlev hfree hr hlow hhigh fun e q hq hqt =>
          hfree₀ e (Finset.mem_filter.2 ⟨Finset.mem_univ _, q, hq, hqt⟩)
      have hgap : D.gap e₀ = g := by
        have h₁ := D.strictMono_level.lt_iff_lt.1
          (((hσ e₀ r hr).1.trans_lt hlow).trans (testLevel_mem g k).2)
        have h₂ := D.strictMono_level.lt_iff_lt.1
          (((testLevel_mem g k).1.trans hhigh).trans_le (hσ e₀ r hr).2.2)
        exact Fin.ext (by omega)
      have htgap := hσ.mem_gap hr hrt
      have hsmall : ∀ τ, IsPartOf τ σ → (∀ q ∈ τ e₀, ¬ (q.1 < t ∧ t < q.2)) → D.weight τ ≤ n := by
        intro τ hp hx
        subst hgap
        have := weight_lt_of_not_cross hp hr hlow hhigh hx
        omega
      exact hglue e₀ t X₁ X₂ _ _ htgap hD₁ hD₂ hint hA₁ hA₂
        (hb₁ ▸ ih σ₁ hσ₁ hc₁ (hsmall σ₁ hp₁ hx₁) (hb₁ ▸ hsphere e₀ t X₁ htgap hD₁ hA₁))
        (hb₂ ▸ ih σ₂ hσ₂ hc₂ (hsmall σ₂ hp₂ hx₂) (hb₂ ▸ hsphere e₀ t X₂ htgap hD₂ hA₂))
        le_rfl le_rfl hun
    · push Not at hcut
      choose k hk using exists_free_testLevel (D := D) σ
      have hconn : IsPreconnected (D.body σ) := by
        obtain ⟨φ⟩ := hU
        have hsph : IsPreconnected (sphere (0 : Space3) 1) := isPreconnected_sphere (by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _
        have := isPreconnected_iff_preconnectedSpace.1 hsph
        exact isPreconnected_iff_preconnectedSpace.2
          (φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous)
      obtain ⟨i, hi⟩ := exists_common_level hσ hconn k hk fun g e r hr =>
        hcut g (k g) (hk g) e r hr
      by_cases hiso : ∃ e, ∃ r ∈ σ e, (∀ j, D.level j ≠ r.1) ∧ ∀ j, D.level j ≠ r.2
      · obtain ⟨e, r, hr, h₁, h₂⟩ := hiso
        obtain ⟨hb₁, hb₂, hb₃⟩ := hσ e r hr
        rw [body_eq_prism hσ hc hconn hr h₁ h₂]
        exact (hprism e r hb₁ hb₂ hb₃).mono hBsucc
      push Not at hiso
      -- every part touches the level
      have hstrict : ∀ (g : ℕ) (t : ℝ), D.level g < t → t < D.level (g + 1) →
          ∀ j, D.level j ≠ t := by
        intro g t h₁ h₂ j hj
        have h₃ := D.strictMono_level.lt_iff_lt.1 (h₁.trans_eq hj.symm)
        have h₄ := D.strictMono_level.lt_iff_lt.1 (hj.trans_lt h₂)
        omega
      have htouch : ∀ e, ∀ r ∈ σ e, ∃ d, (r = (D.level i, d) ∨ r = (d, D.level i)) ∧
          (∀ j, D.level j ≠ d) ∧ ((D.gap e : ℕ) = i ∨ (D.gap e : ℕ) + 1 = i) := by
        intro e r hr
        obtain ⟨hb₁, hb₂, hb₃⟩ := hσ e r hr
        rcases hi e r hr with ⟨hg, h⟩ | ⟨hg, h⟩
        · have h₂ : ∀ j, D.level j ≠ r.2 := hstrict _ _ (hb₁.trans_lt hb₂)
            (h.trans (testLevel_mem _ _).2)
          refine ⟨r.2, .inl (Prod.ext ?_ rfl), h₂, .inl hg⟩
          by_contra hne
          have hlt : D.level (D.gap e) < r.1 :=
            lt_of_le_of_ne hb₁ fun h' => hne (by simp [← h', hg])
          obtain ⟨j, hj⟩ := hiso e r hr (hstrict _ _ hlt
            (hb₂.trans (h.trans (testLevel_mem _ _).2)))
          exact h₂ j hj
        · have h₁ : ∀ j, D.level j ≠ r.1 := hstrict _ _ ((testLevel_mem _ _).1.trans h)
            (hb₂.trans_le hb₃)
          refine ⟨r.1, .inr (Prod.ext rfl ?_), h₁, .inr hg⟩
          by_contra hne
          obtain ⟨j, hj⟩ := hiso e r hr h₁
          have hlt : r.2 < D.level (D.gap e + 1) :=
            lt_of_le_of_ne hb₃ fun h' => hne (by simp [h', hg])
          exact hstrict _ _ (((testLevel_mem _ _).1.trans h).trans hb₂) hlt j hj
      obtain ⟨e₀, he₀, hfree₀⟩ := exists_free_inside (s := D.active σ)
        (J := fun e => D.polygon e (D.level i)) (active_nonempty hU)
        (fun e he => by
          obtain ⟨r, hr⟩ := (Finset.mem_filter.1 he).2
          obtain ⟨d, hd, -, -⟩ := htouch e r hr
          refine isJordanCurve_polygon (hσ.mem_gap hr ?_)
          rcases hd with rfl | rfl <;> simp [(hσ e _ hr).2.1.le])
        (fun e he e' he' => by
          obtain ⟨r, hr⟩ := (Finset.mem_filter.1 he).2
          obtain ⟨r', hr'⟩ := (Finset.mem_filter.1 he').2
          obtain ⟨-, -, -, hg⟩ := htouch e r hr
          obtain ⟨-, -, -, hg'⟩ := htouch e' r' hr'
          exact laminar_at_level i hg hg')
      obtain ⟨r, hr⟩ := (Finset.mem_filter.1 he₀).2
      obtain ⟨d, hd, hdlev, -⟩ := htouch e₀ r hr
      obtain ⟨hb₁, hb₂, hb₃⟩ := hσ e₀ r hr
      have hcI : D.level i ∈ Icc r.1 r.2 := by rcases hd with rfl | rfl <;> simp [hb₂.le]
      rcases exists_cut_at_level hσ hc hU hr hd ⟨i, rfl⟩ hdlev
          (fun e q hq _ => hfree₀ e (Finset.mem_filter.2 ⟨Finset.mem_univ _, q, hq⟩)) with
        h | ⟨τ, X₁, X₂, ⟨hτ, hcτ, hbτ, hp, hx⟩, hpr, hD₁, hD₂, hun, hint, hA₁, hA₂⟩
      · rw [h]
        exact (hprism e₀ r hb₁ hb₂ hb₃).mono hBsucc
      have hwτ : D.weight τ ≤ n := by
        have := weight_lt_of_none hp hr hx
        omega
      have htgap := hσ.mem_gap hr hcI
      exact hglue e₀ _ X₁ X₂ _ _ htgap hD₁ hD₂ hint hA₁ hA₂
        (hbτ ▸ ih τ hτ hcτ hwτ (hbτ ▸ hsphere e₀ _ X₁ htgap hD₁ hA₁))
        (hpr ▸ hprism e₀ r hb₁ hb₂ hb₃) le_rfl hBn hun


/-- The whole tubes make a clean span. -/
theorem isClean_fullSpan : D.IsSpan D.fullSpan ∧ D.IsClean D.fullSpan := by
  refine ⟨fun e q hq => ?_, fun t ht e he => ?_⟩
  · obtain rfl : (D.level (D.gap e), D.level (D.gap e + 1)) = q := Option.some_inj.1 hq
    exact ⟨le_rfl, D.strictMono_level (Nat.lt_succ_self _), le_rfl⟩
  · rcases he with he | he
    · obtain ⟨q, hq, h⟩ := D.mem_starts.1 he
      obtain rfl : (D.level (D.gap e), D.level (D.gap e + 1)) = q := Option.some_inj.1 hq
      exact absurd h (ht _)
    · obtain ⟨q, hq, h⟩ := D.mem_stops.1 he
      obtain rfl : (D.level (D.gap e), D.level (D.gap e + 1)) = q := Option.some_inj.1 hq
      exact absurd h (ht _)

/-- **A layered sphere is standard** with a bounded tower of pieces. -/
theorem isStandardSphere_fullSpan (D : Layering)
    (hU : Nonempty (D.body D.fullSpan ≃ₜ sphere (0 : Space3) 1)) :
    IsStandardSphere (iteratedExp 8 (D.size + 10)) (D.body D.fullSpan) := by
  classical
  set x := D.size + 10 with hx
  have hxm : ∀ e, D.cornerCount e + 10 ≤ x := fun e => by
    have := Finset.single_le_sum (f := D.cornerCount) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ e)
    simp only [hx, size]
    omega
  have hxn : D.tubeCount + 10 ≤ x := by simp only [hx, size]; omega
  have h4 : ∀ n : ℕ, n + 4 ≤ x → (n + 4) ^ 4 ≤ iteratedExp 2 x := fun n hn => by
    refine (Nat.pow_le_pow_left hn 4).trans ?_
    rw [iteratedExp_succ]
    refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4).trans ?_
    rw [← pow_mul, iteratedExp_succ, iteratedExp_zero]
    refine Nat.pow_le_pow_right two_pos ?_
    have hbig : ∀ y, 4 ≤ y → y * 4 ≤ 2 ^ y := fun y hy => by
      induction y, hy using Nat.le_induction with
      | base => norm_num
      | succ y _ ih => rw [pow_succ]; omega
    exact hbig x (by omega)
  have h23 : iteratedExp 2 x ≤ iteratedExp 3 x :=
    iteratedExp_le_iteratedExp (by omega) le_rfl
  refine (isStandardSphere_of_prisms (B := iteratedExp 3 x) (n := (D.tubeCount + 4) ^ 4)
    ((by omega : 4 ≤ x).trans (self_le_iteratedExp 3 x))
    (fun e => ((Nat.pow_le_pow_left (by omega) 4).trans
      (h4 (D.cornerCount e) (by have := hxm e; omega))).trans h23)
    (fun e r h₁ h₂ h₃ => (isStandardSphere_prism h₂
      (fun t ht => D.isSimple e t ⟨h₁.trans ht.1, ht.2.trans h₃⟩) (D.parallel e)).mono
      (iteratedExp_mono_right 3 (hxm e))) D.fullSpan isClean_fullSpan.1
    isClean_fullSpan.2 ?_ hU).mono ?_
  · have hc : (D.crossings D.fullSpan).card ≤ D.tubeCount * (2 * D.tubeCount + 1) := by
      simpa using Finset.card_le_univ (D.crossings D.fullSpan)
    have ha : (D.active D.fullSpan).card ≤ D.tubeCount := by
      simpa using Finset.card_le_univ (D.active D.fullSpan)
    calc D.weight D.fullSpan
        ≤ D.tubeCount * (2 * D.tubeCount + 1) * (D.tubeCount + 1) + D.tubeCount :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hc) ha
      _ ≤ (D.tubeCount + 4) ^ 4 := by ring_nf; nlinarith
  · have hN : 2000 ^ (D.tubeCount + 4) ^ 4 ≤ iteratedExp 5 x :=
      iteratedExp_pow_le (k := 2) (by omega)
        ((by decide : 2000 ≤ iteratedExp 2 4).trans
          (iteratedExp_mono_right 2 (by omega)))
        (h4 D.tubeCount (by omega))
    exact iteratedExp_pow_le (k := 5) (by omega)
      (iteratedExp_le_iteratedExp (by omega) le_rfl) hN

end LowDimensionalTopology.Tower.Layering
