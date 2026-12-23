/-
A zigzag of an old strand along the cup of a further pair, separated from the other strands.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Height
import Canon.Lemmas.Lasagna.PairStrands
import Canon.Lemmas.Manifold.GermExtension

/-!
# The lowering as a function of the place

An old strand `P` runs along the cup of the further pair of its component from the new strand
of the opposite direction to that of its own direction.  The lowering of the zigzag is a function
of the place alone, zero near the other old strands.

## Main definitions and results

* `Lasagna.Cup.startEnd P`, `Lasagna.Cup.lastEnd P`: the two ends, in the order of `P`.
* `Lasagna.Cup.strandPoint P`, `Lasagna.Cup.strandPlace P`: the arc and the path of the strand.
* `Lasagna.Cup.exists_separation`: the function of the place.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Lasagna.Cup

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} (P : Strand k)

/-- The new strand at which the arc starts: its direction is opposite to that of `P`. -/
def startEnd : Strand (addPair k P.1) :=
  Sum.elim (fun _ => Strand.newNeg k P.1) (fun _ => Strand.newPos k P.1) P.2

/-- The new strand at which the arc stops: it is directed like `P`. -/
def lastEnd : Strand (addPair k P.1) :=
  Sum.elim (fun _ => Strand.newPos k P.1) (fun _ => Strand.newNeg k P.1) P.2

/-- The modulus at the start of the arc. -/
def startRadius : ℝ :=
  Sum.elim (fun _ => copyRadius (k.2 P.1)) (fun _ => copyRadius (k.1 P.1)) P.2

/-- The modulus at the end of the arc. -/
def endRadius : ℝ :=
  Sum.elim (fun _ => copyRadius (k.1 P.1)) (fun _ => copyRadius (k.2 P.1)) P.2

/-- The arc, run in the order of `P`. -/
def strandPoint (t : ℝ) : ℂ := point P.direction (startRadius P) (endRadius P) t

/-- The path of the strand `P` round the arc. -/
def strandPlace (t : ℝ) : ℂ := place P.direction (startRadius P) (endRadius P) P.point.re t

theorem startRadius_mem : startRadius P ∈ Ico (1 / 2 : ℝ) 1 := by
  obtain ⟨i, x | x⟩ := P <;> exact copyRadius_mem_Ico _

theorem endRadius_mem : endRadius P ∈ Ico (1 / 2 : ℝ) 1 := by
  obtain ⟨i, x | x⟩ := P <;> exact copyRadius_mem_Ico _

theorem startEnd_spec : (startEnd P).1 = P.1 ∧ (startEnd P).direction = -P.direction := by
  obtain ⟨i, x | x⟩ := P
  exacts [⟨rfl, rfl⟩, ⟨rfl, (neg_neg (1 : ℝ)).symm⟩]

theorem lastEnd_spec : (lastEnd P).1 = P.1 ∧ (lastEnd P).direction = P.direction := by
  obtain ⟨i, x | x⟩ := P <;> exact ⟨rfl, rfl⟩

/-- The two ends are the new pair. -/
theorem ends_new (a : Strand (addPair k P.1)) :
    (a = startEnd P ∨ a = lastEnd P) ↔ a = Strand.newPos k P.1 ∨ a = Strand.newNeg k P.1 := by
  obtain ⟨i, x | x⟩ := P
  · exact or_comm
  · exact Iff.rfl

/-- The arc runs between the two ends. -/
theorem strandPoint_ends : strandPoint P 0 = (startEnd P).point ∧
    strandPoint P Real.pi = (lastEnd P).point := by
  obtain ⟨h, h'⟩ := point_ends (σ := P.direction) (c₀ := startRadius P) (c₁ := endRadius P)
  refine ⟨h.trans ?_, h'.trans ?_⟩ <;> obtain ⟨i, x | x⟩ := P <;>
    simp [startEnd, lastEnd, startRadius, endRadius, Strand.direction, Strand.point_new]

theorem strandPoint_image : strandPoint P '' Icc 0 Real.pi = cupArc k P.1 '' Icc 0 Real.pi := by
  obtain ⟨i, x | x⟩ := P
  · rfl
  · have e : strandPoint (⟨i, Sum.inr x⟩ : Strand k) = fun t => cupArc k i (Real.pi - t) :=
      funext fun t => point_reverse t
    rw [e, show (fun t => cupArc k i (Real.pi - t)) = cupArc k i ∘ (fun t => Real.pi - t) from rfl,
      image_comp, image_const_sub_Icc, sub_self, sub_zero]

/-- An old strand is off the arc. -/
theorem point_notMem_arc {i : Fin m} (a : Strand k) (ha : a.1 = i) :
    a.point ∉ cupArc k i '' Icc 0 Real.pi := by
  have him : a.point.im = 0 := by obtain ⟨j, y | y⟩ := a <;> simp [Strand.point]
  obtain ⟨h1, h2, -⟩ := Strand.old_spec k i a
  have hne : ∀ b : Bool, a.point ≠ (Strand.born k i b).point := fun b h => by
    rw [← h2] at h
    exact Strand.old_ne_born a b (Strand.point_injective (h1.trans (ha.trans
      (Strand.fst_born b).symm)) h)
  obtain ⟨e1, e2⟩ := Strand.point_new k i
  refine cupArc_ne_of_im_nonneg k i him.ge ?_ ?_
  · rw [show ((-copyRadius (k.2 i) : ℝ) : ℂ) = -(copyRadius (k.2 i) : ℂ) by push_cast; rfl, ← e2]
    exact hne false
  · rw [← e1]
    exact hne true

theorem point_eq_re : ((P.point.re : ℝ) : ℂ) = P.point := by
  obtain ⟨j, y | y⟩ := P <;> simp [Strand.point]

theorem contDiff_strandPlace : ContDiff ℝ ∞ (strandPlace P) := contDiff_place _ _ _ _

/-- Outside its tails and the arc the strand stands at its place. -/
theorem strandPlace_of_outside {t : ℝ} (ht : t ≤ -(Real.pi / 2) ∨ 3 * Real.pi / 2 ≤ t) :
    strandPlace P t = P.point := by
  rw [strandPlace, place_of_outside ht, point_eq_re]

theorem strandPlace_of_mem {t : ℝ} (ht : t ∈ Icc (-(Real.pi / 4)) (5 * Real.pi / 4)) :
    strandPlace P t = strandPoint P t :=
  place_of_mem ht

/-- The strand meets no other old strand. -/
theorem strandPlace_ne {a : Strand k} (ha : a.1 = P.1) (hne : a ≠ P) (t : ℝ) :
    strandPlace P t ≠ a.point := by
  intro h
  have him : (strandPlace P t).im = 0 := by
    rw [h]; obtain ⟨j, y | y⟩ := a <;> simp [Strand.point]
  have hπ := Real.pi_pos
  rcases place_real (startRadius_mem P) (endRadius_mem P) him with e | rfl | rfl
  · exact hne (Strand.point_injective ha (h.symm.trans (e.trans (point_eq_re P))))
  · refine point_notMem_arc a ha ((strandPoint_image P) ▸ ⟨0, ⟨le_rfl, hπ.le⟩, ?_⟩)
    rw [← strandPlace_of_mem P ⟨by linarith, by linarith⟩, h]
  · refine point_notMem_arc a ha ((strandPoint_image P) ▸ ⟨Real.pi, ⟨hπ.le, le_rfl⟩, ?_⟩)
    rw [← strandPlace_of_mem P ⟨by linarith, by linarith⟩, h]

/-- The strand stays in the disc. -/
theorem norm_strandPlace_lt_one (t : ℝ) : ‖strandPlace P t‖ < 1 := by
  have h₀ := startRadius_mem P
  have h₁ := endRadius_mem P
  have hp : ‖((P.point.re : ℝ) : ℂ)‖ < 1 := by
    rw [point_eq_re]
    obtain ⟨j, y | y⟩ := P <;>
      simp [Strand.point, abs_of_pos (Strand.copyRadius_pos y), (copyRadius_mem_Ico y).2]
  have hz : ‖point P.direction (startRadius P) (endRadius P) t‖ < 1 := by
    rw [norm_point P.direction_eq, abs_of_pos (modulus_pos h₀ h₁ t)]
    have := max_lt h₀.2 h₁.2
    have := (modulus_mem h₀ h₁ t).2
    unfold margin at this
    linarith
  exact mem_ball_zero_iff.1 ((convex_ball (0 : ℂ) 1) (mem_ball_zero_iff.2 hp)
    (mem_ball_zero_iff.2 hz) (sub_nonneg.2 (weight_mem t).2) (weight_mem t).1 (by ring))

private theorem point_im_zero {t : ℝ} (ht : t ∈ Ioo (-Real.pi) (2 * Real.pi))
    (h : (strandPoint P t).im = 0) : t = 0 ∨ t = Real.pi := by
  have h₀ := startRadius_mem P
  have h₁ := endRadius_mem P
  rcases lt_trichotomy t 0 with ht' | ht' | ht'
  · exact absurd h (im_point_pos h₀ h₁ (Real.sin_neg_of_neg_of_neg_pi_lt ht' ht.1)).ne'
  · exact .inl ht'
  rcases lt_trichotomy t Real.pi with hp | hp | hp
  · exact absurd h (im_point_neg h₀ h₁ (Real.sin_pos_of_pos_of_lt_pi ht' hp)).ne
  · exact .inr hp
  · refine absurd h (im_point_pos h₀ h₁ ?_).ne'
    rw [← Real.sin_sub_two_pi t]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith)

/-- **The lowering as a function of the place**, zero near the old strands. -/
theorem exists_separation : ∃ β ∈ Ioc (0 : ℝ) (1 / 16),
    (∀ t, |t| ≤ β → (deriv (strandPoint P) t).re ≠ 0) ∧
    ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, h (strandPlace P t) = step β t) ∧
      ∀ a : Strand k, a.1 = P.1 → ∀ᶠ z in 𝓝 a.point, h z = 0 := by
  have hπ := Real.pi_gt_three
  have h₀ := startRadius_mem P
  have h₁ := endRadius_mem P
  have hc : Continuous (strandPoint P) := contDiff_point.continuous
  obtain ⟨hμ, -⟩ := margin_mem h₀ h₁
  -- the tails
  set T := strandPlace P ''
    (Icc (-(Real.pi / 2)) (-(Real.pi / 4)) ∪ Icc (5 * Real.pi / 4) (3 * Real.pi / 2)) with hT
  have hTc : IsClosed T := ((isCompact_Icc.union isCompact_Icc).image
    (contDiff_strandPlace P).continuous).isClosed
  have hTim : ∀ z ∈ T, 0 ≤ z.im := by
    rintro _ ⟨t, ht, rfl⟩
    have hs : Real.sin t < 0 := by
      rcases ht with ht | ht
      · exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1])
      · rw [← Real.sin_sub_two_pi t]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1])
    have := mul_nonneg (weight_mem t).1
      (im_point_pos (σ := P.direction) (t := t) h₀ h₁ hs).le
    simpa [strandPlace, place] using this
  have hends : ∀ s ∈ ({0, Real.pi} : Set ℝ), strandPoint P s ∉ T := by
    rintro s hs ⟨t, ht, e⟩
    have hs' : s ∈ Icc (0 : ℝ) Real.pi := by
      rcases hs with rfl | rfl <;> constructor <;> linarith
    have him : (strandPlace P t).im = 0 := by
      rw [e]
      rcases hs with rfl | rfl <;>
        simp [strandPoint, point]
    rcases place_real h₀ h₁ him with e' | rfl | rfl
    · refine point_notMem_arc P rfl ((strandPoint_image P) ▸ ⟨s, hs', ?_⟩)
      rw [← e]
      exact e'.trans (point_eq_re P)
    · rcases ht with ht | ht <;> linarith [ht.1, ht.2]
    · rcases ht with ht | ht <;> linarith [ht.1, ht.2]
  obtain ⟨d, hd, hd0, hd1⟩ : ∃ d > 0, (∀ t, |t| ≤ d → strandPoint P t ∉ T) ∧
      ∀ t, |t - Real.pi| ≤ d → strandPoint P t ∉ T := by
    have h := fun s hs => hc.continuousAt.preimage_mem_nhds
      (hTc.isOpen_compl.mem_nhds (hends s hs))
    obtain ⟨d, hd, hd'⟩ := Metric.mem_nhds_iff.1 (h 0 (by simp))
    obtain ⟨e, he, he'⟩ := Metric.mem_nhds_iff.1 (h Real.pi (by simp))
    refine ⟨min d e / 2, by positivity, fun t ht => hd' ?_, fun t ht => he' ?_⟩ <;>
      rw [Metric.mem_ball, Real.dist_eq]
    · rw [sub_zero]
      linarith [min_le_left d e]
    · linarith [min_le_right d e]
  set β := min (min (1 / 16) (margin (startRadius P) (endRadius P) / 4)) (d / 3)
  have hβ : 0 < β := lt_min (lt_min (by norm_num) (by linarith)) (by linarith)
  have hβ' : β ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hβd : 3 * β ≤ d := by linarith [min_le_right (min (1 / 16)
    (margin (startRadius P) (endRadius P) / 4)) (d / 3)]
  refine ⟨β, ⟨hβ, hβ'⟩, fun t ht => deriv_point_re_ne_zero h₀ h₁ P.direction_eq
    (ht.trans ((min_le_left _ _).trans (min_le_right _ _))), ?_⟩
  -- the places to avoid
  set B := Icc (-β) (Real.pi + 2 * β)
  set C₀ := strandPlace P '' (Icc (-(2 * Real.pi)) (-(2 * β)) ∪
    Icc (Real.pi + 3 * β) (2 * Real.pi)) ∪ (fun a : Strand k => a.point) '' {a | a.1 = P.1}
  have hC₀ : IsClosed C₀ := (((isCompact_Icc.union isCompact_Icc).image
    (contDiff_strandPlace P).continuous).union ((Set.toFinite _).image _).isCompact).isClosed
  have hwin : ∀ s ∈ B, s ∈ Icc (-(Real.pi / 4)) (5 * Real.pi / 4) ∧
      s ∈ Ioo (-(Real.pi / 2)) (3 * Real.pi / 2) := fun s hs => by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2]
  have hold : ∀ a : Strand k, a.1 = P.1 → ∀ s ∈ B, strandPoint P s ≠ a.point := by
    intro a ha s hs e
    have him : (strandPoint P s).im = 0 := by
      rw [e]; obtain ⟨j, y | y⟩ := a <;> simp [Strand.point]
    refine point_notMem_arc a ha ((strandPoint_image P) ▸ ⟨s, ?_, e⟩)
    rcases point_im_zero P ⟨by linarith [hs.1], by linarith [hs.2]⟩ him with rfl | rfl <;>
      constructor <;> linarith
  have hA : strandPoint P '' B ⊆ slit P.direction ∩ C₀ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hs', hs''⟩ := hwin s hs
    refine ⟨(angle_point h₀ h₁ P.direction_eq hs'').1, ?_⟩
    rintro (⟨t, ht, e⟩ | ⟨a, ha, e⟩)
    · by_cases h : t ≤ -(Real.pi / 2) ∨ 3 * Real.pi / 2 ≤ t
      · rw [strandPlace_of_outside P h] at e
        exact hold P rfl s hs e.symm
      rw [not_or, not_le, not_le] at h
      by_cases h' : t ∈ Icc (-(Real.pi / 4)) (5 * Real.pi / 4)
      · rw [strandPlace_of_mem P h'] at e
        have hts := point_injective h₀ h₁ P.direction_eq ⟨h.1, h.2⟩ hs'' e
        subst hts
        rcases ht with ht | ht <;> linarith [ht.1, ht.2, hs.1, hs.2]
      have htT : strandPoint P s ∈ T := by
        refine ⟨t, ?_, e⟩
        rw [mem_Icc, not_and_or, not_le, not_le] at h'
        rcases h' with h' | h'
        exacts [.inl ⟨h.1.le, h'.le⟩, .inr ⟨h'.le, h.2.le⟩]
      by_cases hs0 : |s| ≤ d
      · exact hd0 s hs0 htT
      by_cases hs1 : |s - Real.pi| ≤ d
      · exact hd1 s hs1 htT
      rw [abs_le, not_and_or, not_le, not_le] at hs0 hs1
      have hmid : s ∈ Ioo 0 Real.pi := by
        constructor <;> rcases hs0 with hs0 | hs0 <;> rcases hs1 with hs1 | hs1 <;>
          linarith [hs.1, hs.2]
      have := hTim _ htT
      linarith [im_point_neg (σ := P.direction) h₀ h₁
        (Real.sin_pos_of_pos_of_lt_pi hmid.1 hmid.2),
        show (strandPoint P s).im = (point P.direction (startRadius P) (endRadius P) s).im from rfl]
    · exact hold a ha s hs e.symm
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCU, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_Icc.image hc) ((isOpen_slit P.direction).inter hC₀.isOpen_compl) hA
  have hsm : ContDiff ℝ ∞ fun z => χ z * step β (angle P.direction z) := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ C
    · exact hχ.contDiffAt.mul
        ((contDiff_step β).contDiffAt.comp z (contDiffAt_angle (hCU hz).1))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hz] with y hy
      simp [hχ0 y hy]
  refine ⟨_, hsm, fun t => ?_, fun a ha => ?_⟩
  · have hang : ∀ t, t ∈ Icc (-(Real.pi / 4)) (5 * Real.pi / 4) →
        angle P.direction (strandPlace P t) = t := fun t ht => by
      rw [strandPlace_of_mem P ht]
      exact (angle_point h₀ h₁ P.direction_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
    by_cases htB : t ∈ B
    · rw [hang t (hwin t htB).1, strandPlace_of_mem P (hwin t htB).1,
        hχ1.self_of_nhdsSet _ ⟨t, htB, rfl⟩, one_mul]
    have hst : step β t = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at htB
      rcases htB with h | h
      exacts [step_of_le hβ h.le, step_of_ge hβ h.le]
    by_cases hgap : t ∈ Icc (-(2 * β)) (Real.pi + 3 * β)
    · rw [hang t ⟨by linarith [hgap.1], by linarith [hgap.2]⟩, hst, mul_zero]
    · suffices strandPlace P t ∈ C₀ by rw [hχ0 _ fun h => (hCU h).2 this, zero_mul, hst]
      by_cases hin : t ∈ Icc (-(2 * Real.pi)) (2 * Real.pi)
      · rw [mem_Icc, not_and_or, not_le, not_le] at hgap
        refine .inl ⟨t, ?_, rfl⟩
        rcases hgap with h | h
        exacts [.inl ⟨hin.1, h.le⟩, .inr ⟨h.le, hin.2⟩]
      · refine .inr ⟨P, rfl, ?_⟩
        rw [mem_Icc, not_and_or, not_le, not_le] at hin
        refine (strandPlace_of_outside P ?_).symm
        rcases hin with h | h
        exacts [.inl (by linarith), .inr (by linarith)]
  · filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => (hCU h).2 (.inr ⟨a, ha, rfl⟩)]
      with z hz
    rw [hχ0 z hz, zero_mul]

end Lasagna.Cup

end
