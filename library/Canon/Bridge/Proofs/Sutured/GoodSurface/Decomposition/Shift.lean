/-
The picture carried to shifted annuli along lines.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.Lines
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.Zone

/-!
# Shifting the annuli along lines

When the top of the annulus on the lines moves with a profile, the lines are moved so that the old
annulus and bands, over each position, go onto the new ones.  The band is then new about the
corners on the lines and carried along elsewhere.

## Main results

* `Sutured.GoodSurface.Lines.exists_shift`
-/

open Set Function Topology Filter

noncomputable section

namespace Sutured.GoodSurface

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- A band avoids the interior of the annuli when the ends of its curves there are not isolated in
the curves. -/
theorem Picture.band_notMem_interior (p : Picture X E)
    (hdense : p.annuli ∩ p.curves ⊆ closure (p.curves \ p.annuli))
    (a : ↥(p.part 1 ∩ p.part (-1)) × Icc (-1 : ℝ) 1) : p.band a ∉ interior p.annuli := fun h => by
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (isOpen_interior.preimage
    (p.isEmbedding_band.continuous.comp (continuous_id.prodMk (continuous_const (y := a.2)))))
  have haO : (a.1 : X) ∈ O := (Set.ext_iff.1 hOU a.1).2 h
  obtain ⟨w, hwO, hwK, hwA⟩ := mem_closure_iff.1
    (hdense ⟨p.mem_annuli a (interior_subset h), a.1.2⟩) O hO haO
  have := (Set.ext_iff.1 hOU ⟨w, hwK⟩).1 hwO
  exact hwA (p.mem_annuli (⟨w, hwK⟩, a.2) (interior_subset this))

variable [T2Space X]

/-- Motions in disjoint strips make up one motion. -/
theorem exists_planeMotions {J : Type} [Finite J] {f : J → ℝ × ℝ → X}
    (hf : ∀ j, IsOpenEmbedding (f j))
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (r : J → ℝ × ℝ ≃ₜ ℝ × ℝ) {C : J → Set (ℝ × ℝ)} (hC : ∀ j, IsCompact (C j))
    (hout : ∀ j, ∀ x ∉ C j, r j x = x) :
    ∃ Φ : X ≃ₜ X, IsPlaneMotion Φ ∧ (∀ j q, Φ (f j q) = f j (r j q)) ∧
      ∀ y, (∀ j q, f j q = y → r j q = q) → Φ y = y := by
  classical
  cases nonempty_fintype J
  suffices ∀ S : Finset J, ∃ Φ : X ≃ₜ X, IsPlaneMotion Φ ∧
      (∀ j ∈ S, ∀ q, Φ (f j q) = f j (r j q)) ∧ (∀ j ∉ S, ∀ q, Φ (f j q) = f j q) ∧
      ∀ y, (∀ j ∈ S, ∀ q, f j q = y → r j q = q) → Φ y = y by
    obtain ⟨Φ, hΦ, hin, -, hfix⟩ := this Finset.univ
    exact ⟨Φ, hΦ, fun j => hin j (Finset.mem_univ j), fun y h => hfix y fun j _ => h j⟩
  intro S
  induction S using Finset.induction with
  | empty =>
    exact ⟨Homeomorph.refl X, .refl, fun _ h => absurd h (Finset.notMem_empty _),
      fun _ _ _ => rfl, fun _ _ => rfl⟩
  | @insert j S hjS ih =>
    obtain ⟨Φ, hΦ, hin, hother, hfix⟩ := ih
    obtain ⟨χ, hχ, hχin, hχfix⟩ := exists_planeMotion (hf j) (r j) (hC j) (hout j)
    have hχo : ∀ i ≠ j, ∀ q, χ (f i q) = f i q := fun i hi q => hχfix _ fun h =>
      disjoint_left.1 (hd hi) (mem_range_self q) (image_subset_range _ _ h)
    refine ⟨Φ.trans χ, .trans hΦ hχ, fun i hi q => ?_, fun i hi q => ?_, fun y hy => ?_⟩
    · show χ (Φ (f i q)) = _
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hother i hjS, hχin]
      · rw [hin i hi, hχo i fun h => hjS (h ▸ hi)]
    · show χ (Φ (f i q)) = _
      rw [hother i fun h => hi (Finset.mem_insert_of_mem h),
        hχo i fun h => hi (h ▸ Finset.mem_insert_self _ _)]
    · show χ (Φ y) = y
      rw [hfix y fun i hi => hy i (Finset.mem_insert_of_mem hi)]
      by_cases h : y ∈ range (f j)
      · obtain ⟨q, rfl⟩ := h
        rw [hχin, hy j (Finset.mem_insert_self _ _) q rfl]
      · exact hχfix y fun h' => h (image_subset_range _ _ h')

/-- A continuous function that is constant off `[-1, 1]` is bounded. -/
theorem exists_abs_le {c : ℝ → ℝ} (hc : Continuous c) {k : ℝ} (hk : ∀ u, 1 ≤ |u| → c u = k) :
    ∃ R, ∀ u, |c u| ≤ R := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1) hc.continuousOn
  refine ⟨max R |k|, fun u => ?_⟩
  rcases le_or_gt 1 |u| with h | h
  · rw [hk u h]
    exact le_max_right _ _
  · exact ((Real.norm_eq_abs _).symm.trans_le (hR u (abs_le.1 h.le))).trans (le_max_left _ _)


namespace Profile

variable (a : Profile) {L ε : ℝ}

/-- The band keeps to the interval of the push and outside it. -/
theorem abs_bandMap_fst_lt_iff {v : ℝ × ℝ} (hv : v ∈ a.bandDomain) :
    |(a.bandMap L ε v).1| < 1 ↔ |v.1| < 1 := by
  show |a.shift v.1 (|v.2|)| < 1 ↔ _
  rcases le_or_gt 1 |v.1| with h | h
  · rw [a.shift_of_one_le h]
  refine iff_of_true ?_ h
  have hm := a.strictMono_shift (abs_mem hv.2)
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  have e₁ := hm h₁
  have e₂ := hm h₂
  simp only at e₁ e₂
  rw [a.shift_of_one_le (u := -1) (by simp)] at e₁
  rw [a.shift_of_one_le (u := 1) (by simp)] at e₂
  exact abs_lt.2 ⟨e₁, e₂⟩

/-- The band meets the annulus only on the corner and over the ends of the annulus. -/
theorem level_eq_zero_of_bandMap_mem (hε : 0 < ε) {v : ℝ × ℝ} (hv : v ∈ a.bandDomain)
    (h₀ : (a.bandMap L ε v).2 ∈ Icc 0 L)
    (h₁ : (a.bandMap L ε v).2 ≤ a.level (a.bandMap L ε v).1) : v.2 = 0 ∨ a.level v.1 = 0 := by
  refine or_iff_not_imp_left.2 fun ht => le_antisymm hv.1 (le_of_not_gt fun hneg => ?_)
  have hpos : 0 < ε * -a.level v.1 := mul_pos hε (neg_pos.2 hneg)
  simp only [bandMap, mem_Icc] at h₀ h₁
  rcases le_or_gt 0 v.2 with h | h
  · rw [if_pos h] at h₀ h₁
    have hlt := mul_pos (h.lt_of_ne' ht) hpos
    have hb : a.base L (a.shift v.1 |v.2|) + ε * v.2 * -a.level v.1 ≤
        a.base L (a.shift v.1 |v.2|) := (le_min h₀.2 h₁).trans (le_max_right _ _)
    nlinarith
  · rw [if_neg h.not_ge] at h₀
    nlinarith [h₀.1, mul_pos (neg_pos.2 h) hpos]

end Profile

namespace Lines

variable {p : Picture X E} {J : Type} (Λ : Lines p J) (a : J → Profile)

/-- The profile seen from an end of the segment. -/
def cornerProfile (j : J) (b : Bool) : Profile :=
  if b then (a j).reflect (Λ.length j) else a j

/-- What the annulus and the bands are to fill over a position, at a scale `ε` of the bands. -/
def core (ε : J → ℝ) (j : J) (u : ℝ) : Set ℝ :=
  Icc ((a j).coreLo (Λ.length j) (ε j) u) ((a j).coreHi (Λ.length j) (ε j) u)

omit [T2Space X] in
/-- Any two axes of corners are disjoint. -/
theorem corner_axis_unique {j j' : J} {b b' : Bool} {u u' : ℝ}
    (he : Λ.corner j b (u, 0) = Λ.corner j' b' (u', 0)) : j = j' ∧ b = b' ∧ u = u' := by
  obtain rfl : j = j' := by
    by_contra hne
    exact disjoint_left.1 (Λ.disjoint hne) (mem_range_self (Λ.flip j b (u, 0))) ⟨_, he.symm⟩
  have he' := (Λ.isOpenEmbedding j).injective he
  rw [Λ.flip_apply, Λ.flip_apply] at he'
  have hL := Λ.length_pos j
  obtain ⟨hu, hs⟩ := Prod.ext_iff.1 he'
  cases b <;> cases b' <;> simp at hs <;> first | exact ⟨rfl, rfl, hu⟩ | (exfalso; linarith)

omit [T2Space X] in
theorem chart_eq_corner (j : J) (b : Bool) (q : ℝ × ℝ) :
    Λ.chart j q = Λ.corner j b (Λ.flip j b q) := by
  rw [corner, comp_apply, Λ.flip_apply, Λ.flip_apply]
  cases b <;> simp

omit [T2Space X] in
/-- On a line the curves of the old picture are the axes of corners with a band. -/
theorem exists_corner_of_mem_curves {j : J} {v : ℝ × ℝ} (h : Λ.chart j v ∈ p.curves) :
    ∃ b, Λ.cornerTop j b < 0 ∧ Λ.chart j v = Λ.corner j b (v.1, 0) := by
  obtain ⟨u, s⟩ := v
  obtain ⟨h₁, h₂⟩ := (Λ.mem_curves_iff j _).1 h
  rcases eq_of_upperEnd_le_lowerEnd (Λ.length_pos j) h₁ h₂ with ⟨hs, hl⟩ | ⟨hs, hl⟩ <;>
    simp only at hs <;> subst hs
  · refine ⟨false, lt_of_le_of_ne hl (Λ.top_ne_zero j), ?_⟩
    rw [corner, comp_apply, Λ.flip_apply]
    simp
  · refine ⟨true, ?_, ?_⟩
    · have := lt_of_le_of_ne hl (Ne.symm (Λ.top_ne_length j))
      simp only [cornerTop, if_true]
      linarith
    · rw [corner, comp_apply, Λ.flip_apply]
      simp

omit [T2Space X] in
/-- A scale of the bands that meets the widths at the corners with a band. -/
theorem exists_scale {κ : J → Bool → ℝ} (hκ : ∀ j b, 0 < κ j b) :
    ∃ ε : J → ℝ, (∀ j, 0 < ε j) ∧
      ∀ j b, Λ.cornerTop j b < 0 → ε j * -Λ.cornerTop j b = κ j b := by
  have hone : ∀ j, ¬ (Λ.cornerTop j false < 0 ∧ Λ.cornerTop j true < 0) := fun j h => by
    simp [cornerTop] at h
    linarith [h.1, h.2, Λ.length_pos j]
  refine ⟨fun j => if Λ.cornerTop j false < 0 then κ j false / -Λ.cornerTop j false
    else if Λ.cornerTop j true < 0 then κ j true / -Λ.cornerTop j true else 1, fun j => ?_,
    fun j b h => ?_⟩
  · dsimp only
    split_ifs with h h'
    exacts [div_pos (hκ j false) (neg_pos.2 h), div_pos (hκ j true) (neg_pos.2 h'), one_pos]
  · dsimp only
    cases b
    · rw [if_pos h]
      exact div_mul_cancel₀ _ (neg_pos.2 h).ne'
    · rw [if_neg (fun h' => hone j ⟨h', h⟩), if_pos h]
      exact div_mul_cancel₀ _ (neg_pos.2 h).ne'

variable (hend : ∀ j u, 1 ≤ |u| → (a j).level u = Λ.top j) {ε : J → ℝ}
include hend

omit [T2Space X] in
theorem cornerProfile_level_of_one_le (j : J) (b : Bool) {u : ℝ} (hu : 1 ≤ |u|) :
    (Λ.cornerProfile a j b).level u = Λ.cornerTop j b := by
  cases b <;> simp [cornerProfile, cornerTop, Profile.reflect, hend j u hu]

omit [T2Space X] in
theorem cornerProfile_weight_of_one_le (j : J) (b : Bool) {u : ℝ} (hu : 1 ≤ |u|) :
    (Λ.cornerProfile a j b).back u 1 = u ∧
      (Λ.cornerProfile a j b).weight u = max (-Λ.cornerTop j b) 0 := by
  have h := (Λ.cornerProfile a j b).back_of_one_le Profile.one_mem hu
  exact ⟨h, by rw [Profile.weight, h, Λ.cornerProfile_level_of_one_le a hend j b hu]⟩

omit [T2Space X] in
theorem core_const (j : J) {u : ℝ} (hu : 1 ≤ |u|) :
    (a j).coreLo (Λ.length j) (ε j) u = (a j).coreLo (Λ.length j) (ε j) 2 ∧
      (a j).coreHi (Λ.length j) (ε j) u = (a j).coreHi (Λ.length j) (ε j) 2 := by
  have h2 : (1 : ℝ) ≤ |(2 : ℝ)| := by norm_num
  have ew : ∀ b, (Λ.cornerProfile a j b).weight u = (Λ.cornerProfile a j b).weight 2 := fun b => by
    rw [(Λ.cornerProfile_weight_of_one_le a hend j b hu).2,
      (Λ.cornerProfile_weight_of_one_le a hend j b h2).2]
  have eb : ∀ b, (Λ.cornerProfile a j b).base (Λ.length j) u =
      (Λ.cornerProfile a j b).base (Λ.length j) 2 := fun b => by
    simp only [Profile.base, Λ.cornerProfile_level_of_one_le a hend j b hu,
      Λ.cornerProfile_level_of_one_le a hend j b h2]
  have e1 : (a j).weight u = (a j).weight 2 := ew false
  have e2 : ((a j).reflect (Λ.length j)).weight u = ((a j).reflect (Λ.length j)).weight 2 := ew true
  have e3 : (a j).base (Λ.length j) u = (a j).base (Λ.length j) 2 := eb false
  have e4 : ((a j).reflect (Λ.length j)).base (Λ.length j) u =
      ((a j).reflect (Λ.length j)).base (Λ.length j) 2 := eb true
  constructor
  · simp only [Profile.coreLo, Profile.coreHi, Profile.reflect_reflect, e1, e2, e4]
  · simp only [Profile.coreHi, e1, e2, e3]

variable (hov : ∀ j, 10 * (a j).push * (a j).bend ^ 2 < min (Λ.length j) 2) (hε : ∀ j, 0 < ε j)
include hov hε

omit [T2Space X] hend in
/-- The core is the annulus and the bands at the two corners. -/
theorem mem_core_iff (j : J) (x s : ℝ) : s ∈ Λ.core a ε j x ↔
    (s ∈ Icc 0 (Λ.length j) ∧ s ∈ Icc ((a j).level x - 2) ((a j).level x)) ∨
      ∃ b, ∃ v ∈ (Λ.cornerProfile a j b).bandDomain,
        (Λ.cornerProfile a j b).bandMap (Λ.length j) (ε j) v = Λ.flip j b (x, s) := by
  rw [core, (a j).mem_core_iff (Λ.length_pos j) (hov j) (hε j).le]
  refine or_congr Iff.rfl ?_
  have key : ∀ b, (∃ v ∈ (Λ.cornerProfile a j b).bandDomain,
      (Λ.cornerProfile a j b).bandMap (Λ.length j) (ε j) v = Λ.flip j b (x, s)) ↔ _ := fun b =>
    Set.ext_iff.1 ((Λ.cornerProfile a j b).image_bandMap (L := Λ.length j) (hε j))
      (Λ.flip j b (x, s))
  rw [Bool.exists_bool, key, key]
  simp only [mem_ofPred_eq, Λ.flip_apply]
  rfl

variable {κ : J → Bool → ℝ} (hεκ : ∀ j b, Λ.cornerTop j b < 0 → ε j * -Λ.cornerTop j b = κ j b)
include hεκ

omit [T2Space X] hε in
/-- Off `|u| < 1` the core is the annulus or a straight band. -/
theorem core_two_cases (j : J) :
    (∀ b, ¬ Λ.cornerTop j b < 0) ∧ 0 < Λ.top j ∧ Λ.top j < Λ.length j + 2 ∧
      (a j).coreLo (Λ.length j) (ε j) 2 = lowerEnd (Λ.length j) (Λ.top j) ∧
      (a j).coreHi (Λ.length j) (ε j) 2 = upperEnd (Λ.length j) (Λ.top j) ∨
    ∃ b, Λ.cornerTop j b < 0 ∧
      ∀ u s, s ∈ Λ.core a ε j 2 ↔ |(Λ.flip j b (u, s)).2| ≤ κ j b := by
  have h2 : (1 : ℝ) ≤ |(2 : ℝ)| := by norm_num
  have hL := Λ.length_pos
  let cp := fun b => Λ.cornerProfile a j b
  have hw := fun b => Λ.cornerProfile_weight_of_one_le a hend j b h2
  have hcend := fun b => Λ.cornerProfile_level_of_one_le a hend j b h2
  have hcov : ∀ b, 10 * (cp b).push * (cp b).bend ^ 2 < min (Λ.length j) 2 := by
    intro b
    cases b <;> exact hov j
  by_cases hb : ∃ b, Λ.cornerTop j b < 0
  · obtain ⟨b, hb⟩ := hb
    have hb' : (cp b).level ((cp b).back 2 1) ≤ 0 := by
      rw [(hw b).1, hcend b]
      exact hb.le
    obtain ⟨hl, hh⟩ := (cp b).core_eq_of_weight (ε := ε j) (hL j) (hcov b) hb'
    have hw' : ε j * (cp b).weight 2 = κ j b := by
      rw [(hw b).2, max_eq_left (neg_pos.2 hb).le, hεκ j b hb]
    have hbase : (cp b).base (Λ.length j) 2 = 0 :=
      (cp b).base_eq_zero ((hcend b).trans_le hb.le)
    rw [hw'] at hl hh
    rw [hbase, zero_add] at hh
    refine Or.inr ⟨b, hb, fun u s => ?_⟩
    rw [Λ.flip_apply, abs_le, core]
    cases b
    · have e₁ : (a j).coreLo (Λ.length j) (ε j) 2 = -κ j false := hl
      have e₂ : (a j).coreHi (Λ.length j) (ε j) 2 = κ j false := hh
      simp [e₁, e₂]
    · have e₁ : (a j).coreLo (Λ.length j) (ε j) 2 = Λ.length j - κ j true := by
        rw [show (a j).coreLo (Λ.length j) (ε j) 2 =
          Λ.length j - (cp true).coreHi (Λ.length j) (ε j) 2 from rfl, hh]
      have e₂ : (a j).coreHi (Λ.length j) (ε j) 2 = Λ.length j + κ j true := by
        rw [Profile.coreHi_eq_sub,
          show ((a j).reflect (Λ.length j)).coreLo (Λ.length j) (ε j) 2 = -κ j true from hl]
        ring
      simp only [e₁, e₂, if_true, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · push Not at hb
    have h₀ : 0 < Λ.top j := lt_of_le_of_ne (hb false) (Ne.symm (Λ.top_ne_zero j))
    have h₂ : Λ.top j < Λ.length j + 2 := lt_of_le_of_ne (by
      have := hb true
      simp [cornerTop] at this
      linarith) (Λ.top_ne_length j)
    have w0 : (a j).weight 2 = 0 := by
      rw [show (a j).weight 2 = _ from (hw false).2, max_eq_right (neg_nonpos.2 (hb false))]
    have w1 : ((a j).reflect (Λ.length j)).weight 2 = 0 := by
      rw [show ((a j).reflect (Λ.length j)).weight 2 = _ from (hw true).2,
        max_eq_right (neg_nonpos.2 (hb true))]
    refine Or.inl ⟨fun b => (hb b).not_gt, h₀, h₂, ?_, ?_⟩
    · simp only [Profile.coreLo, Profile.coreHi, Profile.reflect_reflect, w0, w1, mul_zero,
        add_zero, (a j).reflect_base (hL j).le, hend j 2 h2, lowerEnd]
    · simp only [Profile.coreHi, w0, w1, mul_zero, add_zero, Profile.base, hend j 2 h2, upperEnd]

omit [T2Space X] hε in
/-- In a prepared picture the zone over `|u| ≤ 1` is in annuli and band, and a band curve that
meets it starts at a corner there. -/
theorem zone_spec (hdense : p.annuli ∩ p.curves ⊆ closure (p.curves \ p.annuli))
    {ψ : X ≃ₜ X} (hψ : p.Keeps ψ) {e : J → Bool → ℝ}
    (hκe : ∀ j b, 0 < κ j b ∧ κ j b < Λ.length j ∧ (e j b = 1 ∨ e j b = -1))
    (hfree : ∀ j, 0 < Λ.top j → Λ.top j < Λ.length j + 2 → ∀ u, |u| ≤ 1 →
      Λ.chart j (u, lowerEnd (Λ.length j) (Λ.top j)) ∉ range (ψ ∘ p.band) ∧
        Λ.chart j (u, upperEnd (Λ.length j) (Λ.top j)) ∉ range (ψ ∘ p.band))
    (hstrip : ∀ j b, Λ.cornerTop j b < 0 → ∀ (z : ↥(p.part 1 ∩ p.part (-1))) (u : ℝ), |u| ≤ 2 →
      (z : X) = Λ.corner j b (u, 0) → ∀ t : Icc (-1 : ℝ) 1,
        ψ (p.band (z, t)) = Λ.corner j b (u, e j b * κ j b * t))
    (j : J) (u : ℝ) (hu : |u| ≤ 1) (s : ℝ) (hs : s ∈ Λ.core a ε j 2) :
    Λ.chart j (u, s) ∈ p.annuli ∪ range (ψ ∘ p.band) ∧
      ∀ w, ψ (p.band w) = Λ.chart j (u, s) →
        ∃ b, Λ.cornerTop j b < 0 ∧ (w.1 : X) = Λ.corner j b (u, 0) := by
  rcases Λ.core_two_cases a hend hov hεκ j with ⟨-, h₀, h₂, e₁, e₂⟩ | ⟨b, hb, hiff⟩
  · rw [core, e₁, e₂] at hs
    have hL := Λ.length_pos j
    refine ⟨Or.inl ((Λ.mem_annuli_iff j _).2 ?_), fun w hw => False.elim ?_⟩
    · have h₁ := hs.1
      have h₃ := hs.2
      simp only [lowerEnd, upperEnd, max_le_iff, le_max_iff, le_min_iff, min_le_iff] at h₁ h₃
      obtain ⟨hs0, hsl⟩ := h₁
      refine ⟨⟨hs0, ?_⟩, ?_, ?_⟩ <;> rcases h₃ with h₃ | ⟨h₃, h₃'⟩ <;> rcases hsl with hsl | hsl <;>
        linarith
    obtain ⟨f₁, f₂⟩ := hfree j h₀ h₂ u hu
    rcases hs.1.eq_or_lt with h | h
    · exact f₁ ⟨w, by rw [h]; exact hw⟩
    rcases hs.2.eq_or_lt with h' | h'
    · exact f₂ ⟨w, by rw [← h']; exact hw⟩
    refine (p.map hψ).band_notMem_interior hdense w (interior_maximal ?_
      ((Λ.isOpenEmbedding j).isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
      (show ψ (p.band w) ∈ Λ.chart j '' (univ ×ˢ Ioo _ _) from
        ⟨(u, s), ⟨mem_univ _, h, h'⟩, hw.symm⟩))
    rintro _ ⟨⟨u', s'⟩, ⟨-, hs₁, hs₂⟩, rfl⟩
    refine (Λ.mem_annuli_iff j _).2 ?_
    simp only [lowerEnd, upperEnd, max_lt_iff, lt_max_iff, lt_min_iff, min_lt_iff] at hs₁ hs₂
    obtain ⟨hs0, hsl⟩ := hs₁
    refine ⟨⟨hs0.le, ?_⟩, ?_, ?_⟩ <;> rcases hs₂ with hs₂ | ⟨hs₂, hs₂'⟩ <;>
      rcases hsl with hsl | hsl <;> dsimp only <;> linarith
  have hs' := (hiff u s).1 hs
  obtain ⟨hκ, -, he⟩ := hκe j b
  set s' := (Λ.flip j b (u, s)).2
  have he0 : e j b * κ j b ≠ 0 := by rcases he with h | h <;> simp [h, hκ.ne']
  have ht : s' / (e j b * κ j b) ∈ Icc (-1 : ℝ) 1 := by
    refine abs_le.1 ?_
    rw [abs_div, abs_mul, abs_of_pos hκ, show |e j b| = 1 by rcases he with h | h <;> simp [h],
      one_mul, div_le_one hκ]
    exact hs'
  let z : ↥(p.part 1 ∩ p.part (-1)) := ⟨Λ.corner j b (u, 0), Λ.corner_axis_mem hb u⟩
  have hz : ψ (p.band (z, ⟨_, ht⟩)) = Λ.chart j (u, s) := by
    rw [hstrip j b hb z u (by linarith) rfl, Λ.chart_eq_corner j b (u, s), mul_div_cancel₀ _ he0]
    exact congrArg _ (Prod.ext (by rw [Λ.flip_apply]) rfl)
  exact ⟨Or.inr ⟨_, hz⟩, fun w hw => ⟨b, hb,
    congrArg (fun w => (w.1 : X)) (p.isEmbedding_band.injective (ψ.injective (hw.trans hz.symm)))⟩⟩

omit hεκ in
/-- The lines are moved so that the zone goes onto the core over each position. -/
theorem exists_lineShift [Finite J] (htr : ∀ j u, (a j).level u = 0 → (a j).slope u ≠ 0)
    (htr' : ∀ j u, (a j).level u = Λ.length j + 2 → (a j).slope u ≠ 0) :
    ∃ (Φ : X ≃ₜ X) (r : J → ℝ × ℝ ≃ₜ ℝ × ℝ), IsPlaneMotion Φ ∧
      (∀ j x, Φ (Λ.chart j x) = Λ.chart j (r j x)) ∧ (∀ j x, (r j x).1 = x.1) ∧
      (∀ y, (∀ j v, |v.1| < 1 → Λ.chart j v ≠ y) → Φ y = y) ∧
      ∀ j x, ((r j x).2 ∈ Λ.core a ε j x.1 ↔ x.2 ∈ Λ.core a ε j 2) ∧
        ((r j x).2 < (a j).coreLo (Λ.length j) (ε j) x.1 ↔
          x.2 < (a j).coreLo (Λ.length j) (ε j) 2) ∧
        ((a j).coreHi (Λ.length j) (ε j) x.1 < (r j x).2 ↔
          (a j).coreHi (Λ.length j) (ε j) 2 < x.2) := by
  let lo := fun j u => (a j).coreLo (Λ.length j) (ε j) u
  let hi := fun j u => (a j).coreHi (Λ.length j) (ε j) u
  have hoff : ∀ j u, 1 ≤ |u| → lo j u = lo j 2 ∧ hi j u = hi j 2 := fun j u hu =>
    Λ.core_const a hend j hu
  have hmove : ∀ j, ∃ (r : ℝ × ℝ ≃ₜ ℝ × ℝ) (C : Set (ℝ × ℝ)), IsCompact C ∧
      (∀ x ∉ C, r x = x) ∧ (∀ x : ℝ × ℝ, 1 ≤ |x.1| → r x = x) ∧ (∀ x, (r x).1 = x.1) ∧
      (∀ u, StrictMono fun s => (r (u, s)).2) ∧
      ∀ u, (r (u, lo j 2)).2 = lo j u ∧ (r (u, hi j 2)).2 = hi j u := by
    intro j
    have hlt : ∀ u, lo j u < hi j u := fun u =>
      (a j).coreLo_lt_coreHi (Λ.length_pos j) (hov j) (hε j) (htr j) (htr' j) u
    obtain ⟨R₁, hR₁⟩ := exists_abs_le (a j).continuous_coreLo fun u hu => (hoff j u hu).1
    obtain ⟨R₂, hR₂⟩ := exists_abs_le (a j).continuous_coreHi fun u hu => (hoff j u hu).2
    obtain ⟨r, hout, hfst, hmono, hr⟩ := exists_lineMove (a := fun _ => lo j 2)
      (b := fun _ => hi j 2) (a' := lo j) (b' := hi j) continuous_const continuous_const
      (a j).continuous_coreLo (a j).continuous_coreHi (fun _ => hlt 2) hlt
      (I := Ioo (-1) 1) (R := max R₁ R₂ + 1)
      (fun u => by
        have := abs_le.1 (hR₁ 2)
        have := abs_le.1 (hR₂ 2)
        have := abs_le.1 (hR₁ u)
        have := abs_le.1 (hR₂ u)
        have := le_max_left R₁ R₂
        have := le_max_right R₁ R₂
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [lo, hi] <;> linarith)
      (fun u hu => hoff j u (not_lt.1 fun h => hu (abs_lt.1 h)))
    refine ⟨r, Icc (-1) 1 ×ˢ Icc (-(max R₁ R₂ + 1)) (max R₁ R₂ + 1),
      isCompact_Icc.prod isCompact_Icc, fun x hx => hout x fun h => hx ⟨Ioo_subset_Icc_self h.1, h.2⟩,
      fun x hx => hout x fun h => (abs_lt.2 h.1).not_ge hx, hfst, hmono,
      fun u => ⟨by rw [(hr u).1], by rw [(hr u).2.1]⟩⟩
  choose r C hC hout hrout hrfst hrmono hr using hmove
  obtain ⟨Φ, hΦ, hin, hfix⟩ := exists_planeMotions Λ.isOpenEmbedding Λ.disjoint r hC hout
  refine ⟨Φ, r, hΦ, hin, hrfst, fun y hy => hfix y fun j v hv =>
    hrout j v (not_lt.1 fun h => hy j v h hv), ?_⟩
  rintro j ⟨u, s⟩
  obtain ⟨e₁, e₂⟩ := hr j u
  simp only [core, mem_Icc, lo, hi] at e₁ e₂ ⊢
  rw [← e₁, ← e₂]
  exact ⟨and_congr (hrmono j u).le_iff_le (hrmono j u).le_iff_le, (hrmono j u).lt_iff_lt,
    (hrmono j u).lt_iff_lt⟩

omit hend hov hε hεκ

variable [CompactSpace X] [Finite J]

/-- **Shifted annuli.**  When the annulus on the lines moves along profiles a motion carries the old
picture to a band picture for the new annuli and parts. -/
theorem exists_shift (hM : p.HasModels) (hfin : (p.annuli ∩ p.curves).Finite)
    (hdense : p.annuli ∩ p.curves ⊆ closure (p.curves \ p.annuli))
    (hX : ∀ f : ℝ × ℝ → X, Continuous f → Injective f → IsOpenEmbedding f)
    (hchart : ∀ x : X, ∃ f : ℝ × ℝ → X, IsOpenEmbedding f ∧ f 0 = x)
    (hend : ∀ j u, 1 ≤ |u| → (a j).level u = Λ.top j)
    (htr : ∀ j u, (a j).level u = 0 → (a j).slope u ≠ 0)
    (htr' : ∀ j u, (a j).level u = Λ.length j + 2 → (a j).slope u ≠ 0)
    (hov : ∀ j, 10 * (a j).push * (a j).bend ^ 2 < min (Λ.length j) 2)
    {A : Set X} {P : ℤˣ → Set X} (hP : ∀ σ, IsClosed (P σ))
    (hA : ∀ j q, Λ.chart j q ∈ A ↔
      q.2 ∈ Icc 0 (Λ.length j) ∧ q.2 ∈ Icc ((a j).level q.1 - 2) ((a j).level q.1))
    (hPp : ∀ j q, Λ.chart j q ∈ P 1 ↔ upperEnd (Λ.length j) ((a j).level q.1) ≤ q.2)
    (hPm : ∀ j q, Λ.chart j q ∈ P (-1) ↔ q.2 ≤ lowerEnd (Λ.length j) ((a j).level q.1))
    (hsame : ∀ x, (∀ j q, |q.1| < 1 → Λ.chart j q ≠ x) →
      (x ∈ A ↔ x ∈ p.annuli) ∧ ∀ σ, x ∈ P σ ↔ x ∈ p.part σ) :
    ∃ (ψ : X ≃ₜ X) (d : ↥(P 1 ∩ P (-1)) × Icc (-1 : ℝ) 1 → X), IsPlaneMotion ψ ∧ IsEmbedding d ∧
      (∀ z, d (z, ⟨0, by norm_num⟩) = z) ∧ (∀ w, d w ∈ A → (w.1 : X) ∈ A) ∧
      ψ '' (p.annuli ∪ range p.band) = A ∪ range d ∧
      ∀ σ, ψ '' (p.part σ \ (p.annuli ∪ range p.band)) = P σ \ (A ∪ range d) := by
  classical
  cases nonempty_fintype J
  obtain ⟨ψ₀, hψ₀, hfree, κ, e, hκe, hstrip⟩ := Λ.exists_prepared hM hfin hX hchart
  obtain ⟨ε, hε, hεκ⟩ := Λ.exists_scale fun j b => (hκe j b).1
  obtain ⟨Φ, r, hΦ, hΦin, hrfst, hΦoff, hcore⟩ := Λ.exists_lineShift a hend hov hε htr htr'
  have hzone := Λ.zone_spec a hend hov hεκ hdense hψ₀ hκe hfree hstrip
  let cp := fun j b => Λ.cornerProfile a j b
  have hctr : ∀ j b u, (cp j b).level u = 0 → (cp j b).slope u ≠ 0 := by
    intro j b u hu
    cases b
    · exact htr j u hu
    · exact neg_ne_zero.2 (htr' j u (by
        have : Λ.length j + 2 - (a j).level u = 0 := hu
        linarith))
  have hcov : ∀ j b, 10 * (cp j b).push * (cp j b).bend ^ 2 < min (Λ.length j) 2 := by
    intro j b
    cases b <;> exact hov j
  have hctop : ∀ j b, Λ.cornerTop j b ≠ 0 := by
    intro j b
    cases b
    · exact Λ.top_ne_zero j
    · intro h
      exact Λ.top_ne_length j (by simp [cornerTop] at h; linarith)
  have he2 : ∀ j b, e j b * e j b = 1 := fun j b => by
    rcases (hκe j b).2.2 with h | h <;> simp [h]
  have hL := Λ.length_pos
  have hnewK : ∀ j v, Λ.chart j v ∈ P 1 ∩ P (-1) → ∃ b, Λ.chart j v = Λ.corner j b (v.1, 0) ∧
      (cp j b).level v.1 ≤ 0 := by
    rintro j ⟨u, s⟩ ⟨h₁, h₂⟩
    rcases eq_of_upperEnd_le_lowerEnd (hL j) ((hPp j _).1 h₁) ((hPm j _).1 h₂) with
      ⟨hs, hl⟩ | ⟨hs, hl⟩
    · refine ⟨false, ?_, hl⟩
      rw [corner, comp_apply, Λ.flip_apply]
      simp only at hs
      simp [hs]
    · refine ⟨true, ?_, ?_⟩
      · rw [corner, comp_apply, Λ.flip_apply]
        simp only at hs
        simp [hs]
      · show Λ.length j + 2 - (a j).level u ≤ 0
        simp only at hl
        linarith
  have hKmem : ∀ j b u, (cp j b).level u ≤ 0 → Λ.corner j b (u, 0) ∈ P 1 ∩ P (-1) := by
    intro j b u hl
    rw [corner, comp_apply]
    refine ⟨(hPp j _).2 ?_, (hPm j _).2 ?_⟩ <;> rw [Λ.flip_apply] <;> cases b <;>
      simp only [cp, cornerProfile, Profile.reflect, Bool.false_eq_true, if_false, if_true,
        sub_zero] at hl ⊢
    · exact max_le le_rfl ((min_le_right _ _).trans hl)
    · exact max_le (hL j).le (min_le_left _ _)
    · exact le_max_left _ _
    · exact (le_min le_rfl (by linarith)).trans (le_max_right _ _)
  have hout_old : ∀ z ∈ P 1 ∩ P (-1), (∀ j b u, |u| < 1 → z ≠ Λ.corner j b (u, 0)) →
      z ∈ p.part 1 ∩ p.part (-1) := by
    intro z hz hno
    obtain ⟨-, h⟩ := hsame z fun j v hv hvz => by
      obtain ⟨b, hb, -⟩ := hnewK j v (hvz.symm ▸ hz)
      exact hno j b v.1 hv (hvz.symm.trans hb)
    exact ⟨(h 1).1 hz.1, (h (-1)).1 hz.2⟩
  -- the new band
  let Near : X → Prop := fun z => ∃ c : (J × Bool) × ℝ, |c.2| ≤ 2 ∧ z = Λ.corner c.1.1 c.1.2 (c.2, 0)
  let d : ↥(P 1 ∩ P (-1)) × Icc (-1 : ℝ) 1 → X := fun w =>
    if h : Near w.1 then Λ.corner h.choose.1.1 h.choose.1.2 ((cp h.choose.1.1 h.choose.1.2).bandMap
      (Λ.length h.choose.1.1) (ε h.choose.1.1) (h.choose.2, e h.choose.1.1 h.choose.1.2 * w.2))
    else Φ (ψ₀ (p.band (⟨w.1, hout_old _ w.1.2 fun j b u hu he =>
      h ⟨((j, b), u), by linarith, he⟩⟩, w.2)))
  have hV₁ : ∀ (z : ↥(P 1 ∩ P (-1))) j b u, |u| ≤ 2 → (z : X) = Λ.corner j b (u, 0) →
      ((cp j b).level u ≤ 0) ∧ ∀ t : Icc (-1 : ℝ) 1, d (z, t) =
        Λ.corner j b ((cp j b).bandMap (Λ.length j) (ε j) (u, e j b * t)) := by
    intro z j b u hu hz
    refine ⟨?_, fun t => ?_⟩
    · have hz' : Λ.chart j (Λ.flip j b (u, 0)) ∈ P 1 ∩ P (-1) := by
        rw [show Λ.chart j (Λ.flip j b (u, 0)) = (z : X) from hz.symm]
        exact z.2
      obtain ⟨b', hb', hl⟩ := hnewK j _ hz'
      obtain ⟨-, rfl, -⟩ := Λ.corner_axis_unique (show Λ.corner j b (u, 0) = _ from hb')
      rwa [Λ.flip_apply] at hl
    · have hnear : Near z := ⟨((j, b), u), hu, hz⟩
      simp only [d, dif_pos hnear]
      obtain ⟨h₁, h₂, h₃⟩ := Λ.corner_axis_unique (hnear.choose_spec.2.symm.trans hz)
      rw [h₁, h₂, h₃]
  have hold_strip : ∀ j b u, 1 ≤ |u| → |u| ≤ 2 → (cp j b).level u ≤ 0 →
      ∀ (z : ↥(p.part 1 ∩ p.part (-1))), (z : X) = Λ.corner j b (u, 0) → ∀ t : Icc (-1 : ℝ) 1,
        Φ (ψ₀ (p.band (z, t))) = Λ.corner j b ((cp j b).bandMap (Λ.length j) (ε j) (u, e j b * t)) := by
    intro j b u h1 h2 hl z hz t
    rw [Λ.cornerProfile_level_of_one_le a hend j b h1] at hl
    have hb : Λ.cornerTop j b < 0 := lt_of_le_of_ne hl (hctop j b)
    have hdom : (u, e j b * (t : ℝ)) ∈ (cp j b).bandDomain := by
      refine ⟨by rw [Λ.cornerProfile_level_of_one_le a hend j b h1]; exact hl, ?_⟩
      have := t.2
      rcases (hκe j b).2.2 with h | h <;> rw [h] <;> constructor <;> linarith [this.1, this.2]
    rw [(cp j b).bandMap_of_one_le hdom h1, Λ.cornerProfile_level_of_one_le a hend j b h1, hεκ j b hb]
    rw [hstrip j b hb z u h2 hz t, show κ j b * (e j b * (t : ℝ)) = e j b * κ j b * t by ring]
    refine hΦoff _ fun i v hv he => ?_
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (Λ.disjoint hne) (mem_range_self v) (he ▸ mem_range_self _)
    have := congrArg Prod.fst ((Λ.isOpenEmbedding i).injective he)
    rw [Λ.flip_apply] at this
    exact (this ▸ hv).not_ge h1
  have hV₂ : ∀ (z : ↥(P 1 ∩ P (-1))) (t : Icc (-1 : ℝ) 1) (z' : ↥(p.part 1 ∩ p.part (-1))),
      (z' : X) = z → (∀ j b u, |u| < 1 → (z : X) ≠ Λ.corner j b (u, 0)) →
      d (z, t) = Φ (ψ₀ (p.band (z', t))) := by
    intro z t z' hz' hno
    by_cases hnear : Near z
    · obtain ⟨⟨⟨j, b⟩, u⟩, hu, hz⟩ := hnear
      obtain ⟨hl, hd⟩ := hV₁ z j b u hu hz
      rw [hd, hold_strip j b u (not_lt.1 fun h => hno j b u h hz) hu hl z' (hz'.trans hz)]
    · simp only [d, dif_neg hnear]
      congr 4
      exact Subtype.ext hz'.symm
  -- the new band is continuous
  have hdc : Continuous d := by
    let cl : Option (J × Bool) → Set (↥(P 1 ∩ P (-1)) × Icc (-1 : ℝ) 1) := fun c =>
      c.elim {w | ∀ j, (w.1 : X) ∉ Λ.chart j '' (Ioo (-1 : ℝ) 1 ×ˢ univ)} fun c =>
        {w | (w.1 : X) ∈ Λ.corner c.1 c.2 '' (Icc (-2 : ℝ) 2 ×ˢ {0})}
    have hcover : ⋃ c, cl c = univ := eq_univ_of_forall fun w => by
      by_cases h : ∀ j, (w.1 : X) ∉ Λ.chart j '' (Ioo (-1 : ℝ) 1 ×ˢ univ)
      · exact mem_iUnion.2 ⟨none, h⟩
      push Not at h
      obtain ⟨j, v, hv, hvw⟩ := h
      obtain ⟨b, hb, -⟩ := hnewK j v (hvw.symm ▸ w.1.2)
      exact mem_iUnion.2 ⟨some (j, b), (v.1, 0),
        ⟨⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩, rfl⟩, hb.symm.trans hvw⟩
    refine (locallyFinite_of_finite cl).continuous hcover (fun c => ?_) fun c => ?_
    · cases c with
      | none =>
        rw [show cl none = ⋂ j, (fun w : ↥(P 1 ∩ P (-1)) × Icc (-1 : ℝ) 1 => (w.1 : X)) ⁻¹'
          (Λ.chart j '' (Ioo (-1 : ℝ) 1 ×ˢ univ))ᶜ by ext w; simp [cl]]
        exact isClosed_iInter fun j => (((Λ.isOpenEmbedding j).isOpenMap _
          (isOpen_Ioo.prod isOpen_univ)).isClosed_compl).preimage
            (continuous_subtype_val.comp continuous_fst)
      | some c =>
        exact ((isCompact_Icc.prod isCompact_singleton).image
          (Λ.isOpenEmbedding_corner c.1 c.2).continuous).isClosed.preimage
            (continuous_subtype_val.comp continuous_fst)
    · rw [continuousOn_iff_continuous_domRestrict]
      cases c with
      | none =>
        have hno : ∀ w : cl none, ∀ j b u, |u| < 1 → (w.1.1 : X) ≠ Λ.corner j b (u, 0) :=
          fun w j b u hu he => w.2 j ⟨Λ.flip j b (u, 0), ⟨by
            rw [Λ.flip_apply]; exact abs_lt.1 hu, mem_univ _⟩, he.symm⟩
        refine (Φ.continuous.comp (ψ₀.continuous.comp (p.isEmbedding_band.continuous.comp
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
            fun w : cl none => hout_old _ w.1.1.2 (hno w)).prodMk
              (continuous_snd.comp continuous_subtype_val))))).congr fun w => ?_
        exact (hV₂ w.1.1 w.1.2 _ rfl (hno w)).symm
      | some c =>
        obtain ⟨j, b⟩ := c
        have hpos : ∀ w : cl (some (j, b)), ∃ u, |u| ≤ 2 ∧ (w.1.1 : X) = Λ.corner j b (u, 0) := by
          rintro ⟨w, ⟨u, s⟩, ⟨hu, rfl : s = 0⟩, he⟩
          exact ⟨u, abs_le.2 hu, he.symm⟩
        choose pos hpos2 hpos' using hpos
        have hposc : Continuous pos := by
          rw [((Λ.isOpenEmbedding_corner j b).isEmbedding.comp
            (isEmbedding_prodMkLeft (0 : ℝ))).isInducing.continuous_iff]
          exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).congr
            fun w => hpos' w
        have hdom : ∀ w, (pos w, e j b * (w.1.2 : ℝ)) ∈ (cp j b).bandDomain := by
          intro w
          refine ⟨(hV₁ w.1.1 j b _ (hpos2 w) (hpos' w)).1, ?_⟩
          have := w.1.2.2
          rcases (hκe j b).2.2 with h | h <;> rw [h] <;> constructor <;> linarith [this.1, this.2]
        refine ((Λ.isOpenEmbedding_corner j b).continuous.comp
          (((cp j b).continuousOn_bandMap (L := Λ.length j) (ε := ε j)).comp_continuous
            (hposc.prodMk (continuous_const.mul (continuous_subtype_val.comp
              (continuous_snd.comp continuous_subtype_val)))) hdom)).congr fun w => ?_
        exact ((hV₁ w.1.1 j b _ (hpos2 w) (hpos' w)).2 w.1.2).symm
  -- points over the lines
  have hline : ∀ y, (∀ j v, |v.1| < 1 → Λ.chart j v ≠ y) ∨
      ∃ j v, |v.1| < 1 ∧ Λ.chart j v = y := fun y => by
    by_cases h : ∀ j v, |v.1| < 1 → Λ.chart j v ≠ y
    · exact Or.inl h
    · push Not at h
      exact Or.inr h
  have hzone_iff : ∀ j v, Φ (Λ.chart j v) ∈ A → v.2 ∈ Λ.core a ε j 2 := by
    intro j v h
    rw [hΦin, hA, hrfst] at h
    exact (hcore j v).1.1 ((Λ.mem_core_iff a hov hε j v.1 _).2 (Or.inl h))
  -- the bands at the corners
  let Inner : ↥(P 1 ∩ P (-1)) → Prop :=
    fun z => ∃ j b u, |u| < 1 ∧ (z : X) = Λ.corner j b (u, 0)
  have houter : ∀ z, ¬ Inner z → (∀ j v, |v.1| < 1 → Λ.chart j v ≠ (z : X)) ∧
      ∃ z' : ↥(p.part 1 ∩ p.part (-1)), (z' : X) = z ∧
        ∀ t, d (z, t) = Φ (ψ₀ (p.band (z', t))) := by
    intro z hz
    have hno : ∀ j b u, |u| < 1 → (z : X) ≠ Λ.corner j b (u, 0) := fun j b u hu h =>
      hz ⟨j, b, u, hu, h⟩
    refine ⟨fun j v hv hvz => ?_, ⟨z, hout_old _ z.2 hno⟩, rfl, fun t => hV₂ z t _ rfl hno⟩
    obtain ⟨b, hb, -⟩ := hnewK j v (hvz ▸ z.2)
    exact hno j b v.1 hv (hvz.symm.trans hb)
  have hinner : ∀ (z : ↥(P 1 ∩ P (-1))) j b u, |u| < 1 → (z : X) = Λ.corner j b (u, 0) → ∀ t : Icc (-1 : ℝ) 1,
      (u, e j b * (t : ℝ)) ∈ (cp j b).bandDomain ∧
      ∃ v : ℝ × ℝ, |v.1| < 1 ∧ v.2 ∈ Λ.core a ε j 2 ∧ d (z, t) = Φ (Λ.chart j v) ∧
        (cp j b).bandMap (Λ.length j) (ε j) (u, e j b * t) = Λ.flip j b (r j v) := by
    intro z j b u hu hz t
    obtain ⟨hl, hd⟩ := hV₁ z j b u (by linarith) hz
    have hdom : (u, e j b * (t : ℝ)) ∈ (cp j b).bandDomain := by
      refine ⟨hl, ?_⟩
      have := t.2
      rcases (hκe j b).2.2 with h | h <;> rw [h] <;> constructor <;> linarith [this.1, this.2]
    set q := (cp j b).bandMap (Λ.length j) (ε j) (u, e j b * t)
    have hq : |q.1| < 1 := ((cp j b).abs_bandMap_fst_lt_iff hdom).2 hu
    set p' := Λ.flip j b q
    have hflip : Λ.flip j b p' = q := by
      simp only [p', Λ.flip_apply]
      cases b <;> simp
    have hp' : p'.1 = q.1 := by simp [p', Λ.flip_apply]
    set v := (r j).symm p'
    have hv : r j v = p' := (r j).apply_symm_apply _
    have hv1 : v.1 = q.1 := by rw [← hrfst j v, hv, hp']
    have hmem : p'.2 ∈ Λ.core a ε j p'.1 :=
      (Λ.mem_core_iff a hov hε j _ _).2 (Or.inr ⟨b, _, hdom, hflip.symm⟩)
    refine ⟨hdom, v, by rw [hv1]; exact hq, (hcore j v).1.1 ?_, ?_, by rw [hv, hflip]⟩
    · rw [hv, hv1, ← hp']
      exact hmem
    · rw [hd, hΦin, hv]
      rfl
  -- annuli and band go onto annuli and band
  have hto : ∀ y, Φ y ∈ A ∪ range d → y ∈ p.annuli ∪ range (ψ₀ ∘ p.band) := by
    rintro y (h | ⟨⟨z, t⟩, h⟩)
    · rcases hline y with hy | ⟨j, v, hv, rfl⟩
      · rw [hΦoff y hy] at h
        exact Or.inl ((hsame y hy).1.1 h)
      · exact (hzone j v.1 hv.le v.2 (hzone_iff j v h)).1
    · by_cases hz : Inner z
      · obtain ⟨j, b, u, hu, hzu⟩ := hz
        obtain ⟨-, v, hv, hvz, hdv, -⟩ := hinner z j b u hu hzu t
        rw [← Φ.injective (hdv.symm.trans h)]
        exact (hzone j v.1 hv.le v.2 hvz).1
      · obtain ⟨-, z', -, hd⟩ := houter z hz
        exact Or.inr ⟨(z', t), Φ.injective ((hd t).symm.trans h)⟩
  have honzone : ∀ j v, |v.1| < 1 → v.2 ∈ Λ.core a ε j 2 →
      Φ (Λ.chart j v) ∈ A ∪ range d := by
    intro j v hv hvs
    rw [hΦin]
    have hs := (hcore j v).1.2 hvs
    rw [← hrfst j v] at hs hv
    rcases (Λ.mem_core_iff a hov hε j _ _).1 hs with h | ⟨b, w, hw, hwv⟩
    · exact Or.inl ((hA j _).2 h)
    · have hw1 : |w.1| < 1 := ((cp j b).abs_bandMap_fst_lt_iff hw).1 (by
        rw [hwv, Λ.flip_apply]; exact hv)
      have ht : e j b * w.2 ∈ Icc (-1 : ℝ) 1 := by
        have := hw.2
        rcases (hκe j b).2.2 with h | h <;> rw [h] <;> constructor <;> linarith [this.1, this.2]
      refine Or.inr ⟨(⟨_, hKmem j b w.1 hw.1⟩, ⟨_, ht⟩), ?_⟩
      rw [(hV₁ _ j b w.1 (by linarith) rfl).2, ← mul_assoc, he2, one_mul, hwv, ← Λ.chart_eq_corner]
  have hfrom : ∀ y ∈ p.annuli ∪ range (ψ₀ ∘ p.band), Φ y ∈ A ∪ range d := by
    rintro y (h | ⟨⟨z, t⟩, rfl⟩)
    · rcases hline y with hy | ⟨j, v, hv, rfl⟩
      · rw [hΦoff y hy]
        exact Or.inl ((hsame y hy).1.2 h)
      · refine honzone j v hv ((Λ.mem_core_iff a hov hε j 2 _).2 (Or.inl ?_))
        rw [hend j 2 (by norm_num)]
        exact (Λ.mem_annuli_iff j v).1 h
    · rcases hline z with hy | ⟨j, v, hv, hvz⟩
      · obtain ⟨-, hpart⟩ := hsame z hy
        refine Or.inr ⟨(⟨z, (hpart 1).2 z.2.1, (hpart (-1)).2 z.2.2⟩, t),
          hV₂ _ t z rfl fun j b u hu he => hy j (Λ.flip j b (u, 0)) ?_ he.symm⟩
        rw [Λ.flip_apply]
        exact hu
      · obtain ⟨b, hb, hzb⟩ := Λ.exists_corner_of_mem_curves (j := j) (v := v) (hvz ▸ z.2)
        have hzu := hvz.symm.trans hzb
        rw [comp_apply, hstrip j b hb z v.1 (by linarith) hzu]
        refine honzone j (Λ.flip j b (v.1, e j b * κ j b * t)) (by rw [Λ.flip_apply]; exact hv) ?_
        rcases Λ.core_two_cases a hend hov hεκ j with ⟨hnb, -⟩ | ⟨b', hb', hiff⟩
        · exact absurd hb (hnb b)
        obtain rfl : b' = b := by
          have := hctop j b
          cases b <;> cases b' <;> simp [cornerTop] at hb hb' ⊢ <;> linarith [Λ.length_pos j]
        refine (hiff (Λ.flip j b' (v.1, e j b' * κ j b' * t)).1 _).2 ?_
        have ht := abs_le.2 t.2
        have hκ := (hκe j b').1
        rcases (hκe j b').2.2 with h | h <;> cases b' <;>
          simp [Λ.flip_apply, h, abs_mul, abs_of_pos hκ] <;> exact mul_le_of_le_one_right hκ.le ht
  have hiffN : ∀ y, Φ y ∈ A ∪ range d ↔ y ∈ p.annuli ∪ range (ψ₀ ∘ p.band) :=
    fun y => ⟨hto y, hfrom y⟩
  -- the parts elsewhere
  have hparts : ∀ σ y, y ∉ p.annuli ∪ range (ψ₀ ∘ p.band) →
      (Φ y ∈ P σ ↔ y ∈ p.part σ) := by
    intro σ y hy
    rcases hline y with h | ⟨j, ⟨u, s⟩, hv, rfl⟩
    · rw [hΦoff y h]
      exact (hsame y h).2 σ
    have hs : s ∉ Λ.core a ε j 2 := fun h => hy (hzone j u hv.le s h).1
    obtain ⟨-, hlt, hgt⟩ := hcore j (u, s)
    dsimp only at hlt hgt
    rw [hΦin]
    have hfst : (r j (u, s)).1 = u := hrfst j (u, s)
    have ht₂ := hend j 2 (by norm_num)
    have hL := (Λ.length_pos j).le
    have hmono : ∀ α, lowerEnd (Λ.length j) α ≤ upperEnd (Λ.length j) α := fun α =>
      max_le_max le_rfl (min_le_min le_rfl (by linarith))
    rcases lt_or_ge s ((a j).coreLo (Λ.length j) (ε j) 2) with hsl | hsl
    · have h₂ := hsl.trans_le ((a j).coreLo_le hL (hε j).le)
      have h₁ := (hlt.2 hsl).trans_le ((a j).coreLo_le hL (hε j).le)
      rw [ht₂] at h₂
      rcases Int.units_eq_one_or σ with rfl | rfl
      · rw [hPp, hfst, Λ.mem_plus_iff]
        exact iff_of_false (not_le.2 (h₁.trans_le (hmono _))) (not_le.2 (h₂.trans_le (hmono _)))
      · rw [hPm, hfst, Λ.mem_minus_iff]
        exact iff_of_true h₁.le h₂.le
    · have hsh : (a j).coreHi (Λ.length j) (ε j) 2 < s := not_le.1 fun h => hs ⟨hsl, h⟩
      have h₂ : upperEnd (Λ.length j) ((a j).level 2) < s :=
        ((a j).base_le_coreHi (hε j).le).trans_lt hsh
      have h₁ : upperEnd (Λ.length j) ((a j).level u) < (r j (u, s)).2 :=
        ((a j).base_le_coreHi (hε j).le).trans_lt (hgt.2 hsh)
      rw [ht₂] at h₂
      rcases Int.units_eq_one_or σ with rfl | rfl
      · rw [hPp, hfst, Λ.mem_plus_iff]
        exact iff_of_true h₁.le h₂.le
      · rw [hPm, hfst, Λ.mem_minus_iff]
        exact iff_of_false (not_le.2 ((hmono _).trans_lt h₁)) (not_le.2 ((hmono _).trans_lt h₂))
  -- the band is embedded
  have hzero : ∀ z, d (z, ⟨0, by norm_num⟩) = z := by
    intro z
    by_cases hz : Inner z
    · obtain ⟨j, b, u, hu, hzu⟩ := hz
      obtain ⟨hl, hd⟩ := hV₁ z j b u (by linarith) hzu
      rw [hd]
      simp only [mul_zero, (cp j b).bandMap_zero hl]
      exact hzu.symm
    · obtain ⟨hno, z', hz', hd⟩ := houter z hz
      rw [hd, p.band_zero, hψ₀.apply_eq _ z'.2, hz', hΦoff _ hno]
  have hdinj : Injective d := by
    rintro ⟨z, t⟩ ⟨z', t'⟩ heq
    by_cases hz : Inner z <;> by_cases hz' : Inner z'
    · obtain ⟨j, b, u, hu, hzu⟩ := hz
      obtain ⟨j', b', u', hu', hzu'⟩ := hz'
      obtain ⟨hdom, v, -, -, hdv, hq⟩ := hinner z j b u hu hzu t
      obtain ⟨hdom', v', -, -, hdv', hq'⟩ := hinner z' j' b' u' hu' hzu' t'
      have hv := Φ.injective (hdv.symm.trans (heq.trans hdv'))
      obtain rfl : j = j' := by
        by_contra hne
        exact disjoint_left.1 (Λ.disjoint hne) (mem_range_self v) ⟨v', hv.symm⟩
      obtain rfl := (Λ.isOpenEmbedding j).injective hv
      obtain rfl : b = b' := by
        by_contra hne
        have hfst := congrArg Prod.fst hq
        have hfst' := congrArg Prod.fst hq'
        rw [Λ.flip_apply] at hfst hfst'
        have k : ∀ c, (∃ w ∈ (cp j c).bandDomain,
            ((cp j c).bandMap (Λ.length j) (ε j) w).1 = (r j v).1) →
            (cp j c).level ((cp j c).back (r j v).1 1) ≤ 0 := fun c ⟨w, hw, he⟩ => he ▸
          (((cp j c).image_bandMap (hε j)).le ⟨w, hw, rfl⟩).1
        have k₁ := k b ⟨_, hdom, hfst⟩
        have k₂ := k b' ⟨_, hdom', hfst'⟩
        have hk : ∀ c, (cp j c).level ((cp j c).back (r j v).1 1) ≤ 0 := fun c => by
          cases b <;> cases b' <;> cases c <;> first | exact absurd rfl hne | exact k₁ | exact k₂
        have := ((cp j false).level_lt_of_weight (hcov j false) (hk false)).2.2
        exact (hk true).not_gt this
      obtain ⟨hu1, ht1⟩ := Prod.ext_iff.1
        ((cp j b).injOn_bandMap (Λ.length_pos j) (hε j) (hctr j b) hdom hdom' (hq.trans hq'.symm))
      simp only at hu1 ht1
      subst hu1
      have hte : (t : ℝ) = t' := by
        rcases (hκe j b).2.2 with h | h <;> rw [h] at ht1 <;> linarith
      exact Prod.ext (Subtype.ext (hzu.trans hzu'.symm)) (Subtype.ext hte)
    · exfalso
      obtain ⟨j, b, u, hu, hzu⟩ := hz
      obtain ⟨-, v, hv, hvz, hdv, -⟩ := hinner z j b u hu hzu t
      obtain ⟨-, w, hw, hd⟩ := houter z' hz'
      obtain ⟨c, -, hc⟩ := (hzone j v.1 hv.le v.2 hvz).2 (w, t')
        (Φ.injective ((hd t').symm.trans (heq.symm.trans hdv)))
      exact hz' ⟨j, c, v.1, hv, hw.symm.trans hc⟩
    · exfalso
      obtain ⟨j, b, u, hu, hzu⟩ := hz'
      obtain ⟨-, v, hv, hvz, hdv, -⟩ := hinner z' j b u hu hzu t'
      obtain ⟨-, w, hw, hd⟩ := houter z hz
      obtain ⟨c, -, hc⟩ := (hzone j v.1 hv.le v.2 hvz).2 (w, t)
        (Φ.injective ((hd t).symm.trans (heq.trans hdv)))
      exact hz ⟨j, c, v.1, hv, hw.symm.trans hc⟩
    · obtain ⟨-, w, hw, hd⟩ := houter z hz
      obtain ⟨-, w', hw', hd'⟩ := houter z' hz'
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (p.isEmbedding_band.injective
        (ψ₀.injective (Φ.injective ((hd t).symm.trans (heq.trans (hd' t'))))))
      exact Prod.ext (Subtype.ext (hw.symm.trans ((congrArg Subtype.val h₁).trans hw'))) h₂
  have hmem : ∀ w, d w ∈ A → (w.1 : X) ∈ A := by
    rintro ⟨z, t⟩ h
    by_cases hz : Inner z
    · obtain ⟨j, b, u, hu, hzu⟩ := hz
      obtain ⟨hl, hd⟩ := hV₁ z j b u (by linarith) hzu
      obtain ⟨hdom, -⟩ := hinner z j b u hu hzu t
      have hAc : ∀ q, Λ.corner j b q ∈ A ↔ q.2 ∈ Icc 0 (Λ.length j) ∧
          q.2 ∈ Icc ((cp j b).level q.1 - 2) ((cp j b).level q.1) := by
        intro q
        rw [corner, comp_apply, hA, Λ.flip_apply]
        cases b
        · rfl
        · simp only [cp, cornerProfile, Profile.reflect, if_true, mem_Icc]
          constructor <;> rintro ⟨⟨k₁, k₂⟩, k₃, k₄⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      rw [hd, hAc] at h
      rcases (cp j b).level_eq_zero_of_bandMap_mem (hε j) hdom h.1 h.2.2 with h0 | h0
      · simp only at h0
        have := (cp j b).bandMap_zero (L := Λ.length j) (ε := ε j) hl
        rw [h0, this] at h
        show (z : X) ∈ A
        rw [hzu, hAc]
        exact h
      · show (z : X) ∈ A
        rw [hzu, hAc]
        simp only at h0
        exact ⟨⟨le_rfl, (Λ.length_pos j).le⟩, by rw [h0]; norm_num, by rw [h0]⟩
    · obtain ⟨hno, z', hz', hd⟩ := houter z hz
      rw [hd] at h
      show (z : X) ∈ A
      rw [(hsame _ hno).1, ← hz']
      rcases hline (ψ₀ (p.band (z', t))) with hy | ⟨j, v, hv, hvy⟩
      · rw [hΦoff _ hy] at h
        exact p.mem_annuli (z', t) ((hψ₀.mem_annuli_iff _).1 ((hsame _ hy).1.1 h))
      · rw [← hvy] at h
        obtain ⟨c, -, hc⟩ := (hzone j v.1 hv.le v.2 (hzone_iff j v h)).2 (z', t) hvy.symm
        exact absurd ⟨j, c, v.1, hv, hz'.symm.trans hc⟩ hz
  have : CompactSpace ↥(P 1 ∩ P (-1)) :=
    isCompact_iff_compactSpace.1 ((hP 1).inter (hP (-1))).isCompact
  refine ⟨ψ₀.trans Φ, d, .trans hψ₀.isPlaneMotion hΦ, (hdc.isClosedEmbedding hdinj).isEmbedding,
    hzero, hmem, ?_, fun σ => ?_⟩
  · ext x
    rw [Homeomorph.image_eq_preimage_symm, mem_preimage, Homeomorph.symm_trans_apply,
      ← hψ₀.mem_core_iff, ← hiffN, Φ.apply_symm_apply]
  · ext x
    rw [Homeomorph.image_eq_preimage_symm, mem_preimage, Homeomorph.symm_trans_apply, Set.mem_sdiff,
      Set.mem_sdiff, ← hψ₀.mem_core_iff, ← hiffN, Φ.apply_symm_apply, ← hψ₀.mem_part_iff σ,
      ψ₀.apply_symm_apply]
    exact and_congr_left fun h => by
      rw [← hparts σ (Φ.symm x) (fun h' => h (by simpa using (hiffN (Φ.symm x)).2 h'))]
      rw [Φ.apply_symm_apply]

end Lines

end Sutured.GoodSurface
