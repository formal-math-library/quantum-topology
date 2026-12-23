/-
Pushing a finger of a sphere across an edge.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Star
import Canon.Lemmas.Manifold3.EquivariantSphere.EdgeSectors
import Canon.Lemmas.Manifold3.EquivariantSphere.EquivariantFill

/-!
# Pushing a finger across an edge

In the chart around an edge a sphere which is radial near the rims, and whose trace runs straight
from the edge at two places and bends back in one triangle below a height `φ`, is the preimage of
a hairpin in the plane of the share along the edge and the first coordinate of the chart.  Sliding
the first coordinate down by a compactly supported homeomorphism takes the hairpin across the
edge.  The new sphere is radial near the rims over a trace which has lost the two places and the
bend, and runs in each other triangle along the band at height `w / 2` between the two lines.

## Main definitions

* `EquivariantSphere.Finger`, `EquivariantSphere.Finger.slide`: the data and the slide.
* `EquivariantSphere.Finger.Hairpin`, `EquivariantSphere.Finger.Band`: before and after.

## Main results

* `EquivariantSphere.exists_push`: the pushed sphere.
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

/-- The sizes of a finger between the places `a` and `b` below the height `φ`. -/
structure Finger where
  /-- The first place. -/
  a : ℝ
  /-- The second place. -/
  b : ℝ
  /-- The margin along the edge. -/
  ε : ℝ
  /-- The depth up to which the sphere is radial. -/
  η : ℝ
  /-- The width of the collar in the other triangles. -/
  w : ℝ
  /-- The margin over the height. -/
  δ : ℝ
  /-- The height. -/
  φ : ℝ → ℝ
  a_lt_b : a < b
  ε_pos : 0 < ε
  ε_le : ε ≤ a
  b_add_ε : b + ε ≤ 1
  η_le : η ≤ 1
  w_pos : 0 < w
  two_w_le : 2 * w ≤ η
  δ_pos : 0 < δ
  continuous_φ : Continuous φ
  φ_pos : ∀ t, 0 < φ t
  φ_add_lt : ∀ t, φ t + δ < 1

namespace Finger

variable (d : Finger)

/-- The share of the slide along the edge. -/
def lamAlong (t : ℝ) : ℝ :=
  max 0 (1 - 2 / d.ε * max 0 (max (d.a - t) (t - d.b)))

/-- The share of the slide across. -/
def lamAcross (z : ℝ) : ℝ :=
  max 0 (min 1 (10 * (9 * d.η / 10 - |z|) / d.η))

/-- The tent with top at the height. -/
def tent (t k : ℝ) : ℝ :=
  max 0 (min ((k + 3 * d.w / 4) / (d.φ t + 3 * d.w / 4)) ((d.φ t + d.δ - k) / d.δ))

/-- The slide of the first coordinate. -/
def slide (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1, q.2.1 - d.lamAlong q.1 * d.lamAcross q.2.2 * (d.φ q.1 + d.w / 2) * d.tent q.1 q.2.1,
    q.2.2)

/-- The part of space that moves. -/
def support : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ Icc (d.a - d.ε / 2) (d.b + d.ε / 2) ∧ q.2.1 ∈ Icc (-(3 * d.w / 4)) (d.φ q.1 + d.δ) ∧
    |q.2.2| ≤ 9 * d.η / 10}

/-- The hairpin: the two lines up to the height and the height between them. -/
def Hairpin (t k : ℝ) : Prop :=
  ((t = d.a ∨ t = d.b) ∧ k ≤ d.φ t) ∨ (t ∈ Icc d.a d.b ∧ k = d.φ t)

/-- The hairpin after the slide. -/
def Band (t k : ℝ) : Prop :=
  ((t = d.a ∨ t = d.b) ∧ k ≤ -(d.w / 2)) ∨ (t ∈ Icc d.a d.b ∧ k = -(d.w / 2))

/-- The shares lie in the unit interval. -/
theorem lam_mem (t z : ℝ) : d.lamAlong t * d.lamAcross z ∈ Icc (0 : ℝ) 1 := by
  have h1 : d.lamAlong t ≤ 1 := max_le zero_le_one (by
    have : 0 ≤ 2 / d.ε * max 0 (max (d.a - t) (t - d.b)) :=
      mul_nonneg (by have := d.ε_pos; positivity) (le_max_left _ _)
    linarith)
  have h2 : d.lamAcross z ≤ 1 := max_le zero_le_one (min_le_left _ _)
  exact ⟨mul_nonneg (le_max_left _ _) (le_max_left _ _), mul_le_one₀ h1 (le_max_left _ _) h2⟩

/-- The slide is continuous. -/
theorem continuous_slide : Continuous d.slide := by
  have := d.continuous_φ
  have hφ : ∀ t, d.φ t + 3 * d.w / 4 ≠ 0 := fun t => by linarith [d.φ_pos t, d.w_pos]
  unfold slide lamAlong lamAcross tent
  refine continuous_fst.prodMk (Continuous.prodMk ?_ (by fun_prop))
  fun_prop (disch := intro q; exact hφ q.1)

/-- Off the support nothing moves. -/
theorem slide_of_notMem {q : ℝ × ℝ × ℝ} (hq : q ∉ d.support) : d.slide q = q := by
  obtain ⟨t, k, z⟩ := q
  have hw := d.w_pos
  have hη : 0 < d.η := by linarith [d.two_w_le]
  have hzero : d.lamAlong t * d.lamAcross z * (d.φ t + d.w / 2) * d.tent t k = 0 := by
    simp only [support, mem_ofPred_eq, mem_Icc, not_and_or, not_le] at hq
    rcases hq with (h | h) | (h | h) | h
    · have : d.lamAlong t = 0 := max_eq_left (by
        have h1 : d.ε / 2 ≤ max 0 (max (d.a - t) (t - d.b)) :=
          le_max_of_le_right (le_max_of_le_left (by linarith))
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / d.ε by
          have := d.ε_pos; positivity)
        rw [div_mul_div_comm, mul_comm d.ε 2, div_self (by linarith [d.ε_pos])] at h2
        linarith)
      simp [this]
    · have : d.lamAlong t = 0 := max_eq_left (by
        have h1 : d.ε / 2 ≤ max 0 (max (d.a - t) (t - d.b)) :=
          le_max_of_le_right (le_max_of_le_right (by linarith))
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / d.ε by
          have := d.ε_pos; positivity)
        rw [div_mul_div_comm, mul_comm d.ε 2, div_self (by linarith [d.ε_pos])] at h2
        linarith)
      simp [this]
    · have : d.tent t k = 0 := max_eq_left
        ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by linarith [d.φ_pos t])))
      simp [this]
    · have : d.tent t k = 0 := max_eq_left
        ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) d.δ_pos.le))
      simp [this]
    · have : d.lamAcross z = 0 := max_eq_left
        ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le))
      simp [this]
  simp [slide, hzero]

/-- The slide increases along the first coordinate. -/
theorem slide_lt {t k k' z : ℝ} (h : k < k') :
    (d.slide (t, k, z)).2.1 < (d.slide (t, k', z)).2.1 := by
  have hw := d.w_pos
  have hD : 0 < d.φ t + 3 * d.w / 4 := by linarith [d.φ_pos t]
  set c := d.lamAlong t * d.lamAcross z * (d.φ t + d.w / 2)
  have hc : 0 ≤ c ∧ c ≤ d.φ t + d.w / 2 := by
    obtain ⟨h0, h1⟩ := d.lam_mem t z
    exact ⟨mul_nonneg h0 (by linarith [d.φ_pos t]),
      mul_le_of_le_one_left (by linarith [d.φ_pos t]) h1⟩
  have htent : d.tent t k' ≤ d.tent t k + (k' - k) / (d.φ t + 3 * d.w / 4) := by
    have hpos : 0 < (k' - k) / (d.φ t + 3 * d.w / 4) := div_pos (by linarith) hD
    refine max_le (add_nonneg (le_max_left _ _) hpos.le) ?_
    refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
    rw [← min_add_add_right]
    refine min_le_min (le_of_eq (by rw [← add_div]; ring_nf)) ?_
    exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right (by linarith) d.δ_pos.le) hpos.le
  show k - c * d.tent t k < k' - c * d.tent t k'
  have h1 := mul_le_mul_of_nonneg_left htent hc.1
  have h2 : c * ((k' - k) / (d.φ t + 3 * d.w / 4)) < k' - k := by
    rw [← mul_div_assoc, div_lt_iff₀ hD, mul_comm (k' - k)]
    exact mul_lt_mul_of_pos_right (by linarith [hc.2]) (by linarith)
  linarith [mul_add c (d.tent t k) ((k' - k) / (d.φ t + 3 * d.w / 4))]

/-- The slide is injective. -/
theorem injective_slide : Function.Injective d.slide := by
  rintro ⟨t, k, z⟩ ⟨t', k', z'⟩ h
  obtain ⟨rfl, h'⟩ : t = t' ∧ _ := Prod.ext_iff.1 h
  obtain ⟨h2, rfl⟩ : _ ∧ z = z' := Prod.ext_iff.1 h'
  rcases lt_trichotomy k k' with hk | rfl | hk
  · exact absurd h2 (d.slide_lt hk).ne
  · rfl
  · exact absurd h2 (d.slide_lt hk).ne'

/-- The slide is surjective. -/
theorem surjective_slide : Function.Surjective d.slide := by
  rintro ⟨t, k, z⟩
  set lo := min (-d.w) k
  set hi := max (d.φ t + d.δ + 1) k
  have hlo : (d.slide (t, lo, z)).2.1 = lo := by
    rw [d.slide_of_notMem fun h => ?_]
    linarith [h.2.1.1, min_le_left (-d.w) k, d.w_pos]
  have hhi : (d.slide (t, hi, z)).2.1 = hi := by
    rw [d.slide_of_notMem fun h => ?_]
    linarith [h.2.1.2, le_max_left (d.φ t + d.δ + 1) k]
  have := d.continuous_slide
  obtain ⟨x, -, hx⟩ : k ∈ (fun x => (d.slide (t, x, z)).2.1) '' Icc lo hi :=
    intermediate_value_Icc ((min_le_right _ _).trans (le_max_right _ _))
      ((d.continuous_slide.comp
        (by fun_prop : Continuous fun x : ℝ => (t, x, z))).snd.fst.continuousOn)
      (by show k ∈ Icc (d.slide (t, lo, z)).2.1 (d.slide (t, hi, z)).2.1
          rw [hlo, hhi]; exact ⟨min_le_right _ _, le_max_right _ _⟩)
  exact ⟨(t, x, z), Prod.ext rfl (Prod.ext hx rfl)⟩

/-- The support is kept. -/
theorem slide_mem_support {q : ℝ × ℝ × ℝ} (hq : q ∈ d.support) : d.slide q ∈ d.support := by
  by_contra h
  have := d.injective_slide (d.slide_of_notMem h)
  exact h (by rwa [this])

/-- The support is compact. -/
theorem isCompact_support : IsCompact d.support := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, d.φ t + d.δ ≤ M := ⟨1, fun t => (d.φ_add_lt t).le⟩
  have := d.continuous_φ
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset ?_
    (fun q hq => ⟨hq.1, ⟨hq.2.1.1, hq.2.1.2.trans (hM q.1)⟩, abs_le.1 hq.2.2⟩)
  simp only [support, mem_Icc, Set.ofPred_and]
  exact ((isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)).inter
      (((isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))).inter
        (isClosed_le (by fun_prop) continuous_const))

/-- The support lies in the box. -/
theorem support_subset : d.support ⊆ edgeBox := fun q hq =>
  ⟨⟨by linarith [hq.1.1, d.ε_le, d.ε_pos], by linarith [hq.1.2, d.b_add_ε, d.ε_pos]⟩,
    ⟨by linarith [hq.2.1.1, d.two_w_le, d.η_le], by linarith [hq.2.1.2, d.φ_add_lt q.1]⟩,
    abs_lt.1 (by linarith [hq.2.2, d.η_le])⟩

/-- Where the slide is full it takes the hairpin to the band. -/
theorem hairpin_iff_band {t k z : ℝ} (hz : |z| ≤ 4 * d.η / 5) :
    d.Hairpin t k ↔ d.Band t (d.slide (t, k, z)).2.1 := by
  have hη : 0 < d.η := by linarith [d.two_w_le, d.w_pos]
  by_cases ht : t ∈ Icc d.a d.b
  · have h1 : d.lamAlong t = 1 := by
      have : max 0 (max (d.a - t) (t - d.b)) = 0 :=
        max_eq_left (max_le (by linarith [ht.1]) (by linarith [ht.2]))
      simp [lamAlong, this]
    have h2 : d.lamAcross z = 1 := by
      have : 1 ≤ 10 * (9 * d.η / 10 - |z|) / d.η := by
        rw [le_div_iff₀ hη]
        linarith
      simp [lamAcross, min_eq_left this]
    have hD : 0 < d.φ t + 3 * d.w / 4 := by linarith [d.φ_pos t, d.w_pos]
    have htop : (d.slide (t, d.φ t, z)).2.1 = -(d.w / 2) := by
      have : d.tent t (d.φ t) = 1 := by
        simp [tent, div_self hD.ne', add_sub_cancel_left, div_self d.δ_pos.ne']
      simp only [slide, h1, h2, this]
      ring
    have hle : k ≤ d.φ t ↔ (d.slide (t, k, z)).2.1 ≤ -(d.w / 2) := by
      rw [← htop]
      exact ⟨fun h => h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (d.slide_lt h).le,
        fun h => not_lt.1 fun h' => h.not_gt (d.slide_lt h')⟩
    have heq : k = d.φ t ↔ (d.slide (t, k, z)).2.1 = -(d.w / 2) := by
      rw [← htop]
      refine ⟨fun e => by rw [e], fun e => ?_⟩
      exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.1)
        (d.injective_slide (a₁ := (t, k, z)) (a₂ := (t, d.φ t, z))
          (Prod.ext rfl (Prod.ext e rfl)))
    simp only [Hairpin, Band, hle, heq]
  · have ha : t ≠ d.a := fun e => ht (e.symm ▸ left_mem_Icc.2 d.a_lt_b.le)
    have hb : t ≠ d.b := fun e => ht (e.symm ▸ right_mem_Icc.2 d.a_lt_b.le)
    simp [Hairpin, Band, ha, hb, ht]

end Finger

variable {V : Type*} [DecidableEq V] {T : Set (Finset V)} {S τ : Set (V → ℝ)} {A B : V} {n : ℕ}
  {v : ℕ → V} {i : ℕ} {t m σ : ℝ} {p : V → ℝ}

namespace IsEdgeCycle

variable (hv : IsEdgeCycle T A B n v)
include hv

/-- A point of the skeleton has no height. -/
theorem eq_zero_of_mem_skeleton (hi : i < n) (ht : t ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (-1 : ℝ) 1)
    (hσ : σ ∈ Ico (0 : ℝ) 1) (hp : sectorPoint A B v i t m σ ∈ skeleton T 3) : σ = 0 := by
  obtain ⟨G, hG, -, hpG⟩ := hp
  obtain ⟨u, hu, huG⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := G) (t := ({A, B, v i, v (i + 1)} : Finset V)) (by rw [hv.card_eq hi]; omega)
  have hle := le_radius (w := sectorPoint A B v i t m σ) hu
  rw [hv.radius_sectorPoint hi ht hm hσ.2.le, hpG.1 u huG, mul_zero, sub_zero] at hle
  linarith [hσ.1]

/-- A collar is a point of each tetrahedron next to it. -/
theorem exists_sectorPoint_of_mem_cell
    (hall : ∀ s ∈ T, ({A, B} : Finset V) ⊆ s → ∃ j < n, s = {A, B, v j, v (j + 1)})
    (hi : i < n) (ht : t ∈ Ioo (0 : ℝ) 1) (hm : m ∈ Ioo (-1 : ℝ) 1) {s : Finset V} (hs : s ∈ T)
    (hp : sectorPoint A B v i t m 0 ∈ cell s) :
    ∃ j < n, s = {A, B, v j, v (j + 1)} ∧ ∃ m' ∈ Ioo (-1 : ℝ) 1,
      sectorPoint A B v j t m' 0 = sectorPoint A B v i t m 0 := by
  obtain ⟨hA, hB⟩ := hv.pos_sectorPoint hi ht hm ⟨le_rfl, one_pos⟩
  have hmem : ∀ u, 0 < sectorPoint A B v i t m 0 u → u ∈ s := fun u hu => by
    by_contra hus
    rw [hp.1 u hus] at hu
    exact lt_irrefl 0 hu
  obtain ⟨j, hj, rfl⟩ := hall s hs (by simp [Finset.insert_subset_iff, hmem A hA, hmem B hB])
  refine ⟨j, hj, rfl, ?_⟩
  obtain ⟨g, w, hgA, hgB, hw, hpg⟩ : ∃ g w, g ≠ A ∧ g ≠ B ∧ w ∈ Ico (0 : ℝ) 1 ∧
      sectorPoint A B v i t m 0 = collarPoint A B g t w := by
    obtain ⟨-, h2, h3⟩ := hv.ne_of_lt hi
    rw [sectorPoint_zero]
    split_ifs with h0
    · exact ⟨_, _, hv.ne_left i hi, hv.ne_right i hi, ⟨h0, hm.2⟩, rfl⟩
    · exact ⟨_, -m, h2, h3, ⟨by linarith, by linarith [hm.1]⟩, rfl⟩
  rw [hpg]
  rcases hw.1.eq_or_lt with rfl | hw0
  · exact ⟨0, ⟨by norm_num, one_pos⟩, by simp [sectorPoint_zero, collarPoint_zero]⟩
  have hg : g ∈ ({A, B, v j, v (j + 1)} : Finset V) := hmem g (by
    rw [hpg, (collarPoint_apply hv.ne hgA hgB t w).2.2]
    positivity)
  simp only [Finset.mem_insert, Finset.mem_singleton, hgA, hgB, false_or] at hg
  rcases hg with rfl | rfl
  · exact ⟨w, ⟨by linarith, hw.2⟩, by rw [sectorPoint_zero, if_pos hw0.le]⟩
  · exact ⟨-w, ⟨by linarith [hw.2], by linarith⟩,
      by rw [sectorPoint_zero, if_neg (by linarith), neg_neg]⟩

/-- The first coordinate of a collar. -/
theorem edgePlane_fst_cases (hi : i < n) (hσ : 0 ≤ σ) :
    ((edgePlane n i m σ).1 = m ∧ i = 0 ∧ (edgePlane n i m σ).2 = σ + max 0 (-m)) ∨
    ((edgePlane n i m σ).1 = -m ∧ i + 1 = n ∧ (edgePlane n i m σ).2 = -(σ + max 0 m)) ∨
    ((edgePlane n i m σ).1 = -max |m| σ ∧ i ≠ 0 ∧ i + 1 ≠ n ∧
      |(edgePlane n i m σ).2| ≤ max |m| σ) := by
  by_cases h0 : i = 0
  · subst h0
    exact Or.inl ⟨by rw [edgePlane_zero], rfl, by rw [edgePlane_zero]⟩
  by_cases hl : i + 1 = n
  · have := hv.three_le
    exact Or.inr (Or.inl ⟨by rw [edgePlane_last (by omega) hl], hl,
      by rw [edgePlane_last (by omega) hl]⟩)
  · exact Or.inr (Or.inr ⟨by rw [edgePlane_middle h0 hl], h0, hl,
      abs_edgePlane_snd_le hv.three_le hi h0 hl hσ⟩)

/-- **In the chart the sphere is the hairpin.** -/
theorem edgeChart_mem_iff (d : Finger)
    (hrad : ∀ i < n, ∀ ρ ∈ Ioc (1 - d.η) 1, ∀ x ∈ rim ({A, B, v i, v (i + 1)} : Finset V),
      radial {A, B, v i, v (i + 1)} ρ x ∈ S ↔ x ∈ τ)
    (hside : ∀ i < n, i ≠ 0 → ∀ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∀ w ∈ Icc 0 d.w,
      collarPoint A B (v i) t w ∈ τ ↔ t = d.a ∨ t = d.b)
    (hfinger : ∀ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∀ w ∈ Icc 0 (d.φ t + d.δ),
      collarPoint A B (v 0) t w ∈ τ ↔ d.Hairpin t w)
    {t k z : ℝ} (ht : t ∈ Ioo (d.a - d.ε) (d.b + d.ε)) (hk : k ∈ Ioc (-d.w) (d.φ t + d.δ))
    (hz : |z| < d.η) : edgeChart A B n v (t, k, z) ∈ S ↔ d.Hairpin t k := by
  have hw := d.w_pos
  have h2w := d.two_w_le
  have hη := d.η_le
  have ht01 : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [ht.1, d.ε_le], by linarith [ht.2, d.b_add_ε]⟩
  have hbox : ((t, k, z) : ℝ × ℝ × ℝ) ∈ edgeBox :=
    ⟨ht01, ⟨by linarith [hk.1], by linarith [hk.2, d.φ_add_lt t]⟩, abs_lt.1 (by linarith)⟩
  obtain ⟨i, hi, m, hm, σ, hσ, he, hc⟩ := hv.exists_coordinates hbox
  have hrim := hv.collar_mem_rim hi (Ioo_subset_Icc_self ht01) (Ioo_subset_Icc_self hm)
  have hzero : i + 1 = n → v (i + 1) = v 0 := fun e => by rw [e, hv.periodic]
  simp only at he hc
  obtain ⟨hk', hz'⟩ := Prod.ext_iff.1 he
  simp only at hk' hz'
  -- outside the finger the hairpin is the two lines
  have hlines : k ≤ 0 → (d.Hairpin t k ↔ (t = d.a ∨ t = d.b)) := fun hk0 => by
    have := d.φ_pos t
    refine ⟨fun h => ?_, fun h => Or.inl ⟨h, by linarith⟩⟩
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    exacts [h, absurd h (by linarith)]
  rw [hc, sectorPoint, hrad i hi (1 - σ) ⟨?_, by linarith [hσ.1]⟩ _ hrim]
  · rcases hv.edgePlane_fst_cases (m := m) hi hσ.1 with ⟨e, rfl, -⟩ | ⟨e, hl, -⟩ |
      ⟨e, h0, hl, -⟩ <;> rw [hk'] at e
    · subst e
      split_ifs with h
      · exact hfinger t ht k ⟨h, hk.2⟩
      · rw [hlines (by linarith), hside 1 (by linarith [hv.three_le]) one_ne_zero t ht (-k)
          ⟨by linarith, by linarith [hk.1]⟩]
    · have h0 : i ≠ 0 := by have := hv.three_le; omega
      split_ifs with h
      · rw [hlines (by linarith), hside i hi h0 t ht m ⟨h, by linarith [hk.1]⟩]
      · rw [hzero hl, show -m = k from e.symm]
        exact hfinger t ht k ⟨by linarith, hk.2⟩
    · have hmw : |m| ≤ d.w := by linarith [le_max_left |m| σ, hk.1]
      rw [hlines (by linarith [le_max_left |m| σ, abs_nonneg m])]
      split_ifs with h
      · exact hside i hi h0 t ht m ⟨h, (le_abs_self m).trans hmw⟩
      · exact hside (i + 1) (by omega) (by omega) t ht (-m)
          ⟨by linarith, (neg_le_abs m).trans hmw⟩
  · rcases hv.edgePlane_fst_cases (m := m) hi hσ.1 with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨e, -, -, -⟩
    · rw [hz'] at e
      linarith [le_abs_self z, le_max_left 0 (-m)]
    · rw [hz'] at e
      linarith [neg_le_abs z, le_max_left 0 m]
    · rw [hk'] at e
      linarith [le_max_right |m| σ, hk.1]

end IsEdgeCycle

/-- **The push**: a homeomorphism of the polyhedron takes a sphere radial near the rims with a
finger over an edge to one radial near the rims whose trace agrees with the old one off the
window and is the band in it. -/
theorem exists_push (hT : IsManifoldComplex T) (hv : IsEdgeCycle T A B n v)
    (hopen : IsOpenEmbedding fun q : edgeBox =>
      (⟨edgeChart A B n v q, hv.edgeChart_mem_polyhedron q.2⟩ : polyhedron T))
    (hall : ∀ s ∈ T, ({A, B} : Finset V) ⊆ s → ∃ j < n, s = {A, B, v j, v (j + 1)})
    (hnear : IsRadialNear T S τ) (d : Finger)
    (hrad : ∀ i < n, ∀ ρ ∈ Ioc (1 - d.η) 1, ∀ x ∈ rim ({A, B, v i, v (i + 1)} : Finset V),
      radial {A, B, v i, v (i + 1)} ρ x ∈ S ↔ x ∈ τ)
    (hside : ∀ i < n, i ≠ 0 → ∀ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∀ w ∈ Icc 0 d.w,
      collarPoint A B (v i) t w ∈ τ ↔ t = d.a ∨ t = d.b)
    (hfinger : ∀ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∀ w ∈ Icc 0 (d.φ t + d.δ),
      collarPoint A B (v 0) t w ∈ τ ↔ d.Hairpin t w) :
    ∃ (h : polyhedron T ≃ₜ polyhedron T) (S' : Set (V → ℝ)),
      S' = Subtype.val '' (h '' (Subtype.val ⁻¹' S)) ∧ IsRadialNear T S' (S' ∩ skeleton T 3) ∧
      (∀ p ∈ skeleton T 3, p ∉ edgeChart A B n v '' d.support → (p ∈ S' ↔ p ∈ τ)) ∧
      ∀ i < n, ∀ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∀ m ∈ Ioo (-1 : ℝ) 1,
        (edgePlane n i m 0).1 ∈ Ioc (-d.w) (d.φ t + d.δ) →
        (sectorPoint A B v i t m 0 ∈ S' ↔ d.Band t (edgePlane n i m 0).1) := by
  classical
  have hw := d.w_pos
  have h2w := d.two_w_le
  have hη := d.η_le
  set Λ : edgeBox → polyhedron T := fun q =>
    ⟨edgeChart A B n v q, hv.edgeChart_mem_polyhedron q.2⟩
  have hmem : ∀ q : edgeBox, d.slide q ∈ edgeBox := fun q => by
    by_cases h : (q : ℝ × ℝ × ℝ) ∈ d.support
    · exact d.support_subset (d.slide_mem_support h)
    · rw [d.slide_of_notMem h]
      exact q.2
  have hsurj : ∀ q : edgeBox, ∃ q' : edgeBox, d.slide q' = q := fun q => by
    obtain ⟨y, hy⟩ := d.surjective_slide q
    by_cases h : y ∈ d.support
    · exact ⟨⟨y, d.support_subset h⟩, hy⟩
    · exact ⟨⟨y, by rw [← d.slide_of_notMem h, hy]; exact q.2⟩, hy⟩
  -- the homeomorphism of the polyhedron
  let f : polyhedron T → polyhedron T := fun x =>
    if hx : x ∈ range Λ then Λ ⟨d.slide hx.choose, hmem _⟩ else x
  have hf : ∀ q, f (Λ q) = Λ ⟨d.slide q, hmem q⟩ := fun q => by
    have hx : Λ q ∈ range Λ := mem_range_self q
    simp only [f, dif_pos hx]
    exact congrArg Λ (Subtype.ext
      (congrArg (fun q : edgeBox => d.slide q) (hopen.injective hx.choose_spec)))
  set K : Set (polyhedron T) := Λ '' (Subtype.val ⁻¹' d.support) with hK
  have hKc : IsCompact K := (IsEmbedding.subtypeVal.isCompact_iff.2 (by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 d.support_subset]
    exact d.isCompact_support)).image hopen.continuous
  have hfix : ∀ x ∉ K, f x = x := fun x hx => by
    by_cases hr : x ∈ range Λ
    · obtain ⟨q, rfl⟩ := hr
      rw [hf]
      congr 1
      exact Subtype.ext (d.slide_of_notMem fun h => hx (mem_image_of_mem Λ h))
    · exact dif_neg hr
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => by
    by_cases hr : x ∈ range Λ
    · obtain ⟨q, rfl⟩ := hr
      refine (hopen.continuousAt_iff).1 ?_
      refine Continuous.continuousAt ?_
      rw [show f ∘ Λ = Λ ∘ fun q : edgeBox => ⟨d.slide q, hmem q⟩ from funext hf]
      exact hopen.continuous.comp ((d.continuous_slide.comp continuous_subtype_val).subtype_mk _)
    · refine continuousAt_id.congr ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds
        (fun h => hr (image_subset_range _ _ h))] with y hy using (hfix y hy).symm
  have hfb : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ range Λ <;> by_cases hy : y ∈ range Λ
      · obtain ⟨q, rfl⟩ := hx
        obtain ⟨q', rfl⟩ := hy
        rw [hf, hf] at hxy
        exact congrArg Λ
          (Subtype.ext (d.injective_slide (congrArg Subtype.val (hopen.injective hxy))))
      · obtain ⟨q, rfl⟩ := hx
        rw [hf, show f y = y from dif_neg hy] at hxy
        exact absurd (hxy ▸ mem_range_self _) hy
      · obtain ⟨q, rfl⟩ := hy
        rw [hf, show f x = x from dif_neg hx] at hxy
        exact absurd (hxy ▸ mem_range_self _) hx
      · rwa [show f x = x from dif_neg hx, show f y = y from dif_neg hy] at hxy
    · by_cases hy : y ∈ range Λ
      · obtain ⟨q, rfl⟩ := hy
        obtain ⟨q', hq'⟩ := hsurj q
        exact ⟨Λ q', (hf q').trans (congrArg Λ (Subtype.ext hq'))⟩
      · exact ⟨y, dif_neg hy⟩
  let H := homeomorphOfEqOffCompact f hfc hfb hKc hfix
  set S' := Subtype.val '' (H '' (Subtype.val ⁻¹' S)) with hS'
  have hHf : ∀ x, H x = f x := fun _ => rfl
  -- membership off the window
  have hout : ∀ p ∈ polyhedron T, p ∉ edgeChart A B n v '' d.support → (p ∈ S' ↔ p ∈ S) := by
    intro p hp hpW
    have hpK : (⟨p, hp⟩ : polyhedron T) ∉ K := by
      rintro ⟨q, hq, he⟩
      exact hpW ⟨q, hq, congrArg Subtype.val he⟩
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
      have : x = ⟨p, hp⟩ := H.injective (by
        rw [hHf ⟨p, hp⟩, hfix _ hpK]
        exact Subtype.ext he)
      rw [this] at hx
      exact hx
    · exact fun h => ⟨_, ⟨⟨p, hp⟩, h, rfl⟩, by rw [hHf, hfix _ hpK]⟩
  -- membership in the chart
  have hin : ∀ {t k z : ℝ}, t ∈ Ioo (d.a - d.ε) (d.b + d.ε) →
      k ∈ Ioc (-d.w) (d.φ t + d.δ) → |z| ≤ 4 * d.η / 5 →
      (edgeChart A B n v (t, k, z) ∈ S' ↔ d.Band t k) := by
    intro t k z ht hk hz
    have ht01 : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [ht.1, d.ε_le], by linarith [ht.2, d.b_add_ε]⟩
    have hq : ((t, k, z) : ℝ × ℝ × ℝ) ∈ edgeBox :=
      ⟨ht01, ⟨by linarith [hk.1], by linarith [hk.2, d.φ_add_lt t]⟩, abs_lt.1 (by linarith)⟩
    obtain ⟨⟨⟨t', k', z'⟩, hq'⟩, he⟩ := hsurj ⟨(t, k, z), hq⟩
    simp only at he
    obtain ⟨rfl, e2⟩ : t' = t ∧ _ := Prod.ext_iff.1 he
    obtain ⟨e2, rfl⟩ : _ ∧ z' = z := Prod.ext_iff.1 e2
    simp only at e2
    have hk' : k' ∈ Ioc (-d.w) (d.φ t' + d.δ) := by
      by_cases h : ((t', k', z') : ℝ × ℝ × ℝ) ∈ d.support
      · exact ⟨by linarith [h.2.1.1], h.2.1.2⟩
      · rw [d.slide_of_notMem h] at e2
        exact (show k' = k from e2) ▸ hk
    rw [show edgeChart A B n v (t', k, z') = (H (Λ ⟨(t', k', z'), hq'⟩) : V → ℝ) by
      rw [hHf, hf]
      show _ = edgeChart A B n v (d.slide (t', k', z'))
      rw [he], hS', Subtype.val_injective.mem_set_image, H.injective.mem_set_image, mem_preimage,
      ← e2, ← d.hairpin_iff_band hz]
    exact hv.edgeChart_mem_iff d hrad hside hfinger ht hk' (by linarith [d.w_pos])
  have hsk : ∀ p ∈ skeleton T 3, p ∈ polyhedron T := fun p ⟨G, _, ⟨s, hs, hGs⟩, hpG⟩ =>
    mem_iUnion₂.2 ⟨s, hs, cell_mono hGs hpG⟩
  have htri : ∀ p ∈ skeleton T 3, (p ∈ S ↔ p ∈ τ) := fun p hp =>
    ⟨fun h => hnear.1.subset ⟨h, hp⟩, fun h => (hnear.1.superset h).1⟩
  -- collars with small heights
  have hcollar : ∀ i < n, ∀ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∀ m ∈ Ioo (-1 : ℝ) 1,
      (edgePlane n i m 0).1 ∈ Ioc (-d.w) (d.φ t + d.δ) → ∀ σ ∈ Ico 0 (d.w / 4),
      (sectorPoint A B v i t m σ ∈ S' ↔ d.Band t (edgePlane n i m 0).1) := by
    intro i hi t ht m hm hk σ hσ
    have hk1 := d.φ_add_lt t
    have hn := hv.three_le
    rw [← hv.edgeChart_apply hi hσ.1]
    rcases hv.edgePlane_fst_cases (m := m) hi hσ.1 with ⟨e1, rfl, e2⟩ | ⟨e1, hl, e2⟩ |
      ⟨e1, h0, hl, e2⟩ <;>
      rcases hv.edgePlane_fst_cases (m := m) hi le_rfl with ⟨f1, g, -⟩ | ⟨f1, g, -⟩ |
        ⟨f1, g, g', -⟩
    all_goals try omega
    · rw [f1] at hk ⊢
      rw [show edgePlane n 0 m σ = (m, σ + max 0 (-m)) from Prod.ext e1 e2]
      exact hin ht hk (abs_le.2 ⟨by linarith [hσ.1, le_max_left 0 (-m)], by
        linarith [hσ.2, max_le d.w_pos.le (by linarith [hk.1] : -m ≤ d.w)]⟩)
    · rw [f1] at hk ⊢
      rw [show edgePlane n i m σ = (-m, -(σ + max 0 m)) from Prod.ext e1 e2]
      exact hin ht hk (by
        rw [abs_neg, abs_of_nonneg (by linarith [hσ.1, le_max_left 0 m])]
        linarith [hσ.2, max_le d.w_pos.le (by linarith [hk.1] : m ≤ d.w)])
    · rw [f1, max_eq_left (abs_nonneg m)] at hk ⊢
      have hm' : |m| < d.w := by linarith [hk.1]
      have hN : max |m| σ < d.w := max_lt hm' (by linarith [hσ.2])
      rw [show edgePlane n i m σ = (-max |m| σ, (edgePlane n i m σ).2) from Prod.ext e1 rfl,
        hin ht ⟨by linarith, by
          linarith [abs_nonneg m, le_max_left |m| σ, d.φ_pos t, d.δ_pos]⟩ (e2.trans (by linarith))]
      -- both lie above the band or have one coordinate
      rcases le_total σ |m| with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h]
        simp only [Finger.Band, show ¬ -σ ≤ -(d.w / 2) by linarith [hσ.2],
          show ¬ -|m| ≤ -(d.w / 2) by linarith [hσ.2],
          show -σ ≠ -(d.w / 2) by intro e; linarith [hσ.2],
          show -|m| ≠ -(d.w / 2) by intro e; linarith [hσ.2], and_false]
  refine ⟨H, S', hS', ⟨rfl, fun s hs => ?_⟩, fun p hp hpW => (hout p (hsk p hp) hpW).trans
    (htri p hp), fun i hi t ht m hm hk => hcollar i hi t ht m hm hk 0 ⟨le_rfl, by linarith⟩⟩
  obtain ⟨ρ₀, hρ₀, hρ⟩ := hnear.2 s hs
  refine ⟨max ρ₀ (1 - d.w / 4), ⟨le_max_of_le_left hρ₀.1, max_lt hρ₀.2 (by linarith)⟩,
    fun ρ hρ' x hx => ?_⟩
  rcases hρ'.2.lt_or_eq with hlt | rfl
  swap
  · have hx3 : x ∈ skeleton T 3 := by
      obtain ⟨hc, u, hu, h0⟩ := hx
      refine ⟨s.erase u, by rw [Finset.card_erase_of_mem hu, hT.card_eq s hs],
        ⟨s, hs, Finset.erase_subset u s⟩,
        mem_cell_of_subset hc (Finset.erase_subset u s) fun y hy => ?_⟩
      by_cases e : y = u
      · rw [e, h0]
      · exact hc.1 y fun h => hy (Finset.mem_erase.2 ⟨e, h⟩)
    simp [radial, hx3]
  have hρlo : 1 - d.w / 4 < ρ := (le_max_right _ _).trans_lt hρ'.1
  have hx3 : x ∈ skeleton T 3 := by
    obtain ⟨hc, u, hu, h0⟩ := hx
    refine ⟨s.erase u, by rw [Finset.card_erase_of_mem hu, hT.card_eq s hs],
      ⟨s, hs, Finset.erase_subset u s⟩,
      mem_cell_of_subset hc (Finset.erase_subset u s) fun y hy => ?_⟩
    by_cases e : y = u
    · rw [e, h0]
    · exact hc.1 y fun h => hy (Finset.mem_erase.2 ⟨e, h⟩)
  -- either the end is a collar in range or nothing moves
  by_cases hwin : ∃ j < n, s = ({A, B, v j, v (j + 1)} : Finset V) ∧
      ∃ t ∈ Ioo (d.a - d.ε) (d.b + d.ε), ∃ m ∈ Ioo (-1 : ℝ) 1,
        (edgePlane n j m 0).1 ∈ Ioc (-d.w) (d.φ t + d.δ) ∧ x = sectorPoint A B v j t m 0
  · obtain ⟨j, hj, rfl, t, ht, m, hm, hk, rfl⟩ := hwin
    have e : radial {A, B, v j, v (j + 1)} ρ (sectorPoint A B v j t m 0) =
        sectorPoint A B v j t m (1 - ρ) := by
      rw [sectorPoint_zero, sectorPoint, sub_sub_cancel]
    rw [e, hcollar j hj t ht m hm hk _ ⟨by linarith, by linarith⟩]
    exact ⟨fun h => ⟨(hcollar j hj t ht m hm hk 0 ⟨le_rfl, by linarith⟩).2 h, hx3⟩,
      fun h => (hcollar j hj t ht m hm hk 0 ⟨le_rfl, by linarith⟩).1 h.1⟩
  have hcard := hT.card_eq s hs
  have hρ0 : 0 < ρ := by linarith
  have hnot : ∀ y, y = radial s ρ x ∨ y = x → y ∉ edgeChart A B n v '' d.support := by
    rintro y hy ⟨q, hq, rfl⟩
    obtain ⟨i, hi, m, hm, σ, hσ, he, hc⟩ := hv.exists_coordinates (d.support_subset hq)
    obtain ⟨hk1, hk2⟩ := hq.2.1
    have ht : q.1 ∈ Ioo (d.a - d.ε) (d.b + d.ε) :=
      ⟨by linarith [hq.1.1, d.ε_pos], by linarith [hq.1.2, d.ε_pos]⟩
    have ht01 : q.1 ∈ Ioo (0 : ℝ) 1 := (d.support_subset hq).1
    -- the coordinate without height is in range as well
    have hrange : ∀ j < n, ∀ m', edgePlane n j m' 0 = edgePlane n i m 0 →
        (edgePlane n j m' 0).1 ∈ Ioc (-d.w) (d.φ q.1 + d.δ) := by
      intro j _ m' e
      rw [e]
      have hk0 := congrArg Prod.fst he
      rcases hv.edgePlane_fst_cases (m := m) hi hσ.1 with ⟨e1, i0, -⟩ | ⟨e1, i0, -⟩ |
        ⟨e1, i0, i1, -⟩ <;>
        rcases hv.edgePlane_fst_cases (m := m) hi le_rfl with ⟨f1, g, -⟩ | ⟨f1, g, -⟩ |
          ⟨f1, g, g', -⟩
      all_goals have := hv.three_le
      all_goals try omega
      · rw [f1]
        exact ⟨by linarith, by linarith⟩
      · rw [f1]
        exact ⟨by linarith, by linarith⟩
      · rw [f1, max_eq_left (abs_nonneg m)]
        rw [hk0] at e1
        exact ⟨by linarith [le_max_left |m| σ], by linarith [abs_nonneg m, d.φ_pos q.1, d.δ_pos]⟩
    rcases hy with hy | hy
    · -- an inner point tells its tetrahedron
      rw [hc] at hy
      rcases radial_eq_radial (hv.card_eq hi) hcard
        (hv.collar_mem_rim hi (Ioo_subset_Icc_self ht01) (Ioo_subset_Icc_self hm)) hx
        ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ ⟨hρ0, hlt.le⟩ hy with ⟨-, h1, -⟩ | ⟨rfl, -, hxe⟩
      · linarith
      · exact hwin ⟨i, hi, rfl, q.1, ht, m, hm, hrange i hi m rfl,
          hxe.symm.trans (sectorPoint_zero A B v i q.1 m).symm⟩
    · -- an end on the window is a collar
      have hσ0 : σ = 0 := hv.eq_zero_of_mem_skeleton hi (Ioo_subset_Icc_self ht01)
        (Ioo_subset_Icc_self hm) hσ (hc ▸ hy ▸ hx3)
      subst hσ0
      rw [hc] at hy
      obtain ⟨j, hj, hsj, m', hm', e⟩ :=
        hv.exists_sectorPoint_of_mem_cell hall hi ht01 hm hs (hy ▸ hx.1)
      refine hwin ⟨j, hj, hsj, q.1, ht, m', hm', hrange j hj m' ?_, (e.trans hy).symm⟩
      exact (hv.eq_of_sectorPoint_eq hj hi ht01 ht01 hm' hm ⟨le_rfl, one_pos⟩ ⟨le_rfl, one_pos⟩ e).2
  have hxp : radial s ρ x ∈ polyhedron T :=
    mem_iUnion₂.2 ⟨s, hs, radial_mem_cell hx.1 hρ0.le hlt.le⟩
  rw [hout _ hxp (hnot _ (Or.inl rfl)), hρ ρ ⟨(le_max_left _ _).trans_lt hρ'.1, hlt.le⟩ x hx]
  exact ⟨fun h => ⟨(hout x (hsk x hx3) (hnot x (Or.inr rfl))).2 ((htri x hx3).2 h), hx3⟩,
    fun h => (htri x hx3).1 ((hout x (hsk x hx3) (hnot x (Or.inr rfl))).1 h.1)⟩

end EquivariantSphere

end
