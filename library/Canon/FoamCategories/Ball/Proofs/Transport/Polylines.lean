/-
Polylines across a round annulus.
-/
import Canon.FoamCategories.Ball.Proofs.Transport.RimLift
import Canon.Lemmas.Jordan.ArcChain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Polylines across an annulus

Points of the inner rim of a round annulus are joined to their images under a homeomorphism that
ends an isotopy and takes the inner disc onto the outer one by disjoint polylines with corners on
concentric circles, each segment crossing one band between two neighbouring circles: the corners
interpolate the angles linearly, on circles close enough for the segments to climb.

## Main definitions

* `FloerLinks.Transport.IsPolylines`: such polylines.

## Main results

* `FloerLinks.Transport.exists_polylines`: their existence.
* `FloerLinks.Transport.IsPolylines.meet`: two segments meet at most in common ends.
* `FloerLinks.Transport.IsPolylines.isArc`: each polyline is an arc.
-/

open Set GlFoam FoamCat
open FloerLinks.MorseFlat (discFun mem_roundDisc_iff_discFun mem_frontier_iff_discFun
  mem_interior_iff_discFun)
open scoped Real

noncomputable section

namespace FloerLinks.Transport

variable {o : ℝ × ℝ} {ρ₀ ρ : ℝ} {ι : Type*}

/-- Polylines across the bands between the circles of radii `r 0 < … < r n`: the corner `k` lies
on the circle `k`, each segment inside its band, and those of different polylines are disjoint. -/
structure IsPolylines (o : ℝ × ℝ) (ρ₀ ρ : ℝ) (n : ℕ) (r : ℕ → ℝ) (v : ι → ℕ → ℝ × ℝ) : Prop where
  /-- The inner radius is positive. -/
  pos : 0 < ρ₀
  /-- There are at least two bands. -/
  two_le : 2 ≤ n
  /-- The first circle is the inner rim. -/
  radius_first : r 0 = ρ₀
  /-- The last circle is the outer rim. -/
  radius_last : r n = ρ
  /-- The radii increase. -/
  radius_lt : ∀ k < n, r k < r (k + 1)
  /-- The corners lie on their circles. -/
  mem_circle : ∀ i, ∀ k ≤ n, v i k ∈ frontier (roundDisc o (r k))
  /-- Each segment crosses its band. -/
  open_subset : ∀ i, ∀ k < n, openSegment ℝ (v i k) (v i (k + 1)) ⊆
    interior (roundDisc o (r (k + 1))) \ roundDisc o (r k)
  /-- Different polylines are disjoint. -/
  disjoint : ∀ i j, i ≠ j → ∀ k < n,
    Disjoint (segment ℝ (v i k) (v i (k + 1))) (segment ℝ (v j k) (v j (k + 1)))

namespace IsPolylines

variable {n : ℕ} {r : ℕ → ℝ} {v : ι → ℕ → ℝ × ℝ} (h : IsPolylines o ρ₀ ρ n r v)
include h

/-- The radii grow with the number of the circle. -/
theorem radius_le {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n) : r k ≤ r l := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l _ ih => exact (ih (by omega)).trans (h.radius_lt l (by omega)).le

/-- The radii are positive. -/
theorem radius_pos {k : ℕ} (hk : k ≤ n) : 0 < r k :=
  h.pos.trans_le (h.radius_first ▸ h.radius_le (Nat.zero_le k) hk)

/-- A point of a segment is at its first corner, at its last one, or inside its band. -/
theorem mem_cases {i : ι} {k : ℕ} (hk : k < n) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (v i k) (v i (k + 1))) :
    (z = v i k ∧ discFun o 0 z = r k ^ 2) ∨ (z = v i (k + 1) ∧ discFun o 0 z = r (k + 1) ^ 2) ∨
      (r k ^ 2 < discFun o 0 z ∧ discFun o 0 z < r (k + 1) ^ 2) := by
  have hc : ∀ l ≤ n, discFun o 0 (v i l) = r l ^ 2 := fun l hl => by
    have := (mem_frontier_iff_discFun (h.radius_pos hl).ne').1 (h.mem_circle i l hl)
    simp only [discFun] at this ⊢
    linarith
  rw [← insert_endpoints_openSegment] at hz
  rcases hz with rfl | rfl | hz
  · exact .inl ⟨rfl, hc k hk.le⟩
  · exact .inr (.inl ⟨rfl, hc (k + 1) hk⟩)
  · obtain ⟨h₁, h₂⟩ := h.open_subset i k hk hz
    rw [mem_interior_iff_discFun (h.radius_pos hk).ne'] at h₁
    rw [mem_roundDisc_iff_discFun] at h₂
    simp only [discFun] at h₁ h₂ ⊢
    exact .inr (.inr ⟨by linarith, by linarith⟩)

/-- The squared radii grow strictly. -/
theorem sq_radius_lt {k l : ℕ} (hkl : k < l) (hl : l ≤ n) : r k ^ 2 < r l ^ 2 :=
  pow_lt_pow_left₀ ((h.radius_lt k (by omega)).trans_le (h.radius_le hkl hl))
    (h.radius_pos (by omega)).le two_ne_zero

/-- Segments of polylines with one number of the band are those of one polyline, or disjoint. -/
theorem eq_of_mem {i j : ι} {k : ℕ} (hk : k < n) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (v i k) (v i (k + 1))) (hz' : z ∈ segment ℝ (v j k) (v j (k + 1))) :
    i = j :=
  by_contra fun hne => disjoint_left.1 (h.disjoint i j hne k hk) hz hz'

/-- **Meetings.**  Two segments meet at most in common ends, and then follow each other on one
polyline. -/
theorem meet {i j : ι} {k l : ℕ} (hk : k < n) (hl : l < n) (hne : (i, k) ≠ (j, l)) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (v i k) (v i (k + 1))) (hz' : z ∈ segment ℝ (v j l) (v j (l + 1))) :
    i = j ∧ ((l = k + 1 ∧ z = v i l) ∨ (k = l + 1 ∧ z = v i k)) := by
  -- two segments of which the first comes first
  have key : ∀ {i j : ι} {k l : ℕ}, l < n → k < l → z ∈ segment ℝ (v i k) (v i (k + 1)) →
      z ∈ segment ℝ (v j l) (v j (l + 1)) → i = j ∧ l = k + 1 ∧ z = v i l := by
    intro i j k l hl hkl hz hz'
    have hk : k < n := hkl.trans hl
    have hle : r (k + 1) ^ 2 ≤ r l ^ 2 := by
      rcases (show k + 1 ≤ l from hkl).eq_or_lt with e | e
      · rw [e]
      · exact (h.sq_radius_lt e hl.le).le
    have hkl' := h.sq_radius_lt hkl hl.le
    have hll := h.sq_radius_lt (Nat.lt_succ_self l) hl
    rcases h.mem_cases hk hz with ⟨-, e⟩ | ⟨e, e'⟩ | ⟨-, e⟩ <;>
      rcases h.mem_cases hl hz' with ⟨q, q'⟩ | ⟨-, q'⟩ | ⟨q', -⟩
    all_goals first
      | exact absurd (e.symm.trans q') (by intro; linarith)
      | linarith
      | skip
    -- the common corner
    have hl' : l = k + 1 := by
      by_contra hne
      linarith [h.sq_radius_lt (show k + 1 < l by omega) hl.le]
    subst hl'
    refine ⟨h.eq_of_mem hl ?_ hz', rfl, e⟩
    rw [e]
    exact left_mem_segment ℝ _ _
  rcases lt_trichotomy k l with hkl | rfl | hkl
  · obtain ⟨e, e₁, e₂⟩ := key hl hkl hz hz'
    exact ⟨e, .inl ⟨e₁, e₂⟩⟩
  · exact absurd (congrArg (·, k) (h.eq_of_mem hk hz hz')) hne
  · obtain ⟨rfl, e₁, e₂⟩ := key hk hkl hz' hz
    exact ⟨rfl, .inr ⟨e₁, e₂⟩⟩

/-- The segments lie in the outer disc and off the open inner one; inside, they are between
the rims. -/
theorem open_subset_annulus {i : ι} {k : ℕ} (hk : k < n) :
    openSegment ℝ (v i k) (v i (k + 1)) ⊆ interior (roundDisc o ρ) \ roundDisc o ρ₀ := by
  intro z hz
  obtain ⟨h₁, h₂⟩ := h.open_subset i k hk hz
  rw [mem_interior_iff_discFun (h.radius_pos hk).ne'] at h₁
  rw [mem_roundDisc_iff_discFun] at h₂
  rw [Set.mem_sdiff, ← h.radius_last, ← h.radius_first,
    mem_interior_iff_discFun (h.radius_pos le_rfl).ne', mem_roundDisc_iff_discFun]
  have a := pow_le_pow_left₀ (h.radius_pos hk).le (h.radius_le hk le_rfl) 2
  have b := pow_le_pow_left₀ (h.radius_pos (Nat.zero_le n)).le (h.radius_le (Nat.zero_le k) hk.le) 2
  simp only [discFun] at h₁ h₂ ⊢
  exact ⟨by linarith, by linarith⟩

/-- The corners of a band differ. -/
theorem ne_next {i : ι} {k : ℕ} (hk : k < n) : v i k ≠ v i (k + 1) := fun e => by
  obtain ⟨h₁, h₂⟩ := h.open_subset i k hk (show v i k ∈ openSegment ℝ (v i k) (v i (k + 1)) by
    rw [← e, openSegment_same]
    exact rfl)
  exact h₂ ((isCompact_roundDisc _ _).isClosed.frontier_subset (h.mem_circle i k hk.le))

/-- **Arcs.**  Each polyline is an arc. -/
theorem isArc (i : ι) :
    Jordan.IsArc (⋃ k ∈ Iio n, segment ℝ (v i k) (v i (k + 1))) (v i 0) (v i n) := by
  have key : ∀ l, 1 ≤ l → l ≤ n →
      Jordan.IsArc (⋃ k ∈ Iio l, segment ℝ (v i k) (v i (k + 1))) (v i 0) (v i l) := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base =>
      intro h1
      have e : (⋃ k ∈ Iio 1, segment ℝ (v i k) (v i (k + 1))) = segment ℝ (v i 0) (v i 1) := by
        ext z
        simp
      rw [e]
      exact Jordan.isArc_segment (h.ne_next h1)
    | succ l hl ih =>
      intro hln
      have e : (⋃ k ∈ Iio (l + 1), segment ℝ (v i k) (v i (k + 1))) =
          (⋃ k ∈ Iio l, segment ℝ (v i k) (v i (k + 1))) ∪ segment ℝ (v i l) (v i (l + 1)) := by
        rw [← Order.succ_eq_add_one l, Order.Iio_succ_eq_insert, biUnion_insert, union_comm]
        rfl
      rw [e]
      refine (ih (by omega)).union (Jordan.isArc_segment (h.ne_next hln)) ?_
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨(ih (by omega)).right_mem, left_mem_segment ℝ _ _⟩)
      rintro z ⟨hz, hz'⟩
      obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
      have hk' : k < l := hk
      obtain ⟨-, ⟨-, e⟩ | ⟨e, -⟩⟩ := h.meet (hk'.trans hln) hln (by simp; omega) hz hz'
      · exact e
      · omega
  exact key n (by linarith [h.two_le]) le_rfl

/-- A polyline runs between the rims, its two ends apart. -/
theorem arc_subset (i : ι) : (⋃ k ∈ Iio n, segment ℝ (v i k) (v i (k + 1))) ⊆
    interior (roundDisc o ρ) \ roundDisc o ρ₀ ∪ {v i 0, v i n} := by
  refine iUnion₂_subset fun k (hk : k < n) z hz => ?_
  rw [← insert_endpoints_openSegment] at hz
  have hcorner : ∀ l ≤ n, v i l ∈
      interior (roundDisc o ρ) \ roundDisc o ρ₀ ∪ {v i 0, v i n} := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · exact .inr (.inl rfl)
    rcases hl.eq_or_lt with rfl | hl'
    · exact .inr (.inr rfl)
    have e := (mem_frontier_iff_discFun (h.radius_pos hl).ne').1 (h.mem_circle i l hl)
    have a := h.sq_radius_lt h0 hl
    have b := h.sq_radius_lt hl' le_rfl
    rw [h.radius_first] at a
    rw [h.radius_last] at b
    refine .inl ⟨(mem_interior_iff_discFun ?_).2 ?_, fun hm => ?_⟩
    · exact h.radius_last ▸ (h.radius_pos le_rfl).ne'
    · simp only [discFun] at e ⊢
      linarith
    · rw [mem_roundDisc_iff_discFun] at hm
      simp only [discFun] at e hm
      linarith
  rcases hz with rfl | rfl | hz
  exacts [hcorner k hk.le, hcorner (k + 1) hk, .inl (h.open_subset_annulus hk hz)]

/-- Different polylines are disjoint. -/
theorem disjoint_arc {i j : ι} (hij : i ≠ j) :
    Disjoint (⋃ k ∈ Iio n, segment ℝ (v i k) (v i (k + 1)))
      (⋃ k ∈ Iio n, segment ℝ (v j k) (v j (k + 1))) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
  obtain ⟨l, hl, hz'⟩ := mem_iUnion₂.1 hz'
  exact hij (h.meet hk hl (fun e => hij (congrArg Prod.fst e)) hz hz').1

end IsPolylines

/-- Two points at one radius are no farther apart than the radius times their angles. -/
theorem dist_polar_le {a b : ℝ} (ha : 0 ≤ a) (θ φ : ℝ) :
    dist (polar o a θ) (polar o b φ) ≤ a * |θ - φ| + |a - b| := by
  have key : ∀ g : ℝ → ℝ, (∀ x y, |g x - g y| ≤ |x - y|) → (∀ x, |g x| ≤ 1) →
      |a * g θ - b * g φ| ≤ a * |θ - φ| + |a - b| := fun g hg hg' => by
    rw [show a * g θ - b * g φ = a * (g θ - g φ) + (a - b) * g φ by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (hg θ φ) ha
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg' φ)
  rw [Prod.dist_eq, max_le_iff]
  simp only [polar, Real.dist_eq, add_sub_add_left_eq_sub]
  exact ⟨key _ (fun x y => Real.abs_cos_sub_cos_le x y) Real.abs_cos_le_one,
    key _ (fun x y => Real.abs_sin_sub_sin_le x y) Real.abs_sin_le_one⟩

/-- A short segment between two circles climbs. -/
theorem openSegment_polar_subset {a b θ φ : ℝ} (ha : 0 < a)
    (hcos : a < b * Real.cos (φ - θ)) :
    openSegment ℝ (polar o a θ) (polar o b φ) ⊆
      interior (roundDisc o b) \ roundDisc o a := by
  intro z hz
  have hab : a < |b| := hcos.trans_le ((le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
  have hb : b ≠ 0 := fun e => by
    rw [e, abs_zero] at hab
    linarith
  obtain ⟨u, s, hu, hs, hus, rfl⟩ := hz
  obtain rfl : u = 1 - s := by linarith
  have hsq : discFun o 0 ((1 - s) • polar o a θ + s • polar o b φ) =
      (1 - s) ^ 2 * a ^ 2 + 2 * (1 - s) * s * (a * (b * Real.cos (φ - θ))) + s ^ 2 * b ^ 2 := by
    simp only [discFun, polar, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Real.cos_sub]
    linear_combination ((1 - s) ^ 2 * a ^ 2) * Real.sin_sq_add_cos_sq θ +
      (s ^ 2 * b ^ 2) * Real.sin_sq_add_cos_sq φ
  have hm₁ : a * a < a * (b * Real.cos (φ - θ)) := mul_lt_mul_of_pos_left hcos ha
  have hm₂ : a * (b * Real.cos (φ - θ)) ≤ a * |b| := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))) ha.le
  have hss := mul_pos hu hs
  rw [Set.mem_sdiff, mem_interior_iff_discFun hb, mem_roundDisc_iff_discFun]
  simp only [discFun] at hsq ⊢
  constructor
  · nlinarith [sq_abs b, mul_lt_mul_of_pos_left hab hss, mul_nonneg hu.le (sub_nonneg.2 hab.le),
      mul_pos hu (sub_pos.2 hab), mul_pos (mul_pos hu (sub_pos.2 hab))
        (show 0 < (1 + s) * |b| + (1 - s) * a by positivity)]
  · nlinarith [sq_abs b, mul_lt_mul_of_pos_left hm₁ hss, pow_lt_pow_left₀ hab ha.le two_ne_zero,
      mul_pos (mul_pos hs hs) (sub_pos.2 (pow_lt_pow_left₀ hab ha.le two_ne_zero))]

/-- Points of the inner rim and their images have angles whose interpolations stay apart. -/
theorem exists_angles (h₀ : 0 < ρ₀) (hρ : 0 < ρ) {f : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hf : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = f x)
    (hfd : f '' roundDisc o ρ₀ = roundDisc o ρ) {p : ι → ℝ × ℝ}
    (hp : ∀ i, p i ∈ frontier (roundDisc o ρ₀)) (hinj : Function.Injective p) :
    ∃ α β : ι → ℝ, (∀ i, p i = polar o ρ₀ (α i) ∧ f (p i) = polar o ρ (β i)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ R ≠ 0, ∀ i j, i ≠ j →
        polar o R ((1 - s) * α i + s * β i) ≠ polar o R ((1 - s) * α j + s * β j) := by
  obtain ⟨l, -, hlm, hls, hl⟩ := exists_rimAngle h₀ hρ hf hfd
  choose α hα using fun i => Circle.exp_surjective (direction (p i - o))
  have hpα : ∀ i, p i = polar o ρ₀ (α i) := fun i => eq_polar_of_mem_frontier h₀ (hp i) (hα i)
  refine ⟨α, fun i => l (α i), fun i => ⟨hpα i, (congrArg f (hpα i)).trans (hl _)⟩,
    fun s hs R hR i j hij e => ?_⟩
  obtain ⟨k, hk⟩ := exists_int_of_polar_eq hR e
  have hper : Function.Periodic (fun x => l x - x) (2 * π) := fun x => by
    simp only [hls]
    ring
  have hper' : l (α j + k * (2 * π)) - (α j + k * (2 * π)) = l (α j) - α j :=
    (hper.int_mul k) (α j)
  have hmono : StrictMono fun θ => (1 - s) * θ + s * l θ := fun x y hxy => by
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa using hxy
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 hxy).le,
        mul_pos hs0 (sub_pos.2 (hlm hxy))]
  have hα' : α i = α j + k * (2 * π) := hmono.injective (hk.trans (by
    linear_combination -(s * hper')))
  refine hij (hinj ?_)
  rw [hpα, hpα, hα']
  exact ((show Function.Periodic (polar o ρ₀) (2 * π) from fun x => polar_add_two_pi x).int_mul k) _

/-- Finitely many paths that are apart at every time keep a distance. -/
theorem exists_separation [Finite ι] {P : ι → ℝ → ℝ × ℝ} (hc : ∀ i, Continuous (P i))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → P i s ≠ P j s) :
    ∃ g > 0, ∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, g ≤ dist (P i s) (P j s) := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ q : {q : ι × ι // q.1 ≠ q.2}, ∃ g : ℝ, 0 < g ∧
      ∀ s ∈ Icc (0 : ℝ) 1, g ≤ dist (P q.1.1 s) (P q.1.2 s) := fun q =>
    isCompact_Icc.exists_forall_le' ((hc q.1.1).dist (hc q.1.2)).continuousOn
      fun s hs => dist_pos.2 (hne s hs q.1.1 q.1.2 q.2)
  choose g hg hgP using h1
  refine ⟨Finset.univ.inf' ⟨none, Finset.mem_univ _⟩ (fun q => Option.elim q 1 g), ?_, ?_⟩
  · refine (Finset.lt_inf'_iff _).2 ?_
    rintro (- | q) -
    exacts [one_pos, hg q]
  · intro i j hij s hs
    exact (Finset.inf'_le (fun q => Option.elim q 1 g)
      (Finset.mem_univ (some (⟨(i, j), hij⟩ : {q : ι × ι // q.1 ≠ q.2})))).trans
      (hgP ⟨(i, j), hij⟩ s hs)

/-- Enough steps make short segments that climb. -/
theorem exists_steps {g C : ℝ} (hg : 0 < g) (hC : 0 ≤ C) (h₀ : 0 ≤ ρ₀) (hlt : ρ₀ < ρ) :
    ∃ n : ℕ, (2 : ℝ) < n ∧ 2 * ((ρ * C + (ρ - ρ₀)) / n) < g ∧
      ρ * C ^ 2 < 2 * (ρ - ρ₀) * n := by
  have hd := sub_pos.2 hlt
  have hρ : 0 ≤ ρ := h₀.trans hlt.le
  obtain ⟨n, hn⟩ := exists_nat_gt
    (2 + 2 * (ρ * C + (ρ - ρ₀)) / g + ρ * C ^ 2 / (2 * (ρ - ρ₀)))
  have a : 0 ≤ 2 * (ρ * C + (ρ - ρ₀)) / g := by positivity
  have b : 0 ≤ ρ * C ^ 2 / (2 * (ρ - ρ₀)) := by positivity
  refine ⟨n, by linarith, ?_, ?_⟩
  · rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    have := (div_lt_iff₀ hg).1 (show 2 * (ρ * C + (ρ - ρ₀)) / g < n by linarith)
    linarith
  · have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (ρ - ρ₀))).1
      (show ρ * C ^ 2 / (2 * (ρ - ρ₀)) < n by linarith)
    linarith

/-- A step of the angle is small against a step of the radius. -/
theorem lt_mul_cos {a b δ C : ℝ} {n : ℕ} (hn : (0 : ℝ) < n) (hb : b ≤ ρ) (hb0 : 0 ≤ b)
    (hab : b - a = (ρ - ρ₀) / n) (hδ : |δ| ≤ C / n) (hclimb : ρ * C ^ 2 < 2 * (ρ - ρ₀) * n) :
    a < b * Real.cos δ := by
  have hδ2 : δ ^ 2 ≤ C ^ 2 / n ^ 2 := by
    rw [← div_pow]
    exact sq_le_sq.2 (hδ.trans (le_abs_self _))
  have hkey : b * δ ^ 2 < 2 * ((ρ - ρ₀) / n) := by
    refine (mul_le_mul hb hδ2 (sq_nonneg δ) (hb0.trans hb)).trans_lt ?_
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ (pow_pos hn 2) hn, pow_two (n : ℝ)]
    nlinarith [mul_lt_mul_of_pos_right hclimb hn]
  nlinarith [mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := δ)) hb0]

/-- **Polylines.**  Points of the inner rim are joined to their images across the annulus. -/
theorem exists_polylines (h₀ : 0 < ρ₀) (hlt : ρ₀ < ρ) {f : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hf : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = f x)
    (hfd : f '' roundDisc o ρ₀ = roundDisc o ρ) [Finite ι] {p : ι → ℝ × ℝ}
    (hp : ∀ i, p i ∈ frontier (roundDisc o ρ₀)) (hinj : Function.Injective p) :
    ∃ (n : ℕ) (r : ℕ → ℝ) (v : ι → ℕ → ℝ × ℝ), IsPolylines o ρ₀ ρ n r v ∧
      ∀ i, v i 0 = p i ∧ v i n = f (p i) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨α, β, hαβ, hne⟩ := exists_angles h₀ (h₀.trans hlt) hf hfd hp hinj
  -- the radius and the angles at the time `s`
  set R : ℝ → ℝ := fun s => ρ₀ + s * (ρ - ρ₀) with hRdef
  set θ : ι → ℝ → ℝ := fun i s => (1 - s) * α i + s * β i with hθdef
  have hR : ∀ s ∈ Icc (0 : ℝ) 1, ρ₀ ≤ R s ∧ R s ≤ ρ := fun s hs =>
    ⟨le_add_of_nonneg_right (mul_nonneg hs.1 (sub_pos.2 hlt).le), by
      simp only [hRdef]
      nlinarith [mul_le_mul_of_nonneg_right hs.2 (sub_pos.2 hlt).le]⟩
  obtain ⟨g, hg, hgP⟩ := exists_separation (P := fun i s => polar o (R s) (θ i s))
    (fun i => (continuous_polar o).comp (.prodMk (by fun_prop) (by fun_prop)))
    fun s hs => hne s hs (R s) (h₀.trans_le (hR s hs).1).ne'
  -- small enough steps
  set C := ∑ i, |β i - α i| with hC
  have hCi : ∀ i, |β i - α i| ≤ C := fun i =>
    Finset.single_le_sum (f := fun i => |β i - α i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨n, hn2, hsmall, hclimb⟩ := exists_steps hg hC0 h₀.le hlt
  have hn0 : (0 : ℝ) < n := by linarith
  have hmem : ∀ k ≤ n, (k : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hn0).2 (by exact_mod_cast hk)⟩
  have hstep : ∀ k : ℕ, R ((k + 1 : ℕ) / n) - R (k / n) = (ρ - ρ₀) / n ∧ ∀ i,
      θ i ((k + 1 : ℕ) / n) - θ i (k / n) = (β i - α i) / n := fun k => by
    refine ⟨?_, fun i => ?_⟩ <;> simp only [hRdef, hθdef] <;> push_cast <;> ring
  refine ⟨n, fun k => R (k / n), fun i k => polar o (R (k / n)) (θ i (k / n)),
    ⟨h₀, by exact_mod_cast hn2.le, by simp [hRdef], by simp [hRdef, hn0.ne'], fun k _ => ?_,
      fun i k hk => ?_, fun i k hk => ?_, fun i j hij k hk => ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · have := (hstep k).1
    have : 0 < (ρ - ρ₀) / n := div_pos (sub_pos.2 hlt) hn0
    linarith
  · exact polar_mem_frontier (h₀.trans_le (hR _ (hmem k hk)).1).ne' _
  · refine openSegment_polar_subset (h₀.trans_le (hR _ (hmem k hk.le)).1)
      (lt_mul_cos hn0 (hR _ (hmem (k + 1) hk)).2 (h₀.le.trans (hR _ (hmem (k + 1) hk)).1)
        (hstep k).1 ?_ hclimb)
    rw [(hstep k).2 i, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hCi i) hn0.le
  · have hclose : ∀ i, ∀ z ∈ segment ℝ (polar o (R (k / n)) (θ i (k / n)))
        (polar o (R ((k + 1 : ℕ) / n)) (θ i ((k + 1 : ℕ) / n))),
        dist z (polar o (R (k / n)) (θ i (k / n))) ≤ (ρ * C + (ρ - ρ₀)) / n := fun i z hz => by
      refine Metric.mem_closedBall.1 ((convex_closedBall _ _).segment_subset
        (Metric.mem_closedBall_self ?_) (Metric.mem_closedBall.2 ?_) hz)
      · have := sub_pos.2 hlt
        have := h₀.trans hlt
        have : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
        positivity
      refine (dist_polar_le (h₀.le.trans (hR _ (hmem (k + 1) hk)).1) _ _).trans ?_
      rw [(hstep k).1, (hstep k).2 i, abs_div, abs_div, Nat.abs_cast,
        abs_of_pos (sub_pos.2 hlt), add_div, ← mul_div_assoc]
      gcongr
      · linarith
      · exact (hR _ (hmem (k + 1) hk)).2
      · exact hCi i
    refine disjoint_left.2 fun z hz hz' => ?_
    linarith [hgP i j hij _ (hmem k hk.le), hclose i z hz, hclose j z hz',
      dist_triangle_left (polar o (R (k / n)) (θ i (k / n)))
        (polar o (R (k / n)) (θ j (k / n))) z]
  · simp [hRdef, hθdef, (hαβ i).1]
  · simp [hRdef, hθdef, (hαβ i).2, hn0.ne']

end FloerLinks.Transport

end
