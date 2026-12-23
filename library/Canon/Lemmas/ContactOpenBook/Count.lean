/-
Coverings and nets of a compact contact submanifold at small scales.
-/
import Canon.Lemmas.ContactOpenBook.Bounds
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Counting points at small scales

The part of the manifold in a small ball of radius `R` is covered by `O((R / a + 1)³)` balls of
radius `a`, as the coordinate map at the centre is bi-Lipschitz.  So a separated set has few
points in a small ball, and there are finite nets.

## Main results

* `ContactOpenBook.Ambient.Bounds.exists_cover`: the covering.
* `ContactOpenBook.Ambient.Bounds.card_le_of_separated`: the count of separated points.
* `ContactOpenBook.exists_net`: finite separated nets of compact sets.
-/

open Set Metric Finset

noncomputable section

namespace ContactOpenBook

namespace Ambient.Bounds

variable {N : ℕ} {A : Ambient N} {C δ : ℝ} (hB : A.Bounds C δ)
include hB

/-- A small ball of radius `R` of the manifold is covered by `(48 C⁴ R / a + 3)³` balls of
radius `a` about its points. -/
theorem exists_cover {p : EuclideanSpace ℝ (Fin N)} (hp : p ∈ A.carrier) {R a : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hRδ : R ≤ δ / 2) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin N)), (∀ z ∈ s, z ∈ A.carrier ∧ ‖z - p‖ ≤ R) ∧
      (#(s) : ℝ) ≤ (48 * C ^ 4 * R / a + 3) ^ 3 ∧
      ∀ y ∈ A.carrier, ‖y - p‖ ≤ R → ∃ z ∈ s, ‖y - z‖ ≤ a := by
  classical
  have hC : 0 < C := lt_of_lt_of_le one_pos hB.one_le
  set b := a / (12 * C) with hbdef
  have hb : 0 < b := by positivity
  let f : EuclideanSpace ℝ (Fin N) → ℤ × ℤ × ℤ := fun y =>
    (⌊A.tau p (y - p) / b⌋, ⌊(A.zeta p (y - p)).re / b⌋, ⌊(A.zeta p (y - p)).im / b⌋)
  set n : ℕ := ⌈2 * C ^ 3 * R / b⌉₊ with hn
  set Y := {y | y ∈ A.carrier ∧ ‖y - p‖ ≤ R} with hY
  let cells : Finset (ℤ × ℤ × ℤ) :=
    {c ∈ Finset.Icc (-(n : ℤ)) n ×ˢ (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n) |
      ∃ y ∈ Y, f y = c}
  have hin : ∀ x : ℝ, |x| ≤ 2 * C ^ 3 * R → ⌊x / b⌋ ∈ Finset.Icc (-(n : ℤ)) n := fun x hx => by
    have h1 : |x / b| ≤ (n : ℝ) := by
      rw [abs_div, abs_of_pos hb]
      exact (div_le_div_of_nonneg_right hx hb.le).trans (Nat.le_ceil _)
    rw [Finset.mem_Icc, Int.le_floor]
    constructor
    · push_cast; linarith [(abs_le.1 h1).1]
    · have h2 : (⌊x / b⌋ : ℝ) ≤ (n : ℝ) := (Int.floor_le _).trans (abs_le.1 h1).2
      exact_mod_cast h2
  have hmem : ∀ y ∈ Y, f y ∈ cells := fun y hy => by
    have hτ : |A.tau p (y - p)| ≤ 2 * C ^ 3 * R := by
      rw [← Real.norm_eq_abs]
      refine ((A.tau p).le_opNorm _).trans (mul_le_mul ((hB.norm_tau_le hp).trans ?_) hy.2
        (norm_nonneg _) (by positivity))
      nlinarith [pow_le_pow_right₀ hB.one_le (show 2 ≤ 3 by norm_num), pow_pos hC 3]
    have hζ : ‖A.zeta p (y - p)‖ ≤ 2 * C ^ 3 * R :=
      ((A.zeta p).le_opNorm _).trans (mul_le_mul (hB.norm_zeta_le hp) hy.2 (norm_nonneg _)
        (by positivity))
    simp only [cells, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hin _ hτ, hin _ ((Complex.abs_re_le_norm _).trans hζ),
      hin _ ((Complex.abs_im_le_norm _).trans hζ)⟩, y, hy, rfl⟩
  have hc : ∀ c ∈ cells, ∃ y ∈ Y, f y = c := fun c hc => (Finset.mem_filter.1 hc).2
  let rep : ℤ × ℤ × ℤ → EuclideanSpace ℝ (Fin N) := fun c =>
    if h : c ∈ cells then (hc c h).choose else p
  have hrep : ∀ c ∈ cells, rep c ∈ Y ∧ f (rep c) = c := fun c h => by
    simp only [rep, dif_pos h]
    exact (hc c h).choose_spec
  refine ⟨cells.image rep, fun z hz => ?_, ?_, fun y hy hyR => ?_⟩
  · obtain ⟨c, h, rfl⟩ := Finset.mem_image.1 hz
    exact (hrep c h).1
  · have h1 : #(cells.image rep) ≤ (2 * n + 1) ^ 3 := by
      refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (le_of_eq ?_))
      simp only [Finset.card_product, Int.card_Icc,
        show ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 by omega]
      ring
    have h2 : (n : ℝ) ≤ 2 * C ^ 3 * R / b + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h3 : 2 * C ^ 3 * R / b = 24 * C ^ 4 * R / a := by
      rw [hbdef]; field_simp; ring
    refine (Nat.cast_le.2 h1).trans ?_
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    rw [h3] at h2
    have : 48 * C ^ 4 * R / a = 2 * (24 * C ^ 4 * R / a) := by ring
    linarith
  · refine ⟨rep (f y), Finset.mem_image_of_mem _ (hmem y ⟨hy, hyR⟩), ?_⟩
    obtain ⟨⟨hz, hzR⟩, he⟩ := hrep _ (hmem y ⟨hy, hyR⟩)
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3⟩ := he
    have key : ∀ u v : ℝ, ⌊u / b⌋ = ⌊v / b⌋ → |v - u| ≤ b := fun u v h => by
      have := Int.abs_sub_lt_one_of_floor_eq_floor h.symm
      rw [← sub_div, abs_div, abs_of_pos hb, div_lt_one hb] at this
      exact this.le
    refine (hB.norm_sub_le_coord hp hy hz (hyR.trans hRδ) (hzR.trans hRδ)).trans ?_
    have hd : y - rep (f y) = (y - p) - (rep (f y) - p) := by abel
    have h1 : |A.tau p (y - rep (f y))| ≤ 2 * b := by
      rw [hd, map_sub]; exact (key _ _ e1).trans (by linarith)
    have h2 : ‖A.zeta p (y - rep (f y))‖ ≤ 2 * b := by
      rw [hd, map_sub]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, two_mul]
      exact add_le_add (key _ _ e2) (key _ _ e3)
    refine (mul_le_mul_of_nonneg_left (max_le h1 h2) (by positivity)).trans (le_of_eq ?_)
    rw [hbdef]; field_simp; norm_num

/-- Points of the manifold that are `r`-separated and lie in a ball of radius `R` are at most
`(144 C⁴ R / r + 3)³`. -/
theorem card_le_of_separated {p : EuclideanSpace ℝ (Fin N)} (hp : p ∈ A.carrier) {R r : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hRδ : R ≤ δ / 2) {s : Finset (EuclideanSpace ℝ (Fin N))}
    (hs : ∀ z ∈ s, z ∈ A.carrier ∧ ‖z - p‖ ≤ R)
    (hsep : ∀ z ∈ s, ∀ z' ∈ s, z ≠ z' → r ≤ ‖z - z'‖) :
    (#(s) : ℝ) ≤ (144 * C ^ 4 * R / r + 3) ^ 3 := by
  classical
  obtain ⟨t, -, ht, hcov⟩ := hB.exists_cover hp (a := r / 3) (by positivity) hR hRδ
  have h : ∀ z ∈ s, ∃ u ∈ t, ‖z - u‖ ≤ r / 3 := fun z hz => hcov z (hs z hz).1 (hs z hz).2
  choose! u hu using h
  have hinj : Set.InjOn u s := fun z hz z' hz' he => by
    by_contra hne
    have h1 := (hu z hz).2
    have h2 := (hu z' hz').2
    rw [← he] at h2
    have h3 : ‖z - z'‖ ≤ ‖z - u z‖ + ‖z' - u z‖ := by
      rw [← norm_neg (z' - u z), neg_sub]
      exact norm_sub_le_norm_sub_add_norm_sub z (u z) z'
    linarith [hsep z hz z' hz' hne]
  refine (Nat.cast_le.2 (Finset.card_le_card_of_injOn u (fun z hz => (hu z hz).1) hinj)).trans
    (ht.trans (le_of_eq ?_))
  ring

end Ambient.Bounds

/-- A compact set has a finite `r`-separated `r`-net. -/
theorem exists_net {X : Type*} [NormedAddCommGroup X] {K : Set X} (hK : IsCompact K) {r : ℝ}
    (hr : 0 < r) :
    ∃ s : Finset X, (↑s ⊆ K) ∧ (∀ z ∈ s, ∀ z' ∈ s, z ≠ z' → r ≤ ‖z - z'‖) ∧
      ∀ y ∈ K, ∃ z ∈ s, ‖y - z‖ < r := by
  classical
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact hK (half_pos hr)
  let P : ℕ → Prop := fun n => ∃ s : Finset X, #(s) = n ∧ (↑s ⊆ K) ∧
    ∀ z ∈ s, ∀ z' ∈ s, z ≠ z' → r ≤ ‖z - z'‖
  have hbd : ∀ n, P n → n ≤ #(htf.toFinset) := by
    rintro n ⟨s, rfl, hs, hsep⟩
    have h : ∀ z ∈ s, ∃ u ∈ t, ‖z - u‖ < r / 2 := fun z hz => by
      obtain ⟨u, hu, hzu⟩ := Set.mem_iUnion₂.1 (hcov (hs hz))
      exact ⟨u, hu, by rwa [Metric.mem_ball, dist_eq_norm] at hzu⟩
    choose! u hu using h
    refine Finset.card_le_card_of_injOn u (fun z hz => htf.mem_toFinset.2 (hu z hz).1)
      fun z hz z' hz' he => ?_
    by_contra hne
    have h1 := (hu z hz).2
    have h2 := (hu z' hz').2
    rw [← he, norm_sub_rev] at h2
    linarith [hsep z hz z' hz' hne, norm_sub_le_norm_sub_add_norm_sub z (u z) z']
  obtain ⟨s, hcard, hs, hsep⟩ :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le #(htf.toFinset)) ⟨∅, by simp⟩
  refine ⟨s, hs, hsep, fun y hy => ?_⟩
  by_contra! h
  have hy' : y ∉ s := fun hys => (lt_of_le_of_lt (h y hys) (by simpa using hr)).false
  have hP : P (#(s) + 1) := ⟨insert y s, Finset.card_insert_of_notMem hy', by
    rw [Finset.coe_insert]; exact Set.insert_subset hy hs, fun z hz z' hz' hne => by
      rcases Finset.mem_insert.1 hz with e | hz <;>
        rcases Finset.mem_insert.1 hz' with e' | hz'
      · exact (hne (e.trans e'.symm)).elim
      · rw [e]; exact h z' hz'
      · rw [e', norm_sub_rev]; exact h z hz
      · exact hsep z hz z' hz' hne⟩
  have := Nat.le_findGreatest (hbd _ hP) hP
  omega

end ContactOpenBook
