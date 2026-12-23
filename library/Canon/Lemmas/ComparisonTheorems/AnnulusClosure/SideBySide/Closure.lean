/-
The product of the closures of two tangles in the annulus.
-/
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.SideBySide.Spread
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.SideBySide.Tangle
import Canon.Lemmas.Homfly.Annulus.StackIsotopy

/-!
# The closure of two tangles side by side

## Main results

* `ComparisonTheorems.AnnulusClosure.IsClosure.exists_stack`: the closures of two tangles, one around the
  other, form a closure of the two tangles side by side.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly
open Homfly.Annulus (region axisDist radialMap mem_thickening_region_axisDist)
open scoped ContDiff

/-- The maps that are affine in the distance from the axis. -/
theorem image_pushPoints_radialMap (a b : ℝ) (L : ClosedLink region) :
    pushPoints (radialMap a b id) '' L.1.points =
      pushPoints (spread fun r => a * r + b) '' L.1.points := by
  refine image_congr fun q hq => pushPoints_congr (isOpen_thickening _) (fun p hp => ?_)
    (IsEmbeddingFamily.fst_mem_thickening L.2 hq)
  have h : axisDist p ≠ 0 := by linarith [(mem_thickening_region_axisDist.1 hp).1]
  ext i
  fin_cases i <;> simp [spread, radialMap, add_div, h]

/-- The distance from the axis, while the closure of a tangle with `k` strands moves from a half of
the annulus to the place of the tangle moved by `h` among `N` strands. -/
def radius (k N : ℕ) (c : ℝ) (h : ℝ → ℝ) (u r : ℝ) : ℝ :=
  (1 - u) * (1 / 2 * r + c) + u * (2 - h ((k + 1) * (2 - r)) / (N + 1))

/-- The distance from the axis is smooth in the time and the first distance. -/
theorem contDiff_radius (k N : ℕ) (c : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => radius k N c h q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => h ((k + 1) * (2 - q.2)) :=
    hh.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((k : ℝ) + 1) * (2 - q.2))
  unfold radius
  fun_prop

/-- At every time the new distance from the axis increases with the old one. -/
theorem deriv_radius_pos (k N : ℕ) (c : ℝ) {h : ℝ → ℝ} (hh : ∀ t, 0 < deriv h t) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (r : ℝ) : 0 < deriv (radius k N c h u) r := by
  have h0 : HasDerivAt (fun r : ℝ => ((k : ℝ) + 1) * (2 - r)) (-(k + 1)) r := by
    simpa using ((hasDerivAt_id' r).const_sub 2).const_mul ((k : ℝ) + 1)
  have h1 := (differentiableAt_of_deriv_ne_zero (hh ((k + 1) * (2 - r))).ne').hasDerivAt.comp r h0
  have h2 : HasDerivAt (radius k N c h u) _ r :=
    ((((hasDerivAt_id' r).const_mul (1 / 2)).add_const c).const_mul (1 - u)).add
      (((h1.div_const ((N : ℝ) + 1)).const_sub 2).const_mul u)
  rw [h2.deriv]
  have h3 : 0 < -(deriv h ((k + 1) * (2 - r)) * -((k : ℝ) + 1) / (N + 1)) := by
    have := hh ((k + 1) * (2 - r))
    rw [mul_neg, neg_div, neg_neg]
    positivity
  rcases hu.1.eq_or_lt with rfl | h4
  · norm_num
  · exact add_pos_of_nonneg_of_pos (by linarith [hu.2]) (mul_pos h4 h3)

/-- Moved radially, a wrapped tangle is the tangle moved by the slide and wrapped. -/
theorem pushPoints_spread_wrap (k N : ℕ) (c : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q.1 0 ∈ Ioo 0 ((k : ℝ) + 1)) :
    pushPoints (spread (radius k N c h 1)) (pushPoints (wrap k) q) =
      pushPoints (wrap N) (pushPoints (slide h) q) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hm : wrap k q.1 ∈ thickening region := by
    have h0 : 0 < q.1 0 / ((k : ℝ) + 1) := div_pos hq.1 hk
    have h1 : q.1 0 / ((k : ℝ) + 1) < 1 := (div_lt_one hk).2 hq.2
    rw [Annulus.mem_thickening_region, norm_shadow_wrap k hq.2]
    constructor <;> linarith
  have hd : DifferentiableAt ℝ (spread (radius k N c h 1)) (wrap k q.1) :=
    (((contDiffOn_spread (contDiff_radius k N c hh)).comp
      ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id).contDiffOn (s := thickening region)
        fun p hp => ⟨mem_univ _, hp⟩).contDiffAt
          ((isOpen_thickening _).mem_nhds hm)).differentiableAt (by simp)
  have ho : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p 0 < k + 1} :=
    isOpen_lt (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
      continuous_const
  rw [← pushPoints_comp hd ((contDiff_wrap k).differentiable (by simp) _),
    ← pushPoints_comp ((contDiff_wrap N).differentiable (by simp) _)
      ((contDiff_slide hh).differentiable (by simp) _)]
  refine pushPoints_congr ho (fun p hp => ?_) hq.2
  have h1 : p 0 / ((k : ℝ) + 1) < 1 := (div_lt_one hk).2 hp
  have hr : axisDist (wrap k p) = 2 - p 0 / (k + 1) := by
    rw [← norm_shadow_wrap k hp, Annulus.norm_shadow, axisDist, sq, sq]
  have h2 : 2 - p 0 / ((k : ℝ) + 1) ≠ 0 := by linarith
  have h3 : ((k : ℝ) + 1) * (2 - (2 - p 0 / (k + 1))) = p 0 := by
    field_simp
    ring
  have h4 : radius k N c h 1 (axisDist (wrap k p)) = 2 - h (p 0) / (N + 1) := by
    rw [hr, radius, h3]
    ring
  show spread _ (wrap k p) = wrap N (slide h p)
  rw [spread, h4, hr]
  ext i
  fin_cases i
  exacts [(mul_assoc _ _ _).symm.trans (congrArg (· * _) (div_mul_cancel₀ _ h2)),
    (mul_assoc _ _ _).symm.trans (congrArg (· * _) (div_mul_cancel₀ _ h2)), rfl]

/-- The same for closures. -/
theorem image_spread_closure {k : ℕ} (N : ℕ) (c : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (T : NTangle k) : pushPoints (spread (radius k N c h 1)) '' (pushPoints (wrap k) ''
        (T.1.points ∪ {q ∈ straightStrands k | q.1 1 ∈ Icc (-1) 0})) =
      pushPoints (wrap N) '' (pushPoints (slide h) '' T.1.points ∪
        {q ∈ pushPoints (slide h) '' straightStrands k | q.1 1 ∈ Icc (-1) 0}) := by
  have e : {q ∈ pushPoints (slide h) '' straightStrands k | q.1 1 ∈ Icc (-1) 0} =
      pushPoints (slide h) '' {q ∈ straightStrands k | q.1 1 ∈ Icc (-1) 0} := by
    ext q
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, h1⟩
      exact ⟨q, ⟨hq, h1⟩, rfl⟩
    · rintro ⟨q, ⟨hq, h1⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, h1⟩
  rw [e, ← image_union, image_image, image_image]
  refine image_congr fun q hq => pushPoints_spread_wrap k N c hh ?_
  rcases hq with hq | ⟨hq, -⟩
  · exact mem_Ioo_of_mem_points hq
  · obtain ⟨j, s, -, a, e, b, -, -, rfl⟩ := mem_iUnion.1 hq
    have : ((j : ℕ) : ℝ) < k := by exact_mod_cast j.2
    exact ⟨show (0 : ℝ) < (j : ℝ) + 1 by positivity, show (j : ℝ) + 1 < k + 1 by linarith⟩

/-- Slides take straight strands to straight strands. -/
theorem image_slide_line {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (a : ℝ) :
    pushPoints (slide h) '' framedPointsOn (fun s => !₂[a, -s, 0]) (fun _ => vertical) univ =
      framedPointsOn (fun s => !₂[h a, -s, 0]) (fun _ => vertical) univ := by
  have hc : ContDiff ℝ ∞ fun s : ℝ => (!₂[a, -s, 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [contDiff_const, contDiff_neg, contDiff_const]
  rw [← framedPointsOn_slide hh hc]
  congr 1
  funext s
  rw [fderiv_slide hh]
  ext i
  fin_cases i <;> simp [vertical]

namespace IsParting

variable {m n : ℕ} {h₁ h₂ : ℝ → ℝ} (hh : IsParting m h₁ h₂)
include hh

/-- The closures of two tangles move from the two halves of the annulus to their places beside one
another. -/
theorem isEmbeddingPath : IsEmbeddingPath region region fun i u =>
    spread ((![radius m (m + n) 1 h₁, radius n (m + n) (1 / 2) h₂] : Fin 2 → ℝ → ℝ → ℝ) i u) := by
  -- the distance that parts the closures at the time `u`
  let s : ℝ → ℝ := fun u => (1 - u) * (3 / 2) + u * (2 - (m + 1 / 2) / ((m + n : ℕ) + 1))
  have key : ∀ {u a b a' b' : ℝ}, u ∈ Icc (0 : ℝ) 1 → a < a' → b < b' →
      (1 - u) * a + u * b < (1 - u) * a' + u * b' := fun {u a b a' b'} hu ha hb => by
    rcases hu.1.eq_or_lt with rfl | h
    · linarith
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le (by linarith [hu.2]))
        (mul_lt_mul_of_pos_left hb h)
  have hN : (0 : ℝ) < (m + n : ℕ) + 1 := by positivity
  have ht : ∀ (k : ℕ), ∀ r ∈ Ioo (1 : ℝ) 2, ((k : ℝ) + 1) * (2 - r) ∈ Ioo 0 ((k : ℝ) + 1) :=
    fun k r hr => ⟨mul_pos (by positivity) (by linarith [hr.2]),
      mul_lt_of_lt_one_right (by positivity) (by linarith [hr.1])⟩
  have m₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (1 : ℝ) 2,
      radius m (m + n) 1 h₁ u r ∈ Ioo (s u) 2 := fun u hu r hr => by
    have h := hh.mem₁ (ht m r hr)
    have a1 := div_lt_div_of_pos_right h.2 hN
    have a2 := div_pos h.1 hN
    have a3 := key (a := 1 / 2 * r + 1) (a' := 2)
      (b := 2 - h₁ ((m + 1) * (2 - r)) / ((m + n : ℕ) + 1)) (b' := 2) hu (by linarith [hr.2])
      (by linarith)
    exact ⟨key hu (by linarith [hr.1]) (by linarith), a3.trans_eq (by ring)⟩
  have m₂ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (1 : ℝ) 2,
      radius n (m + n) (1 / 2) h₂ u r ∈ Ioo 1 (s u) := fun u hu r hr => by
    have h := hh.mem₂ (ht n r hr)
    have a1 := div_lt_div_of_pos_right h.1 hN
    have a2 := div_lt_div_of_pos_right h.2 hN
    rw [← Nat.cast_add, div_self hN.ne'] at a2
    have a3 := key (a := 1) (a' := 1 / 2 * r + 1 / 2) (b := 1)
      (b' := 2 - h₂ ((n + 1) * (2 - r)) / ((m + n : ℕ) + 1)) hu (by linarith [hr.1]) (by linarith)
    exact ⟨lt_of_eq_of_lt (by ring) a3, key hu (by linarith [hr.2]) (by linarith)⟩
  have hs : ∀ u ∈ Icc (0 : ℝ) 1, s u ∈ Icc (1 : ℝ) 2 := fun u hu => by
    have hr : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := by norm_num
    exact ⟨((m₂ u hu _ hr).1.trans (m₂ u hu _ hr).2).le,
      ((m₁ u hu _ hr).1.trans (m₁ u hu _ hr).2).le⟩
  refine isEmbeddingPath_spread (fun i => ?_) (fun i u hu r => ?_) (fun i u hu r hr => ?_)
    fun i j hij u hu r hr r' hr' => ?_
  · fin_cases i
    exacts [contDiff_radius _ _ _ hh.contDiff₁, contDiff_radius _ _ _ hh.contDiff₂]
  · fin_cases i
    exacts [deriv_radius_pos _ _ _ hh.deriv₁ hu r, deriv_radius_pos _ _ _ hh.deriv₂ hu r]
  · fin_cases i
    exacts [⟨(hs u hu).1.trans_lt (m₁ u hu r hr).1, (m₁ u hu r hr).2⟩,
      ⟨(m₂ u hu r hr).1, (m₂ u hu r hr).2.trans_le (hs u hu).2⟩]
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, ((m₂ u hu r' hr').2.trans (m₁ u hu r hr).1).ne',
      ((m₂ u hu r hr).2.trans (m₁ u hu r' hr').1).ne, absurd rfl hij]

/-- The straight strands of two tangles side by side. -/
theorem image_straightStrands : pushPoints (slide h₁) '' straightStrands m ∪
    pushPoints (slide h₂) '' straightStrands n = straightStrands (m + n) := by
  simp only [straightStrands, image_iUnion, image_slide_line hh.contDiff₁,
    image_slide_line hh.contDiff₂]
  have e₁ : ∀ j : Fin m, h₁ ((j : ℝ) + 1) = ((Fin.castAdd n j : Fin (m + n)) : ℝ) + 1 := fun j =>
    hh.eq₁ _ (by exact_mod_cast j.2)
  have e₂ : ∀ j : Fin n, h₂ ((j : ℝ) + 1) = ((Fin.natAdd m j : Fin (m + n)) : ℝ) + 1 := fun j => by
    rw [hh.eq₂ _ (by simp), Fin.val_natAdd, Nat.cast_add, add_assoc]
  simp only [e₁, e₂]
  refine Subset.antisymm (union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_))
    (iUnion_subset fun j => ?_)
  · exact subset_iUnion_of_subset (Fin.castAdd n j) Subset.rfl
  · exact subset_iUnion_of_subset (Fin.natAdd m j) Subset.rfl
  · induction j using Fin.addCases with
    | left j => exact fun q hq => .inl (mem_iUnion.2 ⟨j, hq⟩)
    | right j => exact fun q hq => .inr (mem_iUnion.2 ⟨j, hq⟩)

end IsParting

/-- **The closure of two tangles side by side** is isotopic to the one closure around the other. -/
theorem IsClosure.exists_stack {m n : ℕ} {T₁ : NTangle m} {T₂ : NTangle n}
    {L₁ L₂ : ClosedLink region}
    (hL₁ : IsClosure T₁ L₁) (hL₂ : IsClosure T₂ L₂) :
    ∃ (T : NTangle (m + n)) (L : ClosedLink region), IsClosure T L ∧
      Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)) (Annulus.stack L₁ L₂) =
        Quot.mk _ L := by
  obtain ⟨S₁, -, ⟨ε₁, hε₁, s₁⟩, p₁⟩ := hL₁
  obtain ⟨S₂, -, ⟨ε₂, hε₂, s₂⟩, p₂⟩ := hL₂
  obtain ⟨h₁, h₂, hh⟩ := exists_isParting m
  obtain ⟨T, hT⟩ := hh.exists_tangle S₁ S₂
  have hE := hh.isEmbeddingPath (n := n)
  have hE1 := hE.isEmbeddingFamily 1 ⟨zero_le_one, le_rfl⟩
  have hL := hE1.points_pushUnion fun i => (![L₁, L₂] i).2
  have hU : ∀ A : Fin 2 → Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3)), ⋃ i, A i = A 0 ∪ A 1 := fun A => by
    ext q
    simp [Fin.exists_fin_two]
  refine ⟨T, hE1.push ![L₁, L₂], ⟨T, rfl, ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq hq1 => ?_⟩, ?_⟩,
    hE.mk_eq ![L₁, L₂] _ _ ?_ hL⟩
  · rw [hT] at hq
    rw [← hh.image_straightStrands]
    obtain ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ := hq
    · exact .inl ⟨q, s₁ q hq (union_subset_union (Icc_subset_Icc_right (min_le_left ε₁ ε₂))
        (Icc_subset_Icc_left (by linarith [min_le_left ε₁ ε₂])) hq1), rfl⟩
    · exact .inr ⟨q, s₂ q hq (union_subset_union (Icc_subset_Icc_right (min_le_right ε₁ ε₂))
        (Icc_subset_Icc_left (by linarith [min_le_right ε₁ ε₂])) hq1), rfl⟩
  · refine (hL.trans (hU _)).trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [p₁, p₂, image_spread_closure _ _ hh.contDiff₁, image_spread_closure _ _ hh.contDiff₂,
      ← image_union, hT, ← hh.image_straightStrands]
    congr 1
    ext q
    simp only [mem_union, mem_ofPred_eq]
    tauto
  · rw [Annulus.points_stack, image_pushPoints_radialMap, image_pushPoints_radialMap, hU]
    have e : ∀ (k : ℕ) (c : ℝ) (h : ℝ → ℝ), radius k (m + n) c h 0 = fun r => 1 / 2 * r + c :=
      fun k c h => funext fun r => by simp [radius]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e]

end ComparisonTheorems.AnnulusClosure
