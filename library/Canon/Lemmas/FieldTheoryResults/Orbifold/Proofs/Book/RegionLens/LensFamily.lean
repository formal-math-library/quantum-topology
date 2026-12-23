/-
The lenses of several regions of a row.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Profile
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.SeamShift
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Height
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensChart

/-!
# The lenses of a layout of regions

Regions with spare slots between them have lenses at the seam that meet only in points of their
surfaces.  With the height of one lens over the page and a cut off in time, the pushed book and
the lenses cover the book, and the pushed book meets a lens only in its surface.

## Main definitions

* `FieldTheoryResults.Orbifold.IsRegionLayout`: regions with spare slots between them.
* `FieldTheoryResults.Orbifold.IsLensFamily`: their lenses in a book.

## Main results

* `FieldTheoryResults.Orbifold.exists_isLensFamily`: the lenses exist for all small depths.
* `FieldTheoryResults.Orbifold.IsLensFamily.eq_of_apply_eq`: different lenses meet on their surfaces only.
* `FieldTheoryResults.Orbifold.IsLensFamily.range_union`: the pushed book and the lenses cover the book.
* `FieldTheoryResults.Orbifold.IsLensFamily.mem_range_lensMap_iff`: they meet in the surfaces.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookSchedule bookLayering bookFlips bookWord rowTable slots monodromy_bookWord)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart toSpace straightPoint straightDomain)
open Canon.HandlebodyProfile (edge)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {ι : Type}

/-- **A layout of regions** in a row of `n` slots: regions of `g j` slots from the slot `a j`
with spare slots between them and at both ends, the slots of a region and the two beside it in
different components. -/
structure IsRegionLayout (w : List (Fin (n - 1) × Bool)) (g a : ι → ℕ) : Prop where
  /-- A region starts after a spare slot. -/
  one_le : ∀ j, 1 ≤ a j
  /-- A region ends before a spare slot. -/
  lt : ∀ j, a j + g j < n
  /-- A spare slot is between two regions. -/
  apart : Pairwise fun i j => a i + g i < a j ∨ a j + g j < a i
  /-- The slots of a region and the two beside it are in different components. -/
  sep : ∀ j, ∀ k k' : Fin n, a j ≤ (k : ℕ) + 1 → (k : ℕ) ≤ a j + g j → a j ≤ (k' : ℕ) + 1 →
    (k' : ℕ) ≤ a j + g j → (Braid.strandPerm w).SameCycle k k' → k = k'

/-- The monodromy takes a last triangle to its first one. -/
theorem bookMonodromy_tri_end (w : List (Fin (n - 1) × Bool)) (i : Fin (4 * (n + 1)))
    (q : stdSimplex ℝ (Fin 3)) :
    pageMonodromy w ((bookSchedule w).isotopy (1, (bookSchedule w).tri (bookFlips w).length
      ((bookLayering w).closing.symm i) q)) = (bookSchedule w).tri 0 i q := by
  have h := (bookLayering w).tri_closing ((bookLayering w).closing.symm i) q
  rw [show (bookLayering w).closing ((bookLayering w).closing.symm i) = i from
    (bookLayering w).closing.apply_symm_apply i] at h
  exact h

/-- A region of a layout is inside the row. -/
theorem IsRegionLayout.le {w : List (Fin (n - 1) × Bool)} {g a : ι → ℕ}
    (h : IsRegionLayout w g a) (j : ι) : a j + g j ≤ n :=
  (h.lt j).le

/-- Two regions of a layout share no triangle. -/
theorem IsRegionLayout.regionTri_ne {w : List (Fin (n - 1) × Bool)} {g a : ι → ℕ}
    (h : IsRegionLayout w g a) {i j : ι} (hij : i ≠ j) (x : RegionIndex (g i))
    (x' : RegionIndex (g j)) : regionTri (h.le i) x ≠ regionTri (h.le j) x' := by
  intro e
  have := h.apart hij
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> rcases x' with ⟨k', b'⟩ | ⟨k', b'⟩ <;>
    simp [regionTri, Fin.ext_iff] at e <;> omega

variable {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {g a : ι → ℕ} {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ι → ℝ × ℝ × ℝ → ℂ}

/-- **The lenses of a layout**: over every region the chart of a lens of depth `κ`, thinner than
the margin `b` of the seam, and the height `ρ` of all of them over the page. -/
structure IsLensFamily (P : Presentation φ w t d V.orientation γ) (hL : IsRegionLayout w g a)
    (δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)) (K : ι → ℝ × ℝ × ℝ → ℂ)
    (b κ : ℝ) (ρ : C(page n, ℝ)) (Φ : ∀ j, C(closedRounded (g j), V.carrier)) : Prop where
  /-- The decompositions. -/
  isPattern : ∀ j, IsRegionPattern (g j) (δ j)
  /-- The charts of the regions. -/
  isChart : ∀ j, IsRegionChart (hL.le j) (δ j) (K j)
  /-- The depth is positive. -/
  depth_pos : 0 < κ
  /-- The lenses are in the margin. -/
  depth_lt : κ * Real.sqrt edge < b
  /-- The margin is short. -/
  margin_le : b ≤ 1 / 4
  /-- The margin is before the first window. -/
  margin_span : (bookFlips w).length * b ≤ 1 / 2
  /-- The time stands still after the seam. -/
  time_start : ∀ s ≤ b, (bookSchedule w).time s = 0
  /-- The time stands still before the seam. -/
  time_end : ∀ s, 1 - b ≤ s → (bookSchedule w).time s = (bookWord w).length
  /-- Over a region the height is the root of the profile. -/
  height_region : ∀ j x q, ρ ((bookSchedule w).tri 0 (regionTri (hL.le j) x) q) =
    κ * Real.sqrt (planeProfile (g j) (δ j x q))
  /-- Off the regions the height is zero. -/
  height_other : ∀ i q, (∀ j, i ∉ range (regionTri (hL.le j))) →
    ρ ((bookSchedule w).tri 0 i q) = 0
  /-- A chart is injective. -/
  injective : ∀ j, Injective (Φ j)
  /-- Inside, a chart is in straight coordinates the chart of the region and the depth. -/
  apply_inside : ∀ j (y : closedRounded (g j)), y.1 ∈ openRounded (g j) →
    Φ j y = bookChart P.quot (bookWord w) (bookSchedule w).time
      (toSpace (K j y.1) (-(κ * y.1.2.2)))
  /-- On the surface below, a chart is the first triangle. -/
  apply_below : ∀ j (x : RegionIndex (g j)) q (z : ℝ) (hz : z ^ 2 = planeProfile (g j) (δ j x q)),
    z ≤ 0 → Φ j ⟨((δ j x q).1, (δ j x q).2, z), hz.le⟩ =
      P.bookMap ((bookSchedule w).tri 0 (regionTri (hL.le j) x) q,
        projIcc 0 1 zero_le_one (-(κ * z)))
  /-- On the surface above, a chart is the last triangle. -/
  apply_above : ∀ j (x : RegionIndex (g j)) q (z : ℝ) (hz : z ^ 2 = planeProfile (g j) (δ j x q)),
    0 ≤ z → Φ j ⟨((δ j x q).1, (δ j x q).2, z), hz.le⟩ =
      P.bookMap ((bookSchedule w).tri (bookFlips w).length
        ((bookLayering w).closing.symm (regionTri (hL.le j) x)) q,
        projIcc 0 1 zero_le_one (1 - κ * z))

/-- **Lenses exist**: with one cut off in time for all small depths. -/
theorem exists_isLensFamily (P : Presentation φ w t d V.orientation γ) [Fintype ι]
    (hL : IsRegionLayout w g a) (hδ : ∀ j, IsRegionPattern (g j) (δ j))
    (hK : ∀ j, IsRegionChart (hL.le j) (δ j) (K j)) :
    ∃ (b c h κ₀ : ℝ) (χ : ℝ → ℝ), 0 < κ₀ ∧ 0 < c ∧ c ≤ b ∧
      (bookFlips w).length * c + DefectTQFT.MoveBall.rate ≤ 1 / 2 ∧ ContDiff ℝ ∞ χ ∧
      (∀ s, s ≤ c / 2 → χ s = 1) ∧ (∀ s, c ≤ s → χ s = 0) ∧
      ∀ κ ∈ Ioc 0 κ₀, ∃ (ρ : C(page n, ℝ)) (Φ : ∀ j, C(closedRounded (g j), V.carrier)),
        IsLensFamily P hL δ K b κ ρ Φ ∧ IsLensProfile ρ χ h ∧ κ * Real.sqrt edge < h := by
  classical
  obtain ⟨-, -, ε, hε, hε₀, hε₁⟩ := Cell.time_ends (bookSchedule w)
  set F : ℝ := ((bookFlips w).length : ℝ) + 1
  have hF : 0 < F := by positivity
  set b := min (1 / 4) (min ε (1 / 2 / F))
  have hb : 0 < b := lt_min (by norm_num) (lt_min hε (by positivity))
  have hbε : b ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hbF : ((bookFlips w).length : ℝ) * b ≤ 1 / 2 := by
    have h1 : b * F ≤ 1 / 2 := (le_div_iff₀ hF).1 ((min_le_right _ _).trans (min_le_right _ _))
    simp only [F, mul_add, mul_one] at h1
    linarith [mul_comm b ((bookFlips w).length : ℝ)]
  set c := min b ((1 / 2 - DefectTQFT.MoveBall.rate) / F)
  have hc : 0 < c := lt_min hb (div_pos (by norm_num [DefectTQFT.MoveBall.rate]) hF)
  have hcF : ((bookFlips w).length : ℝ) * c + DefectTQFT.MoveBall.rate ≤ 1 / 2 := by
    have h1 : c * F ≤ 1 / 2 - DefectTQFT.MoveBall.rate := (le_div_iff₀ hF).1 (min_le_right _ _)
    simp only [F, mul_add, mul_one] at h1
    linarith [mul_comm c ((bookFlips w).length : ℝ)]
  obtain ⟨χ, h, hh, hhc, hχ, hone, hzero, hmono⟩ := exists_lensCutoff hc
  have hs : 0 < Real.sqrt edge + 1 := by positivity
  refine ⟨b, c, h, min h b / (Real.sqrt edge + 1), χ, div_pos (lt_min hh hb) hs, hc,
    min_le_left _ _, hcF, hχ, hone, hzero, fun κ hκ => ?_⟩
  have hκh : κ * (Real.sqrt edge + 1) ≤ min h b := (le_div_iff₀ hs).1 hκ.2
  have hκb : κ * Real.sqrt edge < b := by
    have := hκh.trans (min_le_right _ _)
    linarith [hκ.1]
  choose ρ₁ hρx hρn hρpos hρor using fun j => exists_regionHeight w (hδ j) (hK j)
  choose Φ hinj hin hsurf using fun j => exists_lensChart P (hδ j) (hK j) (hL.one_le j) (hL.lt j)
    (hL.sep j) (min_le_left (1 / 4 : ℝ) _) hbF (fun s hs => hε₀ s (hs.trans hbε))
    (fun s hs => hε₁ s (by linarith)) hκ.1 hκb
  let ρ : C(page n, ℝ) := ∑ j, κ • ρ₁ j
  have hsum : ∀ p, ρ p = ∑ j, κ * ρ₁ j p := fun p => by simp [ρ]
  have hx : ∀ j x q, ρ ((bookSchedule w).tri 0 (regionTri (hL.le j) x) q) =
      κ * Real.sqrt (planeProfile (g j) (δ j x q)) := fun j x q => by
    rw [hsum, Finset.sum_eq_single j (fun i _ hij => ?_) (by simp), hρx]
    rw [hρn i _ _ (fun ⟨x', e⟩ => hL.regionTri_ne hij x' x e), mul_zero]
  have hn : ∀ i q, (∀ j, i ∉ range (regionTri (hL.le j))) →
      ρ ((bookSchedule w).tri 0 i q) = 0 := fun i q hi => by
    rw [hsum, Finset.sum_eq_zero fun j _ => by rw [hρn j i q (hi j), mul_zero]]
  refine ⟨ρ, Φ, ⟨hδ, hK, hκ.1, hκb, min_le_left _ _, hbF,
    fun s hs => hε₀ s (hs.trans hbε), fun s hs => hε₁ s (by linarith), hx, hn, hinj, hin,
    fun j x q z hz hz' => (hsurf j x q z hz).1 hz',
    fun j x q z hz hz' => (hsurf j x q z hz).2 hz'⟩,
    ⟨map_continuous ρ, hχ.continuous, fun p => ?_, hone 0 (by positivity),
      fun s hs => hzero s ?_, hmono h ⟨hh.le, le_rfl⟩⟩, ?_⟩
  · obtain ⟨i, q, rfl⟩ := (bookSchedule w).exists_tri_eq (Nat.zero_le _) p
    by_cases hi : ∃ j, i ∈ range (regionTri (hL.le j))
    · obtain ⟨j, x, rfl⟩ := hi
      rw [hx]
      refine ⟨mul_nonneg hκ.1.le (Real.sqrt_nonneg _), ?_⟩
      have h₁ : Real.sqrt (planeProfile (g j) (δ j x q)) ≤ Real.sqrt edge :=
        Real.sqrt_le_sqrt (Canon.HandlebodyProfile.profile_le_edge _ _)
      have := mul_le_mul_of_nonneg_left h₁ hκ.1.le
      linarith [hκ.1, hκh.trans (min_le_left _ _)]
    · rw [hn i q fun j hj => hi ⟨j, hj⟩]
      exact ⟨le_rfl, hh.le⟩
  · have h₁ : c ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  · linarith [hκ.1, hκh.trans (min_le_left h b)]

namespace IsLensFamily

variable {P : Presentation φ w t d V.orientation γ} {hL : IsRegionLayout w g a} {b κ : ℝ}
  {ρ : C(page n, ℝ)} {Φ : ∀ j, C(closedRounded (g j), V.carrier)}
  (hΦ : IsLensFamily P hL δ K b κ ρ Φ)
include hΦ

/-- A chart keeps to the margin. -/
theorem depth_mul_abs_lt {j : ι} (y : closedRounded (g j)) : |κ * y.1.2.2| < b := by
  rw [abs_mul, abs_of_pos hΦ.depth_pos]
  refine (mul_le_mul_of_nonneg_left ?_ hΦ.depth_pos.le).trans_lt hΦ.depth_lt
  exact Real.abs_le_sqrt ((show y.1.2.2 ^ 2 ≤ _ from y.2).trans
    (Canon.HandlebodyProfile.profile_le_edge _ _))

/-- On every first triangle the height is positive or zero throughout. -/
theorem height_pos_or (i : Fin (4 * (n + 1))) :
    (∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) → 0 < ρ ((bookSchedule w).tri 0 i q)) ∨
      ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) → ρ ((bookSchedule w).tri 0 i q) = 0 := by
  by_cases hi : ∃ j, i ∈ range (regionTri (hL.le j))
  · obtain ⟨j, x, rfl⟩ := hi
    exact Or.inl fun q hq => by
      rw [hΦ.height_region]
      exact mul_pos hΦ.depth_pos (Real.sqrt_pos.2 ((hΦ.isPattern j).pos x q hq))
  · exact Or.inr fun q _ => hΦ.height_other i q fun j hj => hi ⟨j, hj⟩

/-- The straight point of a point inside a lens is inside its region, under the lens. -/
theorem exists_of_mem_openRounded {j : ι} {y : closedRounded (g j)}
    (hy : y.1 ∈ openRounded (g j)) : ∃ x q, regionPoint (hL.le j) x q = K j y.1 ∧
      y.1.2.2 ^ 2 < planeProfile (g j) (δ j x q) ∧
      rowPoint (regionTri (hL.le j) x) q ∈ regionInside (hL.le j) := by
  obtain ⟨x, q, e, hlt⟩ := (Set.ext_iff.1 (hΦ.isChart j).image_inside
    (K j y.1, y.1.2.2)).1 ⟨y.1, hy, rfl⟩
  exact ⟨x, q, e, hlt, ((hΦ.isChart j).profile_pos_iff x q).1 ((sq_nonneg _).trans_lt hlt)⟩

/-- A point inside a lens is a point of the book with an inner point of the page. -/
theorem exists_book_eq {j : ι} {y : closedRounded (g j)} (hy : y.1 ∈ openRounded (g j)) :
    ∃ p s, p ∈ innerPage n ∧ Φ j y = P.bookMap (p, s) ∧
      (p, s) ∈ {x : page n × Icc (0 : ℝ) 1 |
        (x.1 ∈ (⋃ j, ⋃ x, range ((bookSchedule w).tri 0 (regionTri (hL.le j) x))) ∧
            (x.2 : ℝ) ≤ ρ x.1) ∨
          (pageMonodromy w ((bookSchedule w).isotopy (1, x.1)) ∈
              (⋃ j, ⋃ x, range ((bookSchedule w).tri 0 (regionTri (hL.le j) x))) ∧
            1 - (x.2 : ℝ) ≤ ρ (pageMonodromy w ((bookSchedule w).isotopy (1, x.1))))} := by
  obtain ⟨x, q, e, hlt, hin⟩ := hΦ.exists_of_mem_openRounded hy
  have hp : (bookSchedule w).tri 0 (regionTri (hL.le j) x) q ∈ innerPage n :=
    tri_zero_mem_innerPage w hin.2
  have hA : (bookSchedule w).tri 0 (regionTri (hL.le j) x) q ∈
      ⋃ j, ⋃ x, range ((bookSchedule w).tri 0 (regionTri (hL.le j) x)) :=
    mem_iUnion₂.2 ⟨j, x, mem_range_self q⟩
  have hb := abs_lt.1 (hΦ.depth_mul_abs_lt y)
  have hb4 := hΦ.margin_le
  have hle : |κ * y.1.2.2| ≤ κ * Real.sqrt (planeProfile (g j) (δ j x q)) := by
    rw [abs_mul, abs_of_pos hΦ.depth_pos]
    exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt hlt.le) hΦ.depth_pos.le
  rcases le_total y.1.2.2 0 with hz | hz
  · have hs : -(κ * y.1.2.2) ∈ Icc (0 : ℝ) 1 :=
      ⟨neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hΦ.depth_pos.le hz), by linarith⟩
    refine ⟨_, ⟨_, hs⟩, hp, ?_, Or.inl ⟨hA, ?_⟩⟩
    · rw [hΦ.apply_inside j y hy, bookMap_seam_start P hΦ.margin_span hΦ.time_start hp
        (by show -(κ * y.1.2.2) ≤ b; linarith), ← e, regionPoint_eq_rowPoint]
    · rw [hΦ.height_region]
      exact (neg_le_abs _).trans hle
  · have hs : 1 - κ * y.1.2.2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith, sub_le_self _ (mul_nonneg hΦ.depth_pos.le hz)⟩
    have hμ := bookMonodromy_tri_end w (regionTri (hL.le j) x) q
    refine ⟨_, ⟨_, hs⟩, (bookMonodromy_mem_innerPage_iff w _).1 (by rwa [hμ]), ?_,
      Or.inr ⟨by rwa [hμ], ?_⟩⟩
    · rw [hΦ.apply_inside j y hy, bookMap_seam_end P hΦ.margin_span hΦ.time_end hp
        (by show 1 - b ≤ 1 - κ * y.1.2.2; linarith), ← e, regionPoint_eq_rowPoint]
      simp only [sub_sub_cancel_left]
    · rw [hμ, hΦ.height_region]
      show 1 - (1 - κ * y.1.2.2) ≤ _
      linarith [le_abs_self (κ * y.1.2.2)]

/-- A point of a lens over an inner point of the page is in straight coordinates over a point
of the region at a small time. -/
theorem exists_straight_eq {j : ι} (y : closedRounded (g j)) :
    (∃ x q s, rowPoint (regionTri (hL.le j) x) q ∈ straightDomain (slots n) ∧ s ∈ Ioo (-b) b ∧
      Φ j y = bookChart P.quot (bookWord w) (bookSchedule w).time
        (toSpace (rowPoint (regionTri (hL.le j) x) q) s)) ∨
      ∃ p s, p ∉ innerPage n ∧ Φ j y = P.bookMap (p, s) := by
  by_cases hy : y.1 ∈ openRounded (g j)
  · obtain ⟨x, q, e, -, hin⟩ := hΦ.exists_of_mem_openRounded hy
    refine Or.inl ⟨x, q, -(κ * y.1.2.2), hin.2, ?_, ?_⟩
    · have := abs_lt.1 (hΦ.depth_mul_abs_lt y)
      exact ⟨by linarith, by linarith⟩
    · rw [hΦ.apply_inside j y hy, ← e, regionPoint_eq_rowPoint]
  · obtain ⟨⟨u₁, u₂, z⟩, hyc⟩ := y
    obtain ⟨x, q, e⟩ := (hΦ.isPattern j).exists_eq
      (show (u₁, u₂) ∈ closedDisc (g j) from (sq_nonneg z).trans hyc)
    obtain ⟨rfl, rfl⟩ : (δ j x q).1 = u₁ ∧ (δ j x q).2 = u₂ := by simp [e]
    have hz : z ^ 2 = planeProfile (g j) (δ j x q) := le_antisymm hyc (not_lt.1 hy)
    have hb := abs_lt.1 (hΦ.depth_mul_abs_lt
      (j := j) ⟨((δ j x q).1, (δ j x q).2, z), hz.le⟩)
    have hb4 := hΦ.margin_le
    by_cases hp : (bookSchedule w).tri 0 (regionTri (hL.le j) x) q ∈ innerPage n
    · refine Or.inl ⟨x, q, -(κ * z), rowPoint_mem_straightDomain w hp, ⟨?_, ?_⟩, ?_⟩
      · linarith [hb.2]
      · linarith [hb.1]
      rcases le_total z 0 with hz' | hz'
      · have hs : -(κ * z) ∈ Icc (0 : ℝ) 1 :=
          ⟨neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hΦ.depth_pos.le hz'), by linarith [hb.1]⟩
        rw [hΦ.apply_below j x q z hz hz', projIcc_of_mem _ hs,
          bookMap_seam_start P hΦ.margin_span hΦ.time_start hp
            (by show -(κ * z) ≤ b; linarith [hb.1])]
      · have hs : 1 - κ * z ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [hb.2], sub_le_self _ (mul_nonneg hΦ.depth_pos.le hz')⟩
        rw [hΦ.apply_above j x q z hz hz', projIcc_of_mem _ hs,
          bookMap_seam_end P hΦ.margin_span hΦ.time_end hp
            (by show 1 - b ≤ 1 - κ * z; linarith [hb.2])]
        simp only [sub_sub_cancel_left]
    · have h0 : z = 0 := by
        refine pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (hz.trans (le_antisymm ?_ ?_))
        · exact not_lt.1 fun hpos => hp (tri_zero_mem_innerPage w
            (((hΦ.isChart j).profile_pos_iff x q).1 hpos).2)
        · exact (sq_nonneg z).trans hz.le
      exact Or.inr ⟨_, _, hp, hΦ.apply_below j x q z hz h0.le⟩

/-- **Different lenses meet on their surfaces only.** -/
theorem eq_of_apply_eq {i j : ι} {y : closedRounded (g i)} {y' : closedRounded (g j)}
    (hy : y.1 ∈ openRounded (g i)) (e : Φ i y = Φ j y') : i = j := by
  by_contra hij
  rcases hΦ.exists_straight_eq y' with ⟨x', q', s', hdom, hs', e'⟩ | ⟨p, s, hp, e'⟩
  · obtain ⟨x, q, ex, -, hin⟩ := hΦ.exists_of_mem_openRounded hy
    have hb := abs_lt.1 (hΦ.depth_mul_abs_lt y)
    have hc : centres (bookWord w) 0 = slots n := funext fun k => Braid.strand_zero _ k
    have hK : straightPoint (toSpace (K i y.1) (-(κ * y.1.2.2))) = K i y.1 :=
      Complex.ext rfl rfl
    have hR : straightPoint (toSpace (rowPoint (regionTri (hL.le j) x') q') s') =
        rowPoint (regionTri (hL.le j) x') q' := Complex.ext rfl rfl
    have key : toSpace (K i y.1) (-(κ * y.1.2.2)) =
        toSpace (rowPoint (regionTri (hL.le j) x') q') s' := by
      refine injOn_bookChart_seam P (monodromy_bookWord w) (δ := b) (by linarith [hb.1, hb.2])
        hΦ.time_start hΦ.time_end hΦ.margin_le ⟨?_, ?_⟩ ⟨?_, hs'⟩
        (by rw [← hΦ.apply_inside i y hy, e, e'])
      · rw [hc, hK, ← ex]
        exact hin.2
      · show -(κ * y.1.2.2) ∈ Ioo (-b) b
        exact ⟨by linarith, by linarith⟩
      · rw [hc, hR]
        exact hdom
    have hpt := congrArg straightPoint key
    rw [hK, hR] at hpt
    refine rowPoint_notMem_regionInside w (h := hL.le i) (i := regionTri (hL.le j) x') ?_ q' ?_
    · rintro ⟨x'', e''⟩
      exact hL.regionTri_ne hij x'' x' e''
    · rw [← hpt, ← ex]
      exact hin
  · obtain ⟨p₀, s₀, hp₀, e₀, -⟩ := hΦ.exists_book_eq hy
    exact hp (mem_of_book_eq P.isBookMap_bookMap hp₀ (e₀.symm.trans (e.trans e')))

variable {χ : ℝ → ℝ} {h : ℝ} (H : IsLensProfile ρ χ h)
  (hμ : Continuous fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p)))

/-- **The surface of a lens is in the pushed book**: below at the time zero, above at one. -/
theorem surface_mem_range (j : ι) (x : RegionIndex (g j)) (q : stdSimplex ℝ (Fin 3)) :
    (∀ (hz : (-Real.sqrt (planeProfile (g j) (δ j x q))) ^ 2 ≤ planeProfile (g j) (δ j x q)),
      Φ j ⟨((δ j x q).1, (δ j x q).2, -Real.sqrt (planeProfile (g j) (δ j x q))), hz⟩ =
        lensMap H P.bookMap hμ ((bookSchedule w).tri 0 (regionTri (hL.le j) x) q, 0)) ∧
    ∀ (hz : Real.sqrt (planeProfile (g j) (δ j x q)) ^ 2 ≤ planeProfile (g j) (δ j x q)),
      Φ j ⟨((δ j x q).1, (δ j x q).2, Real.sqrt (planeProfile (g j) (δ j x q))), hz⟩ =
        lensMap H P.bookMap hμ ((bookSchedule w).tri (bookFlips w).length
          ((bookLayering w).closing.symm (regionTri (hL.le j) x)) q, 1) := by
  have hnn : 0 ≤ planeProfile (g j) (δ j x q) := (hΦ.isPattern j).mem_closedDisc x q
  have hκ := hΦ.depth_pos.le
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · rw [hΦ.apply_below j x q _ (by rw [neg_sq, Real.sq_sqrt hnn])
      (neg_nonpos.2 (Real.sqrt_nonneg _)), lensMap_apply]
    refine congrArg (fun s => P.bookMap (_, s)) (Subtype.ext ?_)
    simp only [coe_projIcc, Icc.coe_zero]
    rw [lensTime_zero H, hΦ.height_region, mul_neg, neg_neg, ← hΦ.height_region,
      min_eq_right ((H.le_half _).trans (by norm_num)), max_eq_right (H.height_mem _).1]
  · have hμ' := bookMonodromy_tri_end w (regionTri (hL.le j) x) q
    rw [hΦ.apply_above j x q _ (Real.sq_sqrt hnn) (Real.sqrt_nonneg _), lensMap_apply]
    refine congrArg (fun s => P.bookMap (_, s)) (Subtype.ext ?_)
    simp only [coe_projIcc, Icc.coe_one]
    rw [lensTime_one H, hμ', hΦ.height_region]
    have h₁ := H.le_half ((bookSchedule w).tri 0 (regionTri (hL.le j) x) q)
    rw [hΦ.height_region] at h₁
    have h₂ := mul_nonneg hκ (Real.sqrt_nonneg (planeProfile (g j) (δ j x q)))
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- **The pushed book meets a lens in its surface.** -/
theorem mem_range_lensMap_iff {j : ι} (y : closedRounded (g j)) :
    Φ j y ∈ range (lensMap H P.bookMap hμ) ↔ y.1 ∉ openRounded (g j) := by
  refine ⟨fun hm hy => ?_, fun hy => ?_⟩
  · obtain ⟨p, s, hp, e, hs⟩ := hΦ.exists_book_eq hy
    obtain ⟨z, hz⟩ := hm
    obtain ⟨⟨p', u⟩, hA, e'⟩ := lensMap_inter_lensSet H hμ P.isBookMap_bookMap (x := z)
      (A := ⋃ j, ⋃ x, range ((bookSchedule w).tri 0 (regionTri (hL.le j) x)))
      (by rw [hz, e]; exact ⟨_, hs, rfl⟩)
    rw [hz] at e'
    rcases hA with ⟨hu, hmem⟩ | ⟨hu, hmem⟩
    · obtain ⟨k, x, q, rfl⟩ : ∃ k x q, (bookSchedule w).tri 0 (regionTri (hL.le k) x) q = p' := by
        simpa using hmem
      obtain rfl : u = 0 := Subtype.ext hu
      have hnn := (hΦ.isPattern k).mem_closedDisc x q
      have hz' : (-Real.sqrt (planeProfile (g k) (δ k x q))) ^ 2 =
          planeProfile (g k) (δ k x q) := by rw [neg_sq, Real.sq_sqrt hnn]
      rw [← (hΦ.surface_mem_range H hμ k x q).1 hz'.le] at e'
      obtain rfl := hΦ.eq_of_apply_eq hy e'.symm
      have hy' := hΦ.injective j e'
      rw [← hy'] at hy
      exact (show (-Real.sqrt (planeProfile (g j) (δ j x q))) ^ 2 < _ from hy).ne hz'
    · obtain ⟨k, x, q, hpk⟩ : ∃ k x q, (bookSchedule w).tri 0 (regionTri (hL.le k) x) q =
          pageMonodromy w ((bookSchedule w).isotopy (1, p')) := by
        simpa using hmem
      obtain rfl : u = 1 := Subtype.ext hu
      obtain rfl : p' = (bookSchedule w).tri (bookFlips w).length
          ((bookLayering w).closing.symm (regionTri (hL.le k) x)) q := by
        exact injective_bookMonodromy w (hpk.symm.trans (bookMonodromy_tri_end w _ _).symm)
      have hnn := (hΦ.isPattern k).mem_closedDisc x q
      rw [← (hΦ.surface_mem_range H hμ k x q).2 (Real.sq_sqrt hnn).le] at e'
      obtain rfl := hΦ.eq_of_apply_eq hy e'.symm
      have hy' := hΦ.injective j e'
      rw [← hy'] at hy
      exact (show Real.sqrt (planeProfile (g j) (δ j x q)) ^ 2 < _ from hy).ne
        (Real.sq_sqrt hnn)
  · obtain ⟨⟨u₁, u₂, z⟩, hyc⟩ := y
    obtain ⟨x, q, e⟩ := (hΦ.isPattern j).exists_eq
      (show (u₁, u₂) ∈ closedDisc (g j) from (sq_nonneg z).trans hyc)
    obtain ⟨rfl, rfl⟩ : (δ j x q).1 = u₁ ∧ (δ j x q).2 = u₂ := by simp [e]
    have hz : z ^ 2 = planeProfile (g j) (δ j x q) := le_antisymm hyc (not_lt.1 hy)
    rcases le_total z 0 with hz' | hz'
    · obtain rfl : z = -Real.sqrt (planeProfile (g j) (δ j x q)) := by
        rw [← hz, Real.sqrt_sq_eq_abs, abs_of_nonpos hz', neg_neg]
      exact ⟨_, ((hΦ.surface_mem_range H hμ j x q).1 hyc).symm⟩
    · obtain rfl : z = Real.sqrt (planeProfile (g j) (δ j x q)) := by
        rw [← hz, Real.sqrt_sq hz']
      exact ⟨_, ((hΦ.surface_mem_range H hμ j x q).2 hyc).symm⟩

/-- A straight point under a lens is that of a point of the lens. -/
theorem exists_apply_eq {j : ι} (x : RegionIndex (g j)) (q : stdSimplex ℝ (Fin 3)) {z : ℝ}
    (hz : z ^ 2 ≤ planeProfile (g j) (δ j x q)) :
    ∃ y : closedRounded (g j),
      (z ≤ 0 → Φ j y = P.bookMap ((bookSchedule w).tri 0 (regionTri (hL.le j) x) q,
        projIcc 0 1 zero_le_one (-(κ * z)))) ∧
      (0 ≤ z → Φ j y = P.bookMap ((bookSchedule w).tri (bookFlips w).length
        ((bookLayering w).closing.symm (regionTri (hL.le j) x)) q,
        projIcc 0 1 zero_le_one (1 - κ * z))) := by
  rcases hz.eq_or_lt with hz' | hz'
  · exact ⟨_, hΦ.apply_below j x q z hz', hΦ.apply_above j x q z hz'⟩
  · obtain ⟨p, hp, e⟩ := (Set.ext_iff.1 (hΦ.isChart j).image_inside
      (regionPoint (hL.le j) x q, z)).2 ⟨x, q, rfl, hz'⟩
    obtain ⟨e₁, e₂⟩ : K j p = regionPoint (hL.le j) x q ∧ p.2.2 = z :=
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    have hin := ((hΦ.isChart j).profile_pos_iff x q).1 ((sq_nonneg z).trans_lt hz')
    have hpage : (bookSchedule w).tri 0 (regionTri (hL.le j) x) q ∈ innerPage n :=
      tri_zero_mem_innerPage w hin.2
    have hc : p.2.2 ^ 2 ≤ planeProfile (g j) (p.1, p.2.1) :=
      le_of_lt (show p.2.2 ^ 2 < _ from hp)
    have hb := abs_lt.1 (hΦ.depth_mul_abs_lt (j := j) ⟨p, hc⟩)
    have hb4 := hΦ.margin_le
    simp only [e₂] at hb
    refine ⟨⟨p, hc⟩, fun h0 => ?_, fun h0 => ?_⟩ <;>
      rw [hΦ.apply_inside j ⟨p, hc⟩ hp] <;> simp only [e₁, e₂, regionPoint_eq_rowPoint]
    · have hs : -(κ * z) ∈ Icc (0 : ℝ) 1 :=
        ⟨neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hΦ.depth_pos.le h0), by linarith⟩
      rw [projIcc_of_mem _ hs, bookMap_seam_start P hΦ.margin_span hΦ.time_start hpage
        (by show -(κ * z) ≤ b; linarith)]
    · have hs : 1 - κ * z ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith, sub_le_self _ (mul_nonneg hΦ.depth_pos.le h0)⟩
      rw [projIcc_of_mem _ hs, bookMap_seam_end P hΦ.margin_span hΦ.time_end hpage
        (by show 1 - b ≤ 1 - κ * z; linarith)]
      simp only [sub_sub_cancel_left]

/-- **The pushed book and the lenses cover the book.** -/
theorem range_union :
    range (lensMap H P.bookMap hμ) ∪ (⋃ j, range (Φ j)) = univ := by
  refine eq_univ_of_forall fun m => ?_
  have hA : ∀ p ∉ (⋃ j, ⋃ x, range ((bookSchedule w).tri 0 (regionTri (hL.le j) x))), ρ p = 0 := by
    intro p hp
    obtain ⟨i, q, rfl⟩ := (bookSchedule w).exists_tri_eq (Nat.zero_le _) p
    exact hΦ.height_other i q fun j ⟨x, hx⟩ => hp (mem_iUnion₂.2 ⟨j, x, q, by rw [hx]⟩)
  rcases (range_lensMap_union_lensSet H hμ P.isBookMap_bookMap hA).ge (mem_univ m) with
    hm | ⟨⟨p, s⟩, hs, rfl⟩
  · exact Or.inl hm
  refine Or.inr (mem_iUnion.2 ?_)
  have hκ := hΦ.depth_pos
  rcases hs with ⟨hp, hle⟩ | ⟨hp, hle⟩
  · obtain ⟨j, x, q, rfl⟩ : ∃ j x q, (bookSchedule w).tri 0 (regionTri (hL.le j) x) q = p := by
      simpa using hp
    change (s : ℝ) ≤ _ at hle
    rw [hΦ.height_region] at hle
    have hz : (-((s : ℝ) / κ)) ^ 2 ≤ planeProfile (g j) (δ j x q) := by
      rw [neg_sq, ← Real.sq_sqrt ((hΦ.isPattern j).mem_closedDisc x q)]
      exact pow_le_pow_left₀ (div_nonneg s.2.1 hκ.le) ((div_le_iff₀' hκ).2 hle) 2
    obtain ⟨y, hy, -⟩ := hΦ.exists_apply_eq x q hz
    refine ⟨j, y, ?_⟩
    rw [hy (neg_nonpos.2 (div_nonneg s.2.1 hκ.le)), mul_neg, neg_neg,
      mul_div_cancel₀ _ hκ.ne', projIcc_val]
  · obtain ⟨j, x, q, hpj⟩ : ∃ j x q, (bookSchedule w).tri 0 (regionTri (hL.le j) x) q =
        pageMonodromy w ((bookSchedule w).isotopy (1, p)) := by
      simpa using hp
    obtain rfl : p = (bookSchedule w).tri (bookFlips w).length
        ((bookLayering w).closing.symm (regionTri (hL.le j) x)) q := by
      exact injective_bookMonodromy w (hpj.symm.trans (bookMonodromy_tri_end w _ _).symm)
    change 1 - (s : ℝ) ≤ ρ (pageMonodromy w _) at hle
    rw [← hpj, hΦ.height_region] at hle
    have h0 : 0 ≤ (1 - (s : ℝ)) / κ := div_nonneg (sub_nonneg.2 s.2.2) hκ.le
    have hz : ((1 - (s : ℝ)) / κ) ^ 2 ≤ planeProfile (g j) (δ j x q) := by
      rw [← Real.sq_sqrt ((hΦ.isPattern j).mem_closedDisc x q)]
      exact pow_le_pow_left₀ h0 ((div_le_iff₀' hκ).2 hle) 2
    obtain ⟨y, -, hy⟩ := hΦ.exists_apply_eq x q hz
    refine ⟨j, y, ?_⟩
    rw [hy h0, mul_div_cancel₀ _ hκ.ne', sub_sub_cancel, projIcc_val]

end IsLensFamily

end FieldTheoryResults.Orbifold

end
