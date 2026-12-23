/-
The lifted tetrahedra in the coordinates of the book.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookRegular
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensFamily
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PushTime
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.System

/-!
# The tetrahedra of the pushed book near their figures

Off the rays a lifted tetrahedron is the old one, its time being in its window.  Along a ray it
is over the triangle of its face at the moved time, where the height is that over the middle of
the triangle.  At a face that has come apart the time starts at the depth of the lens.

## Main definitions

* `FieldTheoryResults.Orbifold.heightLayering`: the layering of a word with given heights.
* `FieldTheoryResults.Orbifold.pushTime`: the time of a pushed ray.

## Main results

* `FieldTheoryResults.Orbifold.IsLensFamily.eventually_lift_middle`: off the rays.
* `FieldTheoryResults.Orbifold.IsLensFamily.eventually_lift_face`: along the rays.
* `FieldTheoryResults.Orbifold.IsLensFamily.eventually_lift_cut`: at a face that has come apart.
-/

open Set Function Filter Topology RibbonGraphB
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookSchedule bookLayering bookFlips bookWord rowTable slots monodromy_bookWord)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart IsStraightening slope simplexPoint)
open DefectTQFT.TetraSystem (inward faceWeights)
open Canon.HandlebodyProfile (edge)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The time of a pushed ray at a face: moved by the height over the middle of its triangle. -/
def pushTime {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y} (L : Layering Y U μ)
    (ρ : Y → ℝ) (χ : ℝ → ℝ) (τ : Fin L.flips × Fin 4 → ℝ × ℝ × ℝ → ℝ) (a : Fin L.flips × Fin 4)
    (z : ℝ × ℝ × ℝ) : ℝ :=
  lensTime ρ χ μ (faceTri L a stdSimplex.barycenter) (τ a z)

/-- The layering of the book of a word with given heights. -/
abbrev heightLayering {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {Cs : Fin (bookLayering w).flips → Set (page n)} {hts : ℕ → page n → ℝ}
    (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs hts) :
    Layering (page n) (innerPage n)
      (fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p))) :=
  (bookLayering w).withHeights hh

namespace IsLensFamily

variable {n : ℕ} {ι : Type} {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {g a : ι → ℕ} {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ι → ℝ × ℝ × ℝ → ℂ} {P : Presentation φ w t d V.orientation γ}
  {hL : IsRegionLayout w g a} {b κ : ℝ} {ρ : C(page n, ℝ)}
  {Φ : ∀ j, C(closedRounded (g j), V.carrier)} (hΦ : IsLensFamily P hL δ K b κ ρ Φ)
include hΦ

/-- About a middle of a first triangle the height is constant. -/
theorem eventually_height (i : Fin (4 * (n + 1))) :
    ((∃ j, i ∈ range (regionTri (hL.le j))) ∧ ∀ᶠ q in 𝓝 stdSimplex.barycenter,
        ρ ((bookSchedule w).tri 0 i q) = κ * Real.sqrt edge) ∨
      ∀ q, ρ ((bookSchedule w).tri 0 i q) = 0 := by
  by_cases hi : ∃ j, i ∈ range (regionTri (hL.le j))
  · refine Or.inl ⟨hi, ?_⟩
    obtain ⟨j, x, rfl⟩ := hi
    filter_upwards [((δ j x).continuous.tendsto _).eventually ((hΦ.isPattern j).flat x)] with q hq
    rw [hΦ.height_region, hq]
  · exact Or.inr fun q => hΦ.height_other i q fun j hj => hi ⟨j, hj⟩

/-- The height is at most the depth. -/
theorem height_le (p : page n) : ρ p ≤ κ * Real.sqrt edge := by
  obtain ⟨i, q, rfl⟩ := (bookSchedule w).exists_tri_eq (Nat.zero_le _) p
  by_cases hi : ∃ j, i ∈ range (regionTri (hL.le j))
  · obtain ⟨j, x, rfl⟩ := hi
    rw [hΦ.height_region]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Canon.HandlebodyProfile.profile_le_edge _ _)) hΦ.depth_pos.le
  · rw [hΦ.height_other i q fun j hj => hi ⟨j, hj⟩]
    exact mul_nonneg hΦ.depth_pos.le (Real.sqrt_nonneg _)

variable {χ : ℝ → ℝ} {h : ℝ} (H : IsLensProfile ρ χ h) {c : ℝ} (hc : 0 < c)
  (hcF : ((bookFlips w).length : ℝ) * c + MoveBall.rate ≤ 1 / 2)
  (hzero : ∀ s, c ≤ s → χ s = 0)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {hts : ℕ → page n → ℝ}
  {hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs hts}
  {e : V.carrier ≃ₜ V.carrier} {S : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
  {r : Fin (bookFlips w).length × Fin 4 → ℝ}
  (hT : (heightLayering hh).IsTimed P.isBookMap_bookMap S e τ r)

omit hΦ in
include hcF in
/-- A face is at the seam or off the margins, and so are the bounds of its window. -/
theorem window_mem (x : Fin (bookFlips w).length × Fin 4) :
    ((x.1 : ℕ) + 1 / 2 - MoveBall.rate) / (bookFlips w).length ∈ Icc c (1 - c) ∧
      ((x.1 : ℕ) + 1 / 2 + MoveBall.rate) / (bookFlips w).length ∈ Icc c (1 - c) ∧
      Icc (1 / ((bookFlips w).length : ℝ)) (1 - 1 / (bookFlips w).length) ⊆ Icc c (1 - c) := by
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 x.1.pos
  have hk : ((x.1 : ℕ) : ℝ) + 1 ≤ (bookFlips w).length := by exact_mod_cast x.1.isLt
  have hk₀ : (0 : ℝ) ≤ (x.1 : ℕ) := Nat.cast_nonneg _
  have hr : (0 : ℝ) < MoveBall.rate := by norm_num [MoveBall.rate]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, Icc_subset_Icc ?_ ?_⟩
  · rw [le_div_iff₀ hF]; linarith
  · rw [div_le_iff₀ hF]; linarith
  · rw [le_div_iff₀ hF]; linarith
  · rw [div_le_iff₀ hF]; linarith
  · rw [le_div_iff₀ hF]; linarith
  · rw [sub_le_sub_iff_left, le_div_iff₀ hF]; linarith

omit hΦ in
include H hcF hzero hT in
/-- **The moved time of a ray** is between the face and the window. -/
theorem time_mem_between (p : page n) (x : Fin (bookFlips w).length × Fin 4) {s : ℝ}
    (hs : s ∈ Icc 0 (r x)) :
    ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] ((0 : ℝ), (0 : ℝ), s),
      lensTime ρ χ (fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p))) p (τ x z) ∈
        bif (heightLayering hh).isUpperFace x
        then Icc (((x.1 : ℕ) + 1 / 2 - MoveBall.rate) / (bookFlips w).length)
          ((heightLayering hh).faceLevel x)
        else Icc ((heightLayering hh).faceLevel x)
          (((x.1 : ℕ) + 1 / 2 + MoveBall.rate) / (bookFlips w).length) := by
  obtain ⟨hW, hW', hI⟩ := window_mem hcF x
  filter_upwards [hT.time_mem x s hs] with z hz
  cases hup : (heightLayering hh).isUpperFace x <;>
    simp only [hup, cond_false, cond_true] at hz ⊢
  · exact lensTime_mem_between H hzero p hz ((lowerFace_first_or_le _ hT.level_mem hup).imp
      (fun h => h.1) fun h => hI h) (Or.inr hW')
  · exact lensTime_mem_between H hzero p hz (Or.inr hW) ((upperFace_last_or_le _ hT.level_mem
      hup).imp (fun h => h.1) fun h => hI h)

include hcF hzero hT in
/-- **Along a ray the height of the middle moves the time.** -/
theorem eventually_pushTime (x : Fin (bookFlips w).length × Fin 4) {s : ℝ}
    (hs : s ∈ Icc 0 (r x)) :
    ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] ((0 : ℝ), (0 : ℝ), s), ∀ q : stdSimplex ℝ (Fin 3),
      (q : Fin 3 → ℝ) = faceWeights z.1 z.2.1 →
      lensTime ρ χ (fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p)))
          (faceTri (heightLayering hh) x q) (τ x z) =
        pushTime (heightLayering hh) ρ χ τ x z := by
  obtain ⟨hW, hW', hI⟩ := window_mem hcF x
  have hc2 : c ≤ 1 / 2 := by
    have := hW.1.trans hW.2
    linarith
  have hconst : ∀ i, ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, 0, s), ∀ q : stdSimplex ℝ (Fin 3),
      (q : Fin 3 → ℝ) = faceWeights z.1 z.2.1 →
        ρ ((heightLayering hh).tri 0 i q) =
          ρ ((heightLayering hh).tri 0 i stdSimplex.barycenter) := fun i => by
    refine eventually_faceWeights ?_ s
    rcases hΦ.eventually_height i with ⟨-, hev⟩ | hz
    · filter_upwards [hev] with q hq
      exact hq.trans hev.self_of_nhds.symm
    · exact Eventually.of_forall fun q => (hz q).trans (hz _).symm
  filter_upwards [hT.time_mem x s hs,
    mem_nhdsWithin_of_mem_nhds (hconst ((heightLayering hh).stageOf x).2),
    mem_nhdsWithin_of_mem_nhds 
      (hconst ((heightLayering hh).closing ((heightLayering hh).stageOf x).2))] with z hz h₀ h₁ q hq
  have hFl : ((heightLayering hh).flips : ℝ) = (bookFlips w).length := rfl
  rw [hFl] at hz
  simp only [pushTime, lensTime_eq_sum hc2 hzero]
  cases hup : (heightLayering hh).isUpperFace x <;> simp only [hup, cond_false, cond_true] at hz
  · rw [hzero (1 - τ x z) (by linarith [hz.2, hW'.2]), mul_zero, mul_zero]
    rcases lowerFace_first_or_le (heightLayering hh) hT.level_mem hup with ⟨-, ht⟩ | hl
    · rw [ht, h₀ q hq]
    · rw [hzero (τ x z) ((hI hl).1.trans hz.1), mul_zero, mul_zero]
  · rw [hzero (τ x z) (hW.1.trans hz.1), mul_zero, mul_zero]
    rcases upperFace_last_or_le (heightLayering hh) hT.level_mem hup with ⟨-, ht⟩ | hl
    · rw [ht]
      have hcl := (heightLayering hh).tri_closing ((heightLayering hh).stageOf x).2
      simp only [hcl, h₁ q hq]
    · rw [hzero (1 - τ x z) (by linarith [(hI hl).2, hz.2]), mul_zero, mul_zero]

variable {hμ : Continuous fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p))}
  {ℓ : Fin (bookFlips w).length → C(stdSimplex ℝ (Fin 4), range (lensMap H P.bookMap hμ))}
  (hℓ : IsLensLift (L := (bookLayering w).withHeights hh) P.isBookMap_bookMap e ℓ)

include hcF hzero hT hℓ in
omit hΦ in
/-- **Off the rays a lifted tetrahedron is the old one.** -/
theorem eventually_lift_middle {ε : Fin (bookFlips w).length → ℝ}
    (hS : ∀ k, IsStraightening (slope ((bookSchedule w).ratios k)) (ε k) (S k))
    (k : Fin (bookFlips w).length) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1)
    (hne : ∀ j, ∀ s ∈ Ioc 0 (r (k, j)), p ≠ inward j 0 0 s) :
    ∀ᶠ x in 𝓝 p, (ℓ k (simplexPoint x) : V.carrier) =
      e (((heightLayering hh).system P.isBookMap_bookMap).chart k x) := by
  obtain ⟨hW, hW', -⟩ := window_mem hcF (k, (0 : Fin 4))
  filter_upwards [hT.middle k p hp hne,
    DualModel.isOpen_openTetrahedron.mem_nhds (Cell.piece_subset_openTetrahedron hp)]
    with x ⟨_, hx⟩ hxo
  have hv := (hS k).bijOn.mapsTo (Cell.slot_mem_solid ((bookLayering w).order k)
    fun i => (hxo i).le)
  obtain ⟨ht, ht₀, ht₁⟩ := Cell.abs_windowTime_sub_le k hv
  set T := Cell.windowTime (bookFlips w).length k
    (S k (Cell.slot ((bookLayering w).order k) x))
  have hyo : simplexPoint x ∈ openSimplex := fun i => by
    rw [Cell.simplexPoint_apply fun i => (hxo i).le]
    exact hxo i
  have hcell := (congrArg e (Cell.chart_eq_cell ((heightLayering hh).system
    P.isBookMap_bookMap) k x)).symm.trans hx
  rw [hℓ k _ hyo _ hcell, hx]
  refine lensMap_eq_of_time_eq H P.bookMap hμ ?_
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  have hr : (1 / 200 : ℝ) ≤ MoveBall.rate := by norm_num [MoveBall.rate]
  obtain ⟨hlo, hhi⟩ := abs_le.1 ht
  have h₁ : (((k : ℕ) : ℝ) + 1 / 2 - MoveBall.rate) / (bookFlips w).length ≤ T := by
    rw [div_le_iff₀ hF]; linarith
  have h₂ : T ≤ (((k : ℕ) : ℝ) + 1 / 2 + MoveBall.rate) / (bookFlips w).length := by
    rw [le_div_iff₀ hF]; linarith
  show lensTime ρ χ _ _ (projIcc 0 1 zero_le_one T : ℝ) = (projIcc 0 1 zero_le_one T : ℝ)
  rw [projIcc_of_mem _ ⟨ht₀.le, ht₁.le⟩]
  exact lensTime_eq_self _ (hzero T (hW.1.trans h₁)) (hzero _ (by linarith [hW'.2]))

include hc hcF hzero hT hℓ in
/-- **Along a ray a lifted tetrahedron is over the triangle of its face at the pushed time.** -/
theorem eventually_lift_face (x : Fin (bookFlips w).length × Fin 4) {s : ℝ}
    (hs : s ∈ Icc 0 (r x)) :
    ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] ((0 : ℝ), (0 : ℝ), s), ∀ q : stdSimplex ℝ (Fin 3),
      (q : Fin 3 → ℝ) = faceWeights z.1 z.2.1 →
      (ℓ x.1 (simplexPoint (inward x.2 z.1 z.2.1 z.2.2)) : V.carrier) =
        P.bookMap (faceTri (heightLayering hh) x q,
          projIcc 0 1 zero_le_one (pushTime (heightLayering hh) ρ χ τ x z)) := by
  have hlevel : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, 0, s), ∀ q : stdSimplex ℝ (Fin 3),
      (q : Fin 3 → ℝ) = faceWeights z.1 z.2.1 →
        |(heightLayering hh).height ((heightLayering hh).stageOf x).1
            (faceTri (heightLayering hh) x q) -
          (heightLayering hh).faceLevel x| < 1 := by
    refine eventually_faceWeights (Filter.Tendsto.eventually ?_ (gt_mem_nhds (show
      |(heightLayering hh).faceLevel x - (heightLayering hh).faceLevel x| < 1 by simp))) s
    exact (((((heightLayering hh).height_continuousOn _
      ((heightLayering hh).stageOf_le x)).continuousAt
      (P.isBookMap_bookMap.isOpen.mem_nhds ((heightLayering hh).tri_mem _
        ((heightLayering hh).stageOf_le x) _ _
        Layering.barycenter_pos))).comp ((heightLayering hh).tri _ _).continuous.continuousAt).sub
          continuousAt_const).abs
  have hsmall : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, 0, s), |z.1| + |z.2.1| < 1 / 6 ∧ z.2.2 < 1 :=
    (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)).and
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
        (show s < 1 by linarith [hs.2, (hT.reach x).2]))
  have hnear : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, 0, s), z.2.2 = 0 →
      τ x z = (heightLayering hh).faceLevel x := by
    rcases hs.1.eq_or_lt' with rfl | hpos
    · filter_upwards [hT.time_near x] with z hz e
      rw [hz, e, mul_zero, add_zero]
    · filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually_ne hpos.ne']
        with z hz e
      exact absurd e hz
  filter_upwards [hT.face x s hs, hT.time_mem x s hs, hΦ.eventually_pushTime hcF hzero hT x hs,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hlevel, mem_nhdsWithin_of_mem_nhds hsmall,
    mem_nhdsWithin_of_mem_nhds hnear] with z hface hmem hpush (h₀ : 0 ≤ z.2.2) hlev ⟨huv, hs₁⟩ hn
    q hq
  have hin := Cell.inward_mem_solid x.2 huv.le h₀ hs₁.le
  have hqpos : ∀ l, 0 < q l := fun l => by
    rw [show q l = faceWeights z.1 z.2.1 l from congrFun hq l]
    have := abs_add_le z.1 z.2.1
    fin_cases l <;> simp [faceWeights] <;>
      linarith [neg_abs_le z.1, neg_abs_le z.2.1, le_abs_self z.1, le_abs_self z.2.1]
  have hI : τ x z ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨hW, hW', -⟩ := window_mem hcF x
    have hl := (heightLayering hh).faceLevel_mem x
    cases hup : (heightLayering hh).isUpperFace x <;> simp only [hup, cond_false, cond_true] at hmem
    · exact ⟨hl.1.trans hmem.1, hmem.2.trans (hW'.2.trans (sub_le_self _ hc.le))⟩
    · exact ⟨hc.le.trans (hW.1.trans hmem.1), hmem.2.trans hl.2⟩
  have hout : (ℓ x.1 (simplexPoint (inward x.2 z.1 z.2.1 z.2.2)) : V.carrier) =
      lensMap H P.bookMap hμ (faceTri (heightLayering hh) x q, ⟨τ x z, hI⟩) := by
    rcases h₀.eq_or_lt' with e₀ | hpos
    · have e₁ : simplexPoint (inward x.2 z.1 z.2.1 z.2.2) = stdSimplex.map x.2.succAbove q := by
        refine stdSimplex.ext (funext fun i => ?_)
        rw [Cell.simplexPoint_apply hin, e₀, TetraSystem.bary_inward_face, ← hq]
        rcases Fin.eq_self_or_eq_succAbove x.2 i with rfl | ⟨m, rfl⟩
        · rw [Fin.insertNth_apply_same]
          exact (stdSimplex.map_succAbove_apply_self _ q).symm
        · rw [Fin.insertNth_apply_succAbove]
          exact (stdSimplex.map_succAbove_apply _ q m).symm
      rw [e₁, hℓ.face_eq P.isBookMap_bookMap hT (fun i => hΦ.height_pos_or i) x hqpos]
      refine congrArg (fun u => lensMap H P.bookMap hμ (_, u)) (Subtype.ext ?_)
      have hcoe := (heightLayering hh).stageHeight_coe ((heightLayering hh).stageOf_le x)
        (faceTri (heightLayering hh) x q)
      refine (hcoe.trans ?_).trans (hn e₀).symm
      have hbook : P.bookMap (faceTri (heightLayering hh) x q,
          (heightLayering hh).stageHeight ((heightLayering hh).stageOf x).1
            (faceTri (heightLayering hh) x q)) =
          P.bookMap (faceTri (heightLayering hh) x q,
            projIcc 0 1 zero_le_one (τ x z)) := by
        refine ((congrArg e (Cell.chart_eq_cell ((heightLayering hh).system P.isBookMap_bookMap)
          x.1 _)).symm.trans (hface q hq)).symm.trans ?_ |>.symm
        rw [e₁]
        exact (hT.fixed x.1 _ ⟨x.2, stdSimplex.map_succAbove_apply_self _ q⟩).trans
          ((heightLayering hh).cellMap_face _ x q)
      rw [projIcc_of_mem _ hI] at hbook
      have hd := hlev q hq
      rcases (P.isBookMap_bookMap.eq_iff _ ((heightLayering hh).tri_mem _
        ((heightLayering hh).stageOf_le x) _ q hqpos) _ _ _).1 hbook with
        ⟨-, e₂⟩ | ⟨e₂, e₃, -⟩ | ⟨e₂, e₃, -⟩
      · exact hcoe.symm.trans ((congrArg Subtype.val e₂).trans (hn e₀))
      all_goals
        simp only [hn e₀] at e₃
        rw [hcoe] at e₂
        rw [e₂, e₃] at hd
        norm_num at hd
    · refine congrArg Subtype.val (hℓ x.1 _ (fun i => ?_) _ ?_)
      · rw [Cell.simplexPoint_apply hin, TetraSystem.bary_inward x.2 (z.1, z.2.1, z.2.2)]
        rcases Fin.eq_self_or_eq_succAbove x.2 i with rfl | ⟨m, rfl⟩
        · rw [Fin.insertNth_apply_same]
          linarith
        · rw [Fin.insertNth_apply_succAbove]
          show 0 < faceWeights z.1 z.2.1 m - z.2.2 / 12
          fin_cases m <;> simp [faceWeights] <;>
            linarith [neg_abs_le z.1, neg_abs_le z.2.1, le_abs_self z.1, le_abs_self z.2.1]
      · have e' := hface q hq
        rw [projIcc_of_mem _ hI] at e'
        exact (congrArg e (Cell.chart_eq_cell ((heightLayering hh).system P.isBookMap_bookMap)
          x.1 _)).symm.trans e'
  rw [hout, lensMap_apply]
  refine congrArg (fun u => P.bookMap (_, u)) (Subtype.ext ?_)
  rw [projIcc_of_mem _ (hpush q hq ▸ lensTime_mem H _ hI)]
  exact hpush q hq

variable (hone : ∀ s, s ≤ c / 2 → χ s = 1)

include hc hcF hone hzero hT hℓ in
/-- **At a face that has come apart** a lifted tetrahedron is the straight point of a triangle of
a region, its time starting at the depth of the lens: after the seam at a lower face, before it at
an upper one. -/
theorem eventually_lift_cut (hcb : c ≤ b) (x : Fin (bookFlips w).length × Fin 4)
    (hcut : cutMate (((heightLayering hh).system P.isBookMap_bookMap).map e
      (image_empty e)) ℓ x = none) :
    ∃ j, ∃ y : RegionIndex (g j),
      ((heightLayering hh).isUpperFace x = false ∧
          regionTri (hL.le j) y = ((heightLayering hh).stageOf x).2 ∨
        (heightLayering hh).isUpperFace x = true ∧
          regionTri (hL.le j) y = (heightLayering hh).closing
            ((heightLayering hh).stageOf x).2) ∧
      ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] (0 : ℝ × ℝ × ℝ), ∀ q : stdSimplex ℝ (Fin 3),
        (q : Fin 3 → ℝ) = faceWeights z.1 z.2.1 →
        (ℓ x.1 (simplexPoint (inward x.2 z.1 z.2.1 z.2.2)) : V.carrier) =
          bookChart P.quot (bookWord w) (bookSchedule w).time
            (Cell.toSpace (regionPoint (hL.le j) y q)
              (outward (!(heightLayering hh).isUpperFace x) *
                (κ * Real.sqrt edge + MoveBall.rate / (bookFlips w).length * z.2.2))) := by
  set q₀ := (stdSimplex.barycenter : stdSimplex ℝ (Fin 3))
  have hb := hΦ.margin_le
  have hκ := hΦ.depth_lt
  have hc2 : c ≤ 1 / 2 := by linarith
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 x.1.pos
  have hpush := hΦ.eventually_lift_face H hc hcF hzero hT hℓ x (s := 0)
    ⟨le_rfl, (hT.reach x).1.le⟩
  rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ × ℝ) from rfl] at hpush
  have hA : Tendsto (fun z : ℝ × ℝ × ℝ => MoveBall.rate / (bookFlips w).length * z.2.2) (𝓝 0)
      (𝓝 0) := (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ =>
        MoveBall.rate / (bookFlips w).length * z.2.2).tendsto' _ _ (by simp)
  have hsmall : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 0,
      |MoveBall.rate / (bookFlips w).length * z.2.2| < min (c / 2) (b - κ * Real.sqrt edge) ∧
        |z.1| + |z.2.1| < 1 / 6 :=
    ((hA.abs.eventually (gt_mem_nhds (by simp [hc, hκ])))).and
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  have hFl : ((heightLayering hh).flips : ℝ) = (bookFlips w).length := rfl
  have hcrit := (hℓ.cutMate_eq_none_iff P.isBookMap_bookMap hT (fun i => hΦ.height_pos_or i) x
    Layering.barycenter_pos).1 hcut
  have hin : ∀ i (z : ℝ × ℝ × ℝ) (q : stdSimplex ℝ (Fin 3)),
      (q : Fin 3 → ℝ) = faceWeights z.1 z.2.1 → |z.1| + |z.2.1| < 1 / 6 →
        (bookSchedule w).tri 0 i q ∈ innerPage n := fun i z q hq huv =>
    (heightLayering hh).tri_mem 0 (Nat.zero_le _) i q fun l => by
      rw [show q l = faceWeights z.1 z.2.1 l from congrFun hq l]
      fin_cases l <;> simp [faceWeights] <;>
        linarith [neg_abs_le z.1, neg_abs_le z.2.1, le_abs_self z.1, le_abs_self z.2.1]
  cases hup : (heightLayering hh).isUpperFace x
  · rcases lowerFace_first_or_le (heightLayering hh) hT.level_mem hup with ⟨h₀, ht⟩ | hl
    swap
    · rcases hcrit with ⟨e₀, -⟩ | ⟨e₁, -⟩
      · exact absurd ((window_mem hcF x).2.2 hl).1 (by
          rw [show (heightLayering hh).faceLevel x = 0 from e₀]; linarith)
      · exact absurd ((window_mem hcF x).2.2 hl).2 (by
          rw [show (heightLayering hh).faceLevel x = 1 from e₁]; linarith)
    have hpos : 0 < ρ ((heightLayering hh).tri 0 ((heightLayering hh).stageOf x).2 q₀) := by
      rcases hcrit with ⟨-, hp⟩ | ⟨e₁, -⟩
      · replace hp : 0 < ρ (faceTri (heightLayering hh) x q₀) := hp
        rwa [ht] at hp
      · exact absurd (h₀.symm.trans e₁) zero_ne_one
    rcases hΦ.eventually_height ((heightLayering hh).stageOf x).2 with ⟨⟨j, y, hy⟩, hev⟩ | hz
    swap
    · exact absurd (hz q₀) hpos.ne'
    refine ⟨j, y, Or.inl ⟨rfl, hy⟩, ?_⟩
    filter_upwards [hpush, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hsmall,
      mem_nhdsWithin_of_mem_nhds (hT.time_near x)] with z hz (hz₀ : 0 ≤ z.2.2) ⟨hsm, huv⟩ hτ q hq
    obtain ⟨hl₁, hl₂⟩ := lt_min_iff.1 hsm
    have hrate := le_abs_self (MoveBall.rate / (bookFlips w).length * z.2.2)
    have hnn : 0 ≤ MoveBall.rate / (bookFlips w).length * z.2.2 :=
      mul_nonneg (div_nonneg (by norm_num [MoveBall.rate]) hF.le) hz₀
    have hv : pushTime (heightLayering hh) ρ χ τ x z =
        κ * Real.sqrt edge + MoveBall.rate / (bookFlips w).length * z.2.2 := by
      simp only [pushTime, lensTime_eq_sum hc2 hzero]
      rw [hτ, h₀, ht, hup, hFl]
      simp only [outward, Bool.not_false, if_true, one_mul, zero_add]
      rw [hone _ (by linarith), hzero (1 - _) (by linarith),
        show ρ ((heightLayering hh).tri 0 ((heightLayering hh).stageOf x).2 q₀) = _ from
          hev.self_of_nhds]
      ring
    have hnn' := mul_nonneg hΦ.depth_pos.le (Real.sqrt_nonneg edge)
    rw [hz q hq, hv, ht, regionPoint_eq_rowPoint, hy,
      show outward (!false) = 1 from rfl, one_mul]
    refine (bookMap_seam_start P hΦ.margin_span hΦ.time_start (hin _ z q hq huv) ?_).trans ?_
    · rw [coe_projIcc]
      exact max_le (hc.le.trans hcb) ((min_le_right _ _).trans (by linarith))
    · rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  · rcases upperFace_last_or_le (heightLayering hh) hT.level_mem hup with ⟨h₁, ht⟩ | hl
    swap
    · rcases hcrit with ⟨e₀, -⟩ | ⟨e₁, -⟩
      · exact absurd ((window_mem hcF x).2.2 hl).1 (by
          rw [show (heightLayering hh).faceLevel x = 0 from e₀]; linarith)
      · exact absurd ((window_mem hcF x).2.2 hl).2 (by
          rw [show (heightLayering hh).faceLevel x = 1 from e₁]; linarith)
    have hpos : 0 < ρ ((heightLayering hh).tri 0
        ((heightLayering hh).closing ((heightLayering hh).stageOf x).2) q₀) := by
      rcases hcrit with ⟨e₀, -⟩ | ⟨-, hp⟩
      · exact absurd (e₀.symm.trans h₁) zero_ne_one
      · replace hp : 0 < ρ (pageMonodromy w ((bookSchedule w).isotopy
          (1, faceTri (heightLayering hh) x q₀))) := hp
        rwa [ht, (heightLayering hh).tri_closing] at hp
    rcases hΦ.eventually_height ((heightLayering hh).closing ((heightLayering hh).stageOf x).2)
      with ⟨⟨j, y, hy⟩, hev⟩ | hz
    swap
    · exact absurd (hz q₀) hpos.ne'
    refine ⟨j, y, Or.inr ⟨rfl, hy⟩, ?_⟩
    filter_upwards [hpush, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hsmall,
      mem_nhdsWithin_of_mem_nhds (hT.time_near x)] with z hz (hz₀ : 0 ≤ z.2.2) ⟨hsm, huv⟩ hτ q hq
    obtain ⟨hl₁, hl₂⟩ := lt_min_iff.1 hsm
    have hrate := le_abs_self (MoveBall.rate / (bookFlips w).length * z.2.2)
    have hnn : 0 ≤ MoveBall.rate / (bookFlips w).length * z.2.2 :=
      mul_nonneg (div_nonneg (by norm_num [MoveBall.rate]) hF.le) hz₀
    have hv : pushTime (heightLayering hh) ρ χ τ x z =
        1 - (κ * Real.sqrt edge + MoveBall.rate / (bookFlips w).length * z.2.2) := by
      simp only [pushTime, lensTime_eq_sum hc2 hzero]
      rw [hτ, h₁, ht, hup, hFl]
      simp only [outward, Bool.not_true, Bool.false_eq_true, if_false, neg_mul, one_mul]
      rw [hzero _ (by linarith), hone _ (by linarith), (heightLayering hh).tri_closing,
        show ρ ((heightLayering hh).tri 0 ((heightLayering hh).closing
          ((heightLayering hh).stageOf x).2) q₀) = _ from hev.self_of_nhds]
      ring
    have hnn' := mul_nonneg hΦ.depth_pos.le (Real.sqrt_nonneg edge)
    rw [hz q hq, hv, ht, regionPoint_eq_rowPoint, hy,
      show outward (!true) = -1 from rfl, neg_one_mul]
    have hend := bookMap_seam_end P hΦ.margin_span hΦ.time_end
      (hin ((heightLayering hh).closing ((heightLayering hh).stageOf x).2) z q hq huv)
      (s := projIcc 0 1 zero_le_one
        (1 - (κ * Real.sqrt edge + MoveBall.rate / (bookFlips w).length * z.2.2)))
      (by rw [coe_projIcc]; exact le_max_of_le_right (le_min (by linarith) (by linarith)))
    rw [show (bookLayering w).closing.symm ((heightLayering hh).closing
      ((heightLayering hh).stageOf x).2) = ((heightLayering hh).stageOf x).2 from
      (bookLayering w).closing.symm_apply_apply _] at hend
    refine hend.trans ?_
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩, sub_sub_cancel_left]

end IsLensFamily

end FieldTheoryResults.Orbifold

end
