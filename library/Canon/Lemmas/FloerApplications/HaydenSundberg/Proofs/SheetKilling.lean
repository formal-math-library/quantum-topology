/-
Loops of the outer column and the loops that the middle column has to kill.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.DeepLayers
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SheetTower
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetPushes
import Canon.Lemmas.Manifold.PathAvoidThin

/-!
# The loops of the sheet model that are killed

At the height one over the sheet the part of the thin domain off the four holes, the *shelf*, lies
in the thick sheet and outside every placed slab.  Every loop of the thick sheet is homotopic
there to a loop of the shelf: it is flattened to that height, pushed off the first two holes and
into the ellipse, moved off the axes of the two bores and pushed off them.  So the condition for
a simply connected tower domain comes down to this: a homomorphism on the middle column that kills
the loops of the shelf contractible in the thick sheet is trivial.

## Main definitions and results

* `FarFloer.HaydenSundberg.SheetData.shelf`;
* `FarFloer.HaydenSundberg.IsSheetPlacement.notMem_image_of_shelf`;
* `FarFloer.HaydenSundberg.SheetData.IsGood.exists_homotopic_shelf`;
* `FarFloer.HaydenSundberg.SheetData.IsGood.eq_one_of_shelf_killed`.
-/

open Set Filter Function Metric Knot unitInterval
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

open FundamentalGroup

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- **Loops along a deformation.**  A deformation of a part `B` of `A` inside `A` that fixes the
base point carries a loop in `B` to a homotopic one. -/
theorem exists_homotopic_of_deformation {A B : Set E3} {Φ : ℝ → E3 → E3}
    (hc : ContinuousOn (fun z : ℝ × E3 => Φ z.1 z.2) (Icc 0 1 ×ˢ B))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ B, Φ s p ∈ A) (h0 : ∀ p ∈ B, Φ 0 p = p) {a : A}
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, Φ s a = a) (γ : Path a a) (hγ : ∀ t, (γ t : E3) ∈ B) :
    ∃ γ' : Path a a, (∀ t, (γ' t : E3) = Φ 1 (γ t)) ∧ γ.Homotopic γ' := by
  have hcont : Continuous fun z : I × I => Φ z.1 (γ z.2 : E3) :=
    hc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))) fun z => ⟨z.1.2, hγ z.2⟩
  let F : C(I × I, A) := ⟨fun z => ⟨_, hA z.1 z.1.2 _ (hγ z.2)⟩, hcont.subtype_mk _⟩
  have h1 := ha 1 (right_mem_Icc.2 zero_le_one)
  let γ' : Path a a :=
    ⟨⟨fun t => F (1, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      Subtype.ext (show Φ 1 (γ 0) = (a : E3) by rw [γ.source]; exact h1),
      Subtype.ext (show Φ 1 (γ 1) = (a : E3) by rw [γ.target]; exact h1)⟩
  refine ⟨γ', fun t => rfl, ⟨⟨⟨F, fun t => Subtype.ext ?_, fun t => rfl⟩, fun s t ht => ?_⟩⟩⟩
  · exact h0 _ (hγ t)
  · refine Subtype.ext ?_
    show Φ s (γ t) = (γ t : E3)
    rcases ht with rfl | rfl
    · rw [γ.source]; exact ha s s.2
    · rw [γ.target]; exact ha s s.2

namespace SheetData

variable (S : SheetData)

/-- The shelf: height one over the sheet, in the thin domain, off the four holes. -/
def shelf : Set E3 :=
  {p | S.across p = 1 ∧ S.outerQ (sheetPlane p) ≤ 1 ∧ ∀ i, 4 ≤ S.holeQ i (sheetPlane p)}

/-- The pushes round the first two holes and outside the ellipse. -/
def colPushes (s : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  S.holePush 1 s (S.holePush 0 s (S.outerPush s v))

/-- The pushes round all four holes and outside the ellipse. -/
def allPushes (s : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  S.holePush 3 s (S.holePush 2 s (S.colPushes s v))

/-- A planar deformation, with the flattening to the height one. -/
def flatten (P : ℝ → ℝ × ℝ → ℝ × ℝ) (s : ℝ) (p : E3) : E3 :=
  S.point ((1 - s) * S.across p + s) (P s (sheetPlane p))

variable {S}

namespace IsGood

variable (H : S.IsGood)

include H in
/-- The thick sheet in coordinates. -/
theorem one_le_colFun_point_iff {u : ℝ} {v : ℝ × ℝ} :
    1 ≤ S.colFun (S.point u v) ↔ 1/6 ≤ S.colPlanar v * hump 3 4 (u ^ 2) := by
  rw [← not_lt, H.colFun_point_lt, not_lt]

include H in
/-- In the thick sheet the planar part is positive. -/
theorem colPlanar_pos {p : E3} (hp : 1 ≤ S.colFun p) : 0 < S.colPlanar (sheetPlane p) := by
  rw [← H.point_across p, H.one_le_colFun_point_iff] at hp
  exact pos_of_mul_pos_left (by linarith) (hump_nonneg _ _ _)

include H in
/-- Where the middle is met and the first two holes are passed the thick sheet is full. -/
theorem one_le_colFun {p : E3} (hu : S.across p ^ 2 ≤ 3) (ho : S.outerQ (sheetPlane p) ≤ 3)
    (h₀ : 2 ≤ S.holeQ 0 (sheetPlane p)) (h₁ : 2 ≤ S.holeQ 1 (sheetPlane p)) :
    1 ≤ S.colFun p := by
  rw [← H.point_across p, H.one_le_colFun_point_iff, hump_eq_one (by norm_num) hu, colPlanar,
    holed_eq_one (by norm_num) (fun _ => by norm_num) ho fun i => by fin_cases i <;> assumption]
  norm_num

include H in
/-- The shelf lies in the thick sheet. -/
theorem one_le_colFun_of_shelf {p : E3} (hp : p ∈ S.shelf) : 1 ≤ S.colFun p :=
  H.one_le_colFun (by rw [hp.1]; norm_num) (hp.2.1.trans (by norm_num))
    ((hp.2.2 0).trans' (by norm_num)) ((hp.2.2 1).trans' (by norm_num))

include H in
/-- **The pushes off the first two holes and into the ellipse.** -/
theorem colPushes_spec {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {v : ℝ × ℝ} (hv : 0 < S.colPlanar v) :
    S.colPushes 0 v = v ∧
      ((S.outerQ v ≤ 1 ∧ ∀ j, 4 ≤ S.holeQ j v) → S.colPushes s v = v) ∧
      (S.outerQ (S.colPushes 1 v) ≤ 1 ∧ 4 ≤ S.holeQ 0 (S.colPushes 1 v) ∧
        4 ≤ S.holeQ 1 (S.colPushes 1 v)) ∧
      (∀ j, min (S.holeQ j v) 4 ≤ S.holeQ j (S.colPushes s v)) ∧
      S.colPlanar v ≤ S.colPlanar (S.colPushes s v) := by
  obtain ⟨-, hq⟩ := of_holed_pos (by norm_num : (3 : ℝ) < 4) (fun _ => by norm_num)
    H.inside_col H.apart_col hv
  have key : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 →
      0 < S.holeQ 0 (S.outerPush r v) ∧ 0 < S.holeQ 1 (S.holePush 0 r (S.outerPush r v)) := by
    intro r hr
    obtain ⟨-, -, -, hmin, -⟩ := H.outerPush_spec hr v
    have h₀ : 0 < S.holeQ 0 (S.outerPush r v) :=
      (lt_min (by linarith [show 1 < S.holeQ 0 v from hq 0]) (by norm_num)).trans_le (hmin 0)
    obtain ⟨-, -, -, -, hmin', -⟩ := H.holePush_spec 0 hr h₀
    refine ⟨h₀, lt_of_lt_of_le (lt_min ?_ (by norm_num)) (hmin' 1)⟩
    exact (lt_min (by linarith [show 1 < S.holeQ 1 v from hq 1]) (by norm_num)).trans_le (hmin 1)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨?_, fun ⟨ho, hj⟩ => ?_, ?_, fun j => ?_, ?_⟩
  · have e := (H.outerPush_spec h0 v).2.1
    have e₀ := (H.holePush_spec 0 h0 (key h0).1).2.1
    have e₁ := (H.holePush_spec 1 h0 (key h0).2).2.1
    rw [colPushes, e₁, e₀, e]
  · have e := (H.outerPush_spec hs v).1 ho
    rw [colPushes, e, (H.holePush_spec 0 hs (by linarith [hj 0])).1 (hj 0),
      (H.holePush_spec 1 hs (by linarith [hj 1])).1 (hj 1)]
  · obtain ⟨-, -, ho, -, -⟩ := H.outerPush_spec h1 v
    obtain ⟨-, -, h4, hin, -, -⟩ := H.holePush_spec 0 h1 (key h1).1
    obtain ⟨-, -, h4', hin', hmin', -⟩ := H.holePush_spec 1 h1 (key h1).2
    exact ⟨hin' (hin ho), (le_min h4 le_rfl).trans (hmin' 0), h4'⟩
  · obtain ⟨-, -, -, hmin, -⟩ := H.outerPush_spec hs v
    obtain ⟨-, -, -, -, hmin', -⟩ := H.holePush_spec 0 hs (key hs).1
    obtain ⟨-, -, -, -, hmin'', -⟩ := H.holePush_spec 1 hs (key hs).2
    exact (le_min ((le_min (hmin j) (min_le_right _ _)).trans (hmin' j)) (min_le_right _ _)).trans
      (hmin'' j)
  · obtain ⟨-, -, -, -, hcol⟩ := H.outerPush_spec hs v
    obtain ⟨-, -, -, -, -, hcol'⟩ := H.holePush_spec 0 hs (key hs).1
    obtain ⟨-, -, -, -, -, hcol''⟩ := H.holePush_spec 1 hs (key hs).2
    exact hcol.trans (hcol'.trans hcol'')

include H in
/-- **The pushes off all four holes and into the ellipse.** -/
theorem allPushes_spec {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {v : ℝ × ℝ} (hv : 0 < S.colPlanar v)
    (h₂ : 0 < S.holeQ 2 v) (h₃ : 0 < S.holeQ 3 v) :
    S.allPushes 0 v = v ∧
      ((S.outerQ v ≤ 1 ∧ ∀ j, 4 ≤ S.holeQ j v) → S.allPushes s v = v) ∧
      (S.outerQ (S.allPushes 1 v) ≤ 1 ∧ ∀ j, 4 ≤ S.holeQ j (S.allPushes 1 v)) ∧
      S.colPlanar v ≤ S.colPlanar (S.allPushes s v) := by
  have key : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → 0 < S.holeQ 2 (S.colPushes r v) ∧
      0 < S.holeQ 3 (S.holePush 2 r (S.colPushes r v)) := by
    intro r hr
    obtain ⟨-, -, -, hmin, -⟩ := H.colPushes_spec hr hv
    have h2' : 0 < S.holeQ 2 (S.colPushes r v) := (lt_min h₂ (by norm_num)).trans_le (hmin 2)
    obtain ⟨-, -, -, -, hmin', -⟩ := H.holePush_spec 2 hr h2'
    exact ⟨h2', (lt_min ((lt_min h₃ (by norm_num)).trans_le (hmin 3)) (by norm_num)).trans_le
      (hmin' 3)⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨?_, fun ⟨ho, hj⟩ => ?_, ?_, ?_⟩
  · rw [allPushes, (H.holePush_spec 3 h0 (key h0).2).2.1, (H.holePush_spec 2 h0 (key h0).1).2.1,
      (H.colPushes_spec h0 hv).1]
  · rw [allPushes, (H.colPushes_spec hs hv).2.1 ⟨ho, hj⟩,
      (H.holePush_spec 2 hs (by linarith [hj 2])).1 (hj 2),
      (H.holePush_spec 3 hs (by linarith [hj 3])).1 (hj 3)]
  · obtain ⟨-, -, ⟨ho, q₀, q₁⟩, -, -⟩ := H.colPushes_spec h1 hv
    obtain ⟨-, -, q₂, hin, hmin, -⟩ := H.holePush_spec 2 h1 (key h1).1
    obtain ⟨-, -, q₃, hin', hmin', -⟩ := H.holePush_spec 3 h1 (key h1).2
    refine ⟨hin' (hin ho), fun j => ?_⟩
    fin_cases j
    exacts [(le_min ((le_min q₀ le_rfl).trans (hmin 0)) le_rfl).trans (hmin' 0),
      (le_min ((le_min q₁ le_rfl).trans (hmin 1)) le_rfl).trans (hmin' 1),
      (le_min q₂ le_rfl).trans (hmin' 2), q₃]
  · obtain ⟨-, -, -, -, hcol⟩ := H.colPushes_spec hs hv
    exact hcol.trans ((H.holePush_spec 2 hs (key hs).1).2.2.2.2.2.trans
      (H.holePush_spec 3 hs (key hs).2).2.2.2.2.2)

include H in
/-- Flattening with a planar deformation that keeps the thick domain keeps the thick sheet. -/
theorem one_le_colFun_flatten {P : ℝ → ℝ × ℝ → ℝ × ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : E3}
    (hp : 1 ≤ S.colFun p)
    (hP : S.colPlanar (sheetPlane p) ≤ S.colPlanar (P s (sheetPlane p))) :
    1 ≤ S.colFun (S.flatten P s p) := by
  rw [flatten, H.one_le_colFun_point_iff]
  rw [← H.point_across p, H.one_le_colFun_point_iff] at hp
  set u := S.across p
  have hw : ((1 - s) * u + s) ^ 2 ≤ (1 - s) * u ^ 2 + s := by
    nlinarith [mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2)) (sq_nonneg (u - 1))]
  have hu : hump 3 4 (u ^ 2) ≤ hump 3 4 (((1 - s) * u + s) ^ 2) := by
    rcases le_total (u ^ 2) 1 with h | h
    · rw [hump_eq_one (by norm_num) (hw.trans (by nlinarith [hs.1, hs.2]))]
      exact hump_le_one _ _ _
    · exact hump_anti (by norm_num) (hw.trans (by nlinarith [hs.1, hs.2]))
  exact hp.trans (mul_le_mul hP hu (hump_nonneg _ _ _) (H.colPlanar_mem _).1)

include H in
/-- Flattening by a continuous deformation of a part of the plane is continuous there. -/
theorem continuousOn_flatten {P : ℝ → ℝ × ℝ → ℝ × ℝ} {B : Set E3}
    (hP : ContinuousOn (fun z : ℝ × E3 => P z.1 (sheetPlane z.2)) (Icc 0 1 ×ˢ B)) :
    ContinuousOn (fun z : ℝ × E3 => S.flatten P z.1 z.2) (Icc 0 1 ×ˢ B) :=
  H.continuous_point.comp_continuousOn (ContinuousOn.prodMk
    (((continuous_const.sub continuous_fst).mul
      (H.contDiff_across.continuous.comp continuous_snd)).add continuous_fst).continuousOn hP)

include H in
/-- The pushes off the first two holes are continuous over the thick sheet. -/
theorem continuousOn_colPushes :
    ContinuousOn (fun z : ℝ × E3 => S.colPushes z.1 (sheetPlane z.2))
      (Icc 0 1 ×ˢ {p | 1 ≤ S.colFun p}) := by
  refine (continuousOn_holePush 1).comp
    (f := fun z : ℝ × E3 => (z.1, S.holePush 0 z.1 (S.outerPush z.1 (sheetPlane z.2))))
    (continuous_fst.continuousOn.prodMk ((continuousOn_holePush 0).comp
      (f := fun z : ℝ × E3 => (z.1, S.outerPush z.1 (sheetPlane z.2)))
      (continuous_fst.prodMk (H.continuous_outerPush.comp
        (continuous_fst.prodMk (sheetPlane.continuous.comp continuous_snd)))).continuousOn ?_)) ?_
  all_goals
    rintro z ⟨hs, hp⟩
    obtain ⟨-, hq⟩ := of_holed_pos (by norm_num : (3 : ℝ) < 4) (fun _ => by norm_num)
      H.inside_col H.apart_col (H.colPlanar_pos hp)
    have hq0 : 1 < S.holeQ 0 (sheetPlane z.2) := hq 0
    have hq1 : 1 < S.holeQ 1 (sheetPlane z.2) := hq 1
    obtain ⟨-, -, -, hmin, -⟩ := H.outerPush_spec hs (sheetPlane z.2)
    have h₀ : 0 < S.holeQ 0 (S.outerPush z.1 (sheetPlane z.2)) :=
      (lt_min (by linarith) (by norm_num)).trans_le (hmin 0)
  · exact h₀
  · exact (lt_min ((lt_min (by linarith) (by norm_num)).trans_le (hmin 1)) (by norm_num)).trans_le
      ((H.holePush_spec 0 hs h₀).2.2.2.2.1 1)

include H in
/-- The pushes off all holes are continuous over the thick sheet off the axes of the bores. -/
theorem continuousOn_allPushes :
    ContinuousOn (fun z : ℝ × E3 => S.allPushes z.1 (sheetPlane z.2))
      (Icc 0 1 ×ˢ {p | 1 ≤ S.colFun p ∧ 0 < S.holeQ 2 (sheetPlane p) ∧
        0 < S.holeQ 3 (sheetPlane p)}) := by
  refine (continuousOn_holePush 3).comp
    (f := fun z : ℝ × E3 => (z.1, S.holePush 2 z.1 (S.colPushes z.1 (sheetPlane z.2))))
    (continuous_fst.continuousOn.prodMk ((continuousOn_holePush 2).comp
      (f := fun z : ℝ × E3 => (z.1, S.colPushes z.1 (sheetPlane z.2)))
      (continuous_fst.continuousOn.prodMk
        (H.continuousOn_colPushes.mono (prod_mono le_rfl fun p hp => hp.1))) ?_)) ?_
  all_goals
    rintro z ⟨hs, hp, h₂, h₃⟩
    obtain ⟨-, -, -, hmin, -⟩ := H.colPushes_spec hs (H.colPlanar_pos hp)
    have h2' : 0 < S.holeQ 2 (S.colPushes z.1 (sheetPlane z.2)) :=
      (lt_min h₂ (by norm_num)).trans_le (hmin 2)
  · exact h2'
  · exact (lt_min ((lt_min h₃ (by norm_num)).trans_le (hmin 3)) (by norm_num)).trans_le
      ((H.holePush_spec 2 hs h2').2.2.2.2.1 3)

/-- The axis of a bore is a smooth curve. -/
theorem contDiff_axis (i : Fin 4) : ContDiff ℝ ∞ fun t : ℝ => S.point t (S.centre i) := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [point] <;> fun_prop

include H in
/-- **Every loop of the thick sheet is homotopic there to a loop of the shelf.** -/
theorem exists_homotopic_shelf {a : {p : E3 | 1 ≤ S.colFun p}} (ha : (a : E3) ∈ S.shelf)
    (γ : Path a a) : ∃ γ' : Path a a, (∀ t, (γ' t : E3) ∈ S.shelf) ∧ γ.Homotopic γ' := by
  obtain ⟨hau, hao, haq⟩ := ha
  have hav := H.colPlanar_pos a.2
  have hfix : ∀ {P : ℝ → ℝ × ℝ → ℝ × ℝ} {s : ℝ}, P s (sheetPlane a) = sheetPlane a →
      S.flatten P s a = (a : E3) := fun {P s} h => by
    rw [flatten, h, hau, mul_one, sub_add_cancel]
    exact (congrArg (fun u => S.point u _) hau).symm.trans (H.point_across _)
  have h0 : ∀ {P : ℝ → ℝ × ℝ → ℝ × ℝ} {p : E3}, P 0 (sheetPlane p) = sheetPlane p →
      S.flatten P 0 p = p := fun {P p} h => by
    rw [flatten, h, sub_zero, one_mul, add_zero, H.point_across]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- flat, in the ellipse and off the first two holes
  obtain ⟨γ₁, hγ₁, hh₁⟩ := exists_homotopic_of_deformation
    (H.continuousOn_flatten (P := S.colPushes) H.continuousOn_colPushes)
    (fun s hs p hp => H.one_le_colFun_flatten hs hp
      (H.colPushes_spec hs (H.colPlanar_pos hp)).2.2.2.2)
    (fun p hp => h0 (H.colPushes_spec (left_mem_Icc.2 zero_le_one) (H.colPlanar_pos hp)).1)
    (fun s hs => hfix ((H.colPushes_spec hs hav).2.1 ⟨hao, haq⟩)) γ fun t => (γ t).2
  -- off the axes of the bores, in an open part of the thick sheet
  let O : Set E3 := {p | S.across p ^ 2 < 3 ∧ S.outerQ (sheetPlane p) < 3 ∧
    2 < S.holeQ 0 (sheetPlane p) ∧ 2 < S.holeQ 1 (sheetPlane p)}
  have hO : IsOpen O := by
    have hu := H.contDiff_across.continuous
    have ho := H.contDiff_outerQ.continuous.comp sheetPlane.continuous
    have hq := fun i => (contDiff_holeQ (S := S) i).continuous.comp sheetPlane.continuous
    exact (isOpen_lt (hu.pow 2) continuous_const).inter ((isOpen_lt ho continuous_const).inter
      ((isOpen_lt continuous_const (hq 0)).inter (isOpen_lt continuous_const (hq 1))))
  have hOA : ∀ p ∈ O, 1 ≤ S.colFun p := fun p hp =>
    H.one_le_colFun hp.1.le hp.2.1.le hp.2.2.1.le hp.2.2.2.le
  have hmem₁ : ∀ t, (γ₁ t : E3) ∈ O := fun t => by
    obtain ⟨ho, q₀, q₁⟩ := (H.colPushes_spec h1 (H.colPlanar_pos (γ t).2)).2.2.1
    rw [hγ₁]
    simp only [O, mem_ofPred_eq, flatten, sub_self, zero_mul, zero_add, H.across_point,
      sheetPlane_point]
    exact ⟨by norm_num, by linarith, by linarith, by linarith⟩
  let Uo : TopologicalSpace.Opens E3 := ⟨O, hO⟩
  have haO : (a : E3) ∈ O := by simpa using hmem₁ 0
  let g : Fin 2 → ℝ → Uo := fun i t =>
    if h : S.point t (S.centre (![2, 3] i)) ∈ O then ⟨_, h⟩ else ⟨a, haO⟩
  let W : Fin 2 → Set ℝ := fun i => (fun t => S.point t (S.centre (![2, 3] i))) ⁻¹' O
  have hW : ∀ i, IsOpen (W i) := fun i => hO.preimage (contDiff_axis (S := S) _).continuous
  have hg : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (g i) (W i) := fun i t ht => by
    refine (ContMDiffWithinAt.subtypeVal_comp_iff Uo (g i) _ t).1 ?_
    refine ((contDiff_axis (S := S) (![2, 3] i)).contMDiff.contMDiffAt.contMDiffWithinAt).congr
      (fun w (hw : w ∈ W i) => ?_) ?_ <;> simp only [g, comp_apply] <;>
        rw [dif_pos (by first | exact hw | exact ht)]
  let D : Set Uo := {p | 0 < S.holeQ 2 (sheetPlane p) ∧ 0 < S.holeQ 3 (sheetPlane p)}
  have hD : Dᶜ ⊆ ⋃ i, g i '' W i := fun p hp => by
    have hcentre : ∀ i : Fin 2, ¬0 < S.holeQ (![2, 3] i) (sheetPlane p) → p ∈ g i '' W i :=
      fun i hi => by
      obtain ⟨h₁, h₂⟩ := H.axes_pos (![2, 3] i)
      have h00 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1
        (le_antisymm (not_lt.1 hi) (S.holeQ_nonneg _ _))
      simp [h₁.ne', h₂.ne', sub_eq_zero] at h00
      have he : S.point (S.across p) (S.centre (![2, 3] i)) = p := by
        rw [show S.centre (![2, 3] i) = sheetPlane (p : E3) from Prod.ext h00.1.symm h00.2.symm,
          H.point_across]
      have hW' : S.point (S.across p) (S.centre (![2, 3] i)) ∈ O := he.symm ▸ p.2
      exact ⟨_, hW', Subtype.ext (by simp only [g, dif_pos hW']; exact he)⟩
    rcases not_and_or.1 hp with h | h
    exacts [mem_iUnion.2 ⟨0, hcentre 0 h⟩, mem_iUnion.2 ⟨1, hcentre 1 h⟩]
  let γo : Path (⟨a, haO⟩ : Uo) ⟨a, haO⟩ :=
    ⟨⟨fun t => ⟨γ₁ t, hmem₁ t⟩, (continuous_subtype_val.comp γ₁.continuous).subtype_mk _⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩
  have haD : (⟨a, haO⟩ : Uo) ∈ D :=
    ⟨lt_of_lt_of_le (by norm_num) (haq 2), lt_of_lt_of_le (by norm_num) (haq 3)⟩
  obtain ⟨γ₂, hγ₂, hh₂⟩ := Manifold.exists_homotopic_path_avoid (n := 3)
    (by rw [Module.finrank_self]; norm_num) hW hg hD γo haD haD
  let incl : C(Uo, {p : E3 | 1 ≤ S.colFun p}) :=
    ⟨fun p => ⟨p, hOA p p.2⟩, continuous_subtype_val.subtype_mk _⟩
  let γ₂' : Path a a := (γ₂.map incl.continuous).cast (Subtype.ext rfl) (Subtype.ext rfl)
  have hh₂' : γ₁.Homotopic γ₂' :=
    Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl) (hh₂.map incl)
  -- off the bores
  obtain ⟨γ₃, hγ₃, hh₃⟩ := exists_homotopic_of_deformation
    (H.continuousOn_flatten (P := S.allPushes) H.continuousOn_allPushes)
    (fun s hs p hp => H.one_le_colFun_flatten hs hp.1
      (H.allPushes_spec hs (H.colPlanar_pos hp.1) hp.2.1 hp.2.2).2.2.2)
    (fun p hp => h0 (H.allPushes_spec (left_mem_Icc.2 zero_le_one) (H.colPlanar_pos hp.1)
      hp.2.1 hp.2.2).1)
    (fun s hs => hfix ((H.allPushes_spec hs hav (by linarith [haq 2]) (by linarith [haq 3])).2.1
      ⟨hao, haq⟩)) γ₂' fun t => ⟨hOA _ (γ₂ t).2, hγ₂ t⟩
  refine ⟨γ₃, fun t => ?_, hh₁.trans (hh₂'.trans hh₃)⟩
  obtain ⟨h₂, h₃⟩ := hγ₂ t
  obtain ⟨ho, hq⟩ := (H.allPushes_spec h1 (H.colPlanar_pos (hOA _ (γ₂ t).2)) h₂ h₃).2.2.1
  rw [hγ₃, flatten, sub_self, zero_mul, zero_add]
  refine ⟨H.across_point _ _, ?_, ?_⟩ <;> simp only [sheetPlane_point]
  exacts [ho, hq]

end IsGood

end SheetData

/-- **A placement keeps away from the shelf**: the points next above it are not moved. -/
theorem IsSheetPlacement.notMem_image_of_shelf {S : SheetData} (H : S.IsGood) {ι ι' : E3 → E3}
    (P : IsSheetPlacement S ι ι') {p : E3} (hp : p ∈ S.shelf) : p ∉ ι '' S.modelRegion := by
  intro hmem
  obtain ⟨hu, ho, hq⟩ := hp
  obtain ⟨hR, -, hs⟩ := P.map' p hmem
  have hl : Tendsto (fun t : ℝ => S.point t (sheetPlane p)) (𝓝[>] 1) (𝓝 p) := by
    have hc : Continuous fun t : ℝ => S.point t (sheetPlane p) :=
      H.continuous_point' continuous_id continuous_const
    have he : S.point 1 (sheetPlane p) = p := by rw [← hu, H.point_across]
    exact he ▸ (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hfix : ι' p = p := tendsto_nhds_unique (hs.continuousAt.tendsto.comp hl)
    (hl.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 1 < t) => (P.still.2
      (Or.inl (show 1 < S.across (S.point t (sheetPlane p)) ^ 2 by
        rw [H.across_point]; exact one_lt_pow₀ ht two_ne_zero))).symm))
  rw [hfix] at hR
  rcases hR with (h | h) | h
  · rw [hu] at h; norm_num at h
  · exact h.ne (holed_eq_one (by norm_num) (fun _ => by norm_num) ho fun j => hq _)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact (hq _).not_gt hi

namespace SheetData.IsGood

variable {S : SheetData} (H : S.IsGood)

include H in
/-- **The condition of a tower from the loops of the shelf.**  Let `g` be at least two at the
shelf and `g < 2` wherever `k < 1`.  If a homomorphism on `k ≥ 1` that kills the loops of the
shelf contractible in the thick sheet is trivial, then homomorphisms on the column of the sheet
and on `k ≥ 1` that agree on the loops of `g ≥ 2` are trivial. -/
theorem eq_one_of_shelf_killed {g k : E4 → ℝ} (hg : ∀ p ∈ S.shelf, 2 ≤ g (stereoInv p))
    (hkg : ∀ u : E4, ‖u‖ = 1 → k u < 1 → g u < 2) {p₀ : E3} (hp₀ : p₀ ∈ S.shelf)
    (hwΓ : (stereoInv p₀ : E4) ∈ sphere (0 : E4) 1 \ {u | sphereFun (1/2) S.colFun u < 1})
    (hwK : (stereoInv p₀ : E4) ∈ sphere (0 : E4) 1 \ {u | k u < 1})
    {G : Type} [Group G]
    (hgen : ∀ ψ : FundamentalGroup _ (⟨_, hwK⟩ : ↥(sphere (0 : E4) 1 \ {u | k u < 1})) →* G,
      (∀ (γ : Path (⟨p₀, hp₀⟩ : S.shelf) ⟨p₀, hp₀⟩)
        (q' : Path (⟨_, hwK⟩ : ↥(sphere (0 : E4) 1 \ {u | k u < 1})) ⟨_, hwK⟩),
        (γ.map (continuous_inclusion (t := {p : E3 | 1 ≤ S.colFun p})
          fun _ h => H.one_le_colFun_of_shelf h)).Homotopic (Path.refl _) →
        (∀ t, (q' t : E4) = stereoInv (γ t : E3)) →
          ψ (fromPath (Path.Homotopic.Quotient.mk q')) = 1) → ψ = 1)
    (φ : FundamentalGroup _
      (⟨_, hwΓ⟩ : ↥(sphere (0 : E4) 1 \ {u | sphereFun (1/2) S.colFun u < 1})) →* G)
    (φ₁ : FundamentalGroup _ (⟨_, hwK⟩ : ↥(sphere (0 : E4) 1 \ {u | k u < 1})) →* G)
    (hagree : ∀ (q : Path
        (⟨_, hwΓ⟩ : ↥(sphere (0 : E4) 1 \ {u | sphereFun (1/2) S.colFun u < 1})) ⟨_, hwΓ⟩)
      (q' : Path (⟨_, hwK⟩ : ↥(sphere (0 : E4) 1 \ {u | k u < 1})) ⟨_, hwK⟩),
      (∀ t, 2 ≤ g (q t)) → (∀ t, (q' t : E4) = q t) →
        φ (fromPath (Path.Homotopic.Quotient.mk q)) =
          φ₁ (fromPath (Path.Homotopic.Quotient.mk q'))) :
    φ = 1 ∧ φ₁ = 1 := by
  set A := {p : E3 | 1 ≤ S.colFun p}
  set Γ := {u : E4 | sphereFun (1/2) S.colFun u < 1}
  have hmem : ∀ p : A, (stereoInv (p : E3) : E4) ∈ sphere (0 : E4) 1 \ Γ := fun p =>
    ⟨(stereoInv (p : E3)).2, fun h : sphereFun _ _ _ < 1 => by
      rw [sphereFun_stereoInv] at h
      exact not_le.2 h p.2⟩
  let e : C(A, ↥(sphere (0 : E4) 1 \ Γ)) := ⟨fun p => ⟨_, hmem p⟩,
    (contDiff_coe_stereoInv.continuous.comp continuous_subtype_val).subtype_mk _⟩
  -- the two layers meet where both functions allow it
  refine eq_one_of_agree_of_killed (G := {u | g u < 2 ∨ k u < 1}) hwΓ hwK
    (fun u hu => Or.inr hu) (fun p => ?_) (fun ψ hψ => hgen ψ fun γ q' hγ hq' => ?_) φ φ₁
    fun q q' hq he => hagree q q' (fun t => not_lt.1 fun h => hq t (Or.inl h)) he
  · -- a loop off the column comes from the thick sheet
    have hpole : ∀ t, (p t : E4) 3 ≠ 1 := fun t h => (p t).2.2 (by
      show sphereFun _ _ _ < 1
      rw [sphereFun_of_pole (mem_sphere_zero_iff_norm.1 (p t).2.1) h]
      norm_num)
    have hback : ∀ t, (stereoInv (stereoProj (p t : E4)) : E4) = p t := fun t =>
      stereoInv_stereoProj (mem_sphere_zero_iff_norm.1 (p t).2.1) (hpole t)
    have hA : ∀ t, stereoProj (p t : E4) ∈ A := fun t => not_lt.1 fun h => (p t).2.2 (by
      show sphereFun _ _ _ < 1
      rwa [← hback t, sphereFun_stereoInv])
    have hc : Continuous fun t => stereoProj (p t : E4) := continuous_iff_continuousAt.2 fun t =>
      (contDiffAt_stereoProj (hpole t)).continuousAt.comp (f := fun t => (p t : E4))
        (continuous_subtype_val.comp p.continuous).continuousAt
    let a : A := ⟨p₀, H.one_le_colFun_of_shelf hp₀⟩
    let pA : Path a a := ⟨⟨fun t => ⟨_, hA t⟩, hc.subtype_mk _⟩,
      Subtype.ext (by simp [a, p.source, stereoProj_stereoInv]),
      Subtype.ext (by simp [a, p.target, stereoProj_stereoInv])⟩
    obtain ⟨γ, hγ, hh⟩ := H.exists_homotopic_shelf (a := a) hp₀ pA
    refine ⟨γ.map e.continuous, fun t h => ?_,
      Path.Homotopic.of_forall_eq (fun t => Subtype.ext (hback t).symm) (fun t => rfl) (hh.map e)⟩
    have h2 := hg _ (hγ t)
    rcases h with h | h
    · exact not_lt.2 h2 h
    · exact (hkg _ (norm_coe_stereoInv _) h).not_ge h2
  · -- a contractible loop of the shelf
    refine hψ ((γ.map (continuous_inclusion (t := A)
      fun _ h => H.one_le_colFun_of_shelf h)).map e.continuous) q' (fun t h => ?_) hq' ?_
    · have h2 := hg _ (γ t).2
      rcases h with h | h
      · exact not_lt.2 h2 h
      · exact (hkg _ (norm_coe_stereoInv _) h).not_ge h2
    · exact (hγ.map e).trans (Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl)
        (Path.Homotopic.refl _))

end SheetData.IsGood

end FarFloer.HaydenSundberg

end
