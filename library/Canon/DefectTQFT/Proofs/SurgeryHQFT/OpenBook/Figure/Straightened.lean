/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Book
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Binding

/-!
# Points of the straight page

Off the boundary the place of a point of a triangle depends only on its straight point, which is
inside the hexagon and off the slits.  There the opening of the slits followed by straightening is
smooth in the centres and the point together and preserves orientation, its values are inside the
holed disc, and turning back along the braid gives points inside the page.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.pagePoint`: the point of the page of a straight point at a
  depth.

## Main results

* `Cell.lift_eq_bookPoint`: the points of triangles in straight coordinates.
* `Cell.contDiffAt_pagePoint`, `Cell.det_fderiv_pagePoint_pos`: smoothness and orientation.
* `Cell.pagePoint_mem`: the values are inside the page.
-/

open Set Filter Topology
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook.Model

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n N : ℕ} {c : Fin n → ℂ} {z : ℂ}

/-- The points of a slit, in its own coordinates. -/
theorem mem_slit_iff (c : Fin n → ℂ) (k : Fin n) (z : ℂ) :
    z ∈ _root_.segment ℝ (position c (.leftEnd k)) (position c (.rightEnd k)) ↔
      (frame (c k) z).im = 0 ∧ |(frame (c k) z).re| ≤ 1 / 20 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have e : frame (c k) (a • position c (.leftEnd k) + b • position c (.rightEnd k)) =
        ((b - a) / 20 : ℝ) := by
      rw [frame, div_eq_iff slitDir_ne_zero, show a = 1 - b by linarith]
      simp [position, Complex.real_smul]
      ring
    rw [e, Complex.ofReal_re, Complex.ofReal_im, abs_le]
    exact ⟨rfl, by linarith, by linarith⟩
  · rintro ⟨h₀, h₁⟩
    set x := (frame (c k) z).re with hx
    obtain ⟨h₁, h₂⟩ := abs_le.1 h₁
    refine ⟨1 / 2 - 10 * x, 1 / 2 + 10 * x, by linarith, by linarith, by ring, ?_⟩
    conv_rhs => rw [← add_slitDir_mul_frame (c k) z,
      show frame (c k) z = (x : ℂ) from Complex.ext rfl (by simpa using h₀)]
    simp [position, Complex.real_smul]
    ring

/-- Off the slits the abscissa on the line of a slit is past its ends. -/
theorem abs_re_gt_of_mem (hz : z ∈ straightDomain c) (k : Fin n)
    (h₀ : (frame (c k) z).im = 0) : 1 / 20 < |(frame (c k) z).re| :=
  not_le.1 fun h => hz.2 k ((mem_slit_iff c k z).2 ⟨h₀, h⟩)

/-- Off the slits the sides do not matter. -/
theorem push_eq_of_mem (hc : IsCentres c) (hz : z ∈ straightDomain c) (b : Fin n → Bool) :
    push c b z = push c (fun _ => true) z :=
  (push_eq_push_iff hc b _ z z).2
    ⟨rfl, fun k h₀ h₁ => absurd h₁ (abs_re_gt_of_mem hz k h₀).not_gt⟩

/-- The straight point of a point of a triangle off the boundary. -/
theorem point_mem_straightDomain {tri : Fin N → Fin 3 → Vertex n} (h : Triangulates c tri)
    {i : Fin N} {q : stdSimplex ℝ (Fin 3)} (hq : ¬ IsBound tri i q) :
    point (position c) tri i q ∈ straightDomain c := by
  refine ⟨(hexSize_lt_one_iff c _).2 fun e he =>
    ((mem_hexagon_iff c _).1 (h.isPositive.point_mem i q) e he).lt_of_ne fun e0 =>
      hq (Or.inl ⟨e, he, (h.onEdge_rim_iff i q he).2 e0.symm⟩), fun k hk => ?_⟩
  exact hq (Or.inr ⟨k, (h.onEdge_slit_iff i q k).1.2 ((mem_slit_iff c k _).1 hk)⟩)

/-- **A point of a triangle off the boundary goes to the book point of its straight point.** -/
theorem lift_eq_bookPoint {tri : Fin N → Fin 3 → Vertex n} (h : Triangulates c tri)
    {i : Fin N} {q : stdSimplex ℝ (Fin 3)} (hq : ¬ IsBound tri i q) :
    Model.lift c tri i q = bookPoint c (point (position c) tri i q) := by
  rw [Model.lift, bookPoint, push_eq_of_mem h.isCentres (point_mem_straightDomain h hq)]

/-- The numbering of the centres does not matter. -/
theorem straightDomain_comp (c : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    straightDomain (c ∘ σ) = straightDomain c := by
  ext z
  simp only [straightDomain, mem_ofPred_eq, mem_slit_iff, Function.comp_apply]
  exact and_congr_right fun _ =>
    ⟨fun h k => by simpa using h (σ.symm k), fun h k => h (σ k)⟩

/-- The numbering of the centres does not matter for the book point. -/
theorem bookPoint_comp (c : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (z : ℂ) :
    bookPoint (c ∘ σ) z = bookPoint c z := by
  simp only [bookPoint, push, Function.comp_apply]
  rw [Equiv.sum_comp σ fun k => (opened true (frame (c k) z) - (frame (c k) z).im) •
    (Complex.I * slitDir)]

/-- The straight page moves continuously. -/
theorem eventually_mem_straightDomain {T : Type*} [TopologicalSpace T] {c : T → Fin n → ℂ}
    {z : T → ℂ} {t : T} (hc : ContinuousAt c t) (hz : ContinuousAt z t)
    (h : z t ∈ straightDomain (c t)) : ∀ᶠ s in 𝓝 t, z s ∈ straightDomain (c s) := by
  simp only [straightDomain, mem_ofPred_eq, eventually_and, eventually_all]
  refine ⟨(((isSize_hexSize n).continuous.continuousAt).comp
    (hz.sub continuousAt_const)).eventually_lt continuousAt_const h.1, fun k => ?_⟩
  have hf : ContinuousAt (fun s => frame (c s k) (z s)) t :=
    (hz.sub ((continuous_apply k).continuousAt.comp hc)).div_const _
  have hk := h.2 k
  simp only [mem_slit_iff, not_and_or, not_le] at hk ⊢
  rcases hk with hk | hk
  · filter_upwards [(Complex.continuous_im.continuousAt.comp hf).eventually_ne hk] with s hs
    exact Or.inl hs
  · filter_upwards [((Complex.continuous_re.continuousAt.comp hf).abs).eventually_const_lt hk]
      with s hs
    exact Or.inr hs

/-- An opened point stays inside the hexagon. -/
theorem hexSize_push_lt_one (hc : IsCentres c) (hz : z ∈ straightDomain c) :
    hexSize n (push c (fun _ => true) z - mid n) < 1 := by
  by_cases h : ∃ k, ‖z - c k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := h
    obtain ⟨h₁, h₂⟩ := Triangulates.mem_hexagon_of_near hc (norm_push_sub_lt hc (fun _ => true) hk).le
    exact h₁.lt_of_ne h₂
  · push Not at h
    rw [push_of_far _ h]
    exact hz.1

/-- **The book point is smooth in the centres and the straight point together.** -/
theorem contDiffAt_bookPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → Fin n → ℂ} {z : E → ℂ} {x : E} (hc : ∀ k, ContDiffAt ℝ ∞ (fun y => c y k) x)
    (hz : ContDiffAt ℝ ∞ z x) (hcx : IsCentres (c x)) (h : z x ∈ straightDomain (c x)) :
    ContDiffAt ℝ ∞ (fun y => bookPoint (c y) (z y)) x := by
  refine (contDiffAt_straighten n (hexSize_push_lt_one hcx h)).1.comp x
    (hz.add (ContDiffAt.sum fun k _ => ?_))
  have hf : ContDiffAt ℝ ∞ (fun y => frame (c y k) (z y)) x :=
    (hz.sub (hc k)).div_const slitDir
  exact (((Complex.imCLM.contDiff.contDiffAt.comp x
    ((contDiffAt_opened true (abs_re_gt_of_mem h k)).1.comp x hf)).sub
      (Complex.imCLM.contDiff.contDiffAt.comp x hf))).smul
      (contDiffAt_const (c := Complex.I * slitDir))

/-- **The book point preserves orientation.** -/
theorem det_fderiv_bookPoint_pos (hc : IsCentres c) (hz : z ∈ straightDomain c) :
    0 < (fderiv ℝ (bookPoint c) z).det := by
  obtain ⟨h₁, h₂⟩ := contDiffAt_push hc (fun _ => true) (abs_re_gt_of_mem hz)
  obtain ⟨g₁, g₂⟩ := contDiffAt_straighten n (hexSize_push_lt_one hc hz)
  rw [show bookPoint c = straighten n ∘ push c (fun _ => true) from rfl,
    fderiv_comp z (g₁.differentiableAt (by simp)) (h₁.differentiableAt (by simp)), det_comp]
  exact mul_pos g₂ h₂

/-- A book point is inside the disc and outside the holes. -/
theorem bookPoint_mem (hc : IsCentres c) (hz : z ∈ straightDomain c) :
    ‖bookPoint c z + 9‖ < (n : ℝ) + 9 ∧ ∀ k, 1 / 20 < ‖bookPoint c z - c k‖ := by
  refine ⟨norm_straighten_add_nine_lt n (hexSize_push_lt_one hc hz), fun k => ?_⟩
  rcases norm_straighten_sub hc k (push c (fun _ => true) z) with e | e
  · rw [bookPoint, e]
    exact (norm_push_sub hc _ z k).1.lt_of_ne' fun e' =>
      ((norm_push_sub hc _ z k).2.1 e').2.not_gt
        (abs_re_gt_of_mem hz k ((norm_push_sub hc _ z k).2.1 e').1)
  · exact lt_trans (by norm_num) e.1

/-- The point of the page of a straight point at a depth. -/
def pagePoint (w : List (Fin (n - 1) × Bool)) (s : ℝ) (z : ℂ) : ℂ :=
  turnInv w s (bookPoint (centres w s) z)

variable {w : List (Fin (n - 1) × Bool)} {s : ℝ}

/-- **The points of the straight page go inside the page.** -/
theorem pagePoint_mem (hz : z ∈ straightDomain (centres w s)) :
    pagePoint w s z ∈ pageInterior n := by
  obtain ⟨h₁, h₂⟩ := bookPoint_mem (isCentres_strand w s) hz
  refine ⟨?_, fun k => lt_of_not_ge fun hle => ?_⟩
  · refine (norm_turn_add_nine_lt_iff (w := w) (q := pagePoint w s z) s).1 ?_
    rwa [pagePoint, turn_turnInv]
  · rcases hle.lt_or_eq with hlt | heq
    · exact (h₂ k).not_gt ((norm_turnInv_sub w s _ k (by norm_num)).1 hlt)
    · exact (h₂ k).ne' ((norm_turnInv_sub w s _ k (by norm_num)).2 heq)

/-- **The point of the page is smooth in the depth and the straight point together.** -/
theorem contDiffAt_pagePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : E → ℝ} {z : E → ℂ} {x : E} (hd : ContDiffAt ℝ ∞ d x) (hz : ContDiffAt ℝ ∞ z x)
    (h : z x ∈ straightDomain (centres w (d x))) :
    ContDiffAt ℝ ∞ (fun y => pagePoint w (d y) (z y)) x :=
  (contDiff_turnInv w (E := ℂ × ℝ) contDiff_snd contDiff_fst).contDiffAt.comp x
    ((contDiffAt_bookPoint (fun k => (Braid.contDiff_strand w k).contDiffAt.comp x hd) hz
      (isCentres_strand w _) h).prodMk hd)

/-- **At one depth the point of the page preserves orientation.** -/
theorem det_fderiv_pagePoint_pos (hz : z ∈ straightDomain (centres w s)) :
    0 < (fderiv ℝ (pagePoint w s) z).det := by
  have hT : ContDiff ℝ ∞ (turn w s) :=
    contDiff_turn w (E := ℂ) (s := fun _ => s) (f := fun y => y) contDiff_const contDiff_id
  have hT' : ContDiff ℝ ∞ (turnInv w s) :=
    contDiff_turnInv w (E := ℂ) (s := fun _ => s) (f := fun y => y) contDiff_const contDiff_id
  have hinv : ∀ a, 0 < (fderiv ℝ (turnInv w s) a).det := fun a => by
    have h := (contDiffAt_inverse (a := turnInv w s a) hT.contDiffAt (det_fderiv_turn_pos w s _)
      univ_mem fun x _ => turnInv_turn w s x).2
    rwa [turn_turnInv] at h
  have hB : ContDiffAt ℝ ∞ (bookPoint (centres w s)) z :=
    contDiffAt_bookPoint (c := fun _ => centres w s) (z := fun y => y)
      (fun _ => contDiffAt_const) contDiffAt_id (isCentres_strand w s) hz
  show 0 < (fderiv ℝ (turnInv w s ∘ bookPoint (centres w s)) z).det
  rw [fderiv_comp z (hT'.differentiable (by simp) _) (hB.differentiableAt (by simp)), det_comp]
  exact mul_pos (hinv _) (det_fderiv_bookPoint_pos (isCentres_strand w s) hz)

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
