/-
The cylinder over the disc, placed over the holes of a picture.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Placing
import Canon.Lemmas.BarNatan.Underlying.Surface

/-!
# The cylinder over a hole of a picture

A placed surface consists of the walls over the strands and of the images of the surfaces in the
holes under the maps that place the cylinder over the disc over a hole.

## Main definitions and results

* `RefinedNotions.ArcPicture.place`: the cylinder over the disc is placed over a hole.
* `RefinedNotions.ArcPicture.surface_eq`: placed surfaces.
-/

open Set Metric Function BarNatan CylinderCobordism Underlying

noncomputable section

namespace RefinedNotions.ArcPicture

/-- A continuous inverse of `shrink` on the unit disc. -/
def expand : ℂ → ℂ := isCollapse_shrink.exists_section.choose

/-- The inverse of `shrink` is continuous. -/
theorem continuousOn_expand : ContinuousOn expand (closedBall 0 1) :=
  range_shrink ▸ isCollapse_shrink.exists_section.choose_spec.1

/-- The inverse of `shrink` takes its values in the disc of radius `2`. -/
theorem expand_spec {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖expand z‖ ≤ 2 ∧ shrink (expand z) = z := by
  obtain ⟨w, -, rfl⟩ := exists_shrink_eq hz
  have h := isCollapse_shrink.exists_section.choose_spec.2 w
  exact ⟨mem_closedBall_zero_iff.1 h.1, h.2⟩

/-- The inverse of `shrink` on the disc of radius `2`. -/
theorem expand_shrink {w : ℂ} (hw : ‖w‖ ≤ 2) : expand (shrink w) = w :=
  have h := expand_spec (norm_shrink_le w)
  shrink_injOn (mem_closedBall_zero_iff.2 h.1) (mem_closedBall_zero_iff.2 hw) h.2

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)

/-- The cylinder over the disc is placed over the hole `i`. -/
def place (i : Fin d) (q : ℂ × ℝ) : ℂ × ℝ := (P.hole i (expand q.1), q.2)

/-- The cylinder over the hole `i` is taken back. -/
def unplace (i : Fin d) (q : ℂ × ℝ) : ℂ × ℝ := (shrink (P.coord i q.1), q.2)

/-- Placing the cylinder is continuous. -/
theorem continuousOn_place (i : Fin d) : ContinuousOn (P.place i) solidCylinder :=
  ((P.contDiff_hole i).continuous.comp_continuousOn (continuousOn_expand.comp continuousOn_fst
    fun _ hq => hq.1)).prodMk continuousOn_snd

/-- Taking the cylinder back is continuous. -/
theorem continuous_unplace (i : Fin d) : Continuous (P.unplace i) :=
  (contDiff_shrink.continuous.comp ((P.contDiff_coord i).continuous.comp continuous_fst)).prodMk
    continuous_snd

/-- The placed cylinder is taken back to the cylinder. -/
theorem unplace_place (i : Fin d) {q : ℂ × ℝ} (hq : q ∈ solidCylinder) :
    P.unplace i (P.place i q) = q :=
  Prod.ext (by simp [unplace, place, (expand_spec (mem_closedBall_zero_iff.1 hq.1)).2]) rfl

/-- Placing the cylinder is injective. -/
theorem injOn_place (i : Fin d) : InjOn (P.place i) solidCylinder := fun q hq q' hq' h => by
  rw [← P.unplace_place i hq, h, P.unplace_place i hq']

/-- Placing a part of the cylinder and taking it back are inverse to each other. -/
theorem invOn_unplace (i : Fin d) {A : Set (ℂ × ℝ)} (hA : A ⊆ solidCylinder) :
    InvOn (P.unplace i) (P.place i) A (P.place i '' A) :=
  ⟨fun q hq => P.unplace_place i (hA hq), by
    rintro _ ⟨q, hq, rfl⟩
    rw [P.unplace_place i (hA hq)]⟩

/-- A part of the cylinder is homeomorphic to the placed part. -/
theorem nonempty_homeomorph_place (i : Fin d) {A : Set (ℂ × ℝ)} (hA : A ⊆ solidCylinder) :
    Nonempty (A ≃ₜ ↥(P.place i '' A)) :=
  nonempty_homeomorph_image ((P.continuousOn_place i).mono hA) (P.continuous_unplace i).continuousOn
    (mapsTo_image _ _) (P.invOn_unplace i hA) subset_rfl

/-- Cylinders over different holes are disjoint. -/
theorem eq_of_place_eq {i j : Fin d} {q q' : ℂ × ℝ} (hq : q ∈ solidCylinder)
    (hq' : q' ∈ solidCylinder) (h : P.place i q = P.place j q') : i = j ∧ q = q' := by
  have h2 := fun {q : ℂ × ℝ} (hq : q ∈ solidCylinder) =>
    (expand_spec (mem_closedBall_zero_iff.1 hq.1)).1.trans (show (2 : ℝ) ≤ 3 by norm_num)
  obtain rfl := P.eq_of_hole_eq (h2 hq) (h2 hq') (congrArg Prod.fst h)
  exact ⟨rfl, P.injOn_place i hq hq' h⟩

/-- The vertical lines over the marked points. -/
theorem place_markedPoint (i : Fin d) (j : Fin (ks i)) (t : ℝ) :
    P.place i (markedPoint (ks i) j, t) = (P.point (Sum.inr ⟨i, j⟩), t) := by
  have h : ‖(2 * markedPoint (ks i) j : ℂ)‖ = 2 := by simp [norm_markedPoint]
  have h1 : shrink (2 * markedPoint (ks i) j) = markedPoint (ks i) j := by
    rw [shrink_of_ge h.ge, h, Complex.real_smul]
    push_cast
    ring
  refine Prod.ext ?_ rfl
  show P.hole i (expand (markedPoint (ks i) j)) = P.hole i (2 * markedPoint (ks i) j)
  rw [← h1, expand_shrink h.le, h1]

/-- The marked points of the holes are different. -/
theorem point_inr_injective : Injective fun y : Σ i, Fin (ks i) => P.point (Sum.inr y) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hm : ∀ i j, ((markedPoint (ks i) j, 0) : ℂ × ℝ) ∈ solidCylinder := fun i j =>
    ⟨mem_closedBall_zero_iff.2 (norm_markedPoint j).le, by simp⟩
  obtain ⟨rfl, h⟩ := P.eq_of_place_eq (hm i j) (hm i' j') (by
    rw [place_markedPoint, place_markedPoint]
    exact Prod.ext h rfl)
  rw [injective_of_strictMono_arg (strictMono_arg_markedPoint _) (congrArg Prod.fst h)]

/-- **The cylinder over a hole meets the strands** in the marked points. -/
theorem exists_eq_of_place_mem_strands {i : Fin d} {q : ℂ × ℝ} (hq : q ∈ solidCylinder)
    (h : (P.place i q).1 ∈ P.strands) : ∃ j, q = (markedPoint (ks i) j, q.2) := by
  obtain ⟨h2, h1⟩ := expand_spec (mem_closedBall_zero_iff.1 hq.1)
  have h3 := (P.hole_mem_strands_iff i (h2.trans (by norm_num))).1 h
  obtain ⟨j, hj⟩ := (mem_spokes_iff (two_le_norm_of_mem_spokes h3)).1 h3
  exact ⟨j, Prod.ext (h1.symm.trans hj.symm) rfl⟩

/-- A placed surface consists of the walls over the strands and of the surfaces in the holes. -/
theorem surface_eq {C : Fin d → Set (ℂ × ℝ)} (hC : ∀ i, C i ⊆ solidCylinder) :
    P.surface C = P.strands ×ˢ Icc 0 1 ∪ ⋃ i, P.place i '' C i := by
  refine congrArg (_ ∪ ·) (iUnion_congr fun i => Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨w, t⟩, ⟨⟨hw, -⟩, h⟩, rfl⟩
    exact ⟨_, h, Prod.ext (congrArg (P.hole i) (expand_shrink (mem_closedBall_zero_iff.1 hw))) rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h2, h1⟩ := expand_spec (mem_closedBall_zero_iff.1 (hC i hq).1)
    exact ⟨(expand q.1, q.2), ⟨⟨mem_closedBall_zero_iff.2 h2, mem_univ _⟩,
      mem_preimage.2 (mem_of_eq_of_mem (Prod.ext h1 rfl) hq)⟩, rfl⟩

end RefinedNotions.ArcPicture
