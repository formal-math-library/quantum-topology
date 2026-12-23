/-
A monogon at a marked point is a reducible component.
-/
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.ClosedPart
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.Smoothing
import Canon.Lemmas.CurveDiagram.RimPoint

/-!
# Monogons

On a Hausdorff surface, let a curve diagram show a monogon in a disc, with its marked point on the
rim of the disc. Other arcs may end at the marked point from outside. Then the monogon is the image
of one component, no crossing lies on it, and it is the rim of a disc with one marked point
(`exists_isReducibleComponent_of_monogon`).
-/

open Set Topology CurveDiagram

namespace ComplementaryLemmas.CurveBranches

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D : CurveDiagram I S P}
  {e : Metric.closedBall (0 : ℂ) 1 → S}

/-- The point `(1 + w) / 2` of the monogon, for a point `w` of the unit circle. -/
noncomputable def monogonPoint (w : Circle) : Metric.closedBall (0 : ℂ) 1 :=
  rimPoint (c₀ := 2⁻¹) (by norm_num) (1, w)

theorem coe_monogonPoint (w : Circle) : (monogonPoint w : ℂ) = 2⁻¹ + 2⁻¹ * (w : ℂ) := by
  simp [monogonPoint, coe_rimPoint]

theorem continuous_monogonPoint : Continuous monogonPoint :=
  (continuous_rimPoint _).comp (by fun_prop)

theorem monogonPoint_mem (w : Circle) : (monogonPoint w : ℂ) ∈ monogonPicture := by
  simp [monogonPicture, coe_monogonPoint, Circle.norm_coe]

theorem exists_monogonPoint_eq {z : Metric.closedBall (0 : ℂ) 1} (hz : ↑z ∈ monogonPicture) :
    ∃ w, monogonPoint w = z := by
  have hz' : ‖2 * ((z : ℂ) - 2⁻¹)‖ = 1 := by
    rw [norm_mul, show ‖(z : ℂ) - 2⁻¹‖ = 2⁻¹ from hz, Complex.norm_two]
    norm_num
  obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = 2 * (z - 2⁻¹) :=
    ⟨⟨_, mem_sphere_zero_iff_norm.2 hz'⟩, rfl⟩
  refine ⟨w, Subtype.ext ?_⟩
  rw [coe_monogonPoint, hw]
  ring

theorem norm_monogonPoint_lt {w : Circle} (hw : w ≠ 1) : ‖(monogonPoint w : ℂ)‖ < 1 := by
  rw [coe_monogonPoint]
  exact norm_half_add_half_mul_lt hw

theorem coe_monogonPoint_one : (monogonPoint 1 : ℂ) = 1 := by
  rw [coe_monogonPoint, Circle.coe_one]
  norm_num

theorem monogonPoint_ne_one {w : Circle} (hw : w ≠ 1) : (monogonPoint w : ℂ) ≠ 1 := fun h ↦ by
  have h1 := norm_monogonPoint_lt hw
  rw [h, norm_one] at h1
  exact lt_irrefl _ h1

/-- The points of the monogon other than the marked point are not marked. -/
theorem notMem_marks_monogonPoint (h : D.IsPictureIn e {1} monogonPicture) {w : Circle}
    (hw : w ≠ 1) : e (monogonPoint w) ∉ (P : Set S) := fun hP ↦ by
  have h1 : e (monogonPoint w) ∈ ↑P ∩ range e := ⟨hP, mem_range_self _⟩
  rw [h.2.1] at h1
  obtain ⟨z, hz, hzw⟩ := h1
  exact monogonPoint_ne_one hw (h.1.injective hzw ▸ hz)

/-- There is no crossing on a monogon. -/
theorem notMem_cross_monogonPoint [T2Space S] (h : D.IsPictureIn e {1} monogonPicture) {w : Circle}
    (hw : w ≠ 1) : e (monogonPoint w) ∉ D.cross := by
  have hm : ‖(monogonPoint w : ℂ) - 2⁻¹‖ = 2⁻¹ := monogonPoint_mem w
  rw [← discExt_coe e]
  refine notMem_cross_of_circle h (c := 2⁻¹) (fun h1 ↦ ?_) (norm_monogonPoint_lt hw)
    (monogonPoint_ne_one hw) Filter.univ_mem fun v _ _ ↦ ?_
  · rw [h1, sub_self, norm_zero] at hm
    norm_num at hm
  · rw [hm]
    rfl

/-- **A monogon is a reducible component.** If a curve diagram on a Hausdorff surface shows a
monogon at a marked point, then the monogon is a reducible component of the diagram. -/
theorem exists_isReducibleComponent_of_monogon [T2Space S]
    (h : D.IsPictureIn e {1} monogonPicture) : ∃ c, D.IsReducibleComponent c := by
  have hV : IsOpen (e '' {z | ‖(z : ℂ)‖ < 1}) := by
    simpa using isOpen_image_disc (I := I) h.1 isOpen_univ
  have hcont : Continuous fun w ↦ e (monogonPoint w) :=
    h.1.continuous.comp continuous_monogonPoint
  set C := range fun w ↦ e (monogonPoint w)
  have hone : e (monogonPoint 1) ∈ (P : Set S) := by
    have h1 : e (monogonPoint 1) ∈ e '' {z | ↑z ∈ ({1} : Set ℂ)} :=
      mem_image_of_mem e coe_monogonPoint_one
    rw [← h.2.1] at h1
    exact h1.1
  have hCP : C \ P = (fun w ↦ e (monogonPoint w)) '' {1}ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨w, rfl⟩, hw⟩
      exact ⟨w, fun h1 ↦ hw (by rw [show w = 1 from h1]; exact hone), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨mem_range_self w, notMem_marks_monogonPoint h hw⟩
  have hCcl : C ⊆ closure (C \ P) := by
    rw [hCP]
    refine Subset.trans ?_ (image_closure_subset_closure_image hcont)
    rw [dense_compl_one.closure_eq, image_univ]
  have hCV : C \ P ⊆ D.support ∩ e '' {z | ‖(z : ℂ)‖ < 1} := by
    rw [hCP, h.2.2]
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, ⟨norm_monogonPoint_lt hw, monogonPoint_mem w⟩, rfl⟩
  have hCD : C ⊆ D.support := hCcl.trans
    (closure_minimal (hCV.trans inter_subset_left) (isClosed_support D))
  have hcross : Disjoint C D.cross := by
    refine disjoint_left.2 ?_
    rintro _ ⟨w, rfl⟩ hw
    by_cases hw1 : w = 1
    · exact notMem_marks_of_mem_cross hw (hw1 ▸ hone)
    · exact notMem_cross_monogonPoint h hw1 hw
  have hout : C ∩ (D.support \ e '' {z | ‖(z : ℂ)‖ < 1}) ⊆ P := fun y hy ↦ by
    by_contra hyP
    exact hy.2.2 (hCV ⟨hy.1, hyP⟩).2
  have hunion : D.support \ e '' {z | ‖(z : ℂ)‖ < 1} ∪ C = D.support := by
    refine Subset.antisymm (union_subset sdiff_subset hCD) fun y hy ↦ ?_
    by_cases hyV : y ∈ e '' {z | ‖(z : ℂ)‖ < 1}
    · have h1 : y ∈ D.support ∩ e '' {z | ‖(z : ℂ)‖ < 1} := ⟨hy, hyV⟩
      rw [h.2.2] at h1
      obtain ⟨z, ⟨-, hz⟩, rfl⟩ := h1
      obtain ⟨w, rfl⟩ := exists_monogonPoint_eq hz
      exact Or.inr (mem_range_self w)
    · exact Or.inl ⟨hy, hyV⟩
  obtain ⟨c, hc⟩ := exists_image_eq hcross (isCompact_range hcont).isClosed
    ((isClosed_support D).sdiff hV) hunion hout
    (hCP ▸ (Circle.isPathConnected_compl_singleton 1).isConnected.image _ hcont.continuousOn) hCcl
  let g : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 := fun z ↦ ⟨2⁻¹ + 2⁻¹ * z, by
    have h1 := norm_add_le (2⁻¹ : ℂ) (2⁻¹ * z)
    rw [norm_mul, norm_inv, Complex.norm_two] at h1
    rw [mem_closedBall_zero_iff]
    linarith [mem_closedBall_zero_iff.1 z.2]⟩
  have hg : IsEmbedding g := by
    refine (Continuous.isClosedEmbedding (by fun_prop) fun z w hzw ↦ ?_).isEmbedding
    exact Subtype.ext (mul_left_cancel₀ (by norm_num) (add_left_cancel (congrArg Subtype.val hzw)))
  refine ⟨c, hc ▸ hcross, e ∘ g, h.1.comp hg, ?_, ?_⟩
  · rw [hc]
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨⟨w, mem_closedBall_zero_iff.2 w.norm_coe.le⟩, w.norm_coe,
        congrArg e (Subtype.ext (coe_monogonPoint w).symm)⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = z := ⟨⟨_, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
      refine ⟨w, congrArg e (Subtype.ext ?_)⟩
      rw [coe_monogonPoint, hw]
  · refine Subsingleton.anti ?_ (inter_subset_inter_right _ (range_comp_subset_range g e))
    rw [h.2.1]
    exact (subsingleton_singleton.preimage Subtype.val_injective).image e

end ComplementaryLemmas.CurveBranches
