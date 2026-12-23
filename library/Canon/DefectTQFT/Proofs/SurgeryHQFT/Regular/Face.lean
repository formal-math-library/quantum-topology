/-
Tetrahedra of a system in coordinates near the barycentres of their faces.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Legs
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Coordinates near the barycentre of a face

The affine position on a face and the depth under it are affine coordinates of space; near the
barycentre the half space of non-negative depth lies in the tetrahedron and only the plane meets
its boundary.  So two points of a system in these coordinates agree only by the gluing.

## Main definitions

* `DefectTQFT.TetraSystem.faceDiffeo`: the coordinates as a diffeomorphism of space.
* `DefectTQFT.TetraSystem.faceMap`: a tetrahedron read in them.

## Main results

* `DefectTQFT.TetraSystem.eq_of_chart_eq_chart`: points meet only by the gluing.
* `DefectTQFT.TetraSystem.continuousOn_sew`, `DefectTQFT.TetraSystem.injOn_sew`: the sewn chart.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT

namespace DualModel

theorem bary_injective : Injective bary := fun p q h => by
  rw [← sum_bary_smul_vertex p, h, sum_bary_smul_vertex]

theorem contDiff_bary_apply (i : Fin 4) : ContDiff ℝ ∞ fun p => bary p i := by
  fin_cases i <;> simp [bary] <;> fun_prop

theorem continuous_bary : Continuous bary :=
  continuous_pi fun i => (contDiff_bary_apply i).continuous

/-- The model tetrahedron without its edges. -/
def openStar : Set (ℝ × ℝ × ℝ) :=
  {p | bary p ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i j, bary p i = 0 → bary p j = 0 → i = j}

theorem openTetrahedron_subset_openStar : openTetrahedron ⊆ openStar := fun p hp =>
  ⟨⟨fun i => (hp i).le, sum_bary p⟩, fun i _ hi => absurd hi (hp i).ne'⟩

end DualModel

namespace TetraSystem

theorem bary_inward (j : Fin 4) (w : ℝ × ℝ × ℝ) :
    DualModel.bary (inward j w.1 w.2.1 w.2.2) =
      Fin.insertNth (α := fun _ => ℝ) j (w.2.2 / 4)
        (fun m => faceWeights w.1 w.2.1 m - w.2.2 / 12) := by
  have h : ∀ i, DualModel.bary (inward j w.1 w.2.1 w.2.2) i =
      DualModel.bary (inward j w.1 w.2.1 0) i -
        w.2.2 * (DualModel.bary (DualModel.leg j 1) i - 1 / 4) := fun i => by
    simp only [inward, zero_smul, sub_zero]
    fin_cases i <;> simp [DualModel.bary] <;> ring
  funext i
  rw [h, bary_inward_face, bary_leg_one]
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
  · simp only [Fin.insertNth_apply_same]
    ring
  · simp only [Fin.insertNth_apply_succAbove]
    ring

/-- The coordinates at the face opposite `j`, as a diffeomorphism of space. -/
def faceDiffeo (j : Fin 4) : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun w := inward j w.1 w.2.1 w.2.2
  invFun p := (DualModel.bary p (j.succAbove 0) + DualModel.bary p j / 3 - 1 / 3,
    DualModel.bary p (j.succAbove 1) + DualModel.bary p j / 3 - 1 / 3, 4 * DualModel.bary p j)
  left_inv w := by
    dsimp only
    rw [bary_inward]
    simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, faceWeights]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  right_inv p := by
    apply DualModel.bary_injective
    dsimp only
    refine (bary_inward j (_, _, _)).trans ?_
    dsimp only
    funext i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
    · simp only [Fin.insertNth_apply_same]
      ring
    · simp only [Fin.insertNth_apply_succAbove]
      have h := DualModel.sum_bary p
      rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_three] at h
      fin_cases m <;> simp [faceWeights] <;> linarith
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    show ContDiff ℝ ∞ fun w : (ℝ × ℝ × ℝ) => inward j w.1 w.2.1 w.2.2
    unfold inward
    fun_prop
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    have h₀ := DualModel.contDiff_bary_apply (j.succAbove 0)
    have h₁ := DualModel.contDiff_bary_apply (j.succAbove 1)
    have h₂ := DualModel.contDiff_bary_apply j
    exact ((h₀.add (h₂.div_const 3)).sub contDiff_const).prodMk
      (((h₁.add (h₂.div_const 3)).sub contDiff_const).prodMk (contDiff_const.mul h₂))

theorem faceDiffeo_apply (j : Fin 4) (w : ℝ × ℝ × ℝ) :
    faceDiffeo j w = inward j w.1 w.2.1 w.2.2 :=
  rfl

theorem bary_faceDiffeo_self (j : Fin 4) (w : ℝ × ℝ × ℝ) :
    DualModel.bary (faceDiffeo j w) j = w.2.2 / 4 := by
  rw [faceDiffeo_apply, bary_inward, Fin.insertNth_apply_same]

theorem bary_faceDiffeo_succAbove (j : Fin 4) (w : ℝ × ℝ × ℝ) (m : Fin 3) :
    DualModel.bary (faceDiffeo j w) (j.succAbove m) =
      faceWeights w.1 w.2.1 m - w.2.2 / 12 := by
  rw [faceDiffeo_apply, bary_inward, Fin.insertNth_apply_succAbove]

theorem bary_faceDiffeo_succAbove_pos (j : Fin 4) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12))
    (m : Fin 3) : 0 < DualModel.bary (faceDiffeo j w) (j.succAbove m) := by
  rw [bary_faceDiffeo_succAbove]
  simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt] at hw
  fin_cases m <;> simp [faceWeights] <;> linarith

/-- Near the barycentre the points of non-negative depth are in the tetrahedron, off its edges. -/
theorem faceDiffeo_mem_openStar (j : Fin 4) {w : ℝ × ℝ × ℝ} (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12))
    (h : 0 ≤ w.2.2) : faceDiffeo j w ∈ DualModel.openStar := by
  have key : ∀ i, DualModel.bary (faceDiffeo j w) i = 0 → i = j := fun i hi => by
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
    · rfl
    · exact absurd hi (bary_faceDiffeo_succAbove_pos j hw m).ne'
  refine ⟨⟨fun i => ?_, DualModel.sum_bary _⟩, fun i i' hi hi' =>
    (key i hi).trans (key i' hi').symm⟩
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
  · rw [bary_faceDiffeo_self]
    linarith
  · exact (bary_faceDiffeo_succAbove_pos j hw m).le

/-- Near the barycentre the points of positive depth are inside the tetrahedron. -/
theorem faceDiffeo_mem_openTetrahedron (j : Fin 4) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12))
    (h : 0 < w.2.2) : faceDiffeo j w ∈ DualModel.openTetrahedron := fun i => by
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
  · rw [bary_faceDiffeo_self]
    linarith
  · exact bary_faceDiffeo_succAbove_pos j hw m

theorem eq_of_bary_faceDiffeo_eq_zero {j i : Fin 4} {w : ℝ × ℝ × ℝ}
    (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12))
    (hi : DualModel.bary (faceDiffeo j w) i = 0) : i = j ∧ w.2.2 = 0 := by
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
  · rw [bary_faceDiffeo_self] at hi
    exact ⟨rfl, by linarith⟩
  · exact absurd hi (bary_faceDiffeo_succAbove_pos j hw m).ne'

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

theorem continuousOn_chart (t : Fin T.card) :
    ContinuousOn (T.chart t) {p | DualModel.bary p ∈ stdSimplex ℝ (Fin 4)} := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((T.cell t).continuous.comp ((DualModel.continuous_bary.comp
    continuous_subtype_val).subtype_mk fun q => q.2)).congr fun q => (T.chart_of_mem q.2).symm

theorem card_bary_zero_le {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.openStar) :
    (Finset.univ.filter fun i => (⟨_, hp.1⟩ : stdSimplex ℝ (Fin 4)) i = 0).card ≤ 1 :=
  Finset.card_le_one.2 fun i hi j hj =>
    hp.2 i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2

/-- A point off the edges meets another point only by the gluing of two faces. -/
theorem eq_of_chart_eq_chart {t t' : Fin T.card} {p p' : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.openStar)
    (hp' : DualModel.bary p' ∈ stdSimplex ℝ (Fin 4)) (h : T.chart t p = T.chart t' p') :
    (t = t' ∧ p = p') ∨ ∃ j j', T.mate (t, j) = some (t', j') ∧ DualModel.bary p j = 0 ∧
      DualModel.bary p' j' = 0 ∧
        ∀ i, DualModel.bary p (j.succAbove i) = DualModel.bary p' (j'.succAbove i) := by
  rw [T.chart_of_mem hp.1, T.chart_of_mem hp'] at h
  rcases T.cell_injective t t' _ ⟨_, hp'⟩ (card_bary_zero_le hp) h with ⟨e, e'⟩ | h'
  · exact Or.inl ⟨e, DualModel.bary_injective (congrArg Subtype.val e')⟩
  · exact Or.inr h'

theorem injOn_chart (t : Fin T.card) : InjOn (T.chart t) DualModel.openTetrahedron :=
  fun p hp q hq h => by
    rcases T.eq_of_chart_eq_chart (DualModel.openTetrahedron_subset_openStar hp)
      (openTetrahedron_mem_stdSimplex hq) h with ⟨-, e⟩ | ⟨j, -, -, hj, -⟩
    · exact e
    · exact absurd hj (hp j).ne'

/-- A point off the edges is on the boundary exactly on a free face. -/
theorem chart_mem_iff {t : Fin T.card} {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.openStar) :
    T.chart t p ∈ B ↔ ∃ j, DualModel.bary p j = 0 ∧ T.mate (t, j) = none := by
  rw [T.chart_of_mem hp.1]
  exact T.mem_boundary t ⟨_, hp.1⟩ (card_bary_zero_le hp)

/-- A tetrahedron in the coordinates at one of its faces. -/
def faceMap (a : Fin T.card × Fin 4) (w : ℝ × ℝ × ℝ) : W :=
  T.chart a.1 (faceDiffeo a.2 w)

theorem continuousOn_faceMap (a : Fin T.card × Fin 4) :
    ContinuousOn (T.faceMap a) (ball 0 (1 / 12) ∩ {w | 0 ≤ w.2.2}) :=
  (T.continuousOn_chart a.1).comp (faceDiffeo a.2).continuous.continuousOn
    fun _ hw => (faceDiffeo_mem_openStar a.2 hw.1 hw.2).1

/-- Two points near barycentres of faces meet only by the gluing. -/
theorem eq_of_faceMap_eq {a b : Fin T.card × Fin 4} {w w' : ℝ × ℝ × ℝ}
    (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12)) (h0 : 0 ≤ w.2.2)
    (hw' : w' ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12))
    (h0' : 0 ≤ w'.2.2) (h : T.faceMap a w = T.faceMap b w') :
    (a.1 = b.1 ∧ faceDiffeo a.2 w = faceDiffeo b.2 w') ∨
      (T.mate a = some b ∧ w = w' ∧ w.2.2 = 0) := by
  rcases T.eq_of_chart_eq_chart (faceDiffeo_mem_openStar a.2 hw h0)
    (faceDiffeo_mem_openStar b.2 hw' h0').1 h with h | ⟨j, j', hm, hj, hj', hc⟩
  · exact Or.inl h
  obtain ⟨rfl, hs⟩ := eq_of_bary_faceDiffeo_eq_zero hw hj
  obtain ⟨rfl, hs'⟩ := eq_of_bary_faceDiffeo_eq_zero hw' hj'
  have h₀ := hc 0
  have h₁ := hc 1
  simp only [bary_faceDiffeo_succAbove, faceWeights, hs, hs'] at h₀ h₁
  simp at h₀ h₁
  exact Or.inr ⟨hm, Prod.ext h₀ (Prod.ext h₁ (hs.trans hs'.symm)), hs⟩

theorem injOn_faceMap (a : Fin T.card × Fin 4) :
    InjOn (T.faceMap a) (ball 0 (1 / 12) ∩ {w | 0 ≤ w.2.2}) := fun w hw w' hw' h => by
  rcases T.eq_of_faceMap_eq hw.1 hw.2 hw'.1 hw'.2 h with ⟨-, e⟩ | ⟨-, e, -⟩
  · exact (faceDiffeo a.2).injective e
  · exact e

theorem sew_of_le (a b : Fin T.card × Fin 4) {w : ℝ × ℝ × ℝ} (h : w.2.2 ≤ 0) :
    T.sew a b w = T.faceMap a (w.1, w.2.1, -w.2.2) :=
  if_pos h

theorem sew_of_lt (a b : Fin T.card × Fin 4) {w : ℝ × ℝ × ℝ} (h : 0 < w.2.2) :
    T.sew a b w = T.faceMap b w :=
  if_neg (not_le.2 h)

theorem reflect_mem_ball {w : ℝ × ℝ × ℝ} (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12)) :
    (w.1, w.2.1, -w.2.2) ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12) := by
  simpa [mem_ball_zero_iff, Prod.norm_def] using hw

variable {T}

theorem faceMap_mate {a b : Fin T.card × Fin 4} (h : T.mate a = some b) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12)) (h0 : w.2.2 = 0) : T.faceMap a w = T.faceMap b w := by
  simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at hw
  simp only [faceMap, faceDiffeo_apply, h0]
  exact T.chart_inward_mate h (by linarith [hw.1]) (by linarith [hw.2.1])

/-- The sewn chart on the other side of the face is the reflected one. -/
theorem sew_symm {a b : Fin T.card × Fin 4} (h : T.mate a = some b) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12)) : T.sew b a (w.1, w.2.1, -w.2.2) = T.sew a b w := by
  rcases lt_trichotomy w.2.2 0 with hs | hs | hs
  · rw [T.sew_of_lt b a (show 0 < -w.2.2 by linarith), T.sew_of_le a b hs.le]
  · rw [T.sew_of_le b a (show -w.2.2 ≤ 0 by linarith), T.sew_of_le a b hs.le]
    have hw' : (w.1, w.2.1, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12) := by
      rw [← hs]; exact hw
    simpa [hs] using (faceMap_mate h hw' rfl).symm
  · rw [T.sew_of_le b a (show -w.2.2 ≤ 0 by linarith), T.sew_of_lt a b hs]
    simp

/-- The sewn chart is continuous near the face. -/
theorem continuousOn_sew {a b : Fin T.card × Fin 4} (h : T.mate a = some b) :
    ContinuousOn (T.sew a b) (ball 0 (1 / 12)) := by
  have hs : Continuous fun w : (ℝ × ℝ × ℝ) => w.2.2 := by fun_prop
  refine ContinuousOn.if (fun w hw => ?_) ?_ ?_
  · have h0 : w.2.2 = 0 := frontier_le_subset_eq hs continuous_const hw.2
    show T.faceMap a (w.1, w.2.1, -w.2.2) = T.faceMap b w
    rw [faceMap_mate h (reflect_mem_ball hw.1) (by simp [h0])]
    congr 1
    exact Prod.ext rfl (Prod.ext rfl (by simp [h0]))
  · refine (T.continuousOn_faceMap a).comp (f := fun w : (ℝ × ℝ × ℝ) => (w.1, w.2.1, -w.2.2))
      (by fun_prop)
      fun w hw => ⟨reflect_mem_ball hw.1, ?_⟩
    have : w.2.2 ≤ 0 := closure_minimal (fun _ hq => hq) (isClosed_le hs continuous_const) hw.2
    show 0 ≤ -w.2.2
    linarith
  · refine (T.continuousOn_faceMap b).mono fun w hw => ⟨hw.1, ?_⟩
    exact closure_minimal (fun q hq => (not_le.1 hq).le) (isClosed_le continuous_const hs) hw.2

/-- The sewn chart is injective near the face. -/
theorem injOn_sew {a b : Fin T.card × Fin 4} (h : T.mate a = some b) :
    InjOn (T.sew a b) (ball 0 (1 / 12)) := by
  have hne : a ≠ b := fun e => T.mate_ne a (e ▸ h)
  have hmix : ∀ w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12), ∀ w' ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12), w.2.2 ≤ 0 →
      0 < w'.2.2 → T.sew a b w ≠ T.sew a b w' := fun w hw w' hw' hs hs' he => by
    rw [T.sew_of_le a b hs, T.sew_of_lt a b hs'] at he
    rcases T.eq_of_faceMap_eq (reflect_mem_ball hw) (show 0 ≤ -w.2.2 by linarith) hw' hs'.le he with
      ⟨e₁, e₂⟩ | ⟨-, e, e0⟩
    · have hj : a.2 ≠ b.2 := fun e => hne (Prod.ext e₁ e)
      have hp := faceDiffeo_mem_openTetrahedron b.2 hw' hs'
      rw [← e₂] at hp
      rcases hs.lt_or_eq with hs | hs
      · have k₁ := congrFun (congrArg DualModel.bary e₂) a.2
        obtain ⟨m, hm⟩ : ∃ m, b.2.succAbove m = a.2 := Fin.exists_succAbove_eq hj
        rw [bary_faceDiffeo_self, ← hm, bary_faceDiffeo_succAbove] at k₁
        simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt] at hw hw'
        fin_cases m <;> simp [faceWeights] at k₁ <;> linarith
      · have := hp a.2
        rw [bary_faceDiffeo_self] at this
        simp [hs] at this
    · rw [show w'.2.2 = -w.2.2 from (congrArg (fun q : (ℝ × ℝ × ℝ) => q.2.2) e).symm] at hs'
      simp only at e0
      linarith
  intro w hw w' hw' he
  rcases le_or_gt w.2.2 0 with hs | hs <;> rcases le_or_gt w'.2.2 0 with hs' | hs'
  · rw [T.sew_of_le a b hs, T.sew_of_le a b hs'] at he
    have e := T.injOn_faceMap a ⟨reflect_mem_ball hw, show 0 ≤ -w.2.2 by linarith⟩
      ⟨reflect_mem_ball hw', show 0 ≤ -w'.2.2 by linarith⟩ he
    simp only [Prod.mk.injEq, neg_inj] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  · exact absurd he (hmix w hw w' hw' hs hs')
  · exact absurd he.symm (hmix w' hw' w hw hs' hs)
  · rw [T.sew_of_lt a b hs, T.sew_of_lt a b hs'] at he
    exact T.injOn_faceMap b ⟨hw, hs.le⟩ ⟨hw', hs'.le⟩ he

/-- The sewn chart misses the boundary. -/
theorem sew_notMem {a b : Fin T.card × Fin 4} (h : T.mate a = some b) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12)) : T.sew a b w ∉ B := by
  have key : ∀ (c : Fin T.card × Fin 4) (z : ℝ × ℝ × ℝ),
      z ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12) → 0 ≤ z.2.2 →
      (∃ d, T.mate c = some d) → T.faceMap c z ∉ B := fun c z hz h0 ⟨d, hd⟩ hB => by
    obtain ⟨j, hj, hm⟩ := (T.chart_mem_iff (faceDiffeo_mem_openStar c.2 hz h0)).1 hB
    obtain ⟨rfl, -⟩ := eq_of_bary_faceDiffeo_eq_zero hz hj
    simp [hd] at hm
  rcases le_or_gt w.2.2 0 with hs | hs
  · rw [T.sew_of_le a b hs]
    exact key a _ (reflect_mem_ball hw) (show 0 ≤ -w.2.2 by linarith) ⟨b, h⟩
  · rw [T.sew_of_lt a b hs]
    exact key b w hw hs.le ⟨a, T.mate_symm a b h⟩

end TetraSystem

end DefectTQFT
