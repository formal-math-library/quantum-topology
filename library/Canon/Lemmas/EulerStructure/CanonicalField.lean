/-
The singular field of a `C¹` triangulation is a continuous vector field.
-/
import Canon.EulerStructure.Canonical
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.Triangulation.Amalgam
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The singular field of a `C¹` triangulation

A derivative within a closed face is determined on the directions of the face, so the images of
the field `TriangulationB.barycentreField` under the differentials of the closed simplices fit
together: a `C¹` triangulation of a manifold, with or without boundary, has a singular field on
the whole manifold, and it is continuous.

* `TriangulationB.barycentreField_image_eq`: two closed simplices through a point.
* `TriangulationB.IsOfClass.exists_continuous_isCanonicalFieldOn`: the singular field.
-/

open Set AbstractSimplicialComplex
open scoped Manifold Topology

noncomputable section

namespace TriangulationB

section Face

variable {n : ℕ} {s : Finset (Fin n)}

/-- The cone over a face: the points whose coordinates in `s` are non-negative and not all
zero.  Its other coordinates are arbitrary, so it has interior points. -/
def faceCone (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {w | (∀ i ∈ s, 0 ≤ w i) ∧ 0 < ∑ j ∈ s, w j}

/-- The projection of the cone over a face to the face. -/
def faceProj (s : Finset (Fin n)) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i ∈ s then w i / ∑ j ∈ s, w j else 0

theorem sum_face_eq_one {y : Fin n → ℝ} (hy : y ∈ closedFace s) : ∑ j ∈ s, y j = 1 := by
  rw [← hy.1.2]
  exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hy.2 i hi

theorem closedFace_subset_faceCone : closedFace s ⊆ faceCone s := fun y hy =>
  ⟨fun i _ => hy.1.1 i, by rw [sum_face_eq_one hy]; exact one_pos⟩

theorem faceProj_of_mem {y : Fin n → ℝ} (hy : y ∈ closedFace s) : faceProj s y = y := by
  funext i
  by_cases hi : i ∈ s
  · simp [faceProj, hi, sum_face_eq_one hy]
  · simp [faceProj, hi, hy.2 i hi]

theorem faceProj_mem {w : Fin n → ℝ} (hw : w ∈ faceCone s) : faceProj s w ∈ closedFace s := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => by simp [faceProj, hi]⟩
  · by_cases hi : i ∈ s
    · simpa [faceProj, hi] using div_nonneg (hw.1 i hi) hw.2.le
    · simp [faceProj, hi]
  · simp only [faceProj]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, div_self hw.2.ne']

theorem contDiffOn_faceProj : ContDiffOn ℝ 1 (faceProj s) (faceCone s) := by
  refine contDiffOn_pi.2 fun i => ?_
  by_cases hi : i ∈ s
  · simp only [faceProj, hi, if_true]
    exact (contDiff_apply ℝ ℝ i).contDiffOn.div
      (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j).contDiffOn fun w hw => hw.2.ne'
  · simpa [faceProj, hi] using contDiffOn_const

theorem uniqueDiffOn_faceCone (hs : s.Nonempty) : UniqueDiffOn ℝ (faceCone s) := by
  refine uniqueDiffOn_convex ?_ ?_
  · intro a ha b hb p q hp hq hpq
    refine ⟨fun i hi => ?_, ?_⟩
    · exact add_nonneg (mul_nonneg hp (ha.1 i hi)) (mul_nonneg hq (hb.1 i hi))
    · have h : ∑ j ∈ s, (p • a + q • b) j = p * ∑ j ∈ s, a j + q * ∑ j ∈ s, b j := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      rw [h]
      rcases hp.eq_or_lt with rfl | hp'
      · have : q = 1 := by linarith
        subst this
        simpa using hb.2
      · exact add_pos_of_pos_of_nonneg (mul_pos hp' ha.2) (mul_nonneg hq hb.2.le)
  · have ho : IsOpen {w : Fin n → ℝ | ∀ i ∈ s, 0 < w i} := by
      simp only [Set.ofPred_forall]
      exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_apply i)
    refine ⟨fun _ => 1, interior_maximal (fun w hw => ?_) ho fun i _ => one_pos⟩
    exact ⟨fun i hi => (hw i hi).le, Finset.sum_pos hw hs⟩

/-- At a point of a closed face the field `barycentreField` is a direction of the face. -/
theorem barycentreField_direction {y : Fin n → ℝ} (hy : y ∈ closedFace s) :
    (∀ j, j ∉ s → barycentreField y j = 0) ∧ ∑ j, barycentreField y j = 0 := by
  refine ⟨fun j hj => by simp [barycentreField, hy.2 j hj], ?_⟩
  simp only [barycentreField, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hy.1.2, one_mul, sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ => pow_two _

theorem continuous_barycentreField : Continuous (barycentreField : (Fin n → ℝ) → Fin n → ℝ) :=
  continuous_pi fun i => by
    simp only [barycentreField]
    fun_prop

end Face

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The images of the field `barycentreField` under the differentials of two closed simplices
through a point agree. -/
theorem barycentreField_image_eq {T : TriangulationB M} {s t : Finset (Fin T.numVertices)}
    {g g' : (Fin T.numVertices → ℝ) → M} (hs : s ∈ T.complex.faces)
    (hg : ∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) ∈ closedFace s → g y = T.toHomeomorph y)
    (hg' : ∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) ∈ closedFace t → g' y = T.toHomeomorph y)
    {y : Fin T.numVertices → ℝ} (hys : y ∈ closedFace s) (hyt : y ∈ closedFace t)
    {L L' : (Fin T.numVertices → ℝ) →L[ℝ] E}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I g (closedFace s) y L)
    (hL' : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I g' (closedFace t) y L') :
    L (barycentreField y) = L' (barycentreField y) := by
  have hst : ∀ w, w ∈ closedFace (s ∩ t) → g w = g' w := fun w hw => by
    have h1 := closedFace_mono Finset.inter_subset_left hw
    exact (hg ⟨w, closedFace_subset_realization _ hs h1⟩ h1).trans
      (hg' ⟨w, closedFace_subset_realization _ hs h1⟩
        (closedFace_mono Finset.inter_subset_right hw)).symm
  have hy : y ∈ closedFace (s ∩ t) := ⟨hys.1, fun i hi => by
    rw [Finset.mem_inter, not_and_or] at hi
    exact hi.elim (hys.2 i) (hyt.2 i)⟩
  obtain ⟨h1, h2⟩ := barycentreField_direction hy
  exact mfderivWithin_eq_on_directions hy h1 h2
    (hL.mono (closedFace_mono Finset.inter_subset_left))
    (hL'.congr_mono hst (hst y hy) (closedFace_mono Finset.inter_subset_right))

variable [IsManifold I 1 M]

/-- On a `C¹` triangulation two fields which are the singular field on a set agree on this
set. -/
theorem IsOfClass.apply_eq_of_isCanonicalFieldOn {T : TriangulationB M} (hT : T.IsOfClass I 1)
    {u v : ∀ x : M, TangentSpace I x} {A : Set M} (hu : T.IsCanonicalFieldOn I u A)
    (hv : T.IsCanonicalFieldOn I v A) {x : M} (hx : x ∈ A) : u x = v x := by
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  obtain ⟨g, hg, hgc, -⟩ := hT.2 s hs
  have hL := ((hgc _ hys).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  exact (hu s hs g hg y hys hx _ hL).trans (hv s hs g hg y hys hx _ hL).symm

/-- **The singular field.**  A `C¹` triangulation of a manifold has a singular field on the whole
manifold, and this field is continuous. -/
theorem IsOfClass.exists_continuous_isCanonicalFieldOn {T : TriangulationB M}
    (hT : T.IsOfClass I 1) :
    ∃ v : ∀ x : M, TangentSpace I x, Continuous (fun x => (⟨x, v x⟩ : TangentBundle I M)) ∧
      T.IsCanonicalFieldOn I v univ := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun x => hM.elim x, continuous_of_const fun x => hM.elim x,
      fun _ _ _ _ y => hM.elim (T.toHomeomorph y)⟩
  -- the differential of a closed simplex, extended to the cone over it
  have hT' : ∀ s ∈ T.complex.faces, ∃ g : (Fin T.numVertices → ℝ) → M,
      (∀ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) ∈ closedFace s → g y = T.toHomeomorph y) ∧
      ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) I 1 g (closedFace s) := fun s hs => by
    obtain ⟨g, hg, hgc, -⟩ := hT.2 s hs
    exact ⟨g, hg, hgc⟩
  choose! g hg hgc using hT'
  let D : Finset (Fin T.numVertices) → (Fin T.numVertices → ℝ) →
      (Fin T.numVertices → ℝ) →L[ℝ] E := fun s y =>
    mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) I (g s ∘ faceProj s) (faceCone s) y
  have hsm : ∀ s ∈ T.complex.faces, ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) I 1
      (g s ∘ faceProj s) (faceCone s) := fun s hs =>
    (hgc s hs).comp contDiffOn_faceProj.contMDiffOn fun w hw => faceProj_mem hw
  have hD : ∀ s ∈ T.complex.faces, ∀ y ∈ closedFace s,
      HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I (g s) (closedFace s) y (D s y) :=
    fun s hs y hy =>
      (((hsm s hs) y (closedFace_subset_faceCone hy)).mdifferentiableWithinAt
        one_ne_zero).hasMFDerivWithinAt.congr_mono
          (fun w hw => by rw [Function.comp_apply, faceProj_of_mem hw])
          (by rw [Function.comp_apply, faceProj_of_mem hy]) closedFace_subset_faceCone
  choose σ hσ hσx using fun x : M => mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  let v : M → E := fun x =>
    D (σ x) (T.toHomeomorph.symm x) (barycentreField ↑(T.toHomeomorph.symm x))
  have hv : ∀ s ∈ T.complex.faces, ∀ x : M,
      (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) ∈ closedFace s →
        v x = D s (T.toHomeomorph.symm x) (barycentreField ↑(T.toHomeomorph.symm x)) :=
    fun s hs x hx => barycentreField_image_eq (hσ x) (hg _ (hσ x)) (hg s hs) (hσx x) hx
      (hD _ (hσ x) _ (hσx x)) (hD s hs _ hx)
  refine ⟨v, ?_, ?_⟩
  · refine (locallyFinite_of_finite fun s : T.complex.faces => T.simplex s).continuous ?_
      (fun s => ?_) fun s => ?_
    · exact eq_univ_of_forall fun x => mem_iUnion.2
        ⟨⟨σ x, hσ x⟩, _, hσx x, T.toHomeomorph.apply_symm_apply x⟩
    · exact T.toHomeomorph.isClosedMap _ ((isClosed_closedFace _).preimage continuous_subtype_val)
    · obtain ⟨s, hs⟩ := s
      have hy : Continuous fun x : M => (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) :=
        continuous_subtype_val.comp T.toHomeomorph.symm.continuous
      have hcone : UniqueMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) (faceCone s) :=
        (uniqueDiffOn_faceCone (T.nonempty_of_mem s hs)).uniqueMDiffOn
      have h := ((hsm s hs).continuousOn_tangentMapWithin le_rfl hcone).comp
        (Manifold.continuous_tangent_modelSpace_iff.2
          continuous_barycentreField).continuousOn (s := closedFace s)
          fun y hy => closedFace_subset_faceCone hy
      refine (h.comp hy.continuousOn (s := T.simplex s) ?_).congr ?_
      · rintro _ ⟨y, hy, rfl⟩
        simpa using hy
      · rintro _ ⟨y, hy, rfl⟩
        refine Bundle.TotalSpace.ext ?_ (heq_of_eq (hv s hs _ (by simpa using hy)))
        show _ = (g s ∘ faceProj s) _
        simp [faceProj_of_mem hy, hg s hs y hy]
  · intro s hs f hf y hy _ L hL
    have h1 := hv s hs (T.toHomeomorph y) (by simpa using hy)
    rw [T.toHomeomorph.symm_apply_apply] at h1
    exact h1.trans (barycentreField_image_eq hs (hg s hs) hf hy hy (hD s hs _ hy) hL)

end TriangulationB
