/-
Presentations of the sphere with the empty graph and with a loop through a coupon.
-/
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopExample
import Canon.FieldTheoryResults.SurgeryHQFT.Presentation

/-!
# Presentations of the sphere

* `FieldTheoryResults.SurgeryHQFT.emptyPresentation`: the presentation of the sphere without strands.
* `FieldTheoryResults.SurgeryHQFT.loopPresentation`: that of the round loop through a coupon, on one strand.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G) {V : C}
  (hV : S.grading.component 1 V)

/-- The empty link of space. -/
def spaceEmptyLink : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0 where
  toFun i := i.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_ne_zero' i := i.elim0
  injective' i := i.elim0

/-- The identity presents the sphere over the half-space as surgery on the empty link. -/
theorem isSurgeryMap_emptyTube :
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) CGP.emptyTube 0 1
      SphereCobordism.orientation
      (Manifold.OverHalfSpace.diffeomorph 3
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) := by
  obtain ⟨-, h1, h2, r, s, hopen, hsm, ⟨oU, hU, hU'⟩, h3, h4, hcov, h5, h6, h7, h8⟩ :=
    CGP.isSurgeryMap_id_emptyTube
  let F := Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  refine ⟨inferInstance, h1, fun i => i.elim0, r, s, ?_, ?_, ⟨oU, hU, fun y => ?_⟩,
    fun i => i.elim0, fun i => i.elim0, ?_, h5, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩
  · exact (F.toHomeomorph.isOpenEmbedding).comp hopen
  · exact F.contMDiff.comp hsm
  · exact (Manifold.ModelChange.preserves_equiv _ _ (Manifold.sphereOrientation 3) _).comp (hU' y)
      ((F.mdifferentiable (by simp)) _) ((hsm.mdifferentiable (by simp)) y)
  · refine Set.eq_univ_of_forall fun p => Or.inl ?_
    obtain ⟨q, rfl⟩ := F.toHomeomorph.surjective p
    refine ⟨⟨q, ?_⟩, rfl⟩
    rw [Knot.Link.mem_complement]
    exact fun i => i.elim0

/-- The tube around the empty link in space. -/
def sphereTube : Knot.Tube spaceEmptyLink.toSphere :=
  (Knot.Link.ext fun i => i.elim0 :
    spaceEmptyLink.toSphere = CGP.emptyLink) ▸ CGP.emptyTube

theorem isSurgeryMap_cast {m : ℕ}
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (h : L = L')
    {T : Knot.Tube L'} {o : Manifold.Orientation (𝓡∂ 3) SphereCobordism.Sphere}
    {σ' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → SphereCobordism.Sphere}
    (hσ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o σ') :
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (h ▸ T) 0 1 o σ' := by
  subst h
  exact hσ

/-- The surgery map of the sphere. -/
def sphereSurgery : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphereBare.W :=
  Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞

theorem isSurgeryMap_sphereSurgery :
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) sphereTube 0 1
      sphereBare.orientation.toOrientation sphereSurgery := by
  change Manifold3.IsSurgeryMap _ sphereTube 0 1
    (SphereCobordism.ofOrientation SphereCobordism.orientation).toOrientation _
  rw [SphereCobordism.toOrientation_ofOrientation]
  exact isSurgeryMap_cast (L := spaceEmptyLink.toSphere) (L' := CGP.emptyLink)
    (Knot.Link.ext fun i => i.elim0) isSurgeryMap_emptyTube

/-- The empty drawing presents the sphere with the empty graph. -/
def emptyPresentation : SurgeryPresentation (emptyFilling S φ) where
  slots := 0
  components := 0
  word := []
  segments := []
  segments_perm := List.Perm.refl _
  shift c := c.elim0
  linkDegree c := c.elim0
  length_eq := rfl
  row_eq := rfl
  slot a := a.1.elim0
  slot_eq a := a.1.elim0
  turns a := a.1.elim0
  turns_pos a := a.1.elim0
  turns_end a := a.1.elim0
  turns_between a := a.1.elim0
  componentSlot c := c.elim0
  componentSlot_label c := c.elim0
  componentSlot_unique c := c.elim0
  cover i := i.elim0
  link := spaceEmptyLink
  link_eq c := c.elim0
  tube := sphereTube
  framing_eq c := c.elim0
  surgery := sphereSurgery
  isSurgeryMap := isSurgeryMap_sphereSurgery
  coupon_eq c := c.elim0
  arc_eq a := a.1.elim0
  viewed := ContinuousMap.const _ x
  homotopy := ContinuousMap.Homotopy.refl _
  viewed_high _ _ _ := rfl
  meridian i := i.elim0
  shift_eq c := c.elim0

theorem slotLoop_zero_ne (s : I) :
    slotLoop 0 s ≠ 0 ∧ (slotLoop 0 (s : ℝ)).re < 1 := by
  obtain ⟨s, h0, h1⟩ := s
  simp only [slotLoop]
  split_ifs with ha hb
  · refine ⟨fun h => ?_, by simp⟩
    have := congrArg Complex.im h
    simp at this
    linarith
  · set e := Complex.exp (-((2 * Real.pi * (3 * s - 1) : ℝ) * Complex.I)) with he
    have hn : ‖e‖ = 1 := by simp [he, Complex.norm_exp]
    refine ⟨?_, ?_⟩
    · simp only [CharP.cast_eq_zero, zero_sub, neg_ne_zero, ne_eq, mul_eq_zero,
        Complex.I_ne_zero, or_false, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
      exact Complex.exp_ne_zero _
    · have := Complex.abs_im_le_norm e
      rw [hn, abs_le] at this
      simp
      linarith [this.1, this.2]
  · refine ⟨fun h => ?_, by simp⟩
    have := congrArg Complex.im h
    simp at this
    linarith

/-- One strand with one coupon presents the round loop. -/
def loopPresentation (f : loopObj S V ⟶ loopObj S V) :
    SurgeryPresentation (loopFilling S φ hV f) where
  slots := 1
  components := 0
  word := []
  segments := [.inl (0 : Fin 1)]
  segments_perm := List.Perm.refl _
  shift _ := 1
  linkDegree c := c.elim0
  length_eq := rfl
  row_eq := rfl
  slot _ := 0
  slot_eq a := by
    obtain ⟨c, i⟩ := a
    rw [show c = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) c 0]
    have : (i : ℕ) = 0 := Nat.lt_one_iff.1 i.isLt
    change (0 : ℕ) = (if (0 : Fin 1) = 0 then 0 else _) + (i : ℕ)
    rw [if_pos rfl, this]
  turns _ := 1
  turns_pos _ := one_pos
  turns_end _ := Subsingleton.elim _ _
  turns_between a i hi hi' := absurd hi (by omega)
  componentSlot c := c.elim0
  componentSlot_label c := c.elim0
  componentSlot_unique c := c.elim0
  cover i := Or.inl ⟨⟨(0 : Fin 1), (0 : Fin 1)⟩, 0, one_pos, Subsingleton.elim _ _⟩
  link := spaceEmptyLink
  link_eq c := c.elim0
  tube := sphereTube
  framing_eq c := c.elim0
  surgery := sphereSurgery
  isSurgeryMap := isSurgeryMap_sphereSurgery
  coupon_eq c q _ := by
    rw [show c = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) c 0]
    change turnBox _ _ _ _ q = spaceSphere (drawnCoupon 1 _ _ q)
    rw [turnBox_eq]
    refine congrArg spaceSphere ?_
    change _ = drawnCoupon 1 0 1 q
    simp [drawnCoupon, spacePoint, Braid.ClosedBraid.pagePos]
    congr 1
    · refine Prod.ext ?_ rfl
      ring
    · ring
  arc_eq a q _ := by
    change turnBox _ _ _ _ q = spaceSphere (drawnArc _ _ _ q)
    rw [turnBox_eq]
    refine congrArg spaceSphere ?_
    have hv : ∀ θ, drawnPoint ([] : List (Fin (1 - 1) × Bool)) (0 : Fin 1) θ = 0 := fun θ => by
      simp [drawnPoint, Braid.strand, Fin.val_eq_zero]
    simp [drawnArc, spacePoint, hv, drawnAngle, Braid.ClosedBraid.pagePos]
    congr 1
    · refine Prod.ext ?_ rfl
      ring
    · ring
  viewed := ContinuousMap.const _ x
  homotopy := ContinuousMap.Homotopy.refl _
  viewed_high _ _ _ := rfl
  meridian i := by
    refine ⟨Path.refl x, (1 * 1, Sum.inl ⟨(0 : Fin 1), (0 : Fin 1)⟩), ?_, fun s => ⟨?_, rfl⟩, ?_⟩
    · rw [Subsingleton.elim i (0 : Fin 1)]
      rfl
    · intro hmem
      rw [Subsingleton.elim i (0 : Fin 1)] at hmem
      change spaceSphere (Braid.ClosedBraid.cyl _ _) ∈ loopGraph.support at hmem
      obtain ⟨hne, hre⟩ := slotLoop_zero_ne s
      have h2 := height_of_mem_support hmem
      rw [Braid.ClosedBraid.cyl_apply_two] at h2
      have h1 := radius_of_mem_support (by simp; exact hre) rfl hmem
      simp [Braid.ClosedBraid.pagePos] at h1 h2
      exact hne (Complex.ext (by simpa using h1) (by simpa using h2))
    · simp [mk_refl_eq_one, strandDegree, loopFilling]
  shift_eq c := by
    refine ⟨Path.refl x, fun s => ⟨fun hmem => ?_, rfl⟩, ?_⟩
    · change spaceSphere (Braid.ClosedBraid.cyl _ _) ∈ loopGraph.support at hmem
      have h2 := height_of_mem_support hmem
      rw [Braid.ClosedBraid.cyl_apply_two] at h2
      simp [Braid.ClosedBraid.pagePos] at h2
      linarith [s.2.2]
    · have e : ((Path.refl x).trans (Path.refl x).symm).trans (Path.refl x).symm = Path.refl x := by
        simp
      exact (congrArg (fun p => φ (FundamentalGroup.Concat.mk p)) e).trans (mk_refl_eq_one φ)

end FieldTheoryResults.SurgeryHQFT

end
