/-
The presentation of the filling of the sphere with bands.
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandSegments
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Gauge

/-!
# A presentation without link of the sphere with bands

The filling of the sphere by a presentation with bands is presented by the same word on the same
slots, with no link: the chosen slots of the components carry the coupons of the bands and the map
seen from the viewer is the map itself.

## Main definitions

* `ShortProofs.SurgeryHQFT.bandPresentation`: the presentation.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Braid Braid.ClosedBraid FieldTheoryResults.CutExterior
open FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT (PathDegree mapDegree)
open DefectTQFT.SurgeryHQFT.OpenBook (page slotLoopAt slotLoopAt_mem_page slotLoopAt_quarter)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

attribute [local instance] contractibleSpace_lowDomain contractibleSpace_laneDomain

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)
  (τ : ∀ c : Fin Q.components,
    Path x (bandMap Q ((bandGraph Q).couponBase (Fin.natAdd P.graph.coupons c))))
  (γ : ∀ z, Path x z) (hγ : γ x = Path.refl x) (B : Fin Q.components → C)
  (hB : ∀ c, S.grading.component
    (trackDegree φ (bandMap Q) (bandArcTrack Q τ) (bandArc Q (.inr c))) (B c))

/-- The degrees of the labels of the drawing with bands. -/
abbrev bandDegree : (bandGraph Q).Arc ⊕ Fin 0 → G :=
  Sum.elim (trackDegree φ (bandMap Q) (bandArcTrack Q τ)) Fin.elim0

include hγ in
/-- The degree of a renamed label. -/
theorem bandDegree_bandName (b : P.graph.Arc ⊕ Fin Q.components) :
    Sum.elim (fun _ => (1 : G)) (trackTie Q τ γ) b * bandDegree Q τ (bandName Q b) *
      (Sum.elim (fun _ => (1 : G)) (trackTie Q τ γ) b)⁻¹ =
      Sum.elim P.colouring.degree Q.linkDegree b := by
  rcases b with a | c
  · simp [bandName, bandDegree, trackDegree_old Q τ γ hγ]
  · simp only [bandName, bandDegree, Sum.elim_inl, Sum.elim_inr, trackDegree_band Q τ γ hγ]
    group

include hγ in
/-- The strand degree of a renamed label. -/
theorem strandDegree_bandLabel (a : G × (P.graph.Arc ⊕ Fin Q.components)) :
    strandDegree (bandDegree Q τ) (bandLabel Q (trackTie Q τ γ) a) =
      strandDegree (Sum.elim P.colouring.degree Q.linkDegree) a := by
  simp only [strandDegree, bandLabel, ← bandDegree_bandName Q τ γ hγ a.2]
  group

/-- **The word joins the rows of the page with bands.** -/
theorem bandRow_eq :
    wordRow (bandDegree Q τ) Q.word
      (layerBottom (bandFilling Q τ γ hγ B hB).drawnOutputs (bandShift Q τ γ)
        (bandSegs Q (trackTie Q τ γ) 0 Q.segments)) =
      layerTop (bandFilling Q τ γ hγ B hB).drawnInputs (bandShift Q τ γ)
        (bandSegs Q (trackTie Q τ γ) 0 Q.segments) := by
  rw [layerBottom_bandSegs Q τ γ hγ B hB, layerTop_bandSegs Q τ γ hγ B hB]
  refine Eq.trans ?_ (congrArg (List.map (bandLabel Q (trackTie Q τ γ))) Q.row_eq)
  exact DefectTQFT.SurgeryHQFT.OpenBook.wordRow_map (bandDegree Q τ)
    (Sum.elim P.colouring.degree Q.linkDegree) (Sum.elim (fun _ => (1 : G)) (trackTie Q τ γ))
    (bandName Q) (bandDegree_bandName Q τ γ hγ) Q.word _

/-- Every slot lies on an arc of the drawing with bands. -/
theorem exists_slot_bandLayout (i : Fin Q.slots) :
    ∃ a j, j < (bandLayout Q).turns a ∧
      (strandPerm Q.word ^ j) ((bandLayout Q).slot a) = i := by
  rcases Q.cover i with ⟨a, j, hj, e⟩ | ⟨c, hc⟩
  · exact ⟨bandArc Q (.inl a), j, by rwa [bandLayout_turns], by rwa [bandLayout_slot]⟩
  · obtain ⟨j, hj⟩ := hc.exists_nat_pow_eq
    refine ⟨bandArc Q (.inr c), j % period Q c,
      by rw [bandLayout_turns]; exact Nat.mod_lt _ (period_pos Q c), ?_⟩
    rw [bandLayout_slot, ← hj]
    show (strandPerm Q.word ^ (j % period Q c)) (Q.componentSlot c) = _
    rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
    exact Function.iterate_mod_minimalPeriod_eq

/-- The first slots of the page with bands. -/
theorem firstSlot_bandSegs (c : Fin (bandGraph Q).coupons) :
    (bandFilling Q τ γ hγ B hB).firstSlot (bandSegs Q (trackTie Q τ γ) 0 Q.segments) c =
      bandFirst Q c := by
  induction c using Fin.addCases with
  | left c =>
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.1
      (Q.segments_perm.symm.subset (List.mem_finRange c))
    rw [Sum.getLeft?_eq_some_iff] at e
    rw [firstSlot_bandSegs_old Q τ γ hγ B hB c _ 0 (e ▸ ha)]
    exact (Fin.append_left _ _ _).symm
  | right c =>
    obtain ⟨t, ht⟩ := Q.componentSlot_label c
    rw [firstSlot_bandSegs_band Q τ γ hγ B hB c _ 0 _ t ht (zero_add _)]
    simp [bandFirst]

/-- The map in the sphere sends the space high above the page to the base point. -/
theorem bandMap_high {p : EuclideanSpace ℝ (Fin 3)} (hp : 1 ≤ p 2)
    (h : spaceSphere p ∈ (bandGraph Q).supportᶜ) : bandMap Q ⟨spaceSphere p, h⟩ = x := by
  have e : (bandPlace Q ⟨spaceSphere p, h⟩ : P.bare.W) = _ := bandPlace_spaceSphere Q h
  have hm : Q.surgery (Knot.stereoInv p) ∈ P.graph.supportᶜ :=
    e ▸ (bandPlace Q ⟨spaceSphere p, h⟩).2
  exact (congrArg Q.viewed (show bandPlace Q ⟨spaceSphere p, h⟩ = ⟨_, hm⟩ from
    Subtype.ext e)).trans (Q.viewed_high p hp hm)

include hγ in
/-- **The meridians keep the degrees of their labels.** -/
theorem exists_bandMeridian (i : Fin Q.slots) :
    ∃ (p : Path x x) (a : G × ((bandGraph Q).Arc ⊕ Fin 0)),
    ((layerTop P.drawnInputs Q.shift Q.segments).map
      (bandLabel Q (trackTie Q τ γ)))[(i : ℕ)]? = some a ∧
    LiesAlong (bandMap Q) (fun s => sphereSurgery (Knot.stereoInv
      (spacePoint Q.slots (slotLoop i s) (Real.pi / 2)))) p ∧
    φ (FundamentalGroup.Concat.mk p) = strandDegree (bandDegree Q τ) a := by
  obtain ⟨p, a, ha, hp, hφ⟩ := Q.meridian i
  refine ⟨p, bandLabel Q (trackTie Q τ γ) a, by rw [List.getElem?_map, ha]; rfl, fun s => ?_,
    hφ.trans (strandDegree_bandLabel Q τ γ hγ a).symm⟩
  have hm : spaceSphere (spacePoint Q.slots (slotLoop i (s : ℝ)) (Real.pi / 2)) ∈
      (bandGraph Q).supportᶜ := by
    have hs : slotLoopAt (1 / 4) i (s : ℝ) ∈ page Q.slots :=
      slotLoopAt_mem_page i (by norm_num) le_rfl s.2
    have h : (slotLoopAt (1 / 4) i (s : ℝ), Real.pi / 2) ∈ drawnFree Q.word 0 Q.slots :=
      (pageAt Q.word 0 Q.slots Real.cos_pi_div_two ⟨_, hs⟩).2
    rw [slotLoopAt_quarter] at h
    exact spaceSphere_free_notMem (bandLayout Q) h
  obtain ⟨h, e⟩ := hp s
  exact ⟨hm, e.trans (congrArg Q.viewed (Subtype.ext (bandPlace_spaceSphere Q hm).symm))⟩

include hγ in
/-- **The shifts lead from the viewer to the tracks.** -/
theorem exists_bandShift (c : Fin (bandGraph Q).coupons) :
    ∃ p : Path x (bandMap Q ((bandGraph Q).couponBase c)),
    LiesAlong (bandMap Q) (fun s => sphereSurgery (Knot.stereoInv (spacePoint Q.slots
      (((bandFirst Q c : ℝ) - 3 / 8 + ((bandSize Q c : ℝ) - 1 / 4) / 2 : ℝ) -
        (1 - 7 / 8 * s : ℝ) * Complex.I) 0))) p ∧
    φ (FundamentalGroup.Concat.mk
      ((p.trans ((ContinuousMap.Homotopy.refl (bandMap Q)).evalAt
        ((bandGraph Q).couponBase c)).symm).trans (bandCouponTrack Q τ c).symm)) =
      bandShift Q τ γ c := by
  set m : ℝ := (bandFirst Q c : ℝ) - 3 / 8 + ((bandSize Q c : ℝ) - 1 / 4) / 2
  have hm : m ≤ Q.slots := by
    have h := (bandLayout Q).first_add_le c
    have h' : ((bandFirst Q c : ℕ) : ℝ) + (bandSize Q c : ℕ) ≤ Q.slots := by exact_mod_cast h
    simp only [m]
    linarith
  have hd : ∀ s : I, (((m : ℂ) - (1 - 7 / 8 * (s : ℝ) : ℝ) * Complex.I), (0 : ℝ)) ∈
      lowDomain Q.slots := fun s =>
    ⟨by simpa using hm, by simp; linarith [s.2.2], by rw [abs_zero]; positivity⟩
  let L : Path (⟨_, hd 0⟩ : lowDomain Q.slots) ⟨_, hd 1⟩ :=
    ⟨⟨fun s => ⟨_, hd s⟩, by fun_prop⟩, rfl, rfl⟩
  let q := (L.map (lowMap Q.word 0 Q.slots).continuous).map (freeBand Q).continuous
  have hend : freeBand Q (lowMap Q.word 0 Q.slots ⟨_, hd 1⟩) = (bandGraph Q).couponBase c := by
    refine Subtype.ext ?_
    show spaceSphere (spacePoint Q.slots ((m : ℂ) - (1 - 7 / 8 * ((1 : I) : ℝ) : ℝ) * Complex.I) 0)
      = spaceSphere (drawnCoupon Q.slots (bandFirst Q c) (bandSize Q c) (1 / 2, 1 / 2, 1))
    refine congrArg spaceSphere ?_
    simp [drawnCoupon, m]
    ring_nf
  have hx : bandMap Q (freeBand Q (lowMap Q.word 0 Q.slots ⟨_, hd 0⟩)) = x :=
    bandMap_high Q (by rw [spacePoint_apply_two]; simp [lowMap])
      (freeBand Q (lowMap Q.word 0 Q.slots ⟨_, hd 0⟩)).2
  let p : Path x (bandMap Q ((bandGraph Q).couponBase c)) :=
    (q.map (bandMap Q).continuous).cast hx.symm (congrArg (bandMap Q) hend.symm)
  refine ⟨p, fun s => ⟨(q s).2, rfl⟩, ?_⟩
  rw [pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_symm, pathClass_symm,
    pathClass_eq_one_of_const φ γ ((ContinuousMap.Homotopy.refl (bandMap Q)).evalAt _)
      (fun _ => rfl), inv_one, mul_one]
  induction c using Fin.addCases with
  | left c =>
    obtain ⟨p', hp', hφ⟩ := Q.shift_eq c
    rw [pathClass_couponTrack_old, bandShift, Fin.addCases_left, ← hφ,
      pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_symm, pathClass_symm,
      pathClass_eq_of_apply_eq φ γ p p' fun s => ?_]
    · group
    · obtain ⟨h, e⟩ := hp' s
      refine Eq.trans ?_ e.symm
      refine congrArg Q.viewed (Subtype.ext ((bandPlace_spaceSphere Q (q s).2).trans ?_))
      show Q.surgery (Knot.stereoInv (spacePoint Q.slots
        ((m : ℂ) - (1 - 7 / 8 * (s : ℝ) : ℝ) * Complex.I) 0)) = _
      simp [m, bandFirst, bandSize]
  | right c =>
    rw [bandShift, Fin.addCases_right,
      show bandCouponTrack Q τ (Fin.natAdd P.graph.coupons c) = τ c from Fin.addCases_right _,
      show pathClass φ γ p = (mapDegree φ γ (bandMap Q)).deg q from
        pathClass_eq_mapDegree φ γ (bandMap Q) p q fun _ => rfl]
    show (sphereDegree Q γ).deg (L.map (lowMap Q.word 0 Q.slots).continuous) * _ = _
    rw [show (sphereDegree Q γ).deg (L.map (lowMap Q.word 0 Q.slots).continuous) = _ from
      deg_comap_eq_potential (sphereDegree Q γ) (lowMap Q.word 0 Q.slots) (lowBase Q.slots) L]
    change ((lowPotential Q.word 0 Q.slots (sphereDegree Q γ) ⟨_, hd 0⟩)⁻¹ *
      lowPotential Q.word 0 Q.slots (sphereDegree Q γ) ⟨_, hd 1⟩) * _ = _
    rw [lowPotential_of_im_le Q.word 0 Q.slots _ (sphereDegree_high Q γ) _ (by simp),
      inv_one, one_mul, trackShift]
    refine congrArg (· * _) (congrArg (lowPotential Q.word 0 Q.slots (sphereDegree Q γ))
      (Subtype.ext (Prod.ext ?_ rfl)))
    simp [bandLow, lowPt, m, bandFirst, bandSize]
    ring

/-- **The presentation without link of the sphere with bands.** -/
abbrev bandPresentation : SurgeryPresentation (bandFilling Q τ γ hγ B hB) where
  slots := Q.slots
  components := 0
  word := Q.word
  segments := bandSegs Q (trackTie Q τ γ) 0 Q.segments
  segments_perm := bandSegs_perm Q _
  shift := bandShift Q τ γ
  linkDegree := Fin.elim0
  length_eq := by rw [layerTop_bandSegs Q τ γ hγ B hB, List.length_map, Q.length_eq]
  row_eq := bandRow_eq Q τ γ hγ B hB
  slot := (bandLayout Q).slot
  slot_eq a := by rw [firstSlot_bandSegs Q τ γ hγ B hB]; rfl
  turns := (bandLayout Q).turns
  turns_pos := (bandLayout Q).turns_pos
  turns_end a := Fin.ext ((bandLayout Q).turns_end a)
  turns_between a _ h h' a' := (bandLayout Q).slot_between a h h' a'
  componentSlot c := c.elim0
  componentSlot_label c := c.elim0
  componentSlot_unique c := c.elim0
  cover i := .inl (exists_slot_bandLayout Q i)
  link := spaceEmptyLink
  link_eq c := c.elim0
  tube := sphereTube
  framing_eq c := c.elim0
  surgery := sphereSurgery
  isSurgeryMap := isSurgeryMap_sphereSurgery
  coupon_eq c q _ := by rw [firstSlot_bandSegs Q τ γ hγ B hB]; rfl
  arc_eq _ _ _ := rfl
  viewed := bandMap Q
  homotopy := ContinuousMap.Homotopy.refl _
  viewed_high _ hp h := bandMap_high Q hp h
  meridian i := by
    rw [layerTop_bandSegs Q τ γ hγ B hB]
    exact exists_bandMeridian Q τ γ hγ i
  shift_eq c := by
    rw [firstSlot_bandSegs Q τ γ hγ B hB]
    exact exists_bandShift Q τ γ hγ c

end ShortProofs.SurgeryHQFT

end
