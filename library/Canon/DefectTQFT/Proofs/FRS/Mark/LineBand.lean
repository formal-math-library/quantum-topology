import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.Contents
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.RingSplice
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.InsertionDisc

/-!
# Networks which show the radius in a ring

In the disc of an insertion the middle line runs up the radius `x = 2`.  A planar network whose
figure in a ring is this radius, framed upwards, has no ends there and its points there are those
of the radius; two such networks agree in the ring.

Everything here serves the proof that the prescription gives one correlator.

## Main definitions

* `DefectTQFT.FRS.BulkFrame.lineFigure`: the figure of the radius between two circles.

## Main results

* `DefectTQFT.FRS.line_points`, `DefectTQFT.FRS.line_band`: the points are those
  of the radius, and there are no ends.
* `DefectTQFT.FRS.lineFigure_of_strands`: networks which run up the radius show it.
* `DefectTQFT.FRS.agreeOn_of_line`: two networks showing the radius agree in the ring.
-/

open CategoryTheory Set
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- On the middle line the distance from the insertion is the height. -/
theorem discSq_middle {y : ℝ} (hy : 1 / 2 ≤ y) : discSq (2, y) = y ^ 2 := by
  simp [discSq, lineShift_of_ge hy]

/-- The middle line in the coordinates of the disc. -/
theorem insertionPoint_middle {y : ℝ} (hy : 1 / 2 ≤ y) :
    insertionPoint (2, y) = Net.polar discCentre y (Real.pi / 2) := by
  ext i
  fin_cases i <;> simp [insertionPoint, discCentre, Net.polar, lineShift_of_ge hy]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {b : X.Bulk} (F : BulkFrame X b) {N : Network X} {u₁ u₂ : ℝ}

/-- The figure of the radius `x = 2` between the radii. -/
def BulkFrame.lineFigure (u₁ u₂ : ℝ) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  ⋃ y ∈ Ioo u₁ u₂, F.planarClass ((2, y), 0)

omit [RightRigidCategory C] in
/-- The points of the radius in a ring. -/
theorem BulkFrame.middle_mem_openRing {y a c : ℝ} (hy : y ∈ Icc (1 / 2 : ℝ) (24 / 5)) :
    F (2, y) ∈ F.insertionDisc.openRing a c ↔ y ∈ Ioo a c := by
  obtain ⟨hc, hR, -, -, -⟩ := F.insertionDisc_spec
  have h := F.coord_symm_insertionDisc (q := (2, y)) (by
    rw [discSq_middle hy.1]; nlinarith [hy.1, hy.2])
  rw [insertionPoint_middle hy.1, ← hc] at h
  rw [← h]
  exact (Net.Disc.polar_mem_openRing (by rw [hR, hc]; norm_num [discCentre])
    ⟨by linarith [hy.1], hy.2.trans hR.ge⟩ _).1

omit [RightRigidCategory C] in
/-- The figure of the radius in the coordinates of a disc. -/
theorem BulkFrame.lineFigure_eq (hu₁ : 11 / 5 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) :
    F.lineFigure u₁ u₂ =
      ⋃ y ∈ {y : ℝ | 0 < y ∧ discSq (2, y) ∈ Ioo (u₁ ^ 2) (u₂ ^ 2)},
        F.planarClass ((2, y), 0) := by
  refine iUnion_congr fun y => ?_
  refine iUnion_congr_Prop ⟨fun hy => ?_, fun ⟨h0, h⟩ => ?_⟩ fun _ => rfl
  · have h1 : (1 / 2 : ℝ) ≤ y := by linarith [hy.1]
    refine ⟨by linarith, ?_⟩
    rw [discSq_middle h1]
    exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  · have h1 : (1 / 2 : ℝ) ≤ y := by
      by_contra h1
      obtain ⟨l0, l2⟩ := lineShift_mem y
      have h' := h.1
      unfold discSq at h'
      nlinarith
    rw [discSq_middle h1] at h
    exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩

variable {F}

omit [RightRigidCategory C] in
/-- A point of the figure of the radius lies over the radius in the slice. -/
theorem exists_of_mem_lineFigure
    {z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C} (hz : z ∈ F.lineFigure u₁ u₂) :
    ∃ y ∈ Ioo u₁ u₂, z ∈ F.planarClass ((2, y), 0) ∧ z.1 = (F (2, y), 0) := by
  obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 hz
  exact ⟨y, hy, hz, fst_of_mem_pointClass hz⟩

/-- Thinner rings. -/
theorem lineFigure_mono {v₁ v₂ : ℝ} (hu₁ : 11 / 5 ≤ u₁) (hu : u₂ ≤ 24 / 5) (h₁ : u₁ ≤ v₁)
    (h₂ : v₂ ≤ u₂)
    (hline : {z ∈ N.strandFigure D.height | z.1.1 ∈ F.insertionDisc.openRing u₁ u₂} =
      F.lineFigure u₁ u₂) :
    {z ∈ N.strandFigure D.height | z.1.1 ∈ F.insertionDisc.openRing v₁ v₂} =
      F.lineFigure v₁ v₂ := by
  ext z
  refine ⟨fun ⟨hz, hm⟩ => ?_, fun hz => ?_⟩
  · obtain ⟨y, hy, hz', he⟩ := exists_of_mem_lineFigure
      (hline.subset ⟨hz, Net.Disc.openRing_mono h₁ h₂ hm⟩)
    rw [he] at hm
    exact mem_iUnion₂.2
      ⟨y, (F.middle_mem_openRing ⟨by linarith [hy.1], by linarith [hy.2]⟩).1 hm, hz'⟩
  · obtain ⟨y, hy, hz', he⟩ := exists_of_mem_lineFigure hz
    have hs := hline.superset (mem_iUnion₂.2 ⟨y, ⟨h₁.trans_lt hy.1, hy.2.trans_le h₂⟩, hz'⟩)
    refine ⟨hs.1, ?_⟩
    rw [he]
    exact (F.middle_mem_openRing ⟨by linarith [hy.1], by linarith [hy.2]⟩).2 hy

/-- A network showing the radius in the slice: its points there are those of the radius. -/
theorem line_points (hu₁ : 11 / 5 ≤ u₁) (hu : u₂ ≤ 24 / 5)
    (hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ F.insertionDisc.openRing u₁ u₂ →
      (N.strand r s).2 = 0)
    (hpos : ∀ x ∈ F.insertionDisc.openRing u₁ u₂, 0 < D.height x)
    (hc : ∀ c, Disjoint (N.plaque c '' unitSquare) (F.insertionDisc.openRing u₁ u₂))
    (hline : {z ∈ N.strandFigure D.height | z.1.1 ∈ F.insertionDisc.openRing u₁ u₂} =
      F.lineFigure u₁ u₂) {ρ : ℝ} (hρ : ρ ∈ Ioo u₁ u₂) (φ : ℝ) :
    F.insertionDisc.coord.symm (Net.polar F.insertionDisc.centre ρ φ) ∈ N.trace ↔
      Net.dir φ = Net.dir (Real.pi / 2) := by
  obtain ⟨hcen, hR, -, -, -⟩ := F.insertionDisc_spec
  have hρI : ρ ∈ Icc 0 F.insertionDisc.radius :=
    ⟨by linarith [hρ.1], by rw [hR]; linarith [hρ.2]⟩
  have hoff : F.insertionDisc.radius < F.insertionDisc.centre 0 := by
    rw [hR, hcen]; norm_num [discCentre]
  obtain ⟨hring, hdist⟩ := Net.Disc.polar_mem_openRing (a := u₁) (b := u₂) hoff hρI φ
  have hmid : ∀ y ∈ Ioo u₁ u₂, F (2, y) =
      F.insertionDisc.coord.symm (Net.polar F.insertionDisc.centre y (Real.pi / 2)) :=
    fun y hy => by
    rw [hcen, ← insertionPoint_middle (by linarith [hy.1]), F.coord_symm_insertionDisc (by
      rw [discSq_middle (by linarith [hy.1])]
      nlinarith [hy.1, hy.2])]
  constructor
  · rintro (hx | hx)
    · obtain ⟨c, hc'⟩ := mem_iUnion.1 hx
      exact absurd (hring.2 hρ) (Set.disjoint_left.1 (hc c) hc')
    obtain ⟨r, hr⟩ := mem_iUnion.1 hx
    obtain ⟨s, hs, he⟩ := hr
    have hm : (N.strand r s).1 ∈ F.insertionDisc.openRing u₁ u₂ :=
      (show (N.strand r s).1 = _ from he) ▸ hring.2 hρ
    obtain ⟨y, hy, -, hfst⟩ := exists_of_mem_lineFigure (hline.subset
      (show (⟨N.strand r s, (1 : ℝ) • curveVelocity (N.strand r) s,
          (1 : ℝ) • N.framing r s + (0 : ℝ) • curveVelocity (N.strand r) s,
          N.colouring.ribbon r⟩ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
            TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ _ from
        ⟨⟨r, s, hs, by rw [hslice r s hs hm]; simpa using hpos _ hm, 1, one_pos, 1, one_pos,
          0, rfl⟩, hm⟩))
    have hx' : F (2, y) = F.insertionDisc.coord.symm
        (Net.polar F.insertionDisc.centre ρ φ) := (congrArg Prod.fst hfst).symm.trans he
    have hco := congrArg F.insertionDisc.coord hx'
    rw [hmid y hy, Net.Disc.coord_polar hoff
      ⟨by linarith [hy.1], by rw [hR]; linarith [hy.2]⟩, Net.Disc.coord_polar hoff hρI] at hco
    have hd := congrArg (fun p => dist p F.insertionDisc.centre) hco
    simp only [Net.dist_polar, abs_of_nonneg hρI.1,
      abs_of_nonneg (show 0 ≤ y by linarith [hy.1])] at hd
    subst hd
    exact (smul_right_injective _ (show y ≠ 0 by linarith [hy.1])
      (add_left_cancel hco)).symm
  · intro hφ
    rw [show Net.polar F.insertionDisc.centre ρ φ =
      Net.polar F.insertionDisc.centre ρ (Real.pi / 2) by rw [Net.polar, Net.polar, hφ],
      ← hmid ρ hρ]
    have hz : (⟨(F (2, ρ), 0), (1 : ℝ) • (F.diff (2, ρ) (0, 1), (0 : ℝ)),
        (1 : ℝ) • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) +
          (0 : ℝ) • (F.diff (2, ρ) (0, 1), (0 : ℝ)), A⟩ :
        Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ F.lineFigure u₁ u₂ :=
      mem_iUnion₂.2 ⟨ρ, hρ, 1, one_pos, 1, one_pos, 0, rfl⟩
    obtain ⟨⟨r, s, hs, -, a, -, c, -, e, hze⟩, -⟩ := hline.superset hz
    exact Or.inr (mem_iUnion.2 ⟨r, s, hs, (congrArg (fun z => z.1.1) hze).symm⟩)

/-- A network showing the radius: no ends in the ring, the points are those of the radius. -/
theorem line_band (hu₁ : 11 / 5 ≤ u₁) (hu : u₂ ≤ 24 / 5) (hN : N.IsInRegion D)
    (hpl : N.IsPlanarIn (F.insertionDisc.openRing u₁ u₂))
    (hpos : ∀ x ∈ F.insertionDisc.openRing u₁ u₂, 0 < D.height x)
    (hc : ∀ c, Disjoint (N.plaque c '' unitSquare) (F.insertionDisc.openRing u₁ u₂))
    (hline : {z ∈ N.strandFigure D.height | z.1.1 ∈ F.insertionDisc.openRing u₁ u₂} =
      F.lineFigure u₁ u₂) :
    (∀ r e, (N.strand r (level e)).1 ∉ F.insertionDisc.openRing u₁ u₂) ∧
      ∀ ρ ∈ Ioo u₁ u₂, ∀ φ,
        F.insertionDisc.coord.symm (Net.polar F.insertionDisc.centre ρ φ) ∈ N.trace ↔
          Net.dir φ = Net.dir (Real.pi / 2) := by
  refine ⟨fun r e hm => ?_, fun ρ hρ φ => line_points hu₁ hu hpl.slice hpos hc hline hρ φ⟩
  have hl : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [RibbonGraphB.level]
  by_cases hf : N.graph.IsFree (r, e)
  · have h := hN.free_end (r, e) hf
    rw [hpl.slice r _ hl hm] at h
    linarith [hpos _ hm]
  · obtain ⟨c, q, hq, he⟩ := N.exists_plaque_eq_of_not_isFree hf
    exact Set.disjoint_left.1 (hc c) ⟨q, hq, rfl⟩
      (by rw [show N.plaque c q = (N.strand r (level e)).1 by rw [he]]; exact hm)

/-- A network which runs up the radius in the ring shows the radius. -/
theorem lineFigure_of_strands (hu₁ : 11 / 5 ≤ u₁) (hu : u₂ ≤ 24 / 5)
    (hpos : ∀ x ∈ F.insertionDisc.openRing u₁ u₂, 0 < D.height x)
    (hpt : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ F.insertionDisc.openRing u₁ u₂ →
      ∃ y ∈ Ioo u₁ u₂, ∃ l > (0 : ℝ), N.strand r s = (F (2, y), 0) ∧
        (curveVelocity (N.strand r) s : EuclideanSpace ℝ (Fin 2) × ℝ) =
          (l • F.diff (2, y) (0, 1), 0) ∧
        N.framing r s = (0, 1) ∧ N.colouring.ribbon r = A)
    (hall : ∀ y ∈ Ioo u₁ u₂, ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 = F (2, y)) :
    {z ∈ N.strandFigure D.height | z.1.1 ∈ F.insertionDisc.openRing u₁ u₂} =
      F.lineFigure u₁ u₂ := by
  have key : ∀ r s, s ∈ Icc (0 : ℝ) 1 → ∀ y, N.strand r s = (F (2, y), 0) → ∀ l > (0 : ℝ),
      (curveVelocity (N.strand r) s : EuclideanSpace ℝ (Fin 2) × ℝ) =
        (l • F.diff (2, y) (0, 1), 0) →
      N.framing r s = (0, 1) → N.colouring.ribbon r = A →
      pointClass (N.strand r s) (curveVelocity (N.strand r) s) (N.framing r s)
        (N.colouring.ribbon r) = F.planarClass ((2, y), 0) := by
    intro r s hs y he l hl hv hf hA
    have hv' : ((l • F.diff (2, y) (0, 1), 0) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        l • (F.diff (2, y) (0, 1), (0 : ℝ)) := by
      rw [Prod.smul_mk, smul_zero]
    rw [he, hf, hA, hv, hv', BulkFrame.planarClass]
    simpa using pointClass_congr (F (2, y), (0 : ℝ))
      ((F.diff (2, y) (0, 1), 0) : EuclideanSpace ℝ (Fin 2) × ℝ)
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) A hl one_pos 0
  ext z
  refine ⟨fun ⟨⟨r, s, hs, _, hz⟩, hm⟩ => ?_, fun hz => ?_⟩
  · have hz' : z ∈ pointClass (N.strand r s) (curveVelocity (N.strand r) s) (N.framing r s)
        (N.colouring.ribbon r) := hz
    rw [fst_of_mem_pointClass hz'] at hm
    obtain ⟨y, hy, l, hl, he, hv, hf, hA⟩ := hpt r s hs hm
    rw [key r s hs y he l hl hv hf hA] at hz'
    exact mem_iUnion₂.2 ⟨y, hy, hz'⟩
  · obtain ⟨y, hy, hz', hfst⟩ := exists_of_mem_lineFigure hz
    have hyI : y ∈ Icc (1 / 2 : ℝ) (24 / 5) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hm : F (2, y) ∈ F.insertionDisc.openRing u₁ u₂ := (F.middle_mem_openRing hyI).2 hy
    obtain ⟨r, s, hs, he⟩ := hall y hy
    obtain ⟨y', hy', l, hl, he', hv, hf, hA⟩ := hpt r s hs (he ▸ hm)
    have hq : ∀ t ∈ Ioo u₁ u₂, ((2 : ℝ), t) ∈ F.dom := fun t ht =>
      F.rect_subset (mem_frameRect_of_discSq (by
        rw [discSq_middle (by linarith [ht.1])]
        nlinarith [ht.1, ht.2]))
    obtain rfl : y' = y := congrArg Prod.snd
      (F.injOn (hq y' hy') (hq y hy) (((congrArg Prod.fst he').symm.trans he)))
    rw [← key r s hs _ he' l hl hv hf hA] at hz'
    obtain ⟨α, hα, β, hβ, γ, hzz⟩ := hz'
    refine ⟨⟨r, s, hs, ?_, α, hα, β, hβ, γ, hzz⟩, by rw [hfst]; exact hm⟩
    rw [he']
    simpa using hpos _ hm

/-- Two networks showing the radius agree in the ring. -/
theorem agreeOn_of_line {N' : Network X}
    (hc : ∀ c, Disjoint (N.plaque c '' unitSquare) (F.insertionDisc.openRing u₁ u₂))
    (hc' : ∀ c, Disjoint (N'.plaque c '' unitSquare) (F.insertionDisc.openRing u₁ u₂))
    (hline : {z ∈ N.strandFigure D.height | z.1.1 ∈ F.insertionDisc.openRing u₁ u₂} =
      F.lineFigure u₁ u₂)
    (hline' : {z ∈ N'.strandFigure D.height | z.1.1 ∈ F.insertionDisc.openRing u₁ u₂} =
      F.lineFigure u₁ u₂) :
    Network.AgreeOn D.height N N' (F.insertionDisc.openRing u₁ u₂) := by
  have hnone : ∀ (K : Network X),
      (∀ c, Disjoint (K.plaque c '' unitSquare) (F.insertionDisc.openRing u₁ u₂)) →
      {w ∈ K.couponFigure | ∃ q, (w.1 q).1 ∈ F.insertionDisc.openRing u₁ u₂} = ∅ := by
    refine fun K hK => eq_empty_of_forall_notMem ?_
    rintro w ⟨⟨c, -, ρ, hρ, -⟩, q, hq⟩
    rw [hρ q] at hq
    exact Set.disjoint_left.1 (hK c) ⟨_, (ρ q).2, rfl⟩ hq
  exact ⟨hline.trans hline'.symm, (hnone N hc).trans (hnone N' hc').symm⟩

end DefectTQFT.FRS

end
