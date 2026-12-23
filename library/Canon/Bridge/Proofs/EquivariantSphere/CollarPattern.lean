/-
Collared realisations and innermost returns.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Straighten
import Canon.Lemmas.Manifold3.EquivariantSphere.TriangleCollar

/-!
# Collared realisations

A trace which realises a placed pattern, returns allowed, is carried by a map which is the identity
on the edges to one whose arcs are collared chords of the triangles read as discs; the chords are
disjoint.  If the pattern has a return, some return has no point of the pattern between its ends,
and all other points of the triangle are then on the outer side of its chord.

## Main results

* `EquivariantSphere.exists_collaring`: the collared realisation.
* `EquivariantSphere.exists_innermost_return`: an innermost return.
-/

open Set Topology ComplexConjugate

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} {F e : Finset V} {p q w : V → ℝ}

/-- A point strictly between two points of a side has a level above one. -/
theorem one_lt_chordLevel_of_mem_openSegment (hF : F.card = 3) (he : e ⊆ F) (hec : e.card = 2)
    (hp : p ∈ cell e) (hq : q ∈ cell e) (hne : p ≠ q) (hw : w ∈ openSegment ℝ p q) :
    1 < Jordan.chordLevel (discMap F p) (discMap F q) (discMap F w) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  have hpr := cell_side_subset_rim hF he hec hp
  have hqr := cell_side_subset_rim hF he hec hq
  have hD := discMap_side_independent hF he hec hp hq hne
  have hm : a • p + b • q ∈ rim F := by
    refine cell_side_subset_rim hF he hec ⟨fun v hv => by simp [hp.1 v hv, hq.1 v hv],
      fun v => ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2.2, hq.2.2, hab]⟩
    have := hp.2.1 v
    have := hq.2.1 v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  have hP := norm_pos_iff.2 (planeMap_ne_zero hF hpr)
  have hQ := norm_pos_iff.2 (planeMap_ne_zero hF hqr)
  have hW := norm_pos_iff.2 (planeMap_ne_zero hF hm)
  set α := a * ‖planeMap F p‖ / ‖planeMap F (a • p + b • q)‖
  set β := b * ‖planeMap F q‖ / ‖planeMap F (a • p + b • q)‖
  have e : discMap F (a • p + b • q) = α • discMap F p + β • discMap F q := by
    simp only [discMap, radius_eq_one_of_mem_rim hm, radius_eq_one_of_mem_rim hpr,
      radius_eq_one_of_mem_rim hqr, planeMap_combination, smul_smul, smul_add, α, β]
    congr 1 <;> congr 1 <;> field_simp
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  have h1 := norm_discMap_rim hF hm
  rw [e] at h1
  rw [e, Jordan.chordLevel_combination, (Jordan.chordLevel_left_right hD).1,
    (Jordan.chordLevel_left_right hD).2, mul_one, mul_one]
  by_contra hle
  have hpn := norm_discMap_rim hF hpr
  have hqn := norm_discMap_rim hF hqr
  rcases (not_lt.1 hle).lt_or_eq with h | h
  · have := norm_add_le (α • discMap F p) (β • discMap F q)
    rw [h1, norm_smul, norm_smul, hpn, hqn, Real.norm_of_nonneg hα.le,
      Real.norm_of_nonneg hβ.le] at this
    linarith
  · refine h1.not_lt (mem_ball_zero_iff.1 (Jordan.openSegment_subset_unit_ball hpn hqn
      (fun h => hne (injOn_discMap_rim hF hpr hqr h)) ⟨α, β, hα, hβ, h, rfl⟩))

variable [LinearOrder V] {T : Set (Finset V)} {K : TetraComplex V} {P : K.Pattern}
  {u : Finset V × ℤ → ℝ} {τ : Set (V → ℝ)} {r : ℝ}

/-- The arcs of a realisation in one triangle are carried to collared chords, which are disjoint. -/
theorem exists_triangle_collaredMap (hfull : IsFull T P) (hu : IsPlacing P u) (hτ : IsTrace T τ)
    (hR : Realises T P u τ) (hr : 0 < r) (hr1 : r < 1) (hF : F.card = 3)
    (hFT : ∃ s ∈ T, F ⊆ s) :
    ∃ φ : (V → ℝ) → V → ℝ, BijOn φ (cell F) (cell F) ∧ ContinuousOn φ (cell F) ∧
      EqOn φ id (rim F) ∧
      φ '' (τ ∩ cell F) = cell F ∩ discMap F ⁻¹' ⋃ x ∈ {x | P.IsIncidence F x},
        Jordan.collaredChord r (discMap F (place u x)) (discMap F (place u (P.partner F x))) ∧
      ∀ x z, P.IsIncidence F x → P.IsIncidence F z → z ≠ x → z ≠ P.partner F x →
        Disjoint (segment ℝ (discMap F (place u x)) (discMap F (place u (P.partner F x))))
          (segment ℝ (discMap F (place u z)) (discMap F (place u (P.partner F z)))) := by
  obtain ⟨S, γ, x, hSfin, hSdis, hSeq, hγ, hx, hall⟩ := hR.exists_arcs hfull hu hτ hF hFT
  have := hSfin.to_subtype
  obtain ⟨φ, hb, hc, hid, himg, hseg⟩ := exists_triangle_collaring hF hr hr1
    (fun A => (hγ A).1) (fun A => (hγ A).2.1)
    (fun A => mapsTo_iff_image_subset.2 (by rw [(hγ A).2.2.1]; exact (hγ A).2.2.2.1))
    (fun A => (hγ A).2.2.2.2)
    (fun A B hAB => by
      change Disjoint _ _
      rw [(hγ A).2.2.1, (hγ B).2.2.1]
      exact hSdis A.2 B.2 fun e => hAB (Subtype.ext e))
  have hend : ∀ A, γ A 0 = place u (x A) ∧ γ A 1 = place u (P.partner F (x A)) :=
    fun A => ⟨(hx A).2.1.symm, (hx A).2.2.symm⟩
  refine ⟨φ, hb, hc, hid, ?_, fun y z hy hz hzy hzy' => ?_⟩
  · rw [← hSeq, sUnion_eq_iUnion, image_iUnion]
    ext p
    constructor
    · rintro hp
      obtain ⟨A, hp⟩ := mem_iUnion.1 hp
      have hp' := himg A ▸ (hγ A).2.2.1.symm ▸ hp
      rw [(hend A).1, (hend A).2] at hp'
      exact ⟨hp'.1, mem_iUnion₂.2 ⟨x A, (hx A).1, hp'.2⟩⟩
    · rintro ⟨hp, hp'⟩
      obtain ⟨y, hy, hp'⟩ := mem_iUnion₂.1 hp'
      obtain ⟨A, hA⟩ := hall y hy
      refine mem_iUnion.2 ⟨A, ?_⟩
      rw [← (hγ A).2.2.1, himg A, (hend A).1, (hend A).2]
      refine ⟨hp, ?_⟩
      rcases hA with rfl | rfl
      · exact hp'
      · rw [(hx A).1.partner_partner, collaredChord_comm] at hp'
        exact hp'
  · obtain ⟨A, hA⟩ := hall y hy
    obtain ⟨B, hB⟩ := hall z hz
    have hAB : A ≠ B := by
      rintro rfl
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      exacts [hzy rfl, hzy' rfl, hzy' (by rw [(hx A).1.partner_partner]), hzy rfl]
    have key : ∀ {y A}, (y = x A ∨ y = P.partner F (x A)) →
        segment ℝ (discMap F (place u y)) (discMap F (place u (P.partner F y))) =
          segment ℝ (discMap F (γ A 0)) (discMap F (γ A 1)) := by
      intro y A h
      rw [(hend A).1, (hend A).2]
      rcases h with rfl | rfl
      · rfl
      · rw [(hx A).1.partner_partner, segment_symm]
    rw [key hA, key hB]
    exact hseg hAB

/-- **Collaring**: a realisation of a placed pattern with a bad fill gives one whose arcs are
collared chords of the triangles, and the chords in each triangle are disjoint. -/
theorem exists_collaring (hT : IsManifoldComplex T) (hfull : IsFull T P) (hu : IsPlacing P u)
    (hτ : IsTrace T τ) (hR : Realises T P u τ) (hbad : HasBadFill T τ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ τ' : Set (V → ℝ), IsTrace T τ' ∧ Realises T P u τ' ∧ HasBadFill T τ' ∧
      ∀ F : Finset V, F.card = 3 → (∃ s ∈ T, F ⊆ s) →
        τ' ∩ cell F = cell F ∩ discMap F ⁻¹' ⋃ x ∈ {x | P.IsIncidence F x},
          Jordan.collaredChord r (discMap F (place u x)) (discMap F (place u (P.partner F x))) ∧
        ∀ x z, P.IsIncidence F x → P.IsIncidence F z → z ≠ x → z ≠ P.partner F x →
          Disjoint (segment ℝ (discMap F (place u x)) (discMap F (place u (P.partner F x))))
            (segment ℝ (discMap F (place u z)) (discMap F (place u (P.partner F z)))) := by
  choose φ hφ using fun F : {F : Finset V // F.card = 3 ∧ ∃ s ∈ T, F ⊆ s} =>
    exists_triangle_collaredMap hfull hu hτ hR hr hr1 F.2.1 F.2.2
  obtain ⟨h, hh, hrad, hedge, htri⟩ := exists_cellHomeo_of_triangles hT (isCellHomeo_id 2) φ
    fun F => ⟨(hφ F).1, (hφ F).2.1, (hφ F).2.2.1⟩
  have hpl : ∀ x ∈ P.pts, h (place u x) = place u x := fun x hx =>
    hedge _ (P.card_fst hx).le (place_mem_cell hu hx)
  refine ⟨h '' τ, hh.isTrace_image hT hτ, hR.image hT hτ hu hh hpl,
    hh.hasBadFill_image hT hrad hτ hbad, fun F hF hFT => ⟨?_, (hφ ⟨F, hF, hFT⟩).2.2.2.2⟩⟩
  rw [← hh.image_inter_cell (fun t ht => (hT.card_eq t ht).le)
    (fun p hp => (hτ.subset_interior hp).1) (by omega), ← (hφ ⟨F, hF, hFT⟩).2.2.2.1]
  exact image_congr fun w hw => htri ⟨F, hF, hFT⟩ hw.2

/-- **An innermost return**: if the chords are disjoint and some arc returns, then some return has
no point of the pattern between its ends, and all other points of its triangle lie on the outer
side of its chord. -/
theorem exists_innermost_return (hu : IsPlacing P u) (hnr : ¬ HasNoReturn P)
    (hdisj : ∀ F x z, P.IsIncidence F x → P.IsIncidence F z → z ≠ x → z ≠ P.partner F x →
      Disjoint (segment ℝ (discMap F (place u x)) (discMap F (place u (P.partner F x))))
        (segment ℝ (discMap F (place u z)) (discMap F (place u (P.partner F z))))) :
    ∃ F x, P.IsIncidence F x ∧ (P.partner F x).1 = x.1 ∧ u x < u (P.partner F x) ∧
      (∀ w ∈ P.pts, w.1 = x.1 → u w ∉ Ioo (u x) (u (P.partner F x))) ∧
      ∀ z, P.IsIncidence F z → z ≠ x → z ≠ P.partner F x →
        Jordan.chordLevel (discMap F (place u x)) (discMap F (place u (P.partner F x)))
          (discMap F (place u z)) < 1 := by
  classical
  -- the returns, read from their lower ends
  let R := P.incidences.filter fun i =>
    (P.partner i.1 i.2).1 = i.2.1 ∧ u i.2 < u (P.partner i.1 i.2)
  have hRne : R.Nonempty := by
    simp only [HasNoReturn, not_forall, not_not] at hnr
    obtain ⟨F, x, hx, he⟩ := hnr
    rcases lt_trichotomy (u x) (u (P.partner F x)) with h | h | h
    · exact ⟨(F, x), Finset.mem_filter.2 ⟨Pattern.mem_incidences.2 hx, he, h⟩⟩
    · exact absurd (hu.eq_of_eq hx.2.1 hx.partner.2.1 he.symm h).symm hx.partner_ne
    · exact ⟨(F, P.partner F x), Finset.mem_filter.2 ⟨Pattern.mem_incidences.2 hx.partner,
        by rw [hx.partner_partner, he], by rwa [hx.partner_partner]⟩⟩
  obtain ⟨⟨F, x⟩, hmem, hmin⟩ :=
    Finset.exists_min_image R (fun i => u (P.partner i.1 i.2) - u i.2) hRne
  obtain ⟨hx, he, hlt⟩ := Finset.mem_filter.1 hmem
  rw [Pattern.mem_incidences] at hx
  dsimp only at he hlt hmin
  set y := P.partner F x with hy_def
  have hF := card_of_mem_triangles hx.1
  have hec := P.card_fst hx.2.1
  have hpx := place_mem_cell hu hx.2.1
  have hpy : place u y ∈ cell x.1 := he ▸ place_mem_cell hu hx.partner.2.1
  have hne : place u x ≠ place u y := fun h =>
    hx.partner_ne (injOn_place hu hx.partner.2.1 hx.2.1 h.symm)
  obtain ⟨a, b, hab, hxe⟩ := exists_lt_of_card_two hec
  have hb : ∀ w ∈ P.pts, w.1 = x.1 → place u w b = u w := fun w _ hwe => by
    rw [place, hwe, hxe, location_upper hab]
  -- a point of the triangle at level at least one is on the segment
  have hupper : ∀ z, P.IsIncidence F z →
      1 ≤ Jordan.chordLevel (discMap F (place u x)) (discMap F (place u y))
        (discMap F (place u z)) → z.1 = x.1 ∧ u z ∈ Icc (u x) (u y) := by
    intro z hz h
    have hseg := mem_segment_of_one_le_chordLevel hF hx.2.2 hec hpx hpy hne
      (place_mem_rim hu hz.2.1 hz.2.2 (by omega)) h
    obtain ⟨α, β, hα, hβ, hsum, hzeq⟩ := hseg
    have hze : z.1 = x.1 := by
      refine Finset.eq_of_subset_of_card_le (subset_of_place_mem_cell hu hz.2.1 ?_)
        (by rw [hec, P.card_fst hz.2.1])
      rw [← hzeq]
      refine ⟨fun v hv => by simp [hpx.1 v hv, hpy.1 v hv], fun v => ?_, ?_⟩
      · have := hpx.2.1 v
        have := hpy.2.1 v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        positivity
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hpx.2.2, hpy.2.2, hsum]
    have hb' := congrFun hzeq b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb z hz.2.1 hze, hb x hx.2.1 rfl,
      hb y hx.partner.2.1 he] at hb'
    have hz' : u z = u x + β * (u y - u x) := by
      linear_combination (-1 : ℝ) * hb' + u x * hsum
    exact ⟨hze, by constructor <;> nlinarith⟩
  have hgap : ∀ w ∈ P.pts, w.1 = x.1 → u w ∉ Ioo (u x) (u y) := by
    intro w hw hwe hbet
    have hiw : P.IsIncidence F w := ⟨hx.1, hw, hwe ▸ hx.2.2⟩
    have hwx : w ≠ x := fun h => hbet.1.ne (h ▸ rfl)
    have hwy : w ≠ y := fun h => hbet.2.ne (h ▸ rfl)
    -- the point is on the side of the segment, so the other end of its arc is as well
    set θ := (u w - u x) / (u y - u x)
    have hd : 0 < u y - u x := sub_pos.2 hlt
    have hopen : place u w ∈ openSegment ℝ (place u x) (place u y) := by
      refine ⟨1 - θ, θ, sub_pos.2 ((div_lt_one hd).2 (by linarith [hbet.2])),
        div_pos (sub_pos.2 hbet.1) hd, sub_add_cancel _ _, ?_⟩
      funext v
      have hθ : u w = u x + θ * (u y - u x) := by
        simp only [θ, div_mul_cancel₀ _ hd.ne', add_sub_cancel]
      simp only [place, he, hwe, Pi.add_apply, Pi.smul_apply, smul_eq_mul, location, hθ]
      split_ifs <;> ring
    have hlev := one_lt_chordLevel_of_mem_openSegment hF hx.2.2 hec hpx hpy hne hopen
    have hnot := Jordan.not_chordLevel_lt_one_lt
      (norm_discMap_rim hF (cell_side_subset_rim hF hx.2.2 hec hpx))
      (norm_discMap_rim hF (cell_side_subset_rim hF hx.2.2 hec hpy))
      (discMap_side_independent hF hx.2.2 hec hpx hpy hne)
      (norm_discMap_rim hF (place_mem_rim hu hiw.partner.2.1 hiw.partner.2.2 (by omega)))
      (norm_discMap_rim hF (place_mem_rim hu hw hiw.2.2 (by omega)))
      (segment_symm ℝ (discMap F (place u w)) _ ▸ hdisj F x w hx hiw hwx hwy)
    obtain ⟨hwe', hw'⟩ := hupper _ hiw.partner (not_lt.1 fun h => hnot ⟨h, hlev⟩)
    have hww : u (P.partner F w) ≠ u w := fun h =>
      hiw.partner_ne (hu.eq_of_eq hiw.partner.2.1 hw (hwe'.trans hwe.symm) h)
    rcases hww.lt_or_gt with h | h
    · have := hmin (F, P.partner F w) (Finset.mem_filter.2 ⟨Pattern.mem_incidences.2 hiw.partner,
        by rw [hiw.partner_partner, hwe', hwe], by rwa [hiw.partner_partner]⟩)
      rw [hiw.partner_partner] at this
      linarith [hw'.1, hbet.2]
    · have := hmin (F, w) (Finset.mem_filter.2 ⟨Pattern.mem_incidences.2 hiw,
        hwe'.trans hwe.symm, h⟩)
      dsimp only at this
      linarith [hbet.1, hw'.2]
  refine ⟨F, x, hx, he, hlt, hgap, fun z hz hzx hzy => not_le.1 fun h => ?_⟩
  obtain ⟨hze, hzI⟩ := hupper z hz h
  rcases hzI.1.lt_or_eq with h₁ | h₁
  · rcases hzI.2.lt_or_eq with h₂ | h₂
    · exact hgap z hz.2.1 hze ⟨h₁, h₂⟩
    · exact hzy (hu.eq_of_eq hz.2.1 hx.partner.2.1 (hze.trans he.symm) h₂)
  · exact hzx (hu.eq_of_eq hz.2.1 hx.2.1 hze h₁.symm)

end EquivariantSphere

end
