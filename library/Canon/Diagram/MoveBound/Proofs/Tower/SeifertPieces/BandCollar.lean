/-
The collar of the flat discs of sided numbers in space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandProduct
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandSlots
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.ExteriorPolyhedron
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Lemmas.LowDimensionalTopology.Tower.FlatDiscs
import Canon.Lemmas.LowDimensionalTopology.Tower.Glue
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex

/-!
# The product collar of sided numbers

Tetrahedra are carried linearly and injectively into space.  The levels and heights of the slabs
about the discs fit together to a product collar of the surface of the discs, with a piece for each
disc and chain of faces, and what its open middle leaves is a polyhedron of bounded size.

## Main definitions

* `LowDimensionalTopology.Tower.collarLabel`, `bandCollar`.

## Main results

* `LowDimensionalTopology.Tower.isAnnulusCollar_bandCollar`: **the collar**.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken.Hierarchy LowDimensionalTopology.Tower.LevelSlab Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {N : ℕ} {x : τ × Fin 10 → ℕ}

/-- The place of the level of a point of a slab, and twelve times its height. -/
def collarLabel (P : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (V : τ → Fin 4 → Fin N)
    (ν : τ × Fin 7 × ℕ → Bool) (r : BandSlot x × (Fin 4 → ℝ)) :
    EuclideanSpace ℝ (Fin 3) × ℝ :=
  (P (placeMap V r.1.1 (slabMap (slotHeight ν r.1) r.2).1),
    12 * (slabMap (slotHeight ν r.1) r.2).2)

open Classical in
/-- The point of the slabs with a given level and height. -/
def bandCollar (P : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (V : τ → Fin 4 → Fin N)
    (x : τ × Fin 10 → ℕ) (ν : τ × Fin 7 × ℕ → Bool) (q : EuclideanSpace ℝ (Fin 3) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  if h : ∃ r : BandSlot x × (Fin 4 → ℝ), r.2 ∈ slab (slotHeight ν r.1) ∧ collarLabel P V ν r = q
  then P (placeMap V h.choose.1.1 h.choose.2) else 0

variable {V : τ → Fin 4 → Fin N} {ν : τ × Fin 7 × ℕ → Bool}
  {P : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- The placed band in terms of the slots. -/
theorem mem_placedBand_iff_slot {S : Set ℝ} {z : Fin N → ℝ} :
    z ∈ placedBand V x {s | |s| ∈ S} ↔
      ∃ (p : BandSlot x) (v : Fin 4 → ℝ), v ∈ stdSimplex ℝ (Fin 4) ∧
        |height (slotHeight ν p) v| ∈ S ∧ placeMap V p.1 v = z := by
  simp only [placedBand, mem_iUnion, mem_image]
  constructor
  · rintro ⟨t, v, hv, rfl⟩
    obtain ⟨k, j, hkj⟩ := (mem_flatBand_iff_slot (ν := ν)).1 hv
    exact ⟨⟨t, k, j⟩, v, v.2, hkj, rfl⟩
  · rintro ⟨⟨t, k, j⟩, v, hv, hS, rfl⟩
    exact ⟨t, ⟨v, hv⟩, (mem_flatBand_iff_slot (ν := ν)).2 ⟨k, j, hS⟩, rfl⟩

/-- The surface of the discs is where the height is zero. -/
theorem placedBand_zero : placedBand V x {0} = placedBand V x {s | |s| ∈ ({0} : Set ℝ)} := by
  congr 1
  ext s
  simp

/-- A placed point of the simplex. -/
theorem placeMap_mem_space {v : Fin 4 → ℝ} (hv : v ∈ stdSimplex ℝ (Fin 4)) (t : τ) :
    placeMap V t v ∈ ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4) :=
  mem_iUnion.2 ⟨t, v, hv, rfl⟩

section Collar

variable (hy : IsLabelledNumbers V x) (hν : IsEdgeSideChoice V x ν)
  (hP : InjOn P (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)))
include hy hν hP

/-- One level and height have one point. -/
theorem point_eq_of_collarLabel {r r' : BandSlot x × (Fin 4 → ℝ)}
    (hr : r.2 ∈ slab (slotHeight ν r.1)) (hr' : r'.2 ∈ slab (slotHeight ν r'.1))
    (he : collarLabel P V ν r = collarLabel P V ν r') :
    placeMap V r.1.1 r.2 = placeMap V r'.1.1 r'.2 := by
  have hh := quarter_lt_abs_slotHeight (ν := ν) hy.numbers
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  have hm := ((bijOn_slabMap (hh r.1)).mapsTo hr).1
  have hm' := ((bijOn_slabMap (hh r'.1)).mapsTo hr').1
  exact (isSlotMatch_of_place hy hν (middle_subset_slab _ hm) (middle_subset_slab _ hm')
    (hP (placeMap_mem_space hm.1 _) (placeMap_mem_space hm'.1 _) h1)).lift hy.numbers hy.numbers
    hr hr' rfl rfl (by simp only [collarLabel] at h2; linarith)

/-- One point has one level and height. -/
theorem collarLabel_eq_of_point {r r' : BandSlot x × (Fin 4 → ℝ)}
    (hr : r.2 ∈ slab (slotHeight ν r.1)) (hr' : r'.2 ∈ slab (slotHeight ν r'.1))
    (he : P (placeMap V r.1.1 r.2) = P (placeMap V r'.1.1 r'.2)) :
    collarLabel P V ν r = collarLabel P V ν r' := by
  obtain ⟨h1, h2⟩ := (isSlotMatch_of_place hy hν hr hr'
    (hP (placeMap_mem_space hr.1 _) (placeMap_mem_space hr'.1 _) he)).level hy.numbers hy.numbers hr
  rw [LinearMap.id_apply] at h1
  exact Prod.ext (congrArg P h1) (congrArg (12 * ·) h2.symm)

/-- The collar takes a level and height to their point. -/
theorem bandCollar_label {r : BandSlot x × (Fin 4 → ℝ)} (hr : r.2 ∈ slab (slotHeight ν r.1)) :
    bandCollar P V x ν (collarLabel P V ν r) = P (placeMap V r.1.1 r.2) := by
  have hex : ∃ r' : BandSlot x × (Fin 4 → ℝ), r'.2 ∈ slab (slotHeight ν r'.1) ∧
      collarLabel P V ν r' = collarLabel P V ν r := ⟨r, hr, rfl⟩
  rw [bandCollar, dif_pos hex]
  exact congrArg P (point_eq_of_collarLabel hy hν hP hex.choose_spec.1 hr hex.choose_spec.2)

omit hν hP in
/-- A point of the surface and a height have a point of a slab. -/
theorem exists_collarLabel {q : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hq : q ∈ (P '' placedBand V x {0}) ×ˢ Icc (-3 : ℝ) 3) :
    ∃ r : BandSlot x × (Fin 4 → ℝ), r.2 ∈ slab (slotHeight ν r.1) ∧ collarLabel P V ν r = q := by
  obtain ⟨⟨z, hz, hzq⟩, hs⟩ := hq
  rw [placedBand_zero] at hz
  obtain ⟨p, m, hm, hm0, rfl⟩ := (mem_placedBand_iff_slot (ν := ν)).1 hz
  obtain ⟨v, hv, hve⟩ := (bijOn_slabMap (quarter_lt_abs_slotHeight hy.numbers p)).surjOn
    (show (m, q.2 / 12) ∈ middle (slotHeight ν p) ×ˢ Icc (-(1 / 4)) (1 / 4) from
      ⟨⟨hm, abs_eq_zero.1 hm0⟩, by linarith [hs.1], by linarith [hs.2]⟩)
  exact ⟨(p, v), hv, Prod.ext (by rw [collarLabel, hve]; exact hzq)
    (by rw [collarLabel, hve]; ring)⟩

omit hν hP in
/-- A level and height are of the surface and the interval. -/
theorem collarLabel_mem {r : BandSlot x × (Fin 4 → ℝ)} (hr : r.2 ∈ slab (slotHeight ν r.1)) :
    collarLabel P V ν r ∈ (P '' placedBand V x {0}) ×ˢ Icc (-3 : ℝ) 3 := by
  obtain ⟨hm, hh⟩ := (bijOn_slabMap (quarter_lt_abs_slotHeight hy.numbers r.1)).mapsTo hr
  refine ⟨mem_image_of_mem P ?_, ?_⟩
  swap
  · show 12 * (slabMap (slotHeight ν r.1) r.2).2 ∈ Icc (-3 : ℝ) 3
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [placedBand_zero]
  exact (mem_placedBand_iff_slot (ν := ν)).2 ⟨r.1, _, hm.1, by simp [hm.2], rfl⟩

omit hν hP in
/-- The height read by the label. -/
theorem collarLabel_snd {r : BandSlot x × (Fin 4 → ℝ)} (hr : r.2 ∈ slab (slotHeight ν r.1)) :
    (collarLabel P V ν r).2 = 12 * height (slotHeight ν r.1) r.2 := by
  rw [collarLabel, slabMap_snd (quarter_lt_abs_slotHeight hy.numbers r.1) hr]

/-- The image of a middle part of the collar is the band of that width. -/
theorem image_bandCollar {ρ : ℝ} (hρ : ρ ≤ 1 / 4) :
    bandCollar P V x ν '' ((P '' placedBand V x {0}) ×ˢ Ioo (-(12 * ρ)) (12 * ρ)) =
      P '' placedBand V x {s | |s| ∈ Iio ρ} := by
  have hsub : Ioo (-(12 * ρ)) (12 * ρ) ⊆ Icc (-3 : ℝ) 3 :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) (by linarith))
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨r, hr, rfl⟩ := exists_collarLabel hy (ν := ν) ⟨hq.1, hsub hq.2⟩
    rw [bandCollar_label hy hν hP hr]
    refine mem_image_of_mem P ((mem_placedBand_iff_slot (ν := ν)).2 ⟨r.1, r.2, hr.1, ?_, rfl⟩)
    have h := hq.2
    rw [collarLabel_snd hy hr] at h
    show |height (slotHeight ν r.1) r.2| < ρ
    exact abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨p, v, hv, hh, rfl⟩ := (mem_placedBand_iff_slot (ν := ν)).1 hz
    have hh : |height (slotHeight ν p) v| < ρ := hh
    have hr : v ∈ slab (slotHeight ν p) := ⟨hv, hh.le.trans hρ⟩
    refine ⟨collarLabel P V ν (p, v), ⟨(collarLabel_mem hy (r := (p, v)) hr).1, ?_⟩,
      bandCollar_label hy hν hP (r := (p, v)) hr⟩
    rw [collarLabel_snd hy (r := (p, v)) hr]
    obtain ⟨h1, h2⟩ := abs_lt.1 hh
    exact ⟨by linarith, by linarith⟩

variable [Fintype τ]

/-- The collar is continuous with a piece for each disc and chain. -/
theorem hasPiecesOn_bandCollar :
    HasPiecesOn (Fintype.card (BandSlot x) * pieceBound) (bandCollar P V x ν)
        ((P '' placedBand V x {0}) ×ˢ Icc (-3 : ℝ) 3) ∧
      ContinuousOn (bandCollar P V x ν) ((P '' placedBand V x {0}) ×ˢ Icc (-3 : ℝ) 3) := by
  have hh := quarter_lt_abs_slotHeight (ν := ν) hy.numbers
  let e := Fintype.equivFin (BandSlot x)
  let D : Fin (Fintype.card (BandSlot x)) → Set (EuclideanSpace ℝ (Fin 3) × ℝ) := fun i =>
    ((fun v => P (placeMap V (e.symm i).1 v)) '' middle (slotHeight ν (e.symm i))) ×ˢ
      Icc (-3 : ℝ) 3
  have hD : (P '' placedBand V x {0}) ×ˢ Icc (-3 : ℝ) 3 = ⋃ i, D i := by
    ext q
    rw [placedBand_zero]
    constructor
    · rintro ⟨⟨_, hz, he⟩, hs⟩
      obtain ⟨p, v, hv, h0, rfl⟩ := (mem_placedBand_iff_slot (ν := ν)).1 hz
      obtain ⟨i, rfl⟩ := e.symm.surjective p
      exact mem_iUnion.2 ⟨i, ⟨v, ⟨hv, abs_eq_zero.1 h0⟩, he⟩, hs⟩
    · intro hq
      obtain ⟨i, ⟨v, hv, he⟩, hs⟩ := mem_iUnion.1 hq
      exact ⟨⟨_, (mem_placedBand_iff_slot (ν := ν)).2
        ⟨e.symm i, v, hv.1, abs_eq_zero.2 hv.2, rfl⟩, he⟩, hs⟩
  have key : ∀ i, HasPiecesOn pieceBound (bandCollar P V x ν) (D i) ∧
      ContinuousOn (bandCollar P V x ν) (D i) := by
    intro i
    set p := e.symm i
    obtain ⟨g, hgK, hgc, hgl⟩ := exists_inverse (hh p)
    let L : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := P ∘ₗ placeMap V p.1
    obtain ⟨Bv, hBv⟩ := exists_affine_leftInverse (convex_stdSimplex ℝ (Fin 4)) L.toAffineMap
      fun a ha b hb hab => placeMap_injective hy.label_injective _
        (hP (placeMap_mem_space ha _) (placeMap_mem_space hb _) hab)
    let α : EuclideanSpace ℝ (Fin 3) × ℝ →ᵃ[ℝ] (Fin 4 → ℝ) × ℝ :=
      (Bv.comp AffineMap.fst).prod
        ((1 / 12 : ℝ) • (AffineMap.snd : EuclideanSpace ℝ (Fin 3) × ℝ →ᵃ[ℝ] ℝ))
    have hα : MapsTo α (D i) (middle (slotHeight ν p) ×ˢ Icc (-(1 / 4)) (1 / 4)) := by
      rintro ⟨z, s⟩ ⟨⟨m, hm, rfl⟩, hs⟩
      refine ⟨?_, ?_⟩
      · show Bv (L m) ∈ _
        rw [show Bv (L m) = m from hBv m hm.1]
        exact hm
      · show (1 / 12 : ℝ) * s ∈ _
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have heq : EqOn (L ∘ g ∘ α) (bandCollar P V x ν) (D i) := by
      rintro ⟨z, s⟩ ⟨⟨m, hm, rfl⟩, hs⟩
      obtain ⟨v, hv, hve⟩ := (bijOn_slabMap (hh p)).surjOn (hα ⟨⟨m, hm, rfl⟩, hs⟩)
      have hαm : α (P (placeMap V p.1 m), s) = (m, (1 / 12 : ℝ) * s) :=
        Prod.ext (hBv m hm.1) rfl
      have hlab : collarLabel P V ν (p, v) = (P (placeMap V p.1 m), s) := by
        rw [collarLabel, hve, hαm]
        exact Prod.ext rfl (by ring)
      rw [comp_apply, comp_apply, ← hve, hgl hv, ← hlab, bandCollar_label hy hν hP (r := (p, v)) hv]
      rfl
    refine ⟨?_, ?_⟩
    · have h1 := (hasPiecesOn_affine L.toAffineMap univ).comp
        (hgK.comp (hasPiecesOn_affine α (D i)) hα) (mapsTo_univ _ _)
      exact (h1.mono (by rw [Nat.one_mul, Nat.mul_one])).congr heq
    · exact (L.continuous_of_finiteDimensional.comp_continuousOn
        (hgc.comp α.continuous_of_finiteDimensional.continuousOn hα)).congr heq.symm
  rw [hD]
  refine ⟨HasPiecesOn.iUnion fun i => (key i).1,
    (locallyFinite_of_finite D).continuousOn_iUnion (fun i => ?_) fun i => (key i).2⟩
  refine ((IsCompact.image ?_ ?_).prod isCompact_Icc).isClosed
  · exact (isCompact_stdSimplex ℝ (Fin 4)).inter_right
      (isClosed_eq (height _).continuous_of_finiteDimensional continuous_const)
  · exact P.continuous_of_finiteDimensional.comp
      (placeMap V _).continuous_of_finiteDimensional

/-- The collar has a left inverse with a piece for each disc and chain. -/
theorem exists_inverse_bandCollar :
    ∃ ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ,
      HasPiecesOn (Fintype.card (BandSlot x) * pieceBound) ci
        (bandCollar P V x ν '' ((P '' placedBand V x {0}) ×ˢ Icc (-3 : ℝ) 3)) ∧
      LeftInvOn ci (bandCollar P V x ν) ((P '' placedBand V x {0}) ×ˢ Icc (-3 : ℝ) 3) := by
  classical
  have hh := quarter_lt_abs_slotHeight (ν := ν) hy.numbers
  let ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ := fun z =>
    if h : ∃ r : BandSlot x × (Fin 4 → ℝ), r.2 ∈ slab (slotHeight ν r.1) ∧
      P (placeMap V r.1.1 r.2) = z then collarLabel P V ν h.choose else 0
  have hci : ∀ {r : BandSlot x × (Fin 4 → ℝ)}, r.2 ∈ slab (slotHeight ν r.1) →
      ci (P (placeMap V r.1.1 r.2)) = collarLabel P V ν r := fun {r} hr => by
    have hex : ∃ r' : BandSlot x × (Fin 4 → ℝ), r'.2 ∈ slab (slotHeight ν r'.1) ∧
        P (placeMap V r'.1.1 r'.2) = P (placeMap V r.1.1 r.2) := ⟨r, hr, rfl⟩
    simp only [ci, dif_pos hex]
    exact collarLabel_eq_of_point hy hν hP hex.choose_spec.1 hr hex.choose_spec.2
  refine ⟨ci, ?_, fun q hq => ?_⟩
  swap
  · obtain ⟨r, hr, rfl⟩ := exists_collarLabel hy (ν := ν) hq
    rw [bandCollar_label hy hν hP hr, hci hr]
  let e := Fintype.equivFin (BandSlot x)
  refine (HasPiecesOn.iUnion (P := fun i => (fun v => P (placeMap V (e.symm i).1 v)) ''
    slab (slotHeight ν (e.symm i))) fun i => ?_).mono_set ?_
  · set p := e.symm i
    let L : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := P ∘ₗ placeMap V p.1
    obtain ⟨Bv, hBv⟩ := exists_affine_leftInverse (convex_stdSimplex ℝ (Fin 4)) L.toAffineMap
      fun a ha b hb hab => placeMap_injective hy.label_injective _
        (hP (placeMap_mem_space ha _) (placeMap_mem_space hb _) hab)
    let β : (Fin 4 → ℝ) × ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
      (L.toAffineMap.comp AffineMap.fst).prod
        ((12 : ℝ) • (AffineMap.snd : (Fin 4 → ℝ) × ℝ →ᵃ[ℝ] ℝ))
    have hB : MapsTo Bv ((fun v => P (placeMap V p.1 v)) '' slab (slotHeight ν p))
        (slab (slotHeight ν p)) := by
      rintro _ ⟨v, hv, rfl⟩
      exact (hBv v hv.1).symm ▸ hv
    have h1 := (hasPiecesOn_affine β univ).comp
      ((hasPiecesOn_slabMap (hh p)).1.comp (hasPiecesOn_affine Bv _) hB) (mapsTo_univ _ _)
    refine (h1.mono (by rw [Nat.one_mul, Nat.mul_one])).congr ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [hci (r := (p, v)) hv]
    show β (slabMap _ (Bv (L v))) = _
    rw [show Bv (L v) = v from hBv v hv.1]
    simp [β, L, collarLabel]
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨r, hr, rfl⟩ := exists_collarLabel hy (ν := ν) hq
    refine mem_iUnion.2 ⟨e r.1, r.2, ?_, ?_⟩
    · rwa [Equiv.symm_apply_apply]
    · rw [bandCollar_label hy hν hP hr, Equiv.symm_apply_apply]

omit hν in
/-- What a band leaves of the tetrahedra is a polyhedron. -/
theorem isPolyhedronWith_sdiff_band {W : ℕ} (hW : ∀ i, x i ≤ W) {ρ : ℝ} (hρ : ρ ≤ 1 / 4) :
    IsPolyhedronWith (Fintype.card τ * ((2 * (64 + 14 * W) + 1) ^ 3 + 1) ^ 4)
      (P '' (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)) \
        P '' placedBand V x {s | |s| ∈ Iio ρ}) := by
  classical
  -- only the sizes of the heights matter
  let ν : τ × Fin 7 × ℕ → Bool := fun _ => false
  let Off : τ → Set (Fin 4 → ℝ) := fun t =>
    {v | v ∈ stdSimplex ℝ (Fin 4) ∧ ∀ (k : Fin 7) (j : Fin (x (t, k.castLE (by norm_num)))),
      ρ ≤ |height (slotHeight ν (⟨t, k, j⟩ : BandSlot x)) v|}
  have heq : P '' (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)) \
      P '' placedBand V x {s | |s| ∈ Iio ρ} = ⋃ t ∈ (Finset.univ : Finset τ),
        (P ∘ₗ placeMap V t) '' Off t := by
    ext z
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_sdiff, mem_image, LinearMap.comp_apply]
    constructor
    · rintro ⟨⟨_, ⟨t, v, hv, rfl⟩, rfl⟩, hnot⟩
      refine ⟨t, v, ⟨hv, fun k j => ?_⟩, rfl⟩
      by_contra! hlt
      exact hnot ⟨_, (mem_placedBand_iff_slot (ν := ν)).2 ⟨⟨t, k, j⟩, v, hv, hlt, rfl⟩, rfl⟩
    · rintro ⟨t, v, ⟨hv, hoff⟩, rfl⟩
      refine ⟨⟨_, ⟨t, v, hv, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨z', hz', he⟩
      obtain ⟨p, w, hw, hlt, rfl⟩ := (mem_placedBand_iff_slot (ν := ν)).1 hz'
      have hlt : |height (slotHeight ν p) w| < ρ := hlt
      obtain ⟨u, k', j'⟩ := p
      have := (hy.mem_flatBand_iff (R := {s | |s| ∈ Iio ρ}) (t := u) (u := t) (y := ⟨w, hw⟩)
        (y' := ⟨v, hv⟩) (fun s hs => by simpa using hs)
        (fun s hs => lt_of_lt_of_le hs (hρ.trans (by norm_num)))
        (hP (placeMap_mem_space hw _) (placeMap_mem_space hv _) he)).2
          ((mem_flatBand_iff_slot (ν := ν)).2 ⟨k', j', hlt⟩)
      obtain ⟨k, j, hkj⟩ := (mem_flatBand_iff_slot (ν := ν)).1 this
      exact (not_lt.2 (hoff k j)) hkj
  rw [heq]
  refine (IsPolyhedronWith.biUnion_finset Finset.univ fun t _ => ?_).mono
    (by rw [Finset.card_univ])
  let L : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := P ∘ₗ placeMap V t
  obtain ⟨Bv, hBv⟩ := exists_affine_leftInverse (convex_stdSimplex ℝ (Fin 4)) L.toAffineMap
    fun a ha b hb hab => placeMap_injective hy.label_injective _
      (hP (placeMap_mem_space ha _) (placeMap_mem_space hb _) hab)
  let S := Finset.univ.image fun b : Fin 4 => L (Pi.single b 1)
  obtain ⟨ψ, hψ⟩ := exists_hull_coords (S := S) (d := 4)
    (Finset.card_image_le.trans (Finset.card_fin 4).le)
  have hhull : convexHull ℝ (S : Set _) = L '' stdSimplex ℝ (Fin 4) := by
    rw [Finset.coe_image, Finset.coe_univ, image_univ, ← convexHull_range_single,
      L.image_convexHull, ← range_comp]
    rfl
  rw [hhull] at hψ
  let H : (Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num)))) → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
    fun m => (height (slotHeight ν (⟨t, m⟩ : BandSlot x))).toAffineMap.comp Bv
  let φ := Sum.elim ψ fun m : (Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num)))) × Bool =>
    (if m.2 then H m.1 else -H m.1) - AffineMap.const ℝ _ ρ
  have hclosed : IsSignClosed φ (L '' Off t) := by
    rintro _ ⟨v, ⟨hv, hoff⟩, rfl⟩ z hz
    obtain ⟨w, hw, rfl⟩ := hψ (L v) ⟨v, hv, rfl⟩ z fun i => hz (.inl i)
    refine ⟨w, ⟨hw, fun k j => ?_⟩, rfl⟩
    have hkeep : ∀ b : Bool, 0 ≤ φ (.inr (⟨k, j⟩, b)) (L v) →
        0 ≤ φ (.inr (⟨k, j⟩, b)) (L w) := fun b h0 => by
      rcases hz (.inr (⟨k, j⟩, b)) with e | e
      · exact sign_nonneg_iff.1 ((congrArg (0 ≤ ·) e).mpr (sign_nonneg_iff.2 h0))
      · exact (sign_eq_zero_iff.1 e).ge
    have hval : ∀ (u : Fin 4 → ℝ), u ∈ stdSimplex ℝ (Fin 4) → ∀ b : Bool,
        φ (.inr (⟨k, j⟩, b)) (L u) =
          (if b then height (slotHeight ν (⟨t, k, j⟩ : BandSlot x)) u
            else -height (slotHeight ν (⟨t, k, j⟩ : BandSlot x)) u) - ρ := fun u hu b => by
      have hB : Bv (L u) = u := hBv u hu
      cases b <;> simp [φ, H, hB]
    rcases le_abs.1 (hoff k j) with h | h
    · have := hkeep true (by rw [hval v hv]; simpa using h)
      rw [hval w hw] at this
      simp only [if_true] at this
      exact le_abs.2 (.inl (by linarith))
    · have := hkeep false (by rw [hval v hv]; simpa using h)
      rw [hval w hw] at this
      simp only [Bool.false_eq_true, if_false] at this
      exact le_abs.2 (.inr (by linarith))
  have hbdd : Bornology.IsBounded (L '' Off t) :=
    (((isCompact_stdSimplex ℝ (Fin 4)).image L.continuous_of_finiteDimensional).isBounded).subset
      (image_mono fun v hv => hv.1)
  refine (isPolyhedronWith_of_isSignClosed hclosed hbdd).mono ?_
  gcongr
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma,
    Fintype.card_fin, finrank_euclideanSpace_fin]
  have : ∑ k : Fin 7, x (t, k.castLE (by norm_num)) ≤ 7 * W :=
    (Finset.sum_le_card_nsmul _ _ W fun k _ => hW _).trans (by simp)
  omega

/-- **The collar of sided numbers.** -/
theorem isAnnulusCollar_bandCollar {X : Set (EuclideanSpace ℝ (Fin 3))} {B W : ℕ}
    (himg : P '' (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)) = X)
    (hface : ∀ u ∈ ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4),
      ∀ v ∈ ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4),
        (∀ i, u i = 0 → v i = 0) → P u ∈ frontier X → P v ∈ frontier X)
    (hB : Fintype.card τ ≤ B) (hW : ∀ i, x i ≤ W) :
    IsAnnulusCollar (iteratedExp 2 (B + W + 100)) X (P '' placedBand V x {0})
      (bandCollar P V x ν) := by
  set n := B + W + 100 with hn
  set M := (Fintype.card τ * ((2 * (64 + 14 * W) + 1) ^ 3 + 1) ^ 4) with hM
  obtain ⟨m, hm⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  have hpow : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have hlin : 28 * n + 200 ≤ 2 ^ n := by
    rw [hm, pow_add]
    norm_num
    omega
  have htwo : iteratedExp 2 n = 2 ^ 2 ^ n := by simp [iteratedExp_succ]
  have hslots : Fintype.card (BandSlot x) * pieceBound ≤ iteratedExp 2 n := by
    have h1 : Fintype.card (BandSlot x) ≤ B * (7 * W) := by
      simp only [Fintype.card_sigma, Fintype.card_fin]
      refine (Finset.sum_le_card_nsmul _ _ (7 * W) fun t _ =>
        (Finset.sum_le_card_nsmul _ _ W fun k _ => hW _).trans (by simp)).trans ?_
      rw [Finset.card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hB
    refine (Nat.mul_le_mul h1 (le_refl pieceBound)).trans ?_
    rw [htwo, show pieceBound = 2 ^ 64 by norm_num [pieceBound]]
    calc B * (7 * W) * 2 ^ 64 ≤ 2 ^ n * (2 ^ 3 * 2 ^ n) * 2 ^ 64 := by
          have := (show B ≤ n by omega).trans (Nat.lt_two_pow_self (n := n)).le
          have := (show W ≤ n by omega).trans (Nat.lt_two_pow_self (n := n)).le
          gcongr
          norm_num
      _ = 2 ^ (n + (3 + n) + 64) := by simp only [pow_add]
      _ ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right two_pos (by omega)
  have hpoly : M ≤ iteratedExp 2 n := by
    rw [htwo]
    calc M ≤ 2 ^ n * (2 * (2 ^ n) ^ 3) ^ 4 := by
          rw [hM]
          have h0 : 1 ≤ (2 ^ n) ^ 3 := Nat.one_le_pow _ _ (by positivity)
          refine Nat.mul_le_mul (hB.trans ((show B ≤ n by omega).trans Nat.lt_two_pow_self.le))
            (Nat.pow_le_pow_left ?_ 4)
          have : (2 * (64 + 14 * W) + 1) ^ 3 ≤ (2 ^ n) ^ 3 :=
            Nat.pow_le_pow_left (by omega) 3
          omega
      _ = 2 ^ (13 * n + 4) := by ring_nf
      _ ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right two_pos (by omega)
  have hmaps : MapsTo (bandCollar P V x ν) ((P '' placedBand V x {0}) ×ˢ Icc (-3 : ℝ) 3) X := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := exists_collarLabel hy (ν := ν) hq
    rw [bandCollar_label hy hν hP hr, ← himg]
    exact mem_image_of_mem P (placeMap_mem_space hr.1 _)
  have hoff := fun ρ (hρ : ρ ≤ (1 / 4 : ℝ)) => himg ▸
    isPolyhedronWith_sdiff_band hy hP hW hρ
  obtain ⟨ci, hci, hleft⟩ := exists_inverse_bandCollar hy hν hP
  refine
    { continuousOn := (hasPiecesOn_bandCollar hy hν hP).2
      injOn := hleft.injOn
      mapsTo := hmaps
      apply_zero := fun z hz => ?_
      mem_frontier_iff := fun q hq => ?_
      exists_isOpen := ?_
      hasPiecesOn := (hasPiecesOn_bandCollar hy hν hP).1.mono hslots
      exists_inverse := ⟨ci, hci.mono hslots, hleft⟩
      polyhedron := ?_ }
  · obtain ⟨z', hz', rfl⟩ := hz
    rw [placedBand_zero] at hz'
    obtain ⟨p, v, hv, h0, rfl⟩ := (mem_placedBand_iff_slot (ν := ν)).1 hz'
    have hv0 : v ∈ middle (slotHeight ν p) := ⟨hv, abs_eq_zero.1 h0⟩
    have e := slabMap_of_middle (quarter_lt_abs_slotHeight hy.numbers p) hv0
    have hlab : collarLabel P V ν (p, v) = (P (placeMap V p.1 v), (0 : ℝ)) := by
      simp [collarLabel, e]
    rw [← hlab]
    exact bandCollar_label hy hν hP (r := (p, v)) (middle_subset_slab _ hv0)
  · obtain ⟨r, hr, rfl⟩ := exists_collarLabel hy (ν := ν) hq
    rw [bandCollar_label hy hν hP hr]
    have hh := quarter_lt_abs_slotHeight (ν := ν) hy.numbers r.1
    have hm := ((bijOn_slabMap hh).mapsTo hr).1
    have hzero : ∀ i, placeMap V r.1.1 r.2 i = 0 ↔
        placeMap V r.1.1 (slabMap (slotHeight ν r.1) r.2).1 i = 0 := fun i => by
      by_cases hi : ∃ b, V r.1.1 b = i
      · obtain ⟨b, rfl⟩ := hi
        rw [placeMap_apply_label hy.label_injective, placeMap_apply_label hy.label_injective,
          slabMap_eq_zero_iff hh hr]
      · push Not at hi
        rw [placeMap_apply_of_notMem _ _ hi, placeMap_apply_of_notMem _ _ hi]
    exact ⟨hface _ (placeMap_mem_space hr.1 _) _ (placeMap_mem_space hm.1 _) fun i => (hzero i).1,
      hface _ (placeMap_mem_space hm.1 _) _ (placeMap_mem_space hr.1 _) fun i => (hzero i).2⟩
  · have e : bandCollar P V x ν '' ((P '' placedBand V x {0}) ×ˢ Ioo (-3) 3) =
        P '' placedBand V x {s | |s| ∈ Iio (1 / 4 : ℝ)} := by
      rw [← image_bandCollar hy hν hP le_rfl]
      norm_num
    refine ⟨(X \ P '' placedBand V x {s | |s| ∈ Iio (1 / 4 : ℝ)})ᶜ,
      (hoff _ le_rfl).isClosed.isOpen_compl, ?_⟩
    rw [← e]
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact by_contra fun h3 => h1 ⟨h2, h3⟩
    · intro hz
      exact ⟨fun h => h.2 hz, (hmaps.mono_left
        (prod_mono subset_rfl Ioo_subset_Icc_self)).image_subset hz⟩
  · have e : bandCollar P V x ν '' ((P '' placedBand V x {0}) ×ˢ Ioo (-1) 1) =
        P '' placedBand V x {s | |s| ∈ Iio (1 / 12 : ℝ)} := by
      rw [← image_bandCollar hy hν hP (by norm_num : (1 / 12 : ℝ) ≤ 1 / 4)]
      norm_num
    rw [e]
    exact (hoff _ (by norm_num)).mono hpoly

end Collar

end LowDimensionalTopology.Tower
