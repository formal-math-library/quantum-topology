/-
The faces of a cut complex under two namings of its corners.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Lemmas.LowDimensionalTopology.Tower.EdgeLevels

/-!
# Cells and faces do not depend on the names of the corners

A cell of a cut complex is a maximal convex part of a tetrahedron off the open bands, and a face
is the set of marks from which the segment to its centre goes on inside the cell.  So numbers in
two namings of the corners with the same bands have the same faces and the same weights on nested
faces.

## Main results

* `LowDimensionalTopology.Tower.exists_cell_eq`: a cell is a cell in the other names.
* `LowDimensionalTopology.Tower.exists_isFaceOf_iff`, `LowDimensionalTopology.Tower.cutWeights_eq_of_bands`: so is a
  face, and the weights agree.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {N : ℕ} {V V' : τ → Fin 4 → Fin N} {x x' : τ × Fin 10 → ℕ}

/-- A point placed by one naming of the corners is placed by the other. -/
theorem exists_placeMap_eq_of_range (hV : ∀ t, Injective (V t))
    (hr : ∀ t, range (V' t) = range (V t)) (t : τ) {y : Fin 4 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 4)) :
    ∃ z ∈ stdSimplex ℝ (Fin 4), placeMap V t z = placeMap V' t y := by
  have hs := placeMap_mem_stdSimplex (v := V') t hy
  refine mem_placeMap_image_of_zero hV t hs.1 hs.2 fun i hi =>
    placeMap_apply_of_notMem t y fun b e => ?_
  obtain ⟨c, hc⟩ := (hr t).subset (mem_range_self b)
  exact hi c (hc.trans e)

/-- A cell lies in a cell of the same tetrahedron in the other names. -/
theorem exists_cell_superset (h : IsLabelledNumbers V x) (hr : ∀ t, range (V' t) = range (V t))
    (hc : cutComplement V' x' = cutComplement V x) (p : Σ t : τ, Position x' t) :
    ∃ q : Position x p.1, cell positionForm (fun _ => sumOne) (fun p => placeMap V' p.1) p ⊆
      cell positionForm (fun _ => sumOne) (fun p => placeMap V p.1)
        (⟨p.1, q⟩ : Σ t : τ, Position x t) := by
  rcases (cutBody (positionCuts p.2)).eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
  · refine ⟨fun _ => 0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact absurd (show y ∈ cutBody (positionCuts p.2) from hy) (by simp [he])
  obtain ⟨h₁, h₂, -, -⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  have hoff : ∀ z : stdSimplex ℝ (Fin 4), ∀ y ∈ cutBody (positionCuts p.2),
      placeMap V p.1 z = placeMap V' p.1 y → z ∉ flatBand x p.1 {r | |r| < 1 / 4} := by
    intro z y hy e hz
    have hmem : placeMap V' p.1 y ∈ cutComplement V' x' :=
      mem_iUnion.2 ⟨p.1, ⟨y, mem_stdSimplex_of_mem_cutBody hy⟩,
        notMem_flatBand_of_mem_cutBody
          (y := ⟨y, mem_stdSimplex_of_mem_cutBody hy⟩) hy, rfl⟩
    rw [hc] at hmem
    obtain ⟨u, z', hz', e'⟩ := mem_iUnion.1 hmem
    exact hz' ((h.mem_flatBand_iff h₁ h₂ (e'.trans e.symm)).1 hz)
  obtain ⟨z₀, hz₀, e₀⟩ := exists_placeMap_eq_of_range h.label_injective hr p.1
    (mem_stdSimplex_of_mem_cutBody hy₀)
  obtain ⟨q, hq⟩ := exists_position (x := x) (t := p.1) (y := ⟨z₀, hz₀⟩) (hoff _ y₀ hy₀ e₀)
  refine ⟨q, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, e⟩ := exists_placeMap_eq_of_range h.label_injective hr p.1
    (mem_stdSimplex_of_mem_cutBody hy)
  refine ⟨z, mem_cutBody_of_segment (y := ⟨z₀, hz₀⟩) (z := ⟨z, hz⟩) hq fun w r hr' hw => ?_, e⟩
  refine hoff w ((1 - r) • y₀ + r • y) ⟨sumOne_line_mem _ hy₀.1 _ hy.1 r, fun i => ?_⟩ ?_
  · rw [isAffineForm_cutForm]
    exact add_nonneg (mul_nonneg (by linarith [hr'.2]) (hy₀.2 i)) (mul_nonneg hr'.1 (hy.2 i))
  · show placeMap V p.1 (w : Fin 4 → ℝ) = _
    rw [hw, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    exact congrArg₂ (fun a b => (1 - r) • a + r • b) e₀ e

/-- **A cell is a cell in the other names.** -/
theorem exists_cell_eq (h : IsLabelledNumbers V x) (h' : IsLabelledNumbers V' x')
    (hr : ∀ t, range (V' t) = range (V t)) (hc : cutComplement V' x' = cutComplement V x)
    (p : Σ t : τ, Position x' t) (hne : (cutBody (positionCuts p.2)).Nonempty) :
    ∃ q : Position x p.1, cell positionForm (fun _ => sumOne) (fun p => placeMap V' p.1) p =
      cell positionForm (fun _ => sumOne) (fun p => placeMap V p.1)
        (⟨p.1, q⟩ : Σ t : τ, Position x t) := by
  obtain ⟨q, hq⟩ := exists_cell_superset h hr hc p
  obtain ⟨p', hp'⟩ := exists_cell_superset h' (fun t => (hr t).symm) hc.symm
    (⟨p.1, q⟩ : Σ t : τ, Position x t)
  obtain ⟨y, hy⟩ := hne
  obtain ⟨y', hy', e⟩ := hp' (hq ⟨y, hy, rfl⟩)
  obtain rfl : y' = y := placeMap_injective h'.label_injective p.1 e
  obtain rfl : p' = p.2 := position_unique (y := y') (cutBody_fullCuts p' ▸ hy')
    (cutBody_fullCuts p.2 ▸ hy)
  exact ⟨q, hq.antisymm hp'⟩

/-- The marks of a face are those from which the segment to its centre goes on in the cell. -/
theorem mem_faceSet_iff_extends (h : IsLabelledNumbers V x) (p : Σ t : τ, Position x t)
    {S : Finset (Fin 4 ⊕ PositionSide p.2)} {z : Fin 4 → ℝ} (hz : z ∈ cutBody (positionCuts p.2))
    (hS : ∀ i, cutForm (positionCuts p.2) i z = 0 ↔ i ∈ S) {w : Fin N → ℝ} :
    w ∈ Retriangulate.faceSet positionSides positionPoint (fun p => placeMap V p.1) p S ↔
      w ∈ cutMarks V x ∧ w ∈ cell positionForm (fun _ => sumOne) (fun p => placeMap V p.1) p ∧
        ∃ r : ℝ, 0 < r ∧ (1 + r) • placeMap V p.1 z - r • w ∈
          cell positionForm (fun _ => sumOne) (fun p => placeMap V p.1) p := by
  classical
  have hm := h.isCellFamily.model p
  have hline : ∀ (r : ℝ) (y : Fin 4 → ℝ),
      (1 - -r) • z + (-r) • y = (1 + r) • z - r • y := fun r y => by module
  constructor
  · intro hw
    obtain ⟨hK, hcell⟩ := h.isCellFamily.mem_of_mem_faceSet hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
    refine ⟨hK, hcell, ?_⟩
    set M := 1 + ∑ i, positionForm p i (positionPoint p j) / positionForm p i z with hMdef
    have hterm : ∀ i, 0 ≤ positionForm p i (positionPoint p j) / positionForm p i z := fun i =>
      div_nonneg (hm.form_corner_nonneg j i) (hz.2 i)
    have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hterm i)
    refine ⟨M⁻¹, inv_pos.2 hM, (1 + M⁻¹) • z - M⁻¹ • positionPoint p j, ⟨?_, fun i => ?_⟩, ?_⟩
    · exact hline _ _ ▸ hm.line_mem z hz.1 _ (hm.corner_mem j) _
    · rw [← hline, hm.affine i]
      rcases (hz.2 i).eq_or_lt with e | e
      · have hi := (Finset.mem_filter.1 hj).2 ((hS i).1 e.symm)
        rw [hm.corner_zero j i hi, show positionForm p i z = 0 from e.symm]
        simp
      · have hle : positionForm p i (positionPoint p j) / positionForm p i z ≤ M :=
          (Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ i)).trans (by simp [M])
        rw [div_le_iff₀ e] at hle
        have : M⁻¹ * positionForm p i (positionPoint p j) ≤ positionForm p i z := by
          rw [inv_mul_le_iff₀ hM]
          linarith
        nlinarith [mul_pos (inv_pos.2 hM) e]
    · rw [map_sub, map_smul, map_smul]
  · rintro ⟨hK, hcell, r, hr, y', hy', e'⟩
    obtain ⟨j, rfl⟩ := (h.isCellFamily.corners p).superset ⟨hK, hcell⟩
    obtain rfl : y' = (1 + r) • z - r • positionPoint p j := by
      refine placeMap_injective h.label_injective p.1 (e'.trans ?_)
      rw [map_sub, map_smul, map_smul]
      rfl
    refine Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, fun i hi => ?_⟩, rfl⟩
    by_contra hij
    have hpos := hm.corner_pos j i hij
    have h0 := hy'.2 i
    rw [← hline, hm.affine i, show positionForm p i z = 0 from (hS i).2 hi] at h0
    nlinarith [mul_pos hr hpos]

/-- Numbers with the same bands have the same marks. -/
theorem cutMarks_eq_of_band
    (hb : placedBand V' x' {r | |r| ≤ 1 / 4} = placedBand V x {r | |r| ≤ 1 / 4}) :
    cutMarks V' x' = cutMarks V x := by
  have key : ∀ (W : τ → Fin 4 → Fin N) (u : τ × Fin 10 → ℕ) (z : Fin N → ℝ),
      z ∈ placedBand W u {r | |r| ≤ 1 / 4} ↔
        ∃ (t : τ) (y : stdSimplex ℝ (Fin 4)), y ∈ flatBand u t {r | |r| ≤ 1 / 4} ∧
          placeMap W t y = z := fun W u z => by simp [placedBand]
  ext z
  simp only [cutMarks, mem_ofPred_eq, ← key, hb]

/-- A face of a cell is a face in the other names. -/
theorem exists_isFaceOf_of_bands (h : IsLabelledNumbers V x) (h' : IsLabelledNumbers V' x')
    (hr : ∀ t, range (V' t) = range (V t)) (hc : cutComplement V' x' = cutComplement V x)
    (hb : placedBand V' x' {r | |r| ≤ 1 / 4} = placedBand V x {r | |r| ≤ 1 / 4})
    {p : Σ t : τ, Position x' t} {C : Finset (Fin N → ℝ)}
    (hC : IsFaceOf positionSides positionPoint (fun p => placeMap V' p.1) p C) :
    ∃ q : Σ t : τ, Position x t,
      IsFaceOf positionSides positionPoint (fun p => placeMap V p.1) q C := by
  classical
  obtain ⟨S, hS, rfl⟩ := hC
  have hm' := h'.isCellFamily.model p
  set z' := faceCentre (positionSides p) (positionPoint p) S with hz'def
  have hz' : z' ∈ cutBody (positionCuts p.2) :=
    ⟨hm'.faceCentre_mem hS, hm'.form_faceCentre_nonneg hS⟩
  obtain ⟨q, hq⟩ := exists_cell_eq h h' hr hc p ⟨z', hz'⟩
  obtain ⟨z, hz, e⟩ := hq.subset ⟨z', hz', rfl⟩
  have hm := h.isCellFamily.model (⟨p.1, q⟩ : Σ t : τ, Position x t)
  obtain ⟨j, hj⟩ := hm.exists_corner z hz.1 hz.2
  refine ⟨⟨p.1, q⟩, Finset.univ.filter fun i => cutForm (positionCuts q) i z = 0,
    ⟨j, fun i hi => hj i (Finset.mem_filter.1 hi).2⟩, Finset.ext fun w => ?_⟩
  rw [mem_faceSet_iff_extends h (⟨p.1, q⟩ : Σ t : τ, Position x t) hz (fun i => by simp),
    mem_faceSet_iff_extends h' p hz' (fun i => hm'.form_faceCentre_eq_zero hS),
    cutMarks_eq_of_band hb, hq]
  rw [show placeMap V p.1 z = placeMap V' p.1 z' from e]

/-- **The faces are the same.** -/
theorem exists_isFaceOf_iff (h : IsLabelledNumbers V x) (h' : IsLabelledNumbers V' x')
    (hr : ∀ t, range (V' t) = range (V t)) (hc : cutComplement V' x' = cutComplement V x)
    (hb : placedBand V' x' {r | |r| ≤ 1 / 4} = placedBand V x {r | |r| ≤ 1 / 4})
    (C : Finset (Fin N → ℝ)) :
    (∃ p : Σ t : τ, Position x' t,
      IsFaceOf positionSides positionPoint (fun p => placeMap V' p.1) p C) ↔
      ∃ q : Σ t : τ, Position x t,
        IsFaceOf positionSides positionPoint (fun p => placeMap V p.1) q C :=
  ⟨fun ⟨_, hp⟩ => exists_isFaceOf_of_bands h h' hr hc hb hp,
    fun ⟨_, hp⟩ => exists_isFaceOf_of_bands h' h (fun t => (hr t).symm) hc.symm hb.symm hp⟩

/-- **The weights on nested faces are the same.** -/
theorem cutWeights_eq_of_bands (h : IsLabelledNumbers V x) (h' : IsLabelledNumbers V' x')
    (hr : ∀ t, range (V' t) = range (V t)) (hc : cutComplement V' x' = cutComplement V x)
    (hb : placedBand V' x' {r | |r| ≤ 1 / 4} = placedBand V x {r | |r| ≤ 1 / 4})
    {A : Type*} [Fintype A] (f : A → Finset (Fin N → ℝ)) :
    cutWeights V' x' f = cutWeights V x f := by
  ext y
  simp only [cutWeights, chainSpace, mem_ofPred_eq, exists_isFaceOf_iff h h' hr hc hb]

end LowDimensionalTopology.Tower
