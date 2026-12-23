/-
The two faces over a face in a disc.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapseSheets
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CornerDarts
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.StairCells

/-!
# Mirror faces

Two regions at a point of a disc have the same corners on the planes through it.  So a face of
one of the two cells whose moved centre is on a disc has a mirror face in the other, with the same
moved corners, and the two weights over one point of the old complex are carried to each other
label by label.

## Main results

* `LowDimensionalTopology.Tower.image_collapseMark_eq`: labels taken to one point have the same moved
  corners.
* `LowDimensionalTopology.Tower.disjoint_of_collapse_eq`: their faces have no common corner.
* `LowDimensionalTopology.Tower.exists_pushWeights_eq`: the other weights over one point, label by label.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open LowDimensionalTopology.Tower.Bundle (pushWeights pushWeights_apply)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N} {x : τ × Fin 10 → ℕ}

section Regions

variable {t : τ}

/-- A region at a point of a level of a disc has a moved plane at that level. -/
theorem exists_side_of_level {p : Position x t} {v : Fin 4 → ℝ}
    (hv : v ∈ cutBody (middleCuts p)) {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) (hlev : discLevel x t k v = j + 1) :
    ∃ q : PositionSide p, ∀ z : Fin 4 → ℝ, ∑ b, z b = 1 →
      (cutForm (middleCuts p) (.inr q) z = 0 ↔ discLevel x t k z = j + 1) := by
  rcases position_eq_or hv hj hlev with e | e
  · refine ⟨⟨(k, false), show (p k : ℕ) < _ from e.trans_lt hj⟩, fun z hz => ?_⟩
    have hr : ((p k : ℕ) : ℝ) = j := congrArg Nat.cast e
    rw [cutForm_middleCuts_level p _ hz, if_neg Bool.false_ne_true, sub_eq_zero]
    simp only [hr]
    exact eq_comm
  · refine ⟨⟨(k, true), show 0 < (p k : ℕ) by omega⟩, fun z hz => ?_⟩
    have hr : ((p k : ℕ) : ℝ) = (j + 1 : ℕ) := congrArg Nat.cast e
    rw [cutForm_middleCuts_level p _ hz, if_pos rfl, sub_eq_zero]
    simp only [hr, Nat.cast_succ]

variable {p p' : Position x t} {w v : Fin 4 → ℝ} (hw : w ∈ cutBody (middleCuts p))
  (hw' : w ∈ cutBody (middleCuts p')) (hv : v ∈ cutBody (middleCuts p))
  (hzero : ∀ i, cutForm (middleCuts p) i w = 0 → cutForm (middleCuts p) i v = 0)
include hw hw' hv hzero

omit hw' in
/-- At a level through a common point the two points are at one level. -/
theorem discLevel_eq_of_zero {k : Fin 7} {j : ℕ} (hj : j < x (t, k.castLE (by norm_num)))
    (hlev : discLevel x t k w = j + 1) : discLevel x t k v = j + 1 := by
  obtain ⟨q, hq⟩ := exists_side_of_level hw hj hlev
  exact (hq v hv.1).1 (hzero _ ((hq w hw.1).2 hlev))

/-- **A point of a region on the planes through a common point is in the other region.** -/
theorem mem_cutBody_mirror : v ∈ cutBody (middleCuts p') := by
  refine ⟨hv.1, ?_⟩
  rintro (a | ⟨⟨k, σ⟩, hσ⟩)
  · exact hv.2 (.inl a)
  rw [cutForm_middleCuts_level p' _ hv.1]
  rcases lt_trichotomy (p k : ℕ) (p' k) with hlt | he | hlt
  · obtain ⟨hj, hlev⟩ := exists_disc_of_ne hw hw' hlt
    have hwv := hw'.2 (.inr ⟨(k, σ), hσ⟩)
    rw [cutForm_middleCuts_level p' _ hw'.1] at hwv
    simp only [discLevel_eq_of_zero hw hv hzero hj hlev, hlev] at hwv ⊢
    exact hwv
  · have hp : if σ then 0 < (p k : ℕ) else (p k : ℕ) < x (t, k.castLE (by norm_num)) := he ▸ hσ
    have := hv.2 (.inr ⟨(k, σ), hp⟩)
    rw [cutForm_middleCuts_level p _ hv.1] at this
    simpa [he] using this
  · obtain ⟨hj, hlev⟩ := exists_disc_of_ne hw' hw hlt
    have hwv := hw'.2 (.inr ⟨(k, σ), hσ⟩)
    rw [cutForm_middleCuts_level p' _ hw'.1] at hwv
    simp only [discLevel_eq_of_zero hw hv hzero hj hlev, hlev] at hwv ⊢
    exact hwv

omit hw' in
/-- The forms of the other region that vanish at the common point vanish at the point. -/
theorem cutForm_mirror_eq_zero {i : Fin 4 ⊕ PositionSide p'}
    (hi : cutForm (middleCuts p') i w = 0) : cutForm (middleCuts p') i v = 0 := by
  rcases i with a | q
  · exact hzero (.inl a) hi
  obtain ⟨j, hj, hjs⟩ : ∃ j < x (t, q.1.1.castLE (by norm_num)), j = sideDisc q :=
    ⟨_, sideDisc_lt q, rfl⟩
  have hiff : ∀ z : Fin 4 → ℝ, ∑ b, z b = 1 →
      (cutForm (middleCuts p') (.inr q) z = 0 ↔ discLevel x t q.1.1 z = j + 1) := fun z hz => by
    rw [← abs_eq_zero, abs_cutForm_middleCuts q hz, abs_eq_zero, sub_eq_zero, hjs]
  exact (hiff v hv.1).2 (discLevel_eq_of_zero hw hv hzero hj ((hiff w hw.1).1 hi))

end Regions

variable (hx : IsDiscNumbers x)
include hx

/-- **Two regions at a point have the same corners on the planes through it.** -/
theorem exists_middlePoint_mirror {t : τ} {p p' : Position x t}
    {S : Finset (Fin 4 ⊕ PositionSide p)} {S' : Finset (Fin 4 ⊕ PositionSide p')}
    {w : Fin 4 → ℝ} (hw : w ∈ cutBody (middleCuts p)) (hw' : w ∈ cutBody (middleCuts p'))
    (hS : ∀ i, cutForm (middleCuts p) i w = 0 → i ∈ S)
    (hS' : ∀ i ∈ S', cutForm (middleCuts p') i w = 0)
    {j : CutCorner (positionCuts p)} (hj : S ⊆ cutSides (positionCuts p) j) :
    ∃ j' : CutCorner (positionCuts p'), S' ⊆ cutSides (positionCuts p') j' ∧
      middlePoint hx p' j' = middlePoint hx p j := by
  have hm := isCornerModel_middle hx p
  have hm' := isCornerModel_middle hx p'
  set v := middlePoint hx p j
  have hv : v ∈ cutBody (middleCuts p) := ⟨hm.corner_mem j, hm.form_corner_nonneg j⟩
  have hzero : ∀ i, cutForm (middleCuts p) i w = 0 → cutForm (middleCuts p) i v = 0 := fun i hi =>
    hm.corner_zero j i (hj (hS i hi))
  have hv' := mem_cutBody_mirror hw hw' hv hzero
  obtain ⟨j', hj'⟩ := hm'.exists_corner v hv'.1 hv'.2
  refine ⟨j', fun i hi => hj' i (cutForm_mirror_eq_zero hw hv hzero (hS' i hi)), ?_⟩
  have hy' : middlePoint hx p' j' ∈ cutBody (middleCuts p') :=
    ⟨hm'.corner_mem j', hm'.form_corner_nonneg j'⟩
  refine eq_cutPoint_of_cutSides (middleCorner hx p j) hy'.1 fun i hi => ?_
  have hi' : cutForm (middleCuts p) i v = 0 :=
    hm.corner_zero j i (by rwa [cutSides_middleCorner] at hi)
  rcases i with a | q
  · exact hm'.corner_zero j' _ (hj' (.inl a) hi')
  obtain ⟨k, hk⟩ : ∃ k, k = sideDisc q := ⟨_, rfl⟩
  have hiff : ∀ z : Fin 4 → ℝ, ∑ b, z b = 1 →
      (cutForm (middleCuts p) (.inr q) z = 0 ↔ discLevel x t q.1.1 z = k + 1) := fun z hz => by
    rw [← abs_eq_zero, abs_cutForm_middleCuts q hz, abs_eq_zero, sub_eq_zero, hk]
  have hlev := (hiff v hv.1).1 hi'
  obtain ⟨q', hq'⟩ := exists_side_of_level hv' (hk ▸ sideDisc_lt q) hlev
  exact (hiff _ hy'.1).2 ((hq' _ hy'.1).1
    (hm'.corner_zero j' _ (hj' _ ((hq' v hv'.1).2 hlev))))

variable (h : IsLabelledNumbers V x)
omit hx
include h

/-- The moved marks are one to one on the corners of a cell. -/
theorem injOn_collapseMark (c : Σ t : τ, Position x t) :
    InjOn (collapseMark h) (range fun j => placeMap V c.1 (positionPoint c j)) := by
  rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ e
  rw [collapseMark_corner, collapseMark_corner] at e
  exact congrArg (fun j => placeMap V c.1 (positionPoint c j))
    (middlePoint_injective h c (placeMap_injective h.label_injective c.1 e))

/-- The moved centre of a face lies in the region, on the planes of the face alone. -/
theorem faceCentre_middle_spec (c : Σ t : τ, Position x t)
    {S : Finset (Fin 4 ⊕ PositionSide c.2)} (hS : ∃ j, S ⊆ positionSides c j) :
    faceCentre (positionSides c) (middlePoint h.numbers c.2) S ∈ cutBody (middleCuts c.2) ∧
      ∀ i, cutForm (middleCuts c.2) i
          (faceCentre (positionSides c) (middlePoint h.numbers c.2) S) = 0 ↔ i ∈ S :=
  ⟨⟨(isCornerModel_middle h.numbers c.2).faceCentre_mem hS,
      (isCornerModel_middle h.numbers c.2).form_faceCentre_nonneg hS⟩,
    fun _ => (isCornerModel_middle h.numbers c.2).form_faceCentre_eq_zero hS⟩

/-- The moved corners of a face. -/
theorem image_collapseMark_faceSet (c : Σ t : τ, Position x t)
    (S : Finset (Fin 4 ⊕ PositionSide c.2)) :
    (Retriangulate.faceSet positionSides positionPoint (fun p => placeMap V p.1) c S).image
        (collapseMark h) =
      (faceCorners (positionSides c) S).image fun j =>
        placeMap V c.1 (middlePoint h.numbers c.2 j) := by
  rw [Retriangulate.faceSet, Finset.image_image]
  exact Finset.image_congr fun j _ => collapseMark_corner h c j

/-- **The moved corners of two faces at a point**, when only the forms of the faces vanish
there. -/
theorem image_collapseMark_subset {t : τ} {p p' : Position x t}
    {S : Finset (Fin 4 ⊕ PositionSide p)} {S' : Finset (Fin 4 ⊕ PositionSide p')}
    {w : Fin 4 → ℝ} (hw : w ∈ cutBody (middleCuts p)) (hw' : w ∈ cutBody (middleCuts p'))
    (hS : ∀ i, cutForm (middleCuts p) i w = 0 → i ∈ S)
    (hS' : ∀ i ∈ S', cutForm (middleCuts p') i w = 0) :
    (Retriangulate.faceSet positionSides positionPoint (fun p => placeMap V p.1)
        (⟨t, p⟩ : Σ t : τ, Position x t) S).image (collapseMark h) ⊆
      (Retriangulate.faceSet positionSides positionPoint (fun p => placeMap V p.1)
        (⟨t, p'⟩ : Σ t : τ, Position x t) S').image (collapseMark h) := by
  rw [image_collapseMark_faceSet h, image_collapseMark_faceSet h]
  intro z hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨j', hj', e⟩ := exists_middlePoint_mirror h.numbers hw hw' hS hS'
    (Finset.mem_filter.1 hj).2
  exact Finset.mem_image.2 ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'⟩,
    congrArg (placeMap V t) e⟩

variable {A : Type*} [Fintype A] [DecidableEq A] {f : A → Finset (Fin N → ℝ)}

omit [DecidableEq A] in
/-- A plane through the moved place of weights is a plane of each face at them. -/
theorem mem_face_of_zero (c : Σ t : τ, Position x t) {y : A → ℝ} (hy : y ∈ cutWeights V x f)
    (hc : ∀ a, y a ≠ 0 → IsFaceOf positionSides positionPoint (fun p => placeMap V p.1) c (f a))
    {a : A} (ha : y a ≠ 0) {S : Finset (Fin 4 ⊕ PositionSide c.2)}
    (hS : ∃ j, S ⊆ positionSides c j)
    (hSa : Retriangulate.faceSet positionSides positionPoint (fun p => placeMap V p.1) c S = f a)
    {i : Fin 4 ⊕ PositionSide c.2}
    (hi : cutForm (middleCuts c.2) i (flagPoint (positionSides c) (middlePoint h.numbers c.2)
      (h.isCellFamily.cellWeights f c y)) = 0) : i ∈ S := by
  classical
  refine ((isCornerModel_middle h.numbers c.2).form_flagPoint_eq_zero
    (h.isCellFamily.cellWeights_spec hy hc).1).1 hi S ?_
  exact (lt_of_lt_of_le ((hy.1.1 a).lt_of_ne' ha) (Finset.single_le_sum (f := y)
    (fun b _ => hy.1.1 b) (Finset.mem_filter.2 ⟨Finset.mem_univ a, hS, hSa.symm⟩))).ne'

/-- The weight of one label is taken to the centre of its moved corners. -/
theorem collapseMap_single (a : A) :
    collapseMap h f (Pi.single a 1) = centreOf ((f a).image (collapseMark h)) := by
  rw [collapseMap_apply, Finset.sum_eq_single a
    (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun ha => absurd (Finset.mem_univ a) ha), Pi.single_eq_same, one_smul]

variable (hf : Injective f)
  (hfull : ∀ c C, IsFaceOf positionSides positionPoint
    (fun p : Σ t : τ, Position x t => placeMap V p.1) c C → ∃ a, f a = C)
include hf hfull

/-- **A label taken into a tetrahedron** is a face of a cell there with the centre of the moved
face at the point. -/
theorem exists_face_collapse {a : A}
    (ha : Pi.single a 1 ∈ cutWeights V x f) {u : τ} {w : Fin 4 → ℝ}
    (hw : collapseMap h f (Pi.single a 1) = placeMap V u w) :
    ∃ (p : Position x u) (S : Finset (Fin 4 ⊕ PositionSide p)),
      (∃ j, S ⊆ cutSides (positionCuts p) j) ∧
      Retriangulate.faceSet positionSides positionPoint (fun p => placeMap V p.1)
        (⟨u, p⟩ : Σ t : τ, Position x t) S = f a ∧
      w ∈ cutBody (middleCuts p) ∧ ∀ i, cutForm (middleCuts p) i w = 0 ↔ i ∈ S := by
  obtain ⟨p, l, hl, e₀, -⟩ := exists_position_collapse h hf hfull ha hw
  have hmem : chainPoint f (Pi.single a 1) ∈ cell positionForm (fun _ => sumOne)
      (fun p => placeMap V p.1) (⟨u, p⟩ : Σ t, Position x t) :=
    ⟨_, (flagPoint_mem_cutBody h ⟨u, p⟩ hl).2, e₀.symm⟩
  obtain ⟨S, ⟨j, hj⟩, hSa⟩ :=
    isFaceOf_of_chainPoint_mem h.isCellFamily hf hfull ha hmem a (by simp)
  have hm := isCornerModel_middle h.numbers p
  have e : w = faceCentre (positionSides (⟨u, p⟩ : Σ t : τ, Position x t))
      (middlePoint h.numbers p) S := by
    refine placeMap_injective h.label_injective u (hw.symm.trans ?_)
    rw [collapseMap_single h, ← hSa]
    exact (placeMap_faceCentre_middle h ⟨u, p⟩ S).symm
  obtain ⟨h₁, h₂⟩ := faceCentre_middle_spec h (⟨u, p⟩ : Σ t : τ, Position x t) (S := S) ⟨j, hj⟩
  rw [← e] at h₁ h₂
  exact ⟨p, S, ⟨j, hj⟩, hSa, h₁, h₂⟩

/-- **Labels taken to one point have the same moved corners.** -/
theorem image_collapseMark_eq {a b : A}
    (ha : Pi.single a 1 ∈ cutWeights V x f) (hb : Pi.single b 1 ∈ cutWeights V x f)
    (e : collapseMap h f (Pi.single a 1) = collapseMap h f (Pi.single b 1)) :
    (f a).image (collapseMark h) = (f b).image (collapseMark h) := by
  obtain ⟨u, w, -, hw⟩ := mem_iUnion.1 (collapseMap_mem h ha)
  obtain ⟨p, S, -, hSa, hp, hS⟩ := exists_face_collapse h hf hfull ha hw.symm
  obtain ⟨p', S', -, hSb, hp', hS'⟩ :=
    exists_face_collapse h hf hfull hb (e.symm.trans hw.symm)
  rw [← hSa, ← hSb]
  exact (image_collapseMark_subset h hp hp' (fun i => (hS i).1) fun i => (hS' i).2).antisymm
    (image_collapseMark_subset h hp' hp (fun i => (hS' i).1) fun i => (hS i).2)

/-- **Two labels taken to one point have no common corner.** -/
theorem disjoint_of_collapse_eq {a b : A}
    (ha : Pi.single a 1 ∈ cutWeights V x f) (hb : Pi.single b 1 ∈ cutWeights V x f)
    (e : collapseMap h f (Pi.single a 1) = collapseMap h f (Pi.single b 1)) (hne : a ≠ b) :
    Disjoint (f a) (f b) := by
  obtain ⟨u, w, -, hw⟩ := mem_iUnion.1 (collapseMap_mem h ha)
  obtain ⟨p, S, hSj, hSa, hp, hS⟩ := exists_face_collapse h hf hfull ha hw.symm
  obtain ⟨p', S', hSj', hSb, hp', hS'⟩ :=
    exists_face_collapse h hf hfull hb (e.symm.trans hw.symm)
  refine Finset.disjoint_left.2 fun C hC hC' => hne ?_
  rw [← hSa] at hC
  rw [← hSb] at hC'
  obtain ⟨-, y, hy, hyC⟩ := h.isCellFamily.mem_of_mem_faceSet hC
  obtain ⟨-, y', hy', hyC'⟩ := h.isCellFamily.mem_of_mem_faceSet hC'
  obtain rfl : y = y' := placeMap_injective h.label_injective u (hyC.trans hyC'.symm)
  obtain rfl : p = p' := position_unique (y := y) (cutBody_fullCuts p ▸ hy)
    (cutBody_fullCuts p' ▸ hy')
  obtain rfl : S = S' := Finset.ext fun i => ((hS i).symm.trans (hS' i) :)
  exact hf (hSa.symm.trans hSb)

/-- **The other weights over one point**, label by label. -/
theorem exists_pushWeights_eq {y y' : A → ℝ}
    (hy : y ∈ cutWeights V x f) (hy' : y' ∈ cutWeights V x f)
    (e : collapseMap h f y = collapseMap h f y') (hne : y ≠ y') :
    ∃ σ : A → A, pushWeights σ y = y' ∧ ∀ a, y a ≠ 0 → σ a ≠ a ∧
      collapseMap h f (Pi.single (σ a) 1) = collapseMap h f (Pi.single a 1) := by
  classical
  obtain ⟨u, w, hw, hwe⟩ := mem_iUnion.1 (collapseMap_mem h hy)
  obtain ⟨p, l, hl, e₀, e₁⟩ := exists_position_collapse h hf hfull hy hwe.symm
  obtain ⟨p', l', hl', e₀', e₁'⟩ :=
    exists_position_collapse h hf hfull hy' (e.symm.trans hwe.symm)
  have hpp : p ≠ p' := by
    rintro rfl
    exact hne (eq_of_flagPoint_middle h hf hy hy' hl hl' e₀ e₀' (e₁.symm.trans e₁'))
  have hwp : w ∈ cutBody (middleCuts p) := e₁ ▸ (flagPoint_mem_cutBody h ⟨u, p⟩ hl).1
  have hwp' : w ∈ cutBody (middleCuts p') := e₁' ▸ (flagPoint_mem_cutBody h ⟨u, p'⟩ hl').1
  have hm := isCornerModel_middle h.numbers p
  have hm' := isCornerModel_middle h.numbers p'
  have hfam := h.isCellFamily
  have hc := isFaceOf_of_chainPoint_mem hfam hf hfull hy (p := (⟨u, p⟩ : Σ t, Position x t))
    ⟨_, (flagPoint_mem_cutBody h ⟨u, p⟩ hl).2, e₀.symm⟩
  have hw₀ : w = flagPoint (positionSides (⟨u, p⟩ : Σ t, Position x t))
      (middlePoint h.numbers p) (hfam.cellWeights f ⟨u, p⟩ y) :=
    placeMap_injective h.label_injective u (hwe.trans (collapseMap_eq h hc))
  have hmirror : ∀ a, y a ≠ 0 → ∃ b, b ≠ a ∧
      IsFaceOf positionSides positionPoint (fun p => placeMap V p.1)
        (⟨u, p'⟩ : Σ t, Position x t) (f b) ∧
      (f b).image (collapseMark h) = (f a).image (collapseMark h) := by
    intro a ha
    obtain ⟨S, hS, hSa⟩ := hc a ha
    have hwS : ∀ i, cutForm (middleCuts p) i w = 0 → i ∈ S := fun i hi =>
      mem_face_of_zero h (⟨u, p⟩ : Σ t, Position x t) hy hc ha hS hSa
        ((congrArg (cutForm (middleCuts p) i) hw₀).symm.trans hi)
    obtain ⟨z, hzdef⟩ : ∃ z, z = faceCentre (positionSides (⟨u, p⟩ : Σ t, Position x t))
      (middlePoint h.numbers p) S := ⟨_, rfl⟩
    obtain ⟨hz, hzS⟩ := faceCentre_middle_spec h (⟨u, p⟩ : Σ t, Position x t) (S := S) hS
    rw [← hzdef] at hz hzS
    have hz' : z ∈ cutBody (middleCuts p') := mem_cutBody_mirror hwp hwp' hz fun i hi =>
      (hzS i).2 (hwS i hi)
    obtain ⟨j', hj'⟩ := hm'.exists_corner z hz'.1 hz'.2
    set S' : Finset (Fin 4 ⊕ PositionSide p') :=
      Finset.univ.filter fun i => cutForm (middleCuts p') i z = 0
    have hS' : ∃ j, S' ⊆ positionSides (⟨u, p'⟩ : Σ t, Position x t) j :=
      ⟨j', fun i hi => hj' i (by simpa [S'] using hi)⟩
    obtain ⟨b, hb⟩ := hfull ⟨u, p'⟩ _ ⟨S', hS', rfl⟩
    refine ⟨b, ?_, ⟨S', hS', hb.symm⟩, ?_⟩
    · rintro rfl
      obtain ⟨C, hC⟩ := IsFaceOf.nonempty (T := positionSides) (v := positionPoint)
        (e := fun p => placeMap V p.1) (p := (⟨u, p⟩ : Σ t, Position x t)) ⟨S, hS, hSa⟩
      obtain ⟨-, v, hv, hvC⟩ := hfam.mem_of_mem_faceSet (hSa.symm ▸ hC)
      obtain ⟨-, v', hv', hvC'⟩ := hfam.mem_of_mem_faceSet
        (p := (⟨u, p'⟩ : Σ t, Position x t)) (S := S') (hb ▸ hC)
      obtain rfl : v = v' := placeMap_injective h.label_injective u (hvC.trans hvC'.symm)
      exact hpp (position_unique (y := v) (cutBody_fullCuts p ▸ hv) (cutBody_fullCuts p' ▸ hv'))
    · rw [hb, ← hSa]
      exact (image_collapseMark_subset h hz' hz (fun i hi => by simpa [S'] using hi)
        fun i hi => (hzS i).2 hi).antisymm
        (image_collapseMark_subset h hz hz' (fun i hi => (hzS i).1 hi)
          fun i hi => by simpa [S'] using hi)
  choose! σ hσne hσface hσimg using hmirror
  have hq : collapseMap h f (pushWeights σ y) = collapseMap h f y := by
    rw [pushWeights_apply, map_sum, collapseMap_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : y a = 0
    · simp [ha]
    rw [show (Pi.single (σ a) (y a) : A → ℝ) = y a • Pi.single (σ a) 1 by
      rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, collapseMap_single h, hσimg a ha]
  have hsupp : ∀ b, pushWeights σ y b ≠ 0 → ∃ a, y a ≠ 0 ∧ σ a = b := fun b hb => by
    rw [pushWeights_apply, Finset.sum_apply] at hb
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    refine ⟨a, fun h0 => ha (by simp [h0]), by_contra fun hne => ha ?_⟩
    exact Pi.single_eq_of_ne (M := fun _ => ℝ) (Ne.symm hne) _
  have hpush : pushWeights σ y ∈ cutWeights V x f := by
    refine ⟨⟨fun b => ?_, ?_⟩, fun b hb => ?_, fun b b' hb hb' => ?_⟩
    · rw [pushWeights_apply, Finset.sum_apply]
      exact Finset.sum_nonneg fun a _ => by
        rw [Pi.single_apply]
        split_ifs <;> simp [hy.1.1 a]
    · simp only [pushWeights_apply, Finset.sum_apply]
      rw [Finset.sum_comm, ← hy.1.2]
      exact Finset.sum_congr rfl fun a _ => by simp
    · obtain ⟨a, ha, rfl⟩ := hsupp b hb
      exact ⟨_, hσface a ha⟩
    · obtain ⟨a, ha, rfl⟩ := hsupp b hb
      obtain ⟨a', ha', rfl⟩ := hsupp b' hb'
      have key : ∀ a a', y a ≠ 0 → y a' ≠ 0 → f a ⊆ f a' → f (σ a) ⊆ f (σ a') := by
        intro a a' ha ha' hsub z hz
        have hz' : collapseMark h z ∈ (f (σ a')).image (collapseMark h) := by
          rw [hσimg a' ha']
          exact Finset.image_subset_image hsub (hσimg a ha ▸ Finset.mem_image_of_mem _ hz)
        obtain ⟨z', hz', he'⟩ := Finset.mem_image.1 hz'
        have hcorner : ∀ {C}, IsFaceOf positionSides positionPoint (fun p => placeMap V p.1)
            (⟨u, p'⟩ : Σ t, Position x t) C → ∀ z ∈ C,
              z ∈ range fun j => placeMap V u (positionPoint (⟨u, p'⟩ : Σ t, Position x t) j) := by
          rintro C ⟨S, -, rfl⟩ z hz
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
          exact ⟨j, rfl⟩
        rwa [injOn_collapseMark h ⟨u, p'⟩ (hcorner (hσface a ha) z hz)
          (hcorner (hσface a' ha') z' hz') he'.symm]
      exact (hy.2.2 a a' ha ha').imp (key a a' ha ha') (key a' a ha' ha)
  refine ⟨σ, ?_, fun a ha => ⟨hσne a ha, ?_⟩⟩
  swap
  · rw [collapseMap_single h, collapseMap_single h, hσimg a ha]
  obtain ⟨p₂, l₂, hl₂, e₂, e₂'⟩ :=
    exists_position_collapse h hf hfull hpush (hq.trans hwe.symm)
  have hall : p₂ = p' := by
    obtain ⟨c, hc'⟩ : ∃ c : Σ t : τ, Position x t, c = ⟨u, p'⟩ := ⟨_, rfl⟩
    have hface : ∀ b, pushWeights σ y b ≠ 0 →
        IsFaceOf positionSides positionPoint (fun p => placeMap V p.1) c (f b) := fun b hb => by
      obtain ⟨a, ha, rfl⟩ := hsupp b hb
      exact hc' ▸ hσface a ha
    subst hc'
    obtain ⟨l₃, hl₃, e₃, -⟩ := exists_flag_collapse h hpush hface
    have hm₂ := (flagPoint_mem_cutBody h ⟨u, p₂⟩ hl₂).2
    have hm₃ := (flagPoint_mem_cutBody h ⟨u, p'⟩ hl₃).2
    rw [placeMap_injective h.label_injective u (e₂.symm.trans e₃)] at hm₂
    exact position_unique (cutBody_fullCuts p₂ ▸ hm₂) (cutBody_fullCuts p' ▸ hm₃)
  subst hall
  exact eq_of_flagPoint_middle h hf hpush hy' hl₂ hl' e₂ e₀' (e₂'.symm.trans e₁')

end LowDimensionalTopology.Tower
