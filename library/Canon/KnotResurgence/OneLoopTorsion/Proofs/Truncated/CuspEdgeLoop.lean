/-
The edge loop of a cusp loop in the subdivided truncated triangulation.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.CirclePieces
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.CuspTriangles
import Canon.Lemmas.SpineCalculus.OneLoop.LoopTranslation

/-!
# Cusp loops as edge loops

In each triangle a normal loop becomes four edges: from the middle of the side through which it
enters to the centre of the triangle and on to the middle of the side through which it leaves,
through the two points between.  Pushing straight in every triangle, this edge loop is freely
homotopic on the torus to the realisation of the loop, and so to every curve that it represents.

## Main definitions

* `SpineCalculus.OneLoop.Truncated.loopVertex`: the vertices of the edge loop.

## Main results

* `SpineCalculus.OneLoop.Truncated.exists_edgeLoop_homotopic`: it is homotopic to the curve.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra
open scoped unitInterval

namespace SpineCalculus.OneLoop.Truncated

/-- The segment on a truncation triangle over the first two dimensions of an order. -/
def cuspSeg (o : Perm (Fin 3)) : Shape 1 :=
  segShape (withZero (firstTwo o)) (withZero (firstDim o)) (by revert o; decide +kernel)

/-- The segments of one step. -/
def loopShape : Fin 4 → Shape 1 :=
  ![cuspSeg sideOrder, cuspSeg (sideOrder * swap 0 1), cuspSeg (sideOrder * swap 0 1),
    cuspSeg sideOrder]

/-- Where the segments start. -/
def loopFrom : Fin 4 → Fin 2 :=
  ![1, 0, 1, 0]

/-- The sets of the segments contain `0`. -/
theorem zero_mem_loopShape : ∀ (j : Fin 4) (i : Fin 2), (0 : Fin 4) ∈ ((loopShape j).1 i).1 := by
  decide +kernel

/-- The weights along a segment in the direction of the loop. -/
def loopWeights (j : Fin 4) (s : I) : stdSimplex ℝ (Fin 2) :=
  ⟨if loopFrom j = 1 then ![(s : ℝ), 1 - s] else ![1 - (s : ℝ), s],
    fun i => by
      have := s.2.1
      have := s.2.2
      fin_cases i <;> fin_cases j <;> simp [loopFrom] <;> linarith,
    by fin_cases j <;> simp [loopFrom, Fin.sum_univ_two]⟩

/-- A segment starts at its first end. -/
theorem loopWeights_zero (j : Fin 4) : loopWeights j 0 = vertexWeights (loopFrom j) := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases j <;> fin_cases i <;> simp [loopWeights, loopFrom, vertexWeights]

/-- The coordinates along the four segments, in the order of a step. -/
def loopPos (r : ℝ) : Fin 4 → ℝ :=
  ![2 / 3, max (1 / 6 - r / 9) (1 / 6 - (1 - r) / 9), min (2 * r / 9) (1 / 18 + r / 9),
    min (2 * (1 - r) / 9) (1 / 18 + (1 - r) / 9)]

/-- The first half of the coordinates. -/
theorem loopPos_of_le {r : ℝ} (h : r ≤ 1 / 2) :
    loopPos r = ![2 / 3, 1 / 6 - r / 9, 2 * r / 9, 1 / 18 + (1 - r) / 9] := by
  rw [loopPos, max_eq_left (by linarith), min_eq_left (by linarith), min_eq_right (by linarith)]

/-- The second half of the coordinates. -/
theorem loopPos_of_ge {r : ℝ} (h : 1 / 2 ≤ r) :
    loopPos r = ![2 / 3, 1 / 6 - (1 - r) / 9, 1 / 18 + r / 9, 2 * (1 - r) / 9] := by
  rw [loopPos, max_eq_right (by linarith), min_eq_right (by linarith), min_eq_left (by linarith)]

/-- The coordinates are points of the simplex under the truncation. -/
theorem loopPos_mem (π : Perm (Fin 4)) (r : I) (J : Fin 4 → Prop) :
    loopPos r ∘ π.symm ∈ TuraevViro.truncatedTetrahedron J := by
  obtain ⟨s, h0, h1⟩ := r
  have hb : (∀ b, 0 ≤ loopPos s b ∧ loopPos s b ≤ 2 / 3) ∧ ∑ b, loopPos s b = 1 := by
    rcases le_total s (1 / 2) with h | h
    · rw [loopPos_of_le h, Fin.sum_univ_four]
      refine ⟨fun b => ?_, by simp; ring⟩
      fin_cases b <;> refine ⟨?_, ?_⟩ <;> simp <;> linarith
    · rw [loopPos_of_ge h, Fin.sum_univ_four]
      refine ⟨fun b => ?_, by simp; ring⟩
      fin_cases b <;> refine ⟨?_, ?_⟩ <;> simp <;> linarith
  refine ⟨⟨fun a => (hb.1 _).1, ?_⟩, fun a _ => (hb.1 _).2⟩
  exact (Equiv.sum_comp π.symm (loopPos s)).trans hb.2

/-- Orders with the same first and last vertex have the same cells in the dimensions `0, 2, 3`. -/
theorem levels_eq_of_ends (π π' : Perm (Fin 4)) (h0 : π' 0 = π 0) (h3 : π' 3 = π 3) :
    ∀ d ∈ ({0, 2, 3} : Finset (Fin 4)), ∀ i, π.symm (π' i) ≤ d ↔ i ≤ d := by
  have key : ∀ ν : Perm (Fin 4), ν 0 = 0 → ν 3 = 3 →
      ∀ d ∈ ({0, 2, 3} : Finset (Fin 4)), ∀ i, ν i ≤ d ↔ i ≤ d := by decide +kernel
  exact key (π.symm * π') (by simp [Perm.mul_apply, h0]) (by simp [Perm.mul_apply, h3])

/-- Exchanging the third and the last vertex keeps the cells in the dimensions `0, 3`. -/
theorem levels_mul_swap (π : Perm (Fin 4)) :
    ∀ d ∈ ({0, 3} : Finset (Fin 4)), ∀ i, π.symm ((π * swap 2 3 : Perm (Fin 4)) i) ≤ d ↔ i ≤ d := by
  have key : ∀ d ∈ ({0, 3} : Finset (Fin 4)), ∀ i, swap (2 : Fin 4) 3 i ≤ d ↔ i ≤ d := by
    decide +kernel
  simpa [Perm.mul_apply] using key

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The point of a segment over the dimensions `2, 3` towards `2`. -/
theorem coe_truncPoint_cuspSeg (x : Flag T) (l : stdSimplex ℝ (Fin 2)) :
    (truncPoint (cuspSeg sideOrder) x l : Fin 4 → ℝ) =
        ![2 / 3, 5 / 36 * l.1 0 + l.1 1 / 6, 5 / 36 * l.1 0 + l.1 1 / 6, l.1 0 / 18] ∘ x.2.symm ∧
      (truncPoint (cuspSeg (sideOrder * swap 0 1)) x l : Fin 4 → ℝ) =
        ![2 / 3, 5 / 36 * l.1 0 + l.1 1 / 9, 5 / 36 * l.1 0 + l.1 1 / 9,
          l.1 0 / 18 + l.1 1 / 9] ∘ x.2.symm := by
  have hA : ((cuspSeg sideOrder).1 0).1 = {0, 2, 3} ∧ ((cuspSeg sideOrder).1 1).1 = {0, 2} ∧
      ((cuspSeg (sideOrder * swap 0 1)).1 0).1 = {0, 2, 3} ∧
      ((cuspSeg (sideOrder * swap 0 1)).1 1).1 = {0, 3} := by decide +kernel
  obtain ⟨a0, a1, b0, b1⟩ := hA
  have e1 : ({0, 2, 3} : Finset (Fin 4)).erase 0 = {2, 3} := by decide
  have e2 : ({0, 2} : Finset (Fin 4)).erase 0 = {2} := by decide
  have e3 : ({0, 3} : Finset (Fin 4)).erase 0 = {3} := by decide
  constructor
  all_goals
    show ofDrops _ ∘ x.2.symm = _
    congr 1
    obtain ⟨h0, h1, h2, h3⟩ := drop_apply
      (dimWeight (shapeWeight (cuspSeg _) l.1)) (heightWeight (shapeWeight (cuspSeg _) l.1))
    rw [ofDrops_eq, h0, h1, h2, h3]
    simp [dimWeight_shapeWeight, heightWeight_shapeWeight, Fin.sum_univ_two, a0, a1, b0, b1, e1,
      e2, e3]
    refine ⟨?_, ?_, ?_⟩ <;> ring

variable (L : T.CuspLoop)

/-- The flags of the four segments of a step. -/
def loopFlag (k : Fin (L.n + 1)) : Fin 4 → Flag T :=
  ![((L.step k).1, (L.step k).2 * swap 2 3), ((L.step k).1, (L.step k).2 * swap 2 3),
    L.step k, L.step k]

/-- The flags of a step start at its vertex. -/
theorem loopFlag_apply_zero (k : Fin (L.n + 1)) (j : Fin 4) :
    (loopFlag L k j).1 = (L.step k).1 ∧ (loopFlag L k j).2 0 = (L.step k).2 0 := by
  fin_cases j <;> simp [loopFlag, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide]

/-- The point of the piecewise path in a step. -/
def loopPoint (k : Fin (L.n + 1)) (r : I) : TuraevViro.truncatedTetrahedron
    (T.ideal (L.step k).1) :=
  ⟨loopPos r ∘ (L.step k).2.symm, loopPos_mem _ r _⟩

/-- The piecewise path runs along the segments. -/
theorem tetMap_loopPoint (k : Fin (L.n + 1)) (j : Fin 4) (s r : I)
    (hp4 : (r : ℝ) = ((j : ℕ) + (s : ℝ)) / 4) :
    tetMap T (L.step k).1 (loopPoint L k r) =
      shapePoint (loopShape j) (loopFlag L k j) (loopWeights j s) := by
  have := s.2.1
  have := s.2.2
  have hp : ∀ (π : Perm (Fin 4)) (v : Fin 4 → ℝ),
      v ∘ (π * swap 2 3).symm = ![v 0, v 1, v 3, v 2] ∘ π.symm := by
    intro π v
    funext a
    obtain ⟨b, rfl⟩ := π.surjective a
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [show (π * swap 2 3 : Perm (Fin 4)).symm (π b) = swap 2 3 b by simp [Perm.mul_def]]
    fin_cases b <;> simp [show swap (2 : Fin 4) 3 0 = 0 by decide,
      show swap (2 : Fin 4) 3 1 = 1 by decide]
  set t := (L.step k).1
  set π := (L.step k).2
  have main : ∀ (c : Shape 1) (π' : Perm (Fin 4)) (l : stdSimplex ℝ (Fin 2)),
      loopPos r ∘ π.symm = (truncPoint c ((t, π') : Flag T) l : Fin 4 → ℝ) →
        tetMap T t (loopPoint L k r) = shapePoint c ((t, π') : Flag T) l := fun c π' l e =>
    (congrArg (tetMap T t) (Subtype.ext e :
      loopPoint L k r = truncPoint c ((t, π') : Flag T) l)).trans
        (tetMap_truncPoint c ((t, π') : Flag T) l)
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
    (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j
  rcases hj with rfl | rfl | rfl | rfl
  · simp at hp4
    refine main (cuspSeg sideOrder) (π * swap 2 3) (loopWeights 0 s) ?_
    rw [(coe_truncPoint_cuspSeg _ _).1, hp, loopPos_of_le (by linarith)]
    congr 1
    funext i
    fin_cases i <;> simp [loopWeights, loopFrom, hp4] <;> ring
  · simp at hp4
    refine main (cuspSeg (sideOrder * swap 0 1)) (π * swap 2 3) (loopWeights 1 s) ?_
    rw [(coe_truncPoint_cuspSeg _ _).2, hp, loopPos_of_le (by linarith)]
    congr 1
    funext i
    fin_cases i <;> simp [loopWeights, loopFrom, hp4] <;> ring
  · simp at hp4
    refine main (cuspSeg (sideOrder * swap 0 1)) π (loopWeights 2 s) ?_
    rw [(coe_truncPoint_cuspSeg _ _).2, loopPos_of_ge (by linarith)]
    congr 1
    funext i
    fin_cases i <;> simp [loopWeights, loopFrom, hp4] <;> ring
  · simp at hp4
    refine main (cuspSeg sideOrder) π (loopWeights 3 s) ?_
    rw [(coe_truncPoint_cuspSeg _ _).1, loopPos_of_ge (by linarith)]
    congr 1
    funext i
    fin_cases i <;> simp [loopWeights, loopFrom, hp4] <;> ring

/-- The piecewise path starts and ends with the segment of its step. -/
theorem loopPoint_ends (k : Fin (L.n + 1)) :
    loopPoint L k 0 = stepPoint L k 0 ∧ loopPoint L k 1 = stepPoint L k 1 := by
  constructor
  all_goals
    refine Subtype.ext ?_
    show loopPos _ ∘ _ = CuspLoop.segmentPoint _ _
    rw [CuspLoop.segmentPoint]
    congr 1
    funext i
    fin_cases i <;> norm_num [loopPos]

/-- The steps and segments of the edge loop. -/
def loopIndex : Fin (4 * L.n + 3 + 1) ≃ Fin (L.n + 1) × Fin 4 :=
  (finCongr (by omega)).trans finProdFinEquiv.symm

/-- The place of a segment. -/
theorem val_loopIndex_symm (k : Fin (L.n + 1)) (j : Fin 4) :
    (((loopIndex L).symm (k, j) : Fin (4 * L.n + 3 + 1)) : ℕ) = (j : ℕ) + 4 * (k : ℕ) := rfl

/-- The segment after the last of a step is the first of the next step. -/
theorem loopIndex_symm_add_one (k : Fin (L.n + 1)) (j : Fin 4) :
    (loopIndex L).symm (k, j) + 1 =
      (loopIndex L).symm (if j = 3 then (k + 1, 0) else (k, j + 1)) := by
  refine Fin.ext ?_
  have hk := k.2
  have hj := j.2
  split_ifs with h
  · subst h
    simp only [Fin.val_add_one, Fin.ext_iff, Fin.val_last, val_loopIndex_symm, Fin.val_zero,
      show ((3 : Fin 4) : ℕ) = 3 from rfl]
    split_ifs <;> omega
  · have hj' : ((j + 1 : Fin 4) : ℕ) = (j : ℕ) + 1 :=
      Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last j) h)
    simp only [Fin.val_add_one, Fin.ext_iff, Fin.val_last, val_loopIndex_symm, hj']
    have : (j : ℕ) ≠ 3 := fun e => h (Fin.ext e)
    split_ifs <;> omega

/-- **The vertices of the edge loop.** -/
def loopVertex (m : Fin (4 * L.n + 3 + 1)) : Fin (numVertex T) :=
  number T ((cellAt (loopShape (loopIndex L m).2)
    (loopFlag L (loopIndex L m).1 (loopIndex L m).2)).vertex (loopFrom (loopIndex L m).2))

/-- The middle of the side through which a step leaves is the one through which the next enters. -/
theorem cls_step_succ {D : Finset (Fin 4)} (hD : D ⊆ {0, 2}) (k : Fin (L.n + 1)) :
    cls D (L.step k) = cls D (((L.step (k + 1)).1, (L.step (k + 1)).2 * swap 2 3) : Flag T) := by
  have h3 : (3 : Fin 4) ∉ D := fun h => by simpa using hD h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (L.tet_step_succ k)
  rw [← cls_crossFlag h3 (L.step k)]
  refine cls_eq_of_step (Or.inl ⟨h1, fun d hd i => ?_⟩)
  refine levels_eq_of_ends _ _ ?_ ?_ d (by have := hD hd; simp at this ⊢; tauto) i
  · simp [crossFlag, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide, L.vertex_step_succ k]
  · rw [crossFlag_apply_three]
    simpa [Perm.mul_apply, show swap (2 : Fin 4) 3 3 = 2 by decide] using h2

/-- The vertex after the start of a segment is its end. -/
theorem loopVertex_add_one (k : Fin (L.n + 1)) (j : Fin 4) :
    loopVertex L ((loopIndex L).symm (k, j) + 1) =
      number T ((cellAt (loopShape j) (loopFlag L k j)).vertex (1 - loopFrom j)) := by
  rw [loopVertex, loopIndex_symm_add_one, Equiv.apply_symm_apply]
  refine congrArg (number T) ?_
  have hd : (withZero (firstDim (sideOrder * swap 0 1))).1 = {0, 3} ∧
      (withZero (firstDim sideOrder)).1 = {0, 2} ∧
      firstTwo (sideOrder * swap 0 1) = firstTwo sideOrder := by decide +kernel
  obtain ⟨hd3, hd2, htwo⟩ := hd
  fin_cases j
  · simp [loopShape, loopFlag, loopFrom, vertex_cellAt, cuspSeg, segShape, htwo]
  · simp only [vertex_cellAt]
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine cls_eq_of_step (Or.inl ⟨rfl, fun d hd i => ?_⟩)
    exact levels_mul_swap _ d (hd3 ▸ hd) i
  · simp [loopShape, loopFlag, loopFrom, vertex_cellAt, cuspSeg, segShape, htwo]
  · simp only [vertex_cellAt]
    exact Sigma.ext rfl (heq_of_eq (cls_step_succ L hd2.subset k).symm)

/-- The ends of a segment are consecutive vertices of the edge loop. -/
theorem loopVertex_pair (k : Fin (L.n + 1)) (j : Fin 4) :
    ({loopVertex L ((loopIndex L).symm (k, j)),
      loopVertex L ((loopIndex L).symm (k, j) + 1)} : Finset (Fin (numVertex T))) =
        (cellAt (loopShape j) (loopFlag L k j)).support := by
  classical
  rw [loopVertex_add_one, loopVertex, Equiv.apply_symm_apply, Cell.support]
  ext v
  fin_cases j <;> simp [loopFrom, Fin.exists_fin_two, eq_comm] <;> tauto

variable (hI : ∀ t a, T.ideal t a)

include hI in
/-- Loops deformed through the cusp tori stay on the torus of one of their points. -/
theorem homotopicWith_cuspTorus {c μ : C(Circle, M)} {h : T.Cusp}
    (H : c.HomotopicWith μ fun l => ∀ θ, ∃ h', l θ ∈ T.cuspTorus h')
    (hμ : ∀ θ, μ θ ∈ T.cuspTorus h) :
    c.HomotopicWith μ fun l => ∀ θ, l θ ∈ T.cuspTorus h := by
  obtain ⟨F⟩ := H
  let S : Set (I × Circle) := F ⁻¹' T.cuspTorus h
  have hopen : S = (⋃ h' : {h' : T.Cusp // h' ≠ h}, F ⁻¹' T.cuspTorus h'.1)ᶜ := by
    ext p
    simp only [S, Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, Subtype.exists, not_exists]
    refine ⟨fun hp h' hne hp' =>
      Set.disjoint_left.1 (Peripheral.pairwise_disjoint_cuspTorus hI hne) hp' hp, fun hp => ?_⟩
    obtain ⟨h', hh'⟩ := F.prop' p.1 p.2
    rcases eq_or_ne h' h with rfl | hne
    · exact hh'
    · exact absurd hh' (hp h' hne)
  have hclopen : IsClopen S := by
    refine ⟨(Peripheral.isClosed_cuspTorus hI h).preimage F.continuous, ?_⟩
    rw [hopen, isOpen_compl_iff]
    exact isClosed_iUnion_of_finite fun h' =>
      (Peripheral.isClosed_cuspTorus hI h'.1).preimage F.continuous
  have hall := hclopen.eq_univ ⟨(1, 1), by
    show F (1, 1) ∈ T.cuspTorus h
    rw [F.apply_one]
    exact hμ 1⟩
  exact ⟨⟨F.toHomotopy, fun τ θ => (Set.ext_iff.1 hall (τ, θ)).2 trivial⟩⟩

include hI in
/-- The torus of a represented curve is at the cusp of the loop. -/
theorem cuspAt_step_of_represents {μ : C(Circle, M)} {h : T.Cusp} (hL : L.Represents μ)
    (hμ : ∀ θ, μ θ ∈ T.cuspTorus h) (k : Fin (L.n + 1)) :
    T.cuspAt (L.step k).1 ((L.step k).2 0) = h := by
  obtain ⟨x, ζ, c, hζ, hc, hhom⟩ := exists_realization_of_represents hL
  obtain ⟨F⟩ := homotopicWith_cuspTorus hI hhom hμ
  rw [cuspAt_step]
  have h1 : c 1 ∈ T.cuspTorus h := F.apply_zero 1 ▸ F.prop' 0 1
  rw [show (1 : Circle) = Circle.exp (2 * Real.pi * ((0 : I) : ℝ)) by simp, hc 0, ζ.source,
    source_eq_tetMap hζ] at h1
  have h23 : (stepPoint L 0 0 : Fin 4 → ℝ) ((L.step 0).2 0) = 2 / 3 := by
    simp [stepPoint, CuspLoop.segmentPoint]
  exact (Peripheral.surfaceMap_mem_cuspTorus_iff hI
    (⟨((L.step 0).1, (L.step 0).2 0), (stepPoint L 0 0).1, (stepPoint L 0 0).2.1, h23⟩ :
      SurfacePoint T)).1 (by rw [surfaceMap_apply]; exact h1)

/-- **The edge loop of a cusp loop** runs on the torus and is freely homotopic there to every
curve on it that the loop represents. -/
theorem exists_edgeLoop_homotopic {μ : C(Circle, M)} {h : T.Cusp} (hL : L.Represents μ)
    (hμ : ∀ θ, μ θ ∈ T.cuspTorus h) :
    ∃ c : C(Circle, M), (triangulation hI).IsEdgeLoop (T.cuspTorus h) (loopVertex L) c ∧
      c.HomotopicWith μ fun l => ∀ θ, l θ ∈ T.cuspTorus h := by
  classical
  have hcusp := cuspAt_step_of_represents L hI hL hμ
  obtain ⟨x, ζ, cL, hζ, hc, hhom⟩ := exists_realization_of_represents hL
  have hmem : ∀ (k : Fin (L.n + 1)) (w : I × I),
      (1 - (w.2 : ℝ)) • (loopPoint L k w.1 : Fin 4 → ℝ) +
        (w.2 : ℝ) • (stepPoint L k w.1 : Fin 4 → ℝ) ∈ TuraevViro.truncatedTetrahedron
            (T.ideal (L.step k).1) :=
    fun k w => convex_truncatedTetrahedron_set _ (loopPoint L k w.1).2 (stepPoint L k w.1).2
      (sub_nonneg.2 w.2.2.2) w.2.2.1 (sub_add_cancel _ _)
  let G : Fin (L.n + 1) → C(I × I, M) := fun k =>
    ⟨fun w => tetMap T (L.step k).1 ⟨_, hmem k w⟩, by
      refine (tetMap T (L.step k).1).continuous.comp (Continuous.subtype_mk ?_ _)
      refine continuous_pi fun a => ?_
      show Continuous fun w : I × I => (1 - (w.2 : ℝ)) * loopPos w.1 ((L.step k).2.symm a) +
        (w.2 : ℝ) * CuspLoop.segmentPoint (L.step k).2 w.1 a
      simp only [CuspLoop.segmentPoint, Function.comp_apply]
      generalize (L.step k).2.symm a = b
      fin_cases b <;> simp [loopPos] <;> fun_prop⟩
  have hends : ∀ k τ, G k (0, τ) = tetMap T (L.step k).1 (stepPoint L k 0) ∧
      G k (1, τ) = tetMap T (L.step k).1 (stepPoint L k 1) := by
    intro k τ
    obtain ⟨e0, e1⟩ := loopPoint_ends L k
    refine ⟨?_, ?_⟩ <;> refine congrArg (tetMap T (L.step k).1) (Subtype.ext ?_)
    · show (1 - (τ : ℝ)) • (loopPoint L k 0 : Fin 4 → ℝ) + (τ : ℝ) • _ = _
      rw [e0, ← add_smul, sub_add_cancel, one_smul]
    · show (1 - (τ : ℝ)) • (loopPoint L k 1 : Fin 4 → ℝ) + (τ : ℝ) • _ = _
      rw [e1, ← add_smul, sub_add_cancel, one_smul]
  obtain ⟨H, hH⟩ := exists_circlePieces G fun k τ => by
    rw [(hends k τ).2, (hends (k + 1) τ).1]
    exact tetMap_eq_of_glued T (congrArg Prod.fst (L.tet_step_succ k)) _ (stepPoint_one_apply L k)
      _ (coe_stepPoint_succ L k)
  have hsurj : ∀ θ : Circle, ∃ (k : Fin (L.n + 1)) (s : I),
      Circle.exp (2 * Real.pi * (((k : ℕ) + (s : ℝ)) / (L.n + 1))) = θ := by
    intro θ
    set r := Int.fract (Complex.arg θ / (2 * Real.pi))
    have hN : (0 : ℝ) < L.n + 1 := by positivity
    have hr0 : 0 ≤ r * (L.n + 1) := mul_nonneg (Int.fract_nonneg _) hN.le
    have hr1 : r * (L.n + 1) < ((L.n + 1 : ℕ) : ℝ) := by
      push_cast
      exact mul_lt_of_lt_one_left hN (Int.fract_lt_one _)
    refine ⟨⟨⌊r * (L.n + 1)⌋₊, (Nat.floor_lt hr0).2 hr1⟩,
      ⟨r * (L.n + 1) - ⌊r * (L.n + 1)⌋₊, sub_nonneg.2 (Nat.floor_le hr0),
        by linarith [Nat.lt_floor_add_one (r * ((L.n : ℝ) + 1))]⟩,
      (Circle.exp_eq_exp.2 ⟨-⌊Complex.arg θ / (2 * Real.pi)⌋, ?_⟩).trans (Circle.exp_arg θ)⟩
    simp only [add_sub_cancel, r, Int.fract]
    push_cast
    field_simp
    ring
  have hin : ∀ τ θ, H (τ, θ) ∈ T.cuspTorus h := by
    intro τ θ
    obtain ⟨k, s, rfl⟩ := hsurj θ
    rw [hH]
    refine mem_cuspTorus_iff.2 ⟨_, _, (L.step k).2 0, hI _ _, hcusp k, ?_, rfl⟩
    show (1 - (τ : ℝ)) * loopPos s ((L.step k).2.symm ((L.step k).2 0)) +
      (τ : ℝ) * CuspLoop.segmentPoint (L.step k).2 s ((L.step k).2 0) = 2 / 3
    simp [loopPos, CuspLoop.segmentPoint]
    ring
  let c : C(Circle, M) := ⟨fun θ => H (0, θ), by fun_prop⟩
  have hone : ∀ θ, H (1, θ) = cL θ := by
    intro θ
    obtain ⟨k, s, rfl⟩ := hsurj θ
    have hr : ((k : ℕ) + (s : ℝ)) / (L.n + 1) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by have := s.2.1; positivity, (div_le_one (by positivity)).2 ?_⟩
      have : ((k : ℕ) : ℝ) ≤ L.n := by exact_mod_cast Nat.lt_succ_iff.1 k.2
      linarith [s.2.2]
    rw [hH, show Circle.exp _ = Circle.exp (2 * Real.pi * ((⟨_, hr⟩ : I) : ℝ)) from rfl, hc,
      ← Path.extend_apply _ hr, hζ k s]
    refine congrArg (tetMap T (L.step k).1) (Subtype.ext ?_)
    simp [stepPoint]
  have hzero : ∀ (k : Fin (L.n + 1)) (r : I),
      c (Circle.exp (2 * Real.pi * (((k : ℕ) + (r : ℝ)) / (L.n + 1)))) =
        tetMap T (L.step k).1 (loopPoint L k r) := fun k r => by
    show H (0, _) = _
    rw [hH]
    refine congrArg (tetMap T (L.step k).1) (Subtype.ext ?_)
    simp
  refine ⟨c, fun m => ?_, ContinuousMap.HomotopicWith.trans
    ⟨⟨⟨H, fun θ => rfl, hone⟩, hin⟩⟩ (homotopicWith_cuspTorus hI hhom hμ)⟩
  obtain ⟨⟨k, j⟩, rfl⟩ := (loopIndex L).symm.surjective m
  have hpair := loopVertex_pair L k j
  have hseg : ∀ s : I,
      c (Circle.exp (2 * Real.pi * (((((loopIndex L).symm (k, j) : Fin _) : ℕ) + (s : ℝ)) /
        ((4 * L.n + 3 : ℕ) + 1)))) =
        shapePoint (loopShape j) (loopFlag L k j) (loopWeights j s) := by
    intro s
    have hp4 : ((j : ℕ) + (s : ℝ)) / 4 ∈ Set.Icc (0 : ℝ) 1 := by
      have hj : ((j : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 j.2
      exact ⟨by have := s.2.1; positivity, by linarith [s.2.2]⟩
    rw [← tetMap_loopPoint L k j s ⟨_, hp4⟩ rfl, ← hzero k ⟨_, hp4⟩]
    congr 3
    rw [val_loopIndex_symm]
    push_cast
    field_simp
    ring
  refine ⟨?_, ?_, ?_, fun s => ?_⟩
  · rw [hpair]
    exact ⟨1, cellAt (loopShape j) (loopFlag L k j), rfl⟩
  · rw [hpair]
    exact (carrier_subset_cuspTorus_iff hI _ _).2 ⟨zero_mem_loopShape j, by
      rw [(loopFlag_apply_zero L k j).1, (loopFlag_apply_zero L k j).2]; exact hcusp k⟩
  · have := hseg 0
    rw [loopWeights_zero, ← vertex_eq_shapePoint hI] at this
    simp only [Set.Icc.coe_zero, add_zero] at this
    rw [loopVertex, Equiv.apply_symm_apply]
    exact this
  · rw [hpair, hseg s]
    exact (mem_carrier_image_iff hI _ _ Finset.univ).2
      ⟨loopWeights j s, fun _ h => absurd (Finset.mem_univ _) h, rfl⟩

end SpineCalculus.OneLoop.Truncated

end
