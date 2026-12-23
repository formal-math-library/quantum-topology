/-
Steps of the split graph beside the flat surface.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.ClosedSphere
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.NodePlaces

/-!
# Steps off the surface

In the complex of numbers of discs a step of the split graph is a segment in one tetrahedron off
the flat surface, and the two sides of a point are joined to it by segments that meet the surface
there alone.  Near a point every place off the surface sees one of its two sides.

## Main results

* `LowDimensionalTopology.Tower.exists_member_splitStep`: a step is a segment off the surface.
* `LowDimensionalTopology.Tower.disjoint_segment_sidePlace`: a side and its point.
* `LowDimensionalTopology.Tower.eventually_beside`: the places near a point.
-/

open Set Function Relation Topology Filter NormalSurface NormalSurfaces Manifold3
open NormalSurfaces.Retriangulate NormalSurfaces.Knottedness NormalSurfaces.Haken.Hierarchy
open StateCircles
open NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern
open NormalSurfaces.Knottedness.Simplicial (far)
open NormalSurfaces.Conjugacy (faceSet)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {n : ℕ} {v : Fin n → Fin 4 → Fin (d.1 + 1)} {h : IsStageData v}
  {x : Fin n × Fin 10 → ℕ} {hx : IsLabelledNumbers v x}
  {s : Point (h.numbersPattern hx).count → Bool}

/-- A placed tetrahedron is convex. -/
theorem convex_placed (t : Fin n) : Convex ℝ (placeMap v t '' stdSimplex ℝ (Fin 4)) :=
  (convex_stdSimplex ℝ (Fin 4)).linear_image _

include hx in
/-- A place with a small offset from one disc is off the surface. -/
theorem notMem_placedBand {t : Fin n} {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) {k : Fin 7}
    {j : ℕ} (hj : j < x (t, k.castLE (by norm_num))) (h₀ : discLevel x t k y - (j + 1) ≠ 0)
    (h₁ : |discLevel x t k y - (j + 1)| < 1 / 2) : placeMap v t y ∉ placedBand v x {0} := by
  intro hb
  obtain ⟨u, w, hw, he⟩ := mem_iUnion.1 hb
  obtain ⟨k', j', hj', hl⟩ := (hx.mem_flatBand_iff (by simp) (by simp) (y := w)
    (y' := ⟨y, hy⟩) he).2 hw
  have hl₀ : discLevel x t k' y - (j' + 1) = 0 := hl
  obtain ⟨rfl, rfl⟩ := hx.numbers.eq_of_near hj hj' h₁ (y := ⟨y, hy⟩)
    (show |discLevel x t k' y - (j' + 1)| < 1 / 2 by rw [hl₀]; norm_num)
  exact h₀ hl₀

include hx in
/-- A segment between places on one side of a disc and near it is off the surface. -/
theorem disjoint_segment_placedBand {t : Fin n} {y z : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4))
    (hz : z ∈ stdSimplex ℝ (Fin 4)) {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num)))
    (hsign : 0 < (discLevel x t k y - (j + 1)) * (discLevel x t k z - (j + 1)))
    (hy₁ : |discLevel x t k y - (j + 1)| < 1 / 2) (hz₁ : |discLevel x t k z - (j + 1)| < 1 / 2) :
    Disjoint (segment ℝ (placeMap v t y) (placeMap v t z)) (placedBand v x {0}) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  rw [← map_smul, ← map_smul, ← map_add]
  have hl : discLevel x t k (a • y + b • z) - ((j : ℝ) + 1) =
      a * (discLevel x t k y - (j + 1)) + b * (discLevel x t k z - (j + 1)) :=
    discLevel_combination hab _ _
  refine notMem_placedBand (hx := hx) (convex_stdSimplex ℝ (Fin 4) hy hz ha hb hab) hj ?_ ?_ <;>
    rw [hl]
  · rcases mul_pos_iff.1 hsign with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · intro e
      nlinarith [mul_nonneg ha h₁.le, mul_nonneg hb h₂.le]
    · intro e
      nlinarith [mul_nonneg ha (neg_nonneg.2 h₁.le), mul_nonneg hb (neg_nonneg.2 h₂.le)]
  · rw [abs_lt] at hy₁ hz₁ ⊢
    exact (convex_Ioo (-(1 / 2) : ℝ) (1 / 2)) hy₁ hz₁ ha hb hab

/-- The place of a side of a point. -/
theorem nodePlace_inl (s : Point (h.numbersPattern hx).count → Bool)
    (p : Point (h.numbersPattern hx).count) (b : Bool) :
    nodePlace x s (Sum.inl (p, b)) = h.sidePlace s p b := by
  have hg : (dartGaps x p.1 : ℕ) = h.edgePoints x p.1 + 1 := h.edgeGaps_dart x p.1
  show placeMap v _ (edgePoint _ _ _) = placeMap v _ (edgePoint _ _ _)
  unfold sideQuarter
  rw [hg]
  refine congrArg (fun r => placeMap v _ (edgePoint _ _ r)) ?_
  split_ifs <;> push_cast <;> field_simp <;> ring

/-- The point at a side is inside its tetrahedron. -/
theorem sidePlace_mem {s : Point (h.edgePoints x) → Bool} (p : Point (h.edgePoints x))
    (b : Bool) : h.sidePlace s p b ∈ placeMap v (h.dartCoord p.1).1 '' stdSimplex ℝ (Fin 4) :=
  mem_image_of_mem _ (h.sideSpot_mem s p b)

/-- A point is inside its tetrahedron. -/
theorem pointPlace_mem (p : Point (h.edgePoints x)) :
    h.pointPlace p ∈ placeMap v (h.dartCoord p.1).1 '' stdSimplex ℝ (Fin 4) :=
  mem_image_of_mem _ (h.pointSpot_mem p).1

variable (hs : (h.numbersPattern hx).IsCoorientation s)
include hs

/-- **A side and its point meet the surface at the point alone.** -/
theorem disjoint_segment_sidePlace (p : Point (h.numbersPattern hx).count) (b : Bool)
    {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ segment ℝ (h.sidePlace s p b) (h.pointPlace p))
    (hne : z ≠ h.pointPlace p) :
    Disjoint (segment ℝ (h.sidePlace s p b) z) (placedBand v x {0}) := by
  obtain ⟨ν, rfl⟩ := h.exists_sideSign_eq hx hs
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
  have hoff := h.discLevel_sideSpot hx ν p b
  obtain ⟨hj, hl⟩ := h.discLevel_pointDisc hx p
  have hα₀ : 0 < α := hα.lt_of_ne fun e => hne (by
    rw [← e, zero_add] at hαβ
    simp [← e, hαβ])
  have hmap : α • h.sidePlace (h.sideSign hx ν) p b + β • h.pointPlace p =
      placeMap v (h.dartCoord p.1).1
        (α • h.sideSpot (h.sideSign hx ν) p b + β • h.pointSpot p) := by
    rw [map_add, map_smul, map_smul]
    rfl
  rw [hmap]
  have hcomb : discLevel x (h.dartCoord p.1).1 (h.pointDisc hx p).1
      (α • h.sideSpot (h.sideSign hx ν) p b + β • h.pointSpot p) -
        (((h.pointDisc hx p).2 : ℝ) + 1) =
      α * if b = ν (h.dartCoord p.1).1 (h.pointDisc hx p).1 (h.pointDisc hx p).2 then 1 / 4
        else -(1 / 4) := by
    rw [discLevel_combination hαβ, hoff, hl, sub_self, mul_zero, add_zero]
  have hα₁ : α ≤ 1 := by linarith
  refine disjoint_segment_placedBand (hx := hx) (h.sideSpot_mem _ p b)
    (convex_stdSimplex ℝ (Fin 4) (h.sideSpot_mem _ p b) (h.pointSpot_mem p).1 hα hβ hαβ) hj ?_ ?_
      ?_
  · rw [hoff, hcomb]
    split_ifs <;> nlinarith
  · rw [hoff]
    split_ifs <;> norm_num
  · rw [hcomb, abs_mul, abs_of_pos hα₀]
    split_ifs <;> norm_num <;> linarith

/-- **A step along the surface**: both places are in the tetrahedron of the first point, the sides
are joined off the surface and the points along its disc. -/
theorem surfaceStep_spec {p q : Point (h.numbersPattern hx).count}
    (e : (h.numbersPattern hx).SurfaceStep p q) (b : Bool) :
    h.vertexLabel (pointVertex q) ∈ range (v (h.dartCoord p.1).1) ∧
      h.sidePlace s q b ∈ placeMap v (h.dartCoord p.1).1 '' stdSimplex ℝ (Fin 4) ∧
      Disjoint (segment ℝ (h.sidePlace s p b) (h.sidePlace s q b)) (placedBand v x {0}) ∧
      h.pointPlace q ∈ h.pointPiece hx p := by
  obtain ⟨ν, rfl⟩ := h.exists_sideSign_eq hx hs
  obtain ⟨hj, hl⟩ := h.discLevel_pointDisc hx p
  have hoff := h.discLevel_sideSpot hx ν p b
  have hconst : ∀ {y : Fin 4 → ℝ}, y ∈ stdSimplex ℝ (Fin 4) →
      discLevel x (h.dartCoord p.1).1 (h.pointDisc hx p).1 y - (((h.pointDisc hx p).2 : ℝ) + 1) =
        (if b = ν (h.dartCoord p.1).1 (h.pointDisc hx p).1 (h.pointDisc hx p).2 then 1 / 4
          else -(1 / 4)) →
      Disjoint (segment ℝ (h.sidePlace (h.sideSign hx ν) p b)
        (placeMap v (h.dartCoord p.1).1 y)) (placedBand v x {0}) := fun hy hyl => by
    refine disjoint_segment_placedBand (hx := hx) (h.sideSpot_mem _ p b) hy hj ?_ ?_ ?_ <;>
      simp only [hoff, hyl] <;> split_ifs <;> norm_num
  have hsame : ∀ q : Point (h.numbersPattern hx).count,
      h.sidePlace (h.sideSign hx ν) q b = h.sidePlace (h.sideSign hx ν) p b →
        h.sidePlace (h.sideSign hx ν) q b ∈
            placeMap v (h.dartCoord p.1).1 '' stdSimplex ℝ (Fin 4) ∧
          Disjoint (segment ℝ (h.sidePlace (h.sideSign hx ν) p b)
            (h.sidePlace (h.sideSign hx ν) q b)) (placedBand v x {0}) := fun q e => by
    rw [e]
    exact ⟨sidePlace_mem p b, hconst (h.sideSpot_mem _ p b) hoff⟩
  have hpiece := h.pointPlace_mem_pointPiece hx p
  rcases e with rfl | rfl | rfl
  · obtain ⟨ht, hk⟩ := h.pointDisc_arc hx p
    refine ⟨ht ▸ ⟨_, (h.vertexLabel_vertexOf _).symm⟩, ht ▸ sidePlace_mem _ b, ?_, ?_⟩
    · have hq := h.discLevel_sideSpot hx ν ((h.numbersPattern hx).arc p) b
      rw [ht, hk] at hq
      have := hconst (h.sideSpot_mem _ ((h.numbersPattern hx).arc p) b) hq
      simp only [IsStageData.sidePlace, ht] at this ⊢
      exact this
    · have := h.pointPlace_mem_pointPiece hx ((h.numbersPattern hx).arc p)
      rwa [IsStageData.pointPiece, ht, hk] at this
  · obtain ⟨e₁, e₂⟩ := h.sidePlace_flipPoint hx hs p b
    have ht : (h.dartCoord ((h.numbersPattern hx).flipPoint p).1).1 = (h.dartCoord p.1).1 :=
      (h.pointDisc_flipPoint hx p).1
    exact ⟨ht ▸ ⟨_, (h.vertexLabel_vertexOf _).symm⟩, (hsame _ e₁).1, (hsame _ e₁).2,
      e₂.symm ▸ hpiece⟩
  · by_cases hk : h.simplicialComplex.kind p.1 = .glued
    · obtain ⟨e₁, e₂⟩ := h.sidePlace_gluePoint hx hs hk b
      refine ⟨⟨far (h.dartCoord p.1).2, ?_⟩, (hsame _ e₁).1, (hsame _ e₁).2, e₂.symm ▸ hpiece⟩
      rw [pointVertex, Pattern.fst_gluePoint, vertexOf_glue (C := h.simplicialComplex) hk,
        IsStageData.vertexLabel_vertexOf_flip]
    · rw [(h.numbersPattern hx).gluePoint_eq_self hk]
      exact ⟨⟨_, (h.vertexLabel_vertexOf _).symm⟩, (hsame p rfl).1, (hsame p rfl).2, hpiece⟩

omit hs in
/-- **A segment of an edge** between neighbouring nodes is off the surface. -/
theorem segment_spec (y : Place (h.numbersPattern hx).count) :
    h.vertexLabel ((h.numbersPattern hx).nodeVertex (segTail s y)) ∈
        range (v (h.dartCoord y.1).1) ∧
      h.vertexLabel ((h.numbersPattern hx).nodeVertex (segHead s y)) ∈
        range (v (h.dartCoord y.1).1) ∧
      nodePlace x s (segTail s y) ∈ placeMap v (h.dartCoord y.1).1 '' stdSimplex ℝ (Fin 4) ∧
      nodePlace x s (segHead s y) ∈ placeMap v (h.dartCoord y.1).1 '' stdSimplex ℝ (Fin 4) ∧
      Disjoint (segment ℝ (nodePlace x s (segTail s y)) (nodePlace x s (segHead s y)))
        (placedBand v x {0}) := by
  obtain ⟨e, i⟩ := y
  set a := (h.dartCoord e).2.1
  set c := far (h.dartCoord e).2
  set N := h.edgePoints x e
  have hN : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have hi : i.1 ≤ N := Nat.lt_succ_iff.1 i.2
  have hla : h.vertexLabel (h.simplicialComplex.vertexOf e) = v (h.dartCoord e).1 a :=
    h.vertexLabel_vertexOf e
  have hlc : h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e)) =
      v (h.dartCoord e).1 c := h.vertexLabel_vertexOf_flip e
  have hend : placeMap v (h.dartCoord e).1 (edgePoint a c 0) = Pi.single (v (h.dartCoord e).1 a) 1 ∧
      placeMap v (h.dartCoord e).1 (edgePoint a c 1) = Pi.single (v (h.dartCoord e).1 c) 1 := by
    constructor <;> simp [placeMap_edgePoint]
  -- the two parameters
  obtain ⟨r₀, hr₀, hr₀', hq₀, hlo, htail, htv⟩ : ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ ≤ 1 ∧
      r₀ * (N + 1 : ℕ) ≤ (i.1 : ℝ) + 1 / 4 ∧
      (∀ m : ℕ, 1 ≤ m → r₀ * (N + 1 : ℕ) ≤ m → (i.1 : ℝ) < m) ∧
      nodePlace x s (segTail s ⟨e, i⟩) = placeMap v (h.dartCoord e).1 (edgePoint a c r₀) ∧
      h.vertexLabel ((h.numbersPattern hx).nodeVertex (segTail s ⟨e, i⟩)) ∈
        range (v (h.dartCoord e).1) := by
    by_cases h0 : i.1 = 0
    · refine ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; positivity, fun m hm _ => ?_, ?_, ?_⟩ <;>
        simp only [segTail, dif_pos h0]
      · rw [h0]; exact_mod_cast hm
      · rw [hend.1, ← hla]; rfl
      · exact ⟨a, hla.symm⟩
    · have hc : ((i.1 - 1 : ℕ) : ℝ) + 1 = i.1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h0)]; ring
      have hi' : (i.1 : ℝ) + 1 / 4 ≤ (N + 1 : ℕ) := by
        have : (i.1 : ℝ) ≤ N := by exact_mod_cast hi
        push_cast; linarith
      refine ⟨((i.1 : ℝ) + 1 / 4) / (N + 1 : ℕ), by positivity, (div_le_one hN).2 hi',
        (div_mul_cancel₀ _ hN.ne').le, fun m _ hm => ?_, ?_, ?_⟩ <;> simp only [segTail, dif_neg h0]
      · rw [div_mul_cancel₀ _ hN.ne'] at hm
        linarith
      · rw [nodePlace_inl, IsStageData.sidePlace, IsStageData.sideSpot, if_pos rfl]
        simp only [hc]
        rfl
      · exact ⟨a, hla.symm⟩
  obtain ⟨r₁, hr₁, hr₁', hq₁, hhi, hhead, hhv⟩ : ∃ r₁ : ℝ, 0 ≤ r₁ ∧ r₁ ≤ 1 ∧
      (i.1 : ℝ) + 3 / 4 ≤ r₁ * (N + 1 : ℕ) ∧
      (∀ m : ℕ, m ≤ N → (m : ℝ) ≤ r₁ * (N + 1 : ℕ) → (m : ℝ) < (i.1 : ℝ) + 1) ∧
      nodePlace x s (segHead s ⟨e, i⟩) = placeMap v (h.dartCoord e).1 (edgePoint a c r₁) ∧
      h.vertexLabel ((h.numbersPattern hx).nodeVertex (segHead s ⟨e, i⟩)) ∈
        range (v (h.dartCoord e).1) := by
    by_cases hlt : i.1 < N
    · have hi' : (i.1 : ℝ) + 1 + -(1 / 4) ≤ (N + 1 : ℕ) := by
        have : (i.1 : ℝ) ≤ N := by exact_mod_cast hi
        push_cast; linarith
      refine ⟨((i.1 : ℝ) + 1 + -(1 / 4)) / (N + 1 : ℕ),
        div_nonneg (by linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)]) hN.le,
        (div_le_one hN).2 hi', by rw [div_mul_cancel₀ _ hN.ne']; linarith,
        fun m _ hm => ?_, ?_, ?_⟩ <;>
        simp only [segHead, dif_pos (show i.1 < (h.numbersPattern hx).count e from hlt)]
      · rw [div_mul_cancel₀ _ hN.ne'] at hm
        linarith
      · rw [nodePlace_inl, IsStageData.sidePlace, IsStageData.sideSpot,
          if_neg (Bool.not_ne_self _)]
      · exact ⟨a, hla.symm⟩
    · refine ⟨1, zero_le_one, le_rfl, by
          have : (i.1 : ℝ) ≤ N := by exact_mod_cast hi
          push_cast; linarith, fun m hm _ => ?_, ?_, ?_⟩ <;>
        simp only [segHead, dif_neg (show ¬ i.1 < (h.numbersPattern hx).count e from hlt)]
      · have : (m : ℝ) ≤ N := by exact_mod_cast hm
        have : (N : ℝ) ≤ i.1 := by exact_mod_cast not_lt.1 hlt
        linarith
      · rw [hend.2, ← hlc]; rfl
      · exact ⟨c, hlc.symm⟩
  refine ⟨htv, hhv, htail ▸ mem_image_of_mem _ (IsStageData.edgePoint_mem hr₀ hr₀'),
    hhead ▸ mem_image_of_mem _ (IsStageData.edgePoint_mem hr₁ hr₁'), ?_⟩
  rw [htail, hhead]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩ hb
  rw [← map_smul, ← map_smul, ← map_add] at hb
  have hspot : α • edgePoint a c r₀ + β • edgePoint a c r₁ = edgePoint a c (α * r₀ + β * r₁) := by
    simp only [edgePoint]
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> first | linear_combination hαβ | ring
  rw [hspot] at hb
  set r := α * r₀ + β * r₁
  have h₀ : 0 ≤ r := by positivity
  have h₁ : r ≤ 1 := by nlinarith
  obtain ⟨u, w, hw, he⟩ := mem_iUnion.1 hb
  obtain ⟨k, j, hj, hl⟩ := (hx.mem_flatBand_iff (by simp) (by simp) (y := w)
    (y' := ⟨_, IsStageData.edgePoint_mem h₀ h₁⟩) he).2 hw
  obtain ⟨l, -, hl'⟩ := h.exists_point_of_discLevel hx e hj h₀ h₁
    (sub_eq_zero.1 (mem_singleton_iff.1 hl))
  have hm : r * (N + 1 : ℕ) = ((l.1 + 1 : ℕ) : ℝ) := by
    rw [hl', div_mul_cancel₀ _ hN.ne']; push_cast; rfl
  have hle : r₀ ≤ r₁ := le_of_mul_le_mul_right (by linarith) hN
  have g₁ := hlo (l.1 + 1) (Nat.le_add_left 1 _)
    (hm ▸ mul_le_mul_of_nonneg_right (by nlinarith) hN.le)
  have g₂ := hhi (l.1 + 1) l.2 (hm ▸ mul_le_mul_of_nonneg_right (by nlinarith) hN.le)
  have e₁ : i.1 < l.1 + 1 := by exact_mod_cast g₁
  have e₂ : l.1 + 1 < i.1 + 1 := by exact_mod_cast g₂
  omega

/-- **A step of the split graph is a segment off the surface** in the face of one member. -/
theorem exists_member_splitStep (hmember : ∀ t, ∃ m ∈ d.2, ∀ b, (v t b : ℕ) ∈ m)
    {u w : (h.numbersPattern hx).SplitNode} (e : (h.numbersPattern hx).SplitStep s u w) :
    ∃ m ∈ d.2, (h.vertexLabel ((h.numbersPattern hx).nodeVertex u) : ℕ) ∈ m ∧
      (h.vertexLabel ((h.numbersPattern hx).nodeVertex w) : ℕ) ∈ m ∧
      nodePlace x s u ∈ faceSet d.1 m ∧ nodePlace x s w ∈ faceSet d.1 m ∧
      Disjoint (segment ℝ (nodePlace x s u) (nodePlace x s w)) (placedBand v x {0}) := by
  have hin : ∀ {t : Fin n} {m : List ℕ}, (∀ b, (v t b : ℕ) ∈ m) →
      (∀ {i}, i ∈ range (v t) → (i : ℕ) ∈ m) ∧
      ∀ {z}, z ∈ placeMap v t '' stdSimplex ℝ (Fin 4) → z ∈ faceSet d.1 m := fun hm =>
    ⟨fun ⟨b, hb⟩ => hb ▸ hm b, fun ⟨_, hy, hz⟩ =>
      hz ▸ placeMap_mem_faceSet hx.label_injective hm hy⟩
  rcases e with ⟨p, q, b, e, rfl, rfl⟩ | ⟨y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · obtain ⟨m, hm, hvm⟩ := hmember (h.dartCoord p.1).1
    obtain ⟨h₁, h₂, h₃, -⟩ := surfaceStep_spec hs e b
    rw [nodePlace_inl, nodePlace_inl]
    exact ⟨m, hm, (hin hvm).1 ⟨_, (h.vertexLabel_vertexOf _).symm⟩, (hin hvm).1 h₁,
      (hin hvm).2 (sidePlace_mem p b), (hin hvm).2 h₂, h₃⟩
  · obtain ⟨m, hm, hvm⟩ := hmember (h.dartCoord y.1).1
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := segment_spec (s := s) y
    exact ⟨m, hm, (hin hvm).1 h₁, (hin hvm).1 h₂, (hin hvm).2 h₃, (hin hvm).2 h₄, h₅⟩
  · obtain ⟨m, hm, hvm⟩ := hmember (h.dartCoord y.1).1
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := segment_spec (s := s) y
    exact ⟨m, hm, (hin hvm).1 h₂, (hin hvm).1 h₁, (hin hvm).2 h₄, (hin hvm).2 h₃,
      by rw [segment_symm]; exact h₅⟩

/-- **Near a point** the surface is the part at its class, and a place off it sees a side. -/
theorem eventually_beside (hT : h.simplicialComplex.IsTriangular)
    (hinj : Injective h.vertexLabel)
    (hspace : tetrahedraSpace d =
      ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap v t z) '' univ)
    (p : Point (h.numbersPattern hx).count) (z : tetrahedraSpace d)
    (hz : (z : Fin (d.1 + 1) → ℝ) = h.pointPlace p) :
    ∀ᶠ u : tetrahedraSpace d in 𝓝 z, ((u : Fin (d.1 + 1) → ℝ) ∈ placedBand v x {0} →
        (u : Fin (d.1 + 1) → ℝ) ∈ h.classPart hx p) ∧
      ((u : Fin (d.1 + 1) → ℝ) ∉ placedBand v x {0} → ∃ b,
        segment ℝ (u : Fin (d.1 + 1) → ℝ) (h.sidePlace s p b) ⊆ tetrahedraSpace d ∧
          Disjoint (segment ℝ (u : Fin (d.1 + 1) → ℝ) (h.sidePlace s p b))
            (placedBand v x {0})) := by
  obtain ⟨ν, rfl⟩ := h.exists_sideSign_eq hx hs
  have hv := hx.label_injective
  have hc : ∀ i, Continuous fun u : tetrahedraSpace d => (u : Fin (d.1 + 1) → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  -- the offsets from the discs at the point are small near it
  have hsmall : ∀ᶠ u : tetrahedraSpace d in 𝓝 z, ∀ q : Point (h.numbersPattern hx).count,
      h.pointPlace q = h.pointPlace p →
        |discLevel x (h.dartCoord q.1).1 (h.pointDisc hx q).1
          (fun b => (u : Fin (d.1 + 1) → ℝ) (v (h.dartCoord q.1).1 b)) -
            (((h.pointDisc hx q).2 : ℝ) + 1)| < 1 / 2 := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : h.pointPlace q = h.pointPlace p
    · have hcont : Continuous fun u : tetrahedraSpace d =>
          |discLevel x (h.dartCoord q.1).1 (h.pointDisc hx q).1
            (fun b => (u : Fin (d.1 + 1) → ℝ) (v (h.dartCoord q.1).1 b)) -
              (((h.pointDisc hx q).2 : ℝ) + 1)| := by
        simp only [discLevel_eq_sum]
        exact ((continuous_finsetSum _ fun b _ =>
          (hc (v (h.dartCoord q.1).1 b)).mul continuous_const).sub continuous_const).abs
      have h₀ : |discLevel x (h.dartCoord q.1).1 (h.pointDisc hx q).1
          (fun b => (z : Fin (d.1 + 1) → ℝ) (v (h.dartCoord q.1).1 b)) -
            (((h.pointDisc hx q).2 : ℝ) + 1)| < 1 / 2 := by
        rw [hz, ← hq, show (fun b => h.pointPlace q (v (h.dartCoord q.1).1 b)) = h.pointSpot q from
          funext (placeMap_apply_label hv _ _), (h.discLevel_pointDisc hx q).2, sub_self]
        norm_num
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds h₀] with u hu _ using hu
    · exact Eventually.of_forall fun u e => absurd e hq
  filter_upwards [hsmall, eventually_forall_mem_image_placeMap (V := v) z] with u hu hin
  obtain ⟨t, w, -, huw⟩ := mem_iUnion.1 (hspace.subset u.2)
  obtain ⟨v₀, -, hv₀⟩ := hin t ⟨w, mem_univ _, huw⟩
  -- the point in this tetrahedron
  have hpos : ∀ b, b = (h.dartCoord p.1).2.1 ∨ b = far (h.dartCoord p.1).2 →
      v (h.dartCoord p.1).1 b ∈ range (v t) := by
    intro b hb
    have hr : 0 < ((p.2.1 : ℝ) + 1) / (h.edgePoints x p.1 + 1 : ℕ) ∧
        ((p.2.1 : ℝ) + 1) / (h.edgePoints x p.1 + 1 : ℕ) < 1 := by
      have : (p.2.1 : ℝ) + 1 ≤ h.edgePoints x p.1 := by exact_mod_cast p.2.2
      refine ⟨by positivity, (div_lt_one (by positivity)).2 ?_⟩
      push_cast; linarith
    have hne : h.pointSpot p b ≠ 0 := by
      have hac := (Simplicial.ends_ne (h.dartCoord p.1).2).1
      rw [IsStageData.pointSpot, h.edgeGaps_dart]
      rcases hb with rfl | rfl
      · rw [edgePoint, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hac, add_zero,
          sub_ne_zero]
        exact hr.2.ne'
      · rw [edgePoint, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hac.symm, zero_add]
        exact hr.1.ne'
    exact (exists_label_of_ne_zero hv (show placeMap v _ (h.pointSpot p) = placeMap v t v₀ from
      hz.symm.trans hv₀.symm) hne).imp fun _ e => e.1
  obtain ⟨q, hl, rfl, -, -⟩ := h.exists_linked hx hT hinj p (u := t) (hpos _ (Or.inl rfl))
    (hpos _ (Or.inr rfl))
  obtain ⟨hR, -, -, hplace, hside⟩ := IsStageData.Linked.spec h hx hs hl
  obtain ⟨hj, -⟩ := h.discLevel_pointDisc hx q
  have hw : (fun b => (u : Fin (d.1 + 1) → ℝ) (v (h.dartCoord q.1).1 b)) = (w : Fin 4 → ℝ) :=
    funext fun b => by rw [← huw]; exact placeMap_apply_label hv _ _ b
  have hoff := hw ▸ hu q hplace
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨t', w', hw', he⟩ := mem_iUnion.1 (huw.symm ▸ hb :
      placeMap v _ (w : Fin 4 → ℝ) ∈ placedBand v x {0})
    obtain ⟨k, j, hj', hl'⟩ := (hx.mem_flatBand_iff (by simp) (by simp) he).2 hw'
    replace hl' := mem_singleton_iff.1 hl'
    obtain ⟨ek, ej⟩ := hx.numbers.eq_of_near hj' hj (by rw [hl']; norm_num) hoff
    refine h.pointPiece_subset_classPart hx hR ?_
    rw [← huw, IsStageData.pointPiece]
    exact ⟨w, mem_flatPiece_iff.2 (by rw [← ek, ← ej]; linarith [hl']), rfl⟩
  · set o := discLevel x (h.dartCoord q.1).1 (h.pointDisc hx q).1 w -
      (((h.pointDisc hx q).2 : ℝ) + 1) with ho
    have ho₀ : o ≠ 0 := fun e => hb (huw ▸ mem_iUnion.2 ⟨_, w,
      ⟨_, _, hj, mem_singleton_iff.2 e⟩, rfl⟩)
    set c := ν (h.dartCoord q.1).1 (h.pointDisc hx q).1 (h.pointDisc hx q).2
    refine ⟨if 0 < o then c else !c, ?_⟩
    rw [← hside, ← huw]
    refine ⟨subset_trans ((convex_placed _).segment_subset (mem_image_of_mem _ w.2)
      (sidePlace_mem q _)) (show _ ⊆ tetrahedraSpace d from ?_), ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [hspace]
      exact mem_iUnion.2 ⟨_, ⟨y, hy⟩, mem_univ _, rfl⟩
    refine disjoint_segment_placedBand (hx := hx) w.2 (h.sideSpot_mem _ _ _) hj ?_ hoff ?_ <;>
      rw [h.discLevel_sideSpot hx ν q]
    · rw [← ho]
      by_cases hpos : 0 < o
      · rw [if_pos hpos, if_pos rfl]
        positivity
      · rw [if_neg hpos, if_neg (Bool.not_ne_self c)]
        nlinarith [lt_of_le_of_ne (not_lt.1 hpos) ho₀]
    · split_ifs <;> norm_num

end LowDimensionalTopology.Tower
