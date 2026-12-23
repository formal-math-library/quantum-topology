/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Colours
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Classes
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Colours
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingData
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Labelling

/-!
# The degrees of the edges of a stage

A triangle of a stage maps to the open book at the height of the stage, continuously up to its
sides, and is the face of both tetrahedra next to it.  So the degree of a side depends only on
its points, the degrees multiply round every triangle, a flip keeps the four sides of its
quadrilateral and every other triangle, and the closing carries the degrees of the last stage to
the first.  The colours of the strands and the coupons are those of these degrees.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.stageMap`: a triangle of a stage in the open book.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.stageDegree`: the degree of a side of a triangle.

## Main results

* `Layering.deg_edge_atFace`: the degrees of the tetrahedra at their faces.
* `Layering.stageDegree_trans`, `stageDegree_congr`: round a triangle, and at a common side.
* `Layering.stageDegree_succ`, `stageDegree_lowerFace`, `stageDegree_upperFace`,
  `stageDegree_closing`: the change of the degrees.
* `Layering.colour_eq_triangleColour`: the colours.
-/

open Set Function Filter Topology CategoryTheory TensorCat

universe w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Layering

open TetraSystem

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {U : Set Y} {μ : Y → Y}
  (L : Layering Y U μ) {f : C(Y × Icc (0 : ℝ) 1, M)} (hf : IsBookMap U μ f)

/-- **A triangle of a stage in the open book**, at the height of the stage. -/
def stageMap (k : ℕ) (i : Fin L.size) : C(stdSimplex ℝ (Fin 3), M) :=
  ⟨L.stagePoint f k i, continuous_iff_continuousAt.2 fun q => by
    have hq : ContinuousAt (L.tri k i) q := (L.tri k i).continuous.continuousAt
    by_cases hp : L.tri k i q ∈ U
    · refine f.continuous.continuousAt.comp₂ hq ?_
      rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
      exact ((L.height_continuousOn _ (min_le_right k L.flips)).continuousAt
        (hf.isOpen.mem_nhds hp)).comp hq
    · intro s hs
      obtain ⟨v, hvs, hv, hyv⟩ := mem_nhds_iff.1 hs
      have hsub : ({L.tri k i q} : Set Y) ×ˢ (univ : Set (Icc (0 : ℝ) 1)) ⊆ f ⁻¹' v := by
        rintro ⟨p, t⟩ ⟨rfl, -⟩
        show f (_, t) ∈ v
        rw [hf.collapse _ hp t (L.stageHeight k (L.tri k i q))]
        exact hyv
      obtain ⟨a, b, ha, -, hpa, hb, hab⟩ := generalized_tube_lemma isCompact_singleton
        isCompact_univ (hv.preimage f.continuous) hsub
      exact Filter.mem_map.2 (Filter.mem_of_superset (hq (ha.mem_nhds (hpa rfl)))
        fun q' hq' => hvs (hab ⟨hq', hb (mem_univ _)⟩))⟩

/-- A face next to a triangle is the triangle, with its boundary. -/
theorem cellMap_atFace [T2Space M] {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size}
    {a : Fin L.flips × Fin 4} (ha : L.AtFace k i a) (q : stdSimplex ℝ (Fin 3)) :
    L.cellMap hf a.1 (stdSimplex.map a.2.succAbove q) = L.stageMap hf k i q :=
  congrFun (Continuous.ext_on dense_pos_simplex
    ((L.cellMap hf a.1).continuous.comp (stdSimplex.continuous_map _))
    (L.stageMap hf k i).continuous fun _ hq => L.stagePoint_atFace hf hk ha hq) q

theorem stageMap_eq_of_keeps [T2Space M] {j k : ℕ} {i : Fin L.size} (hjk : j ≤ k)
    (hk : k ≤ L.flips) (hkeep : ∀ l : Fin L.flips, j ≤ l → (l : ℕ) < k → L.Keeps l i) :
    L.stageMap hf j i = L.stageMap hf k i :=
  ContinuousMap.ext (congrFun (Continuous.ext_on dense_pos_simplex
    (L.stageMap hf j i).continuous (L.stageMap hf k i).continuous
    fun _ hq => L.stagePoint_eq_of_keeps f hjk hk hkeep hq))

theorem stageMap_closing [T2Space M] (i : Fin L.size) :
    L.stageMap hf L.flips i = L.stageMap hf 0 (L.closing i) :=
  ContinuousMap.ext (congrFun (Continuous.ext_on dense_pos_simplex
    (L.stageMap hf _ i).continuous (L.stageMap hf 0 _).continuous
    fun _ hq => L.stagePoint_closing hf i hq))

variable {G : Type w'} [Group G] (ρ : PathDegree M G)

/-- **The degree of a side of a triangle of a stage.** -/
def stageDegree (k : ℕ) (i : Fin L.size) (a b : Fin 3) : G :=
  ρ.deg ((edgeCurve a b).map (L.stageMap hf k i).continuous)

/-- **At a common side the degrees are equal.** -/
theorem stageDegree_congr {k : ℕ} {i i' : Fin L.size} {a b a' b' : Fin 3}
    (h : ∀ s, L.tri k i (edgeCurve a b s) = L.tri k i' (edgeCurve a' b' s)) :
    L.stageDegree hf ρ k i a b = L.stageDegree hf ρ k i' a' b' := by
  refine ρ.deg_eq_of_apply_eq _ _ fun s => ?_
  show f (L.tri k i _, _) = f (L.tri k i' _, _)
  rw [h s]

variable [T2Space M]

/-- An edge of a face is an edge of the triangle next to it. -/
theorem deg_edge_atFace {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size} {a : Fin L.flips × Fin 4}
    (ha : L.AtFace k i a) (m l : Fin 3) :
    ρ.deg ((L.system hf).edge a.1 (a.2.succAbove m) (a.2.succAbove l)) =
      L.stageDegree hf ρ k i m l := by
  refine ρ.deg_eq_of_apply_eq _ _ fun s => ?_
  show L.cellMap hf a.1 _ = L.stageMap hf k i _
  rw [← L.cellMap_atFace hf hk ha, map_edgeCurve]

/-- **The degrees multiply round a triangle.** -/
theorem stageDegree_trans {k : ℕ} (hk : k ≤ L.flips) (i : Fin L.size) (m l p : Fin 3) :
    L.stageDegree hf ρ k i m p = L.stageDegree hf ρ k i m l * L.stageDegree hf ρ k i l p := by
  obtain ⟨a, ha, -⟩ := L.exists_lower k i
  simp only [← L.deg_edge_atFace hf ρ hk ha]
  exact ρ.deg_edge_trans _ _ _ _ _

/-- **A kept triangle keeps its degrees.** -/
theorem stageDegree_succ (m : Fin L.flips) {i : Fin L.size} (h : L.Keeps m i) (a b : Fin 3) :
    L.stageDegree hf ρ (m.1 + 1) i a b = L.stageDegree hf ρ m i a b := by
  refine ρ.deg_eq_of_apply_eq _ _ fun s => ?_
  show L.stageMap hf _ i _ = L.stageMap hf _ i _
  rw [L.stageMap_eq_of_keeps hf (Nat.le_succ m.1) m.isLt fun l h₁ h₂ => ?_]
  obtain rfl : l = m := Fin.ext (by omega)
  exact h

/-- **The lower triangles of a flip** have the degrees of its tetrahedron. -/
theorem stageDegree_lowerFace (m : Fin L.flips) (b : Bool) (p l : Fin 3) :
    L.stageDegree hf ρ m (L.pair m b) p l = ρ.deg ((L.system hf).edge m
      ((lowerFace (L.order m) b).succAbove p) ((lowerFace (L.order m) b).succAbove l)) :=
  (L.deg_edge_atFace hf ρ m.isLt.le (a := (m, lowerFace (L.order m) b))
    (by simpa [L.stageOf_lowerFace] using L.atFace_stageOf (m, lowerFace (L.order m) b)) p l).symm

/-- **The upper triangles of a flip** have the degrees of its tetrahedron. -/
theorem stageDegree_upperFace (m : Fin L.flips) (b : Bool) (p l : Fin 3) :
    L.stageDegree hf ρ (m.1 + 1) (L.pair m b) p l = ρ.deg ((L.system hf).edge m
      ((upperFace (L.order m) b).succAbove p) ((upperFace (L.order m) b).succAbove l)) :=
  (L.deg_edge_atFace hf ρ (k := m.1 + 1) m.isLt (a := (m, upperFace (L.order m) b))
    (by simpa [L.stageOf_upperFace] using L.atFace_stageOf (m, upperFace (L.order m) b)) p l).symm

/-- **The closing carries the degrees** of the last stage to the first. -/
theorem stageDegree_closing (i : Fin L.size) (a b : Fin 3) :
    L.stageDegree hf ρ L.flips i a b = L.stageDegree hf ρ 0 (L.closing i) a b := by
  refine ρ.deg_eq_of_apply_eq _ _ fun s => ?_
  show L.stageMap hf _ i _ = L.stageMap hf _ _ _
  rw [L.stageMap_closing hf]

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] {γ : Grading G C}
  (c : ∀ g, (γ.component g).FullSubcategory)

/-- **The colour of a strand** is that of the degrees of its triangle, when the objects at the
faces are coloured by the degrees of the tetrahedra. -/
theorem colour_eq_triangleColour {obj : Fin L.flips × Fin 4 → (γ.component 1).FullSubcategory}
    (deg : Fin L.flips → Fin 4 → Fin 4 → G)
    (hdeg : ∀ t p q, deg t p q = ρ.deg ((L.system hf).edge t p q))
    (htrans : ∀ t p q r, p < q → q < r → deg t p r = deg t p q * deg t q r)
    (hobj : ∀ a, obj a = faceColour c (deg a.1) (htrans a.1) a.2)
    {k : ℕ} (hk : k ≤ L.flips) (i : Fin L.size) :
    L.colour obj k i = triangleColour c (L.stageDegree hf ρ k i 0 1) (L.stageDegree hf ρ k i 1 2)
      (L.stageDegree hf ρ k i 0 2) (L.stageDegree_trans hf ρ hk i 0 1 2) := by
  have h := (L.nextFace_spec k i).1
  rw [colour, hobj]
  exact triangleColour_congr c ((hdeg _ _ _).trans (L.deg_edge_atFace hf ρ hk h 0 1))
    ((hdeg _ _ _).trans (L.deg_edge_atFace hf ρ hk h 1 2))
    ((hdeg _ _ _).trans (L.deg_edge_atFace hf ρ hk h 0 2)) _ _

end DefectTQFT.SurgeryHQFT.OpenBook.Layering

end
