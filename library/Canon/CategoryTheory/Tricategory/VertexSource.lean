import Canon.Lemmas.Tricategory.ProgressiveOfGraph

/-!
# Sources and targets in progressive 3d diagrams

The horizontal faces of a progressive 3d diagram, and of small boxes around its vertices, are
progressive 2d diagrams.
-/

open Set Topology Filter
open scoped ContDiff unitInterval

noncomputable section

namespace CategoryTheory

/-- A progressive 2d diagram, as the sides of a progressive 3d diagram are asked to be: a
stratification of the unit square whose lines project regularly to the second coordinate and meet
the boundary only in the two edges where it is `0` or `1`, away from the corners, and whose
points lie in the interior. It is the undecorated stratification underlying a string diagram of a
pre-2-category; labels live on decorated diagrams, and the collars that make a string diagram a
2-morphism between given 1-morphisms are no part of it.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.21

Convention: the notion named in footnote 8 of p.21, a progressive plane graph in the sense of Joyal and Street: stratifications only, lines progressive in the second coordinate and transverse to the two edges where they end. -/
structure Progressive2dDiagram extends CubeStratification 2 where
  isProgressive : toCubeStratification.IsProgressive

/-- The progressive 2d diagram whose strata are the components of the level sets of `d`. -/
def Progressive2dDiagram.ofDimFun (d : (Fin 2 → I) → ℕ) (H : IsGraphStratification d) :
    Progressive2dDiagram :=
  ⟨CubeStratification.ofDimFun d H, CubeStratification.isProgressive_ofDimFun H⟩

/-- The dimension of `ofDimFun d` at a point is the value of `d`. -/
theorem Progressive2dDiagram.dimAt_ofDimFun (d : (Fin 2 → I) → ℕ) (H : IsGraphStratification d)
    (q : Fin 2 → I) : (Progressive2dDiagram.ofDimFun d H).dimAt q = d q :=
  CubeStratification.dimAt_ofDimFun H q

namespace Progressive3dDiagram

variable (Γ : Progressive3dDiagram)

/-- The vertices: the points of the `0`-strata. -/
def Vertex : Type :=
  {p : Fin 3 → I // ∃ i, Γ.dim i = 0 ∧ p ∈ Γ.stratum i}

/-- The dimension at a vertex is zero. -/
theorem dimAt_vertex (ν : Γ.Vertex) : Γ.dimAt ν.1 = 0 := by
  obtain ⟨i, hi, hp⟩ := ν.2
  exact (CubeStratification.dimAt_eq hp).trans hi

/-- A point of dimension zero is a vertex. -/
def toVertex {p : Fin 3 → I} (h : Γ.dimAt p = 0) : Γ.Vertex :=
  ⟨p, _, h, (Γ.exists_mem p).choose_spec⟩

/-- Vertices lie inside the open cube. -/
theorem vertex_mem_Ioo (ν : Γ.Vertex) (i : Fin 3) : (ν.1 i : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  Γ.isGraphStratification.boundary ν.1 i (by rw [Γ.dimAt_vertex ν]; omega)

instance : Finite Γ.Vertex := by
  have hc : IsClosed {p | Γ.dimAt p = 0} := by
    simpa only [Nat.le_zero] using Γ.isGraphStratification.isClosed_skeleton 0
  have hf : {p | Γ.dimAt p = 0}.Finite := by
    refine hc.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hp => ?_)
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1
      (IsGraphStratification.eventually_eq_of_dim_eq_zero Γ.isGraphStratification.exists_graph hp)
    exact ⟨U, hUo, Subset.antisymm (fun q hq => hU q hq.1 hq.2)
      (singleton_subset_iff.2 ⟨hpU, hp⟩)⟩
  exact (hf.subset fun q (hq : ∃ i, Γ.dim i = 0 ∧ q ∈ Γ.stratum i) =>
    (CubeStratification.dimAt_eq hq.choose_spec.2).trans hq.choose_spec.1).to_subtype

/-- The horizontal face at height `c` as a progressive 2d diagram in `(x, y)`. -/
def face (c : I) (hc : c = 0 ∨ c = 1) : Progressive2dDiagram :=
  Progressive2dDiagram.ofDimFun (fun q => Γ.dimAt ![q 0, q 1, c] - 1) <| by
    have h : ∀ q : Fin 2 → I, 3 ≤ Γ.dimAt ![q 0, q 1, c] + 2 := fun q =>
      Γ.isGraphStratification.one_le_dim_of_boundary (i := 2) (by rcases hc with rfl | rfl <;> simp)
    refine Γ.isGraphStratification.slice (fun q => ![q 0, q 1, c]) 2 c (fun _ => 0) (fun _ => 1)
      (fun _ => one_pos) (continuous_pi fun i => ?_) (fun q => rfl) (fun q i => ?_)
      (fun q => ⟨by have := h q; omega, h q⟩) fun q i hi => ?_
    · fin_cases i
      exacts [continuous_apply 0, continuous_apply 1, continuous_const]
    · fin_cases i <;> simp [Fin.succAbove]
    · fin_cases i
      · exact Γ.isGraphStratification.boundary ![q 0, q 1, c] 0 (by simpa using hi)
      · exact Γ.isGraphStratification.boundary ![q 0, q 1, c] 1 (by simpa using hi)

/-- The dimensions in a horizontal face. -/
theorem dimAt_face (c : I) (hc : c = 0 ∨ c = 1) (q : Fin 2 → I) :
    (Γ.face c hc).dimAt q = Γ.dimAt ![q 0, q 1, c] - 1 := by
  exact Progressive2dDiagram.dimAt_ofDimFun (fun q => Γ.dimAt ![q 0, q 1, c] - 1) _ q

/-- The source `s_Γ`: the bottom `z = 0` of the diagram, each `j`-stratum of `Γ` meeting it in
strata of dimension `j - 1`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.35 -/
def source : Progressive2dDiagram :=
  Γ.face 0 (.inl rfl)

/-- The target `t_Γ`: the top `z = 1` of the diagram.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.35 -/
def target : Progressive2dDiagram :=
  Γ.face 1 (.inr rfl)

/-- A small box around the vertex `ν` with half-sides `r` (a cube when they are equal), in which
`s_ν` and `t_ν` are read: it lies in the cube, holds no other vertex, is small in that it holds
only strata having `ν` in their closure, and these meet its sides only as the strata of a
progressive diagram meet those of the cube, so that lines cross nothing but its bottom and top and
surfaces stay away from its sides `x = const`. -/
def IsVertexBox (ν : Γ.Vertex) (r : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ (∀ i, r i ≤ ν.1 i ∧ (ν.1 i : ℝ) + r i ≤ 1) ∧
    (∀ q : Fin 3 → I, (∀ i, |(q i : ℝ) - ν.1 i| ≤ r i) → Γ.dimAt q = 0 → q = ν.1) ∧
    (∀ q : Fin 3 → I, (∀ i, |(q i : ℝ) - ν.1 i| ≤ r i) →
      ∀ i : Fin 3, i.val < 3 - Γ.dimAt q → |(q i : ℝ) - ν.1 i| < r i) ∧
    ∀ q : Fin 3 → I, (∀ i, |(q i : ℝ) - ν.1 i| ≤ r i) →
      ∀ j, q ∈ Γ.stratum j → ν.1 ∈ closure (Γ.stratum j)

variable {Γ} {ν : Γ.Vertex} {r : Fin 3 → ℝ}

/-- A vertex box has positive sides. -/
theorem IsVertexBox.pos (h : Γ.IsVertexBox ν r) : ∀ i, 0 < r i := h.1

/-- A vertex box lies in the cube. -/
theorem IsVertexBox.subset_cube (h : Γ.IsVertexBox ν r) :
    ∀ i, r i ≤ ν.1 i ∧ (ν.1 i : ℝ) + r i ≤ 1 := h.2.1

/-- A vertex box holds no other vertex. -/
theorem IsVertexBox.eq_of_dim_eq_zero (h : Γ.IsVertexBox ν r) :
    ∀ q : Fin 3 → I, (∀ i, |(q i : ℝ) - ν.1 i| ≤ r i) → Γ.dimAt q = 0 → q = ν.1 := h.2.2.1

/-- Surfaces and lines stay away from the sides of a vertex box that a progressive diagram
forbids them. -/
theorem IsVertexBox.lt_of_mem (h : Γ.IsVertexBox ν r) :
    ∀ q : Fin 3 → I, (∀ i, |(q i : ℝ) - ν.1 i| ≤ r i) →
      ∀ i : Fin 3, i.val < 3 - Γ.dimAt q → |(q i : ℝ) - ν.1 i| < r i := h.2.2.2.1

/-- A vertex box holds only strata that have the vertex in their closure. -/
theorem IsVertexBox.mem_closure (h : Γ.IsVertexBox ν r) :
    ∀ q : Fin 3 → I, (∀ i, |(q i : ℝ) - ν.1 i| ≤ r i) →
      ∀ j, q ∈ Γ.stratum j → ν.1 ∈ closure (Γ.stratum j) := h.2.2.2.2

variable (Γ) in
/-- The point with coordinates `(x, y)`, rescaled, of the horizontal section at height
`ν₂ + w r₂` of the box with centre `ν` and half-sides `r`. -/
def boxPoint (ν : Γ.Vertex) (r : Fin 3 → ℝ) (w : ℝ) (q : Fin 2 → I) : Fin 3 → I :=
  ![projIcc 0 1 zero_le_one ((ν.1 0 : ℝ) + r 0 * (2 * q 0 - 1)),
    projIcc 0 1 zero_le_one ((ν.1 1 : ℝ) + r 1 * (2 * q 1 - 1)),
    projIcc 0 1 zero_le_one ((ν.1 2 : ℝ) + r 2 * w)]

/-- Inside a vertex box the clamping is idle. -/
theorem IsVertexBox.coe_boxPoint (h : Γ.IsVertexBox ν r) {w : ℝ} (hw : w ∈ Icc (-1 : ℝ) 1)
    (q : Fin 2 → I) (i : Fin 3) :
    (Γ.boxPoint ν r w q i : ℝ) = ν.1 i + r i * ![2 * (q 0 : ℝ) - 1, 2 * q 1 - 1, w] i := by
  have key : ∀ i : Fin 3, ∀ u ∈ Icc (-1 : ℝ) 1,
      (projIcc 0 1 zero_le_one ((ν.1 i : ℝ) + r i * u) : ℝ) = ν.1 i + r i * u := fun i u hu => by
    rw [projIcc_of_mem]
    have := h.subset_cube i
    have := mul_le_mul_of_nonneg_left hu.1 (h.pos i).le
    have := mul_le_mul_of_nonneg_left hu.2 (h.pos i).le
    constructor <;> linarith
  have hq : ∀ l, 2 * (q l : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 := fun l =>
    ⟨by linarith [(q l).2.1], by linarith [(q l).2.2]⟩
  fin_cases i
  exacts [key 0 _ (hq 0), key 1 _ (hq 1), key 2 _ hw]

/-- The horizontal face `w = ±1` of a vertex box as a progressive 2d diagram. -/
def IsVertexBox.face (h : Γ.IsVertexBox ν r) (w : ℝ) (hw : |w| = 1) : Progressive2dDiagram :=
  Progressive2dDiagram.ofDimFun (fun q => Γ.dimAt (Γ.boxPoint ν r w q) - 1) <| by
    have hw' : w ∈ Icc (-1 : ℝ) 1 := abs_le.1 hw.le
    have hb : ∀ q i, |(Γ.boxPoint ν r w q i : ℝ) - ν.1 i| ≤ r i := fun q i => by
      rw [h.coe_boxPoint hw', add_sub_cancel_left, abs_mul, abs_of_pos (h.pos i)]
      refine mul_le_of_le_one_right (h.pos i).le ?_
      fin_cases i
      · exact abs_le.2 ⟨by simp; linarith [(q 0).2.1], by simp; linarith [(q 0).2.2]⟩
      · exact abs_le.2 ⟨by simp; linarith [(q 1).2.1], by simp; linarith [(q 1).2.2]⟩
      · exact hw.le
    have hface : ∀ q, |(Γ.boxPoint ν r w q 2 : ℝ) - ν.1 2| = r 2 := fun q => by
      rw [h.coe_boxPoint hw', add_sub_cancel_left, abs_mul, abs_of_pos (h.pos 2)]
      simp [hw]
    have hne : ∀ q, 1 ≤ Γ.dimAt (Γ.boxPoint ν r w q) := fun q => by
      by_contra h0
      have := hface q
      rw [h.eq_of_dim_eq_zero _ (hb q) (by omega), sub_self, abs_zero] at this
      exact (h.pos 2).ne this
    refine Γ.isGraphStratification.slice (Γ.boxPoint ν r w) 2 ((ν.1 2 : ℝ) + r 2 * w)
      ![(ν.1 0 : ℝ) - r 0, (ν.1 1 : ℝ) - r 1] ![2 * r 0, 2 * r 1]
      (fun i => by fin_cases i <;> simp [h.pos]) (continuous_pi fun i => ?_)
      (fun q => by rw [h.coe_boxPoint hw']; rfl)
      (fun q i => by rw [h.coe_boxPoint hw']; fin_cases i <;> simp [Fin.succAbove] <;> ring)
      (fun q => ⟨hne q, by have := hne q; simp; omega⟩) fun q i hi => ?_
    · fin_cases i <;> exact (continuous_projIcc (h := zero_le_one (α := ℝ))).comp (by fun_prop)
    · have := h.lt_of_mem _ (hb q) i.castSucc (by simpa using hi)
      rw [h.coe_boxPoint hw', add_sub_cancel_left, abs_mul, abs_of_pos (h.pos _),
        mul_lt_iff_lt_one_right (h.pos _)] at this
      fin_cases i
      · change |2 * (q 0 : ℝ) - 1| < 1 at this
        rw [abs_lt] at this
        exact ⟨show 0 < (q 0 : ℝ) by linarith, show (q 0 : ℝ) < 1 by linarith⟩
      · change |2 * (q 1 : ℝ) - 1| < 1 at this
        rw [abs_lt] at this
        exact ⟨show 0 < (q 1 : ℝ) by linarith, show (q 1 : ℝ) < 1 by linarith⟩

/-- The dimensions in a face of a vertex box. -/
theorem IsVertexBox.dimAt_face (h : Γ.IsVertexBox ν r) (w : ℝ) (hw : |w| = 1) (q : Fin 2 → I) :
    (h.face w hw).dimAt q = Γ.dimAt (Γ.boxPoint ν r w q) - 1 := by
  exact Progressive2dDiagram.dimAt_ofDimFun (fun q => Γ.dimAt (Γ.boxPoint ν r w q) - 1) _ q

/-- The source `s_ν` of a vertex: the bottom face of a small box around it, rescaled to the unit
square. It depends on the box. Its points are always the lines that end at `ν` from below, but the
strata need not look like cones, and a line may lie on a surface in one small box and beside that
surface in another; so the diagrams of two boxes need not be isotopic.
Convention: the small cube is an argument, read as a box, since a cube loses steep lines: small means that it holds only strata having the vertex in their closure and that these leave it as they may leave the cube of a diagram, lines through bottom and top only.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.35 -/
def vertexSource (h : Γ.IsVertexBox ν r) : Progressive2dDiagram :=
  h.face (-1) (by norm_num)

/-- The target `t_ν` of a vertex: the top face of a small box around it, rescaled to the unit
square. It depends on the box in the same way as `vertexSource`.
Convention: the small cube is an argument, read as a box, since a cube loses steep lines: small means that it holds only strata having the vertex in their closure and that these leave it as they may leave the cube of a diagram, lines through bottom and top only.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.35 -/
def vertexTarget (h : Γ.IsVertexBox ν r) : Progressive2dDiagram :=
  h.face 1 abs_one

end Progressive3dDiagram

end CategoryTheory
