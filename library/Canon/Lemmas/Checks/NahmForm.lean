/-
The quadratic form of the Nahm sum of an alternating diagram, from matrices on its regions.
-/
import Canon.Lemmas.FurtherTheory.NahmSum.SumData
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The quadratic form of the Nahm sum

The form `Q` of Garoufalidis and Lê comes from a matrix on the regions of a reduced alternating
diagram, the vertices of the graph dual to the diagram: the degree and adjacency matrices of this
graph plus the Laplacian of the Tait graph, which joins at each crossing the two regions that the
over strand sweeps when it turns clockwise. Here the matrices are those of a graph given by the
ends of its edges, and `Diagram.PD.nahmA` is shown to be the value of this matrix, the vertices and
faces used there being matched with the regions.

## Main results

* `Checks.NahmForm.nahmA_eq_dotProduct`.
-/

namespace Checks.NahmForm

open Finset Diagram Matrix

section Graph

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- The adjacency matrix of the graph in which an edge `e` has the ends `ends e`: the number of
edges that connect two vertices. -/
def adjacency (ends : E → Sym2 V) : Matrix V V ℤ :=
  .of fun v w => #{e | ends e = s(v, w)}

/-- The diagonal matrix of the degrees, where a loop counts twice. -/
def degree (ends : E → Sym2 V) : Matrix V V ℤ :=
  .diagonal fun v => #{e | v ∈ ends e} + #{e | ends e = s(v, v)}

/-- The Laplacian: adjacency minus degrees. -/
def laplacian (ends : E → Sym2 V) : Matrix V V ℤ := -degree ends + adjacency ends

variable [Fintype V] {a b : E → V} (hab : ∀ e, a e ≠ b e) (x : V → ℤ)
include hab

/-- The quadratic form of the adjacency matrix of a graph without loops. -/
theorem dotProduct_adjacency :
    x ⬝ᵥ adjacency (fun e => s(a e, b e)) *ᵥ x = ∑ e, 2 * (x (a e) * x (b e)) := by
  have h : ∀ v w, x v * ((adjacency (fun e => s(a e, b e)) v w) * x w) =
      ∑ e, ((if v = a e then if w = b e then x v * x w else 0 else 0) +
        if v = b e then if w = a e then x v * x w else 0 else 0) := by
    intro v w
    rw [adjacency, of_apply, card_filter, Nat.cast_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    have := hab e
    by_cases h1 : v = a e <;> by_cases h2 : w = b e <;> by_cases h3 : v = b e <;>
      by_cases h4 : w = a e <;> simp_all [eq_comm]
  simp only [dotProduct, mulVec, mul_sum, h]
  rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [sum_add_distrib]
  simp
  ring

/-- The quadratic form of the degrees of a graph without loops. -/
theorem dotProduct_degree :
    x ⬝ᵥ degree (fun e => s(a e, b e)) *ᵥ x = ∑ e, (x (a e) ^ 2 + x (b e) ^ 2) := by
  have h : ∀ v, x v * ((#{e | v ∈ s(a e, b e)} + #{e | s(a e, b e) = s(v, v)} : ℤ) * x v) =
      ∑ e, ((if v = a e then x v ^ 2 else 0) + if v = b e then x v ^ 2 else 0) := by
    intro v
    rw [card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib, sum_mul, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    have := hab e
    by_cases h1 : v = a e <;> by_cases h2 : v = b e <;> simp_all [eq_comm, sq]
  simp only [dotProduct, degree, mulVec_diagonal, h]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [sum_add_distrib]
  simp

end Graph

variable (D : PD)

/-- The regions of a diagram, each given by the closed walk around its boundary. -/
abbrev Region : Type := Quotient (Equiv.Perm.SameCycle.setoid D.nextCorner)

instance : DecidableRel (Equiv.Perm.SameCycle.setoid D.nextCorner).r :=
  fun a b => inferInstanceAs (Decidable (D.nextCorner.SameCycle a b))

instance : DecidableEq (Region D) := inferInstanceAs (DecidableEq (Quotient _))

instance : Fintype (Region D) := inferInstanceAs (Fintype (Quotient _))

/-- The region of a corner, which is named by the dart that bounds it on the counterclockwise
side. -/
def region (d : D.Dart) : Region D := Quotient.mk _ d

/-- The dual graph of the diagram: an edge for each arc, joining the regions on its two sides. -/
def dualEnds (i : D.TaitIncidence) : Sym2 (Region D) := s(region D i.1, region D (D.edge i.1))

/-- The Tait graph of the diagram: an edge for each crossing, joining the regions of the corners
that the over strand sweeps when it turns clockwise. -/
def taitEnds (c : D.Crossing) : Sym2 (Region D) :=
  s(region D (c, if D.isOver (c, 0) then 0 else 1), region D (c, if D.isOver (c, 0) then 2 else 3))

variable {D}

/-- The vertex or face at a corner: the circle of the all-`A` state at an over dart, the face at an
under dart. -/
def cornerVertex (d : D.Dart) : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace :=
  if hd : D.isOver d = false then Sum.inr (D.incidenceFace ⟨d, hd⟩)
  else Sum.inl (D.dartCircle (fun _ => false) d)

/-- The face at an under dart. -/
theorem cornerVertex_under {d : D.Dart} (hd : D.isOver d = false) :
    cornerVertex d = Sum.inr (D.incidenceFace ⟨d, hd⟩) :=
  dif_pos hd

/-- The circle at an over dart. -/
theorem cornerVertex_over {d : D.Dart} (hd : D.isOver d = true) :
    cornerVertex d = Sum.inl (D.dartCircle (fun _ => false) d) :=
  dif_neg (by simp [hd])

/-- The corners of a region of an alternating diagram have one vertex or face. -/
theorem cornerVertex_nextCorner (h : D.IsAlternating) (d : D.Dart) :
    cornerVertex (D.nextCorner d) = cornerVertex d := by
  have hov : D.isOver (D.nextCorner d) = D.isOver d := by
    rw [PD.nextCorner_apply, PD.isOver_rot_eq_not, h, Bool.not_not]
  cases hd : D.isOver d
  · rw [cornerVertex_under (hov.trans hd), cornerVertex_under hd]
    exact congrArg Sum.inr (Quotient.sound
      (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl D.nextCorner d)))
  · rw [cornerVertex_over (hov.trans hd), cornerVertex_over hd, PD.nextCorner_apply,
      ← PD.smooth_isOver D (D.edge d) (b := false) (by rw [h, hd]; rfl), PD.dartCircle_smooth_self,
      PD.dartCircle_edge_self]

/-- The regions of an alternating diagram in which every component meets a crossing are the
circles of the all-`A` state and the faces. -/
noncomputable def regionEquiv (h : D.IsAlternating) (hl : D.loops = 0) :
    Region D ≃ (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace :=
  Equiv.ofBijective (Quotient.lift cornerVertex fun _ _ hab =>
    CombinatorialMapB.eq_of_sameCycle (cornerVertex_nextCorner h) hab) <| by
    refine ⟨fun p q hpq => ?_, fun v => ?_⟩
    · induction p, q using Quotient.inductionOn₂ with
      | _ d d' =>
        refine Quotient.sound ?_
        change cornerVertex d = cornerVertex d' at hpq
        cases hd : D.isOver d <;> cases hd' : D.isOver d'
        · rw [cornerVertex_under hd, cornerVertex_under hd'] at hpq
          have hf : D.incidenceFace ⟨d, hd⟩ = D.incidenceFace ⟨d', hd'⟩ := Sum.inr.inj hpq
          exact (Quotient.exact hf : D.nextCorner.SameCycle d d')
        · rw [cornerVertex_under hd, cornerVertex_over hd'] at hpq
          cases hpq
        · rw [cornerVertex_over hd, cornerVertex_under hd'] at hpq
          cases hpq
        · rw [cornerVertex_over hd, cornerVertex_over hd'] at hpq
          exact h.sameCycle_of_dartCircle_eq (k := true) hd hd' (Sum.inl.inj hpq)
    · rcases v with v | p
      · obtain ⟨d, rfl⟩ := FurtherTheory.NahmSum.exists_dartCircle_eq hl _ v
        cases hd : D.isOver d
        · refine ⟨region D (D.edge d), ?_⟩
          change cornerVertex (D.edge d) = _
          rw [cornerVertex_over (by rw [h, hd]; rfl), PD.dartCircle_edge_self]
        · exact ⟨region D d, cornerVertex_over hd⟩
      · induction p using Quotient.inductionOn with
        | _ i => exact ⟨region D i.1, cornerVertex_under i.2⟩

/-- The vertex or face of the region at a corner. -/
theorem regionEquiv_region (h : D.IsAlternating) (hl : D.loops = 0) (d : D.Dart) :
    regionEquiv h hl (region D d) = cornerVertex d :=
  rfl

/-- The quadratic form `A = 2 Q` of the Nahm sum of a reduced alternating diagram is the form of
the matrix `Deg + Adj` of the dual graph plus the Laplacian of the Tait graph. -/
theorem nahmA_eq_dotProduct (h : D.IsAlternating) (hr : D.IsReduced) (hl : D.loops = 0)
    (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ) :
    D.nahmA l = (l ∘ regionEquiv h hl) ⬝ᵥ
      (degree (dualEnds D) + adjacency (dualEnds D) + laplacian (taitEnds D)) *ᵥ
        (l ∘ regionEquiv h hl) := by
  have hdual : ∀ i : D.TaitIncidence, region D i.1 ≠ region D (D.edge i.1) := by
    intro i hi
    have := congrArg (regionEquiv h hl) hi
    rw [regionEquiv_region, regionEquiv_region, cornerVertex_under i.2,
      cornerVertex_over (by rw [h, i.2]; rfl)] at this
    cases this
  have hover : ∀ c : D.Crossing, ∃ i : ZMod 4, (if D.isOver (c, 0) then 0 else 1) = i ∧
      (if D.isOver (c, 0) then 2 else 3) = i + 2 ∧ D.isOver (c, i) = true ∧
      D.isOver (c, i + 2) = true := by
    intro c
    have h1 : D.isOver (c, 1) = !D.isOver (c, 0) := PD.isOver_rot_eq_not D (c, 0)
    have h2 : D.isOver (c, 2) = !D.isOver (c, 1) := PD.isOver_rot_eq_not D (c, 1)
    have h3 : D.isOver (c, 3) = !D.isOver (c, 2) := PD.isOver_rot_eq_not D (c, 2)
    cases h0 : D.isOver (c, 0)
    · exact ⟨1, rfl, rfl, by rw [h1, h0]; rfl, by
        change D.isOver (c, 3) = true
        rw [h3, h2, h1, h0]
        rfl⟩
    · exact ⟨0, rfl, rfl, h0, by
        change D.isOver (c, 2) = true
        rw [h2, h1, h0]
        rfl⟩
  have hpair : ∀ c : D.Crossing,
      s(cornerVertex (c, if D.isOver (c, 0) then 0 else 1),
        cornerVertex (c, if D.isOver (c, 0) then 2 else 3)) =
      s(Sum.inl (D.dartCircle (fun _ => false) (c, 0)),
        Sum.inl (D.dartCircle (fun _ => false) (c, 2))) := by
    intro c
    obtain ⟨i, hi, hi', ho, ho'⟩ := hover c
    rw [hi, hi', cornerVertex_over ho, cornerVertex_over ho']
    exact congrArg (Sym2.map Sum.inl) (D.sym2_dartCircle_opp (fun _ => false) c i)
  have htait : ∀ c : D.Crossing, region D (c, if D.isOver (c, 0) then 0 else 1) ≠
      region D (c, if D.isOver (c, 0) then 2 else 3) := by
    intro c hc
    have hne := D.isAAdequate_iff_dartCircle_ne.1 (hr.isAdequate_of_isAlternating h).1 c
    have hp := hpair c
    rw [← regionEquiv_region h hl, ← regionEquiv_region h hl, hc] at hp
    rcases Sym2.eq_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (Sum.inl.inj (h1.symm.trans h2))
    · exact hne (Sum.inl.inj (h2.symm.trans h1))
  rw [laplacian, add_mulVec, add_mulVec, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_add, dotProduct_neg]
  unfold dualEnds taitEnds
  rw [dotProduct_degree hdual, dotProduct_adjacency hdual, dotProduct_degree htait,
    dotProduct_adjacency htait, FurtherTheory.NahmSum.nahmA_eq_sum, sum_sub_distrib,
    ← Fintype.sum_prod_type (f := fun e : D.Crossing × Fin 2 =>
      (l (Sum.inl (FurtherTheory.NahmSum.vertexAt D e)) +
        l (Sum.inr (FurtherTheory.NahmSum.faceAt D e))) ^ 2),
    Equiv.sum_comp D.underEquiv fun i : D.TaitIncidence =>
      (l (Sum.inl (D.incidenceVertex i)) + l (Sum.inr (D.incidenceFace i))) ^ 2,
    ← sum_add_distrib, ← sum_neg_distrib, ← sum_add_distrib, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, regionEquiv_region]
    rw [cornerVertex_under i.2, cornerVertex_over (by rw [h, i.2]; rfl), PD.dartCircle_edge_self]
    simp only [PD.incidenceVertex]
    ring
  · refine sum_congr rfl fun c _ => ?_
    simp only [Function.comp_apply, regionEquiv_region]
    rcases Sym2.eq_iff.1 (hpair c) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring

end Checks.NahmForm
