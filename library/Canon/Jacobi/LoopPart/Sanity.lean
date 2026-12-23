/-
Tests of the loop parts of series of open Jacobi diagrams.
-/
import Canon.Jacobi.LoopPart
import Canon.Jacobi.WheelDiagram
import Canon.Jacobi.WheelDiagram.Sanity
import Canon.Jacobi.MarkedOpenDiagram.Sanity
import Canon.Lemmas.Jacobi.LoopGraphEuler
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.SkeinStructure.LoopExpansion.LogLoops
import Canon.Models.FurtherTheory.LoopGrading

/-!
# Tests of loop parts

* A strut has no loops and a wheel has one.
* The diagram without components has no loop part.
* The loop parts are idempotent and orthogonal.
* On the series of connected diagrams, among which `log Z` lies, they are the parts of the grading
  of all open diagrams by the first Betti number, the dimension of the space of cycles of the graph,
  and such a series is their sum.
* They give the parts of an exponential with any number of loops, connected or not.
* The logarithm of the integral of the unknot has one loop.
* The theta graph is a graph with two loops, the tetrahedron one with three and a circle one with
  one; a circle beside a theta and two disjoint thetas are excluded.
-/

noncomputable section

namespace Jacobi

namespace LoopPartSanity

open TangleSpace TangleDiagram MarkedOpenDiagramTest

variable {k : Type*} [CommRing k]

/-- Property. The term of degree `d` of the part with `n` loops depends on the term of degree `d`
only. -/
theorem component_loopPart [Invertible (2 : k)] (n d : ℕ)
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    GradedCompletion.component _ d (loopPart k n x) =
      loopComponent k n (GradedCompletion.component _ d x) :=
  GradedCompletion.component_mapL _ _ _ _

/-- Property. The parts are projections onto complementary summands. -/
theorem loopComponent_loopComponent (m n : ℕ) (x : OpenSpace k) :
    loopComponent k m (loopComponent k n x) = if m = n then loopComponent k n x else 0 := by
  classical
  refine LinearMap.congr_fun (f := (loopComponent k m).comp (loopComponent k n))
    (g := if m = n then loopComponent k n else 0) (TangleSpace.hom_ext fun D => ?_) x |>.trans ?_
  · by_cases h : m = n
    · subst h
      rw [if_pos rfl, LinearMap.comp_apply, loopComponent_of]
      split_ifs with hD
      · rw [loopComponent_of, if_pos hD]
      · rw [map_zero]
    · rw [if_neg h, LinearMap.comp_apply, loopComponent_of, LinearMap.zero_apply]
      split_ifs with hD
      · rw [loopComponent_of, if_neg fun hm => h (by have := hm.2; have := hD.2; omega)]
      · rw [map_zero]
  · split_ifs <;> rfl

/-- The graph of a wheel is connected. -/
theorem connected_wheelDiagram (n : ℕ) : (wheelDiagram (n + 1)).graph.Connected := by
  refine ⟨⟨Sum.inl (0 : Fin (n + 1))⟩, ?_⟩
  have hnext : ∀ i : Fin (n + 1), (wheelGraph (n + 1)).Linked (Sum.inl i) (Sum.inl 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih =>
      refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single
        ⟨Sum.inl (i.succ, 2), rfl, ?_⟩) ih
      show Diagram.vertexOf (wheelFun (n + 1) (Sum.inl (i.succ, 2))) = Sum.inl i.castSucc
      simp [wheelFun, Diagram.vertexOf, finRotate_symm_apply, Fin.ext_iff]
      rw [Fin.coe_sub_one]
      simp [Fin.ext_iff]
  have hroot : ∀ a, (wheelGraph (n + 1)).Linked a (Sum.inl 0) := by
    rintro (i | i)
    · exact hnext i
    · exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨Sum.inr i, rfl, rfl⟩) (hnext i)
  exact fun a b => (hroot a).trans (Diagram.Linked.symm (hroot b))

/-- Value. A wheel has one loop. -/
theorem loopComponent_wheel (m n : ℕ) :
    loopComponent k m (wheel k (n + 1)) = if m = 1 then wheel k (n + 1) else 0 := by
  classical
  rw [wheel, loopComponent_of]
  have hcard : Fintype.card (wheelDiagram (n + 1)).V = n + 1 ∧
      Fintype.card (wheelDiagram (n + 1)).L = n + 1 := ⟨Fintype.card_fin _, Fintype.card_fin _⟩
  by_cases h : m = 1
  · rw [if_pos h, if_pos ⟨connected_wheelDiagram n, by omega⟩]
  · rw [if_neg h, if_neg fun hD => h (by have := hD.2; omega)]

/-- Value. The diagram without components has no part of any loop degree. -/
theorem loopComponent_one [Invertible (2 : k)] (m : ℕ) : loopComponent k m (1 : OpenSpace k) = 0 := by
  classical
  rw [OpenSpace.one_def, loopComponent_of, if_neg]
  rintro ⟨⟨⟨v⟩⟩, -⟩
  rcases v with v | v <;> exact v.elim

/-- Value. The strut has no loops. -/
theorem loopComponent_strut :
    loopComponent k 0 (of k _ SmallDiagram.strut) = of k _ SmallDiagram.strut := by
  classical
  rw [loopComponent_of, if_pos]
  refine ⟨?_, by decide⟩
  exact ⟨⟨Sum.inr (0 : Fin 2)⟩, fun a b => by
    rcases a with a | a
    · exact a.elim
    rcases b with b | b
    · exact b.elim
    by_cases h : a = b
    · subst h; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ⟨Sum.inr a, rfl, ?_⟩
      revert a b
      decide⟩

/-- Non-example. The strut is not killed by the part without loops. -/
theorem loopComponent_strut_ne_zero :
    loopComponent ℚ 0 (of ℚ _ SmallDiagram.strut) ≠ 0 := by
  rw [loopComponent_strut]
  exact TangleSpace.of_ne_zero_of_card_eq_zero ℚ _ SmallDiagram.strut rfl

/-- Non-example. A wheel is kept by the part with one loop. -/
theorem loopComponent_wheel_ne_zero : loopComponent ℚ 1 (wheel ℚ 2) ≠ 0 := by
  rw [loopComponent_wheel 1 1, if_pos rfl]
  exact WheelSanity.wheel_two_ne_zero ℚ

/-! ### Values on series -/

/-- Property. The loop parts of series are projections onto complementary summands. -/
theorem loopPart_loopPart [Invertible (2 : k)] (m n : ℕ)
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    loopPart k m (loopPart k n x) = if m = n then loopPart k n x else 0 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_loopPart, component_loopPart, loopComponent_loopComponent]
  split_ifs
  · rw [component_loopPart]
  · rw [map_zero]

/-- Value. A series whose term of degree `d` is a wheel has that term in the part with one loop
and in no other. -/
theorem component_loopPart_wheel [Invertible (2 : k)] (m n d : ℕ)
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (hx : GradedCompletion.component _ d x = wheel k (n + 1)) :
    GradedCompletion.component _ d (loopPart k m x) = if m = 1 then wheel k (n + 1) else 0 := by
  rw [component_loopPart, hx, loopComponent_wheel]

/-- Value. The series one, the diagram without components, has no part of any loop degree. -/
theorem loopPart_one [Invertible (2 : k)] (m : ℕ) :
    loopPart k m (1 : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) = 0 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_loopPart, GradedCompletion.component_one, map_zero]
  split_ifs
  · exact loopComponent_one m
  · rw [map_zero]

/-- Example. The series of the strut is kept by the part without loops, and is not zero. -/
theorem exists_loopPart_strut [Invertible (2 : ℚ)] :
    ∃ x : GradedCompletion (degreePart ℚ (fun _ : Unit => SiteKind.asterisk)),
      GradedCompletion.component _ 1 x = of ℚ _ SmallDiagram.strut ∧
        loopPart ℚ 0 x = x ∧ loopPart ℚ 0 x ≠ 0 := by
  classical
  let x : GradedCompletion (degreePart ℚ (fun _ : Unit => SiteKind.asterisk)) :=
    ⟨PowerSeries.monomial 1 (of ℚ _ SmallDiagram.strut), fun d => by
      rw [PowerSeries.coeff_monomial]
      split_ifs with h
      · exact Submodule.subset_span ⟨_, by rw [h]; rfl, rfl⟩
      · exact Submodule.zero_mem _⟩
  have hc : ∀ d, GradedCompletion.component _ d x =
      if d = 1 then of ℚ _ SmallDiagram.strut else 0 :=
    fun d => PowerSeries.coeff_monomial d 1 _
  have hx : loopPart ℚ 0 x = x := GradedCompletion.ext fun d => by
    rw [component_loopPart, hc]
    split_ifs
    · exact loopComponent_strut
    · rw [map_zero]
  refine ⟨x, by rw [hc, if_pos rfl], hx, fun h => ?_⟩
  have h1 := congrArg (GradedCompletion.component _ 1) h
  rw [map_zero, component_loopPart, hc, if_pos rfl] at h1
  exact loopComponent_strut_ne_zero h1

/-! ### The grading of the series of connected diagrams -/

section Connected

open FurtherTheory.LoopGrading

variable [Invertible (2 : k)]
  {x y : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}

/-- **The loop degree is the first Betti number.** On the series of connected diagrams, among
which the logarithm of the Kontsevich integral lies, the part of loop degree `n` is the part with
`n` loops for the grading of all open diagrams, connected or not, by the dimension of the space of
cycles of their graphs. -/
theorem component_loopPart_eq_bettiPart
    (hx : ∀ d, GradedCompletion.component _ d x ∈ Submodule.span k
      {z | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ z = of k _ D}) (n d : ℕ) :
    GradedCompletion.component _ d (loopPart k n x) =
      bettiPart k n (GradedCompletion.component _ d x) := by
  rw [component_loopPart, loopComponent_eq_bettiPart k n (hx d)]

/-- Property. A series of connected diagrams is the sum of its loop parts: in degree `d` there are
at most `d` loops. -/
theorem sum_component_loopPart
    (hx : ∀ d, GradedCompletion.component _ d x ∈ Submodule.span k
      {z | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ z = of k _ D}) (d : ℕ) :
    ∑ n ∈ Finset.range (d + 1), GradedCompletion.component _ d (loopPart k n x) =
      GradedCompletion.component _ d x := by
  simp only [component_loopPart_eq_bettiPart hx]
  exact sum_bettiPart k (GradedCompletion.component_mem d x)

/-- **The terms of the integral itself.** If `x` is a series of connected diagrams, such as the
logarithm of the Kontsevich integral, the loop parts of `x` sort all terms of `exp x`, connected or
not, by their number of loops: with a factor `t` for every loop these are the terms of the
exponential of the sum of the `t ^ n` times the part of loop degree `n`. -/
theorem sum_pow_smul_bettiPart_exp_eq [Algebra ℚ k] (t : k)
    (hx : ∀ d, GradedCompletion.component _ d x ∈ Submodule.span k
      {z | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ z = of k _ D})
    (hy : ∀ d, GradedCompletion.component _ d y = ∑ n ∈ Finset.range (d + 1),
      t ^ n • GradedCompletion.component _ d (loopPart k n x)) (d : ℕ) :
    ∑ n ∈ Finset.range (d + 1), t ^ n • bettiPart k n (GradedCompletion.component _ d
      (GradedCompletion.exp x)) = GradedCompletion.component _ d (GradedCompletion.exp y) :=
  sum_pow_smul_bettiPart_exp t hx hy d

/-- Value. The integral of the unknot: the logarithm of the wheels element has one loop only, and
its terms there are the wheels with the modified Bernoulli numbers. -/
theorem component_loopPart_log_wheelsElement (k : Type*) [Field k] [CharZero k] (n : ℕ) {d : ℕ}
    (hd : 0 < d) :
    GradedCompletion.component _ d (loopPart k n (GradedCompletion.log (wheelsElement k))) =
      if n = 1 then algebraMap ℚ k (modifiedBernoulli d) • wheel k d else 0 := by
  rw [SkeinStructure.LoopExpansion.component_loopPart_log n (g := wheelsElement k)
    (GradedCompletion.component_zero_exp _) hd,
    SkeinStructure.LoopExpansion.loopComponent_component_wheelsElement k n hd]

end Connected

/-! ### Graphs with loops -/

/-- Example. The theta graph has two loops. -/
theorem isLoopGraph_theta (f : Fin 3 → PowerSeries ℚ) : (theta f).IsLoopGraph 2 := by
  refine ⟨⟨⟨Sum.inl (Sum.inl 0)⟩, ?_⟩, rfl⟩
  have hadj : ∀ x, ((theta f).attachGraph fun _ => 1).Linked (Diagram.vertexOf x)
      (Diagram.vertexOf (((theta f).attachGraph fun _ => 1).pair x)) :=
    fun x => Relation.ReflTransGen.single ⟨x, rfl, rfl⟩
  have hmid : ∀ e : Fin 3, ((theta f).attachGraph fun _ => 1).Linked (Sum.inl (Sum.inl 0))
      (Sum.inl (Sum.inr ⟨e, 0⟩)) := fun e => hadj (Sum.inl (Sum.inl 0, e))
  have hroot : ∀ a, ((theta f).attachGraph fun _ => 1).Linked (Sum.inl (Sum.inl 0)) a := by
    rintro ((v | ⟨e, i⟩) | ⟨e, i⟩)
    · fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hmid 0).trans (hadj (Sum.inl (Sum.inr ⟨0, 0⟩, 1)))
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hmid e
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (hmid e).trans (hadj (Sum.inl (Sum.inr ⟨e, 0⟩, 0)))
  exact fun a b => (Diagram.Linked.symm (hroot a)).trans (hroot b)

/-- Example. The trivalent graph with two vertices and three edges between them has two loops. -/
theorem isLoopGraph_two_vertices :
    ({ V := Fin 2, E := Fin 3,
       glue := Sum.elim (fun x => Sum.inr (x.2, x.1)) fun y => Sum.inl (y.2, y.1),
       glue_glue := by decide, glue_slot := by decide, glue_end := by decide,
       series := fun _ => 0 } : MarkedOpenDiagram ℚ).IsLoopGraph 2 :=
  isLoopGraph_theta fun _ => 0

/-- Value. With two vertices and two loops the theta graph has three edges. -/
theorem card_edges_theta (f : Fin 3 → PowerSeries ℚ) :
    Fintype.card (theta f).E + 3 = 3 * 2 :=
  (isLoopGraph_theta f).card_edges le_rfl

/-- Non-example. The theta graph does not have three loops. -/
theorem not_isLoopGraph_theta_three (f : Fin 3 → PowerSeries ℚ) :
    ¬ (theta f).IsLoopGraph 3 := fun h => by
  have := h.2
  simp at this

/-- The tetrahedron graph: four vertices, any two of them joined by an edge. -/
abbrev tetrahedron : MarkedOpenDiagram ℚ where
  V := Fin 4
  E := Fin 6
  glue := Sum.elim
    (fun x => Sum.inr (![![(0, 0), (1, 0), (2, 0)], ![(0, 1), (3, 0), (4, 0)],
      ![(1, 1), (3, 1), (5, 0)], ![(2, 1), (4, 1), (5, 1)]] x.1 x.2))
    fun y => Sum.inl (![![(0, 0), (1, 0)], ![(0, 1), (2, 0)], ![(0, 2), (3, 0)],
      ![(1, 1), (2, 1)], ![(1, 2), (3, 1)], ![(2, 2), (3, 2)]] y.1 y.2)
  glue_glue := by decide
  glue_slot := by decide
  glue_end := by decide
  series := fun _ => 1

/-- Example. The tetrahedron graph has three loops. -/
theorem isLoopGraph_tetrahedron : tetrahedron.IsLoopGraph 3 := by
  refine ⟨⟨⟨Sum.inl (Sum.inl 0)⟩, ?_⟩, rfl⟩
  have hadj : ∀ x, (tetrahedron.attachGraph fun _ => 1).Linked (Diagram.vertexOf x)
      (Diagram.vertexOf ((tetrahedron.attachGraph fun _ => 1).pair x)) :=
    fun x => Relation.ReflTransGen.single ⟨x, rfl, rfl⟩
  have hvert : ∀ v : Fin 4, (tetrahedron.attachGraph fun _ => 1).Linked (Sum.inl (Sum.inl 0))
      (Sum.inl (Sum.inl v)) := by
    intro v
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact (hadj (Sum.inl (Sum.inl 0, 0))).trans (hadj (Sum.inl (Sum.inr ⟨0, 0⟩, 1)))
    · exact (hadj (Sum.inl (Sum.inl 0, 1))).trans (hadj (Sum.inl (Sum.inr ⟨1, 0⟩, 1)))
    · exact (hadj (Sum.inl (Sum.inl 0, 2))).trans (hadj (Sum.inl (Sum.inr ⟨2, 0⟩, 1)))
  have hmid : ∀ e : Fin 6, (tetrahedron.attachGraph fun _ => 1).Linked (Sum.inl (Sum.inl 0))
      (Sum.inl (Sum.inr ⟨e, 0⟩)) := by
    intro e
    fin_cases e
    · exact hadj (Sum.inl (Sum.inl 0, 0))
    · exact hadj (Sum.inl (Sum.inl 0, 1))
    · exact hadj (Sum.inl (Sum.inl 0, 2))
    · exact (hvert 1).trans (hadj (Sum.inl (Sum.inl 1, 1)))
    · exact (hvert 1).trans (hadj (Sum.inl (Sum.inl 1, 2)))
    · exact (hvert 2).trans (hadj (Sum.inl (Sum.inl 2, 2)))
  have hroot : ∀ a, (tetrahedron.attachGraph fun _ => 1).Linked (Sum.inl (Sum.inl 0)) a := by
    rintro ((v | ⟨e, i⟩) | ⟨e, i⟩)
    · exact hvert v
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hmid e
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (hmid e).trans (hadj (Sum.inl (Sum.inr ⟨e, 0⟩, 0)))
  exact fun a b => (Diagram.Linked.symm (hroot a)).trans (hroot b)

/-- Example. A circle without vertices is the graph with one loop, and has no other number of
loops. -/
theorem isLoopGraph_circle_iff (f : PowerSeries k) (n : ℕ) :
    (circle f).IsLoopGraph n ↔ n = 1 := by
  constructor
  · intro h
    have := h.2
    simp at this
    omega
  · rintro rfl
    refine ⟨⟨⟨Sum.inl (Sum.inr ⟨(), 0⟩)⟩, ?_⟩, by simp⟩
    have hroot : ∀ a, ((circle f).attachGraph fun _ => 1).Linked (Sum.inl (Sum.inr ⟨(), 0⟩)) a := by
      rintro ((v | ⟨⟨⟩, i⟩) | ⟨⟨⟩, i⟩)
      · exact v.elim
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact Relation.ReflTransGen.refl
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact Relation.ReflTransGen.single ⟨Sum.inl (Sum.inr ⟨(), 0⟩, 0), rfl, rfl⟩
    exact fun a b => (Diagram.Linked.symm (hroot a)).trans (hroot b)

/-- A theta graph and a circle without vertices. -/
abbrev thetaWithCircle : MarkedOpenDiagram ℚ where
  V := Fin 2
  E := Fin 3 ⊕ Unit
  glue := Sum.elim (fun x => Sum.inr (Sum.inl x.2, x.1)) fun y =>
    Sum.elim (fun e => Sum.inl (y.2, e)) (fun u => Sum.inr (Sum.inr u, 1 - y.2)) y.1
  glue_glue := by decide
  glue_slot := by decide
  glue_end := by decide
  series := fun _ => 1

/-- Non-example. A circle without vertices beside a theta graph is excluded, although the
vertices are connected and have the number of a graph with two loops. -/
theorem not_isLoopGraph_thetaWithCircle : ¬ thetaWithCircle.IsLoopGraph 2 := fun h =>
  haveI : Nonempty thetaWithCircle.V := ⟨(0 : Fin 2)⟩
  MarkedOpenDiagram.glue_ne_of_connected h.1 (Sum.inr ()) rfl

/-- Two disjoint theta graphs. -/
abbrev twoThetas : MarkedOpenDiagram ℚ where
  V := Fin 2 × Fin 2
  E := Fin 2 × Fin 3
  glue := Sum.elim (fun x => Sum.inr ((x.1.1, x.2), x.1.2))
    fun y => Sum.inl ((y.1.1, y.2), y.1.2)
  glue_glue := by rintro (⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩) <;> rfl
  glue_slot := by rintro ⟨⟨a, b⟩, c⟩ y h; cases h
  glue_end := by rintro ⟨a, b⟩ i f j h; cases h
  series := fun _ => 1

/-- Non-example. Two disjoint theta graphs have the number of vertices of a graph with three
loops, but are not connected. -/
theorem not_isLoopGraph_twoThetas : ¬ twoThetas.IsLoopGraph 3 := by
  rintro ⟨⟨-, h⟩, -⟩
  let side : (twoThetas.V ⊕ Σ _e : twoThetas.E, Fin 1) ⊕ (Σ _e : twoThetas.E, Fin 1) → Fin 2 :=
    Sum.elim (Sum.elim Prod.fst fun x => x.1.1) fun x => x.1.1
  have hside : ∀ a b, (twoThetas.attachGraph fun _ => 1).Linked a b → side a = side b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ hadj ih =>
      obtain ⟨x, rfl, rfl⟩ := hadj
      refine ih.trans ?_
      rcases x with ⟨(⟨t, v⟩ | ⟨⟨t, e⟩, i⟩), j⟩ | ⟨⟨t, e⟩, i⟩
      · fin_cases t <;> fin_cases v <;> fin_cases j <;> rfl
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        fin_cases t <;> fin_cases e <;> fin_cases j <;> rfl
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl
  exact absurd (hside _ _ (h (Sum.inl (Sum.inl (0, 0))) (Sum.inl (Sum.inl (1, 0))))) (by decide)

end LoopPartSanity

end Jacobi

end
