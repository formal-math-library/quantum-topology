/-
Tests for admissible triples.
-/
import Canon.CGP.AdmissibleTriple
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.CGP.RoundCompatible
import Canon.Lemmas.Manifold.Orientation.CircleProdSphere
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.VoidComplement

/-!
# Tests for `CGP.IsAdmissible`

* An admissible triple is compatible; for a connected manifold the condition on the components
  is asked once; a triple with no projective colour and an integral class is not admissible.
* The unknot of the 3-sphere coloured by `V_α`, with the class taking the value `a` on a loop
  winding once around it: the triple is admissible exactly when it is compatible and `a` is not
  in `ℤ/2ℤ` or `V_α` is projective.  So it is admissible for `α` not an integer and for `α = 0`,
  where the class is integral; for `r = 3` and `α = 1` it is compatible but not admissible.
* The empty graph: a connected manifold with the empty graph is admissible exactly when the
  class takes a value outside `ℤ/2ℤ` on a loop.  So is `S¹ × S²` with a class that is not
  integral on the circle factor; the 3-sphere with its empty graph is not admissible.
* Several components: the disjoint union of two copies of `S¹ × S²` with the empty graph is
  admissible when the class is not integral on either circle factor, and is not admissible when
  the class vanishes on the second copy, whatever its value on the first.
-/

namespace CGP.AdmissibleTripleSanity

universe u

open CategoryTheory MonoidalCategory RibbonGraphB QuantumGroup UnrolledSl2 AlgebraicTopology Set
open scoped Manifold ContDiff

/-! ### General triples -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Property. An admissible triple is a compatible triple. -/
theorem IsAdmissible.isCompatible {r : ℕ} [NeZero r] {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsAdmissible r T w) : IsCompatible r T w :=
  h.1

/-- Value, the connected case. For a connected manifold, a triple is admissible exactly when it
is compatible and either the class takes a value outside `ℤ/2ℤ` on a closed curve of the
complement of the graph, or an edge of the graph has a projective colour. -/
theorem isAdmissible_iff_of_connected [ConnectedSpace M] (r : ℕ) [NeZero r]
    (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    IsAdmissible r T w ↔ IsCompatible r T w ∧
      ((∃ (y : ↥(T.support)ᶜ) (γ : Path y y), ∀ n : ℤ,
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠
          ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      ∃ z ∈ T.strands, Projective z.2.2.2) := by
  simp only [IsAdmissible, PreconnectedSpace.connectedComponent_eq_univ, mem_univ, true_and,
    forall_const]

/-- Property. A manifold without points is admissible with its empty graph: there is no
connected component to ask. -/
theorem isAdmissible_of_isEmpty [IsEmpty M] (r : ℕ) [NeZero r]
    (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    IsAdmissible r T w :=
  ⟨fun _ _ _ μ _ => isEmptyElim (μ 1 : M), fun x => isEmptyElim x⟩

/-- Non-example. A triple on a manifold with a point is not admissible when the class is
integral, taking its values on closed curves in `ℤ/2ℤ`, and no edge has a projective colour:
neither (a) nor (b) holds. -/
theorem not_isAdmissible_of_integral [Nonempty M] (r : ℕ) [NeZero r]
    (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hw : ∀ (y : ↥(T.support)ᶜ) (γ : Path y y), ∃ n : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w =
        ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (hT : ∀ z ∈ T.strands, ¬ Projective z.2.2.2) : ¬ IsAdmissible r T w := by
  rintro ⟨-, h⟩
  obtain ⟨y, γ, -, hγ⟩ | ⟨z, hz, -, hP⟩ := h (Classical.arbitrary M)
  · obtain ⟨n, hn⟩ := hw y γ
    exact hγ n hn
  · exact hT z hz hP

/-- Value, the zero class. The triple of a graph drawn by `P` with the zero class is admissible
exactly when every colour is homogeneous of degree `0` and every connected component of the
manifold contains a point of a ribbon with a projective colour: the zero class is integral, so
that (b) is asked of every component.  These are the conditions under which a closed ribbon
graph with the zero class is a closed decorated cobordism (`CGP.DecoratedCobordism`, whose
field `admissible` asks the same of the components). -/
theorem isAdmissible_graph_zero_iff (r : ℕ) [NeZero r]
    (P : InManifold.Drawing (WeightModuleB r) o) :
    IsAdmissible r P.graph 0 ↔
      (∀ ρ, WeightModuleB.hasDegree r 0 (P.diagram.colouring.ribbon ρ)) ∧
        ∀ x : M, ∃ (ρ : Fin P.diagram.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧
          P.chart (P.diagram.strand ρ s) ∈ connectedComponent x ∧
          Projective (P.diagram.colouring.ribbon ρ) := by
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨fun ρ => ?_, fun x => ?_⟩
    · obtain ⟨μ, hμ⟩ := P.exists_isMeridian ρ
      simpa using hc _ _ (P.isEdge ρ) μ hμ
    · obtain ⟨y, γ, -, hγ⟩ | ⟨z, hz, hx, hP⟩ := h x
      · exact absurd (by simp) (hγ 0)
      · obtain ⟨ρ, s, hs, h1, h2⟩ := P.exists_strand_of_mem_strands hz
        exact ⟨ρ, s, hs, h1 ▸ hx, h2 ▸ hP⟩
  · rintro ⟨hdeg, h⟩
    refine ⟨fun e X he μ hμ => ?_, fun x => Or.inr ?_⟩
    · obtain ⟨ρ, rfl⟩ := he.exists_ribbon
      simpa using hdeg ρ
    · obtain ⟨ρ, s, hs, hx, hP⟩ := h x
      exact ⟨_, ⟨(P.diagram.strand ρ s, _, _, _), ⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩,
        hx, hP⟩

end General

/-! ### The unknot of the 3-sphere coloured by `V_α` -/

/-- Value. The unknot of the 3-sphere coloured by `V_α`, with the class taking the value `a` on
a loop winding once counterclockwise around it, is an admissible triple exactly when it is
compatible, `±a` being the degree `α + r - 1` of `V_α`, and either `a` is not in `ℤ/2ℤ`, so that
the class is not integral, or the colour `V_α` is projective. -/
theorem isAdmissible_roundGraph_typicalModule_iff (r : ℕ) [NeZero r] (α : ℂ) (d : Bool)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsAdmissible r (roundGraph (typicalModule r α) d) (roundClass (typicalModule r α) d _ a) ↔
      (if d then (1 : ℤ) else -1) • a =
          ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∧
        ((∀ n : ℤ, a ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
          Projective (typicalModule r α)) := by
  rw [IsAdmissible, isCompatible_roundGraph_typicalModule_iff]
  obtain ⟨μ, hμ⟩ := exists_isMeridian_roundGraph (typicalModule r α) d
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h x => ?_⟩
  · obtain ⟨y, γ, -, hγ⟩ | ⟨z, hz, -, hP⟩ := h (μ 1)
    · refine Or.inl fun n hn => ?_
      subst hn
      obtain ⟨m, hm⟩ := exists_evalLoop_roundClass_intCast (typicalModule r α) d n γ
      exact hγ m hm
    · obtain ⟨s, k, -, -, -, hX⟩ := exists_of_mem_strands_roundGraph _ d hz
      exact Or.inr (hX ▸ hP)
  · rcases h with h | h
    · refine Or.inl ⟨μ 1, FundamentalGroup.circleLoop μ, ?_, fun n hn => ?_⟩
      · rw [connectedComponent_sphere3]
        exact mem_univ _
      · rw [evalLoop_roundClass_of_isMeridian _ d a _ μ hμ] at hn
        cases d
        · refine h (-n) ?_
          rw [show roundSign false = -1 from rfl, neg_one_zsmul] at hn
          rw [Int.cast_neg, QuotientAddGroup.mk_neg, ← hn, neg_neg]
        · refine h n ?_
          rwa [show roundSign true = 1 from rfl, one_zsmul] at hn
    · obtain ⟨z, hz, hX⟩ := exists_mem_strands_roundGraph (typicalModule r α) d
      refine Or.inr ⟨z, hz, ?_, hX ▸ h⟩
      rw [connectedComponent_sphere3]
      exact mem_univ _

/-- Example. For `α` not an integer, the unknot of the 3-sphere directed counterclockwise and
coloured by `V_α`, with the class taking the value `α + r - 1` modulo `2ℤ` on a loop winding once
counterclockwise around it, is an admissible triple: the class is not integral, and `V_α` is
projective. -/
theorem isAdmissible_roundGraph_typicalModule (r : ℕ) [NeZero r] (α : ℂ) (hα : ∀ n : ℤ, α ≠ n) :
    IsAdmissible r (roundGraph (typicalModule r α) true)
      (roundClass (typicalModule r α) true _
        ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) := by
  refine (isAdmissible_roundGraph_typicalModule_iff r α true _).2 ⟨one_zsmul _, Or.inl ?_⟩
  intro n hn
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 hn)
  refine hα (n - r + 1 - 2 * k) ?_
  rw [zsmul_eq_mul] at hk
  push_cast
  linear_combination hk

/-- Example, an integral class. The unknot of the 3-sphere coloured by `V_0`, with the class
taking the value `r - 1` modulo `2ℤ` on a loop winding once around it, is an admissible triple:
the class is integral, and even zero for odd `r`, but the colour `V_0` is projective. -/
theorem isAdmissible_roundGraph_typicalModule_zero (r : ℕ) [NeZero r] :
    IsAdmissible r (roundGraph (typicalModule r 0) true)
      (roundClass (typicalModule r 0) true _
        (((r : ℂ) - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) := by
  refine (isAdmissible_roundGraph_typicalModule_iff r 0 true _).2
    ⟨by rw [if_pos rfl, one_zsmul, zero_add], Or.inr (WeightModuleB.projective_typicalModule (Or.inr ⟨0, ?_⟩))⟩
  simp

/-- Non-example, an integral class that is not zero. At `r = 3` the unknot of the 3-sphere
coloured by `V_1`, with the class taking the value `1` modulo `2ℤ` on a loop winding once
around it, is a compatible triple, as `V_1` has degree `3 = 1` modulo `2ℤ`, but it is not
admissible: the class is integral and `V_1` is not projective. -/
theorem not_isAdmissible_roundGraph_three :
    IsCompatible 3 (roundGraph (typicalModule 3 1) true)
        (roundClass (typicalModule 3 1) true _
          ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
      ¬ IsAdmissible 3 (roundGraph (typicalModule 3 1) true)
        (roundClass (typicalModule 3 1) true _
          ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) := by
  have hc : (if true then (1 : ℤ) else -1) • ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
      (((1 : ℂ) + (3 : ℕ) - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    rw [if_pos rfl, one_zsmul, QuotientAddGroup.eq]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨1, by norm_num⟩
  refine ⟨(isCompatible_roundGraph_typicalModule_iff 3 1 true _).2 hc, fun h => ?_⟩
  obtain ⟨-, h1 | h1⟩ := (isAdmissible_roundGraph_typicalModule_iff 3 1 true _).1 h
  · exact h1 1 (by norm_num)
  · have h2 := not_isProjective_typicalModule (r := 3) (β := 1) (by norm_num)
    rw [Int.cast_one] at h2
    exact h2 h1

/-- Non-example, the zero class. At `r = 2` the unknot of the 3-sphere coloured by `V_1`, with
the zero class, is a compatible triple, as `V_1` has degree `2 = 0` modulo `2ℤ`, but it is not
admissible: it has an edge, but the colour `V_1` of the edge is not projective. -/
theorem not_isAdmissible_roundGraph_two (d : Bool) :
    IsCompatible 2 (roundGraph (typicalModule 2 1) d) (roundClass (typicalModule 2 1) d _ 0) ∧
      ¬ IsAdmissible 2 (roundGraph (typicalModule 2 1) d)
        (roundClass (typicalModule 2 1) d _ 0) := by
  have hc : (if d then (1 : ℤ) else -1) • (0 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
      (((1 : ℂ) + (2 : ℕ) - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    rw [smul_zero, eq_comm, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨1, by norm_num⟩
  refine ⟨(isCompatible_roundGraph_typicalModule_iff 2 1 d _).2 hc, fun h => ?_⟩
  obtain ⟨-, h1 | h1⟩ := (isAdmissible_roundGraph_typicalModule_iff 2 1 d _).1 h
  · exact h1 0 (by norm_num)
  · have h2 := not_isProjective_typicalModule (r := 2) (β := 1) (by norm_num)
    rw [Int.cast_one] at h2
    exact h2 h1

/-- Non-example, a projective colour with the wrong class. For `α` not an integer the unknot of
the 3-sphere coloured by the projective module `V_α`, with the zero class, is not admissible:
the triple is not compatible. -/
theorem not_isAdmissible_roundGraph_zero_class (r : ℕ) [NeZero r] (α : ℂ) (hα : ∀ n : ℤ, α ≠ n)
    (d : Bool) :
    Projective (typicalModule r α) ∧
      ¬ IsAdmissible r (roundGraph (typicalModule r α) d)
        (roundClass (typicalModule r α) d _ 0) := by
  refine ⟨WeightModuleB.projective_typicalModule (Or.inl hα), fun h => ?_⟩
  obtain ⟨h1, -⟩ := (isAdmissible_roundGraph_typicalModule_iff r α d _).1 h
  rw [smul_zero] at h1
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h1.symm)
  refine hα (2 * k - r + 1) ?_
  rw [zsmul_eq_mul] at hk
  push_cast
  linear_combination -hk

/-! ### The empty graph -/

section Void

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Property. The empty graph is compatible with every class. -/
theorem isCompatible_void (r : ℕ) [NeZero r] (o : Manifold.Orientation I M)
    (w : singularCohomologyB ℤ ↥((InManifold.void o : InManifold (WeightModuleB r) o).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    IsCompatible r (InManifold.void o) w :=
  fun e X _ μ hμ => absurd hμ (InManifold.not_isMeridian_of_strands_eq_empty rfl e μ)

/-- Value, the empty graph. A connected manifold `M` with its empty graph and a class `w` of
`H¹(M; ℂ/2ℤ)`, read in the complement of the empty graph, is an admissible triple exactly when
`w` is not integral: it takes a value outside `ℤ/2ℤ` on a loop of `M`. -/
theorem isAdmissible_void_iff [ConnectedSpace M] (r : ℕ) [NeZero r]
    (o : Manifold.Orientation I M)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    IsAdmissible r (InManifold.void o)
        (singularCohomologyB.map ℤ _ 1 (InManifold.voidComplVal (WeightModuleB r) o) w) ↔
      ∃ (x : M) (γ : Path x x), ∀ n : ℤ,
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠
          ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  rw [isAdmissible_iff_of_connected]
  constructor
  · rintro ⟨-, ⟨y, γ, hγ⟩ | ⟨z, hz, -⟩⟩
    · refine ⟨InManifold.voidComplVal (WeightModuleB r) o y,
        γ.map (InManifold.voidComplVal (WeightModuleB r) o).continuous, fun n => ?_⟩
      rw [← singularCohomologyB.evalLoop_map]
      exact hγ n
    · exact absurd hz (notMem_empty z)
  · rintro ⟨x, γ, hγ⟩
    refine ⟨isCompatible_void r o _, Or.inl ⟨InManifold.voidComplMk (WeightModuleB r) o x,
      γ.map (InManifold.voidComplMk (WeightModuleB r) o).continuous, fun n => ?_⟩⟩
    rw [InManifold.evalLoop_voidComplMk]
    exact hγ n

/-- Non-example. A manifold with a point, with its empty graph and the zero class, is a
compatible triple that is not admissible: the class is integral and there is no edge. -/
theorem not_isAdmissible_void_zero [Nonempty M] (r : ℕ) [NeZero r]
    (o : Manifold.Orientation I M) :
    IsCompatible r (InManifold.void o) 0 ∧ ¬ IsAdmissible r (InManifold.void o) 0 :=
  ⟨isCompatible_void r o 0,
    not_isAdmissible_of_integral r _ _ (fun y γ => ⟨0, by simp⟩)
      fun z hz => absurd hz (notMem_empty z)⟩

/-- Example, clause (a). The manifold `S¹ × S²` with its empty graph and a class `w` that takes
a value outside `ℤ/2ℤ` on the loop around the circle factor is an admissible triple: the class
is not integral, and there is no edge. -/
theorem isAdmissible_void_circle_prod_sphere (r : ℕ) [NeZero r]
    (w : singularCohomologyB ℤ (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (h : ∀ n : ℤ, singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (circleFactorLoop p) w ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    IsAdmissible r
      (InManifold.void (Surface.circleOrientation.prod (Manifold.sphereOrientation 2)))
      (singularCohomologyB.map ℤ _ 1 (InManifold.voidComplVal (WeightModuleB r) _) w) := by
  have : ConnectedSpace (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    { toNonempty := ⟨(1, p)⟩ }
  exact (isAdmissible_void_iff r _ w).2 ⟨_, circleFactorLoop p, h⟩

/-- Example, clause (a), existence. For every `c` of `ℂ/2ℤ` outside `ℤ/2ℤ` the manifold
`S¹ × S²` carries a class with the value `c` on the loops around the circle factor, and with it
and the empty graph it is an admissible triple. -/
theorem exists_isAdmissible_void_circle_prod_sphere (r : ℕ) [NeZero r]
    (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hc : ∀ n : ℤ, c ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ∃ w : singularCohomologyB ℤ (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      (∀ p, singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (circleFactorLoop p) w = c) ∧
      IsAdmissible r
        (InManifold.void (Surface.circleOrientation.prod (Manifold.sphereOrientation 2)))
        (singularCohomologyB.map ℤ _ 1 (InManifold.voidComplVal (WeightModuleB r) _) w) := by
  obtain ⟨w, hw⟩ := exists_evalLoop_circleFactorLoop
    (Y := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) c
  refine ⟨w, hw, isAdmissible_void_circle_prod_sphere r w
    ⟨EuclideanSpace.single 0 1, by simp⟩ fun n => ?_⟩
  rw [hw]
  exact hc n

/-- Non-example. The 3-sphere with its empty graph is not admissible, whatever the class: its
first cohomology vanishes. -/
theorem not_isAdmissible_void_sphere (r : ℕ) [NeZero r]
    (w : singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    ¬ IsAdmissible r (InManifold.void (Manifold.sphereOrientation 3))
      (singularCohomologyB.map ℤ _ 1 (InManifold.voidComplVal (WeightModuleB r) _) w) := by
  have := subsingleton_singularCohomology_one_sphere ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (n := 3) (by norm_num)
  obtain rfl : w = 0 := Subsingleton.elim _ _
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  rw [map_zero]
  exact (not_isAdmissible_void_zero r _).2

end Void

/-! ### Several components -/

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']

/-- Non-example, several components. The disjoint union of two manifolds with its empty graph
is not admissible when the class is integral on the second manifold, taking values in `ℤ/2ℤ`
on its loops, whatever the class is on the first: every component is asked. -/
theorem not_isAdmissible_void_sum_of_integral_inr [Nonempty M'] (r : ℕ) [NeZero r]
    (o : Manifold.Orientation I M) (o' : Manifold.Orientation I M')
    (w : singularCohomologyB ℤ (M ⊕ M') (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (h : ∀ (b : M') (γ : Path b b), ∃ n : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (γ.map continuous_inr) w = ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ¬ IsAdmissible r (InManifold.void (o.sum o'))
      (singularCohomologyB.map ℤ _ 1 (InManifold.voidComplVal (WeightModuleB r) _) w) := by
  rintro ⟨-, hadm⟩
  obtain ⟨b⟩ := ‹Nonempty M'›
  obtain ⟨y, γ, hy, hγ⟩ | ⟨z, hz, -⟩ := hadm (Sum.inr b)
  · have hy' : (y : M ⊕ M') ∈ range Sum.inr := Sum.connectedComponent_inr_subset b hy
    let g : C(M ⊕ M', M') := ⟨Sum.elim (fun _ => b) id, continuous_const.sumElim continuous_id⟩
    obtain ⟨n, hn⟩ := h (g y)
      ((γ.map (InManifold.voidComplVal (WeightModuleB r) (o.sum o')).continuous).map g.continuous)
    refine hγ n ?_
    rw [singularCohomologyB.evalLoop_map, ← hn]
    refine singularCohomologyB.evalLoop_congr _ _ (fun s => ?_) w
    obtain ⟨b', hb'⟩ := Sum.range_subset_range_inr_of_path
      (γ.map (InManifold.voidComplVal (WeightModuleB r) (o.sum o')).continuous) hy'
      (mem_range_self s)
    change ((γ s : ↥((InManifold.void (o.sum o') :
      InManifold (WeightModuleB r) (o.sum o')).support)ᶜ) : M ⊕ M') = Sum.inr (g (γ s : M ⊕ M'))
    have hb'' : Sum.inr b' = ((γ s : ↥((InManifold.void (o.sum o') :
      InManifold (WeightModuleB r) (o.sum o')).support)ᶜ) : M ⊕ M') := hb'
    rw [← hb'']
    rfl
  · exact absurd hz (notMem_empty z)

/-- Example, several components. The disjoint union of two connected manifolds with its empty
graph is admissible when the class takes a value outside `ℤ/2ℤ` on a loop of each of the two
manifolds. -/
theorem isAdmissible_void_sum [PreconnectedSpace M] [PreconnectedSpace M'] (r : ℕ) [NeZero r]
    (o : Manifold.Orientation I M) (o' : Manifold.Orientation I M')
    (w : singularCohomologyB ℤ (M ⊕ M') (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    {a : M} (γ : Path a a) {b : M'} (γ' : Path b b)
    (h : ∀ n : ℤ, singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (γ.map continuous_inl) w ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (h' : ∀ n : ℤ, singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (γ'.map continuous_inr) w ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    IsAdmissible r (InManifold.void (o.sum o'))
      (singularCohomologyB.map ℤ _ 1 (InManifold.voidComplVal (WeightModuleB r) _) w) := by
  refine ⟨isCompatible_void r _ _, fun x => Or.inl ?_⟩
  rcases x with x | x
  · refine ⟨InManifold.voidComplMk (WeightModuleB r) (o.sum o') (Sum.inl a),
      (γ.map continuous_inl).map (InManifold.voidComplMk (WeightModuleB r) (o.sum o')).continuous,
      Sum.inl_mem_connectedComponent_inl x a, fun n => ?_⟩
    rw [InManifold.evalLoop_voidComplMk]
    exact h n
  · refine ⟨InManifold.voidComplMk (WeightModuleB r) (o.sum o') (Sum.inr b),
      (γ'.map continuous_inr).map (InManifold.voidComplMk (WeightModuleB r) (o.sum o')).continuous,
      Sum.inr_mem_connectedComponent_inr x b, fun n => ?_⟩
    rw [InManifold.evalLoop_voidComplMk]
    exact h' n

end Sum

/-- Example, two components. For `c` and `c'` of `ℂ/2ℤ` outside `ℤ/2ℤ`, the disjoint union of
two copies of `S¹ × S²` carries a class with the value `c` on the loops around the circle factor
of the first copy and `c'` on those of the second, and with it and the empty graph it is an
admissible triple. -/
theorem exists_isAdmissible_void_sum_circle_prod_sphere (r : ℕ) [NeZero r]
    (c c' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hc : ∀ n : ℤ, c ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (hc' : ∀ n : ℤ, c' ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ∃ w : singularCohomologyB ℤ
        ((Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ⊕
          (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      (∀ p, singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        ((circleFactorLoop p).map continuous_inl) w = c) ∧
      (∀ p, singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        ((circleFactorLoop p).map continuous_inr) w = c') ∧
      IsAdmissible r
        (InManifold.void ((Surface.circleOrientation.prod (Manifold.sphereOrientation 2)).sum
          (Surface.circleOrientation.prod (Manifold.sphereOrientation 2))))
        (singularCohomologyB.map ℤ _ 1 (InManifold.voidComplVal (WeightModuleB r) _) w) := by
  obtain ⟨w, hw, hw'⟩ := exists_evalLoop_sum_circleFactorLoop
    (Y := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (Y' := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) c c'
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨w, hw, hw', isAdmissible_void_sum r _ _ w (circleFactorLoop p) (circleFactorLoop p)
    (fun n => ?_) fun n => ?_⟩
  · rw [hw]
    exact hc n
  · rw [hw']
    exact hc' n

/-- Non-example, two components. For every `c` of `ℂ/2ℤ`, the disjoint union of two copies of
`S¹ × S²` carries a class with the value `c` on the loops around the circle factor of the first
copy that vanishes on the loops of the second copy; with it and the empty graph it is a
compatible triple that is not admissible, even when `c` is not in `ℤ/2ℤ`: the second component
has an integral class and no edge. -/
theorem exists_not_isAdmissible_void_sum_circle_prod_sphere (r : ℕ) [NeZero r]
    (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ w : singularCohomologyB ℤ
        ((Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ⊕
          (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      (∀ p, singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        ((circleFactorLoop p).map continuous_inl) w = c) ∧
      (∀ (b : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (γ : Path b b),
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (γ.map continuous_inr) w = 0) ∧
      IsCompatible r
        (InManifold.void ((Surface.circleOrientation.prod (Manifold.sphereOrientation 2)).sum
          (Surface.circleOrientation.prod (Manifold.sphereOrientation 2))))
        (singularCohomologyB.map ℤ _ 1 (InManifold.voidComplVal (WeightModuleB r) _) w) ∧
      ¬ IsAdmissible r
        (InManifold.void ((Surface.circleOrientation.prod (Manifold.sphereOrientation 2)).sum
          (Surface.circleOrientation.prod (Manifold.sphereOrientation 2))))
        (singularCohomologyB.map ℤ _ 1 (InManifold.voidComplVal (WeightModuleB r) _) w) := by
  obtain ⟨w, hw, hw'⟩ := exists_evalLoop_sum_circleFactorLoop_zero
    (Y := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (Z := Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) c
  have : Nonempty (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨(1, ⟨EuclideanSpace.single 0 1, by simp⟩)⟩
  exact ⟨w, hw, hw', isCompatible_void r _ _,
    not_isAdmissible_void_sum_of_integral_inr r _ _ w fun b γ => ⟨0, by simp [hw' b γ]⟩⟩

end CGP.AdmissibleTripleSanity
