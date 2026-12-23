/-
Every plane diagram is the vertical projection of a link.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Analysis.TrigInterpolation
import Canon.Lemmas.Diagram.PlaneUnique
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.CurveCrossings

/-!
# The link of a plane diagram

Every plane diagram is the vertical projection of a parametrized link in `ℝ³`: the crossings are
finite in number, so there are smooth periodic height functions on the circles that take the value
`1` at the overcrossings and `0` at the undercrossings, and the curves of the diagram lifted by
these heights form a link.  Together with the uniqueness of such a link up to isotopy this shows
that a plane diagram is a diagram of exactly one isotopy class of links.

## Main results

* `Diagram.PlaneDiagram.exists_isProjectionOf_of_height`: a plane diagram lifted by height
  functions which are larger on the overcrossing at every crossing.
* `Diagram.PlaneDiagram.exists_isProjectionOf`: every plane diagram is the vertical projection of
  a link.
* `Diagram.PlaneDiagram.exists_isDiagramOf`: every plane diagram is a diagram of a link.
* `Diagram.PlaneDiagram.IsDiagramOf.isotopic`: two links with a common diagram are isotopic.
* `Diagram.PlaneDiagram.IsProjectionOf.isDiagramOf_iff_isotopic`: the links of which `D` is a
  diagram are the links isotopic to a given link that projects onto `D`.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The circles of a plane diagram carry finitely many parameter points `(i, s)`, `0 ≤ s < 2π`,
of crossings. -/
theorem finite_crossingParams (D : PlaneDiagram n) :
    {x : Fin n × ℝ | x.2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      ∃ j t, D x.1 x.2 = D j t ∧ ¬ SameParam x.1 j x.2 t}.Finite :=
  Manifold.finite_crossingParams_of_deriv (by positivity) (n := ∞) (by simp) D.toFun
    D.contDiff' D.periodic' D.deriv_ne_zero' D.transversal'

/-- Shifting the first parameter by a multiple of the period does not change whether two parameter
points are the same. -/
theorem sameParam_sub_zsmul_left {i j : Fin n} {s t : ℝ} (m : ℤ) :
    SameParam i j (s - m • (2 * Real.pi)) t ↔ SameParam i j s t := by
  constructor
  · rintro ⟨rfl, k, hk⟩
    refine ⟨rfl, k + m, ?_⟩
    rw [zsmul_eq_mul] at hk
    push_cast
    linarith
  · rintro ⟨rfl, k, hk⟩
    refine ⟨rfl, k - m, ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    linarith

/-- The choice of overcrossings is invariant under shifts of the parameter by multiples of the
period. -/
theorem isOver_sub_zsmul (D : PlaneDiagram n) (i : Fin n) (s : ℝ) (m : ℤ) :
    D.IsOver i (s - m • (2 * Real.pi)) ↔ D.IsOver i s := by
  have hper : Function.Periodic (D.IsOver i) (2 * Real.pi) := fun t => propext (D.isOver_periodic i t)
  rw [hper.sub_zsmul_eq]

/-- **Height functions of a plane diagram.**  There are smooth `2π`-periodic functions on the
circles of a plane diagram which are equal to `1` at every overcrossing and to `0` at every
undercrossing. -/
theorem exists_height (D : PlaneDiagram n) :
    ∃ h : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (h i)) ∧
      (∀ i, Function.Periodic (h i) (2 * Real.pi)) ∧
      ∀ i s, (∃ j t, D i s = D j t ∧ ¬ SameParam i j s t) →
        (D.IsOver i s → h i s = 1) ∧ (¬ D.IsOver i s → h i s = 0) := by
  classical
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfin : ∀ i : Fin n, {s : ℝ | s ∈ Set.Ico 0 (2 * Real.pi) ∧
      ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t}.Finite := fun i =>
    D.finite_crossingParams.preimage (f := fun s : ℝ => (i, s))
      (fun s _ s' _ hss => (Prod.mk.inj hss).2)
  have key : ∀ i : Fin n, ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Function.Periodic h (2 * Real.pi) ∧
      ∀ p ∈ (hfin i).toFinset, h p = if D.IsOver i p then 1 else 0 := fun i =>
    Real.exists_contDiff_periodic_interpolation _
      (fun p hp q hq hpq => Real.sin_half_sub_ne_zero (((hfin i).mem_toFinset).1 hp).1
        (((hfin i).mem_toFinset).1 hq).1 hpq) _
  choose h h1 h2 h3 using key
  refine ⟨h, h1, h2, ?_⟩
  rintro i s ⟨j, t, hst, hne⟩
  have hmem := sub_toIcoDiv_zsmul_mem_Ico hp 0 s
  rw [zero_add] at hmem
  have hval : h i (s - toIcoDiv hp 0 s • (2 * Real.pi)) =
      if D.IsOver i (s - toIcoDiv hp 0 s • (2 * Real.pi)) then 1 else 0 := by
    refine h3 i _ ((hfin i).mem_toFinset.2 ⟨hmem, j, t, ?_, ?_⟩)
    · rw [(D.periodic i).sub_zsmul_eq]
      exact hst
    · rwa [sameParam_sub_zsmul_left]
  rw [(h2 i).sub_zsmul_eq] at hval
  simp only [D.isOver_sub_zsmul] at hval
  constructor
  · intro ho
    rw [hval, if_pos ho]
  · intro ho
    rw [hval, if_neg ho]

/-- **Lifting a plane diagram by height functions.**  Smooth `2π`-periodic functions `h i` on the
circles of a plane diagram which at every crossing are larger on the overcrossing than on the
other branch are the heights of a link of which the diagram is the vertical projection. -/
theorem exists_isProjectionOf_of_height (D : PlaneDiagram n) (h : Fin n → ℝ → ℝ)
    (h1 : ∀ i, ContDiff ℝ ∞ (h i)) (h2 : ∀ i, Function.Periodic (h i) (2 * Real.pi))
    (h3 : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t → (D.IsOver i s ↔ h j t < h i s)) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      D.IsProjectionOf L ∧ ∀ i t, L i t 2 = h i t := by
  -- the lifted curves
  have hx : ∀ i, ContDiff ℝ ∞ fun t => D i t 0 := fun i => contDiff_euclidean.1 (D.contDiff i) 0
  have hy : ∀ i, ContDiff ℝ ∞ fun t => D i t 1 := fun i => contDiff_euclidean.1 (D.contDiff i) 1
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun t => (!₂[D i t 0, D i t 1, h i t] : EuclideanSpace ℝ (Fin 3)) := by
    intro i
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · simpa using hx i
    · simpa using hy i
    · simpa using h1 i
  have hproj : ∀ i t, vertProj (!₂[D i t 0, D i t 1, h i t] : EuclideanSpace ℝ (Fin 3)) = D i t := by
    intro i t
    ext k
    fin_cases k <;> simp [vertProj]
  have hheight : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t → h i s ≠ h j t := by
    intro i j s t hst hne
    have hne' : ¬ SameParam j i t s := by
      rintro ⟨rfl, k, hk⟩
      exact hne ⟨rfl, -k, by push_cast; linarith⟩
    by_cases ho : D.IsOver i s
    · exact ((h3 i j s t hst hne).1 ho).ne'
    · have ho' : D.IsOver j t := by
        by_contra hc
        exact ho ((D.isOver_xor hst hne).2 hc)
      exact ((h3 j i t s hst.symm hne').1 ho').ne
  refine ⟨Knot.Link.ofContDiff (fun i t => !₂[D i t 0, D i t 1, h i t]) hsmooth ?_ ?_ ?_,
    ⟨?_, ?_⟩, ?_⟩
  · intro i t
    show (!₂[D i (t + 2 * Real.pi) 0, D i (t + 2 * Real.pi) 1, h i (t + 2 * Real.pi)] :
      EuclideanSpace ℝ (Fin 3)) = !₂[D i t 0, D i t 1, h i t]
    rw [D.periodic i t, h2 i t]
  · intro i t h0
    apply D.deriv_ne_zero i t
    have hd : DifferentiableAt ℝ
        (fun t => (!₂[D i t 0, D i t 1, h i t] : EuclideanSpace ℝ (Fin 3))) t :=
      (hsmooth i).differentiable (by simp) t
    have hD : DifferentiableAt ℝ (D i) t := (D.contDiff i).differentiable (by simp) t
    have e0 := deriv_euclidean_apply hd 0
    have e1 := deriv_euclidean_apply hd 1
    rw [h0] at e0 e1
    ext k
    fin_cases k
    · rw [deriv_euclidean_apply hD]
      simpa using e0.symm
    · rw [deriv_euclidean_apply hD]
      simpa using e1.symm
  · intro i j s t heq
    have hst : D i s = D j t := by
      rw [← hproj i s, ← hproj j t, heq]
    by_contra hne
    apply hheight i j s t hst hne
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
    simpa using e2
  · intro i t
    exact (hproj i t).symm
  · intro i j s t hst hne
    show D.IsOver i s ↔ (!₂[D j t 0, D j t 1, h j t] : EuclideanSpace ℝ (Fin 3)) 2 <
      (!₂[D i s 0, D i s 1, h i s] : EuclideanSpace ℝ (Fin 3)) 2
    have e1 : (!₂[D j t 0, D j t 1, h j t] : EuclideanSpace ℝ (Fin 3)) 2 = h j t := by simp
    have e2 : (!₂[D i s 0, D i s 1, h i s] : EuclideanSpace ℝ (Fin 3)) 2 = h i s := by simp
    rw [e1, e2]
    exact h3 i j s t hst hne
  · intro i t
    show (!₂[D i t 0, D i t 1, h i t] : EuclideanSpace ℝ (Fin 3)) 2 = h i t
    simp

/-- **Every plane diagram is the vertical projection of a link.** -/
theorem exists_isProjectionOf (D : PlaneDiagram n) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      D.IsProjectionOf L := by
  obtain ⟨h, h1, h2, h3⟩ := D.exists_height
  obtain ⟨L, hL, -⟩ := D.exists_isProjectionOf_of_height h h1 h2 (by
    intro i j s t hst hne
    have hne' : ¬ SameParam j i t s := by
      rintro ⟨rfl, k, hk⟩
      exact hne ⟨rfl, -k, by push_cast; linarith⟩
    by_cases ho : D.IsOver i s
    · have ho' : ¬ D.IsOver j t := (D.isOver_xor hst hne).1 ho
      rw [(h3 i s ⟨j, t, hst, hne⟩).1 ho, (h3 j t ⟨i, s, hst.symm, hne'⟩).2 ho']
      simp [ho]
    · have ho' : D.IsOver j t := by
        by_contra hc
        exact ho ((D.isOver_xor hst hne).2 hc)
      rw [(h3 i s ⟨j, t, hst, hne⟩).2 ho, (h3 j t ⟨i, s, hst.symm, hne'⟩).1 ho']
      simp [ho])
  exact ⟨L, hL⟩

/-- A plane diagram is a diagram of every link of which it is the vertical projection. -/
theorem IsProjectionOf.isDiagramOf {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) : D.IsDiagramOf L :=
  ⟨L, Knot.Link.IsotopicB.refl L, h⟩

/-- **Every plane diagram is a diagram of a link.** -/
theorem exists_isDiagramOf (D : PlaneDiagram n) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      D.IsDiagramOf L := by
  obtain ⟨L, hL⟩ := D.exists_isProjectionOf
  exact ⟨L, hL.isDiagramOf⟩

/-- A diagram of a link is a diagram of every link isotopic to it. -/
theorem IsDiagramOf.of_isotopic {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf L) (hL : L.IsotopicB L') : D.IsDiagramOf L' := by
  obtain ⟨L₁, h1, h2⟩ := h
  exact ⟨L₁, hL.symm.trans h1, h2⟩

/-- **The link of a plane diagram is unique up to isotopy.**  Two links with a common plane
diagram are isotopic. -/
theorem IsDiagramOf.isotopic {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf L) (h' : D.IsDiagramOf L') : L.IsotopicB L' := by
  obtain ⟨L₁, h1, h2⟩ := h
  obtain ⟨L₂, h3, h4⟩ := h'
  exact (h1.trans (h2.isotopic h4)).trans h3.symm

/-- If the plane diagram `D` is the vertical projection of the link `L₀`, then the links of which
`D` is a diagram are exactly the links isotopic to `L₀`. -/
theorem IsProjectionOf.isDiagramOf_iff_isotopic {D : PlaneDiagram n}
    {L₀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h₀ : D.IsProjectionOf L₀) : D.IsDiagramOf L ↔ L.IsotopicB L₀ :=
  ⟨fun h => h.isotopic h₀.isDiagramOf, fun h => ⟨L₀, h, h₀⟩⟩

end PlaneDiagram

end Diagram
