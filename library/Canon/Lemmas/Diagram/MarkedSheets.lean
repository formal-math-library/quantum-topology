/-
Marked diagrams and the connected components of the surface.
-/
import Canon.Diagram.MarkedMoves
import Canon.Lemmas.Diagram.MarkedCurves
import Canon.Lemmas.Diagram.MoveCrossings
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Topology.Connected.Clopen

/-!
# Marked diagrams and the connected components of the surface

An isotopy of a surface moves every point inside its connected component, and a move changes a
diagram only inside a disc.  So a sequence of isotopies and moves keeps every component of a
marked diagram in its connected component of the surface, the component being followed along the
correspondence of components induced by the sequence.  On a surface that is not connected this
gives diagrams that are not related, and correspondences of components that no sequence induces.

## Main results

* `Diagram.MarkedDiagram.connectedComponent_apply_eq`: a component of a marked diagram lies in one
  connected component of the surface.
* `Diagram.MarkedDiagram.IsotopicVia.connectedComponent_apply_eq`,
  `Diagram.MarkedDiagram.IsMove1.connectedComponent_apply_eq`,
  `Diagram.MarkedDiagram.IsMove2.connectedComponent_apply_eq`,
  `Diagram.MarkedDiagram.IsMove3.connectedComponent_apply_eq`,
  `Diagram.MarkedDiagram.MoveEquivalentVia.connectedComponent_apply_eq`: corresponding components
  of related diagrams lie in the same connected component of the surface.
* `Diagram.MarkedDiagram.sheetCircles σ`: two round circles on the disjoint union of two planes,
  the `i`-th in the first or in the second plane according to `σ i`.
* `Diagram.MarkedDiagram.MoveEquivalentVia.sheet_eq`: a sequence of isotopies and moves between
  two such diagrams keeps each circle in its plane.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Diagram

namespace MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n n' : ℕ}

/-! ### Components of a diagram and connected components of the surface -/

/-- All points of one component of a marked diagram lie in one connected component of the
surface. -/
theorem connectedComponent_apply_eq (D : MarkedDiagram J F n) (i : Fin n) (s t : ℝ) :
    connectedComponent (D i s) = connectedComponent (D i t) :=
  connectedComponent_eq
    ((isPreconnected_range (D.contMDiff i).continuous).subset_connectedComponent ⟨s, rfl⟩
      ⟨t, rfl⟩)

/-- The closed disc of a disc chart is connected. -/
theorem IsDiscChart.isPreconnected_disc
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsDiscChart J e) :
    IsPreconnected (disc e) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected.image _
    (e.continuousOn_symm.mono he.2.2)

/-- Two points of the closed disc of a disc chart lie in one connected component of the
surface. -/
theorem IsDiscChart.connectedComponent_eq
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsDiscChart J e) {x y : F}
    (hx : x ∈ disc e) (hy : y ∈ disc e) : connectedComponent x = connectedComponent y :=
  _root_.connectedComponent_eq (he.isPreconnected_disc.subset_connectedComponent hx hy)

/-- An isotopy of the surface keeps every component of a marked diagram in its connected
component of the surface: the points of the `e i`-th component of the second diagram lie in the
connected component of the points of the `i`-th component of the first. -/
theorem IsotopicVia.connectedComponent_apply_eq {D : MarkedDiagram J F n}
    {D' : MarkedDiagram J F n'} {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D') (i : Fin n)
    (s t : ℝ) : connectedComponent (D' (e i) t) = connectedComponent (D i s) := by
  obtain ⟨ε, φ, -, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, -⟩ := h
  -- the isotopy moves every point inside its connected component
  have hpath : ∀ x : F, connectedComponent (ψ 1 x) = connectedComponent x := by
    intro x
    have hc : Continuous fun u : ℝ => ψ u x :=
      hψ.continuous.comp (continuous_id.prodMk continuous_const)
    have h01 : connectedComponent (ψ 0 x) = connectedComponent (ψ 1 x) :=
      _root_.connectedComponent_eq
        ((isPreconnected_range hc).subset_connectedComponent ⟨0, rfl⟩ ⟨1, rfl⟩)
    have h0 : ψ 0 x = x := by rw [hψ0]; rfl
    rw [← h01, h0]
  have h1 : ψ 1 (D i (φ i 0)) = D' (e i) (PlaneDiagram.flipParam (ε i) 0) :=
    congrFun hψ1 (i, 0)
  calc connectedComponent (D' (e i) t)
      = connectedComponent (D' (e i) (PlaneDiagram.flipParam (ε i) 0)) :=
        D'.connectedComponent_apply_eq _ _ _
    _ = connectedComponent (ψ 1 (D i (φ i 0))) := by rw [h1]
    _ = connectedComponent (D i (φ i 0)) := hpath _
    _ = connectedComponent (D i s) := D.connectedComponent_apply_eq _ _ _

/-- Adding a kink inside a disc keeps every point of the diagram in its connected component of
the surface. -/
theorem AddsKink.connectedComponent_apply_eq {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t : ℝ}
    (h : AddsKink D D' e i a b s t) (j : Fin n) (u : ℝ) :
    connectedComponent (D' j u) = connectedComponent (D j u) := by
  obtain ⟨he, hoff, hD, hD', -, -⟩ := h
  by_cases hin : PlaneDiagram.InArc i a b j u
  · exact he.connectedComponent_eq ((hD' j u).2 hin.onArc) ((hD j u).2 hin.onArc)
  · rw [(hoff j u hin).1]

/-- A move `R̄₁` keeps every point of the diagram in its connected component of the surface. -/
theorem IsMove1.connectedComponent_apply_eq {D D' : MarkedDiagram J F n} (h : D.IsMove1 D')
    (j : Fin n) (u : ℝ) : connectedComponent (D' j u) = connectedComponent (D j u) := by
  rcases h with ⟨e, i, a, b, s, t, h⟩ | ⟨e, i, a, b, s, t, h⟩
  · exact h.connectedComponent_apply_eq j u
  · exact (h.connectedComponent_apply_eq j u).symm

/-- Pushing one strand over another inside a disc keeps every point of the diagram in its
connected component of the surface. -/
theorem AddsBigon.connectedComponent_apply_eq {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j : Fin n} {a b a' b' : ℝ}
    {p q : ℝ × ℝ} (h : AddsBigon D D' e i j a b a' b' p q) (k : Fin n) (u : ℝ) :
    connectedComponent (D' k u) = connectedComponent (D k u) := by
  obtain ⟨he, hoff, hD, hD', -⟩ := h
  by_cases hin : PlaneDiagram.InArc i a b k u ∨ PlaneDiagram.InArc j a' b' k u
  · have hon : PlaneDiagram.OnArc i a b k u ∨ PlaneDiagram.OnArc j a' b' k u :=
      hin.imp PlaneDiagram.InArc.onArc PlaneDiagram.InArc.onArc
    exact he.connectedComponent_eq ((hD' k u).2 hon) ((hD k u).2 hon)
  · rw [(hoff k u (fun h1 => hin (Or.inl h1)) fun h2 => hin (Or.inr h2)).1]

/-- A move `R̄₂` keeps every point of the diagram in its connected component of the surface. -/
theorem IsMove2.connectedComponent_apply_eq {D D' : MarkedDiagram J F n} (h : D.IsMove2 D')
    (k : Fin n) (u : ℝ) : connectedComponent (D' k u) = connectedComponent (D k u) := by
  rcases h with ⟨e, i, j, a, b, a', b', p, q, h⟩ | ⟨e, i, j, a, b, a', b', p, q, h⟩
  · exact h.connectedComponent_apply_eq k u
  · exact (h.connectedComponent_apply_eq k u).symm

/-- A move `R̄₃` keeps every point of the diagram in its connected component of the surface. -/
theorem IsMove3.connectedComponent_apply_eq {D D' : MarkedDiagram J F n} (h : D.IsMove3 D')
    (l : Fin n) (u : ℝ) : connectedComponent (D' l u) = connectedComponent (D l u) := by
  obtain ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', he, hoff, hT, hT', -⟩ := h
  by_cases hin : PlaneDiagram.InArc i a b l u ∨ PlaneDiagram.InArc j a' b' l u ∨
      PlaneDiagram.InArc k a'' b'' l u
  · have hon : PlaneDiagram.OnArc i a b l u ∨ PlaneDiagram.OnArc j a' b' l u ∨
        PlaneDiagram.OnArc k a'' b'' l u :=
      hin.imp PlaneDiagram.InArc.onArc (Or.imp PlaneDiagram.InArc.onArc PlaneDiagram.InArc.onArc)
    exact he.connectedComponent_eq ((hT'.1 l u).2 hon) ((hT.1 l u).2 hon)
  · rw [(hoff l u (fun h1 => hin (Or.inl h1)) (fun h2 => hin (Or.inr (Or.inl h2)))
      fun h3 => hin (Or.inr (Or.inr h3))).1]

/-- **Sequences of isotopies and moves keep the components of a diagram in their connected
components of the surface.**  If a sequence of isotopies and moves transforms `D` into `D'` and
induces the correspondence `e` of components, then the points of the `e i`-th component of `D'`
lie in the connected component of the surface that contains the `i`-th component of `D`. -/
theorem MoveEquivalentVia.connectedComponent_apply_eq {D : MarkedDiagram J F n}
    {D' : MarkedDiagram J F n'} {e : Fin n ≃ Fin n'} (h : D.MoveEquivalentVia e D') (i : Fin n)
    (s t : ℝ) : connectedComponent (D' (e i) t) = connectedComponent (D i s) := by
  induction h with
  | refl => exact D.connectedComponent_apply_eq i t s
  | isotopy _ hiso ih => exact (hiso.connectedComponent_apply_eq _ t t).trans ih
  | move1 _ hm ih => exact (hm.connectedComponent_apply_eq _ t).trans ih
  | move2 _ hm ih => exact (hm.connectedComponent_apply_eq _ t).trans ih
  | move3 _ hm ih => exact (hm.connectedComponent_apply_eq _ t).trans ih

/-! ### Two circles on two planes -/

/-- The inclusion of the plane as the first (`false`) or the second (`true`) sheet of the
disjoint union of two planes. -/
def sheetIncl (b : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) :=
  bif b then Sum.inr x else Sum.inl x

/-- The inclusion of a sheet is smooth. -/
theorem contMDiff_sheetIncl (b : Bool) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (sheetIncl b) := by
  cases b
  · exact ContMDiff.inl
  · exact ContMDiff.inr

/-- Points of the two sheets are equal exactly if they lie in the same sheet and are equal
there. -/
theorem sheetIncl_eq_iff {b b' : Bool} {x y : EuclideanSpace ℝ (Fin 2)} :
    sheetIncl b x = sheetIncl b' y ↔ b = b' ∧ x = y := by
  cases b <;> cases b' <;> simp [sheetIncl]

/-- Points of different sheets lie in different connected components of the disjoint union. -/
theorem connectedComponent_sheetIncl_eq_iff {b b' : Bool} {x y : EuclideanSpace ℝ (Fin 2)} :
    connectedComponent (sheetIncl b x) = connectedComponent (sheetIncl b' y) ↔ b = b' := by
  constructor
  · intro h
    have hl : ∀ x y : EuclideanSpace ℝ (Fin 2),
        connectedComponent (Sum.inl x : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2)) ≠
          connectedComponent (Sum.inr y) := by
      intro x y hxy
      have hsub := (isClopen_range_inl (X := EuclideanSpace ℝ (Fin 2))
        (Y := EuclideanSpace ℝ (Fin 2))).connectedComponent_subset (Set.mem_range_self x)
      rw [hxy] at hsub
      obtain ⟨z, hz⟩ := hsub mem_connectedComponent
      exact Sum.inl_ne_inr hz
    cases b <;> cases b'
    · rfl
    · exact absurd h (hl x y)
    · exact absurd h.symm (hl y x)
    · rfl
  · rintro rfl
    have hc : Continuous (sheetIncl b) := (contMDiff_sheetIncl b).continuous
    exact _root_.connectedComponent_eq
      ((isPreconnected_range hc).subset_connectedComponent ⟨x, rfl⟩ ⟨y, rfl⟩)

/-- The `i`-th curve of `sheetCircles σ`: the round unit circle with centre `(3 i, 0)`, in the
sheet `σ i`. -/
def sheetCurve (σ : Fin 2 → Bool) (i : Fin 2) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) :=
  sheetIncl (σ i) (circleCurve t + !₂[3 * ((i : ℕ) : ℝ), 0])

/-- The curves of `sheetCircles σ` are smooth. -/
theorem contMDiff_sheetCurve (σ : Fin 2 → Bool) (i : Fin 2) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (sheetCurve σ i) :=
  (contMDiff_sheetIncl (σ i)).comp (contDiff_circleCurve.add contDiff_const).contMDiff

/-- Two parameter points of the curves of `sheetCircles σ` with the same image are the same point
of the circles: the two circles are disjoint and have no double point. -/
theorem sameParam_of_sheetCurve_eq {σ : Fin 2 → Bool} {i j : Fin 2} {s t : ℝ}
    (h : sheetCurve σ i s = sheetCurve σ j t) : SameParam i j s t := by
  have h' := (sheetIncl_eq_iff.1 h).2
  have h0 : Real.cos s + 3 * ((i : ℕ) : ℝ) = Real.cos t + 3 * ((j : ℕ) : ℝ) := by
    simpa [circleCurve] using congrFun (congrArg WithLp.ofLp h') 0
  have hij : i = j := by
    have hs := Real.neg_one_le_cos s
    have hs' := Real.cos_le_one s
    have ht := Real.neg_one_le_cos t
    have ht' := Real.cos_le_one t
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num at h0; linarith)
  subst hij
  exact ⟨rfl, circleCurve_injective (add_right_cancel h')⟩

/-- The velocity of the curves of `sheetCircles σ` vanishes nowhere. -/
theorem mfderiv_sheetCurve_ne_zero (σ : Fin 2 → Bool) (i : Fin 2) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (sheetCurve σ i) t ≠ 0 := by
  intro h0
  -- the two sheets are folded onto one plane
  have hg : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (Sum.elim id id : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2)) := contMDiff_id.sumElim contMDiff_id
  have hcomp : (Sum.elim id id : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)) ∘ sheetCurve σ i =
      fun t => circleCurve t + !₂[3 * ((i : ℕ) : ℝ), 0] := by
    funext u
    simp only [Function.comp_apply, sheetCurve, sheetIncl]
    cases σ i <;> rfl
  have h1 := mfderiv_comp t ((hg.mdifferentiable (by simp)) (sheetCurve σ i t))
    (((contMDiff_sheetCurve σ i).mdifferentiable (by simp)) t)
  rw [hcomp, h0, ContinuousLinearMap.comp_zero] at h1
  refine mfderiv_curve_ne_zero (c := fun t => circleCurve t + !₂[3 * ((i : ℕ) : ℝ), 0]) ?_ h1
  rw [deriv_add_const]
  exact deriv_circleCurve_ne_zero t

/-- Two round circles on the disjoint union of two planes, as a marked diagram without vertices:
the `i`-th component is the unit circle with centre `(3 i, 0)` in the first plane if `σ i` is
false and in the second plane if `σ i` is true. -/
def sheetCircles (σ : Fin 2 → Bool) :
    MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2)) 2 where
  toFun := sheetCurve σ
  finrank_eq_two' := by simp
  contMDiff' := contMDiff_sheetCurve σ
  periodic' i t := by
    simp only [sheetCurve, periodic_circleCurve t]
  interior' _ _ := BoundarylessManifold.isInteriorPoint
  mfderiv_ne_zero' := mfderiv_sheetCurve_ne_zero σ
  transversal' _ _ _ _ h hne := absurd (sameParam_of_sheetCurve_eq h) hne
  no_triple' _ _ _ _ _ _ h _ := Or.inl (sameParam_of_sheetCurve_eq h)
  IsAhead _ _ := False
  isAhead_periodic' _ _ := Iff.rfl
  isAhead_crossing' _ _ h := h.elim

/-- The components of `sheetCircles σ`. -/
theorem sheetCircles_apply (σ : Fin 2 → Bool) (i : Fin 2) (t : ℝ) :
    sheetCircles σ i t =
      sheetIncl (σ i) !₂[Real.cos t + 3 * ((i : ℕ) : ℝ), Real.sin t] := by
  change sheetIncl (σ i) (circleCurve t + !₂[3 * ((i : ℕ) : ℝ), 0]) = _
  congr 1
  ext k
  fin_cases k <;> simp [circleCurve]

/-- **A sequence of isotopies and moves keeps each circle in its plane.**  If `sheetCircles σ` is
transformed into `sheetCircles σ'` by isotopies and moves inducing the correspondence `e` of
components, then the `e i`-th circle of the second diagram lies in the same plane as the `i`-th
circle of the first. -/
theorem MoveEquivalentVia.sheet_eq {σ σ' : Fin 2 → Bool} {e : Fin 2 ≃ Fin 2}
    (h : (sheetCircles σ).MoveEquivalentVia e (sheetCircles σ')) (i : Fin 2) :
    σ' (e i) = σ i :=
  connectedComponent_sheetIncl_eq_iff.1 (h.connectedComponent_apply_eq i 0 0)

end MarkedDiagram

end Diagram
