/-
Tests for the modified quantum master equation of BF-like theories.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Witnesses.BulkPole
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Witnesses.ChainFace
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Witnesses.CornerFace
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Witnesses.EndpointFace
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Witnesses.LoopVertex
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Witnesses.SingleEdgeFace
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Witnesses.TwoVertexFace
import Canon.FieldTheory.BVBFV.BoundaryOperator.Sanity
import Canon.FieldTheory.BVBFV.Collapse.Sanity
import Canon.FieldTheory.BVBFV.FeynmanData.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.BFHiddenFaces
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.MasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Unimodular
import Canon.Lemmas.FieldTheory.BVBFV.IntervalGaugeFixing
import Canon.Manifold.Integral.Sanity
import Canon.QuantisationTheory.BVBFV.MasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GaugeGraphStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.TotalDifferential
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Regular
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationExample
import Canon.Lemmas.QuantisationTheory.BVBFV.ShortLoops.Remainder
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Failure
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.Failure
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.DisconnectedFace
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.FaceConvergence
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairFaces
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Tests for the master equation and its assumptions

Short loops contribute zero where no vertex has two fields, where no residual fields are left, where
the interaction is unimodular and where the kernel cancels on the diagonal, as for the classes of a
circle, and then the graphs with a short loop drop out; the vertex `A⁰ A¹ B₀` on the interval has
one that does not.  The faces of two vertices count every joining: one edge leaves a face without
the master equation, three edges leave one of two vertices and none of more, and under the master
equation only several edges matter; at points of the boundary they need not cancel.  Three vertices
in a chain leave a face graph by graph, also where the total of the word vanishes; the face of a
graph changes its sign when two odd external fields are exchanged.  For the interaction without
monomials there are no boundary faces; constants solve the master equation, and a functional
quadratic in a dual pair of residual coordinates does not; nor does one linear in a boundary field
to which the source `c A` collapses. The faces of the interaction `c A` on the half line converge to
boundary fields with the step propagator, and do not when it has a pole at the boundary, which one
bulk vertex need not see; on a part of the boundary that is one point those of `A A` converge to a
form that is not smooth, and on an open half line that of `x₁ dx₁ A` to one that is only continuous;
a gauge fixing gives smooth ones.  A functional mixing a dual pair of residual coordinates with a
boundary field solves the equation, as the Laplacian cancels `Ω₀`, and so does the state of BF
theory.  BF theory of a unimodular Lie algebra on the interval satisfies all the hypotheses of the
master equation.
-/

namespace BVBFV

noncomputable section

open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The interaction without monomials. -/
def noInteraction : Interaction n M Unit where
  Monomial := Empty
  arity t := t.elim
  field t := t.elim
  coeffDegree t := t.elim
  coeff t := t.elim
  degree_eq t := t.elim
  isSmooth t := t.elim
  closed t := t.elim

variable (G : GaugeData n M N) [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)

/-- Without monomials there are no boundary faces. -/
theorem boundaryFacesAreSmooth_noInteraction :
    BoundaryFacesAreSmooth (noInteraction (n := n) (M := M)) G oN := by
  intro inA k' τ
  exact (τ 0 : Empty).elim

/-- Without monomials there is no perturbation of the boundary operator. -/
theorem collapseTerm_noInteraction (k' : ℕ) (F : List (G.variables Unit).Point → StateRing)
    (l : List (G.variables Unit).Point) :
    collapseTerm (noInteraction (n := n) (M := M)) G oN k' F l = 0 :=
  Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun A _ =>
    Finset.sum_eq_zero fun τ _ => (τ 0 : Empty).elim

theorem perturbativeBoundaryOperator_noInteraction (F : List (G.variables Unit).Point → StateRing)
    (l : List (G.variables Unit).Point) :
    perturbativeBoundaryOperator (noInteraction (n := n) (M := M)) G oN F l = 0 := by
  ext K
  simp [perturbativeBoundaryOperator, collapseTerm_noInteraction]

/-- A constant solves the master equation. -/
theorem satisfiesModifiedQME_constant :
    SatisfiesModifiedQME (noInteraction (n := n) (M := M)) G oN
      (fun l => if l = [] then 1 else 0) := by
  have haux : ∀ (l pre : List (G.variables Unit).Point),
      boundaryDeRhamAux G (fun l => if l = [] then 1 else 0) pre l = 0 := by
    intro l
    induction l with
    | nil => exact fun pre => rfl
    | cons x l ih =>
        intro pre
        show _ * _ + boundaryDeRhamAux G _ (pre ++ [x]) l = 0
        rw [ih, add_zero]
        have : ((boundaryDifferential G x).map fun y =>
            (if pre ++ y :: l = [] then (1 : StateRing) else 0)).sum = 0 :=
          List.sum_eq_zero fun z hz => by
            obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
            simp
        rw [this, mul_zero]
  funext l
  simp [masterOperator, boundaryOperator, boundaryDeRhamOperator, haux, residualLaplacian,
    perturbativeBoundaryOperator_noInteraction]

open Classical in
/-- A functional that is one on a dual pair of residual coordinates and zero otherwise is not a
solution: the Laplacian leaves a constant. -/
theorem not_satisfiesModifiedQME_pair (r : G.Res) [Subsingleton G.Res] :
    ¬ SatisfiesModifiedQME (noInteraction (n := n) (M := M)) G oN
      (fun l => if l.map (fun x => x.1) = [Sum.inl (false, (), r), Sum.inl (true, (), r)]
        then 1 else 0) := by
  intro h
  have h0 := congrFun h []
  have hu : (Finset.univ : Finset G.Res) = {r} :=
    Finset.ext fun s => by simp [Subsingleton.elim s r]
  simp [masterOperator, boundaryOperator, boundaryDeRhamOperator, boundaryDeRhamAux,
    residualLaplacian, residualPoint, perturbativeBoundaryOperator_noInteraction, hu,
    constantCoefficient, hbarMonomial, koszulSign] at h0
  have h2 := congrArg (PowerSeries.coeff 0) (h0 rfl)
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C, map_zero] at h2
  exact (LaurentPolynomial.isUnit_T (R := ℂ) 2).ne_zero h2

open MeasureTheory CollapseSanity

/-! ### The boundary faces of `c A` on the half line -/

/-- The interaction `c A` on the half line. -/
@[reducible] def linearSource (c : ℝ) : Interaction 0 (EuclideanHalfSpace (0 + 1)) Unit where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 1
  field _ _ := Sum.inl ()
  coeffDegree _ := 0
  coeff _ := constantForm c
  degree_eq _ := by simp [fieldDegree]
  isSmooth _ := isSmoothForm_constantForm c
  closed _ := extDeriv_constantForm c

/-- The half line in the `B`-representation, with the step propagator. -/
@[reducible] def stepData :
    GaugeData 0 (EuclideanHalfSpace (0 + 1)) (EuclideanSpace ℝ (Fin 0)) where
  incl := fun _ => 0
  aPart := ∅
  Res := Empty
  deg r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  eta p := ContinuousAlternatingMap.constOfIsEmpty ℝ
    (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) (Fin 0)
    (if p.1.1 0 < p.2.1 0 then 2 else 1)

open BoundaryOperatorSanity in
open Classical in
/-- The boundary operator enters the equation: with the source `c A` on the half line a functional
linear in the `B`-field at the end is not a solution, as the collapse gives `-i ħ` in the first
order. -/
theorem not_satisfiesModifiedQME_source (c : ℝ) :
    ¬ SatisfiesModifiedQME (linearSource c) stepData (Manifold.Orientation.euclidean 0)
      (fun l => if l.map (fun x => x.1) = [Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0)]
        then 1 else 0) := by
  intro h
  have h' : SatisfiesModifiedQME (sourceInteraction c) (rayData ∅) (Manifold.Orientation.euclidean 0)
      (fun l => if l.map (fun x => x.1) = [Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0)]
        then 1 else 0) := h
  have h0 := congrArg (PowerSeries.coeff 1) (congrFun h' [])
  simp only [masterOperator, boundaryOperator, Pi.add_apply, map_add, Pi.zero_apply, map_zero,
    coeff_one_perturbative_source] at h0
  simp [residualLaplacian, boundaryDeRhamOperator, boundaryDeRhamAux, hbarMonomial, dotPointB] at h0
  exact (LaurentPolynomial.isUnit_T (R := ℂ) 1).ne_zero (h0 rfl)

/-- The half line with a propagator that has a pole where its first point reaches the boundary. -/
@[reducible] def poleData :
    GaugeData 0 (EuclideanHalfSpace (0 + 1)) (EuclideanSpace ℝ (Fin 0)) where
  incl := fun _ => 0
  aPart := Set.univ
  Res := Empty
  deg r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  eta p := ContinuousAlternatingMap.constOfIsEmpty ℝ
    (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) (Fin 0) (p.1.1 0)⁻¹

/-- The value of a form of degree zero, nothing in positive degree. -/
def scalarValue {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] : HomForm V → ℝ
  | ⟨0, a⟩ => a ![]
  | ⟨_ + 1, _⟩ => 0

/-- A product of factors that are of degree zero or vanish is a number. -/
theorem wedgeValue_eq_prod {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ}
    (w : Fin N → V) : ∀ l : List (HomForm V), (∀ f ∈ l, f.1 = 0 ∨ f.2 = 0) →
      wedgeValue l w = if N = 0 then (l.map scalarValue).prod else 0
  | [], _ => by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · rw [if_pos rfl, Subsingleton.elim w ![], wedgeValue_nil]; rfl
      · rw [if_neg hN.ne', wedgeValue,
          dif_neg (show ¬ (degreeSum ([] : List (HomForm V)) = N) from hN.ne)]
  | ⟨0, a⟩ :: l, h => by
      rw [wedgeValue_cons_zero, wedgeValue_eq_prod w l fun f hf => h f (List.mem_cons_of_mem _ hf)]
      split_ifs <;> simp [scalarValue]
  | ⟨p + 1, a⟩ :: l, h => by
      obtain rfl : a = 0 := (h _ List.mem_cons_self).resolve_left (Nat.succ_ne_zero p)
      have h0 : wedgeValue ((⟨p + 1, 0⟩ : HomForm V) :: l) w = 0 := by
        unfold wedgeValue
        split
        · exact (Manifold.WedgeAlgebra.wedgeAt_apply _ _ _).trans
            (by simp [Manifold.WedgeAlgebra.altSum])
        · rfl
      rw [h0]
      simp [scalarValue]

/-- A form on a point is smooth. -/
theorem isSmoothForm_dot {q : ℕ}
    (α : (y : Dot) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) : Manifold.IsSmoothForm (𝓡 0) α :=
  fun x₀ => (contDiffOn_const (c := Manifold.formInChartB (𝓡 0) x₀ α 0)).congr
    fun z _ => congrArg _ (Subsingleton.elim z 0)

/-- On the half line the form of a face is a field on its part. -/
theorem boundaryFaceForm_mem (c : ℝ) (G : GaugeData 0 Ray Dot) (inA : Bool) {k' : ℕ}
    (τ : Fin (k' + 1) → (linearSource c).Monomial) (S : List (G.variables Unit).Point)
    (P : HalfEdge (linearSource c) G τ S → Option (HalfEdge (linearSource c) G τ S))
    (oN : Manifold.Orientation (𝓡 0) Dot) :
    boundaryFaceForm (linearSource c) G S τ P oN inA ∈
      sideForms 0 Dot (bif inA then G.aPart else G.aPartᶜ)
        (boundaryFaceDegree (linearSource c) G S τ P) :=
  ⟨isSmoothForm_dot _, fun y hy => if_neg fun h => hy h.1⟩

set_option maxHeartbeats 800000 in
-- the forms of all faces are unfolded
/-- With the step propagator all faces of `c A` converge: an edge runs from a bulk point to the
boundary, where the step is one, so every factor is a number, and a fibre of positive dimension
gets nothing. -/
theorem boundaryFacesAreSmooth_rayData (c : ℝ) (A : Set (EuclideanSpace ℝ (Fin 0)))
    (oN : Manifold.Orientation (𝓡 0) (EuclideanSpace ℝ (Fin 0))) :
    BoundaryFacesAreSmooth (linearSource c) (rayData A) oN := by
  intro inA k' τ S P _ hP
  refine ⟨fun y q v => ?_, boundaryFaceForm_mem c _ inA τ S P oN⟩
  let val : ∀ f : Factor 0 (k' + 1) (boundaryCount (rayData A) S) S.length, ℝ :=
    fun f => scalarValue f.1
  let C : ℝ := if q + (k' * (0 + 1) + boundaryCount (rayData A) S * 0) = 0 then
    ((internalFactors (linearSource c) (rayData A) τ S P (fun _ => (0 : Ray))
      fun _ => y).map val).prod else 0
  have hI : ∀ t u, boundaryFaceIntegrand (linearSource c) (rayData A) S τ P y v t u = C := by
    intro t u
    unfold boundaryFaceIntegrand
    rw [wedgeValue_eq_prod, List.map_map]
    · refine if_congr Iff.rfl (congrArg List.prod ?_) rfl
      simp only [internalFactors, vertexFactors, List.map_append, List.map_map, List.map_filterMap]
      congr 1
      · congr 1
        refine List.map_map.trans (Eq.trans ?_ List.map_map.symm)
        refine List.map_congr_left fun b _ => ?_
        simp only [Function.comp_apply, val]
        rw [Subsingleton.elim ((collapsePoints (rayData A) y t (0, u)).2 b) y]
        generalize boundaryForm ((boundaryPositions (rayData A) S).get b) y = α
        obtain ⟨p, α⟩ := α
        cases p with
        | zero => exact congrArg α (Subsingleton.elim _ _)
        | succ p => rfl
      · refine congrArg (fun F => List.filterMap F _) (funext fun h => ?_)
        rcases hPh : P h with _ | h' <;> rcases hF : h.field with i | i <;> try rfl
        have hb : ∀ x : Fin (k' + 1) → Ray, ∀ b : Fin (boundaryCount (rayData A) S) → Dot,
            ¬ (h.point x b).1 0 < (h'.point x b).1 0 := fun x b => by
          obtain ⟨-, ⟨_, -, hj⟩ | ⟨_, hj, -⟩, -⟩ := hP.1 h h' hPh
          · rcases h' with ⟨w, p⟩ | g
            · exact Sum.inl_ne_inr hj |>.elim
            · exact not_lt_of_ge (h.point x b).2
          · exact absurd (hF.symm.trans hj) Sum.inl_ne_inr
        exact congrArg some ((if_neg (hb _ _)).trans (if_neg (hb _ _)).symm)
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      rw [internalFactors, vertexFactors, List.mem_append, List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · obtain ⟨v', -, rfl⟩ := List.mem_map.1 hg
        exact Or.inl rfl
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hg
        generalize boundaryForm ((boundaryPositions (rayData A) S).get b) _ = α
        obtain ⟨p, α⟩ := α
        cases p with
        | zero => exact Or.inl rfl
        | succ p =>
          refine Or.inr ?_
          ext w
          exact α.map_coord_zero 0 (Subsingleton.elim (α := Dot) _ _)
      · obtain ⟨h, -, hh⟩ := List.mem_filterMap.1 hg
        rcases hP : P h with _ | h' <;> rcases hF : h.field with i | i <;> simp [hP, hF] at hh
        subst hh
        exact Or.inl rfl
  refine ⟨Filter.Eventually.of_forall fun u => ⟨C, ?_⟩, ?_⟩
  · simp only [hI]; exact tendsto_const_nhds
  · simp only [hI, tendsto_const_nhds.limUnder_eq]
    by_cases hN : q + (k' * (0 + 1) + boundaryCount (rayData A) S * 0) = 0
    · obtain rfl : k' = 0 := by omega
      refine integrableOn_const (ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ _)))
      rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]
      simp [volume_pi, Measure.pi_univ]
    · rw [show C = 0 from if_neg hN]
      exact integrableOn_zero

/-- With the pole the face of `c A` onto a boundary vertex has no limit. -/
theorem not_boundaryFacesAreSmooth_poleData
    (oN : Manifold.Orientation (𝓡 0) (EuclideanSpace ℝ (Fin 0))) :
    ¬ BoundaryFacesAreSmooth (linearSource 1) poleData oN := by
  intro h
  let S : List (poleData.variables Unit).Point := [dotPoint 1]
  let P : HalfEdge (linearSource 1) poleData (fun _ : Fin (0 + 1) => ()) S →
      Option (HalfEdge (linearSource 1) poleData (fun _ : Fin (0 + 1) => ()) S)
    | Sum.inl _ => some (Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), (⟨0, Nat.one_pos⟩ : Fin 1)⟩)
    | Sum.inr _ => some (Sum.inl ⟨0, 0⟩)
  have hone : ∀ g g' : Σ b : Fin (boundaryCount poleData S), Fin (blockAt poleData S b).2.length,
      g = g' := by
    rintro ⟨b, p⟩ ⟨b', p'⟩
    obtain rfl : b = b' := Subsingleton.elim (α := Fin 1) b b'
    obtain rfl : b = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) b _
    obtain rfl : p = p' := Subsingleton.elim (α := Fin 1) p p'
    rfl
  have hP : IsCollapsedGraph (linearSource 1) poleData (fun _ : Fin (0 + 1) => ()) S true P := by
    refine ⟨fun x x' e => ?_, fun x e => ?_⟩
    · rcases x with ⟨v, p⟩ | x <;> obtain rfl := Option.some.inj e
      · obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) v 0
        obtain rfl : p = 0 := Subsingleton.elim (α := Fin 1) p 0
        exact ⟨rfl, Or.inl ⟨(), rfl, rfl⟩, fun g g' _ hg => by simp at hg⟩
      · refine ⟨congrArg some (congrArg Sum.inr (hone _ x)), Or.inr ⟨(), ?_, rfl⟩,
          fun g g' hg => by simp at hg⟩
        rw [hone x ⟨(⟨0, Nat.one_pos⟩ : Fin 1), (⟨0, Nat.one_pos⟩ : Fin 1)⟩]
        rfl
    · rcases x with x | x <;> simp [P] at e
  have hlim := ((h true 0 (fun _ => ()) S P (fun x hx => ⟨[()], by
    obtain rfl := List.mem_singleton.1 hx; rfl⟩) hP).1 0 0 ![]).1
  have hne :
      (volume.restrict (relativeDomain (n := 0) (k' := 0) (boundaryCount poleData S))) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    intro h0
    have := volume_relativeDomain_zero 1 le_rfl
    have h0' : (volume : Measure (ConfigurationVector 0 0 1)) (relativeDomain 1) = 0 := h0
    simp [Measure.real, h0'] at this
  have : (ae (volume.restrict
      (relativeDomain (n := 0) (k' := 0) (boundaryCount poleData S)))).NeBot := ae_neBot.2 hne
  obtain ⟨u, r, hr⟩ := hlim.exists
  refine not_tendsto_atTop_of_tendsto_nhds hr ?_
  refine tendsto_inv_nhdsGT_zero.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  unfold boundaryFaceIntegrand
  show t⁻¹ = wedgeValue _ _
  erw [wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_nil]
  have hbulk : (collapseBulk poleData (0 : Dot) t (0 : Dot)
      (boundaryRelative (k' := 0) u 0)).1 0 = t := by
    have h : collapseBulk poleData (0 : Dot) t 0 (boundaryRelative (k' := 0) u 0) =
        (𝓡∂ (0 + 1)).symm (t • EuclideanSpace.single 0 1) := by
      show collapseBulk poleData (0 : Dot) t 0 (EuclideanSpace.single 0 1) = _
      simp only [collapseBulk, extChartAt, chartAt_self_eq, mfld_simps]
      congr 1
      rw [show horizontalPart (EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) = 0 from
        Subsingleton.elim _ _]
      erw [map_zero]
      ext i
      fin_cases i
      show ((0 : Ray).1 : EuclideanSpace ℝ (Fin (0 + 1))) 0 + _ = _
      simp
      rfl
    rw [h, symm_apply_zero (by simpa using le_of_lt (Set.mem_Ioi.1 ht))]
    simp
  show t⁻¹ = 1 * (1 * (((collapseBulk poleData (0 : Dot) t (0 : Dot)
      (boundaryRelative (k' := 0) u 0)).1 0)⁻¹ * 1))
  rw [hbulk]
  ring

/-! ### A part of the boundary that is one point -/

/-- The interaction `A A` in dimension two. -/
@[reducible] def pairSource : Interaction 1 (EuclideanHalfSpace (1 + 1)) Unit where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 2
  field _ _ := Sum.inl ()
  coeffDegree _ := 0
  coeff _ := constantForm 1
  degree_eq _ := by simp [fieldDegree]
  isSmooth _ := isSmoothForm_constantForm 1
  closed _ := extDeriv_constantForm 1

/-- The half plane with vanishing propagator, the `B`-part of its boundary being one point. -/
@[reducible] def punctureData :
    GaugeData 1 (EuclideanHalfSpace (1 + 1)) (EuclideanSpace ℝ (Fin 1)) where
  incl := fun _ => 0
  aPart := {0}ᶜ
  Res := Empty
  deg r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  eta := fun _ => 0

/-- Convergence is not enough: on a part that is one point the face of `A A` is no smooth form. -/
theorem not_boundaryFacesAreSmooth_puncture
    (oN : Manifold.Orientation (𝓡 1) (EuclideanSpace ℝ (Fin 1))) :
    ¬ BoundaryFacesAreSmooth pairSource punctureData oN := by
  intro h
  let τ : Fin (0 + 1) → pairSource.Monomial := fun _ => ()
  let P : HalfEdge pairSource punctureData τ [] → Option (HalfEdge pairSource punctureData τ []) :=
    fun _ => none
  have hP : IsCollapsedGraph pairSource punctureData τ [] false P := by
    refine ⟨fun g g' e => by simp [P] at e, fun g _ => ⟨(), ?_⟩⟩
    rcases g with ⟨v, p⟩ | ⟨b, p⟩
    · rfl
    · exact Fin.elim0 (show Fin 0 from b)
  obtain ⟨hs, -⟩ := (h false 0 τ [] P (fun x hx => by simp at hx) hP).2
  have hd : boundaryFaceDegree pairSource punctureData [] τ P = 0 := by
    unfold boundaryFaceDegree internalDegree internalEdgeCount
    with_unfolding_all rfl
  set f := boundaryFaceForm pairSource punctureData [] τ P oN false with hf
  let v0 : Fin (boundaryFaceDegree pairSource punctureData [] τ P) → EuclideanSpace ℝ (Fin 1) :=
    fun _ => 0
  have hcont : Continuous fun y => f y v0 := by
    have := ((Manifold.isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 1)) f).1 hs).continuous
    exact (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 1)) ℝ v0).continuous.comp this
  have hoff : ∀ y : EuclideanSpace ℝ (Fin 1), y ≠ 0 → f y v0 = 0 := fun y hy => by
    rw [hf]
    unfold boundaryFaceForm
    erw [if_neg fun hh => hh.1 (by simpa using hy)]
    rfl
  have hzero : f 0 v0 = 0 := by
    have hlim : Filter.Tendsto (fun y => f y v0) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hoff y hy).symm)
    exact tendsto_nhds_unique ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds) hlim
  rw [hf] at hzero
  unfold boundaryFaceForm at hzero
  erw [if_pos ⟨by simp, Nat.zero_le _⟩] at hzero
  have hI : ∀ (q : ℕ) (hq : q = 0) (w : Fin q → EuclideanSpace ℝ (Fin 1))
      (u : ConfigurationVector 1 0
        (boundaryCount punctureData ([] : List (punctureData.variables Unit).Point))) (t : ℝ),
      boundaryFaceIntegrand pairSource punctureData [] τ P 0 w t u = 1 := by
    rintro q rfl w u t
    unfold boundaryFaceIntegrand
    erw [wedgeValue_cons_zero, wedgeValue_nil]
    exact mul_one 1
  have hvol : (volume : Measure (ConfigurationVector 1 0 0)).real (relativeDomain 0) = 1 := by
    rw [show relativeDomain (n := 1) (k' := 0) 0 = Set.univ from
      Set.eq_univ_of_forall fun u => ⟨fun v => v.elim0,
        fun a b _ => Subsingleton.elim (α := Fin 1) a b, Function.injective_of_subsingleton _⟩,
      Measure.real, Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]
    simp [volume_pi]
  have hval : ∀ (q : ℕ) (hq : q = 0) (c : ℝ) (w : Fin q → EuclideanSpace ℝ (Fin 1)),
      formOfValues (fun _ => c) w = c := by
    rintro q rfl c w
    exact formOfValues_apply (ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) c) _
      (fun _ => rfl) w
  simp only [hI _ hd, tendsto_const_nhds.limUnder_eq, setIntegral_const] at hzero
  erw [hvol, hval _ hd] at hzero
  simp [relativeSign] at hzero
  exact hzero.2 rfl

/-! ### The assumptions on short loops and hidden faces -/

section Assumptions

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} [Fintype ι] (V : Interaction n M ι) (G : GaugeData n M N)

/-- Where the kernel vanishes on the diagonal short loops contribute zero for every interaction,
unimodular or not. -/
theorem shortLoopsContributeZero_of_differential [DecidableEq ι]
    (h : ∀ x u, shortLoopDifferential G x u = 0) : ShortLoopsContributeZero V G :=
  fun w x u => mul_eq_zero_of_right _ (h x u)

/-- A unimodular interaction has none for any gauge data. -/
theorem shortLoopsContributeZero_of_isUnimodular [DecidableEq ι] (h : V.IsUnimodular) :
    ShortLoopsContributeZero V G :=
  fun w x _ => mul_eq_zero_of_left (h w x 0 _) _

/-- A theory of sources has no short loops. -/
theorem shortLoopsContributeZero_of_arity_le_one [DecidableEq ι] (h : ∀ t, V.arity t ≤ 1) :
    ShortLoopsContributeZero V G := fun w x _ => mul_eq_zero_of_left
  (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun σ _ => if_neg fun ⟨ha, hb, _⟩ => by
      obtain rfl : a = b := Fin.ext (by have := h t; omega)
      simp [ha] at hb) _

/-- Without residual fields short loops contribute zero for every interaction. -/
theorem shortLoopsContributeZero_of_isEmpty_res [DecidableEq ι] [IsEmpty G.Res] :
    ShortLoopsContributeZero V G :=
  shortLoopsContributeZero_of_differential V G fun _ _ =>
    Finset.sum_eq_zero fun r _ => isEmptyElim r

/-- Where the kernel vanishes nowhere on the diagonal the condition is the relation of
unimodularity in degree zero. -/
theorem shortLoopsContributeZero_iff_loopCoefficient [DecidableEq ι]
    (hker : ∀ x, ∃ u, shortLoopDifferential G x u ≠ 0) :
    ShortLoopsContributeZero V G ↔ ∀ (w : List (ι ⊕ ι)) (x : M),
      V.loopCoefficient w x (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) = 0 :=
  ⟨fun h w x => by
    obtain ⟨u, hu⟩ := hker x
    exact (mul_eq_zero.1 (h w x u)).resolve_right hu,
   fun h w x u => by rw [h w x, zero_mul]⟩

variable [T2Space M] [CompactSpace M] (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
  (oN : Manifold.Orientation (𝓡 n) N)

open Classical in
/-- The condition does what it says: the graphs with a short loop, which the Laplacian leaves on
the state, drop out. -/
theorem loopRemainder_vanishes_of_shortLoopsContributeZero [DecidableEq ι]
    (h : ShortLoopsContributeZero V G) (hdeg : ∀ r, G.deg r ≤ n + 1)
    (hconv : FeynmanStateConverges V G oM oN) (K : ℕ) (l : List (G.variables ι).Point) :
    ∑ r, hbarMonomial ((laplacianSign G r : ℤ) : ℂ) 0 * loopRemainder V l oM oN K r = 0 :=
  QuantisationTheory.BVBFV.sum_laplacianSign_loopRemainder_eq_zero
    (fun w x u => by
      simpa [shortLoopDifferential, Subsingleton.elim (fun i : Fin 0 => (i.elim0 :
        EuclideanSpace ℝ (Fin (n + 1)))) ![]] using h w x u) hdeg hconv K 0

/-- Under the master equation the two conditions on the faces give that of
`BVBFV.HiddenFacesVanish`, on the totals by external fields. -/
theorem hiddenFacesVanish_of_graphs {m : ℕ} {P : PolarisedManifold m} {gf : GaugeFixing P}
    (c : ResidualBases gf) [DecidableEq ι] {W : Interaction m P.M ι} (hcme : W.SatisfiesCME)
    (h : HiddenFacesVanishBeyondTwo W c.gaugeData) (h2 : TwoVertexFacesVanish W c.gaugeData) :
    HiddenFacesVanish W c.gaugeData
  | 0 => (QuantisationTheory.BVBFV.twoVertexFacesVanish_iff gf.isPropagator.1 hcme).1 h2
  | j + 1 => fun w x hx q v =>
    QuantisationTheory.BVBFV.hiddenFaceTotal_succ_eq_zero_of_graphs j w x v (h j w x hx q v)

end Assumptions

open InteractingTheorySanity IntervalModel FeynmanDataSanity in
/-- On the interval, whose Euler characteristic is one, the short loop of `A⁰ A¹ B₀` does not
contribute zero: the kernel is the length form. -/
theorem not_shortLoopsContributeZero_loop :
    ¬ ShortLoopsContributeZero (loopFamily free) data := by
  intro h
  have h0 : lengthForm.1.1 = 0 := funext fun x => ContinuousAlternatingMap.ext fun u => by
    have e := (mul_eq_zero.1 (h [Sum.inl 1] x u)).resolve_left
      (loopCoefficient_loopFamily_ne_zero x)
    unfold shortLoopDifferential at e
    rw [univ_res, Finset.sum_singleton] at e
    erw [show (-1 : ℝ) ^ (0 + (0 + 1) * data.deg coordinate) = 1 by
        rw [interval_coordinates.2 coordinate]; simp,
      one_mul, crossValue_zero_one] at e
    refine Eq.trans ?_ e
    show _ = data.chi coordinate x ![] * data.chiDual coordinate x ![u 0]
    rw [show data.chi coordinate = constantOne.1.1 from (interval_chi 0).1,
      show data.chiDual coordinate = lengthForm.1.1 from (interval_chi 0).2]
    refine ((one_mul _).symm.trans ?_)
    congr 1
    exact congrArg (lengthForm.1.1 x) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  have h1 := integral_lengthForm
  rw [h0] at h1
  erw [Manifold.integral_zero] at h1
  exact zero_ne_one h1

open CollapseSanity in
/-- The classes `1` and `dx` of a circle, on the half line. -/
@[reducible] def circleClasses : GaugeData 0 Ray Dot where
  incl := fun _ => 0
  aPart := Set.univ
  Res := Bool
  deg r := bif r then 1 else 0
  chi
    | false => constantForm 1
    | true => lineForm
  chiDual
    | false => lineForm
    | true => constantForm 1
  eta := fun _ => 0

open CollapseSanity in
/-- For the classes of a circle the kernel cancels on the diagonal, by its sign, so short loops
contribute zero for `A⁰ A¹ B₀` too. -/
theorem shortLoopsContributeZero_circle :
    ShortLoopsContributeZero (lineInteraction Ray loopWords loopWords_degree) circleClasses := by
  refine shortLoopsContributeZero_of_differential _ _ fun x u => ?_
  unfold shortLoopDifferential
  rw [Fintype.sum_bool]
  show (-1 : ℝ) ^ (0 + (0 + 1) * 1) *
      crossValue (n := 0) (lineForm x) (constantForm (n := 0) (M := Ray) 1 x) (fun i => (u i, u i)) +
    (-1 : ℝ) ^ (0 + (0 + 1) * 0) *
      crossValue (n := 0) (constantForm (n := 0) (M := Ray) 1 x) (lineForm x)
        (fun i => (u i, u i)) = 0
  have h1 : crossValue (n := 0) (lineForm x) (constantForm (n := 0) (M := Ray) 1 x)
      (fun i => (u i, u i)) = lineForm x ![u 0] := by
    unfold crossValue
    erw [CollapseSanity.wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl,
      CollapseSanity.wedgeValue_cons_zero, CollapseSanity.wedgeValue_nil]
    show lineForm x (fun i => u i) * (1 * 1) = _
    rw [mul_one, mul_one]
    exact congrArg (lineForm x) (funext fun i => by
      rw [Subsingleton.elim (α := Fin 1) i 0]; rfl)
  erw [h1, IntervalModel.crossValue_zero_one]
  show (-1 : ℝ) ^ (0 + (0 + 1) * 1) * lineForm x ![u 0] +
    (-1 : ℝ) ^ (0 + (0 + 1) * 0) * (1 * lineForm x ![u 0]) = 0
  ring

section Plane

open CollapseSanity

/-- The product of two one-forms on two vectors. -/
theorem wedgeValue_one_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f h : V [⋀^Fin 1]→L[ℝ] ℝ) (w : Fin 2 → V) :
    wedgeValue [(⟨1, f⟩ : HomForm V), ⟨1, h⟩] w =
      f ![w 0] * h ![w 1] - f ![w 1] * h ![w 0] := by
  have e := wedgeValue_one_zero_one f h (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1) w
  refine Eq.trans ?_ (e.trans (one_mul _))
  rw [wedgeValue, dif_pos (by rfl), wedgeValue, dif_pos (by rfl)]
  erw [Manifold.WedgeAlgebra.wedgeAt_apply, Manifold.WedgeAlgebra.wedgeAt_apply]
  congr 2
  funext u
  congr 1
  have h1 : ∀ z : Fin 1 → V, wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0)
      1⟩ : HomForm V), ⟨1, h⟩] z = wedgeValue [(⟨1, h⟩ : HomForm V)] z := fun z =>
    (wedgeValue_cons_zero _ _ z).trans (one_mul _)
  have h2 := h1 (fun i : Fin 1 => u (Fin.natAdd 1 i))
  unfold wedgeValue at h2
  rw [dif_pos (by rfl), dif_pos (by rfl)] at h2
  exact h2.symm

/-- The classes `dx₀` and `dx₁` of the half plane, of degree one. -/
@[reducible] def planeClasses : GaugeData 1 HalfPlane Line where
  incl := edgePoint
  aPart := Set.univ
  Res := Unit
  deg _ := 1
  chi _ := CollapseSanity.planeForm 0
  chiDual _ := CollapseSanity.planeForm 1
  eta _ := 0

/-- In dimension two the sign `(-1)^(d-1 + d deg χ)` of a pair of one-forms is `-1`. -/
theorem shortLoopDifferential_plane (x : HalfPlane) :
    shortLoopDifferential planeClasses x
      (fun i : Fin (1 + 1) => EuclideanSpace.single i 1) = -1 := by
  unfold shortLoopDifferential
  rw [Fintype.sum_unique]
  unfold crossValue
  erw [wedgeValue_one_one]
  show (-1 : ℝ) ^ (1 + (1 + 1) * 1) *
    ((EuclideanSpace.single (0 : Fin (1 + 1)) (1 : ℝ)) 0 *
        (EuclideanSpace.single (1 : Fin (1 + 1)) (1 : ℝ)) 1 -
      (EuclideanSpace.single (1 : Fin (1 + 1)) (1 : ℝ)) 0 *
        (EuclideanSpace.single (0 : Fin (1 + 1)) (1 : ℝ)) 1) = -1
  simp
  norm_num

end Plane

/-! ### Solutions and gauge fixings -/

section Solutions

open CollapseSanity

/-- The kind of a composite `A`-field of one letter and form degree `q`. -/
abbrev letterKind (q : ℕ) : (circleClasses.variables Unit).Index :=
  Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, q)

open Classical in
/-- `ħ` on the differential of a boundary field and `-i` on the field with a dual pair of residual
coordinates in front. -/
def mixedSolution : List (circleClasses.variables Unit).Point → StateRing := fun l =>
  if l.map (fun x => x.1) = [letterKind 1] then constantCoefficient 1 1
  else if l.map (fun x => x.1) =
      [Sum.inl (false, (), false), Sum.inl (true, (), false), letterKind 0] then
    constantCoefficient (-Complex.I) 0
  else 0

open Classical in
/-- `Ω₀` of it sees only one boundary field of degree zero. -/
theorem boundaryDeRhamAux_mixedSolution :
    ∀ (l pre : List (circleClasses.variables Unit).Point),
      boundaryDeRhamAux circleClasses mixedSolution pre l =
        if pre = [] ∧ l.map (fun x => x.1) = [letterKind 0] then constantCoefficient 1 1 else 0
  | [], pre => by simp [boundaryDeRhamAux]
  | x :: l, pre => by
    rw [boundaryDeRhamAux, boundaryDeRhamAux_mixedSolution l (pre ++ [x]),
      if_neg (show ¬ (pre ++ [x] = [] ∧ _) from fun h => by simp at h), add_zero]
    rcases x with ⟨i | ⟨inA, I, q⟩, a⟩
    · rw [if_neg fun h => by cases (List.cons.inj h.2).1]
      simp [boundaryDifferential]
    · rw [boundaryDifferential, List.map_singleton, List.sum_singleton, mixedSolution]
      simp only [List.map_append, List.map_cons]
      by_cases h : pre = [] ∧ l = [] ∧ inA = true ∧ I.1 = [()] ∧ q = 0
      · obtain ⟨rfl, rfl, rfl, hI, rfl⟩ := h
        obtain ⟨_, hne⟩ := I
        subst hI
        simp [koszulSign, GradedSpace.listDegree]
      · rw [if_neg fun e => h ?_, if_neg fun e => ?_, mul_zero, if_neg fun e => h ?_]
        · obtain ⟨hpre, e⟩ := e
          obtain ⟨e1, e2⟩ := List.cons.inj e
          cases e1
          exact ⟨hpre, List.map_eq_nil_iff.1 e2, rfl, rfl, rfl⟩
        · rcases pre with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, p⟩⟩⟩
          · cases (List.cons.inj e).1
          · cases (List.cons.inj (List.cons.inj e).2).1
          · cases (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1
          · have := congrArg List.length e
            simp only [List.length, List.length_append, List.length_map] at this
            omega
        · rcases pre with _ | ⟨a₁, p⟩
          · obtain ⟨e1, e2⟩ := List.cons.inj e
            cases e1
            exact ⟨rfl, List.map_eq_nil_iff.1 e2, rfl, rfl, rfl⟩
          · have := congrArg List.length e
            simp only [List.length, List.length_append, List.length_map] at this
            omega

/-- The Laplacian and `Ω₀` cancel on it. -/
theorem satisfiesModifiedQME_mixedSolution :
    SatisfiesModifiedQME (noInteraction (n := 0) (M := Ray)) circleClasses
      (Manifold.Orientation.euclidean 0) mixedSolution := by
  classical
  funext l
  simp only [masterOperator, boundaryOperator, boundaryDeRhamOperator, Pi.add_apply, Pi.zero_apply,
    boundaryDeRhamAux_mixedSolution, perturbativeBoundaryOperator_noInteraction, add_zero,
    residualLaplacian, true_and]
  have hs : ∀ r, mixedSolution (residualPoint circleClasses false () r ::
      residualPoint circleClasses true () r :: l) =
        if r = false ∧ l.map (fun x => x.1) = [letterKind 0] then
          constantCoefficient (-Complex.I) 0 else 0 := fun r => by
    rw [mixedSolution, if_neg (fun e => by cases (List.cons.inj e).1)]
    refine if_congr ⟨fun e => ?_, ?_⟩ rfl rfl
    · obtain ⟨e1, e2⟩ := List.cons.inj e
      cases e1
      exact ⟨rfl, (List.cons.inj e2).2⟩
    · rintro ⟨rfl, e⟩
      exact congrArg (fun t => _ :: _ :: t) e
  simp only [hs, Fintype.sum_bool, Fintype.sum_unique, Bool.true_eq_false, false_and, if_false,
    true_and]
  by_cases h : l.map (fun x => x.1) = [letterKind 0]
  · rw [if_pos h, if_pos h]
    simp [koszulSign, constantCoefficient, hbarMonomial]
    simp only [← map_mul, ← map_neg, ← map_add]
    refine (congrArg _ ?_).trans (map_zero _)
    rw [mul_assoc (LaurentPolynomial.C Complex.I), ← LaurentPolynomial.T_add]
    norm_num
  · rw [if_neg h, if_neg h]
    simp

/-- Every gauge fixing gives smooth boundary faces, for every interaction. -/
theorem boundaryFacesAreSmooth_gauge {m : ℕ} {P : PolarisedManifold m} {gf : GaugeFixing P}
    (c : ResidualBases gf) {κ : Type} (W : Interaction m P.M κ) :
    BoundaryFacesAreSmooth W c.gaugeData P.boundaryOrientation :=
  boundaryFacesAreSmooth_gaugeData P W gf c

/-- The state of BF theory of a unimodular Lie algebra is a solution for every gauge fixing. -/
theorem satisfiesModifiedQME_bfState {m : ℕ} {P : PolarisedManifold m} {gf : GaugeFixing P}
    (c : ResidualBases gf) {κ : Type} [Fintype κ] [DecidableEq κ] {𝔤 : Type} [LieRing 𝔤]
    [LieAlgebra ℝ 𝔤] (b : Module.Basis κ ℝ 𝔤)
    (h : ∀ u : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 u) = 0) :
    SatisfiesModifiedQME (Interaction.bf m P.M b) c.gaugeData P.boundaryOrientation
      (feynmanState (Interaction.bf m P.M b) c.gaugeData P.orientation P.boundaryOrientation) :=
  (QuantisationTheory.BVBFV.boundaryFacesAreSmooth_and_satisfiesModifiedQME_bf c b h).2

/-- At a gauge fixing of a polarised manifold the equation is that of the source's setting. -/
theorem satisfiesModifiedQME_iff_solves {m : ℕ} {P : PolarisedManifold m} {gf : GaugeFixing P}
    (c : ResidualBases gf) {κ : Type} [Fintype κ] (W : Interaction m P.M κ)
    (F : List (c.gaugeData.variables κ).Point → StateRing) :
    SatisfiesModifiedQME W c.gaugeData P.boundaryOrientation F ↔
      QuantisationTheory.BVBFV.SolvesModifiedQME W c F :=
  ⟨congrFun, funext⟩

/-- One bulk vertex is not enough: the faces of two may have no limit. -/
theorem not_boundaryFacesAreSmooth_bulkPole (oN : Manifold.Orientation (𝓡 0) Dot) :
    ¬ BoundaryFacesAreSmooth pairInteraction BulkPoleExample.bulkPoleData oN :=
  BulkPoleExample.not_boundaryFacesAreSmooth oN

/-- Continuity is not enough: a face may have a corner. -/
theorem not_boundaryFacesAreSmooth_corner (oN : Manifold.Orientation (𝓡 1) Line) :
    ¬ BoundaryFacesAreSmooth CornerExample.tangentialInteraction CornerExample.cornerData oN :=
  CornerExample.not_boundaryFacesAreSmooth oN

end Solutions

/-- The two monomials joined by three edges leave a face of two vertices. -/
theorem not_twoVertexFacesVanish_triple :
    ¬ TwoVertexFacesVanish TwoVertexExample.triple (rayData Set.univ) := fun h => by
  classical
  refine TwoVertexExample.hiddenFaceTotal_triple (Eq.trans ?_
    (h TwoVertexExample.external onePoint isInteriorPoint_onePoint 0 ![]))
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_subset
    (fun Q hQ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hQ).2.1⟩)
    fun Q hQ hQ' => Finset.sum_eq_zero fun σ _ => if_neg fun hσ => hQ' ?_
  obtain ⟨hτ, rfl⟩ := TwoVertexExample.eq_partner τ Q (Finset.mem_filter.1 hQ).2 σ hσ
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, TwoVertexExample.isJoining_partner hτ,
    Or.inr (by rw [(TwoVertexExample.partner_data hτ).2.2.1]; norm_num)⟩

/-- One edge counts: `A⁰` and `B₀ A¹ A²`, without the master equation, leave a face of two. -/
theorem not_twoVertexFacesVanish_singleEdge :
    ¬ TwoVertexFacesVanish chainInteraction (rayData Set.univ) := fun h =>
  SingleEdgeExample.twoVertexFaceTotal_chain
    (h SingleEdgeExample.external onePoint isInteriorPoint_onePoint 0 ![])

/-- **Only interior points count**: a propagator that jumps at the boundary point leaves no face. -/
theorem twoVertexFacesVanish_endpoint :
    TwoVertexFacesVanish chainInteraction EndpointExample.endpointData := by
  classical
  intro w x hx q v
  have hx0 : 0 < x.1 0 := by
    rw [ModelWithCorners.isInteriorPoint_iff] at hx
    simp only [extChartAt, chartAt_self_eq, mfld_simps] at hx
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hx
    exact hx
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q _ =>
    Finset.sum_eq_zero fun σ _ => ?_
  split_ifs
  · simp [EndpointExample.hiddenFaceIntegral_eq_zero Q hx0, hbarMonomial]
  · rfl

/-- With the master equation only the joinings by several edges matter. -/
theorem twoVertexFaceTotal_of_masterEquation {m : ℕ} {P : PolarisedManifold m}
    {gf : GaugeFixing P} (c : ResidualBases gf) {κ : Type} [Fintype κ] [DecidableEq κ]
    {W : Interaction m P.M κ} (hcme : W.SatisfiesCME) {x : P.M}
    (hx : (𝓡∂ (m + 1)).IsInteriorPoint x) (w : List (κ ⊕ κ)) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (m + 1))) :
    twoVertexFaceTotal W c.gaugeData w x v = hiddenFaceTotal W c.gaugeData 0 w x v :=
  QuantisationTheory.BVBFV.twoVertexFaceTotal_eq_hiddenFaceTotal gf.isPropagator.1 hcme hx w v

/-- They leave none of more vertices. -/
theorem hiddenFacesVanishBeyondTwo_triple :
    HiddenFacesVanishBeyondTwo TwoVertexExample.triple (rayData Set.univ) :=
  QuantisationTheory.BVBFV.hiddenFacesVanishBeyondTwo_of_integral fun _ x _ τ Q _ _ v =>
    TwoVertexExample.hiddenFaceIntegral_triple_succ τ Q x v

/-- The chain of three vertices with its two external fields at the last two has a face. -/
theorem collapsedGraphTotal_chain_ne_zero :
    collapsedGraphTotal ChainExample.chain ChainExample.scaledData 1 ChainExample.edges
      ChainExample.external ![1, 2] onePoint (![] : Fin 0 → _) ≠ 0 :=
  ChainExample.collapsedGraphTotal_chain

section Exchange

open TwoVertexExample

/-- The face of the two monomials joined by their three edges, for a word of its two external
fields: the sign of their order times the jump of the propagators. -/
theorem collapsedGraphTotal_triple (w : List (Fin 5 ⊕ Fin 5))
    (f : Fin w.length → Fin external.length) (hf : Function.Bijective f)
    (hget : ∀ a, external.get (f a) = w.get a)
    (σ₀ : {h // partner direct h = none} → Fin w.length) (hσ₀ : f ∘ σ₀ = place direct) :
    collapsedGraphTotal triple (rayData Set.univ) 0 ![![0, 2], ![1, 0]] w (fun _ => 1) onePoint
        (![] : Fin 0 → _) =
      ((sortingSign (actionOrder triple (rayData Set.univ) direct []
        (collapsedRank triple (rayData Set.univ) direct [] (partner direct) fun h =>
          if hh : partner direct h = none then (σ₀ ⟨h, hh⟩).1 else 0)) : ℤ) : ℝ) * 2 := by
  classical
  have hσ : ∀ (τ : Choice) (Q : Insertion τ → Option (Insertion τ))
      (σ : {h // Q h = none} → Fin w.length), Function.Bijective σ ∧ (∀ h, w.get (σ h) = h.1.field) →
        Function.Bijective (f ∘ σ) ∧ ∀ h, external.get ((f ∘ σ) h) = h.1.field :=
    fun τ Q σ h => ⟨hf.comp h.1, fun a => (hget _).trans (h.2 a)⟩
  obtain ⟨-, -, -, -, hb⟩ := partner_data (Or.inl rfl : direct = direct ∨ _)
  have hf₀ : ∀ a, external.get (f (σ₀ a)) = a.1.field := fun a =>
    (congrArg external.get (congrFun hσ₀ a)).trans (hb.2 a)
  rw [collapsedGraphTotal, Finset.sum_eq_single direct]
  rotate_left
  · refine fun τ _ hτ => Finset.sum_eq_zero fun Q hQ => Finset.sum_eq_zero fun σ _ =>
      if_neg fun h => ?_
    obtain ⟨hr, rfl⟩ := eq_partner τ Q (Finset.mem_filter.1 hQ).2.1 _ (hσ τ Q σ ⟨h.1, h.2.1⟩)
    obtain rfl := hr.resolve_left hτ
    obtain ⟨a, ha⟩ : ∃ a : {h // partner reversed h = none},
        (1 : Fin (0 + 2)) ≠ collapseVertex triple (rayData Set.univ) a.1 := by decide +kernel
    exact ha (h.2.2 a)
  · exact fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single (partner direct)]
  rotate_left
  · exact fun Q hQ hne => Finset.sum_eq_zero fun σ _ => if_neg fun h =>
      hne (eq_partner direct Q (Finset.mem_filter.1 hQ).2.1 _ (hσ direct Q σ ⟨h.1, h.2.1⟩)).2
  · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, isJoining_partner (Or.inl rfl),
      by decide +kernel⟩) h
  rw [Finset.sum_eq_single σ₀]
  rotate_left
  · refine fun σ _ hne => if_neg fun h => hne (funext fun a => hf.1 ?_)
    refine (show Function.Injective external.get by decide) ?_
    rw [hget, h.2.1, hf₀]
  · exact fun h => absurd (Finset.mem_univ _) h
  rw [if_pos ⟨(Function.Bijective.of_comp_iff' hf σ₀).1 (hσ₀ ▸ hb.1), fun a => (hget _).symm.trans
    (hf₀ a), by decide +kernel⟩, hiddenFaceIntegral_triple (Or.inl rfl), if_pos rfl]

/-- The external fields of a graph anticommute if they are odd: the face of the two monomials joined
by their three edges is `2`, and `-2` for the word with the two fields exchanged. -/
theorem collapsedGraphTotal_exchange :
    collapsedGraphTotal triple (rayData Set.univ) 0 ![![0, 2], ![1, 0]] [Sum.inl 3, Sum.inl 4]
        (fun _ => 1) onePoint (![] : Fin 0 → _) = 2 ∧
      collapsedGraphTotal triple (rayData Set.univ) 0 ![![0, 2], ![1, 0]] [Sum.inl 4, Sum.inl 3]
        (fun _ => 1) onePoint (![] : Fin 0 → _) = -2 := by
  refine ⟨(collapsedGraphTotal_triple _ id Function.bijective_id (fun _ => rfl) (place direct)
    rfl).trans ?_, (collapsedGraphTotal_triple [Sum.inl 4, Sum.inl 3] Fin.rev Fin.rev_bijective
      (by decide) (Fin.rev ∘ place direct) (funext fun _ => Fin.rev_rev _)).trans ?_⟩
  · rw [show sortingSign _ = 1 by decide +kernel]
    norm_num
  · rw [show sortingSign _ = -1 by decide +kernel]
    norm_num

end Exchange

/-- Three vertices in a chain leave a face, though the two graphs that differ by the exchange of
their external fields cancel in the total of the word: the condition is asked graph by graph. -/
theorem not_hiddenFacesVanishBeyondTwo_chain :
    hiddenFaceTotal ChainExample.chain ChainExample.scaledData 1 ChainExample.external onePoint
        (![] : Fin 0 → _) = 0 ∧
      ¬ HiddenFacesVanishBeyondTwo ChainExample.chain ChainExample.scaledData :=
  ⟨ChainExample.hiddenFaceTotal_chain, fun h => ChainExample.collapsedGraphTotal_chain
    (h 0 ChainExample.external onePoint isInteriorPoint_onePoint 0 ![] _ _)⟩

/-- At a gauge fixing the limits and the fibre integrals of collapsing graphs exist: no value of
`limUnder` and no divergent integral enters the conditions on hidden faces. -/
theorem hiddenFace_converges_gauge {m : ℕ} {P : PolarisedManifold m} {gf : GaugeFixing P}
    (c : ResidualBases gf) {κ : Type} (W : Interaction m P.M κ) {j : ℕ}
    (τ : Fin (j + 2) → W.Monomial)
    {Q : HalfEdge W c.gaugeData τ ([] : List (c.gaugeData.variables κ).Point) →
      Option (HalfEdge W c.gaugeData τ ([] : List (c.gaugeData.variables κ).Point))}
    (hQ : IsJoining W c.gaugeData τ ([] : List (c.gaugeData.variables κ).Point) Q) {p : P.M}
    (hp : (𝓡∂ (m + 1)).IsInteriorPoint p) (ε : ℝ) {q : ℕ} (i : Fin q → Fin (m + 1)) :
    (∀ u ∈ interiorDomain ε, ∃ L, Filter.Tendsto (fun t => hiddenFaceIntegrand W c.gaugeData τ Q p
      ε (fun a => (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis (i a)) t u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) ∧
      MeasureTheory.IntegrableOn (fun u => Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
        hiddenFaceIntegrand W c.gaugeData τ Q p ε
          (fun a => (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis (i a)) t u)
        (interiorDomain ε) :=
  QuantisationTheory.BVBFV.hiddenFace_converges c hQ hp ε i

/-- At a gauge fixing only the connected collapsing graphs, those that can be whole components of a
graph, have to be checked: the others never have a face. -/
theorem hiddenFacesVanishBeyondTwo_iff_connected {m : ℕ} {P : PolarisedManifold m}
    {gf : GaugeFixing P} (c : ResidualBases gf) {κ : Type} [Fintype κ] [DecidableEq κ]
    (W : Interaction m P.M κ) :
    HiddenFacesVanishBeyondTwo W c.gaugeData ↔
      ∀ (j : ℕ) (w : List (κ ⊕ κ)) (x : P.M), (𝓡∂ (m + 1)).IsInteriorPoint x →
        ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (m + 1)))
          (E : Fin (j + 3) → Fin (j + 3) → ℕ) (place : Fin w.length → Fin (j + 3)),
          (SimpleGraph.fromRel fun u u' => E u u' ≠ 0).Connected →
            collapsedGraphTotal W c.gaugeData (j + 1) E w place x v = 0 := by
  refine ⟨fun h j w x hx q v E p _ => h j w x hx q v E p, fun h j w x hx q v E p => ?_⟩
  classical
  by_cases hc : (SimpleGraph.fromRel fun u u' => E u u' ≠ 0).Connected
  · exact h j w x hx q v E p hc
  obtain ⟨a, b, hab⟩ : ∃ a b, ¬ (SimpleGraph.fromRel fun u u' => E u u' ≠ 0).Reachable a b := by
    by_contra hall
    push Not at hall
    exact hc (SimpleGraph.Connected.mk hall)
  refine QuantisationTheory.BVBFV.collapsedGraphTotal_eq_zero_of_cut gf.isPropagator.1 E
    (fun u => decide ((SimpleGraph.fromRel fun u u' => E u u' ≠ 0).Reachable a u)) (fun u u' hu => ?_)
    ⟨a, b, by simp [hab]⟩ w p hx v
  by_cases he : u = u'
  · subst he; rfl
  have hadj : (SimpleGraph.fromRel fun u u' => E u u' ≠ 0).Adj u u' :=
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨he, Or.inl hu⟩
  exact decide_eq_decide.2 ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩

/-- For a gauge fixing in dimension `d = n + 1 ≥ 2` the condition is what the master equation
gives: it holds for every interaction that satisfies it if `d` is even, and for odd `d` if the
interaction is unimodular too. -/
theorem twoVertexFacesVanish_of_masterEquation {m : ℕ} {P : PolarisedManifold m}
    {gf : GaugeFixing P} (c : ResidualBases gf) {κ : Type} [Fintype κ] [DecidableEq κ]
    (W : Interaction m P.M κ) (hm : 1 ≤ m) (hcme : W.SatisfiesCME) :
    (Odd m → TwoVertexFacesVanish W c.gaugeData) ∧
      (W.IsUnimodular → TwoVertexFacesVanish W c.gaugeData) :=
  ⟨fun h => QuantisationTheory.BVBFV.twoVertexFacesVanish_gaugeData hm c hcme
      fun he => absurd he (Nat.not_even_iff_odd.2 h),
    fun hW => QuantisationTheory.BVBFV.twoVertexFacesVanish_gaugeData hm c hcme fun _ => hW⟩

/-- For `d = 1` the condition is one of its own: an interaction with the master equation,
unimodularity and both assumptions has a state for which the modified master equation fails. -/
theorem exists_not_solvesModifiedQME_one :
    ∃ (P : PolarisedManifold 0) (gf : GaugeFixing P) (c : ResidualBases gf)
      (W : Interaction 0 P.M (Fin 6)), W.SatisfiesCME ∧ W.IsUnimodular ∧
        ShortLoopsContributeZero W c.gaugeData ∧
        HiddenFacesVanishBeyondTwo W c.gaugeData ∧
        ¬ QuantisationTheory.BVBFV.SolvesModifiedQME W c
          (feynmanState W c.gaugeData P.orientation P.boundaryOrientation) := by
  obtain ⟨P, gf, c, W, h1, h2, h3, h4, h5⟩ :=
    QuantisationTheory.BVBFV.TwoVertexNeeded.exists_not_solvesModifiedQME
  exact ⟨P, gf, c, W, h1, h2, h3,
    QuantisationTheory.BVBFV.hiddenFacesVanishBeyondTwo_of_integral h4, h5⟩

/-- For `d = 3` unimodularity is needed for it: a non-unimodular interaction on the three-torus
with the master equation and both assumptions has a state for which the equation fails. -/
theorem exists_not_solvesModifiedQME_three :
    ∃ (P : PolarisedManifold 2) (gf : GaugeFixing P) (c : ResidualBases gf)
      (W : Interaction 2 P.M (Fin 2)), W.SatisfiesCME ∧ ¬ W.IsUnimodular ∧
        ShortLoopsContributeZero W c.gaugeData ∧
        HiddenFacesVanishBeyondTwo W c.gaugeData ∧
        ¬ QuantisationTheory.BVBFV.SolvesModifiedQME W c
          (feynmanState W c.gaugeData P.orientation P.boundaryOrientation) := by
  obtain ⟨P, gf, c, W, h1, h2, h3, h4, h5⟩ :=
    QuantisationTheory.BVBFV.TwoVertexThree.exists_not_solvesModifiedQME
  exact ⟨P, gf, c, W, h1, h2, h3,
    QuantisationTheory.BVBFV.hiddenFacesVanishBeyondTwo_of_integral h4, h5⟩

/-- BF theory of a unimodular Lie algebra satisfies the hypotheses of the master equation for
every gauge fixing, and on the interval there is one with coordinates on the residual fields. -/
theorem bf_hypotheses {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤]
    [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤)
    (h : ∀ u : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 u) = 0) :
    (∀ {m : ℕ} {P : PolarisedManifold m} {gf : GaugeFixing P} (c : ResidualBases gf),
      (Interaction.bf m P.M b).SatisfiesCME ∧ (Interaction.bf m P.M b).IsUnimodular ∧
        ShortLoopsContributeZero (Interaction.bf m P.M b) c.gaugeData ∧
        HiddenFacesVanishBeyondTwo (Interaction.bf m P.M b) c.gaugeData ∧
        TwoVertexFacesVanish (Interaction.bf m P.M b) c.gaugeData) ∧
      ∃ (P : PolarisedManifold 0) (gf : GaugeFixing P), Nonempty (ResidualBases gf) :=
  ⟨fun {_ _ gf} c => ⟨satisfiesCME_bf b, isUnimodular_bf b h,
      shortLoopsContributeZero_of_isUnimodular _ _ (isUnimodular_bf b h),
      QuantisationTheory.BVBFV.hiddenFacesVanishBeyondTwo_bf c b,
      (QuantisationTheory.BVBFV.twoVertexFacesVanish_iff gf.isPropagator.1 (satisfiesCME_bf b)).2
        (hiddenFacesVanish_bf_gaugeData c b 0)⟩,
    ⟨_, _, ⟨FeynmanDataSanity.intervalBases⟩⟩⟩

end

end BVBFV
