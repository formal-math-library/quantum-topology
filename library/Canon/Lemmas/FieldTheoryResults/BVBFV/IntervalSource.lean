/-
The perturbation of the boundary operator of the interval by a source.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interval
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalReduction

/-!
# A source on the interval with two `B`-ends

The monomial `A` with coefficient one collapses alone on the `B`-part only, and to first order
turns the values on one field into `-iħ` times their value at the field of the face.

## Main results

* `FieldTheoryResults.BVBFV.IntervalWitness.coeff_one_source`: the first order on the empty list.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.IntervalWitness

open scoped Manifold ContDiff
open Manifold Set

set_option maxSynthPendingDepth 3

open _root_.BVBFV IntervalModel

/-- The monomial `A` with coefficient one. -/
def source : Interaction 0 (interval ∅).M Unit where
  Monomial := Unit
  arity _ := 1
  field _ _ := Sum.inl ()
  coeffDegree _ := 0
  coeff _ x := ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ (0 + 1)) x) (Fin 0) 1
  degree_eq _ := by simp [fieldDegree]
  isSmooth _ := (isSmoothForm_constOfIsEmpty_iff _).2 contMDiff_const
  closed _ := extDeriv_constOfIsEmpty_const _

instance : Unique source.Monomial :=
  inferInstanceAs (Unique Unit)

variable {G : GaugeData 0 (interval ∅).M (interval ∅).N}

/-- The vertex alone collapses on the `B`-part, unjoined, and nowhere else. -/
theorem isCollapsedGraph_source_iff (inA : Bool)
    (J : HalfEdge source G (fun _ : Fin (0 + 1) => ()) [] →
      Option (HalfEdge source G (fun _ : Fin (0 + 1) => ()) [])) :
    IsCollapsedGraph source G (fun _ : Fin (0 + 1) => ()) [] inA J ↔
      inA = false ∧ J = fun _ => none := by
  have huniq : ∀ h : HalfEdge source G (fun _ : Fin (0 + 1) => ()) [],
      ∃ g, h = Sum.inl g ∧ g.1 = 0 := by
    rintro (g | ⟨b, _⟩)
    · exact ⟨g, rfl, Subsingleton.elim (α := Fin 1) _ _⟩
    · exact Fin.elim0 (show Fin 0 from b)
  constructor
  · rintro ⟨hj, he⟩
    have hnone : J = fun _ => none := funext fun h => by
      cases e : J h with
      | none => rfl
      | some h' =>
          obtain ⟨g, hg, hg0⟩ := huniq h
          obtain ⟨g', hg', hg0'⟩ := huniq h'
          exact absurd (hg0.trans hg0'.symm) ((hj h h' e).2.2 g g' hg hg')
    refine ⟨?_, hnone⟩
    cases inA with
    | false => rfl
    | true =>
        obtain ⟨i, hi⟩ := he (Sum.inl ⟨0, (⟨0, Nat.one_pos⟩ : Fin 1)⟩) (congrFun hnone _)
        simp [HalfEdge.field, source] at hi
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun h h' e => by simp at e, fun h _ => ⟨(), ?_⟩⟩
    obtain ⟨g, rfl, -⟩ := huniq h
    rfl

/-- A series on one field that does not depend on the field, collapsed. -/
theorem collapsedValue_one (hG : G.aPart = ∅) (oN : Manifold.Orientation (𝓡 0) (interval ∅).N)
    {J : List Unit} (hJ : J = [()]) {q : ℕ} (hq : q = 0)
    (σ : (y : (interval ∅).N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ)
    {F : List (G.variables Unit).Point → StateRing} {z : StateRing} (hF : ∀ x, F [x] = z) :
    collapsedValue G oN false J q σ F [] = z := by
  subst hJ hq
  have : DiscreteTopology (interval ∅).N := inferInstanceAs (DiscreteTopology Ends)
  have hσ : σ ∈ sideForms 0 (interval ∅).N G.aPartᶜ 0 := by
    refine ⟨?_, fun y hy => absurd (show y ∈ G.aPartᶜ by rw [hG]; exact fun h => h) hy⟩
    have he : σ = fun y =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) y) (Fin 0) (σ y ![]) :=
      funext fun y => ContinuousAlternatingMap.ext fun v =>
        congrArg (σ y) (Subsingleton.elim v ![])
    rw [he]
    exact (isSmoothForm_constOfIsEmpty_iff _).2 contMDiff_of_discreteTopology
  rw [collapsedValue, dif_pos (List.cons_ne_nil _ _)]
  erw [dif_pos hσ]
  exact hF _

set_option maxHeartbeats 1000000 in
-- the sums over the subgraphs are evaluated
/-- **The first order of `Ω_pert` of the source on no variables** is `-iħ` times the value on one
field. -/
theorem coeff_one_source (hG : G.aPart = ∅) (oN : Manifold.Orientation (𝓡 0) (interval ∅).N)
    {F : List (G.variables Unit).Point → StateRing} {z : StateRing} (hF : ∀ x, F [x] = z) :
    PowerSeries.coeff 1 (perturbativeBoundaryOperator source G oN F []) =
      hbarMonomial (-Complex.I) 1 * PowerSeries.coeff 0 z := by
  classical
  rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, Finset.sum_range_one]
  suffices h : collapseTerm source G oN 0 F [] = constantCoefficient (-Complex.I) 1 * z by
    rw [h, show 1 - (0 + 1) = 0 from rfl, constantCoefficient, PowerSeries.coeff_C_mul]
  rw [collapseTerm, Fintype.sum_bool]
  have hA : ∀ (inA : Bool) (g : Finset (Fin ([] : List (G.variables Unit).Point).length) →
      StateRing), (∑ A ∈ (Finset.univ : Finset (Fin
        ([] : List (G.variables Unit).Point).length)).powerset.filter (fun A =>
          ∀ a ∈ A, ∃ J, CompositeIndex.block?
            (([] : List (G.variables Unit).Point).get a).1 = some (inA, J)), g A) = g ∅ := by
    intro inA g
    refine (Finset.sum_eq_single ∅ (fun A _ hA => absurd
      (Finset.eq_empty_of_forall_notMem fun a _ => a.elim0) hA) fun h => absurd ?_ h)
    simp
  rw [hA true, hA false]
  dsimp only
  refine (congrArg₂ (· + ·)
    (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun J hJ => absurd
      (((isCollapsedGraph_source_iff true J).1 (Finset.mem_filter.1 hJ).2).1) Bool.noConfusion)
    ((Fintype.sum_unique _).trans (Finset.sum_eq_single_of_mem (fun _ => none) (Finset.mem_filter.2
      ⟨Finset.mem_univ _, (isCollapsedGraph_source_iff false _).2 ⟨rfl, rfl⟩⟩) fun J hJ hne =>
      absurd ((isCollapsedGraph_source_iff false J).1 (Finset.mem_filter.1 hJ).2).2 hne))).trans ?_
  rw [zero_add]
  refine congrArg₂ (· * ·) (congrArg₂ constantCoefficient ?_ ?_)
    (collapsedValue_one hG oN ?_ ?_ _ hF)
  rotate_left 2
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  rotate_left
  · with_unfolding_all rfl
  refine Eq.trans (b := (((0 + 1).factorial : ℂ))⁻¹ * ((-1 : ℤ) : ℂ) * Complex.I *
    Complex.I ^ (0 + 1) * 1 * ((-1) ^ (0 + 1) * Complex.I) ^ (0 : ℕ) *
    (blockConstant 0 false 1)⁻¹) ?_ ?_
  · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (· * _ * _)
      (congrArg (fun z : ℤ => _ * (z : ℂ)) ?_)) ?_) (congrArg (_ ^ ·) ?_)) (congrArg
        (fun m => (blockConstant 0 false m)⁻¹) ?_)
    · with_unfolding_all rfl
    · exact Finset.prod_eq_one fun b _ => Fin.elim0 (show Fin 0 from b)
    · with_unfolding_all rfl
    · with_unfolding_all rfl
  · simp [blockConstant]

end FieldTheoryResults.BVBFV.IntervalWitness

end
