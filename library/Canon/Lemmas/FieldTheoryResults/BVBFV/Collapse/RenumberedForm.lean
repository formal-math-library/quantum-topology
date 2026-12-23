/-
The forms of collapsing subgraphs with their bulk vertices renumbered.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Renumber
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.RenumberedGraph
import Canon.Lemmas.FieldTheoryResults.BVBFV.CollapseValue
import Canon.Lemmas.FieldTheoryResults.BVBFV.LetterPermutation
import Canon.FieldTheoryResults.BVBFV.BoundaryOperator

/-!
# The form of a collapsing subgraph does not depend on the numbers of its bulk vertices

The first bulk vertex of a collapsing subgraph fixes the scale of the relative positions.  Another
numbering of the bulk vertices changes the form of the subgraph only by the sign of the new order of
its leaves, which a functional of the composite fields takes back.  So the perturbation of the
boundary operator is a sum over isomorphism classes of subgraphs, each divided by the number of its
automorphisms.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.collapseForm_renumber`: **the form of a renumbered subgraph.**
* `FieldTheoryResults.BVBFV.ResidualSpace.perturbationOperator_eq_sum_isomorphismClasses`: **the sum over
  isomorphism classes.**
-/

open Function MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV Supplements

variable {n : ℕ} {ι : Type} {P : PolarisedManifold n} {V : BFLikeTheory n P.M (1 : ι → ℤ)}
  {inA : Bool} {k m : ℕ} {I : Fin m → List ι}

namespace ResidualSpace

/-- **Renumbering the bulk vertices of a collapsing subgraph** changes its form by the sign of the
new order of the leaves alone. -/
theorem collapseForm_renumber (W : ResidualSpace P) (Γ : CollapsingGraph V inA k I)
    (p : Equiv.Perm (Fin (k + 1))) (y : P.N)
    (w : Fin Γ.formDegree → EuclideanSpace ℝ (Fin n)) :
    W.collapseForm (Γ.renumber p) y (w ∘ Fin.cast (Γ.formDegree_renumber p)) =
      ((Γ.leafSign p : ℤ) : ℝ) * W.collapseForm Γ y w := by
  by_cases hy : y ∈ (bif inA then P.aPart else P.aPartᶜ)
  · refine (W.collapseForm_apply _ hy _).trans (Eq.trans ?_
      (congrArg (_ * ·) (W.collapseForm_apply Γ hy w)).symm)
    let E := Γ.edges.map fun e => (e.1.vertex, e.2.vertex)
    have h1 : ∀ u, signValue (Γ.renumber p).sign * wedgeValue (W.collapseFactors (Γ.renumber p) y u)
        (Fin.append (fun i => ((w ∘ Fin.cast (Γ.formDegree_renumber p)) i, 0))
          fun i => (0, relativeFrame i)) =
        signValue (Equiv.Perm.sign p ^ (n + 1) * Γ.leafSign p * Γ.sign) *
          fibreContraction Γ.formDegree relativeFrame
            (W.edgeFactors (fun v => V.coeff (Γ.monomial v))
              (E.map (Prod.map (Sum.map p.symm id) (Sum.map p.symm id))) y u) w := fun u => by
      have h2 := Γ.sign_mul_wedgeValue_renumber p
        (F := fun v => ⟨V.coeffDegree (Γ.monomial v),
          (show EuclideanSpace ℝ (Fin n) [⋀^Fin _]→L[ℝ] ℝ from
            Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (V.coeff (Γ.monomial v)) y)
            |>.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n k m))⟩)
        (fun _ => rfl) (G := fun e => ⟨n, W.limitingPropagator y (e.1.vertex.map p.symm id)
          (e.2.vertex.map p.symm id) u⟩) (fun _ => rfl)
        (Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i))
      have h3 : ∀ h : FeynmanGraph.HalfEdge V (Γ.renumber p).monomial fun b => (inA, I b),
          (oldHalfEdge p Γ.toFeynmanGraph h).vertex.map p.symm id = h.vertex := fun h => by
        rw [vertex_oldHalfEdge, Sum.map_map]
        simp
      simp only [h3] at h2
      have h4 : ∀ {N N' : ℕ} (h : N = N') (w : Fin N' → EuclideanSpace ℝ (Fin n)) l,
          wedgeValue l (Fin.append (fun i => ((w ∘ Fin.cast h) i, (0 : ConfigurationVector n k m)))
            fun i => (0, relativeFrame i)) =
          wedgeValue l (Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i)) := by
        rintro N _ rfl w l
        rfl
      rw [h4, fibreContraction_apply, edgeFactors, List.map_map, List.map_map]
      exact h2
    have h5 := setIntegral_edgeFactors_map (W := W) (fun v => V.isSmooth (Γ.monomial v))
      Γ.edge_ends y w p.symm
    have h6 := integral_congr_ae (ae_of_all (volume.restrict (relativeDomain m)) h1)
    rw [integral_const_mul, integral_const_mul, h5] at h6
    simp only [fibreContraction_apply, ← collapseFactors_eq_edgeFactors] at h6
    have h7 : signValue (Equiv.Perm.sign p ^ (n + 1)) *
        ((Equiv.Perm.sign p.symm : ℤ) : ℝ) ^ (n + 1) = 1 := by
      rw [Equiv.Perm.sign_symm, signValue, Units.val_pow_eq_pow_val, Int.cast_pow, ← mul_pow,
        ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_pow]
    have h8 : ∀ a b c r s x : ℝ, s * r = 1 → s * a * b * (r * x) * c = a * (b * c * x) :=
      fun a b c r s x h => by linear_combination a * b * c * x * h
    rw [signValue_mul, signValue_mul] at h6
    exact (mul_right_comm _ _ _).trans ((congrArg (· * _) h6).trans (h8 _ _ _ _ _ _ h7))
  · rw [(W.collapseForm_mem_sideForms Γ).2 y hy,
      (W.collapseForm_mem_sideForms (Γ.renumber p)).2 y hy]
    exact (mul_zero _).symm

/-- The form of a renumbered subgraph on its part of the boundary. -/
theorem sideForm_renumber (W : ResidualSpace P) (Γ : CollapsingGraph V inA k I)
    (p : Equiv.Perm (Fin (k + 1))) : ((1 : StateRing), W.sideForm (Γ.renumber p)) =
      scaleForm ((Γ.leafSign p : ℤ) : ℝ) (1, W.sideForm Γ) :=
  Prod.ext rfl (SideForm.ext_of_apply (Γ.formDegree_renumber p) (W.collapseForm_renumber Γ p))

variable {ρ : Type} {deg : ρ → ℕ}

/-- **The value of a functional after a collapse** does not depend on the numbers of the bulk
vertices of the subgraph. -/
theorem valueAtField_renumber (W : ResidualSpace P) (Γ : CollapsingGraph V inA k I)
    (p : Equiv.Perm (Fin (k + 1)))
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing)
    (hF' : IsLetterSymmetric F) (l rest : List (compositeSpace n P.N ι ρ P.aPart deg).Point) :
    valueAtField P.boundaryOrientation inA (Γ.renumber p).word
      (l.foldl timesField (1, W.sideForm (Γ.renumber p))) F rest =
    valueAtField P.boundaryOrientation inA Γ.word
      (l.foldl timesField (1, W.sideForm Γ)) F rest := by
  have h1 : ∀ i : ι ⊕ ι, fieldDegree n i = if i.isRight then (n : ℤ) - 1 else 1 := by
    rintro (i | i) <;> rfl
  have h2 : Γ.leafSign p =
      reorderingSign (fun _ => if inA then (n : ℤ) - 1 else 1) Γ.leaves (Γ.oldLeaves p) :=
    congrArg sortingSign (List.map_congr_left fun h hh => Prod.ext ((h1 _).trans (congrArg
      (if · = true then (n : ℤ) - 1 else 1)
        (Γ.field_leaf h (Option.isNone_iff_eq_none.1 (List.mem_filter.1 hh).2)))) rfl)
  rw [sideForm_renumber, foldl_timesField_scaleForm, Γ.word_renumber, h2]
  exact valueAtField_perm hF hF' _ _ (leaves_renumberGraph_perm p Γ.toFeynmanGraph)
    (Γ.nodup_halfEdges.filter _) _ _

theorem _root_.FieldTheoryResults.BVBFV.CollapsingGraph.weight_renumber (Γ : CollapsingGraph V inA k I)
    (p : Equiv.Perm (Fin (k + 1))) : (Γ.renumber p).weight = Γ.weight := by
  rw [CollapsingGraph.weight, CollapsingGraph.weight, Γ.loops_renumber, Γ.derivatives_renumber]

open Classical in
/-- **The perturbation of the boundary operator as a sum over isomorphism classes** of subgraphs,
each divided by the number of its automorphisms, on functionals that are symmetric in the letters of
the composite fields. -/
theorem perturbationOperator_eq_sum_isomorphismClasses (W : ResidualSpace P)
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing)
    (hF' : IsLetterSymmetric F) (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) :
    W.perturbationOperator V F l = PowerSeries.mk fun K => ∑ k ∈ Finset.range K,
      PowerSeries.coeff (K - (k + 1)) (∑ inA : Bool, ((splits StateRing l).map fun s =>
        if ∀ x ∈ s.1, ∃ c, x.1 = Sum.inr c ∧ c.1 = inA then
          ∑ c : Quotient (isomorphismSetoid fun Γ : CollapsingGraph V inA k
              fun b : Fin s.1.length => fieldWord (s.1.get b) => Γ.toFeynmanDiagram),
            (Nat.card (FeynmanDiagram.Iso c.out.toFeynmanDiagram c.out.toFeynmanDiagram) : ℂ)⁻¹ •
              ∑ Γ : CollapsingGraph V inA k fun b : Fin s.1.length => fieldWord (s.1.get b),
                Nat.card {φ : FeynmanDiagram.Iso c.out.toFeynmanDiagram Γ.toFeynmanDiagram //
                  φ.vertex = 1} • ((k + 1).factorial • Γ.weight * (s.2.2 *
                    valueAtField P.boundaryOrientation inA Γ.word
                      (s.1.foldl timesField (1, W.sideForm Γ)) F s.2.1))
        else 0).sum) := by
  refine congrArg PowerSeries.mk (funext fun K => Finset.sum_congr rfl fun k _ =>
    congrArg _ (Finset.sum_congr rfl fun inA _ => congrArg List.sum
      (List.map_congr_left fun s _ => if_congr Iff.rfl ?_ rfl)))
  have h := sum_eq_sum_isomorphismClasses (k := k + 1) (R := StateRing)
    (u := fun Γ : CollapsingGraph V inA k fun b : Fin s.1.length => fieldWord (s.1.get b) =>
      Γ.toFeynmanDiagram) (fun p Γ => Γ.renumber p) (fun _ _ => rfl)
    (fun Γ Γ' h => by
      obtain ⟨Γ, _⟩ := Γ
      obtain ⟨Γ', _⟩ := Γ'
      obtain rfl := toFeynmanDiagram_injective h
      rfl)
    (F := fun Γ => (k + 1).factorial • Γ.weight * (s.2.2 * valueAtField P.boundaryOrientation inA
      Γ.word (s.1.foldl timesField (1, W.sideForm Γ)) F s.2.1))
    (fun p Γ => by rw [Γ.weight_renumber, W.valueAtField_renumber Γ p hF hF'])
  refine Eq.trans ?_ h
  simp only [smul_mul_assoc]
  rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 (k + 1).factorial_ne_zero)]

end ResidualSpace

end FieldTheoryResults.BVBFV
