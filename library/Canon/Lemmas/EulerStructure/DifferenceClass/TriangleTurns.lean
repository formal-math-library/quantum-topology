/-
Two maps of a triangle to three-space without zeros which agree on its sides.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.EulerStructure.DifferenceClass.CapClass

/-!
# Maps of a triangle which agree on its sides

Two maps of the standard triangle to `ℝ × ℂ` without zeros which agree on the sides form a map of a
sphere to a sphere, and the difference of the values of their cochains is its degree.  It is the
number of turns, round the sides, of the factor between lifts of the two maps to spinors, and it
does not change in a homotopy of the two maps.

## Main results

* `SpinorCocycle.cast_cochain_sub`: the difference in turns of the factor of lifts.
* `SpinorCocycle.cochain_sub_eq_of_homotopy`: the difference is invariant under homotopies.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSimplex PoleDegree EulerVect
  FloerAnalysis.SpinClass
open scoped Real

noncomputable section

namespace SpinorCocycle

/-- The standard triangle as a singular simplex of itself. -/
def idTriangle : (TopCat.toSSet.obj (TopCat.of (stdSimplex ℝ (Fin 3)))) _⦋2⦌ :=
  ofMap (ContinuousMap.id _)

/-- The value on a triangle is that of the map read on the standard triangle. -/
theorem cochain_eq_idTriangle {X : Type} [TopologicalSpace X] (G : C(X, ℝ × ℂ))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    cochain G σ = cochain (G.comp (toMap σ)) idTriangle := by
  rw [← cochain_comp, idTriangle, toMap_ofMap, ContinuousMap.comp_id, ofMap_toMap]

/-- The value of the cochain of a map with a lift, in turns of the lift over the sides. -/
theorem cast_cochain_idTriangle {p : C(stdSimplex ℝ (Fin 3), ℝ × ℂ)}
    {a : stdSimplex ℝ (Fin 3) → ℂ × ℂ} (h : IsLift p a univ) :
    (cochain p idTriangle : ℝ) =
      ∑ i : Fin 3, (-1) ^ (i : ℕ) * edgeTurn (p.comp (stdFace i)) (a ∘ stdFace i) := by
  rw [← singularCoboundary_liftCochain h fun _ => mem_univ _]
  show ((∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) •
    liftCochain p a ((TopCat.toSSet.obj (TopCat.of _)).δ i idTriangle) : ℤ) : ℝ) = _
  simp only [Fin.sum_univ_three, smul_eq_mul, Int.cast_add, Int.cast_mul,
    cast_liftCochain h fun _ => mem_univ _, realTurn, toMap_δ_eq, idTriangle, toMap_ofMap,
    ContinuousMap.id_comp]
  simp only [stdFace, ContinuousMap.coe_mk, stdSimplex.map_vertex,
    show (0 : Fin 3).succAbove 0 = 1 by decide, show (0 : Fin 3).succAbove 1 = 2 by decide,
    show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide,
    show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  ring

/-- Two maps of the triangle without zeros which agree on the sides: the difference of the values
is the number of turns of the factor of their lifts round the sides. -/
theorem cast_cochain_sub {p q : C(stdSimplex ℝ (Fin 3), ℝ × ℂ)}
    {a b : stdSimplex ℝ (Fin 3) → ℂ × ℂ} (ha : IsLift p a univ) (hb : IsLift q b univ)
    (h : ∀ t : stdSimplex ℝ (Fin 3), (∃ i, t i = 0) → p t = q t) :
    (cochain p idTriangle : ℝ) - cochain q idTriangle =
      ∑ i : Fin 3, (-1) ^ (i : ℕ) * logTurn
        (fun t => spinorFactor (b (stdFace i t)) (a (stdFace i t)))
          (stdSimplex.vertex 0) (stdSimplex.vertex 1) := by
  rw [cast_cochain_idTriangle ha, cast_cochain_idTriangle hb, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpq : p.comp (stdFace i) = q.comp (stdFace i) :=
    ContinuousMap.ext fun t => h _ ⟨i, stdFace_apply_self i t⟩
  have ha' : ∀ t, IsSpinor (q.comp (stdFace i) t) (a (stdFace i t)) ∧ a (stdFace i t) ≠ 0 :=
    fun t => hpq ▸ (ha.lifts _ (mem_univ _)).2
  rw [hpq, edgeTurn_of_factor (L := b ∘ stdFace i) (L' := a ∘ stdFace i)
    (fun t => (hb.lifts _ (mem_univ _)).1)
    ((continuousOn_univ.1 hb.continuousOn).comp (stdFace i).continuous)
    ((continuousOn_univ.1 ha.continuousOn).comp (stdFace i).continuous)
    (fun t => (hb.lifts _ (mem_univ _)).2) ha']
  simp only [Function.comp_apply]
  exact sub_eq_iff_eq_add'.2 (mul_add _ _ _)

/-- The difference of the values of two maps of the triangle which agree on the sides does not
change in a homotopy. -/
theorem cochain_sub_eq_of_homotopy {F F' : C(stdSimplex ℝ (Fin 3) × unitInterval, ℝ × ℂ)}
    (hF : ∀ z, F z ≠ 0) (hF' : ∀ z, F' z ≠ 0)
    (h : ∀ t : stdSimplex ℝ (Fin 3), (∃ i, t i = 0) → ∀ s, F (t, s) = F' (t, s))
    {p p' q q' : C(stdSimplex ℝ (Fin 3), ℝ × ℂ)} (hp : ∀ t, F (t, 0) = p t)
    (hp' : ∀ t, F' (t, 0) = p' t) (hq : ∀ t, F (t, 1) = q t) (hq' : ∀ t, F' (t, 1) = q' t) :
    cochain p idTriangle - cochain p' idTriangle =
      cochain q idTriangle - cochain q' idTriangle := by
  let S : Set (stdSimplex ℝ (Fin 3) × unitInterval) := {z | ∃ i, z.1 i = 0}
  obtain ⟨w, u, hu, hw⟩ := exists_boundary_eq_sub_of_homotopy S
    (ContinuousMap.id (stdSimplex ℝ (Fin 3) × unitInterval)) fun t ht _ => ht
  have hz : ∀ G : C(stdSimplex ℝ (Fin 3) × unitInterval, ℝ × ℂ), (∀ z, G z ≠ 0) →
      Finsupp.linearCombination ℤ (cochain G)
        (singularChainBoundary (stdSimplex ℝ (Fin 3) × unitInterval) 3 w) = 0 := fun G hG => by
    rw [← linearCombination_singularCoboundary_eq (R := ℤ), singularCoboundary_cochain_eq_zero G hG]
    simp
  have hu0 : Finsupp.linearCombination ℤ (cochain F) u =
      Finsupp.linearCombination ℤ (cochain F') u := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finset.sum_congr rfl fun σ hσ => congrArg _ (cochain_congr fun t => ?_)
    exact h _ ((mem_singularChainsIn_iff u).1 hu σ hσ t) _
  have e := (hz F hF).trans (hz F' hF').symm
  rw [hw] at e
  simp only [map_sub, hu0, Finsupp.linearCombination_single, one_smul, ContinuousMap.id_comp] at e
  have hc : ∀ (G : C(stdSimplex ℝ (Fin 3) × unitInterval, ℝ × ℂ)) (s : unitInterval)
      (r : C(stdSimplex ℝ (Fin 3), ℝ × ℂ)), (∀ t, G (t, s) = r t) →
      cochain G (ofMap ⟨fun t => (t, s), by fun_prop⟩) = cochain r idTriangle := fun G s r hr => by
    rw [cochain_eq_idTriangle, toMap_ofMap]
    exact congrArg (cochain · idTriangle) (ContinuousMap.ext hr)
  rw [hc F 1 q hq, hc F 0 p hp, hc F' 1 q' hq', hc F' 0 p' hp'] at e
  linarith

end SpinorCocycle
