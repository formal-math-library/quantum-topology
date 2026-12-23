/-
A propagator on the half line that jumps at the boundary point only.
-/
import Canon.FieldTheory.BVBFV.Collapse.Sanity

/-!
# A face at the boundary point

On the half line take a propagator that is zero, save from the boundary point to its right.  Where
two vertices collapse in the interior nothing is left, whatever joins them.

This file contains an example and lemmas only.
-/

noncomputable section

namespace BVBFV.EndpointExample

open scoped Manifold ContDiff
open MeasureTheory CollapseSanity

/-- Data on the half line whose propagator leads from the boundary point to its right only. -/
@[reducible] def endpointData : GaugeData 0 Ray Dot where
  incl := fun _ => 0
  aPart := Set.univ
  Res := Empty
  deg r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  eta p := ContinuousAlternatingMap.constOfIsEmpty ℝ
    (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) (Fin 0)
    (if p.1.1 0 = 0 ∧ 0 < p.2.1 0 then 1 else 0)

variable {τ : Fin (0 + 2) → chainInteraction.Monomial}
  (Q : HalfEdge chainInteraction endpointData τ [] →
    Option (HalfEdge chainInteraction endpointData τ []))

/-- Away from the boundary point the factors do not depend on the places of the vertices. -/
theorem internalFactors_eq {p : Fin (0 + 2) → Ray} (hp : ∀ i, 0 < (p i).1 0) (y : Fin 0 → Dot) :
    internalFactors chainInteraction endpointData τ [] Q p y =
      internalFactors chainInteraction endpointData τ [] Q (fun _ => onePoint) y := by
  have heta : ∀ {p : Fin (0 + 2) → Ray}, (∀ i, 0 < (p i).1 0) → ∀ h h' : HalfEdge
      chainInteraction endpointData τ [], h.edgeForm p y h' = ⟨0, 0⟩ := by
    rintro p hp (⟨i, a⟩ | ⟨b, -⟩) h'
    · refine Sigma.ext rfl (heq_of_eq ?_)
      ext z
      exact if_neg fun h => (hp i).ne' h.1
    · exact Fin.elim0 (show Fin 0 from b)
  refine congrArg₂ (· ++ ·) rfl (List.filterMap_congr fun h _ => ?_)
  rcases Q h with _ | h'
  · rfl
  · cases h.field
    · exact congrArg (fun f => some (f, none))
        ((heta hp h h').trans (heta (fun _ => zero_lt_one) h h').symm)
    · rfl

/-- Near an interior point the two sides of the collapse have the same integrand. -/
theorem hiddenFaceIntegral_eq_zero {x : Ray} (hx : 0 < x.1 0) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) :
    hiddenFaceIntegral chainInteraction endpointData τ Q x v = 0 := by
  have hdeg : ∀ (y : Fin 0 → Dot), ∀ f ∈ internalFactors chainInteraction endpointData τ [] Q
      (fun _ => onePoint) y, f.1.1 = 0 := by
    intro y g hg
    rcases List.mem_append.1 hg with hg | hg
    · rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨v', -, rfl⟩ := List.mem_map.1 hg; rfl
      · obtain ⟨b, -, -⟩ := List.mem_map.1 hg; exact Fin.elim0 (show Fin 0 from b)
    · obtain ⟨h, -, hh⟩ := List.mem_filterMap.1 hg
      split at hh
      · obtain rfl := Option.some.inj hh; rfl
      · exact absurd hh (by simp)
  have hpos : ∀ {ε t : ℝ}, (ε = 1 ∨ ε = -1) → t ∈ Set.Ioo 0 (x.1 0) →
      ∀ (u : ConfigurationVector 0 0 1) i, 0 < (interiorPoints x ε t (0, u) i).1 0 := by
    intro ε t hε ht u i
    have h : 0 < (x.1 + 0 + t • interiorRelative ε u i) 0 := by
      simp only [add_zero, PiLp.add_apply, PiLp.smul_apply, interiorRelative_apply, smul_eq_mul]
      split_ifs
      · simpa using hx
      · rcases hε with rfl | rfl <;> linarith [ht.1, ht.2]
    have e : interiorPoints x ε t (0, u) i =
        (𝓡∂ (0 + 1)).symm (x.1 + 0 + t • interiorRelative ε u i) := by
      simp [interiorPoints, extChartAt, chartAt_self_eq]
    rw [e, symm_apply_zero h.le]
    exact h
  have hlim : ∀ u, Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun t =>
        hiddenFaceIntegrand chainInteraction endpointData τ Q x 1 v t u) =
      Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t =>
        hiddenFaceIntegrand chainInteraction endpointData τ Q x (-1) v t u := by
    refine fun u => congrArg Filter.lim (Filter.map_congr ?_)
    filter_upwards [Ioo_mem_nhdsGT hx] with t ht
    refine congrArg (wedgeValue · _) ((congrArg (List.map _)
      (internalFactors_eq Q (hpos (Or.inl rfl) ht u) _)).trans
      ((List.map_congr_left fun f hf => ?_).trans (congrArg (List.map _)
      (internalFactors_eq Q (hpos (Or.inr rfl) ht u) _)).symm))
    obtain ⟨⟨d, α⟩, o⟩ := f
    obtain rfl : d = 0 := hdeg _ _ hf
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext z
    exact congrArg α (Subsingleton.elim _ _)
  have hc : ∀ {ε : ℝ} (f : ConfigurationVector 0 0 1 → ℝ), ε ≠ 0 →
      ∫ u in interiorDomain ε, f u = f 0 := fun {ε} f hε => by
    rw [show f = fun _ => f 0 from funext fun u => congrArg f (Subsingleton.elim _ _),
      setIntegral_const, volume_interiorDomain ε hε, one_smul]
  rw [hiddenFaceIntegral, hc _ one_ne_zero, hc _ (by norm_num), hlim, sub_self]

end BVBFV.EndpointExample

end
