/-
The graded quotients of the Y-filtration read in the Y-reduction of the LMO invariant.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.SurgeryMap
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.YFiltration

/-!
# The graded quotients of the Y-filtration

A section of the values on the graded quotient of step `k` shows that the part of internal degree
`k` of the Y-reduction carries step `k` onto the diagrams without struts of that degree, with
step `k + 1` as the kernel.

## Main results

* `FiniteTypeFoundations.gradedQuotient_of_section`.
-/

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- **The graded quotient from a section of the values.** -/
theorem gradedQuotient_of_section {M₀ : LagrangianClass g f}
    (z : yGraphClass M₀ → topSubstantial ℚ g f)
    (A : Matrix (Fin g ⊕ Fin f) (Fin g ⊕ Fin f) ℚ) (k : ℕ)
    (h1 : ∀ x ∈ yFiltration M₀ (k + 1), zMap z x ∈ JacobiSeries.iFilter ℚ _ (k + 1))
    (S : strutless g f k →ₗ[ℚ] (yGraphClass M₀ →₀ ℚ))
    (hSk : LinearMap.range S ≤ yFiltration M₀ k)
    (hS : yFiltration M₀ k ≤ LinearMap.range S ⊔ yFiltration M₀ (k + 1))
    (hz : ∀ d, zMap z (S d) - JacobiSeries.expStruts ℚ A * d.1 ∈
      JacobiSeries.iFilter ℚ _ (k + 1)) :
    IsDegreeLE (yGraphClass M₀) k
        (fun c => JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin f) k
          (JacobiSeries.yPart ℚ (Fin g ⊕ Fin f) (z c).1)) ∧
      (∀ x ∈ yFiltration M₀ k,
        Finsupp.linearCombination ℚ (fun c => JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin f) k
            (JacobiSeries.yPart ℚ (Fin g ⊕ Fin f) (z c).1)) x = 0 ↔
          x ∈ yFiltration M₀ (k + 1)) ∧
      (yFiltration M₀ k).map
          (Finsupp.linearCombination ℚ fun c => JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin f) k
            (JacobiSeries.yPart ℚ (Fin g ⊕ Fin f) (z c).1)) =
        LinearMap.range ((JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin f) k).comp
          (JacobiSeries.yPart ℚ (Fin g ⊕ Fin f))) := by
  set C := Fin g ⊕ Fin f
  set L := Finsupp.linearCombination ℚ fun c => JacobiSeries.iDegreePart ℚ C k
    (JacobiSeries.yPart ℚ C (z c).1) with hL
  have hLe : L = ((JacobiSeries.iDegreePart ℚ C k).comp (JacobiSeries.yPart ℚ C)).comp
      (zMap z) := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    simp [hL, zMap]
  have hhigh : ∀ r ∈ JacobiSeries.iFilter ℚ C (k + 1),
      JacobiSeries.iDegreePart ℚ C k (JacobiSeries.yPart ℚ C r) = 0 := fun r hr => by
    rw [← JacobiSeries.yPart_iDegreePart,
      JacobiSeries.iDegreePart_eq_zero (Nat.lt_succ_self k) hr, map_zero]
  have hnext : ∀ x ∈ yFiltration M₀ (k + 1), L x = 0 := fun x hx => by
    rw [hLe]
    exact hhigh _ (h1 x hx)
  have hd : ∀ d : strutless g f k, L (S d) = d.1 := fun d => by
    have e := hhigh _ (hz d)
    obtain ⟨a, ha⟩ := d.2
    have hy : JacobiSeries.yPart ℚ C d.1 = d.1 := by
      rw [← ha]
      refine GradedCompletion.ext fun n => ?_
      simp only [JacobiSeries.yPart, LinearMap.comp_apply, GradedCompletion.component_mapL,
        DiagramSpace.keep_keep_self]
    rw [map_sub, map_sub, sub_eq_zero, JacobiSeries.yPart_expStruts_mul, hy,
      iDegreePart_of_mem_strutless d.2] at e
    rw [hLe]
    exact e
  have hsplit : ∀ x ∈ yFiltration M₀ k, ∃ d : strutless g f k,
      L x = d.1 ∧ (d = 0 → x ∈ yFiltration M₀ (k + 1)) := fun x hx => by
    obtain ⟨_, ⟨d, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp (hS hx)
    refine ⟨d, by rw [map_add, hd, hnext y hy, add_zero], fun h => ?_⟩
    rw [h, map_zero, zero_add]
    exact hy
  have hrange : LinearMap.range ((JacobiSeries.iDegreePart ℚ C k).comp
      (JacobiSeries.yPart ℚ C)) = strutless g f k :=
    congrArg LinearMap.range (LinearMap.ext fun a => (JacobiSeries.yPart_iDegreePart k a).symm)
  refine ⟨?_, fun x hx => ⟨fun h => ?_, hnext x⟩, ?_⟩
  · intro c M hM P G U κ R W hG hU hR
    have h := hnext _ (Submodule.subset_span ⟨c, M, hM, P, G, U, κ, R, W, hG, hU, hR, rfl⟩)
    rw [map_sum] at h
    refine (Finset.sum_congr rfl fun p _ => ?_).trans h
    rw [map_smul, hL, Finsupp.linearCombination_single, one_smul, ← Int.cast_smul_eq_zsmul ℚ]
    norm_num
    rfl
  · obtain ⟨d, hxd, hd0⟩ := hsplit x hx
    exact hd0 (Subtype.ext (hxd.symm.trans h))
  · rw [hrange]
    refine le_antisymm ?_ fun d h => ⟨S ⟨d, h⟩, hSk ⟨_, rfl⟩, hd ⟨d, h⟩⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨d, hxd, -⟩ := hsplit x hx
    exact hxd ▸ d.2

end FiniteTypeFoundations

end
