/-
A probe for the map from boundary colours to symplectic Jacobi diagrams.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial
import Canon.FiniteTypeFoundations.SymplecticJacobi.Phi
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Probe
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The tripod `1⁻, 2⁺, 3⁺` as a series

Its image keeps the three colours and changes the sign, and the tripod on three independent
colours is not zero.
-/

noncomputable section

namespace FiniteTypeFoundations.TransportProbe

open Jacobi SymplecticJacobi SymplecticJacobi.Space

/-- The colours `1⁻, 2⁺, 3⁺`. -/
def cols : Fin 3 → Fin 3 ⊕ Fin 3 := ![Sum.inr 0, Sum.inl 1, Sum.inl 2]

/-- The tripod as a top-substantial series from `3` to `3`. -/
def series : TsA ℚ 3 3 :=
  ⟨GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ (Fin 3 ⊕ Fin 3)) 2
      ⟨DiagramSpace.of ℚ tripod cols, DiagramSpace.of_mem_degreePart _ _ (by simp)⟩, by
    refine JacobiSeries.mem_substantial.2 fun d => ?_
    rw [GradedCompletion.component_ofHomogeneous]
    split_ifs with h
    · subst h
      refine DiagramSpace.of_mem_substantialPart fun l l' hl => ?_
      obtain ⟨p, hp⟩ : ∃ p, tripod.pair (Sum.inr l) = Sum.inl p := tripod_legsOnVertices l
      rw [hp] at hl
      exact absurd hl Sum.inl_ne_inr
    · exact Submodule.zero_mem _⟩

variable {H : Type} [AddCommGroup H] [Module ℚ H]

/-- The image of the series in internal degree one. -/
theorem value (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (α β : Fin 3 → H) (h1 : ω (α 0) (β 1) = 0)
    (h2 : ω (α 0) (β 2) = 0) :
    (Series.chiInverseSPhi ω α β series.1 1 : SymplecticJacobi.Space H) =
      - ofFin tripod ![α 0, β 1, β 2] := by
  have hval : Space.chiInverseSPhi ω α β (DiagramSpace.of ℚ tripod cols) =
      - ofFin tripod ![α 0, β 1, β 2] := by
    rw [phi_of, Diagram.cls_fin, phiPoints, LinearMap.comp_apply, eulerSign_of, map_smul,
      Fintype.card_fin, ← Diagram.cls_fin, chiInverse_cls _ _ _ _ tripod_legsOnVertices,
      contraction_eq_ofSpace ω _ _ fun a b => ?_]
    · rw [Diagram.cls_fin, ofSpace_of, show (fun l => Sum.elim β α (cols l)) = ![α 0, β 1, β 2] by
        funext l; fin_cases l <;> rfl]
      norm_num
    · by_cases hr : minusBeforePlus cols a b
      · fin_cases a <;> fin_cases b <;> simp [minusBeforePlus, cols] at hr ⊢ <;> simp [h1, h2]
      · rw [precedingHalf_of_not hr, zero_mul]
  simp only [Series.chiInverseSPhi, JacobiSeries.iDegreePart]
  rw [Finset.sum_eq_single 2]
  · simp only [GradedCompletion.component, GradedCompletion.mapL, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
      LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]
    rw [show PowerSeries.coeff 2 (series.1 : PowerSeries (DiagramSpace ℚ (Fin 3 ⊕ Fin 3))) =
        DiagramSpace.of ℚ tripod cols from GradedCompletion.component_ofHomogeneous_self 2 _,
      DiagramSpace.keep_of, if_pos (by simp), hval]
  · intro d _ hd
    simp only [GradedCompletion.component, GradedCompletion.mapL, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
      LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]
    rw [show PowerSeries.coeff d (series.1 : PowerSeries (DiagramSpace ℚ (Fin 3 ⊕ Fin 3))) = 0 from
      (GradedCompletion.component_ofHomogeneous 2 d _).trans (if_neg hd)]
    simp
  · simp

/-- The tripod on colours with dual functionals has weight one. -/
theorem so3Weight_dual (φ : Fin 3 → H →ₗ[ℚ] ℚ) (v : Fin 3 → H)
    (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    so3Weight φ (ofFin tripod v) = 1 := by
  classical
  rw [so3Weight_ofFin _ _ tripod_legsOnVertices, Finset.sum_eq_single ![0, 1, 2]]
  · rw [Diagram.stateSum_eq_sum_comp (K := Fin 3) _ _ _
      (Sum.elim (fun p => p.2) id) (fun k => ⟨Sum.inr k, rfl⟩) (by decide),
      Finset.sum_eq_single ![0, 1, 2]]
    · simp [colourProduct, Fin.prod_univ_three, h, Diagram.vertexProd, epsilon,
        epsilonInt_zero_one_two]
    · intro x _ hx
      exact if_neg fun h => hx (funext h)
    · simp
  · intro a _ ha
    rw [mul_eq_zero]
    left
    obtain ⟨l, hl⟩ : ∃ l, a l ≠ ![0, 1, 2] l := by
      by_contra hne
      push Not at hne
      exact ha (funext hne)
    rw [colourProduct, Finset.prod_eq_zero (Finset.mem_univ l)]
    rw [h, if_neg]
    fin_cases l <;> simpa using hl
  · simp

end FiniteTypeFoundations.TransportProbe

end
