/-
Charts of the links of the cusps of the truncated model.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CuspLink
import Canon.Lemmas.LowDimensionalTopology.Tower.ModelComplex
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Exists
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# Charts of the links

The truncated model in numbered coordinates is a complex of simplices in which each cusp link is a
subcomplex homeomorphic to a torus, so each link has flat coordinates with boundedly many pieces.

## Main results

* `LowDimensionalTopology.Tower.exists_modelComplex_charts`: the complex of the model with charts of the
  links.
-/

open Set Pointwise Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Diagram
open scoped MatrixGroups Classical

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The bound on the pieces of the chart of a link. -/
theorem linkChart_bound {t m : ℕ} (h : t ≤ 100 * (m + 1) ^ 8) :
    iteratedExp 8 (t + 10) ≤ iteratedExp 9 (8 * m + 10) := by
  rw [show 9 = 8 + 1 from rfl, iteratedExp_add, iteratedExp_succ 0, iteratedExp_zero]
  refine iteratedExp_mono_right 8 ((Nat.add_le_add_right h 10).trans ?_)
  have hm : (m + 1) ^ 8 ≤ 2 ^ (8 * m) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self 8
  have : 1 ≤ 2 ^ (8 * m) := Nat.one_le_two_pow
  rw [pow_add]
  norm_num
  omega

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {α β : Fin k → ℂ} {m l : Fin k → S.Γ} {o : UpperHalfSpace}
  {C : Set (Fin 4 → ℝ)} {q : Set S.Γ → Fin 4 → ℝ}

/-- **The complex of the truncated model with charts of the links.** -/
theorem exists_modelComplex_charts (hc : S.IsCuspCoordinates m l g α β)
    [Fintype (ChainOrbit (labels (distanceForm S.Γ o) '' C))]
    (h : IsDeveloped (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ o) timeForm futureCone C q)
    (hcusp : ∀ x ∈ C, x ∉ futureCone →
      ∃ i, ∃ γ : S.Γ, ∃ r : ℝ, x = r • lorentzRep γ.1 (cuspVector (g i))) :
    let M := Fintype.card (ChainOrbit (labels (distanceForm S.Γ o) '' C))
    ∃ (L : (ChainOrbit (labels (distanceForm S.Γ o) '' C) → ℝ) ≃L[ℝ] (Fin M → ℝ))
      (T : Finset (Finset (Fin M → ℝ))),
      T.card ≤ 100 * (M + 1) ^ 8 ∧
      (∀ x v, L x (Fintype.equivFin _ v) = x v) ∧
      (∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧ AffineIndependent ℝ ((↑) : s → Fin M → ℝ) ∧
        ∀ u ⊆ s, u.Nonempty → u ∈ T) ∧
      (∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (Fin M → ℝ)) ∩ convexHull ℝ (u : Set _) ⊆
        convexHull ℝ ((s : Set (Fin M → ℝ)) ∩ u)) ∧
      L '' truncatedModel (labels (distanceForm S.Γ o) '' C) =
        ⋃ s ∈ T, convexHull ℝ (s : Set (Fin M → ℝ)) ∧
      ∀ v, IsCuspVertex v →
        L '' cuspLink (chainComplex (labels (distanceForm S.Γ o) '' C)) v (1 / 2) =
          (⋃ s ∈ T.filter (fun s => ∀ y ∈ s, y (Fintype.equivFin _ v) = 1 / 2),
            convexHull ℝ (s : Set (Fin M → ℝ))) ∧
        ∃ c d, IsTorusChart (iteratedExp 9 (8 * M + 10))
          (L '' cuspLink (chainComplex (labels (distanceForm S.Γ o) '' C)) v (1 / 2)) c d := by
  intro M
  obtain ⟨L, T, hTc, hco, hT, hTi, himage, hlink⟩ := h.exists_modelComplex (by simp)
  refine ⟨L, T, hTc, hco, hT, hTi, himage, fun v hv => ⟨hlink v hv, ?_⟩⟩
  obtain ⟨e⟩ := exists_torus_cuspLink hc h hcusp v hv
  set F := T.filter (fun s => ∀ y ∈ s, y (Fintype.equivFin _ v) = 1 / 2)
  obtain ⟨c, d, hcd⟩ := exists_torusChart (F := F)
    (fun s hs => by
      obtain ⟨hsT, hhalf⟩ := Finset.mem_filter.1 hs
      obtain ⟨h1, h2, h3, h4⟩ := hT s hsT
      exact ⟨h1, h2, h3, fun u hu hne =>
        Finset.mem_filter.2 ⟨h4 u hu hne, fun y hy => hhalf y (hu hy)⟩⟩)
    (fun s hs u hu => hTi s (Finset.mem_filter.1 hs).1 u (Finset.mem_filter.1 hu).1)
    (hlink v hv) ⟨(L.toHomeomorph.image _).symm.trans e.symm⟩
  exact ⟨c, d, hcd.mono (linkChart_bound ((Finset.card_filter_le _ _).trans hTc))⟩

end LowDimensionalTopology.Tower
