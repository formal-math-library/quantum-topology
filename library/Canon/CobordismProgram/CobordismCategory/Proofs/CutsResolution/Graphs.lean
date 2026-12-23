import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.Stabilise

/-!
# The graphs of smooth families with cuts

A smooth family of long manifolds with values and chains of regular cuts gives a structured long
family in `ℝ^∞ × ℝ` with smooth cuts, any two of which are everywhere equal or everywhere
different and each of which is regular on the graph.  Every such structured family with cuts
in one euclidean space comes from exactly one smooth family at each large stage, and adding a
last coordinate does not change it.

## Main results

* `CobordismProgram.CutsResolution.eq_or_ne_of_isSmoothCuts`
* `CobordismProgram.CutsResolution.regular_valueGraph_of_isSmoothCuts`
* `CobordismProgram.CutsResolution.exists_isSmoothCuts_of_isBoundedFamily`
* `CobordismProgram.CutsResolution.isSmoothCuts_ext`
-/

open Set Filter Bundle HigherBord CobordismProgram.Submanifolds

noncomputable section

namespace CobordismProgram.CutsResolution

open Smoothing Stages

variable {d l p q : ℕ} {X : Type} [TopologicalSpace X]
  {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- Two cuts of a smooth family are everywhere equal or everywhere different. -/
theorem eq_or_ne_of_isSmoothCuts {D : FieldKind (EuclideanSpace ℝ (Fin (q + 1)))}
    {v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member D} (hv : IsSmoothCuts D d p v)
    (i j : Fin (p + 1)) :
    (∀ s, (v s).1 i = (v s).1 j) ∨ ∀ s, (v s).1 i ≠ (v s).1 j := by
  have : PreconnectedSpace (ExtSimplex l) :=
    (ExtSimplex.chart l).symm.surjective.denseRange.preconnectedSpace
      (ExtSimplex.chart l).symm.continuous
  rcases isClopen_iff.1 ⟨isClosed_eq ((continuous_apply i).comp hv.1.1)
      ((continuous_apply j).comp hv.1.1), hv.1.2.1 i j⟩ with h | h
  · exact Or.inr fun s hs ↦ (Set.ext_iff.1 h s).1 hs
  · exact Or.inl fun s ↦ (Set.ext_iff.1 h s).2 trivial

/-- The cuts of a smooth family are regular on its graph. -/
theorem regular_valueGraph_of_isSmoothCuts
    {v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member (kind θ (q + 1))}
    (hv : IsSmoothCuts (kind θ (q + 1)) d p v) (i : Fin (p + 1))
    {z : GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l}
    (hz : z ∈ valueGraph fun s ↦ (v s).2) (hzi : z.1.1.2.1 0 = (v z.1.1.2.2).1 i) :
    ∃ z' ∈ valueGraph (fun s ↦ (v s).2), z'.1.1 = z.1.1 ∧ z'.1.2.2 0 ≠ 0 :=
  (isRegularAt_iff_valueGraph (v := fun s ↦ (v s).2) hv.1.2.2.2.1 _ _).1
    ((hv.1.2.2.1 z.1.1.2.2).2 i) z hz rfl hzi

/-- Every structured long family in one euclidean space with smooth regular cuts comes from a
smooth family at each large stage. -/
theorem exists_isSmoothCuts_of_isBoundedFamily
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l)}
    (hG : IsBoundedFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d G)
    {a : Fin (p + 1) → ExtSimplex l → ℝ} (ha : ∀ i, ExtSimplex.IsSmooth (a i))
    (hmono : ∀ s, Monotone fun i ↦ a i s)
    (heq : ∀ i j, (∀ s, a i s = a j s) ∨ ∀ s, a i s ≠ a j s)
    (hreg : ∀ i, ∀ z ∈ G, z.1.1.2.1 0 = a i z.1.1.2.2 →
      ∃ z' ∈ G, z'.1.1 = z.1.1 ∧ z'.1.2.2 0 ≠ 0) :
    ∃ q₀, ∀ q, q₀ ≤ q → ∃ v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member (kind θ (q + 1)),
      IsSmoothCuts (kind θ (q + 1)) d p v ∧ (∀ s i, (v s).1 i = a i s) ∧
        valueGraph (fun s ↦ (v s).2) = G := by
  obtain ⟨q₀, h⟩ := exists_valueGraph_eq_of_isBoundedFamily hG
  refine ⟨q₀, fun q hq ↦ ?_⟩
  obtain ⟨μ, hμ, hμG⟩ := h q hq
  refine ⟨fun s ↦ (fun i ↦ a i s, μ s), ⟨⟨continuous_pi fun i ↦ continuous_of_isSmooth (ha i),
    fun i j ↦ ?_, fun s ↦ ⟨hmono s, fun i ↦ ?_⟩, hμ.1.1⟩, ha, hμ.2⟩, fun _ _ ↦ rfl, hμG⟩
  · rcases heq i j with h | h
    · convert isOpen_univ using 1
      exact eq_univ_of_forall h
    · convert isOpen_empty using 1
      exact eq_empty_of_forall_notMem h
  · refine (isRegularAt_iff_valueGraph hμ.1.1.1 _ _).2 fun z hz hs hb ↦ ?_
    rw [hμG] at hz ⊢
    exact hreg i z hz ((show z.1.1.2.1 0 = a i s from hb).trans (by rw [hs]))

/-- A smooth family with cuts is determined by its cuts and its graph. -/
theorem isSmoothCuts_ext {v v' : ExtSimplex l → (Fin (p + 1) → ℝ) × Member (kind θ (q + 1))}
    (hv : IsSmoothCuts (kind θ (q + 1)) d p v) (hv' : IsSmoothCuts (kind θ (q + 1)) d p v')
    (hcuts : ∀ s, (v s).1 = (v' s).1)
    (hgraph : valueGraph (fun s ↦ (v s).2) = valueGraph fun s ↦ (v' s).2) : v = v' :=
  funext fun s ↦ Prod.ext (hcuts s)
    (congrFun (valueGraph_inj hv.1.2.2.2.1 hv'.1.2.2.2.1 hgraph) s)

end CobordismProgram.CutsResolution
