/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HS.SmallTranslateIso
import Canon.Lemmas.FloerAnalysis.HS.TranslateList

/-!
# The rigid triangles to the translate, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.HS.TranslateList`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Filter HeegaardFloer Manifold3
open scoped Manifold Topology

noncomputable section

namespace FarFloer.Based.HS

open FloerAnalysis FloerAnalysis.HS

/-- **The rigid triangles to the translate.**  They are the triangles of index zero in the classes
that vanish where a class with a triangle at the complex structure does. -/
theorem rigidTriangles_eq_of_translate {Q : MultiDiagram 4} (Δ : MultiAnalyticData Q)
    {E : Set Q.Surface} {θ'' : Q.Generator 1 3} {e : Q.Generator 0 1 ≃ Q.Generator 0 3}
    (htr : HasTranslateTriangles (Q.curve 0) (Q.curve 1) (Q.curve 3) (range Q.w) E θ''.1 e)
    {x : Q.Generator 0 1}
    {ψ₀ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 3)) x.1 θ''.1 (e x).1}
    {u₀ : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace Q.Surface Q.d)}
    (hu₀ : u₀ ∈ triangleModuli 𝓘(ℝ, Fin Q.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ₀)
    {D : Set Q.Surface} (hwD : range Q.w ⊆ D)
    (hDoff : ∀ p ∈ D,
      p ∉ circleSet (Q.curve 0) ∪ circleSet (Q.curve 1) ∪ circleSet (Q.curve 3))
    (hψ₀ : ∀ p ∈ D, IsTriangleMultiplicity p ψ₀ 0)
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    {T : ℝ} {K : ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K) :
    rigidTriangles (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3) Q.w K
        x.1 θ''.1 (e x).1 =
      {u | ∃ ψ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
          (torus (range ∘ Q.curve 3)) x.1 θ''.1 (e x).1,
        (∀ p ∈ D, IsTriangleMultiplicity p ψ 0) ∧
        (∀ μ, IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3) ψ μ ↔
          μ = 0) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin Q.d → ℂ) K ψ} := by
  have hoff : ∀ p ∈ D, ∀ {i : Fin 4}, i = 0 ∨ i = 1 ∨ i = 3 → p ∉ circleSet (Q.curve i) := by
    rintro p hp i (rfl | rfl | rfl) hm
    exacts [hDoff p hp (Or.inl (Or.inl hm)), hDoff p hp (Or.inl (Or.inr hm)),
      hDoff p hp (Or.inr hm)]
  obtain ⟨f₀, hf₀, hnn₀, hm₀⟩ := exists_nonneg_isTriangleDomain (B := univ) (V := univ)
    (Q.isCurveFamily_curve 0) (Q.isCurveFamily_curve 1) (Q.isCurveFamily_curve 3)
    isOpen_univ (subset_univ _) (fun _ _ _ _ v => rfl)
    (fun p hp => ⟨p, mem_connectedComponentIn hp, trivial⟩) hu₀
  have hzero : ∀ p ∈ D, f₀ p = 0 := fun p hp =>
    ((hm₀ p (hoff p hp (by simp)) (hoff p hp (by simp)) (hoff p hp (by simp)) 0).1
      (hψ₀ p hp)).symm
  ext u
  constructor
  · rintro ⟨ψ, hψ, hμ, hu⟩
    obtain ⟨f, hf, hfw, hnn, hm⟩ := exists_nonneg_domain_of_mem_moduli Δ hfam hψ hu
    refine ⟨ψ, fun p hp => ?_, hμ, hu⟩
    refine (hm p (hoff p hp (by simp)) (hoff p hp (by simp)) (hoff p hp (by simp)) 0).2 ?_
    rw [htr.unique x f f₀ hf hf₀ hfw (fun q hq => hzero q (hwD hq)) hnn hnn₀ p
      ⟨⟨trivial, fun h => h.elim (hoff p hp (by simp)) (hoff p hp (by simp))⟩,
        hoff p hp (by simp)⟩, hzero p hp]
  · rintro ⟨ψ, hψ, hμ, hu⟩
    refine ⟨ψ, fun i n => ⟨fun h => ?_, fun h => h ▸ hψ _ (hwD ⟨i, rfl⟩)⟩, hμ, hu⟩
    refine (existsUnique_isTriangleMultiplicity (fun k hk => ?_) (fun k hk => ?_)
      (fun k hk => ?_) ψ).unique h (hψ _ (hwD ⟨i, rfl⟩))
    all_goals exact hoff _ (hwD ⟨i, rfl⟩) (by simp) (mem_iUnion.2 ⟨k, hk⟩)

end FarFloer.Based.HS

end
