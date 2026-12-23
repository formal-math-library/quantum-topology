/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerApplications.Based.HS.TranslateList
import Canon.Lemmas.FloerApplications.Signs.Translate.Proofs.Counts

/-!
# One rigid triangle to each translate, for based diagrams

The results of
`Canon.Lemmas.FloerApplications.Signs.Translate.Proofs.Counts`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Filter Topology HeegaardFloer Manifold3
open scoped Manifold ENNReal

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

namespace Signs

/-- **One triangle to each translate.**  For paths near the complex structure every generic set
holds a family with one rigid triangle from each generator to its translate, as soon as along
families that tend to the constant one there is one in the classes that vanish at its points. -/
theorem exists_nhds_forall_ncard_translate {Q : MultiDiagram 4} (Δ : MultiAnalyticData Q)
    {E : Set Q.Surface} {θ'' : Q.Generator 1 3} {e : Q.Generator 0 1 ≃ Q.Generator 0 3}
    (htr : HS.HasTranslateTriangles (Q.curve 0) (Q.curve 1) (Q.curve 3) (range Q.w) E θ''.1 e)
    (D : Q.Generator 0 1 → Set Q.Surface) (hwD : ∀ x, range Q.w ⊆ D x)
    (hDoff : ∀ x, ∀ p ∈ D x,
      p ∉ circleSet (Q.curve 0) ∪ circleSet (Q.curve 1) ∪ circleSet (Q.curve 3))
    (hbase : ∀ x, ∃ (ψ₀ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
        (torus (range ∘ Q.curve 3)) x.1 θ''.1 (e x).1)
      (u₀ : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace Q.Surface Q.d)),
      (∀ p ∈ D x, IsTriangleMultiplicity p ψ₀ 0) ∧
        u₀ ∈ triangleModuli 𝓘(ℝ, Fin Q.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ₀)
    (hone : ∀ x, ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ)
        (SymmetricProductSpace Q.Surface Q.d),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d)))) →
      ∀ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d),
        (∀ n, IsTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (K n)) →
        Tendsto K atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace Q.Surface Q.d)) →
        ∀ᶠ n in atTop, {u | ∃ ψ : TriangleClass (torus (range ∘ Q.curve 0))
            (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 3)) x.1 θ''.1 (e x).1,
          (∀ p ∈ D x, IsTriangleMultiplicity p ψ 0) ∧
          (∀ μ, IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3) ψ μ ↔
            μ = 0) ∧
          u ∈ triangleModuli 𝓘(ℝ, Fin Q.d → ℂ) (K n) ψ}.ncard = 1) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1)
            (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ ∀ x, (rigidTriangles (range ∘ Q.curve 0) (range ∘ Q.curve 1)
            (range ∘ Q.curve 3) Q.w K x.1 θ''.1 (e x).1).ncard = 1 := by
  have : Finite (Q.Generator 0 1) := (Q.pair 0 1 (by decide)).finite_generator
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  refine exists_nhds_forall_generic (hJ₀ 0 1).1 (hJ₀ 1 3).1 fun J hJ hlim K hK hKlim => ?_
  refine eventually_all.2 fun x => ?_
  obtain ⟨ψ₀, u₀, hψ₀, hu₀⟩ := hbase x
  filter_upwards [hone x J hJ hlim K hK hKlim] with n hn
  rwa [HS.rigidTriangles_eq_of_translate Δ htr hu₀ (hwD x) (hDoff x) hψ₀ (hK n)]

end Signs

end FarFloer.Based

end
