/-
A regular path joining two families with regular triangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyDiagram
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients

/-!
# Regular paths between regular families

Two families over the triangle of a triple of a multi-diagram, both with regular triangles, are
the two ends of a smooth path of families of one corner size all of whose pairs of a time and a
triangle are regular: join them, perturb over the interior of the interval and take regular
parameters from the dense set (Ozsváth and Szabó, proof of Proposition 8.13).

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_regular_path`: the path.
-/

open Set Metric HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology ENNReal
open FloerAnalysis.TriangleHomotopy FloerAnalysis.FamilySpace

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Two families with regular triangles are joined by a regular path.**  The path is jointly
smooth, continuous in the time, is one of the two families outside the interval from `0` to `1`,
and at every pair of a time and a triangle the equation with the time has derivative onto in every
chart family. -/
theorem exists_regular_path (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
    {K K' : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {T₀ T₁ : ℝ} (hT₀ : 1 ≤ T₀)
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T₀ K)
    (hK' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T₁ K')
    (hreg : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K)
    (hreg' : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p
      K') :
    ∃ (T : ℝ) (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)),
      1 ≤ T ∧
      (∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
        Δ.nearDiagonal Δ.metric Jab Jbc Jac T (H τ)) ∧
      (∀ x₀, ContDiffOn ℝ ∞
        (fun q : ℝ × (ℂ × (Fin D.d → ℂ)) =>
          coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
        (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))) ∧
      Continuous H ∧
      (∀ τ ≤ 0, EqOn (H τ) K puncturedTriangle) ∧
      (∀ τ, 1 ≤ τ → EqOn (H τ) K' puncturedTriangle) ∧
      ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (ψ : D.TriClass x y v)
        (a : pathModuli H ψ),
      ∀ Φ Ψ V W ρ R, IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V W ρ R →
      ∀ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) a.1.2 → Function.Surjective
          (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H))
            (a.1.1, ξ)) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨J, m, Y, δ, h, O, HP, hO, hJ₀, hJ₁⟩ := TriangleHomotopy.exists_isPerturbation
    (he j i hij.symm).isClosed_zero.isCompact (Δ.disjoint_closure i).symm hK hK'
  have hT : 1 ≤ max T₀ T₁ := hT₀.trans (le_max_left _ _)
  have hball : ball (0 : ℂ) 1 ⊆ puncturedTriangle := ball_subset_puncturedTriangle
  have hr₀ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p
      (J 0) := fun x y v k u hu => (hreg x y v k u
        (by rwa [triangleModuli_congr fun z hz => hJ₀ (hball hz)] at hu)).congr_family
      fun z hz => (hJ₀ hz).symm
  have hr₁ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p
      (J 1) := fun x y v k u hu => (hreg' x y v k u
        (by rwa [triangleModuli_congr fun z hz => hJ₁ (hball hz)] at hu)).congr_family
      fun z hz => (hJ₁ hz).symm
  have hcoef := Δ.hasTriangleCoefficients hij hjl Jab Jbc Jac (max T₀ T₁)
  obtain ⟨θ, hθ⟩ := (HP.dense_hasRegularPathTriangles hp hp' hcoef hr₀ hr₁ hij hjl hil hab hbc hac
    he (hfred _ hT) (Δ.hasTriangleCharts hij hjl hil hab hbc hac hp' _) (zero_lt_one.trans_le hT)
    hO).nonempty
  refine ⟨max T₀ T₁, member J Y h θ, hT, HP.isTriangleFamily_member θ,
    fun x₀ => (HP.contDiffOn_member (θ := θ) x₀).congr fun q _ => rfl,
    Continuous.comp (g := fun a : (ℕ → Fin m → ℝ) × ℝ => member J Y h a.1 a.2)
      (f := fun τ : ℝ => (θ, τ)) HP.continuous_member (continuous_const.prodMk continuous_id),
    fun τ hτ z hz => ?_, fun τ hτ z hz => ?_,
    fun x y v ψ a Φ Ψ V W ρ R hc ξ hξ =>
      HP.surjective_fderiv_of_hasRegularPathTriangles hp hp' hcoef hθ a hc hξ⟩
  · rw [HP.member_eq_of_notMem θ fun h' => absurd h'.1 (not_lt.2 hτ)]
    exact (HP.eq_bot τ hτ hz).trans (hJ₀ hz)
  · rw [HP.member_eq_of_notMem θ fun h' => absurd h'.2 (not_lt.2 hτ)]
    exact (HP.eq_top τ hτ hz).trans (hJ₁ hz)

end FloerAnalysis.MultiAnalyticData
