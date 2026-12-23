/-
Turaev: the framed HOMFLYPT skein algebra of a thickened surface quantises Goldman's bracket.
-/
import Canon.Goldman.LoopValue
import Canon.Homfly.ProjectedLink
import Canon.Homfly.TuraevParameters
import Canon.RingTheory.Poisson.DeformationQuantization

/-!
# Turaev's quantisation of the Poisson algebra of loops

The framed HOMFLYPT skein algebra of `S × ℝ` over `ℚ⟦h⟧`, with twist `v = e^(Nh/2)` and circle
value `(v - v⁻¹)/h`, is commutative modulo `h` and its commutators give Goldman's bracket on the
polynomial algebra on nontrivial free loops.
-/

open scoped Manifold ContDiff
open Goldman PowerSeries

noncomputable section

namespace Homfly

/-- **Turaev's skein quantisation.**  Let `N ≥ 1`, let `S` be an oriented surface, `A` the framed
HOMFLYPT skein algebra of `S × ℝ` over `ℚ⟦h⟧` at `v = e^(Nh/2)`, `h` and `δ = (v - v⁻¹)/h`, and
`P` the polynomial algebra on the nontrivial free homotopy classes of loops of `S`.

* Two nontrivial classes have representatives in general position, and there is exactly one
  Poisson bracket on `P` that takes for them the value of Goldman's bracket
  `∑_p ε(p) α_p β_p` of the representatives with `⟨·⟩` applied to each class.
* There is a surjection `Φ : A → P` of rings with kernel `h A`, compatible with the scalars, that
  sends a link to the product of the values of the classes of its projected components.
* For `a`, `b` in `A` there is `c` with `a b - b a = h c` and `Φ c = {Φ a, Φ b}`.

Catalogue: qt-thm-w-turaev-the-framed-homflypt-skein-algebra-of-s-0
Convention: the thickened surface is `S × ℝ`, the surface first and heights increasing upwards; in a product the first factor lies above.
First proved or stated (we believe): Turaev (1991), Skein quantization of Poisson algebras of loops on surfaces; Hoste, Przytycki (1990), Homotopy skein modules of orientable 3-manifolds (independent related quantisation). -/
theorem framedSkeinAlgebra_quantization
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [ChartedSpace H S]
    [IsManifold J ∞ S] (o : Manifold.Orientation J S) (N : ℕ) (hN : 1 ≤ N) :
    let cls := fun α : C^∞⟮𝓡 1, Circle; J, S⟯ =>
      FreeLoopClass.mk (⟨α, α.contMDiff.continuous⟩ : C(Circle, S))
    let IsGoldman := fun P : PoissonAlgebra ℚ (LoopAlgebra S) =>
      ∀ α β, MeetsInGeneralPosition α β → ¬ (cls α).IsTrivial → ¬ (cls β).IsTrivial →
        P.bracket (loopValue N (cls α)) (loopValue N (cls β)) =
          (loopBracket o α β).sum fun c m => m • loopValue N c
    (∀ a b : FreeLoopClass S, ¬ a.IsTrivial → ¬ b.IsTrivial →
      ∃ α β, MeetsInGeneralPosition α β ∧ cls α = a ∧ cls β = b) ∧
    ∃ P : PoissonAlgebra ℚ (LoopAlgebra S), IsGoldman P ∧ (∀ P', IsGoldman P' → P' = P) ∧
      ∃ Φ : FramedSkein (Skein.thickenedOrientation o) (turaevTwist N) X
          (turaevCircleValue N) →+* LoopAlgebra S,
        Function.Surjective Φ ∧
        (∀ f : PowerSeries ℚ, Φ (algebraMap (PowerSeries ℚ) _ f) =
          MvPolynomial.C (constantCoeff f)) ∧
        (∀ a, Φ a = 0 ↔ ∃ c, a = (X : PowerSeries ℚ) • c) ∧
        (∀ (n : ℕ) (l : FramedSkein (Skein.thickenedOrientation o) (turaevTwist N) X
          (turaevCircleValue N))
          (c : Fin n → C(Circle, S)),
          IsLinkWithProjection o (turaevTwist N) X (turaevCircleValue N) l c →
            Φ l = ∏ i, loopValue N (FreeLoopClass.mk (c i))) ∧
        ∀ a b, ∃ c, a * b - b * a = (X : PowerSeries ℚ) • c ∧
          Φ c = P.bracket (Φ a) (Φ b) :=
  sorry

end Homfly
