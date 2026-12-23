/-
Regular pairs of a time and a triangle of a multi-diagram for generic parameters.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleDensity
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyDensity
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyParity
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyPieces
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndRegular
import Canon.Lemmas.FloerAnalysis.TRI.RegularTriangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.TriangleNearbySections

/-!
# Paths all of whose pairs are regular

In a multi-diagram let a perturbed path of families over the triangle join two families all of
whose triangles are regular.  Then at every time outside the interior of the interval the pairs
are regular, every other pair lies in a piece, and so for a dense set of parameters of the
perturbation all pairs of a time and a triangle of the path are regular (Ozsváth and Szabó, proof
of Proposition 8.13).

## Main definitions and results

* `FloerAnalysis.HasRegularPathTriangles`: all pairs of a path are regular.
* `FloerAnalysis.IsRegularTriangle.congr_family`: regularity depends on the family off the
  vertices only.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.dense_hasRegularPathTriangles`: density.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.surjective_fderiv_of_hasRegularPathTriangles`:
  regularity in every chart family.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal
open FloerAnalysis.Continuation FloerAnalysis.FamilySpace

noncomputable section

namespace FloerAnalysis

/-- All pairs of a time and a holomorphic triangle of the path `F` on the three tori are
regular. -/
def HasRegularPathTriangles {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (a b c : Fin d → Set S) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : Prop :=
  ∀ (x y v : SymmetricProductSpace S d)
    (k : TriangleClass (torus a) (torus b) (torus c) x y v) (τ : ℝ),
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (F τ) k,
      IsRegularPathTriangle p F (torus a) (torus b) (torus c) x y v τ u

/-- The open disc has no vertex. -/
theorem ball_subset_puncturedTriangle : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
  ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩

/-- Regularity of a triangle depends on the family off the vertices only. -/
theorem IsRegularTriangle.congr_family {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J J' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ Tγ : Set X} {x y v : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hreg : IsRegularTriangle p J Tα Tβ Tγ x y v u)
    (h : EqOn J J' puncturedTriangle) : IsRegularTriangle p J' Tα Tβ Tγ x y v u := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, hz⟩ := hreg
  refine ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, ?_⟩
  have he : ∀ q ∈ Punctured.puncturedStrip ({0} : Finset ℝ),
      J (trianglePoint q) = J' (trianglePoint q) := fun q hq =>
    h (trianglePoint_mem (puncturedStrip_zero ▸ hq))
  have e : Punctured.puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) =
      Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J')
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J') :=
    Punctured.puncturedMap_congr (fun q hq => funext fun z => by simp only [triangleLead, he q hq])
      fun q hq => funext fun z => by simp only [triangleZero, he q hq]
  unfold Punctured.IsRegularZero at hz ⊢
  rwa [← e]

namespace TriangleHomotopy.IsPerturbation

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {T : ℝ} {m : ℕ} {J : ℝ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {δ : ℝ} {h : ℕ → ℂ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
  (H : IsPerturbation (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac T J Y δ h O)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hcoef : HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T)
  (hreg₀ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p (J 0))
  (hreg₁ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p (J 1))

include H hp hp' hcoef hreg₀ hreg₁

/-- **Outside the interior of the interval the pairs are regular.** -/
theorem isRegularPathTriangle_of_notMem (θ : ℕ → Fin m → ℝ) {τ : ℝ} (hτ : τ ∉ Ioo (0 : ℝ) 1)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {k : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (member J Y h θ τ) k) :
    IsRegularPathTriangle p (member J Y h θ) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v τ u := by
  have he : member J Y h θ τ = J τ := H.member_eq_of_notMem θ hτ
  rw [he] at hu
  have hreg : IsRegularTriangle p (member J Y h θ τ) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v u := by
    rw [he]
    rcases le_or_gt τ 0 with h0 | h0
    · rw [triangleModuli_congr fun z hz => H.eq_bot τ h0 (ball_subset_puncturedTriangle hz)] at hu
      exact (hreg₀ x y v k u hu).congr_family fun z hz => (H.eq_bot τ h0 hz).symm
    · have h1 : 1 ≤ τ := not_lt.1 fun h1 => hτ ⟨h0, h1⟩
      rw [triangleModuli_congr fun z hz => H.eq_top τ h1 (ball_subset_puncturedTriangle hz)] at hu
      exact (hreg₁ x y v k u hu).congr_family fun z hz => (H.eq_top τ h1 hz).symm
  exact hreg.isRegularPathTriangle hp hp'
    (fun Φ Ψ V W ρ R hc => H.exists_isPuncturedCoeff_member θ hcoef hc)
    fun Φ Ψ V W ρ R hc => hcoef.exists_const hc
      ⟨member J Y h θ τ, H.isTriangleFamily_member θ τ⟩ 0

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {e : SymmetricProductSpace D.Surface D.d → E}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  (hfred : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
  (hcharts : HasTriangleCharts (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
  (hT : 0 < T) (hO : torus (range ∘ D.curve i) ⊆ O)

include hij hjl hil hab hbc hac he hfred hcharts hT hO

/-- **For a dense set of parameters all pairs of the path are regular.** -/
theorem dense_hasRegularPathTriangles : Dense {θ : ℕ → Fin m → ℝ |
    HasRegularPathTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p
      (member J Y h θ)} := by
  refine (H.dense_regular_pairs hp hp' (he j i hij.symm).finite_inter
    (he l j hjl.symm).finite_inter (he l i hil.symm).finite_inter hcoef hfred hT
    (D.torus_inter_inter_eq_empty hij hjl hil) hO hcharts
    (pieces := fun k J => trianglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) e ((k : ℝ) + 1) J.1)
    (pairs := fun k θ => pieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) e ((k : ℝ) + 1) (member J Y h θ))
    (fun k K w hw => ?_)
    (fun k => Δ.hasNearbySections_trianglePieceSet (he i l hil) hp' (by positivity))
    (fun k θ q hq => hq.2)
    (fun k => H.isSeqCompactFamily_pieceSet hij hjl hil he (by positivity))
    fun k θ q hq => ?_).mono fun θ hθ x y v ψ τ u hu => ?_
  · obtain ⟨x, -, y, -, v, -, hW, hs, heq, -⟩ := hw
    exact ⟨x, y, v, hW, hs, heq⟩
  · by_cases hτ : q.1 ∈ Ioo (0 : ℝ) 1
    · exact Or.inl hτ
    obtain ⟨x, -, y, -, v, -, hW, hs, heq, -⟩ := hq.2
    exact Or.inr ⟨x, y, v, hW, H.isRegularPathTriangle_of_notMem hp hp' hcoef hreg₀ hreg₁ θ hτ
      (k := Quot.mk _ ⟨q.2, hW⟩)
      ⟨hW, rfl, hs.mono ball_subset_puncturedTriangle, heq⟩⟩
  by_cases hτ : τ ∈ Ioo (0 : ℝ) 1
  · obtain ⟨hx, hy, hv⟩ := hu.1.vertices_mem
    obtain ⟨n, hn⟩ := H.exists_mem_pieceSet hij hjl hil hab hbc hac (he j i hij.symm).contMDiff θ
      (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) (Ioo_subset_Icc_self hτ) hu
    obtain ⟨x', y', v', hW', hreg⟩ := hθ n (τ, u) hn
    obtain ⟨⟨hx₁, hy₁, hv₁, -⟩, -⟩ := hu
    obtain rfl : x' = x := (hW'.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (hx₁ _ rfl)
    obtain rfl : y' = y := (hW'.2.1 ⟨-1, by simp⟩ rfl).symm.trans (hy₁ _ rfl)
    obtain rfl : v' = v := (hW'.2.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hv₁ _ rfl)
    exact hreg
  · exact H.isRegularPathTriangle_of_notMem hp hp' hcoef hreg₀ hreg₁ θ hτ hu

omit hp hp' hcoef hreg₀ hreg₁ hij hjl hil hab hbc hac he hfred hcharts hT hO in
/-- **In a path all of whose pairs are regular, every chart family sees each pair as regular.** -/
theorem surjective_fderiv_of_hasRegularPathTriangles (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T) {θ : ℕ → Fin m → ℝ}
    (hθ : HasRegularPathTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p
      (member J Y h θ))
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {ψ : D.TriClass x y v}
    (a : pathModuli (member J Y h θ) ψ)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
    {ρ R : ℝ}
    (hc : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V W ρ R)
    {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) a.1.2) :
    Function.Surjective (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ (member J Y h θ))
      (triangleZero Φ (member J Y h θ))) (a.1.1, ξ)) :=
  ((hθ x.1 y.1 v.1 ψ a.1.1 a.1.2 a.2).surjective hp hp'
    (fun _ _ _ _ _ _ hc => H.exists_isPuncturedCoeff_member θ hcoef hc) a.2.2.2.1 hc hξ).2

end TriangleHomotopy.IsPerturbation

end FloerAnalysis
