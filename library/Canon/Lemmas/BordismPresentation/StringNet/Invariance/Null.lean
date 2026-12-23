import Canon.Lemmas.BordismPresentation.StringNet.Setting.Map
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarDisc
import Canon.Lemmas.BordismPresentation.StringNet.Value.Segmented
import Mathlib.Algebra.Module.BigOperators

/-!
# Functions that kill the null combinations of a disc

A function of graphs kills the null combinations of a disc when it carries every linear relation
between the values in the disc of graphs which agree outside it to the same relation between its
own values.

## Main definitions

* `BordismPresentation.StringNets.KillsNullGraphs`: the function kills these combinations.
* `BordismPresentation.StringNets.IsLocallyNull`: it does so in small discs of the plane charts
  round the points of a disc, and in small discs round the punctures in it.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u

variable (k : Type z) [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [RightRigidCategory C] [PivotalCategoryB C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {M : Type w} [AddCommMonoid M] [Module k M]

/-- `f` kills the null combinations of the disc `g`. -/
def KillsNullGraphs (f : ColouredGraph C σ U → M) (g : ℂ → S) : Prop :=
  ∀ {n : ℕ} (a : Fin n → k) (G : Fin n → ColouredGraph C σ U) (L : List (Leg C))
    (y : Fin n → (𝟙_ C ⟶ legsObj L)),
    (∀ i j, (G i).AgreeOutside (G j).toGraphData (g '' unitSquare)) →
    (∀ i, HasValue (G i).toGraphData g unitSquare L (y i)) →
    ∑ i, a i • y i = 0 → ∑ i, a i • f (G i) = 0

/-- Round every point of the disc `h` off `P` there is a plane chart off `P` in whose
parallelograms `f` kills the null combinations. Small discs centred at a point of `P` in the
disc that hold this point alone may be replaced: `f` takes equal values on graphs which agree
outside such a disc, are in general position with its two halves and have one value in it. -/
structure IsLocallyNull (P : Set S) (h : ℂ → S) (f : ColouredGraph C σ Pᶜ → M) : Prop where
  /-- Off the punctures. -/
  chart : ∀ z ∈ unitSquare, h z ∉ P → ∃ Ψ O, IsPlaneChart σ Ψ O ∧ h z ∈ Ψ '' O ∧
    Disjoint (Ψ '' O) P ∧ ∀ A : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det A.linear → A '' unitSquare ⊆ O →
      KillsNullGraphs k f (Ψ ∘ A)
  /-- At a puncture. -/
  puncture : ∀ z ∈ unitSquare, h z ∈ P → ∃ N ∈ 𝓝 (h z), ∀ g, IsEmbeddedDisc σ univ g →
    g '' unitSquare ⊆ N → g squareCentre = h z → g '' unitSquare ∩ P = {h z} →
    ∀ G G' : ColouredGraph C σ Pᶜ, G.AgreeOutside G'.toGraphData (g '' unitSquare) →
      (∀ H ∈ ({G, G'} : Set (ColouredGraph C σ Pᶜ)),
        IsTransverse H.toGraphData g (unitSquare ∩ lowerSide Complex.I (1 / 2)) ∧
        IsTransverse H.toGraphData g (unitSquare ∩ upperSide Complex.I (1 / 2)) ∧
        g ⟨0, 1 / 2⟩ ∉ H.support ∧ g ⟨1, 1 / 2⟩ ∉ H.support) →
      ∀ L c, HasValue G.toGraphData g unitSquare L c → HasValue G'.toGraphData g unitSquare L c →
        f G = f G'

end BordismPresentation.StringNets
