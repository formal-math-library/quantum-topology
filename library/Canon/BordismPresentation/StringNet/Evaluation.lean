/-
The evaluation of coloured graphs in a disc.
-/
import Canon.BordismPresentation.StringNet.Decomposition

/-!
# The evaluation of coloured graphs in a disc

Kirillov's Theorem 2.3 assigns to a coloured graph in a disc with the legs `V₁, …, Vₙ` a vector in
`⟨V₁, …, Vₙ⟩ = Hom(1, V₁ ⊗ ⋯ ⊗ Vₙ)`. Isotopy invariance, the value of a single vertex and three
local relations determine it, and this file defines it by them.

## Main definitions

* `BordismPresentation.StringNet.GraphOn`: the coloured graphs transversal to the boundary of a
  disc, with given legs there.
* `BordismPresentation.StringNet.IsEvaluation`: the conditions of Theorem 2.3.
* `BordismPresentation.StringNet.ColouredGraph.HasEvaluation`: the value of a graph in a disc.
-/

open CategoryTheory MonoidalCategory Autonomous Set Topology
open scoped Manifold ComplexConjugate

universe s v u

namespace BordismPresentation.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S}

namespace ColouredGraph

/-- The map `φ` carries the part of the graph `G` in `A` to a part of the graph `G'`: the pieces
of edges there with their colours and directions, and the vertices with their ordered half-edges
and colours. -/
def Carries (φ : S → S) (A : Set S) (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U') : Prop :=
  (∀ e, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b → (∀ t ∈ Icc a b, G.edge e t ∈ A) →
    ∃ e' ψ, G'.colour e' = G.colour e ∧ StrictMonoOn ψ (Icc a b) ∧ ContinuousOn ψ (Icc a b) ∧
      MapsTo ψ (Icc a b) (Icc 0 1) ∧ ∀ t ∈ Icc a b, G'.edge e' (ψ t) = φ (G.edge e t)) ∧
  ∀ v, G.vertex v ∈ A → ∃ v', G'.vertex v' = φ (G.vertex v) ∧
    ∃ he : G.ends v = G'.ends v', G.vertexColour v ≫ castLine he = G'.vertexColour v' ∧
      ∀ (i : ℕ) a, (G.halfEdges v)[i]? = some a → ∃ a', (G'.halfEdges v')[i]? = some a' ∧
        ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 ε) ∧
          ContinuousOn ψ (Icc 0 ε) ∧ MapsTo ψ (Icc 0 ε) (Icc 0 1) ∧
          ∀ t ∈ Icc (0 : ℝ) ε, G'.germ a' (ψ t) = φ (G.germ a t)

/-- Two graphs are identical outside `K`: the pieces of edges and the vertices of either that lie
there are those of the other, whatever the parametrisations and the numbering. -/
def CoincideOutside (K : Set S) (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U') : Prop :=
  Carries id Kᶜ G G' ∧ Carries id Kᶜ G' G

/-- The graph crosses the boundary of the disc `h` transversally at the points `p`, listed
counterclockwise, and meets it nowhere else; the edge through the `i`-th point, taken outgoing,
has the `i`-th colour of `V`. -/
def HasLegs (h : ℂ → S) (p : List ℂ) (V : List (C × Bool)) (G : ColouredGraph C σ U) : Prop :=
  (∃ t : List ℝ, t.Pairwise (· < ·) ∧ (∀ x ∈ t, x ∈ Ico (0 : ℝ) 1) ∧ t.map rim ~r p) ∧
  (∀ z ∈ frontier unitSquare, h z ∈ G.support → z ∈ p) ∧
  List.Forall₂ (fun z a => ∃ e, G.colour e = a.1 ∧ ∃ τ ∈ Ioo (0 : ℝ) 1, G.edge e τ = h z ∧
    ∀ᶠ t in 𝓝[≠] τ, (G.edge e t ∈ h '' unitSquare ↔ (t < τ ↔ a.2 = true))) p V

/-- In the region `Q` of the plane, carried to the surface by `g`, the graph is one vertex coloured
`φ` with straight legs to the points `p` of the frontier. -/
def IsCorolla (g : ℂ → S) (Q : Set ℂ) (p : List ℂ) {V : List (C × Bool)} (φ : 𝟙_ C ⟶ lineObj V)
    (G : ColouredGraph C σ U) : Prop :=
  ∃ v m, G.IsStar g Q v m p ∧ ∃ hV : G.ends v = V, G.vertexColour v ≫ castLine hV = φ

/-- In the region `Q` of the plane, carried to the surface by `g`, the graph consists of two
vertices on the two sides of a straight line, the points `z` with `Re (n̄ z) = b`: one on the left,
coloured `φ`, with straight legs to the points `p` of the frontier, and one on the right, coloured
`ψ`, with straight legs to the points `q`, joined by edges that cross the line at the points `x`,
listed upwards. -/
def IsPair (g : ℂ → S) (Q : Set ℂ) (n : ℂ) (b : ℝ) (p x q : List ℂ) {V W : List (C × Bool)}
    (φ : 𝟙_ C ⟶ lineObj V) (ψ : 𝟙_ C ⟶ lineObj W) (G : ColouredGraph C σ U) : Prop :=
  G.IsCorolla g (Q ∩ {z | (conj n * z).re ≤ b}) (p ++ x) φ ∧
  G.IsCorolla g (Q ∩ {z | b ≤ (conj n * z).re}) (x.reverse ++ q) ψ ∧
  (∀ z ∈ p ++ q, (conj n * z).re ≠ b) ∧ (∀ z ∈ x, z ∈ interior Q) ∧
  x.Pairwise fun y z => (conj n * y).im < (conj n * z).im

/-- The two graphs are identical outside a subdisc of the disc `h`, the image under `g` of the
convex region `Q` of the plane. -/
def AgreeOffSubdisc (h g : ℂ → S) (Q : Set ℂ) (G G' : ColouredGraph C σ univ) : Prop :=
  (IsEmbeddedDisc σ univ g ∧ g '' unitSquare ⊆ h '' unitSquare ∧
    g '' openUnitSquare ⊆ h '' openUnitSquare) ∧
  (IsClosed Q ∧ Convex ℝ Q ∧ Q ⊆ unitSquare) ∧ CoincideOutside (g '' Q) G G'

end ColouredGraph

/-- The coloured graphs on the surface that cross the boundary of the disc `h` transversally at the
points `p` with the outgoing colours `V`, counterclockwise. Their parts in the disc are the coloured
graphs there with this boundary value. -/
abbrev GraphOn (σ : SurfaceOrientation S) (h : ℂ → S) (p : List ℂ) (V : List (C × Bool)) :
    Type (max s u v) :=
  {G : ColouredGraph C σ univ // G.HasLegs h p V}

variable [PivotalCategoryB C]

/-- The vector `φ` of `⟨A, V₁, …, Vₖ⟩` as one of `⟨A, V₁ ⊗ ⋯ ⊗ Vₖ⟩`. -/
def joinLast (A X : List (C × Bool)) (φ : 𝟙_ C ⟶ lineObj (A ++ X)) :
    𝟙_ C ⟶ lineObj (A ++ [(lineObj X, true)]) :=
  φ ≫ (appIso _ A X).hom ≫ (lineObj A ◁ (ρ_ (lineObj X)).inv :
    lineObj A ⊗ lineObj X ⟶ lineObj A ⊗ lineObj [(lineObj X, true)]) ≫
    (appIso _ A [(lineObj X, true)]).inv

/-- The vector `ψ` of `⟨Vₖ*, …, V₁*, B⟩` as one of `⟨(V₁ ⊗ ⋯ ⊗ Vₖ)*, B⟩`. -/
def joinFirst (X B : List (C × Bool)) (ψ : 𝟙_ C ⟶ lineObj (oppositeLine X ++ B)) :
    𝟙_ C ⟶ lineObj ((lineObj X, false) :: B) :=
  glueLines [(lineObj X, false)] X B
    (turnOn (lineObj X, false) ≫ (lineObj X)ᘁ ◁ (ρ_ (lineObj X)).hom) ψ

/-- The map `E` assigns to every coloured graph in the disc `h` with the outgoing colours
`V₁, …, Vₙ` of its legs, counterclockwise, a vector of `⟨V₁, …, Vₙ⟩` as in Theorem 2.3 of Kirillov,
where there is exactly one such map.

See more: kirillov-string-net-turaev-viro p.5
Convention: the half-edges at a vertex have a first one, moved by (1.3); a vertex without edges coloured by the identity counts as no vertex. -/
structure IsEvaluation (σ : SurfaceOrientation S) (h : ℂ → S)
    (E : ∀ {p : List ℂ} {V : List (C × Bool)}, GraphOn σ h p V → (𝟙_ C ⟶ lineObj V)) : Prop where
  /-- Condition (1): the value only depends on the isotopy class of the part in the disc. Here
  a homeomorphism of the disc that fixes its boundary carries one part to the other. -/
  isotopy {p V} (G G' : GraphOn σ h p V) (φ : S ≃ₜ S) :
    (∀ x ∉ h '' openUnitSquare, φ x = x) → IsEmbeddedDisc σ univ (φ ∘ h) →
    G.1.Carries φ (h '' unitSquare) G'.1 → G'.1.Carries φ.symm (h '' unitSquare) G.1 → E G = E G'
  /-- Condition (2): the value of a single vertex is its colour. -/
  vertex {p V} (G : GraphOn σ h p V) (φ : 𝟙_ C ⟶ lineObj V) :
    G.1.IsCorolla h unitSquare p φ → E G = φ
  /-- Condition (3), the first relation of Figure 3: two vertices joined by an edge are one vertex,
  coloured by the composition (1.4). -/
  compose {p V} (G G' : GraphOn σ h p V) {g Q n b y z w A a B} (φ : 𝟙_ C ⟶ lineObj (A ++ [a]))
    (ψ : 𝟙_ C ⟶ lineObj (oppositeLine [a] ++ B)) : G.1.AgreeOffSubdisc h g Q G'.1 →
    G.1.IsPair g Q n b y [z] w φ ψ → G'.1.IsCorolla g Q (y ++ w) (glueLines A [a] B φ ψ) → E G = E G'
  /-- Condition (3), the second relation of Figure 3: `k ≥ 0` edges between two vertices are one
  edge, coloured by the product. -/
  parallel {p V} (G G' : GraphOn σ h p V) {g Q n b y x z w A X B} (φ : 𝟙_ C ⟶ lineObj (A ++ X))
    (ψ : 𝟙_ C ⟶ lineObj (oppositeLine X ++ B)) : G.1.AgreeOffSubdisc h g Q G'.1 →
    G.1.IsPair g Q n b y x w φ ψ → G'.1.IsPair g Q n b y [z] w (joinLast A X φ) (joinFirst X B ψ) →
    E G = E G'
  /-- Condition (3), the third relation of Figure 3: a vertex coloured by the coevaluation is a
  point of an edge. -/
  coev {p V} (G G' : GraphOn σ h p V) {g Q y z X} : G.1.AgreeOffSubdisc h g Q G'.1 →
    G.1.IsCorolla g Q [y, z] (turnOn (X, true)) → (∀ v, G'.1.vertex v ∉ g '' Q) →
    G'.1.support ∩ g '' Q = G.1.support ∩ g '' Q → E G = E G'
  /-- The half-edges at a vertex may be listed from the next one, the colour moved by (1.3). -/
  turn {p V} (G G' : GraphOn σ h p V) {g Q z w a A} (φ : 𝟙_ C ⟶ lineObj (a :: A)) :
    G.1.AgreeOffSubdisc h g Q G'.1 → G.1.IsCorolla g Q (z :: w) φ →
    G'.1.IsCorolla g Q (w ++ [z]) (rotateLine a A φ) → E G = E G'
  /-- A vertex without edges coloured by the identity of the unit may be left out, so the empty
  graph has the value 1. -/
  unit {p V} (G G' : GraphOn σ h p V) {g Q} : G.1.AgreeOffSubdisc h g Q G'.1 →
    G.1.IsCorolla g Q [] (V := []) (𝟙 (𝟙_ C)) → Disjoint G'.1.support (g '' Q) → E G = E G'

/-- The part of the graph `G` in the disc `h` has the legs `V` at the points `p` and the value `c`:
`c` is the vector that the evaluation of Theorem 2.3 assigns to it. -/
def ColouredGraph.HasEvaluation (h : ℂ → S) (p : List ℂ) {V : List (C × Bool)}
    (c : 𝟙_ C ⟶ lineObj V) (G : ColouredGraph C σ U) : Prop :=
  ∃ hG : (G.ofSubset (subset_univ U)).HasLegs h p V,
    ∀ E : ∀ {p : List ℂ} {V : List (C × Bool)}, GraphOn σ h p V → (𝟙_ C ⟶ lineObj V),
      IsEvaluation σ h E → E ⟨G.ofSubset (subset_univ U), hG⟩ = c

end BordismPresentation.StringNet
