/-
String diagrams in the unit square.
-/
import Canon.CategoryTheory.Tricategory.ProgressiveDiagram
import Canon.DefectTQFT.Gray.Diagram

/-!
# String diagrams in the unit square

The diagrams that represent the 2-morphisms of the free pre-2-category on a family `G` of
generators between words of surfaces, and the isotopies that keep their vertices at different
horizontal coordinates. A point of the square has the vertical coordinate `0` and the horizontal
coordinate `1`; diagrams are read from the right to the left, and words from the bottom to the top.

## Main definitions

* `StringDiagram.StratumLabel G`: the labels of regions, lines and vertices.
* `StringDiagram.IsStringDiagram f g φ`: `φ` is a progressive string diagram from `f` to `g`.
* `StringDiagram.IsProgressiveIsotopic f g φ ψ`: a progressive isotopy leads from `φ` to `ψ`.
* `StringDiagram.IsReading`: the vertices of a diagram are the steps of a sequence.
-/

open CategoryTheory Set Filter Topology
open scoped unitInterval

universe u

namespace DefectTQFT.StringDiagram

variable {D : DefectData₃.{u}} {a b : D.D3}

/-- The label of a stratum of a string diagram: the bulk label of a region, the oriented surface
label of a line, or the generator of the family `G` at a vertex. -/
inductive StratumLabel (G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u) :
    Type u
  | region (c : D.D3)
  | line (z : D.D2 × ℤˣ)
  | vertex {c d : D.D3} {src tgt : SurfaceWord D c d} (x : G src tgt)

variable {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

namespace StratumLabel

/-- The dimension of the strata with this label. -/
def dim : StratumLabel G → ℕ
  | region _ => 2
  | line _ => 1
  | vertex _ => 0

/-- The label of the region below a stratum. -/
def start : StratumLabel G → D.D3
  | region c => c
  | line z => DefectData₃.signedEnd D.source D.target z
  | vertex (c := c) _ => c

/-- The label of the region above a stratum. -/
def finish : StratumLabel G → D.D3
  | region c => c
  | line z => DefectData₃.signedEnd D.target D.source z
  | vertex (d := d) _ => d

/-- The lines that reach a stratum from the right. -/
def source : StratumLabel G → List (D.D2 × ℤˣ)
  | region _ => []
  | line z => [z]
  | vertex (src := f) _ => f.letters

/-- The lines that leave a stratum to the left. -/
def target : StratumLabel G → List (D.D2 × ℤˣ)
  | region _ => []
  | line z => [z]
  | vertex (tgt := g) _ => g.letters

end StratumLabel

/-- Between `r` and `s` the vertical segment `φ` crosses the lines `l` in this order, the lowest
piece being in the region `c`. -/
def Crosses {T : Type*} [LinearOrder T] (φ : T → StratumLabel G) :
    D.D3 → List (D.D2 × ℤˣ) → T → T → Prop
  | c, [], r, s => ∀ x ∈ Ioo r s, φ x = .region c
  | c, z :: l, r, s => ∃ t ∈ Ioo r s, (∀ x ∈ Ioo r t, φ x = .region c) ∧ φ t = .line z ∧
      Crosses φ (StratumLabel.line (G := G) z).finish l t s

/-- **Progressive string diagrams** from `f` to `g` in the unit square, given by the labels of the
points: they decorate the strata of a progressive stratification; at every stratum the source and
target relations hold, that is, the lines that reach it from the right and leave it to the left, and
the region below it, are those of its label; near the right side the diagram consists of the
horizontal lines of `f` and near the left side of those of `g`; and distinct vertices have distinct
horizontal coordinates. -/
structure IsStringDiagram (f g : SurfaceWord D a b) (φ : (Fin 2 → I) → StratumLabel G) : Prop where
  stratified : ∃ S : CubeStratification 2, S.IsProgressive ∧
    ∀ i, ∀ p ∈ S.stratum i, (φ p).dim = S.dim i ∧ ∀ q ∈ S.stratum i, φ q = φ p
  relations (p : Fin 2 → I) : ∀ᶠ r in 𝓝[<] p 0, ∀ᶠ s in 𝓝[>] p 0,
    (∀ᶠ y in 𝓝[>] p 1, Crosses (fun x => φ ![x, y]) (φ p).start (φ p).source r s) ∧
      ∀ᶠ y in 𝓝[<] p 1, Crosses (fun x => φ ![x, y]) (φ p).start (φ p).target r s
  right : (∀ᶠ y in 𝓝 1, ∀ x, φ ![x, y] = φ ![x, 1]) ∧ Crosses (fun x => φ ![x, 1]) a f.letters 0 1
  left : (∀ᶠ y in 𝓝 0, ∀ x, φ ![x, y] = φ ![x, 0]) ∧ Crosses (fun x => φ ![x, 0]) a g.letters 0 1
  injOn : InjOn (fun p => p 1) {p | (φ p).dim = 0}

/-- A **progressive isotopy** from the string diagram `φ` to `ψ`: a continuous family `h` of
embeddings of the lines and vertices of `φ`, at every time onto those of a string diagram, with the
same labels. So at no time two vertices have the same horizontal coordinate. -/
def IsProgressiveIsotopic (f g : SurfaceWord D a b) (φ ψ : (Fin 2 → I) → StratumLabel G) : Prop :=
  ∃ (Φ : I → (Fin 2 → I) → StratumLabel G) (h : I → (Fin 2 → I) → Fin 2 → I),
    (∀ t, IsStringDiagram f g (Φ t)) ∧ Φ 0 = φ ∧ Φ 1 = ψ ∧ (∀ q, (φ q).dim < 2 → h 0 q = q) ∧
    ContinuousOn (fun q : I × (Fin 2 → I) => h q.1 q.2) (univ ×ˢ {q | (φ q).dim < 2}) ∧
    ∀ t, BijOn (h t) {q | (φ q).dim < 2} {q | (Φ t q).dim < 2} ∧
      ∀ q, (φ q).dim < 2 → Φ t (h t q) = φ q

/-- The steps of a sequence from the last to the first, each given by its generator and by the
numbers of surfaces before and after its block. -/
def counts {f : SurfaceWord D a b} :
    ∀ {g : SurfaceWord D a b}, StepSequence G f g → List (ℕ × StratumLabel G × ℕ)
  | _, .nil => []
  | _, .cons X s => (s.left.letters.length, .vertex s.gen, s.right.letters.length) :: counts X

/-- The steps of a sequence are the vertices of the diagram `φ`, from the right to the left: the
generator of a step is that at its vertex, and before and after its block there are as many surfaces
as there are lines below and above this vertex. -/
def IsReading {f g : SurfaceWord D a b} (X : StepSequence G f g)
    (φ : (Fin 2 → I) → StratumLabel G) : Prop :=
  ∃ L : List (Fin 2 → I), L.Pairwise (fun p q => p 1 < q 1) ∧ (∀ p, p ∈ L ↔ (φ p).dim = 0) ∧
    counts X = L.map fun p => ({x | x < p 0 ∧ (φ ![x, p 1]).dim = 1}.ncard, φ p,
      {x | p 0 < x ∧ (φ ![x, p 1]).dim = 1}.ncard)

end DefectTQFT.StringDiagram
