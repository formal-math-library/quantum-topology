/-
The contact class of an open book in Heegaard Floer homology: diagrams and distinguished cycles.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Manifold3.Contact

/-!
# The contact class

A supporting open book of a contact structure on `Y` and arcs that cut a page into a disc give a
pointed Heegaard diagram of `-Y` on two pages glued along the binding, and in it a distinguished
generator on one page.  The contact class is the class of that generator in `ĤF(-Y)`.

## Main definitions

* `HeegaardFloer.IsContactDiagram o α D x`: the diagram `D` of `-Y` and its generator `x` come
  from a supporting open book, a basis of arcs of a page and the monodromy.
* `HeegaardFloer.IsBoundaryGenerator a b z J x`: the generator `x` is a cycle of the hat complex
  whose homology class is zero.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace HeegaardFloer

/-- The middle line of a strip `f`, an arc of a basis. -/
def IsContactDiagram.arc {M : Type*} (f : ℝ × ℝ → M) : Set M :=
  (fun s => f (s, 0)) '' Icc 0 1

/-- The diagonal of a strip `f` from `(0, -1)` to `(1, 1)`, the push of its middle line. -/
def IsContactDiagram.push {M : Type*} (f : ℝ × ℝ → M) : Set M :=
  (fun s => f (s, 2 * s - 1)) '' Icc 0 1

/-- The path `c` runs with the link `L`: on `[-1, 1]` it follows one component in its direction. -/
def IsContactDiagram.RunsWith {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} (L : Knot.Link (𝓡 3) M n) (c : ℝ → M) :
    Prop :=
  ∃ (j : Fin n) (φ : ℝ → ℝ), StrictMonoOn φ (Icc (-1) 1) ∧
    ∀ u ∈ Icc (-1 : ℝ) 1, c u = L j (φ u)

/-- The sets `P` and the family of strips `F` are as in the construction of Honda, Kazez and
Matić on the page `P`: `F i` is an embedded strip with its two ends on the link `L`, their
interiors in `P` and pairwise disjoint; the middle lines cut `P` into an open disc; along the
end `s = 1` the second coordinate runs with the link and along `s = 0` against it. -/
def IsContactDiagram.IsArcBasis {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n d : ℕ} (L : Knot.Link (𝓡 3) M n) (P : Set M)
    (F : Fin d → ℝ × ℝ → M) : Prop :=
  (∀ i, ContinuousOn (F i) (Icc 0 1 ×ˢ Icc (-1) 1) ∧ InjOn (F i) (Icc 0 1 ×ˢ Icc (-1) 1) ∧
    F i '' (Ioo 0 1 ×ˢ Icc (-1) 1) ⊆ P ∧
    IsContactDiagram.RunsWith L (fun u => F i (1, u)) ∧
    IsContactDiagram.RunsWith L (fun u => F i (0, -u))) ∧
  (Pairwise fun i j => Disjoint (F i '' (Icc 0 1 ×ˢ Icc (-1) 1))
    (F j '' (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
  Nonempty (↥(P \ ⋃ i, IsContactDiagram.arc (F i)) ≃ₜ Metric.ball (0 : ℂ) 1)

/-- The family of homeomorphisms `H` *turns the pages* of the open book with binding `L` and
angle `π`: it starts at the identity, fixes the binding pointwise and at time `t` carries each
page onto the page whose angle is larger by `t`.  The homeomorphism `H Real.pi`, applied twice,
carries the page of angle `0` to itself and is there the monodromy of the open book. -/
def IsContactDiagram.IsPageTurn {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} (L : Knot.Link (𝓡 3) M n) (π : M → ℂ)
    (H : ℝ → M ≃ₜ M) : Prop :=
  Continuous (fun p : ℝ × M => H p.1 p.2) ∧ (∀ q, H 0 q = q) ∧
  (∀ t, ∀ q ∈ ⋃ i, range (L i), H t q = q) ∧
  ∀ t, ∀ q ∉ ⋃ i, range (L i), π (H t q) = Circle.exp t * π q

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The diagram `D` of the manifold `-Y` with its generator `x` is the *diagram and the
distinguished generator of the contact structure* of `α` on `Y` built from an open book that
supports it and a basis `a i` of arcs of a page.  Let `P` be the page of angle `π`.  The Heegaard
surface is made of `P`, the page of angle `0` and the binding; the lower body is the part with
angles in `[π, 2π]`.  Let `b i` be a small push of `a i` with ends moved along the oriented
binding, meeting it once, at `x i`.  Let `τ` be a half turn of the pages fixing the binding, so
that `τ ∘ τ` is the monodromy on the page of angle `0`.  The upper circle `i` is the arc `a i`
with its copy `τ⁻¹ (a i)` on that page, and the lower circle `i` is the arc `b i` with `τ (b i)`,
the image of the copy of `b i` under the monodromy.  The basepoint is on `P` off the strips
between the arcs.

See more: standard textbooks
See more: Honda, Kazez, Matić, On the contact class in Heegaard Floer homology, §3.1
Convention: Honda–Kazez–Matić's `(Σ, β, α, z)`, page `S × {1/2}` at angle `π`, any binding and genus, not Ozsváth–Szabó's fibred-knot diagram; monodromy: that of any continuous page turn fixing the binding, so fixed up to isotopy; strips may be only topological, circles smooth, transverse by the diagram. -/
def IsContactDiagram (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (D : AnalyticDiagram (-o))
    (x : D.Generator) : Prop :=
  ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (π : M → ℂ),
    Manifold3.IsSupportingOpenBook o α L π ∧
    D.upperBody = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (π q).im} ∧
    D.lowerBody = {q | q ∈ ⋃ i, range (L i) ∨ (π q).im ≤ 0} ∧
    ∃ (H : ℝ → M ≃ₜ M) (F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M)
      (p : Fin (D.genus + 1 - 1) → D.Surface),
      IsContactDiagram.IsPageTurn L π H ∧
      IsContactDiagram.IsArcBasis L ({q | π q = -1} \ ⋃ i, range (L i)) F ∧
      (∀ i, range (D.inclusion ∘ D.upper i) =
        IsContactDiagram.arc (F i) ∪ H Real.pi ⁻¹' IsContactDiagram.arc (F i)) ∧
      (∀ i, range (D.inclusion ∘ D.lower i) =
        IsContactDiagram.push (F i) ∪ H Real.pi '' IsContactDiagram.push (F i)) ∧
      (D.inclusion D.basepoint ∈
        ({q | π q = -1} \ ⋃ i, range (L i)) \ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
      (∀ i, D.inclusion (p i) = F i (1 / 2, 0)) ∧ SymmetricProductSpace.mk p = x.1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The generator `x` of a model `X` of the symmetric product is a cycle of the hat complex, the
complex of the level `0`, and is a boundary of it. -/
def IsBoundaryGenerator.model {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (z : S)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x : ↥(torus.model q a ∩ torus.model q b)) : Prop :=
  let δ := levelDifferential
    (fun u v : ↥(torus.model q a ∩ torus.model q b) => levelCount q a b z J (u : X) (v : X))
    Flavour.hat.levels
  let e := Finsupp.single (x, (⟨0, rfl⟩ : Flavour.hat.levels)) (1 : ZMod 2)
  δ e = 0 ∧ e ∈ LinearMap.range δ

/-- The generator `x` of `T_α ∩ T_β` is *a cycle whose class in `ĤF` is zero*: in the hat complex
over the field with two elements its differential vanishes and it is a boundary.  The differential
sends a generator to the sum, over generators `y` and classes `φ` of Whitney disks to `y` of
Maslov index one missing the basepoint, of `#(M_J(φ) / ℝ) · y`.

See more: ozsvath-szabo-heegaard-floer-homologies p.8
Convention: over F₂; any curves, basepoint and path, the source's for an admissible diagram and generic path. Else defaults: infinite moduli or sums, ambiguous index, multiplicity not unique give zero; a class without index is not excluded; if ∂² ≠ 0 it still reads ∂x = 0 and x ∈ im ∂. -/
def IsBoundaryGenerator [RiemannSurface S] [Nonempty S] (a b : Fin d → Set S) (z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x : ↥(torus a ∩ torus b)) : Prop :=
  IsBoundaryGenerator.model SymmetricProductSpace.mk a b z J x

end HeegaardFloer
