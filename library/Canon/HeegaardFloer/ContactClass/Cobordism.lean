/-
The class of an open book defined through the turned two-handle along its binding.
-/
import Canon.FloerAnalysis.Naturality.IntegralLift
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.HeegaardFloer.Invariance
import Canon.HeegaardFloer.PlusGenerator
import Canon.Manifold3.Contact
import Canon.Manifold3.PageFraming
import Canon.Surface.Basic

/-!
# The class of an open book through its two-handle

Surgery on the connected binding of an open book, framed by the page, is a two-handle cobordism
from `Y` to a fibred manifold `Y₀`.  Read backwards it gives a map from `ĤF(-Y₀)` to `ĤF(-Y)`.
The class of the open book modulo two is the image of the reduction of the homogeneous class of
the fibred structure that generates the plus group over the integers.

## Main definitions

* `HeegaardFloer.IsExtendedFibration W T c π π₀`: `π₀` continues `π` over the surgered manifold.
* `HeegaardFloer.BindingSurgery X K π`: page-framed surgery on `K` with the fibration and a normal
  field of its fibres; `HeegaardFloer.BindingSurgery.canonicalClass` is the structure of that field.
* `HeegaardFloer.AnalyticDiagram.ReducesModTwo c e`: the reduction of classes of one diagram.
* `HeegaardFloer.IsCobordismClass α σ or₀ e`: `e` is that image, in `ĤF(-Y)` over the field with two
  elements, for an open book that supports the contact structure of `α`.
-/

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace HeegaardFloer

open FloerAnalysis

/-- For the maps `out`, `top` of the two manifolds into the cobordism and the solid torus `S`:
the map `π₀` is a smooth submersion to the unit circle with the values of `π` at the points that
are those of the first manifold off `S`. -/
def IsExtendedFibration.model {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M₀ : Type*} [TopologicalSpace M₀]
    [ChartedSpace H M₀] {M N : Type*} (out : M₀ → N) (top : M → N) (S : Set M) (π : M → ℂ)
    (π₀ : M₀ → ℂ) : Prop :=
  ContMDiff I 𝓘(ℝ, ℂ) ∞ π₀ ∧ (∀ x, ‖π₀ x‖ = 1 ∧ mfderiv I 𝓘(ℝ, ℂ) π₀ x ≠ 0) ∧
    ∀ x ∉ S, ∀ x₀, out x₀ = top x → π₀ x₀ = π x

/-- The map `π₀` on the outgoing end of a two-handle cobordism *extends the fibration* `π` *of the
complement of the knot*: it is a smooth submersion onto the unit circle, and at a point that
comes from a point of the incoming end off the closed tube it has the value of `π` there.

See more: ozsvath-szabo-heegaard-floer-homologies p.9 ; ozsvath-szabo-genus-bounds p.16
Convention: for page-framed surgery on the binding of an open book this is the fibration by capped pages, which is unique up to isotopy; stated for any cobordism, tube and map of the cylinder; a submersion of a closed manifold to the circle is a bundle. -/
def IsExtendedFibration {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
    (W : BasedCobordism X X₀) (T : Knot.Tube K)
    (c : X.carrier × unitInterval → W.bordism.carrier) (π : X.carrier → ℂ)
    (π₀ : X₀.carrier → ℂ) : Prop :=
  IsExtendedFibration.model (𝓡 3) W.bordism.outEnd (fun x => c (x, 1)) T.closedTube π π₀

/-- The field `u` crosses the fibres of the map `π₀` to the circle in the direction of increasing
angle: the derivative of the angle along it is positive everywhere. -/
def BindingSurgery.IsPositive {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M₀ : Type*} [TopologicalSpace M₀]
    [ChartedSpace H M₀] (π₀ : M₀ → ℂ) (u : ∀ x : M₀, TangentSpace I x) : Prop :=
  ∀ x, 0 < (starRingEnd ℂ (π₀ x) * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) π₀ x (u x))).im

/-- A *surgery on the binding* `K` *framed by the pages* of the fibration `π` of its complement in
`(Y, w)`: the based manifold `Y₀`, the two-handle cobordism to it along the page framing, the
fibration of `Y₀` that continues `π` with closed fibres, and a field positively transverse to
these fibres.

See more: ozsvath-szabo-heegaard-floer-homologies p.9 ; ozsvath-szabo-genus-bounds p.16
Convention: the fibration and the normal field are data, unique up to isotopy and homotopy; for an open book with connected binding such a surgery exists, which is a theorem, not built in. -/
structure BindingSurgery (X : BasedThreeManifold) (K : Knot.Link (𝓡 3) X.carrier 1)
    (π : X.carrier → ℂ) where
  /-- The manifold `Y₀` that the surgery gives. -/
  result : BasedThreeManifold
  /-- The cobordism `W₀` of the two-handle. -/
  cobordism : BasedCobordism X result
  /-- The tube of the framing, whose parallel lies in a page. -/
  tube : {T : Knot.Tube K // Manifold3.IsPageFramed K π T}
  /-- The cylinder in the cobordism. -/
  cylinder : X.carrier × unitInterval → cobordism.bordism.carrier
  /-- The cobordism is that of the two-handle along the tube. -/
  isTwoHandle : cobordism.IsTwoHandle tube.1 cylinder
  /-- The fibration of `Y₀`. -/
  fibration : result.carrier → ℂ
  /-- It continues the given one. -/
  isExtended : IsExtendedFibration cobordism tube.1 cylinder π fibration
  /-- The normal field of the fibres, with the proof that it is a field for `Spin^c` structures
  and that it is positive. -/
  normal : {u : ∀ x : result.carrier, TangentSpace (𝓡 3) x //
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u ∧
      BindingSurgery.IsPositive (𝓡 3) fibration u}

/-- The *canonical* `Spin^c` *structure* `k(π₀)` of the fibred manifold of a surgery on a binding:
the class of the normal field of the fibres.

See more: ozsvath-szabo-heegaard-floer-homologies p.9
Convention: the same class of fields serves for both orientations of `Y₀`; the normal points along increasing angle, so that on `-Y₀` it restricts with the positive normal of the contact planes of `-Y`. -/
def BindingSurgery.canonicalClass {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
    {π : X.carrier → ℂ} (S : BindingSurgery X K π) :
    Manifold.VectorFieldClass (𝓡 3) S.result.carrier :=
  SmoothEulerStructure.mk S.normal.1 S.normal.2.1

/-- The class `c` of `ĤF` over the integers of a diagram *reduces modulo two* to the class `e` over
the field with two elements: some cycle in `c` has a cycle in `e` as its reduction.

See more: standard textbooks
Convention: `FloerAnalysis.IsModTwoReduction` for the two complexes of one diagram, path and set of generators; a relation, the graph of the natural map where the signed count is finite and reduces to the count modulo two. -/
def AnalyticDiagram.ReducesModTwo {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} {or : D.Orientations}
    {J : D.StructurePath} {G : Set D.Generator} (c : D.integralHomology or J Flavour.hat G)
    (e : D.homology J Flavour.hat G) : Prop :=
  IsModTwoReduction c e

/-- The space `S` is a closed orientable surface of genus at least two, the kind of fibre for
which the class of an open book is defined. -/
def IsCobordismClass.HasHighGenus (S : Type*) [TopologicalSpace S] : Prop :=
  ∃ g, 2 ≤ g ∧ Surface.IsOfType S g 0 0

/-- For groups `A₀ i`, a property `gen` of their elements, the relation `red₀` of reduction and the
possible maps `isMap` of the reduced groups: some element of `A₀ i` with the property has a
reduction and some map is possible, and `e` is the value of all maps at all reductions of elements
with the property, whatever the index. -/
def IsCobordismClass.model {ι : Type*} {A₀ : ι → Type*} {B₀ B : Type*} (gen : ∀ i, A₀ i → Prop)
    (red₀ : ∀ i, A₀ i → B₀ → Prop) (isMap : (B₀ → B) → Prop) (i : ι) (e : B) : Prop :=
  (∃ h₀ g m, gen i h₀ ∧ red₀ i h₀ g ∧ isMap m) ∧
    ∀ j h₀ g m, gen j h₀ → red₀ j h₀ g → isMap m → m g = e

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}
  {S : BindingSurgery X K π}
  {D₀ : AnalyticDiagram (-S.result.orientation)}
  {J₀ : ℝ → ∀ x : SymmetricProductSpace D₀.Surface (D₀.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x}
  {D : AnalyticDiagram (-X.orientation)}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}

/-- The class `e` of `ĤF(-Y)`, on all generators, is `F_W(c₀)`: the map of the two-handle cobordism
turned around carries to `e` the reduction of `c₀`, a homogeneous class of `ĤF(-Y₀, k)` over `ℤ`,
`k` the canonical structure, whose image generates `HF⁺(-Y₀, k)`.  There is a `c₀` for the
orientations `or₀`, and every choice of `c₀`, for any orientations, gives `e`.  The fibre of `Y₀`,
a page capped off, has genus at least two. -/
def IsCobordismClass.IsImage (σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J)
    (or₀ : D₀.Orientations) (e : D.homology J Flavour.hat Set.univ) : Prop :=
  let k := S.canonicalClass
  IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1} ∧ IsCobordismClass.model
    (fun or (h₀ : D₀.integralHomology or J₀ Flavour.hat (D₀.spinGenerators k)) =>
      D₀.IsHomogeneousGenerator or J₀ (D₀.spinGenerators k) h₀)
    (fun _ h₀ (g : D₀.homology J₀ Flavour.hat (D₀.spinGenerators k)) => IsModTwoReduction h₀ g)
    (fun f => ∃ m, σ.IsMap (D₀.spinGenerators k) Set.univ m ∧ f = ⇑m)
    or₀ e

/-- With coefficients in `ℤ/2`, where no sign is left to choose, the class `e` of `ĤF(-Y)`, on
all generators, is the *contact class* `c(ξ)` of the contact structure `ξ` of `α` on `Y`, got from
the surgery `S` on the connected binding of an open book that supports `ξ`: it is `F_W(c₀)`, the
image of the canonical class of `-Y₀` under the two-handle turned around, for generic paths `J₀`
and `J`.  The fibre of `Y₀`, a page capped off, has genus at least two.

See more: ozsvath-szabo-genus-bounds p.16 ; ozsvath-szabo-heegaard-floer-homologies p.9 ; ozsvath-szabo-heegaard-floer-homologies p.8
Convention: the ℤ/2 version, allowed on p.8, of the p.9 element over ℤ up to sign: weaker data, so its non-vanishing says the more; c₀ is over ℤ, reduced, for any orientations of its group; the map is summed over all `Spin^c` of the cobordism; below genus two, outside the source, nothing qualifies. -/
def IsCobordismClass (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J)
    (or₀ : D₀.Orientations) (e : D.homology J Flavour.hat Set.univ) : Prop :=
  Manifold3.IsSupportingOpenBook X.orientation α K π ∧
    J₀ ∈ GenericPaths D₀ ∧ J ∈ GenericPaths D ∧ IsCobordismClass.IsImage σ or₀ e

end HeegaardFloer
