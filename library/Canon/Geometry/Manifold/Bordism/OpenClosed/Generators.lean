import Canon.Geometry.Manifold.Bordism.OpenClosed
import Canon.Geometry.Manifold.MorseTheory.FramedFunction
import Canon.CategoryTheory.Monoidal.Frobenius.Knowledgeable
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Finset.Option

/-!
# Invariants and generators of open-closed cobordisms

* genus, window number and open boundary permutation of a morphism of `2Cob^ext(S)`;
* special Morse functions and the ten generators;
* the alphabet and the height of a decomposition into generators;
* purely open, purely closed and planar open cobordisms, the morphisms of three subcategories.
-/

open Set Topology Manifold
open scoped ContDiff

noncomputable section

universe u v

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def IsNonseparatingCurveSystem {X : Type*} [TopologicalSpace X] (B : Set X) {n : ℕ}
    (c : Fin n → Circle → X) : Prop :=
  (∀ i, IsEmbedding (c i)) ∧ (∀ i, range (c i) ⊆ Bᶜ) ∧
    (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧
    ∀ x ∉ ⋃ i, range (c i), ∀ y ∉ ⋃ i, range (c i), y ∈ connectedComponent x →
      y ∈ connectedComponentIn (⋃ i, range (c i))ᶜ x

namespace OpenClosedCobordism
variable {S : Type v}

def genus (C : OpenClosedCobordism.{u} S) : ℕ :=
  sSup {n | ∃ c : Fin n → Circle → C.carrier,
    IsNonseparatingCurveSystem ((𝓠 2).boundary C.carrier) c}

def windowNumber (C : OpenClosedCobordism.{u} S) (s : S) : ℕ :=
  {c : ConnectedComponents (C.faces.face 1) | C.colouring c = s ∧
    ∃ x, ConnectedComponents.mk x = c ∧ Nonempty (connectedComponent x ≃ₜ Circle)}.ncard

end OpenClosedCobordism

namespace OpenClosedObject
variable {S : Type v} {x y : OpenClosedObject S}

def Hom.genus (f : Hom.{u} x y) : ℕ :=
  sSup {g | ∃ P : HomRep.{u} x y, Quot.mk _ P = f ∧ P.cob.genus = g}

def Hom.windowNumber (f : Hom.{u} x y) (s : S) : ℕ :=
  sSup {k | ∃ P : HomRep.{u} x y, Quot.mk _ P = f ∧ P.cob.windowNumber s = k}

variable (x y) in
/-- The intervals of the black boundary of a morphism from `x` to `y`: the positions of the entries
`1` in the sequence of `x` followed by that of `y`. -/
def openIntervals : Type :=
  {i : Fin (x.length + y.length) // Fin.append x.seq y.seq i = 1}

variable (x) in
/-- The point with the parameter `t` on the interval with position `i`, in the direction that a
cobordism induces on its black boundary: right to left on a source interval, left to right on a
target interval. -/
def intervalPoint (i : ℕ) (t : ℝ) : ℝ² :=
  if i < x.length then !₂[i + 5 / 4 - t / 2, 0] else !₂[i + 3 / 4 + t / 2, 0]

/-- `σ` and `γ` are the open boundary permutation `(σ(f), γ∂(f))` of the cobordism `P`: from the
end of each interval `i`, run in the induced boundary direction, the coloured boundary leads
to the start of the interval `σ i` without meeting the black boundary in between, so `σ i` is
the interval after `i` on its boundary circle; this coloured arc has the colour `γ i`.

See more: lauda-pfeiffer-open-closed-strings p.17
Convention: intervals are labelled by position, source before target; outward vector first on the boundary. So the pair `(γ∂ j, γ∂ (σ⁻¹ j))` of interval `j` is (colour at its end, colour at its start): `(γ₊, γ₋)` on a target, `(γ₋, γ₊)` on a source interval. -/
def HomRep.IsOpenBoundaryPermutation (P : HomRep.{u} x y) (σ : Equiv.Perm (x.openIntervals y))
    (γ : x.openIntervals y → S) : Prop :=
  ∀ i, ∃ a b : P.cob.faces.face 1, (∃ h, P.chart ⟨x.intervalPoint i.1 1, h⟩ = a) ∧
    (∃ h, P.chart ⟨x.intervalPoint (σ i).1 0, h⟩ = b) ∧
    ConnectedComponents.mk a = ConnectedComponents.mk b ∧
    (∀ c : P.cob.faces.face 1, (c : P.cob.carrier) ∈ P.cob.faces.face 0 →
      ConnectedComponents.mk c = ConnectedComponents.mk a → c = a ∨ c = b) ∧
    P.cob.colouring (.mk a) = γ i

/-- `σ` and `γ` are the open boundary permutation of the morphism `f`: that of one, equivalently
of every, cobordism in the class `f`.

See more: lauda-pfeiffer-open-closed-strings p.17
Convention: labels and boundary orientation as for a representing cobordism. -/
def Hom.IsOpenBoundaryPermutation (f : Hom.{u} x y) (σ : Equiv.Perm (x.openIntervals y))
    (γ : x.openIntervals y → S) : Prop :=
  ∃ P : HomRep.{u} x y, Quot.mk _ P = f ∧ P.IsOpenBoundaryPermutation σ γ

/-- A special Morse function on a representing cobordism.

See more: lauda-pfeiffer-open-closed-strings p.18
Convention: away from source and target critical points are those of the tangent cone, nondegenerate on the kernel of `df`. On source and target, where `f` is extreme and every point is critical in that sense, 'no critical point' is read as `df ≠ 0`, as for Morse functions on cobordisms. -/
def HomRep.IsSpecialMorseFunction (P : HomRep.{u} x y) (f : P.cob.carrier → ℝ) : Prop :=
  ContMDiff (𝓠 2) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ p, f p ∈ Icc (0 : ℝ) 1) ∧
    (∀ p, f p = 0 ↔ ∃ q : x.blackBoundary y, (q : ℝ²) ∈ stdOneManifold 0 x.seq ∧ P.chart q = p) ∧
    (∀ p, f p = 1 ↔
      ∃ q : x.blackBoundary y, (q : ℝ²) ∈ stdOneManifold x.length y.seq ∧ P.chart q = p) ∧
    (∀ q, P.chart q ∉ criticalSet (𝓠 2) 𝓘(ℝ, ℝ) f) ∧
    (∀ p ∉ range P.chart, IsConeCriticalPoint (𝓠 2) f p →
      HasNondegenerateKernelHessianAt (𝓠 2) f p) ∧
    InjOn f {p | p ∉ range P.chart ∧ IsConeCriticalPoint (𝓠 2) f p}

end OpenClosedObject

/-- The ten symbols of (2.17), from which the open-closed cobordisms and the knowledgeable
Frobenius algebras are generated: multiplication, comultiplication, unit and counit of the closed
and of the open string, the zipper from the closed to the open string and the cozipper back. The
symbols are distinct when their names are; `OpenClosedGenerator.sourceSeq` and
`OpenClosedGenerator.targetSeq` give the type of each, `OpenClosedGenerator.IsRealisedBy` the
cobordism that bears the name.

See more: lauda-pfeiffer-open-closed-strings p.9
Convention: only the named edges of (2.17), not the structural edges (2.18), (2.19); `ε` runs from its string to the unit, as at the cobordism. -/
inductive OpenClosedGenerator
  | mulClosed
  | comulClosed
  | unitClosed
  | counitClosed
  | mulOpen
  | comulOpen
  | unitOpen
  | counitOpen
  | zipper
  | cozipper
  deriving DecidableEq

namespace OpenClosedGenerator
open OpenClosedObject

instance : Fintype OpenClosedGenerator where
  elems := { val := ↑[mulClosed, comulClosed, unitClosed, counitClosed, mulOpen, comulOpen,
    unitOpen, counitOpen, zipper, cozipper], nodup := by decide }
  complete x := by cases x <;> decide

/-- The source of a generator as a sequence of open strings `A = 1` and closed strings `C = 0`.

See more: lauda-pfeiffer-open-closed-strings p.18
See more: lauda-pfeiffer-open-closed-strings p.17 -/
def sourceSeq : OpenClosedGenerator → List (Fin 2)
  | mulClosed => [0, 0] | comulClosed => [0] | unitClosed => [] | counitClosed => [0]
  | mulOpen => [1, 1] | comulOpen => [1] | unitOpen => [] | counitOpen => [1]
  | zipper => [0] | cozipper => [1]

/-- The target of a generator as a sequence of open strings `A = 1` and closed strings `C = 0`.

See more: lauda-pfeiffer-open-closed-strings p.18
See more: lauda-pfeiffer-open-closed-strings p.17 -/
def targetSeq : OpenClosedGenerator → List (Fin 2)
  | mulClosed => [0] | comulClosed => [0, 0] | unitClosed => [0] | counitClosed => []
  | mulOpen => [1] | comulOpen => [1, 1] | unitOpen => [1] | counitOpen => []
  | zipper => [1] | cozipper => [0]

/-- The cyclic order of the intervals on the boundary of a generator. With the source at the top,
the target at the bottom and the first string on the left, the boundary of the multiplication
runs counterclockwise from the target to the second factor and on to the first factor. -/
def openBoundaryPerm :
    ∀ g : OpenClosedGenerator, Equiv.Perm ((ofSeq g.sourceSeq.get).openIntervals
      (ofSeq g.targetSeq.get))
  | mulOpen => Equiv.Perm.subtypePerm (finRotate 3).symm (by decide)
  | comulOpen => Equiv.Perm.subtypePerm (finRotate 3) (by decide)
  | _ => 1

/-- The surface of a generator as a subset of the plane: the closed disc, except that closed
multiplication and comultiplication have a pair of pants (a disc less two open discs) and the
zipper and cozipper an annulus. -/
def shape : OpenClosedGenerator → Set ℂ
  | mulClosed | comulClosed =>
    Metric.closedBall 0 4 \ (Metric.ball (-2) 1 ∪ Metric.ball 2 1)
  | zipper | cozipper => Metric.closedBall 0 2 \ Metric.ball 0 1
  | _ => Metric.closedBall 0 1

/-- `f` is the generator `g` of `2Cob^ext`: it has the source and the target of `g` and is the
class of a surface of the shape of `g` (disc for `μ_A, Δ_A, η_A, ε_A, η_C, ε_C`, pair of pants
for `μ_C, Δ_C`, annulus for `ı, ı*`) whose intervals follow each other round the boundary as
those of `g`, with the first factor on the left. In particular `μ_A` and its composite with the
exchange of the factors are told apart.

See more: lauda-pfeiffer-open-closed-strings p.18
See more: lauda-pfeiffer-open-closed-strings p.17
Convention: orientation of the plane, source at the top, target at the bottom, outward vector first on the boundary. That such a surface has a special Morse function with one critical point is a property of it and no clause of the definition. -/
def IsRealisedBy (g : OpenClosedGenerator)
    (f : Hom.{u} (ofSeq g.sourceSeq.get) (ofSeq g.targetSeq.get)) : Prop :=
  ∃ P : HomRep.{u} _ _, Quot.mk _ P = f ∧ Nonempty (P.cob.carrier ≃ₜ g.shape) ∧
    P.IsOpenBoundaryPermutation g.openBoundaryPerm fun _ => ()

end OpenClosedGenerator

inductive DecompositionGenerator
  | basic (g : OpenClosedGenerator)
  | closedHandle
  | openHandle
  | zipperCozipper
  deriving DecidableEq

namespace DecompositionGenerator

instance : Fintype DecompositionGenerator where
  elems := { val := ↑[basic .mulClosed, basic .comulClosed, basic .unitClosed,
    basic .counitClosed, basic .mulOpen, basic .comulOpen, basic .unitOpen, basic .counitOpen,
    basic .zipper, basic .cozipper, closedHandle, openHandle, zipperCozipper], nodup := by decide }
  complete x := by
    cases x with
    | basic g => cases g <;> decide
    | _ => decide

def sourceSeq : DecompositionGenerator → List (Fin 2)
  | basic g => g.sourceSeq | closedHandle => [0] | openHandle => [1] | zipperCozipper => [0]

def targetSeq : DecompositionGenerator → List (Fin 2)
  | basic g => g.targetSeq | closedHandle => [0] | openHandle => [1] | zipperCozipper => [0]

end DecompositionGenerator

structure GeneratorDecomposition where
  Occ : Type
  [finite : Finite Occ]
  [decEq : DecidableEq Occ]
  gen : Occ → DecompositionGenerator
  input : ∀ v, Fin (gen v).sourceSeq.length → Option (Σ u, Fin (gen u).targetSeq.length)
  input_seq : ∀ v i u j, input v i = some ⟨u, j⟩ → (gen u).targetSeq.get j = (gen v).sourceSeq.get i
  input_inj : ∀ v i v' i' p, input v i = some p → input v' i' = some p →
    (⟨v, i⟩ : Σ w, Fin (gen w).sourceSeq.length) = ⟨v', i'⟩
  wf : WellFounded fun u v => ∃ i j, input v i = some ⟨u, j⟩
  reduced : ∀ u v,
    (gen u = .basic .comulClosed → gen v = .basic .mulClosed →
      ¬ ∀ i, (input v i).map Sigma.fst = some u) ∧
    (gen u = .basic .comulOpen → gen v = .basic .mulOpen →
      ¬ ∀ i, (input v i).map (fun p => (p.1, p.2.val)) = some (u, i.val)) ∧
    (gen u = .basic .zipper → gen v = .basic .cozipper →
      ¬ ∀ i, (input v i).map Sigma.fst = some u)

namespace GeneratorDecomposition
attribute [instance] finite decEq

def below (D : GeneratorDecomposition) (v : D.Occ) : Finset D.Occ :=
  (Finset.univ.image fun i => (D.input v i).map Sigma.fst).eraseNone

def height (D : GeneratorDecomposition) : D.Occ → ℕ :=
  D.wf.fix fun v ih => if (D.below v).Nonempty then
    1 + ∑ u ∈ (D.below v).attach, ih u.1 (by
      obtain ⟨u, hu⟩ := u
      simp only [below, Finset.mem_eraseNone, Finset.mem_image, Option.map_eq_some_iff] at hu
      obtain ⟨i, -, ⟨u', j⟩, h, rfl⟩ := hu
      exact ⟨i, j, h⟩) else 0

end GeneratorDecomposition

namespace OpenClosedObject
variable {S : Type v} {x y : OpenClosedObject S}

/-- Places a morphism's black boundary along the edges of the strip `ℝ × [0, 1]`: the source where it
stands, at height `0`, and the target moved back by the length of the source and up to height `1`.
Intervals lie on the edges; circles, which no planar cobordism has, keep their form and are only
centred on them. -/
def stripPosition (x : OpenClosedObject S) (q : ℝ²) : ℝ² :=
  open Classical in if q ∈ stdOneManifold 0 x.seq then q else !₂[q 0 - x.length, q 1 + 1]

/-- The coloured boundary of the cobordism is empty. -/
def HomRep.IsPurelyClosed (P : HomRep.{u} x y) : Prop := IsEmpty (P.cob.faces.face 1)

/-- Every component of the cobordism has coloured boundary. -/
def HomRep.IsPurelyOpen (P : HomRep.{u} x y) : Prop :=
  ∀ p, (connectedComponent p ∩ P.cob.faces.face 1).Nonempty

/-- A morphism of `2Cob^closed = 2Cob`, a purely closed cobordism: it goes between sequences of
closed strings and has no coloured boundary.

See more: lauda-pfeiffer-open-closed-strings p.42 -/
def IsPurelyClosed (f : Hom.{u} x y) : Prop :=
  (∀ j, x.seq j = 0) ∧ (∀ j, y.seq j = 0) ∧ ∃ P : HomRep.{u} x y, Quot.mk _ P = f ∧ P.IsPurelyClosed

/-- A morphism of `2Cob^open`, a purely open cobordism: it goes between sequences of open
strings and each of its components has coloured boundary.

See more: lauda-pfeiffer-open-closed-strings p.42
Convention: "of open type only" is read so as to make Corollary 4.5 right: the composites of the four open generators have no closed component, while windows occur among them. -/
def IsPurelyOpen (f : Hom.{u} x y) : Prop :=
  (∀ j, x.seq j = 1) ∧ (∀ j, y.seq j = 1) ∧ ∃ P : HomRep.{u} x y, Quot.mk _ P = f ∧ P.IsPurelyOpen

/-- A morphism of `2Cob^planar`, a planar open cobordism: a purely open cobordism that embeds into
the strip `ℝ × [0, 1]` of the plane with source and target in their standard places. With arbitrary
embeddings the exchange of two open strings would be planar, and the class would not be closed
under composition, as a subcategory needs. -/
def Hom.IsPlanar (f : Hom.{u} x y) : Prop :=
  (∀ j, x.seq j = 1) ∧ (∀ j, y.seq j = 1) ∧
    ∃ P : HomRep.{u} x y, Quot.mk _ P = f ∧ P.IsPurelyOpen ∧ ∃ e : P.cob.carrier → ℝ²,
      IsEmbedding e ∧ (∀ p, e p 1 ∈ Icc (0 : ℝ) 1) ∧ ∀ q, e (P.chart q) = x.stripPosition q

end OpenClosedObject
