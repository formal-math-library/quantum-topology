import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Stratified bordisms and defect data

A stratification with labelled and oriented strata is given point by point: the dimension and the
label of the stratum, and a multivector for its orientation.  The file defines closed stratified
manifolds and bordisms between them, with collars along which the bordism is a product.

Local models of stratifications come by recursion on the dimension, as cylinders over the models of
one dimension less and cones over the spheres that these model.  Defect data consist of label sets
for the strata and, for every label of a point, of the class of the labelled spheres around such a
point.
-/

open Set Topology CategoryTheory Manifold
open scoped Manifold ContDiff

noncomputable section

universe u v

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

/-- A stratification of `M` with labelled and oriented strata, given point by point. -/
structure OrientedStratification (L : ℕ → Type u) (E : Type*) (M : Type v) [AddCommGroup E]
    [Module ℝ E] where
  /-- The dimension of the stratum at a point, together with the label of the stratum. -/
  label : M → Σ j, L j
  /-- The orientation of the stratum at a point, as a multivector of the model space. -/
  orient : M → ExteriorAlgebra ℝ E

/-- A subset of `ℝⁿ` with a stratification, used as a local model. -/
structure StratifiedModel (L : ℕ → Type u) (n : ℕ) where
  /-- The subset. -/
  carrier : Set (Fin n → ℝ)
  /-- The stratification, given at all points of `ℝⁿ`. -/
  strat : OrientedStratification L (Fin n → ℝ) (Fin n → ℝ)

namespace OrientedStratification

variable {L : ℕ → Type u} {E H M E' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']

/-- The map `f` carries the stratification `s` to `s'` at the points of `U`: it keeps the labels,
and the orientation of `s'` at `f x` is a positive multiple of the image of that of `s` at `x` under
the derivative of `f`. -/
def IsPreservedBy (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (s : OrientedStratification L E M) (s' : OrientedStratification L E' M') (f : M → M')
    (U : Set M) : Prop :=
  ∀ x ∈ U, s'.label (f x) = s.label x ∧ ∃ c : ℝ, 0 < c ∧
    s'.orient (f x) = c • ExteriorAlgebra.map (show E →L[ℝ] E' from mfderiv I I' f x).toLinearMap
      (s.orient x)

/-- Near the point `x` the subset `S` looks like one of the models in `N`: a map that is smooth on
the model, embeds it and has injective derivatives there takes it onto a neighbourhood of `x` in `S`
and carries its stratification to `s`. -/
def IsModelledAt {n : ℕ} (N : Set (StratifiedModel L n)) (I : ModelWithCorners ℝ E H)
    (s : OrientedStratification L E M) (S : Set M) (x : M) : Prop :=
  ∃ X ∈ N, ∃ φ : (Fin n → ℝ) → M, MapsTo φ X.carrier S ∧ InjOn φ X.carrier ∧
    IsEmbedding (X.carrier.domRestrict φ) ∧ φ '' X.carrier ∈ 𝓝[S] x ∧
    ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ φ X.carrier ∧
    (∀ y ∈ X.carrier, Function.Injective (mfderiv 𝓘(ℝ, Fin n → ℝ) I φ y)) ∧
    X.strat.IsPreservedBy 𝓘(ℝ, Fin n → ℝ) I s φ X.carrier

/-- The stratum of `x`: the connected component of `x` in the set of the points at which the stratum
has the same dimension as at `x`. -/
def stratum (s : OrientedStratification L E M) (x : M) : Set M :=
  connectedComponentIn {y | (s.label y).1 = (s.label x).1} x

/-- The stratification is one by smooth submanifolds: the points of dimension at most `j` form a
closed set, there are finitely many strata, a stratum that meets the closure of another lies in it,
and every interior point `x` has a neighbourhood among all the points of its dimension `j` that is
an embedded copy of `ℝʲ`, along which the label and the orientation are constant. -/
def IsStratified (I : ModelWithCorners ℝ E H) (s : OrientedStratification L E M) : Prop :=
  (∀ j, IsClosed {x | (s.label x).1 ≤ j}) ∧
    (∀ j, (s.stratum '' {x | (s.label x).1 = j}).Finite) ∧
    (∀ x y, (s.stratum x ∩ closure (s.stratum y)).Nonempty →
      s.stratum x ⊆ closure (s.stratum y)) ∧
    ∀ x ∈ I.interior M, s.IsModelledAt
      {X : StratifiedModel L (s.label x).1 | ∃ ε : ℤˣ, X = ⟨univ, ⟨fun _ => s.label x,
        fun _ => ((ε : ℤ) : ℝ) • ExteriorAlgebra.ιMulti ℝ (s.label x).1 fun i => Pi.single i 1⟩⟩}
      I {y | (s.label y).1 = (s.label x).1} x

/-- The product of a stratification with the line: labels are kept, the dimension of every stratum
grows by one, and the direction of the line comes last in the orientations. -/
def prodReal {M : Type*} (s : OrientedStratification (fun j => L (j + 1)) E M) :
    OrientedStratification L (E × ℝ) (M × ℝ) :=
  ⟨fun x => ⟨(s.label x.1).1 + 1, (s.label x.1).2⟩, fun x =>
    ExteriorAlgebra.map (LinearMap.inl ℝ E ℝ) (s.orient x.1) * ExteriorAlgebra.ι ℝ (0, 1)⟩

/-- The domain of a collar of length `ε`: the times run from `0` on in the direction `σ`. -/
def collarStrip (Y : Type*) (σ ε : ℝ) : Set (Y × ℝ) := univ ×ˢ {t | 0 ≤ σ * t ∧ σ * t < ε}

/-- The map `c` is a collar of the end `i`: near the end it is a smooth embedding of the product of
the end with a half-open interval, onto a neighbourhood of the end, whose derivative is injective at
the end as well, where it is one-sided; and it carries the product stratification to `s`. -/
def IsCollarMap {n : ℕ} {W Y : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (𝔼 n) (EuclideanHalfSpace 1)) W] [TopologicalSpace Y]
    [ChartedSpace (𝔼 n) Y] (s : OrientedStratification L (𝔼 n × 𝔼 1) W)
    (sY : OrientedStratification (fun j => L (j + 1)) (𝔼 n) Y) (i : Y → W) (σ : ℝ) (c : Y × ℝ → W) : Prop :=
  ∃ ε > 0, ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓑 n) ∞ c (collarStrip Y σ ε) ∧
    InjOn c (collarStrip Y σ ε) ∧ c '' collarStrip Y σ ε ∈ 𝓝ˢ (range i) ∧ (∀ y, c (y, 0) = i y) ∧
    ∀ x ∈ collarStrip Y σ ε, Function.Injective
        (mfderivWithin ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓑 n) c (collarStrip Y σ ε) x) ∧
      s.label (c x) = sY.prodReal.label x ∧ ∃ a : ℝ, 0 < a ∧ s.orient (c x) =
        a • ExteriorAlgebra.map (show 𝔼 n × ℝ →L[ℝ] 𝔼 n × 𝔼 1 from
          mfderivWithin ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓑 n) c (collarStrip Y σ ε) x).toLinearMap
            (sY.prodReal.orient x)

/-- Some map is a collar of the end `i` in the direction `σ`, in the sense of
`OrientedStratification.IsCollarMap`. -/
def IsCollar {n : ℕ} {W Y : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (𝔼 n) (EuclideanHalfSpace 1)) W] [TopologicalSpace Y]
    [ChartedSpace (𝔼 n) Y] (s : OrientedStratification L (𝔼 n × 𝔼 1) W)
    (sY : OrientedStratification (fun j => L (j + 1)) (𝔼 n) Y) (i : Y → W) (σ : ℝ) : Prop :=
  ∃ c : Y × ℝ → W, s.IsCollarMap sY i σ c

end OrientedStratification

/-- A closed stratified manifold of dimension `n` with labelled strata and a smooth underlying
manifold. The strata are the components of the level sets of the dimension of the label: finitely
many, subject to the frontier condition, each a smooth submanifold along which the label and the
orientation are locally constant. A top stratum has an orientation of its own, which need not be
that of the manifold and may differ from one stratum to the next.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.7
Convention: the manifold is smooth and the strata carry labels, constant sets of labels giving the unlabelled notion; `OrientedStratified.Closed` is the notion for topological manifolds. -/
structure StratifiedClosedManifold (L : ℕ → Type u) (n : ℕ) where
  /-- The underlying closed manifold. -/
  base : ClosedOrientedManifold.{v} n
  /-- The stratification. -/
  strat : OrientedStratification L (𝔼 n) base
  isStratified : strat.IsStratified (𝓡 n)

/-- A stratified bordism with labelled strata and a smooth underlying bordism: a stratification
of the interior, every stratum with an orientation of its own, and collars of the two ends along
which it is the product of the stratified ends with an interval, the label of dimension one more
and the direction of the bordism last in the orientations. The collars are data. The morphisms of the
source are the classes of such bordisms up to isomorphism; no classes are taken here.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9
Convention: the source's n is n + 1; the manifold is smooth and the strata carry labels; the incoming collar runs over non-negative and the outgoing over non-positive times; `OrientedStratified.Bord` is the notion for topological manifolds. -/
structure StratifiedCobordism {L : ℕ → Type u} {n : ℕ}
    (Y₀ Y₁ : StratifiedClosedManifold.{u, v} (fun j => L (j + 1)) n) where
  /-- The underlying bordism. -/
  toCobordism : Y₀.base.Cobordism Y₁.base
  /-- The stratification. -/
  strat : OrientedStratification L (𝔼 n × 𝔼 1) toCobordism.W
  isStratified : strat.IsStratified (𝓑 n)
  /-- The collar of the incoming end. -/
  collarIn : Y₀.base × ℝ → toCobordism.W
  /-- The collar of the outgoing end. -/
  collarOut : Y₁.base × ℝ → toCobordism.W
  isCollarMap_in : strat.IsCollarMap Y₀.strat toCobordism.inclIn 1 collarIn
  isCollarMap_out : strat.IsCollarMap Y₁.strat toCobordism.inclOut (-1) collarOut

/-- The unit sphere of dimension `n` in `ℝⁿ⁺¹`, for the Euclidean norm. -/
def unitSphere (n : ℕ) : Set (Fin (n + 1) → ℝ) := {y | ‖(WithLp.toLp 2 y : 𝔼 (n + 1))‖ = 1}

/-- The label sets with `L₀` in dimension `0` and `L j` in dimension `j + 1`. -/
def consLabels (L₀ : Type u) (L : ℕ → Type u) : ℕ → Type u
  | 0 => L₀
  | j + 1 => L j

namespace StratifiedModel

variable {L : ℕ → Type u} {n : ℕ}

/-- The point as a model in dimension `0`, with the label `x` and the sign `ε`. -/
def point (x : L 0) (ε : ℤˣ) : StratifiedModel L 0 :=
  ⟨univ, ⟨fun _ => ⟨0, x⟩, fun _ => algebraMap ℝ _ ((ε : ℤ) : ℝ)⟩⟩

/-- The inclusion of `ℝⁿ` into `ℝⁿ⁺¹` as the vectors whose last coordinate is `0`. -/
def snocZero (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  LinearMap.pi fun i => if h : (i : ℕ) < n then LinearMap.proj ⟨i, h⟩ else 0

/-- The product of a model with the interval `(-1, 1)` for the last coordinate: labels are kept, the
dimension of every stratum grows by one, and the last coordinate comes last in the orientations. -/
def cylinder (X : StratifiedModel (fun j => L (j + 1)) n) : StratifiedModel L (n + 1) where
  carrier := {y | Fin.init y ∈ X.carrier ∧ y (Fin.last n) ∈ Ioo (-1) 1}
  strat := ⟨fun y => ⟨(X.strat.label (Fin.init y)).1 + 1, (X.strat.label (Fin.init y)).2⟩,
    fun y => ExteriorAlgebra.map (snocZero n) (X.strat.orient (Fin.init y)) *
      ExteriorAlgebra.ι ℝ (Pi.single (Fin.last n) 1)⟩

open scoped Classical in
/-- The cone over a stratified sphere, on the open unit ball. The centre is a stratum with the label
`c` and the sign `ε`. Every other point has the label of its projection to the sphere, in one
dimension more, and the radial direction comes last in its orientation. -/
def cone (S : OrientedStratification (fun j => L (j + 1)) (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ))
    (c : L 0) (ε : ℤˣ) : StratifiedModel L (n + 1) where
  carrier := {y | ‖(WithLp.toLp 2 y : 𝔼 (n + 1))‖ < 1}
  strat := ⟨fun y => if y = 0 then ⟨0, c⟩ else
      ⟨(S.label (‖(WithLp.toLp 2 y : 𝔼 (n + 1))‖⁻¹ • y)).1 + 1,
        (S.label (‖(WithLp.toLp 2 y : 𝔼 (n + 1))‖⁻¹ • y)).2⟩,
    fun y => if y = 0 then algebraMap ℝ _ ((ε : ℤ) : ℝ) else
      S.orient (‖(WithLp.toLp 2 y : 𝔼 (n + 1))‖⁻¹ • y) * ExteriorAlgebra.ι ℝ y⟩

end StratifiedModel

/-- The sphere of dimension `0` in the line: the positive point has the label `b` and the sign `1`,
the negative point the label `a` and the sign `-1`. -/
def orientedSphereZero {L : ℕ → Type u} (a b : L 0) :
    OrientedStratification L (Fin 1 → ℝ) (Fin 1 → ℝ) :=
  ⟨fun y => if 0 < y 0 then ⟨0, b⟩ else ⟨0, a⟩, fun y => if 0 < y 0 then 1 else -1⟩

/-- The stratifications of the unit sphere of dimension `n` that look like a model in `N` at every
point, and at whose points of dimension `n` the orientation followed by the outward normal is that
of `ℝⁿ⁺¹`. So the top strata carry the orientation of the sphere, as the defect bordisms of the
source do.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.11 -/
def modelledSpheres {L : ℕ → Type u} {n : ℕ} (N : Set (StratifiedModel L n)) :
    Set (OrientedStratification L (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ)) :=
  {S | ∀ p ∈ unitSphere n, S.IsModelledAt N 𝓘(ℝ, Fin (n + 1) → ℝ) (unitSphere n) p ∧
    ((S.label p).1 = n → ∃ c : ℝ, 0 < c ∧ S.orient p * ExteriorAlgebra.ι ℝ p =
      c • ExteriorAlgebra.ιMulti ℝ (n + 1) fun i => Pi.single i 1)}

/-- The local models for unlabelled stratifications in dimension `n + 1`, by recursion. In dimension
one they are the interval with its standard orientation and the interval with a point of either sign
in the middle; then the cylinders over the previous models, and the cones over the spheres modelled
on these. -/
def localNeighbourhoods : (n : ℕ) → Set (StratifiedModel (fun _ => PUnit.{1}) (n + 1))
  | 0 => {.cylinder (.point () 1), .cone (orientedSphereZero () ()) () 1,
      .cone (orientedSphereZero () ()) () (-1)}
  | n + 1 => StratifiedModel.cylinder '' localNeighbourhoods n ∪
      {X | ∃ S ∈ modelledSpheres (localNeighbourhoods n), ∃ ε, X = .cone S () ε}

/-- The stratified spheres of dimension `n + 1` modelled on `localNeighbourhoods n`. -/
def defectSpheres (n : ℕ) := modelledSpheres (localNeighbourhoods n)

/-- One step of the recursion for defect data: the data in dimension `n`, with the local models and
the classes of stratified spheres that belong to them. -/
structure DefectLevel (n : ℕ) where
  /-- The defect data of dimension `n`. -/
  Data : Type (u + 1)
  /-- The labels for the strata of each dimension. -/
  labels : Data → ℕ → Type u
  /-- The local models in `ℝⁿ`. -/
  models : ∀ D, Set (StratifiedModel (labels D) n)
  /-- The classes of stratified spheres of dimension `n`. -/
  Sphere : Data → Type u
  /-- The relation between a class and the stratified spheres that represent it. -/
  IsRep : ∀ D, Sphere D →
    OrientedStratification (labels D) (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) → Prop
  /-- The relation between a class and its dual. -/
  Dual : ∀ D, Sphere D → Sphere D → Prop

/-- The map `g` is a morphism of stratified spheres: it is continuous on the sphere and keeps the
labels, and at each point `p` its restriction to the points of the dimension of `p` is smooth, with
a derivative that preserves the orientation of the stratum. It need not be smooth across strata. -/
def OrientedStratification.IsSphereMap {L : ℕ → Type u} {n : ℕ}
    (S T : OrientedStratification L (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ))
    (g : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) : Prop :=
  ContinuousOn g (unitSphere n) ∧ MapsTo g (unitSphere n) (unitSphere n) ∧ ∀ p ∈ unitSphere n,
    T.label (g p) = S.label p ∧
    ContDiffWithinAt ℝ ∞ g {q ∈ unitSphere n | (S.label q).1 = (S.label p).1} p ∧
    ∃ A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ),
      HasFDerivWithinAt g A {q ∈ unitSphere n | (S.label q).1 = (S.label p).1} p ∧
      ∃ c : ℝ, 0 < c ∧ T.orient (g p) = c • ExteriorAlgebra.map A.toLinearMap (S.orient p)

/-- Two stratified spheres are isomorphic: a homeomorphism of the sphere keeps the labels and
restricts to diffeomorphisms of the strata that preserve their orientations. The angles at which
strata meet play no part, since the homeomorphism need not be smooth across strata. -/
def OrientedStratification.SphereIso {L : ℕ → Type u} {n : ℕ}
    (S T : OrientedStratification L (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ)) : Prop :=
  ∃ g g' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ), S.IsSphereMap T g ∧ T.IsSphereMap S g' ∧
    InvOn g' g (unitSphere n) (unitSphere n)

/-- The mirror image of a stratified sphere under the reflection of the first coordinate, with the
image of every orientation reversed. -/
def OrientedStratification.rev {L : ℕ → Type u} {n : ℕ}
    (S : OrientedStratification L (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ)) :
    OrientedStratification L (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) :=
  let r : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    LinearMap.pi fun i => if i = 0 then -LinearMap.proj i else LinearMap.proj i
  ⟨fun p => S.label (r p), fun p => -ExteriorAlgebra.map r (S.orient (r p))⟩

namespace DefectLevel

variable {n : ℕ} (P : DefectLevel.{u} n)

/-- The step in dimension `0`. The data are a nonempty set of labels for points, and the models are
points of both signs. A class of spheres is a pair of labels, that of the negative point first, and
its dual is the pair in the other order. -/
def base : DefectLevel.{u} 0 where
  Data := {L : Type u // Nonempty L}
  labels D := consLabels D.1 fun _ => PEmpty
  models _ := {X | ∃ x ε, X = .point x ε}
  Sphere D := D.1 × D.1
  IsRep _ c S := S = orientedSphereZero c.1 c.2
  Dual _ c c' := c' = (c.2, c.1)

/-- The data of the next dimension: data `d` of the present one, a set of labels for points, and for
each of these labels and each sign a class of stratified spheres, where the class for the sign `-1`
is dual to the class for `1`. -/
def NextData : Type (u + 1) :=
  Σ d : P.Data, Σ L₀ : Type u, {f : L₀ → ℤˣ → P.Sphere d // ∀ x, P.Dual d (f x 1) (f x (-1))}

/-- The local models of the next dimension: the cylinders over the present models, and the cones
over the spheres that represent the class of the label and the sign of the cone point. -/
def nextModels (D : P.NextData) : Set (StratifiedModel (consLabels D.2.1 (P.labels D.1)) (n + 1)) :=
  StratifiedModel.cylinder '' P.models D.1 ∪
    {X | ∃ x ε S, P.IsRep D.1 (D.2.2.1 x ε) S ∧ X = .cone S x ε}

/-- The next step of the recursion. A class of spheres consists of isomorphic stratifications
modelled on `nextModels`, and its dual is the class of their mirror images. -/
def next : DefectLevel.{u} (n + 1) where
  Data := P.NextData
  labels D := consLabels D.2.1 (P.labels D.1)
  models := P.nextModels
  Sphere D := Quot fun S T : modelledSpheres (P.nextModels D) => S.1.SphereIso T.1
  IsRep D c S := ∃ h : S ∈ modelledSpheres (P.nextModels D), Quot.mk _ ⟨S, h⟩ = c
  Dual D c c' := ∀ S (h : S ∈ modelledSpheres (P.nextModels D)), Quot.mk _ ⟨S, h⟩ = c →
    ∃ h' : S.rev ∈ modelledSpheres (P.nextModels D), Quot.mk _ ⟨S.rev, h'⟩ = c'

end DefectLevel

/-- The step of the recursion for defect data in dimension `n`. -/
def defectLevel : (n : ℕ) → DefectLevel.{u} n
  | 0 => .base
  | n + 1 => (defectLevel n).next

/-- Defect data of dimension `n`, by recursion on the dimension: labels for the strata of every
dimension, and for every label of a point and every sign the class of the stratified spheres around
a point with this label and sign. -/
def DefectData (n : ℕ) : Type (u + 1) := (defectLevel.{u} n).Data

namespace DefectData

variable {n : ℕ}

/-- The labels for the strata of each dimension. -/
def labels (D : DefectData.{u} n) : ℕ → Type u := (defectLevel n).labels D

/-- The classes of stratified spheres of dimension `n` that belong to `D`. -/
def SphereClass (D : DefectData.{u} n) : Type u := (defectLevel n).Sphere D

/-- The defect data of one dimension less from which `D` is built: its labels in dimension `j` are
those of `D` in dimension `j + 1`. -/
def boundary (D : DefectData.{u} (n + 1)) : DefectData.{u} n :=
  (show (defectLevel n).NextData from D).1

/-- The class of the stratified spheres around a point with a given label and sign. -/
def adjacencyMap (D : DefectData.{u} (n + 1)) : D.labels 0 → ℤˣ → D.boundary.SphereClass :=
  (show (defectLevel n).NextData from D).2.2.1

/-- The class of the stratified spheres around a positive point with the label `x`. -/
def adjacency (D : DefectData.{u} (n + 1)) (x : D.labels 0) : D.boundary.SphereClass :=
  D.adjacencyMap x 1

/-- The label on the negative side of a positive point with the label `x`. -/
def source (D : DefectData.{u} 1) (x : D.labels 0) : D.labels 1 := (D.adjacency x).1

/-- The label on the positive side of a positive point with the label `x`. -/
def target (D : DefectData.{u} 1) (x : D.labels 0) : D.labels 1 := (D.adjacency x).2

/-- The class of the stratified circles around a positive point with the label `x`. -/
def junction (D : DefectData.{u} 2) (x : D.labels 0) : D.boundary.SphereClass :=
  D.adjacencyMap x 1

/-- The local models that have the label `x` at the origin, restricted to the open unit ball. -/
def defectBalls (D : DefectData.{u} n) {i : ℕ} (x : D.labels i) :
    Set (StratifiedModel D.labels n) :=
  {B | ∃ X ∈ (defectLevel n).models D, X.strat.label 0 = ⟨i, x⟩ ∧
    B = ⟨X.carrier ∩ {y | ‖(WithLp.toLp 2 y : 𝔼 n)‖ < 1}, X.strat⟩}

end DefectData
