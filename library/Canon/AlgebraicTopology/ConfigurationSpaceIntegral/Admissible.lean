import Canon.Geometry.Manifold.Diffeomorph.DiskBundle
import Canon.Geometry.Manifold.Chain.Boundary
import Canon.Geometry.Manifold.Chain.Intersection
import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson
import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson.FiberwiseBoundary
import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson.TwoPointBlowUp
import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.TrivalentDiagram
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere


open Set Function
open scoped Classical Manifold ContDiff Topology

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝓠" n:max => modelWithCornersEuclideanQuadrant n
local notation "𝕊" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation "FM₂" => SphereConfigurationSpace.FultonMacPherson (_ + 1) 2

universe u

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {n : ℕ}

def GeometricChain.IsInvariant (f : X → X) (hf : ContMDiff I I ∞ f)
    (c : GeometricChain.{u} I X n) : Prop :=
  Finsupp.mapDomain (fun σ ↦
    { σ with toFun := f ∘ σ.toFun, contMDiff_toFun := hf.comp σ.contMDiff_toFun }) c = c

variable (I X) in
structure AntipodalSphereBundle (Y : Type*) [TopologicalSpace Y] (d : ℕ) where
  proj : X → Y
  antipode : X → X
  contMDiff_antipode : ContMDiff I I ∞ antipode
  proj_antipode : ∀ x, proj (antipode x) = proj x
  trivAt : Y → Bundle.Trivialization (Metric.sphere (0 : 𝔼 d) 1) proj
  mem_baseSet_trivAt : ∀ y, y ∈ (trivAt y).baseSet
  trivAt_antipode : ∀ y, ∀ x ∈ (trivAt y).source, (trivAt y (antipode x)).2 = -(trivAt y x).2

/-- The chain `c` of the total space of the sphere bundle `S` is an **admissible section**: it is
invariant under the antipodal map of the fibres. This is all that the source asks of it, so the
chain zero is one too, and an admissible section need not come from a section of `S`.

See more: watanabe-smale-conjecture-disproof p.7 -/
def GeometricChain.IsAdmissibleSection {Y : Type*} [TopologicalSpace Y] {d : ℕ}
    (S : AntipodalSphereBundle I X Y d) (c : GeometricChain.{u} I X n) : Prop :=
  c.IsInvariant S.antipode S.contMDiff_antipode

variable {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {q r m : ℕ} {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ (𝔼 (q * r)) HX)
  [ChartedSpace HX X] {IY : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace HY Y]

def OrientedCornerMap.pullbackIntersectionNumber
    (oX : X → _root_.Orientation ℝ (𝔼 (q * r)) (Fin (q * r)))
    (oY : Y → _root_.Orientation ℝ EY (Fin (m + r)))
    (φ : Fin q → X → Y) (σ : Fin q → OrientedCornerMap.{u} IY Y m) : ℤ :=
  ∑ᶠ (cp : X × ∀ j, (σ j).carrier) (_ : ∀ j, φ j cp.1 = (σ j).toFun (cp.2 j)),
  (∏ j, if (σ j).orientation (cp.2 j) = (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.orientation
    then 1 else -1) *
  ((SignType.sign (Module.Ray.someVector (oX cp.1) fun i ↦ EuclideanSpace.basisFun _ ℝ i) :
    SignType) : ℤ) *
  ((SignType.sign (∑ s : Equiv.Perm (Fin (q * r)), ((Equiv.Perm.sign s : ℤ) : ℝ) *
    ∏ j, Module.Ray.someVector (oY (φ j cp.1)) (Fin.append
      (fun i ↦ (mfderiv (𝓠 m) IY (σ j).toFun (cp.2 j) (EuclideanSpace.basisFun _ ℝ i) : EY))
      (fun a ↦ (mfderiv IX IY (φ j) cp.1
        (EuclideanSpace.basisFun (Fin (q * r)) ℝ (s (finProdFinEquiv (j, a)))) : EY)))) :
    SignType) : ℤ)

def GeometricChain.pullbackIntersection
    (oX : X → _root_.Orientation ℝ (𝔼 (q * r)) (Fin (q * r)))
    (oY : Y → _root_.Orientation ℝ EY (Fin (m + r)))
    (φ : Fin q → X → Y) (θ : Fin q → GeometricChain.{u} IY Y m) : ℚ :=
  ∑ σ ∈ Fintype.piFinset fun j ↦ (θ j).support,
    (∏ j, θ j (σ j)) * OrientedCornerMap.pullbackIntersectionNumber IX oX oY φ σ

end Manifold

open Manifold SphereConfigurationSpace SphereConfigurationSpace.FultonMacPherson

def SphereConfigurationSpace.FultonMacPherson.restrict {d m n : ℕ} (τ : Fin m ↪ Fin n)
    (p : FultonMacPherson d n) : FultonMacPherson d m :=
  ⟨_, map_mem_closure (f := fun q : type_of% p.1 ↦ (fun o ↦ q.1 (o.map τ),
      fun i j ↦ q.2.1 (i.map τ) (j.map τ), fun i j k ↦ q.2.2 (i.map τ) (j.map τ) (k.map τ)))
    (t := range fun c : SphereConfigurationSpace d m ↦ fmCoord (withInfty c)) (by fun_prop) p.2 (by
      rintro _ ⟨c, rfl⟩
      exact ⟨⟨c.1 ∘ τ, c.2.comp τ.injective⟩, (congrArg fmCoord (funext fun o ↦ by cases o <;> rfl :
        withInfty (⟨c.1 ∘ τ, c.2.comp τ.injective⟩ : SphereConfigurationSpace d m) =
          withInfty c ∘ Option.map τ)).trans rfl⟩)⟩

def TrivalentDiagramSpace.normalizedGraphSum (k : ℕ) (f : LabelledTrivalentGraph k → ℚ) :
    TrivalentDiagramSpace k :=
  (2 ^ (3 * k) * (2 * k).factorial * (3 * k).factorial : ℚ)⁻¹ •
    ∑ᶠ Γ, f Γ • TrivalentDiagramSpace.mk k (GraphVectorSpace.of Γ)

namespace ComplementaryLemmas

variable {k : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant k) B]

/-- The chain `c` of `X` is **transverse to the part of `X` over the boundary** of the manifold with
corners `B`, for a map `f` from `X` to `B`: at every point of a piece that goes to a boundary point
`b` of `B`, the differential of the map of the piece to `B` takes the tangent space of the piece
onto the normal space of the stratum of `b`. The whole tangent space has to be taken: the stratum of
such a point of the piece is tangent to the stratum of `b`. -/
def IsTransverseOverBoundary {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {n : ℕ} (f : X → B) (c : GeometricChain.{u} I X n) : Prop :=
  ∀ σ ∈ c.support, ∀ p, f (σ.toFun p) ∈ (𝓠 k).boundary B →
    LinearMap.range (ContinuousLinearMap.toLinearMap (@id (𝔼 n →L[ℝ] 𝔼 k)
      (mfderiv (𝓠 n) (𝓠 k) (f ∘ σ.toFun) p))) ⊔
      cornerTangent (chartAt (EuclideanQuadrant k) (f (σ.toFun p)) (f (σ.toFun p))) = ⊤

variable {d n : ℕ} {Z : DiskBundle (𝓠 k) B (d + 1)} (F : Z.FultonMacPhersonBundleCore 2)

/-- The points `(x_1, x_2)` of `EC̄_2(π)` with `x_1 = x_2 ≠ ∞`: the interior of the face `SΔ_E` of
the collisions of the two points. -/
def openDiagonal : Set F.TotalSpace :=
  F.toFiberBundleCore.fiberwiseBoundaryOf
    {p | p.1.1 (some 0) = p.1.1 (some 1) ∧ p.1.1 (some 0) ≠ EuclideanSpace.northPole (d + 1)}

/-- The face `SΔ_E` of `EC̄_2(π)`: the collisions `x_1 = x_2 ≠ ∞` of the two points, and their
limits in the fibres. -/
def diagonalFace : Set F.TotalSpace :=
  F.toFiberBundleCore.fiberwiseBoundaryOf (face {some 0, some 1})

section SmoothBundle

attribute [local instance] Manifold.RealBlowUp.topologicalSpace Manifold.RealBlowUp.chartedSpace

/-- The smooth structure of `EC̄_2(π)` and its orientation `oE` are **those of the bundle** `π`. The
smooth structure of the fibre `C̄_2(S^{d+1}, ∞)` is that of the iterated blow-up `T`, and the base
has the orientation `oB`. A local trivialisation over an open subset `U` of the base is a
diffeomorphism to `U × C̄_2(S^{d+1}, ∞)`. It takes `oE` to the orientation of `U` followed by that
of the sphere for the point `x_1` and for the point `x_2`, wherever these are distinct points other
than `∞`. -/
def IsSmoothBundle [IsManifold (𝓠 k) ∞ B] (oB : Manifold.Orientation (𝓠 k) B)
    (T : TwoPointBlowUp (d + 1) (𝓠 (2 * (d + 1))) (𝓠 (2 * (d + 1))) (𝓠 (d + 1))) {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H F.TotalSpace] [IsManifold I ∞ F.TotalSpace]
    (oE : Manifold.Orientation I F.TotalSpace) : Prop :=
  ∀ i, let e := F.toFiberBundleCore.localTriv i
    ContMDiffOn I ((𝓠 k).prod (𝓠 (2 * (d + 1)))) ∞
      (fun x ↦ ((e x).1, T.homeomorph.symm (e x).2)) e.source ∧
    ContMDiffOn ((𝓠 k).prod (𝓠 (2 * (d + 1)))) I ∞
      (fun y ↦ e.toOpenPartialHomeomorph.symm (y.1, T.homeomorph y.2)) (e.baseSet ×ˢ univ) ∧
    ∀ x ∈ e.source, x ∉ F.fiberwiseBoundaryFM →
      oE.PreservesAt (oB.prod ((sphereOrientation (d + 1)).prod (sphereOrientation (d + 1))))
        (fun y ↦ ((e y).1, (e y).2.1.1 (some 0), (e y).2.1.1 (some 1))) x

end SmoothBundle

variable {F} {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (𝔼 (n + 1 + d)) H}
  [ChartedSpace H F.TotalSpace] [IsManifold I ∞ F.TotalSpace]

variable (F) in
/-- The chain `c` of the fibrewise boundary of `EC̄_2(π)` is the **fundamental chain of
`φ₀⁻¹{a, -a}`**, outside the interior of `SΔ_E`: its pieces cover this set once, with coefficient
`1`, and are oriented as a preimage under the Gauss map `φ₀`. A smooth map `g` to the sphere extends
`φ₀` to `EC̄_2(π)` near these points. Where a piece is immersed, an outward vector `ν` in the kernel
of the differential of `g`, a positive frame of the piece and further vectors `w` form a positive
frame of `EC̄_2(π)` exactly when `g` takes `w` to a positive frame of the sphere. -/
def IsGaussChain (oE : Manifold.Orientation I F.TotalSpace) (a : 𝕊 d)
    (c : GeometricChain.{u} I F.TotalSpace n) : Prop :=
  (⋃ σ ∈ c.support, range σ.toFun = {x | x ∉ openDiagonal F ∧ ∃ h : x ∈ F.fiberwiseBoundaryFM,
    gaussMap ⟨_, h⟩ = a ∨ gaussMap ⟨_, h⟩ = -a}) ∧
  (∀ σ ∈ c.support, c σ = 1 ∧ Injective σ.toFun ∧ ∀ τ ∈ c.support, σ ≠ τ →
    Disjoint (σ.toFun '' (𝓠 n).interior σ.carrier) (τ.toFun '' (𝓠 n).interior τ.carrier)) ∧
  ∃ g : F.TotalSpace → 𝕊 d, (∀ x (h : x ∈ F.fiberwiseBoundaryFM), x ∉ openDiagonal F →
      g x = gaussMap ⟨_, h⟩ ∧ ContMDiffAt I 𝓘(ℝ, 𝔼 (d + 1)) ∞ (fun y ↦ (g y : 𝔼 (d + 1))) x) ∧
    ∀ σ ∈ c.support, ∀ p ∈ (𝓠 n).interior σ.carrier,
      let D : 𝔼 n →L[ℝ] 𝔼 (n + 1 + d) := mfderiv (𝓠 n) I σ.toFun p
      let G : 𝔼 (n + 1 + d) →L[ℝ] 𝔼 (d + 1) :=
        mfderiv I 𝓘(ℝ, 𝔼 (d + 1)) (fun y ↦ (g y : 𝔼 (d + 1))) (σ.toFun p)
      Injective D → ∀ ν : 𝔼 (n + 1 + d), G ν = 0 →
        (∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (σ.toFun p) (σ.toFun p) - t • ν ∈ interior (range I)) →
        ∀ e : Fin n → 𝔼 n, 0 < Module.Ray.someVector (σ.orientation p) e →
          ∀ w : Fin d → 𝔼 (n + 1 + d),
            (0 < Module.Ray.someVector (oE.toFun (σ.toFun p)) (fun i ↦ Fin.append
                (Matrix.vecCons ν fun j ↦ D (e j)) w (i.cast finrank_euclideanSpace_fin)) ↔
              0 < EuclideanSpace.sphereOrientationForm d (g (σ.toFun p)) fun j ↦ G (w j))

end ComplementaryLemmas

namespace DiskBundle.FultonMacPhersonBundleCore

variable {k : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant k) B]

def restrict {d m n : ℕ} {Z : DiskBundle (𝓠 k) B d} (F : Z.FultonMacPhersonBundleCore n)
    (F' : Z.FultonMacPhersonBundleCore m) (τ : Fin m ↪ Fin n) (x : F.TotalSpace) : F'.TotalSpace :=
  ⟨x.proj, FultonMacPherson.restrict τ (show FultonMacPherson d n from x.2)⟩

/-- The chain `θ` of `EC̄_2(π)`, of codimension `d` for a bundle `π` with fibre `D^{d+1}` over an
oriented base, is an **admissible propagator**.

* It has a boundary that is the sum of three chains: the fundamental chain `θf` of the part
  `φ₀⁻¹{a, -a}` of the fibrewise boundary outside the interior of `SΔ_E`, for a point `a` of `S^d`;
  a chain `θΔ` of `SΔ_E` that is invariant under the exchange of the two points; and a chain `θB`
  over the boundary of the base `B`.
* The chain `θf + θΔ` is invariant under the exchange of the two points.
* The chains `θ` and `θf + θΔ` are transverse to the part of `EC̄_2(π)` over the boundary of `B`.

The smooth structure of `EC̄_2(π)` and its orientation `oE` are those of the bundle, for the
orientation `oB` of the base and the smooth structure of the fibre that the iterated blow-up `T`
gives. The exchange of the two points is smooth.

See more: watanabe-smale-conjecture-disproof p.7 -/
def IsAdmissiblePropagator [IsManifold (𝓠 k) ∞ B] {d n : ℕ} {Z : DiskBundle (𝓠 k) B (d + 1)}
    (F : Z.FultonMacPhersonBundleCore 2) (oB : Manifold.Orientation (𝓠 k) B)
    (T : TwoPointBlowUp (d + 1) (𝓠 (2 * (d + 1))) (𝓠 (2 * (d + 1))) (𝓠 (d + 1)))
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (𝔼 (n + 1 + d)) H}
    [ChartedSpace H F.TotalSpace] [IsManifold I ∞ F.TotalSpace]
    (oE : Manifold.Orientation I F.TotalSpace)
    (hswap : ContMDiff I I ∞ (F.restrict F (Equiv.swap (0 : Fin 2) 1).toEmbedding))
    (θ : GeometricChain.{u} I F.TotalSpace (n + 1)) : Prop :=
  ComplementaryLemmas.IsSmoothBundle F oB T oE ∧
  ∃ (a : 𝕊 d) (θf θΔ θB : GeometricChain.{u} I F.TotalSpace n),
    ComplementaryLemmas.IsChainBoundary (θf + θΔ + θB) θ ∧ ComplementaryLemmas.IsGaussChain F oE a θf ∧
    (∀ σ ∈ θΔ.support, range σ.toFun ⊆ ComplementaryLemmas.diagonalFace F) ∧ θΔ.IsInvariant _ hswap ∧
    (∀ σ ∈ θB.support, range σ.toFun ⊆ {x | x.proj ∈ (𝓠 k).boundary B}) ∧
    (θf + θΔ).IsInvariant _ hswap ∧
    ComplementaryLemmas.IsTransverseOverBoundary (k := k) (B := B) (fun x : F.TotalSpace ↦ x.proj) θ ∧
    ComplementaryLemmas.IsTransverseOverBoundary (k := k) (B := B) (fun x : F.TotalSpace ↦ x.proj)
      (θf + θΔ)

variable {m : ℕ} {Z : DiskBundle (𝓠 k) B 4} (F : Z.FultonMacPhersonBundleCore (2 * k))
  (F₂ : Z.FultonMacPhersonBundleCore 2) {HX : Type*} [TopologicalSpace HX]
  (IX : ModelWithCorners ℝ (𝔼 (3 * k * 3)) HX) [ChartedSpace HX F.TotalSpace] {EY HY : Type*}
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  [ChartedSpace HY F₂.TotalSpace]
  (oX : F.TotalSpace → Orientation ℝ (𝔼 (3 * k * 3)) (Fin (3 * k * 3)))
  (oY : F₂.TotalSpace → Orientation ℝ EY (Fin (m + 3)))
  (θ : Fin (3 * k) → GeometricChain.{u} IY F₂.TotalSpace m)

def admissibleIntegral (Γ : LabelledTrivalentGraph k) : ℚ :=
  if h : ∀ e, (Γ.1.ends e).out.1 ≠ (Γ.1.ends e).out.2 then
    GeometricChain.pullbackIntersection IX oX oY (fun e ↦ F.restrict F₂
      ⟨![(Γ.1.ends e).out.1, (Γ.1.ends e).out.2], fun i j hij ↦ by
        have := h e
        fin_cases i <;> fin_cases j
        all_goals first
          | rfl
          | exfalso
            simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hij
            first | exact this hij | exact this hij.symm⟩)
      θ
  else 0

def admissibleZ : TrivalentDiagramSpace k :=
  TrivalentDiagramSpace.normalizedGraphSum k (F.admissibleIntegral F₂ IX oX oY θ)

end DiskBundle.FultonMacPhersonBundleCore
