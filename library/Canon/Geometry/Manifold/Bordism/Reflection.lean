import Canon.Geometry.Manifold.Bordism.ArrowOfTime
import Canon.Geometry.Manifold.Bordism.HnStructure
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Objects of the bordism category of `Hₙ`-manifolds: duality and bar data

Fix a symmetry type `ρ : G → O(n)`.  We introduce the objects of the bordism category
`Bord⟨n-1,n⟩(Hₙ)` of Freed and Hopkins.

As in `HnManifold`, an `Hₙ`-structure lives on the orthonormal frames, so all manifolds below are
Riemannian.

Objects are presented as zero sets of time functions on `Hₙ`-manifolds, together with an arrow of
time.

## Main definitions

* `Bordism.HnObject`: the objects.
* `Bordism.HnObject.dual`: duals.
* `Bordism.GeometricHnObject`: the analogue with connections.
* `Bordism.BarData`: the twist of the symmetry group that describes opposite structures.
-/

open Set Function Topology
  Manifold CategoryTheory MulOpposite
open scoped ContDiff

noncomputable section

universe u

namespace HnManifold

attribute [scoped instance] topologicalSpace chartedSpace
  isManifold riemannianBundle isContMDiffRiemannianBundle
  isContinuousRiemannianBundle

end HnManifold

open scoped HnManifold Bundle

variable {n : ℕ} {G : Type u}
  [Group G] [TopologicalSpace G] {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}
  {H H' : Type*} [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {I' :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}

namespace HnManifold

/-- The smooth metric on an `Hₙ`-manifold is also a `C¹` metric, which is the regularity assumed
for Levi-Civita connections. -/
instance isContMDiffRiemannianBundle_one
    (M : HnManifold.{u} I ρ) : IsContMDiffRiemannianBundle I 1
      (EuclideanSpace ℝ (Fin n)) (fun m : M.carrier ↦ TangentSpace I m) := by
  have hsmooth : (1 : WithTop ℕ∞) ≤ ∞ := by
    exact_mod_cast le_top
  exact .of_le (n := ∞) (h := M.isContMDiffRiemannianBundle) hsmooth

/-- Let `C` be a cylinder over the zero set of the time function `c` on `B`, with height `h` and
projection `r : C → B`.  This auxiliary condition says that the lift `R` of `r` identifies the
`Hₙ`-structures through the isomorphism `TC ≅ ℝ ⊕ TY` whose components are `dh` and the tangential
part of `dr`.

Explicitly, the image of a tangent vector `u` of `C` at `w` is the vector at `r w` with `dc`-value
`dh(u)` and with the same component along the level set as `dr(u)`.  Whenever `θ` maps a frame of
`C` to the class of `(z, o)`, the orthonormalisation of its image is mapped by `θ'` to the class of
`(R z, o)`. -/
structure IsCylinderLift
    (C : HnManifold.{u} I ρ) (B : HnManifold.{u} I' ρ) (c : B.carrier → ℝ)
    (h : C.carrier → ℝ) (r : C.carrier → B.carrier)
    (R : C.hnStructure.bundle.E → B.hnStructure.bundle.E) : Prop where
  /-- `c` is smooth. -/
  contMDiff_time :
    ContMDiff I' 𝓘(ℝ, ℝ) ∞ c
  /-- `h` is smooth. -/
  contMDiff_height :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ h
  /-- `r` is smooth. -/
  contMDiff_projection :
    ContMDiff I I' ∞ r
  /-- `R` is continuous. -/
  continuous_lift : Continuous R
  /-- `R` covers `r`. -/
  proj_lift : ∀ z,
    B.hnStructure.bundle.proj (R z) = r (C.hnStructure.bundle.proj z)
  /-- `R` commutes with the action of `G`. -/
  lift_smul : ∀ z (a : G),
    R (op a • z) = op a • R z
  /-- `R` is compatible with the passage from frames of `C` to frames of `B`. -/
  exists_frame :
    ∀ w (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I w)) z o,
      C.hnStructure.θ ⟨w, b⟩ = PrincipalBundle.extendGroup.mk ρ (z, o) →
        ∃ (y : Fin n → TangentSpace I' (r w))
          (b' : OrthonormalBasis (Fin n) ℝ (TangentSpace I' (r w))),
          (∀ j, mfderiv I' 𝓘(ℝ, ℝ) c (r w) (y j) = mfderiv I 𝓘(ℝ, ℝ) h w (b j) ∧
            ∀ d, mfderiv I' 𝓘(ℝ, ℝ) c (r w) d = 0 →
              inner ℝ (y j - mfderiv I I' r w (b j)) d = 0) ∧
          (b'.toBasis.toMatrix y).PosDef ∧
            B.hnStructure.θ ⟨r w, b'⟩ =
              PrincipalBundle.extendGroup.mk ρ (R z, o)

end HnManifold

namespace Bordism

/-- Objects of `Bord⟨n-1,n⟩(Hₙ)`.  Such an object is a closed manifold `Y` of dimension `n-1`, an
`Hₙ`-structure on `ℝ ⊕ TY`, and an arrow of time, meaning an orientation of the line `ℝ`.  We
realise `Y` inside an `Hₙ`-manifold as the compact zero set of a time function that is regular
there.  The ambient tangent bundle then restricts to `ℝ ⊕ TY`, where `ℝ` points towards increasing
time.  A time function that never vanishes is allowed, and it presents the empty manifold as an
object.

See more: freed-hopkins-reflection-positivity-invertible-phases p.16
Convention: `Y` comes with an ambient manifold and metric, of which only the germ along `Y` matters; the ambient manifold has a point even if `Y` has none, so that a map to it can be written down on all of a bordism. -/
structure HnObject
    (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) where
  /-- The ambient `Hₙ`-manifold containing `Y`. -/
  germ :
    HnManifold.{u} (𝓡 n) ρ
  [t2Space : T2Space germ.carrier]
  /-- The ambient manifold is never empty, even when `Y` is. -/
  [nonempty : Nonempty germ.carrier]
  /-- The time function, whose zero set is `Y`. -/
  time : germ.carrier → ℝ
  /-- Time is a smooth function. -/
  contMDiff_time :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ time
  /-- The zero set `Y` is compact. -/
  isCompact_time :
    IsCompact (time ⁻¹' {0})
  /-- The differential of time vanishes nowhere on `Y`. -/
  mfderiv_time_ne_zero : ∀ x, time x = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) time x ≠ 0
  /-- The arrow of time, where the standard orientation means towards positive time. -/
  arrow : ArrowOfTime (time ⁻¹' {0})

/-- The dual object `Y^∨`, obtained by reversing the arrow of time and leaving the manifold and its
`Hₙ`-structure as they are.

See more: freed-hopkins-reflection-positivity-invertible-phases p.27 -/
def HnObject.dual
    (A : HnObject.{u} ρ) : HnObject ρ :=
  { A with arrow := ⟨fun x ↦ -A.arrow.orientation x, A.arrow.isLocallyConstant.comp _⟩ }

/-- At a point of the object `A`, the tangent vector `u` lies on the side singled out by the arrow
of time. -/
def HnObject.PointsForward (A : HnObject.{u} ρ)
    (a : A.time ⁻¹' {0}) (u : TangentSpace (𝓡 n) a.1) : Prop :=
  A.arrow.orientation a =
      (Module.Basis.singleton (Fin 1) ℝ).orientation ↔
    (0 : ℝ) < mfderiv (𝓡 n) 𝓘(ℝ, ℝ) A.time a.1 u

variable [NeZero n]
  {ι κ ν : Type*}

namespace HnBordismCategory

/-- The tensor product on objects, which is disjoint union: one family is appended to the other.

See more: freed-hopkins-reflection-positivity-invertible-phases p.16 -/
abbrev tensorObj
    (A B : Σ m, Fin m → HnObject.{u} ρ) :
    Σ m, Fin m → HnObject.{u} ρ :=
  ⟨A.1 + B.1, Fin.append A.2 B.2⟩

end HnBordismCategory

section Geometric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {S : Type*} [TopologicalSpace S]
variable (J : ModelWithCorners ℝ F S)
variable [ChartedSpace S G] [LieGroup J ∞ G]

/-- Objects of the geometric bordism category `Bord^∇⟨n-1,n⟩(Hₙ)`.  Such an object is a closed
`(n-1)`-manifold with an arrow of time, lying in an `n`-manifold that carries a differential
`Hₙ`-structure.  The total space of the principal bundle is a smooth manifold modelled on `ℝⁿ`
times the model space of `G`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.17
See more: freed-hopkins-reflection-positivity-invertible-phases p.18
See more: freed-hopkins-reflection-positivity-invertible-phases p.16
Convention: the germ is given by a representing manifold, and no isomorphism of objects is formed here; `ρ` is smooth, as a homomorphism of Lie groups. -/
structure GeometricHnObject
    (hJ : ∀ i j, ContMDiff J 𝓘(ℝ, ℝ) ∞
      fun a : G ↦ (ρ a : Matrix (Fin n) (Fin n) ℝ) i j)
    extends HnObject.{u} ρ where
  /-- An atlas on the total space of the principal bundle. -/
  [chartedSpaceBundle : ChartedSpace
    (ModelProd (EuclideanSpace ℝ (Fin n)) S) germ.hnStructure.bundle.E]
  /-- The atlas on the total space is smooth. -/
  [isManifoldBundle :
    IsManifold ((𝓡 n).prod J) ∞ germ.hnStructure.bundle.E]
  /-- Smoothness of the principal bundle. -/
  isSmooth_bundle :
    germ.hnStructure.bundle.IsSmooth (𝓡 n) J ((𝓡 n).prod J)
  /-- The differential refinement of the `Hₙ`-structure near the object. -/
  differential :
    DifferentialHnStructure J ((𝓡 n).prod J) hJ germ.hnStructure isSmooth_bundle

variable {J}
variable {hJ : ∀ i j, ContMDiff J 𝓘(ℝ, ℝ) ∞
  fun a : G ↦ (ρ a : Matrix (Fin n) (Fin n) ℝ) i j}

/-- The atlas on the total space of the principal bundle of a geometric object, as an instance. -/
instance GeometricHnObject.instChartedSpaceBundle
    (A : GeometricHnObject.{u} J hJ) : ChartedSpace
      (ModelProd (EuclideanSpace ℝ (Fin n)) S) A.germ.hnStructure.bundle.E :=
  A.chartedSpaceBundle

/-- Smoothness of the total space of the principal bundle of a geometric object, as an
instance. -/
instance GeometricHnObject.instIsManifoldBundle
    (A : GeometricHnObject.{u} J hJ) :
    IsManifold ((𝓡 n).prod J) ∞ A.germ.hnStructure.bundle.E :=
  A.isManifoldBundle

end Geometric

/-- A twist of the symmetry group `G` through which the opposite of an `Hₙ`-structure can be
described.  It consists of the reflection `σ` of the first coordinate axis, an involution `φ` of
`G` covering conjugation by `σ`, and a central element `k₀` in the kernel of `r` which measures the
difference between an element reversing the first axis and its image under `φ`.  In these terms the
opposite structure keeps the bundle and lets `G` act on it through `φ` (Remark 4.2 of Freed and
Hopkins).

Only the twist is recorded here.  The opposite structure is not defined by these data: the source
builds it from the stage of the symmetry type three dimensions higher, and `HnStructure.opposite`
is that construction.  In the source it is proved that `φ` is an involution and that it fixes every
element fixing the first axis, and the law for `k₀` follows from the formulas given there.  We take
these laws as part of the data, and do not prove that such data exist for every symmetry type.

See more: freed-hopkins-reflection-positivity-invertible-phases p.26
Convention: the opposite structure is presented by this twist, not by the extension of the
symmetry type to higher dimensions. -/
structure BarData
    (r : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) where
  /-- The involution of the symmetry group. -/
  φ : G ≃ₜ* G
  /-- The reflection of the first axis. -/
  σ :
    Matrix.orthogonalGroup (Fin n) ℝ
  /-- As a matrix, `σ` is diagonal with first entry `-1` and all others `1`. -/
  σ_eq_diagonal :
    (σ : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal fun i : Fin n ↦ if i = 0 then -1 else 1
  /-- Under `r`, the automorphism `φ` becomes conjugation by `σ`. -/
  ρ_φ : ∀ a, r (φ a) = σ * r a * σ⁻¹
  /-- Applying `φ` twice gives the identity. -/
  φ_φ : ∀ a, φ (φ a) = a
  /-- Elements acting trivially on the first basis vector are fixed by `φ`. -/
  φ_eq_self : ∀ a, (r a : Matrix (Fin n) (Fin n) ℝ).mulVec (Pi.single 0 1) = Pi.single 0 1 →
    φ a = a
  /-- The element comparing lifted reflections with their conjugates. -/
  k₀ : G
  /-- `k₀` is in the kernel of `r`. -/
  ρ_k₀ : r k₀ = 1
  /-- `k₀` commutes with all of `G`. -/
  k₀_mul_comm : ∀ a, k₀ * a = a * k₀
  /-- If `a` sends the first basis vector to its negative, then `a` and `φ a` differ by `k₀`. -/
  mul_φ_inv_eq_k₀ : ∀ a,
    (r a : Matrix (Fin n) (Fin n) ℝ).mulVec (Pi.single 0 1) = -Pi.single 0 1 →
      a * (φ a)⁻¹ = k₀

end Bordism
