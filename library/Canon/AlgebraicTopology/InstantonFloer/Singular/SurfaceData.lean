import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.Geometry.Manifold.SubmanifoldTubularNeighborhood
import Canon.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.VectorBundle.Riemannian

open Bundle Topology MulOpposite Manifold
open scoped ContDiff

namespace InstantonFloer

/-- The tangential coordinates `(q₀, q₁)` of `q ∈ ℝ⁴` in the local model `ℝ² × ℂ ⊇ ℝ² × 0` of an
embedded surface.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Definition 2.1.
Catalogue: qt-def-singular-bundle-data-on-x-sigma. -/
def tangentCoord (q : EuclideanSpace ℝ (Fin 4)) : ℝ × ℝ := (q 0, q 1)

/-- The normal coordinate `z = q₂ + i q₃ ∈ ℂ` of `q ∈ ℝ⁴` in the local model of an embedded
surface; the surface is `z = 0`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Definition 2.1.
Catalogue: qt-def-singular-bundle-data-on-x-sigma. -/
def normalCoord (q : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨q 2, q 3⟩

end InstantonFloer

namespace TangentOrientation

variable {X : Type} [TopologicalSpace X] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) 1 X]

/-- A map `φ : ℝⁿ → X` is a positive chart for the orientation `o`: at every `q`, the images
`dφ_q(e_i)` of the standard basis form a basis of `T_{φ q} X`, and it is positive for `o`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Definition 2.1.
Catalogue: qt-def-singular-bundle-data-on-x-sigma. -/
def IsPositiveChart (o : TangentOrientation (𝓡 n) X n) (φ : EuclideanSpace ℝ (Fin n) → X) :
    Prop :=
  ∀ q, ∃ b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) (φ q)),
    (∀ i, b i = mfderiv (𝓡 n) (𝓡 n) φ q (EuclideanSpace.single i 1)) ∧
      b.orientation = o.toFun (φ q)

end TangentOrientation

namespace InstantonFloer

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {F : Type} [TopologicalSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The map `t` is a tubular neighbourhood of the immersed surface `i : F → X` and identifies the
normal spaces with the normal directions in `X`: its derivative at zero along the class of a normal
vector `w` is `w` up to a tangent vector of the surface.  As `t` is an embedding, so is `i`. -/
def IsNormalTube (i : C^∞⟮𝓡 2, F; 𝓡 4, X⟯)
    (t : quotientNormalBundle.Space (𝓡 4) i (quotientNormalBundle (𝓡 2) (𝓡 4) i).1 → X) : Prop :=
  IsSmoothImmersion (𝓡 2) (𝓡 4) i ∧ IsTubularNeighborhood (𝓡 2) (𝓡 4) i t ∧
    ∀ (x : F) (w : TangentSpace (𝓡 4) (i x)), ∃ u ∈ quotientNormalBundle.tangent (𝓡 2) (𝓡 4) i x,
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun r : ℝ => t (quotientNormalBundle.mk (𝓡 4) i _ x (r • w))) 0
        (ContinuousLinearMap.toSpanSingleton ℝ (w + u))

variable [RiemannianBundle (fun x : X => TangentSpace (𝓡 4) x)]

/-- Singular bundle data on `(X, Σ)`, for a 4-manifold `X` with an orientation `o` and a Riemannian
metric and the image `Σ` of an embedded surface `i : F → X` with a tubular neighbourhood `t`:
(a) a double cover `Σ_Δ → Σ`, and with it the space `X_Δ` in which each point of `Σ` is replaced by
the two points above it;
(b) an `SO(3)`-bundle `P_Δ` on `X_Δ`;
(c) a plane bundle `Q̃ → Σ_Δ` with a metric, the orientations of whose fibres are identified with
those of `Σ`;
(d) an isometry `ρ` of the normal planes with the planes of multiples of orientation-reversing
isometries between the fibres of `Q̃` at the two points above a point of `Σ`, which is compatible
with the orientations, with `ρ(v)` and `ρ(v)` in the other direction inverse for unit vectors `v`;
(e) an embedding of the plane bundle `Q_Δ` in the bundle of Euclidean 3-spaces that belongs to
`P_Δ`, over the neighbourhood `ν_Δ` of the vectors `v` with `‖v‖ < 1`.  The fibre of `Q_Δ` at `v` is
that of `Q̃`, and off `Σ` those of the two points are identified by `ρ(v / ‖v‖)`.  The embedding is
given in each frame `r` of `P_Δ` at the point `v`.

See more: kronheimer-mrowka-unknot-detector p.8
See more: kronheimer-mrowka-unknot-detector p.7; kronheimer-mrowka-unknot-detector p.8 ; kronheimer-mrowka-unknot-detector p.9
Convention: `PU(2)` is `SO(3)`, and an `O(2)`-reduction is given by its plane bundle in the bundle of 3-spaces; bundles are topological; the identification of orientations is continuous by (d); `X` need not be compact; the normal vectors of length less than one stand for the disc bundle. -/
structure SurfaceBundleData [IsManifold (𝓡 2) ∞ F] (o : TangentOrientation (𝓡 4) X 4)
    {i : C^∞⟮𝓡 2, F; 𝓡 4, X⟯}
    {t : quotientNormalBundle.Space (𝓡 4) i (quotientNormalBundle (𝓡 2) (𝓡 4) i).1 → X}
    (ht : IsNormalTube i t) where
  /-- (a) The double cover `Σ_Δ`. -/
  E : Type
  [topE : TopologicalSpace E]
  /-- The covering map `Σ_Δ → Σ`. -/
  cover : E → F
  isDoubleCover : IsDoubleCover cover
  /-- (b) The bundle `P_Δ → X_Δ`. -/
  bundle : SO3Bundle (NonHausdorffDouble (Set.range i) (Set.rangeFactorization i ∘ cover))
  /-- (c) The fibres of the plane bundle `Q̃ → Σ_Δ`. -/
  plane : E → Type
  [normedPlane : ∀ e, NormedAddCommGroup (plane e)]
  [innerPlane : ∀ e, InnerProductSpace ℝ (plane e)]
  [topPlane : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) plane)]
  [fiberBundle : FiberBundle (EuclideanSpace ℝ (Fin 2)) plane]
  [vectorBundle : VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) plane]
  [riemannianPlane : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) plane]
  /-- The orientations of the fibres of `Q̃` are identified with those of `Σ`. -/
  orient : ∀ {x : F} (e : cover ⁻¹' {x}),
    Orientation ℝ (TangentSpace (𝓡 2) x) (Fin 2) ≃ Orientation ℝ (plane e) (Fin 2)
  /-- (d) The maps `ρ(v)` from the plane at `e'` to that at `e`, for the normal vectors `v`. -/
  rho : ∀ {x : F} (e e' : cover ⁻¹' {x}), e ≠ e' →
    normalSpace (𝓡 2) (𝓡 4) i x →ₗ[ℝ] plane e' →ₗ[ℝ] plane e
  /-- They are multiples of isometries. -/
  norm_rho : ∀ {x : F} (e e' : cover ⁻¹' {x}) (h : e ≠ e') v w, ‖rho e e' h v w‖ = ‖v‖ * ‖w‖
  rho_rho : ∀ {x : F} (e e' : cover ⁻¹' {x}) (h : e ≠ e') v w, ‖v‖ = 1 →
    rho e e' h v (rho e' e h.symm v w) = w
  /-- They reverse orientation. -/
  reverses_rho : ∀ {x : F} (e e' : cover ⁻¹' {x}) (h : e ≠ e') v
    (θ : Orientation ℝ (TangentSpace (𝓡 2) x) (Fin 2)) (c : Module.Basis (Fin 2) ℝ (plane e))
    (c' : Module.Basis (Fin 2) ℝ (plane e')), (∀ j, c j = rho e e' h v (c' j)) →
      c'.orientation = orient e' θ → c.orientation = -orient e θ
  /-- Evaluation at `w` carries the orientation of the normal plane to that of the plane at `e`. -/
  orientation_rho : ∀ {x : F} (e e' : cover ⁻¹' {x}) (h : e ≠ e') (w : plane e')
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x))
    (n : Module.Basis (Fin 2) ℝ (normalSpace (𝓡 2) (𝓡 4) i x))
    (a : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (i x)))
    (c : Module.Basis (Fin 2) ℝ (plane e)),
    (∀ j, a (Fin.castAdd 2 j) = mfderiv (𝓡 2) (𝓡 4) i x (b j)) → (∀ j, a (Fin.natAdd 2 j) = n j) →
      (∀ j, c j = rho e e' h (n j) w) →
        (a.orientation = o.toFun (i x) ↔ c.orientation = orient e b.orientation)
  continuous_rho : ∀ (T : Type) [TopologicalSpace T] (e : T → E)
    (w : T → TotalSpace (EuclideanSpace ℝ (Fin 2)) plane) (h : ∀ s, cover (w s).proj = cover (e s))
    (hne : ∀ s, (⟨e s, rfl⟩ : cover ⁻¹' {cover (e s)}) ≠ ⟨(w s).proj, h s⟩)
    (v : ∀ s, normalSpace (𝓡 2) (𝓡 4) i (cover (e s))), Continuous e → Continuous w →
      (Continuous fun s => (⟨cover (e s), (v s).1⟩ : TotalSpace (EuclideanSpace ℝ (Fin 4))
        (i *ᵖ (TangentSpace (𝓡 4) : X → Type)))) →
      Continuous fun s =>
        (⟨e s, rho _ _ (hne s) (v s) (w s).2⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) plane)
  /-- (e) The embedding of the fibre of `Q_Δ` at `v` in the frame `r`. -/
  embed : ∀ {x : F} (e : cover ⁻¹' {x}) (v : normalSpace (𝓡 2) (𝓡 4) i x), ‖v‖ < 1 →
    ∀ r : bundle.E, bundle.proj r = NonHausdorffDouble.ofSection (fun _ => e.1)
      (t (quotientNormalBundle.mk (𝓡 4) i _ x v.1)) → plane e →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)
  embed_smul : ∀ {x : F} (e : cover ⁻¹' {x}) v hv r hr (k : SO3) w,
    (embed e v hv r hr w).ofLp = k.1.mulVec
      (embed e v hv (op k • r) ((bundle.proj_smul _ _).trans hr) w).ofLp
  embed_rho : ∀ {x : F} (e e' : cover ⁻¹' {x}) (h : e ≠ e') v hv r hr hr' w, v ≠ 0 →
    embed e v hv r hr (rho e e' h (‖v‖⁻¹ • v) w) = embed e' v hv r hr' w
  continuous_embed : ∀ (T : Type) [TopologicalSpace T]
    (w : T → TotalSpace (EuclideanSpace ℝ (Fin 2)) plane)
    (v : ∀ s, normalSpace (𝓡 2) (𝓡 4) i (cover (w s).proj)) (hv : ∀ s, ‖v s‖ < 1)
    (r : T → bundle.E) (hr : ∀ s, bundle.proj (r s) = NonHausdorffDouble.ofSection
      (fun _ => (w s).proj) (t (quotientNormalBundle.mk (𝓡 4) i _ (cover (w s).proj) (v s).1))),
      Continuous w → Continuous r →
        Continuous fun s => embed ⟨(w s).proj, rfl⟩ (v s) (hv s) (r s) (hr s) (w s).2

end InstantonFloer
