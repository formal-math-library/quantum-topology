import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

open Metric Set ContDiff

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
noncomputable section

/-- The `k`-jets of `g` on `s`, as functions on `s` with the topology of uniform convergence.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
def smoothJetsOn {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (s : Set V) (g : V → F) (k : ℕ) :
    UniformFun s (ContinuousMultilinearMap ℝ (fun _ : Fin k => V) F) :=
  UniformFun.ofFun fun x => iteratedFDerivWithin ℝ k g s x

/-- A normally framed smooth embedding of `s ⊆ ℝᵖ` in `ℝᵈ`: a smooth injective `f` with a
smooth normal frame `ν : ℝ^{d-p} → ℝᵈ` such that `Df ⊕ ν` is an isomorphism at every point.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
structure FramedEmbedding {p : ℕ} (s : Set (𝔼 p)) (d : ℕ) where
  /-- The embedding. -/ toFun : s → 𝔼 d
  /-- The normal framing. -/ frame : s → 𝔼 (d - p) →L[ℝ] 𝔼 d
  contDiffOn_toFun : ContDiffOn ℝ ∞ (Function.extend Subtype.val toFun 0) s
  contDiffOn_frame : ContDiffOn ℝ ∞ (Function.extend Subtype.val frame 0) s
  injective : Function.Injective toFun
  bijective (x : s) : Function.Bijective
    ((fderivWithin ℝ (Function.extend Subtype.val toFun 0) s x).coprod (frame x))

/-- The C^∞ topology on framed embeddings: the initial topology for the jets of map and frame.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
instance FramedEmbedding.instTopologicalSpace {p : ℕ} (s : Set (𝔼 p)) (d : ℕ) :
    TopologicalSpace (FramedEmbedding s d) :=
  TopologicalSpace.induced (fun F => (smoothJetsOn s (Function.extend Subtype.val F.toFun 0),
    smoothJetsOn s (Function.extend Subtype.val F.frame 0))) inferInstance

/-- Neatness of a map `f : Dᵖ → ℝᵈ`: it lands in `Dᵈ`, the preimage of `∂Dᵈ` is `∂Dᵖ`, and `f`
meets `∂Dᵈ` transversally: at a boundary point the image of the derivative of `f` is not contained
in the tangent space `(f x)^⊥` of the sphere `∂Dᵈ`.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
def IsNeat {p d : ℕ} (f : closedBall (0 : 𝔼 p) 1 → 𝔼 d) : Prop :=
  ∀ x, ‖f x‖ ≤ 1 ∧ (‖f x‖ = 1 ↔ ‖(x : 𝔼 p)‖ = 1) ∧
    (‖(x : 𝔼 p)‖ = 1 → ∃ v, inner ℝ (f x)
      (fderivWithin ℝ (Function.extend Subtype.val f 0) (closedBall 0 1) x v) ≠ 0)

/-- `Emb^f(⊔ᵢ D^{pᵢ}, Dᵈ)`: neat framed embeddings of the disks `D^{pᵢ}` with disjoint
images.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
structure FramedDiskLink {ι : Type*} (p : ι → ℕ) (d : ℕ) where
  /-- The components. -/ comp (i : ι) : FramedEmbedding (closedBall (0 : 𝔼 (p i)) 1) d
  isNeat (i : ι) : IsNeat (comp i).toFun
  disjoint : Pairwise fun i j => Disjoint (range (comp i).toFun) (range (comp j).toFun)

/-- `e : Dᵐ ≅ Dⁿ × I` is a diffeomorphism off the corners `∂Dⁿ × ∂I`: `e` and `e⁻¹`, read as
maps between `Dᵐ ⊂ ℝᵐ` and `Dⁿ × I ⊂ ℝⁿ × ℝ`, are C^∞ away from the corner points.
See more: Watanabe, Smale conjecture disproof, §4.6, unnumbered (following Definition 4.7).
Catalogue: ht-def-graphing-construction. -/
def IsCornerDiffeo {m n : ℕ}
    (e : closedBall (0 : 𝔼 m) 1 ≃ₜ closedBall (0 : 𝔼 n) 1 × unitInterval) : Prop :=
  let j : closedBall (0 : 𝔼 n) 1 × unitInterval → 𝔼 n × ℝ := fun z => ((z.1 : 𝔼 n), (z.2 : ℝ))
  let C := {z : closedBall (0 : 𝔼 n) 1 × unitInterval |
    ‖(z.1 : 𝔼 n)‖ = 1 ∧ ((z.2 : ℝ) = 0 ∨ (z.2 : ℝ) = 1)}
  ContDiffOn ℝ ∞ (Function.extend Subtype.val (fun y => j (e y)) 0) (Subtype.val '' (e ⁻¹' Cᶜ)) ∧
    ContDiffOn ℝ ∞ (Function.extend j (fun z => (e.symm z : 𝔼 m)) 0) (j '' Cᶜ)

/-- The coordinates `(u, s) ↦ (u₀, …, uₙ₋₁, s) : ℝⁿ × ℝ → ℝⁿ⁺¹`, the interval coordinate last.
See more: Watanabe, Smale conjecture disproof, §4.6, unnumbered (following Definition 4.7).
Catalogue: ht-def-graphing-construction. -/
def cylinderCoords (n : ℕ) : 𝔼 n × ℝ →L[ℝ] 𝔼 (n + 1) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : Fin (n + 1) =>
      Fin.lastCases (motive := fun _ => 𝔼 n × ℝ →L[ℝ] ℝ) (ContinuousLinearMap.snd ℝ _ ℝ)
        (fun j => (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ ℝ)) k)

/-- `e : Dⁿ⁺¹ ≅ Dⁿ × I` is a standard slicing: it preserves orientation at the centre (for
`ℝⁿ⁺¹ = ℝⁿ × ℝ` by `cylinderCoords`), and sends the bottom centre `(0, 0)` into the lower
hemisphere `xₙ₊₁ < 0` and the top centre `(0, 1)` into the upper one. This excludes the time
flip `(x, t) ↦ (x, 1 - t)` and the mirrors.
See more: Watanabe, Smale conjecture disproof, §4.6, unnumbered (following Definition 4.7).
Catalogue: ht-def-graphing-construction. -/
def IsStandardSlicing {n : ℕ}
    (e : closedBall (0 : 𝔼 (n + 1)) 1 ≃ₜ closedBall (0 : 𝔼 n) 1 × unitInterval) : Prop :=
  0 < LinearMap.det ((cylinderCoords n).comp (fderivWithin ℝ
      (Function.extend Subtype.val (fun y => (((e y).1 : 𝔼 n), ((e y).2 : ℝ))) 0)
      (closedBall 0 1) 0) : 𝔼 (n + 1) →ₗ[ℝ] 𝔼 (n + 1)) ∧
    (e.symm (⟨0, mem_closedBall_self zero_le_one⟩, 0) : 𝔼 (n + 1)) (Fin.last n) < 0 ∧
    0 < (e.symm (⟨0, mem_closedBall_self zero_le_one⟩, 1) : 𝔼 (n + 1)) (Fin.last n)

namespace FramedDiskLink

variable {ι : Type*} {p : ι → ℕ} {d : ℕ}

/-- The topology of `Emb^f(⊔ᵢ D^{pᵢ}, Dᵈ)`, the product of the C^∞ topologies of the
components.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
instance instTopologicalSpace : TopologicalSpace (FramedDiskLink p d) :=
  TopologicalSpace.induced (fun L => L.comp) inferInstance

/-- `Emb^f₀`: the links properly isotopic to `L₀` (the standard inclusion), i.e. its path
component.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
def standardComponent (L₀ : FramedDiskLink p d) : Set (FramedDiskLink p d) :=
  pathComponent L₀

/-- The components in `S` of `L` equal those of `L₀` (with framing) near `∂D`: underlined
`Emb^f`.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
def StandardNear (L₀ : FramedDiskLink p d) (S : Set ι) (L : FramedDiskLink p d) : Prop :=
  ∀ i ∈ S, ∃ ε > 0, ∀ x : closedBall (0 : 𝔼 (p i)) 1, 1 - ε < ‖x.1‖ →
    (L.comp i).toFun x = (L₀.comp i).toFun x ∧ (L.comp i).frame x = (L₀.comp i).frame x

/-- The graph `(x, t) ↦ (γ_t(x), t) : D^{pᵢ} × I → Dᵈ × I` of a loop `γ` of framed links at
`L₀`.
See more: Watanabe, Smale conjecture disproof, §4.6, unnumbered (following Definition 4.7).
Catalogue: ht-def-graphing-construction. -/
def loopGraph {L₀ : FramedDiskLink p d} (γ : Path L₀ L₀) (i : ι) :
    closedBall (0 : 𝔼 (p i)) 1 × unitInterval → closedBall (0 : 𝔼 d) 1 × unitInterval :=
  fun xt => (⟨((γ xt.2).comp i).toFun xt.1,
    mem_closedBall_zero_iff.2 ((γ xt.2).isNeat i xt.1).1⟩, xt.2)

/-- A loop `γ` at `L₀` is a smooth isotopy: `(x, t) ↦ γ_t(x)` and its frame are jointly C^∞ on
`D^{pᵢ} × I`, and `γ_t = L₀` for `t` near `0` and near `1`.
See more: Watanabe, Smale conjecture disproof, §4.6, unnumbered (following Definition 4.7).
Catalogue: ht-def-graphing-construction. -/
def IsSmoothLoop {L₀ : FramedDiskLink p d} (γ : Path L₀ L₀) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (fun z : 𝔼 (p i) × ℝ =>
      Function.extend Subtype.val ((γ.extend z.2).comp i).toFun 0 z.1)
      (closedBall 0 1 ×ˢ Icc 0 1) ∧
    ContDiffOn ℝ ∞ (fun z : 𝔼 (p i) × ℝ =>
      Function.extend Subtype.val ((γ.extend z.2).comp i).frame 0 z.1)
      (closedBall 0 1 ×ˢ Icc 0 1)) ∧
  ∃ η > (0 : ℝ), ∀ t : unitInterval, ((t : ℝ) < η ∨ 1 - η < t) → γ t = L₀

/-- `L` is the graph of the loop `γ` under `φᵢ : D^{pᵢ+1} ≅ D^{pᵢ} × I`, `ψ : D^{d+1} ≅ Dᵈ × I`:
`Lᵢ = ψ⁻¹ ∘ graph(γ)ᵢ ∘ φᵢ`, framed off the corners by `dψ⁻¹ (ν_t(x), 0)`.
See more: Watanabe, Smale conjecture disproof, §4.6, unnumbered (following Definition 4.7).
Catalogue: ht-def-graphing-construction. -/
def IsGraph {L₀ : FramedDiskLink p d}
    (φ : ∀ i, closedBall (0 : 𝔼 (p i + 1)) 1 ≃ₜ closedBall (0 : 𝔼 (p i)) 1 × unitInterval)
    (ψ : closedBall (0 : 𝔼 (d + 1)) 1 ≃ₜ closedBall (0 : 𝔼 d) 1 × unitInterval)
    (γ : Path L₀ L₀) (L : FramedDiskLink (fun i => p i + 1) (d + 1)) : Prop :=
  ∀ i y, (L.comp i).toFun y = ψ.symm (loopGraph γ i (φ i y)) ∧
    (¬ (‖((φ i y).1 : 𝔼 (p i))‖ = 1 ∧ ((φ i y).2 = 0 ∨ (φ i y).2 = 1)) →
      (L.comp i).frame y = (fderivWithin ℝ
          (Function.extend (fun z : closedBall (0 : 𝔼 d) 1 × unitInterval =>
            ((z.1 : 𝔼 d), (z.2 : ℝ))) (fun z => (ψ.symm z : 𝔼 (d + 1))) 0)
          (closedBall 0 1 ×ˢ Icc 0 1)
          (((γ (φ i y).2).comp i).toFun (φ i y).1, ((φ i y).2 : ℝ))).comp
        ((ContinuousLinearMap.inl ℝ (𝔼 d) ℝ).comp ((((γ (φ i y).2).comp i).frame (φ i y).1).comp
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr
            (Nat.add_sub_add_right d 1 (p i)))).toContinuousLinearEquiv.toContinuousLinearMap)))

/-- The graphing map `G : π₁(Emb^f₀(⊔ D^{pᵢ}, Dᵈ), L₀) → π₀ Emb^f(⊔ D^{pᵢ+1}, D^{d+1})`: for
identifications `φᵢ`, `ψ` fixed once (diffeomorphisms off the corners, standard slicings:
oriented, bottom face down), `G[γ]` is the class of the framed graph of a smooth loop `≃ γ`.
See more: Watanabe, Smale conjecture disproof, §4.6, unnumbered (following Definition 4.7).
Catalogue: ht-def-graphing-construction. -/
structure GraphingMap (L₀ : FramedDiskLink p d) where
  /-- The map on homotopy classes. -/ toFun : FundamentalGroup (FramedDiskLink p d) L₀ →
    ZerothHomotopy (FramedDiskLink (fun i => p i + 1) (d + 1))
  /-- The identifications `D^{pᵢ+1} ≅ D^{pᵢ} × I`. -/
  φ (i : ι) : closedBall (0 : 𝔼 (p i + 1)) 1 ≃ₜ closedBall (0 : 𝔼 (p i)) 1 × unitInterval
  /-- The identification `D^{d+1} ≅ Dᵈ × I`. -/
  ψ : closedBall (0 : 𝔼 (d + 1)) 1 ≃ₜ closedBall (0 : 𝔼 d) 1 × unitInterval
  isCornerDiffeo_φ (i : ι) : IsCornerDiffeo (φ i)
  isCornerDiffeo_ψ : IsCornerDiffeo ψ
  isStandardSlicing_φ (i : ι) : IsStandardSlicing (φ i)
  isStandardSlicing_ψ : IsStandardSlicing ψ
  exists_graph (γ : Path L₀ L₀) : ∃ γ' : Path L₀ L₀, γ'.Homotopic γ ∧
    IsSmoothLoop γ' ∧ ∃ L : FramedDiskLink (fun i => p i + 1) (d + 1),
      toFun (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = ZerothHomotopy.mk L ∧
      IsGraph φ ψ γ' L

end FramedDiskLink

/-- A framed long link `⊔ᵢ ℝ^{pᵢ} → ℝᵈ`: disjoint framed embeddings, affine (constant frame)
at ∞.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
structure FramedLongLink {ι : Type*} (p : ι → ℕ) (d : ℕ) where
  /-- The components. -/ comp (i : ι) : FramedEmbedding (univ : Set (𝔼 (p i))) d
  disjoint : Pairwise fun i j => Disjoint (range (comp i).toFun) (range (comp j).toFun)
  eventually_affine (i : ι) :
    ∃ (A : 𝔼 (p i) →ᵃ[ℝ] 𝔼 d) (ν : 𝔼 (d - p i) →L[ℝ] 𝔼 d) (R : ℝ),
    ∀ x : (univ : Set (𝔼 (p i))), R < ‖x.1‖ → (comp i).toFun x = A x ∧ (comp i).frame x = ν

/-- The space of framed long links, with the product of the C^∞ topologies of the components,
so that an isotopy of framed long links is a path.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
instance FramedLongLink.instTopologicalSpace {ι : Type*} {p : ι → ℕ} {d : ℕ} :
    TopologicalSpace (FramedLongLink p d) :=
  TopologicalSpace.induced (fun L => L.comp) inferInstance

namespace BorromeanRings

variable (a b c : ℕ)

/-- The unit sphere `S^{m+n-1}` of `ℝ^m × ℝ^n`, for the Euclidean norm `‖u‖² + ‖v‖²`.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-borromean-rings. -/
def sphere (m n : ℕ) : Set (𝔼 m × 𝔼 n) := {w | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1}

/-- The ambient `ℝ^d = ℝ^a × ℝ^b × ℝ^c`, with coordinates `(x, y, z)`.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-borromean-rings. -/
abbrev Ambient (a b c : ℕ) : Type := 𝔼 a × 𝔼 b × 𝔼 c

/-- The Borromean rings `B(p,q,r)_d : S^p ⊔ S^q ⊔ S^r → ℝ^d`, onto the ellipsoids `x = 0,
|y|²/4 + |z|² = 1`; `y = 0, |z|²/4 + |x|² = 1`; `z = 0, |x|²/4 + |y|² = 1`.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-borromean-rings. -/
def link : sphere b c ⊕ sphere c a ⊕ sphere a b → Ambient a b c
  | .inl w => (0, (2 : ℝ) • w.1.1, w.1.2)
  | .inr (.inl w) => (w.1.2, 0, (2 : ℝ) • w.1.1)
  | .inr (.inr w) => ((2 : ℝ) • w.1.1, w.1.2, 0)

/-- The `i`-th component `S^{p_i}` of `B(p,q,r)_d` as a subset of `ℝ^d` (`i = 0, 1, 2`).
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-borromean-rings. -/
def component : Fin 3 → Set (Ambient a b c) :=
  ![range fun w => link a b c (.inl w), range fun w => link a b c (.inr (.inl w)),
    range fun w => link a b c (.inr (.inr w))]

/-- The dimensions `(p, q, r) = (b+c-1, c+a-1, a+b-1)` of the three components.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-borromean-rings. -/
def dims : Fin 3 → ℕ := ![b + c - 1, c + a - 1, a + b - 1]

/-- The standard normal framing of `B(p,q,r)_d`: at `w = (u, v)` it is
`(s, t) ↦ (∂/∂x)s + t n₁` (resp. `∂/∂y`, `∂/∂z`), `n₁(w) = w` the outward unit normal of
`S^p ⊂ ℝ^{p+1}` (other factors).
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-standard-normal-framing-of-the-borromean-rings. -/
def standardFraming :
    (sphere b c → (𝔼 a × ℝ) →L[ℝ] Ambient a b c) ×
    (sphere c a → (𝔼 b × ℝ) →L[ℝ] Ambient a b c) ×
    (sphere a b → (𝔼 c × ℝ) →L[ℝ] Ambient a b c) :=
  (fun w => (ContinuousLinearMap.fst ℝ _ ℝ).prod
      (((ContinuousLinearMap.snd ℝ _ ℝ).smulRight w.1.1).prod
        ((ContinuousLinearMap.snd ℝ _ ℝ).smulRight w.1.2)),
    fun w => ((ContinuousLinearMap.snd ℝ _ ℝ).smulRight w.1.2).prod
      ((ContinuousLinearMap.fst ℝ _ ℝ).prod
        ((ContinuousLinearMap.snd ℝ _ ℝ).smulRight w.1.1)),
    fun w => ((ContinuousLinearMap.snd ℝ _ ℝ).smulRight w.1.1).prod
      (((ContinuousLinearMap.snd ℝ _ ℝ).smulRight w.1.2).prod
        (ContinuousLinearMap.fst ℝ _ ℝ)))

/-- The coordinates `v ↦ ((v₀, …, v_{m-1}), v_m) : ℝⁿ → ℝ^m × ℝ` (zero past `n`); for
`n = m + 1` the identification `ℝ^{m+1} = ℝ^m × ℝ` of the normal coordinates.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-standard-normal-framing-of-the-borromean-rings. -/
def normalCoords (m n : ℕ) : 𝔼 n →L[ℝ] 𝔼 m × ℝ :=
  ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin m =>
        if h : (k : ℕ) < n then EuclideanSpace.proj (⟨k, h⟩ : Fin n) else 0)).prod
    (if h : m < n then EuclideanSpace.proj (⟨m, h⟩ : Fin n) else 0)

/-- The standard basis of `ℝ^a × ℝ^b × ℝ^c`, in the order `x, y, z`: it fixes the orientation
of the ambient of `B(p,q,r)_d`.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
def stdBasis : Module.Basis (Fin (a + b + c)) ℝ (Ambient a b c) :=
  ((EuclideanSpace.basisFun (Fin a) ℝ).toBasis.prod
      ((EuclideanSpace.basisFun (Fin b) ℝ).toBasis.prod
        (EuclideanSpace.basisFun (Fin c) ℝ).toBasis)).reindex
    ((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv))

end BorromeanRings

namespace ComplementaryLemmas.BorromeanRings

open _root_.BorromeanRings

/-- The sequence `t, x₀, …, x_{p-1}, 0, 0, …` of the coordinates of a point of `ℝ × ℝᵖ`.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
def coordSeq {p : ℕ} (t : ℝ) (x : 𝔼 p) : ℕ → ℝ
  | 0 => t
  | k + 1 => if h : k < p then x ⟨k, h⟩ else 0

/-- The identification `ℝ × ℝᵖ = ℝᵐ × ℝⁿ`, `p + 1 = m + n`, that keeps the order of the
coordinates: `t` is the first coordinate of `ℝᵐ`.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
def joinCoords (m n : ℕ) {p : ℕ} (t : ℝ) (x : 𝔼 p) : 𝔼 m × 𝔼 n :=
  ((EuclideanSpace.equiv (Fin m) ℝ).symm fun k => coordSeq t x k,
    (EuclideanSpace.equiv (Fin n) ℝ).symm fun k => coordSeq t x (m + k))

/-- The inverse stereographic projection `x ↦ (1 - |x|², 2x) / (1 + |x|²)` of `ℝᵖ` onto the unit
sphere of `ℝ × ℝᵖ = ℝᵐ × ℝⁿ` without the point `(-1, 0)`.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
def stereo (m n : ℕ) {p : ℕ} (x : 𝔼 p) : 𝔼 m × 𝔼 n :=
  (1 + ‖x‖ ^ 2)⁻¹ • joinCoords m n (1 - ‖x‖ ^ 2) ((2 : ℝ) • x)

/-- The connected sum of the ellipsoid `|u|²/4 + |v|² = 1` with the plane `u₀ = -4` in
`ℝᵐ × ℝⁿ`, `p + 1 = m + n`, as a map of `ℝᵖ`. Where `|x|² ≤ 4` it runs over the ellipsoid without
a cap around `(-2, 0)`, in stereographic coordinates; where `|x|² ≥ 5`, over the plane without a
disk, `x ↦ (-4, x)`; between them it is the interpolation of the two, a tube `S^{p-1} × I` around
the segment from `(-4, 0)` to `(-2, 0)`.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
def sumPoint (m n : ℕ) {p : ℕ} (x : 𝔼 p) : 𝔼 m × 𝔼 n :=
  AffineMap.lineMap ((2 : ℝ) • (stereo m n x).1, (stereo m n x).2) (joinCoords m n (-4) x)
    (Real.smoothTransition (‖x‖ ^ 2 - 4))

/-- The normal of `sumPoint` in `ℝᵐ × ℝⁿ`: on the ellipsoid the outward unit normal of the unit
sphere, as in `standardFraming`; on the plane the first coordinate direction; on the tube the
interpolation of the two.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
def sumNormal (m n : ℕ) {p : ℕ} (x : 𝔼 p) : 𝔼 m × 𝔼 n :=
  AffineMap.lineMap (stereo m n x) (joinCoords m n 1 (0 : 𝔼 p))
    (Real.smoothTransition (‖x‖ ^ 2 - 4))

/-- The standard connected sum of the `i`-th Borromean ring with a plane, each in the coordinate
subspace of that ring. It runs over the ring for `|x| ≤ 2/3` and over the plane for `|x| ≥ 3/4`.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
def standardSum (a b c : ℕ) : ∀ i : Fin 3, 𝔼 (dims a b c i) → Ambient a b c
  | 0 => fun x => (0, sumPoint b c ((3 : ℝ) • x))
  | 1 => fun x => ((sumPoint c a ((3 : ℝ) • x)).2, 0, (sumPoint c a ((3 : ℝ) • x)).1)
  | 2 => fun x => ((sumPoint a b ((3 : ℝ) • x)).1, (sumPoint a b ((3 : ℝ) • x)).2, 0)

/-- The normal framing of `standardSum`: the coordinate directions normal to the subspace of the
`i`-th ring, then `sumNormal`. On the ring it is `standardFraming`, on the plane it is constant.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
def standardFrame (a b c : ℕ) :
    ∀ i : Fin 3, 𝔼 (dims a b c i) → 𝔼 (a + b + c - dims a b c i) → Ambient a b c
  | 0 => fun x ν => ((normalCoords a _ ν).1, (normalCoords a _ ν).2 • sumNormal b c ((3 : ℝ) • x))
  | 1 => fun x ν => ((normalCoords b _ ν).2 • (sumNormal c a ((3 : ℝ) • x)).2,
      (normalCoords b _ ν).1, (normalCoords b _ ν).2 • (sumNormal c a ((3 : ℝ) • x)).1)
  | 2 => fun x ν => ((normalCoords c _ ν).2 • (sumNormal a b ((3 : ℝ) • x)).1,
      (normalCoords c _ ν).2 • (sumNormal a b ((3 : ℝ) • x)).2, (normalCoords c _ ν).1)

end ComplementaryLemmas.BorromeanRings

namespace BorromeanRings

open ComplementaryLemmas.BorromeanRings
open scoped Manifold Topology

variable {a b c : ℕ}

/-- `F` is a connected sum of standard inclusions `Lᵢ` with the Borromean rings along arcs: the
image of the standard one, `standardSum`, under an orientation preserving diffeomorphism `chart`
that is affine near what is left of the rings and near what is left of each plane. So the `Lᵢ` are
affine, the rings are an affine copy of `B(p,q,r)_d`, and the arcs with the tubes around them are
the images of the straight ones. The page asks only that the `Lᵢ`, the rings and the arcs be
disjoint; here they also lie as in the standard picture, up to `chart`, so that no arc is knotted
or linked and the sum is one definite link. Partial sums, which leave a ring closed, are not
treated. If `a`, `b` or `c` is `0`, one ring separates another from its plane, and there is no
connected sum.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
structure BandSum (a b c : ℕ) {s : ∀ i, Set (𝔼 (dims a b c i))}
    (F : ∀ i, s i → 𝔼 (a + b + c)) where
  /-- The diffeomorphism from the standard picture. -/
  chart : Ambient a b c ≃ₘ[ℝ] 𝔼 (a + b + c)
  pos : 0 < a ∧ 0 < b ∧ 0 < c
  orientation (P : Ambient a b c) : 0 < (EuclideanSpace.basisFun (Fin (a + b + c)) ℝ).toBasis.det
    fun k => fderiv ℝ chart P (stdBasis a b c k)
  ring : ∃ A : Ambient a b c →ᵃ[ℝ] 𝔼 (a + b + c), ∀ i x,
    standardSum a b c i x ∈ component a b c i → chart =ᶠ[𝓝 (standardSum a b c i x)] A
  plane (i : Fin 3) : ∃ A : Ambient a b c →ᵃ[ℝ] 𝔼 (a + b + c), ∀ x : s i, 3 / 4 ≤ ‖x.1‖ →
    chart =ᶠ[𝓝 (standardSum a b c i x)] A
  eq_chart (i : Fin 3) (x : s i) : F i x = chart (standardSum a b c i x)

/-- The natural framing of a connected sum: the image of `standardFrame` under the derivative of
`chart`, on the ring, on the plane and on the tube. So it is the standard framing of the ring and
constant on the plane, and it does not turn in the tube.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
def BandSum.IsNaturallyFramed {s : ∀ i, Set (𝔼 (dims a b c i))} {F : ∀ i, s i → 𝔼 (a + b + c)}
    (B : BandSum a b c F)
    (ν : ∀ i, s i → 𝔼 (a + b + c - dims a b c i) →L[ℝ] 𝔼 (a + b + c)) : Prop :=
  ∀ i x u, ν i x u = fderiv ℝ B.chart (standardSum a b c i x) (standardFrame a b c i x u)

variable (a b c)

/-- Long framed Borromean rings `ℝ^p ⊔ ℝ^q ⊔ ℝ^r → ℝᵈ`: a naturally framed connected sum of
standard inclusions with `B(p,q,r)_d`.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
structure LongLink where
  /-- The underlying framed long link. -/ toLink : FramedLongLink (dims a b c) (a + b + c)
  bandSum : BandSum a b c fun i => (toLink.comp i).toFun
  naturallyFramed : bandSum.IsNaturallyFramed fun i => (toLink.comp i).frame

/-- Long Borromean embedding of disks `D^p ⊔ D^q ⊔ D^r → Dᵈ`: a naturally framed connected sum of
standard disks with `B(p,q,r)_d` inside `Dᵈ`. The ball of the standard picture has radius `5`: its
boundary contains the boundaries of the three disks.
See more: Watanabe, Smale conjecture disproof, §4.1, unnumbered.
Catalogue: ht-def-long-borromean-embeddings-of-disks-d-p-d-q-d-r-d-d. -/
structure DiskLink where
  /-- The underlying link of disks. -/ toLink : FramedDiskLink (dims a b c) (a + b + c)
  bandSum : BandSum a b c fun i => (toLink.comp i).toFun
  naturallyFramed : bandSum.IsNaturallyFramed fun i => (toLink.comp i).frame
  image_ball : bandSum.chart '' {P | ‖P.1‖ ^ 2 + ‖P.2.1‖ ^ 2 + ‖P.2.2‖ ^ 2 ≤ 5 ^ 2} =
    closedBall 0 1

end BorromeanRings
