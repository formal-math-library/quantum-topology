/-
The space of homomorphisms of a group into a Lie group, near the points where it is smooth.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Representations of a group in a Lie group as a smooth space

For a group `π` and a Lie group `G` over `𝕜` (the real or the complex numbers), this file treats
the set `π →* G` of representations as a space that may be singular.  No manifold structure is
put on it: smoothness is expressed by local parametrisations, maps of open subsets of `𝕜ⁿ` with
smooth values on every element of `π`.  For a finitely generated `π` these are the smooth charts
of the embedded subspace that the values on a generating family cut out.

## Main definitions

* `LieGroup.adRepresentation I G`: the adjoint representation of a Lie group.
* `Goldman.homTopology π G`: the topology of pointwise convergence on `π →* G`.
* `Goldman.IsLocalParametrization I ψ`, `Goldman.IsSmoothPoint I φ`: smooth points, at which every
  cocycle is tangent.
* `Goldman.IsSmoothCurve I c`, `Goldman.velocity I c`: curves and their velocity cocycles.
* `Goldman.minimalInfinitesimalCentralizer I π G`: representations whose infinitesimal
  centraliser is the Lie algebra of the centre of `G`.
* `Goldman.IsSmoothQuotient I U J p`: `p` presents a manifold as the smooth quotient of `U` by
  conjugation.
* `Goldman.ActsFreelyProperlyModCenter U`: `G` modulo its centre acts freely and properly on `U`.
-/

open TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The adjoint representation of a Lie group `G` on its Lie algebra, the tangent space at the
identity: `Ad g` is the differential at `1` of the conjugation `x ↦ g x g⁻¹`.

See more: goldman-symplectic-nature p.4
See more: standard textbooks -/
def adRepresentation : Representation 𝕜 G (GroupLieAlgebra I G) where
  toFun g := (mfderiv I I (fun x : G => g * x * g⁻¹) 1).toLinearMap
  map_one' := by
    have he : (fun x : G => (1 : G) * x * (1 : G)⁻¹) = id := by
      funext x
      simp
    show (mfderiv I I (fun x : G => (1 : G) * x * (1 : G)⁻¹) 1).toLinearMap = _
    rw [he, mfderiv_id]
    rfl
  map_mul' g h := by
    have hd : ∀ a y : G, MDifferentiableAt I I (fun x : G => a * x * a⁻¹) y := fun a y =>
      ((contMDiff_mul_right (I := I) (n := ∞) (a := a⁻¹)).comp
        (contMDiff_mul_left (I := I) (n := ∞) (a := a))).contMDiffAt.mdifferentiableAt (by simp)
    have he : (fun x : G => g * h * x * (g * h)⁻¹) =
        (fun x : G => g * x * g⁻¹) ∘ fun x : G => h * x * h⁻¹ := by
      funext x
      simp only [Function.comp_apply, mul_inv_rev, mul_assoc]
    rw [he, mfderiv_comp (1 : G) (hd g _) (hd h _), show h * (1 : G) * h⁻¹ = 1 by simp]
    rfl

end LieGroup

namespace Goldman

/-- The topology of pointwise convergence on the representations of a group `π` in a topological
group `G`: the topology induced from the product `G^π`, which is the compact-open topology for a
discrete `π`.

See more: goldman-symplectic-nature p.4
Convention: `π` is discrete; for finitely generated `π` this is the topology induced by the values on any finite generating family. -/
@[reducible]
def homTopology (π G : Type*) [Group π] [Group G] [TopologicalSpace G] :
    TopologicalSpace (π →* G) :=
  TopologicalSpace.induced (fun φ : π →* G => (φ : π → G)) inferInstance

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {π : Type*} [Group π]

/-- The map `ψ` of an open subset `V` of `𝕜ⁿ` to the representations of `π` in `G` is a smooth
local parametrisation: it is a homeomorphism onto an open set of representations, for every `γ`
in `π` the value `x ↦ ψ x γ` is smooth, and no non-zero tangent vector of `V` is killed by the
differentials of all these values.  For a finitely generated `π` it is thus a parametrisation of
an open piece of `Hom(π, G) ⊆ Gᵐ` as an embedded submanifold.

See more: standard textbooks
Convention: smooth means `C^∞` over `𝕜`, which is holomorphic over `ℂ`; the parametrised set is open in the representation space, with its topology of pointwise convergence. -/
structure IsLocalParametrization {n : ℕ} {V : Opens (EuclideanSpace 𝕜 (Fin n))}
    (ψ : V → (π →* G)) : Prop where
  /-- It is a topological embedding. -/
  isEmbedding : @Topology.IsEmbedding _ _ _ (homTopology π G) ψ
  /-- Its image is open. -/
  isOpen_range : IsOpen[homTopology π G] (Set.range ψ)
  /-- Every value is smooth in the parameter. -/
  contMDiff : ∀ γ, ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) I ∞ fun x => ψ x γ
  /-- The differentials of the values have no common kernel. -/
  immersion : ∀ (x : V) (v : TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) x),
    (∀ γ, mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) I (fun y => ψ y γ) x v = 0) → v = 0

/-- A curve of representations, seen from the parameter `0`, is smooth when some neighbourhood of
`0`, one for the whole group, carries it smoothly: on it the value at every element `γ` is a smooth
function of the parameter.  Nothing is asked of the curve away from `0`.

See more: goldman-symplectic-nature p.4
Convention: smooth is `C^∞` in a parameter from `𝕜`: over `ℝ` on some interval about `0`, over `ℂ` holomorphic on some disc. The curve has a value at every parameter; those far from `0` carry no condition. -/
def IsSmoothCurve (c : 𝕜 → (π →* G)) : Prop :=
  ∃ s ∈ 𝓝 (0 : 𝕜), ∀ γ, ContMDiffOn 𝓘(𝕜, 𝕜) I ∞ (fun t => c t γ) s

/-- The velocity at `0` of a curve `c` of representations through `φ = c 0`: to `γ` it gives the
derivative at `0` of `t ↦ c t γ * (c 0 γ)⁻¹`, an element of the Lie algebra.  For a smooth curve
it is a 1-cocycle of `π` in the Lie algebra twisted by `Ad ∘ φ`.

See more: goldman-symplectic-nature p.4
Convention: velocities are translated to the identity from the right, so that `u (a b) = u a + Ad (φ a) (u b)`; where a value is not differentiable the derivative is `0`, the default of `mfderiv`. -/
def velocity (c : 𝕜 → (π →* G)) (γ : π) : GroupLieAlgebra I G :=
  show E from mfderiv 𝓘(𝕜, 𝕜) I (fun t => c t γ * (c 0 γ)⁻¹) 0 (1 : 𝕜)

variable [LieGroup I ∞ G]

/-- A representation `φ` is a smooth, or simple, point of `Hom(π, G)`: a smooth local
parametrisation passes through `φ`, say at `x`, and its differential at `x` fills the whole
Zariski tangent space: every 1-cocycle of `π` in the Lie algebra twisted by `Ad ∘ φ` is the
derivative at `x` of `y ↦ ψ y γ * (φ γ)⁻¹` along some vector.

See more: goldman-symplectic-nature p.5
See more: goldman-symplectic-nature p.4
Convention: the Zariski tangent space is the space of 1-cocycles, translated to the identity from the right; the dimension of the space may vary from one smooth point to another. -/
def IsSmoothPoint (φ : π →* G) : Prop :=
  ∃ (n : ℕ) (V : Opens (EuclideanSpace 𝕜 (Fin n))) (ψ : V → (π →* G)),
    IsLocalParametrization I ψ ∧ ∃ x : V, ψ x = φ ∧
      ∀ u : π → GroupLieAlgebra I G,
        (∀ a b, u (a * b) = u a + LieGroup.adRepresentation I G (φ a) (u b)) →
          ∃ v : EuclideanSpace 𝕜 (Fin n), ∀ γ, u γ = show E from
            mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) I (fun y => ψ y γ * (φ γ)⁻¹) x v

variable (π G) in
/-- The representations `φ` whose infinitesimal centraliser, the space of the `X` in the Lie
algebra fixed by `Ad (φ γ)` for all `γ`, is as small as it can be: it consists of the `X` fixed by
all of `Ad G`, the Lie algebra of the centre of `G`.

See more: goldman-symplectic-nature p.5
See more: goldman-symplectic-nature p.8
Convention: the Lie algebra of the centre of `G` is taken as the space fixed by all of `Ad G`; for a connected group it is the centre of the Lie algebra, for a disconnected one it can be smaller. -/
def minimalInfinitesimalCentralizer : Set (π →* G) :=
  {φ | ∀ X : GroupLieAlgebra I G,
    (∀ γ : π, LieGroup.adRepresentation I G (φ γ) X = X) ↔
      ∀ g : G, LieGroup.adRepresentation I G g X = X}

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  (J : ModelWithCorners 𝕜 EM HM) {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The Hausdorff smooth manifold `M`, with the projection `p`, is the smooth quotient of the
set `U` of representations by conjugation: `U` is open, invariant under conjugation and made of
smooth points, `p` is onto, two points of `U` have the same image exactly when they are conjugate,
and `p` is a smooth submersion, read in every local parametrisation with values in `U`.

See more: goldman-symplectic-nature p.6
See more: standard textbooks
Convention: being a submersion includes smoothness; as `p` is then continuous, open and onto, `M` carries the quotient topology. -/
structure IsSmoothQuotient [IsManifold J ∞ M] [T2Space M] (U : Set (π →* G)) (p : U → M) :
    Prop where
  /-- The set is open. -/
  isOpen : IsOpen[homTopology π G] U
  /-- The set is invariant under conjugation. -/
  conj_mem : ∀ (g : G), ∀ φ ∈ U, (MulAut.conj g).toMonoidHom.comp φ ∈ U
  /-- Its points are smooth points of the space of representations. -/
  isSmoothPoint : ∀ φ ∈ U, IsSmoothPoint I φ
  /-- The projection is onto. -/
  surjective : Function.Surjective p
  /-- The fibres are the orbits. -/
  eq_iff : ∀ φ φ' : U, p φ = p φ' ↔ ∃ g : G, (MulAut.conj g).toMonoidHom.comp φ.1 = φ'.1
  /-- In every parametrisation the projection is smooth with surjective differential. -/
  submersion : ∀ (n : ℕ) (V : Opens (EuclideanSpace 𝕜 (Fin n))) (ψ : V → U),
    IsLocalParametrization I (fun x => (ψ x).1) →
      ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) J ∞ (p ∘ ψ) ∧
        ∀ x, Function.Surjective (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) J (p ∘ ψ) x)

omit [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] in
/-- Conjugation of representations by a group element modulo the centre. -/
def conjModCenter (q : G ⧸ Subgroup.center G) (φ : π →* G) : π →* G :=
  Quotient.liftOn' q (fun g => (MulAut.conj g).toMonoidHom.comp φ) fun a b h => by
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_center_iff] at h
    refine MonoidHom.ext fun t => ?_
    show a * φ t * a⁻¹ = b * φ t * b⁻¹
    have hb : b = a * (a⁻¹ * b) := by group
    rw [hb, mul_inv_rev, ← mul_assoc, mul_assoc a (a⁻¹ * b) (φ t), ← h (φ t)]
    group

/-- The group `G ⧸ Z(G)` acts freely and properly by conjugation on the invariant set `U` of
representations: only central elements fix a point of `U`, and the map
`(g, φ) ↦ (g φ g⁻¹, φ)` from `(G ⧸ Z(G)) × U` to `U × U` is proper.

See more: goldman-symplectic-nature p.2
See more: goldman-symplectic-nature p.6
See more: standard textbooks
Convention: free as on p.2, proper as on p.6; with finite non-trivial stabilisers modulo the centre the quotient would be only an orbifold, so freeness is asked. A proper map is a closed continuous map with compact fibres, Mathlib's `IsProperMap`. -/
def ActsFreelyProperlyModCenter (U : Set (π →* G)) : Prop :=
  ∃ h : ∀ (q : G ⧸ Subgroup.center G), ∀ φ ∈ U, conjModCenter q φ ∈ U,
    (∀ (g : G), ∀ φ ∈ U, (MulAut.conj g).toMonoidHom.comp φ = φ → g ∈ Subgroup.center G) ∧
      letI := homTopology π G
      IsProperMap fun x : (G ⧸ Subgroup.center G) × U =>
        ((⟨conjModCenter x.1 x.2.1, h x.1 x.2.1 x.2.2⟩, x.2) : U × U)

end Goldman
