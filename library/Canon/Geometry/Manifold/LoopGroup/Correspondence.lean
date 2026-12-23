/-
Hamiltonian loop group spaces and quasi-Hamiltonian spaces as objects, with their isomorphisms.
-/
import Canon.Geometry.Manifold.LoopGroup
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Restriction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The objects of the equivalence theorem

The equivalence theorem of Alekseev, Malkin and Meinrenken is about isomorphism classes, so the
two kinds of spaces are collected here as objects: a manifold with its action, two-form and
moment map.  The holonomy manifold of a loop group space is the quotient by the based loops, and
the loop group space of a quasi-Hamiltonian space is a fibre product with the connections.

## Main definitions

* `LieGroup.HolonomyQuotient`: the quotient by the based loops.
* `LieGroup.QuasiHamiltonianSpace`, `LieGroup.HamiltonianLoopSpace`: the objects.
* `LieGroup.QuasiHamiltonianSpace.IsIsomorphic`, `LieGroup.HamiltonianLoopSpace.IsIsomorphic`.
* `LieGroup.HamiltonianLoopSpace.restrict`: an invariant open subset of a loop group space.
* `LieGroup.QuasiHamiltonianSpace.IsHolonomyManifoldOf`,
  `LieGroup.HamiltonianLoopSpace.IsFibreProduct`: the two constructions.
-/

open Function
open scoped Manifold ContDiff

universe v

noncomputable section

namespace LieGroup

/-- The **quotient by the based loops** `N / ΩG` of a space with an action of the loop group: the
orbit space with the quotient topology, the underlying space of the holonomy manifold.

See more: amm-lie-group-valued p.17
Convention: defined for every action of the loops of class `H^s`, as a topological space. -/
abbrev HolonomyQuotient (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] (s : ℝ) [Fact (1 / 2 < s)] (N : Type v)
    [MulAction (SobolevLoop E G s) N] : Type v :=
  Quotient (MulAction.orbitRel (SobolevLoop.basedSubgroup E G s) N)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- A **quasi-Hamiltonian space** of dimension `d`: a manifold with an action of `G`, a two-form
and a moment map that satisfy the three axioms.

See more: amm-lie-group-valued p.5
Convention: a Hausdorff manifold of one dimension `d`; `(·, ·)` is any nondegenerate invariant symmetric form, as for the predicate. -/
structure QuasiHamiltonianSpace (m : OrthogonalStructure 𝓘(ℝ, E) G) (d : ℕ) where
  /-- The points. -/
  carrier : Type v
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  /-- The charts. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin d)) carrier]
  [isManifold : IsManifold (𝓡 d) ∞ carrier]
  /-- The action of the group. -/
  [mulAction : MulAction G carrier]
  /-- The two-form. -/
  form : (p : carrier) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ
  /-- The moment map. -/
  momentMap : carrier → G
  /-- The axioms. -/
  isQuasiHamiltonian : IsQuasiHamiltonian (𝓡 d) m form momentMap

namespace QuasiHamiltonianSpace

variable {m : OrthogonalStructure 𝓘(ℝ, E) G} {d : ℕ}

instance instTopologicalSpaceCarrier (M : QuasiHamiltonianSpace.{v} m d) :
    TopologicalSpace M.carrier :=
  M.topologicalSpace

instance instT2SpaceCarrier (M : QuasiHamiltonianSpace.{v} m d) : T2Space M.carrier :=
  M.t2Space

instance instChartedSpaceCarrier (M : QuasiHamiltonianSpace.{v} m d) :
    ChartedSpace (EuclideanSpace ℝ (Fin d)) M.carrier :=
  M.chartedSpace

instance instIsManifoldCarrier (M : QuasiHamiltonianSpace.{v} m d) :
    IsManifold (𝓡 d) ∞ M.carrier :=
  M.isManifold

instance instMulActionCarrier (M : QuasiHamiltonianSpace.{v} m d) : MulAction G M.carrier :=
  M.mulAction

end QuasiHamiltonianSpace

/-- Two quasi-Hamiltonian spaces are **isomorphic** if an equivariant diffeomorphism carries the
two-form and the moment map of one to those of the other.

See more: amm-lie-group-valued p.13
Convention: the two dimensions need not be equal in the definition; a diffeomorphism forces it when the spaces are nonempty. -/
def QuasiHamiltonianSpace.IsIsomorphic {m : OrthogonalStructure 𝓘(ℝ, E) G} {d d' : ℕ}
    (M : QuasiHamiltonianSpace.{v} m d) (M' : QuasiHamiltonianSpace.{v} m d') : Prop :=
  ∃ f : M.carrier ≃ₘ⟮𝓡 d, 𝓡 d'⟯ M'.carrier, (∀ (g : G) (p : M.carrier), f (g • p) = g • f p) ∧
    Manifold.pullback (𝓡 d) (𝓡 d') f M'.form = M.form ∧ ∀ p, M'.momentMap (f p) = M.momentMap p

variable [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- A **Hamiltonian loop group space**: a Banach manifold with an action of the loop group, a
two-form and a moment map that satisfy the axioms.

See more: amm-lie-group-valued p.17
Convention: a Hausdorff manifold modelled on one Banach space; the loops have class `H^s`, `s > 1/2`, and the moment map takes values in the connections of class `H^(s-1)`. -/
structure HamiltonianLoopSpace (m : OrthogonalStructure 𝓘(ℝ, E) G) (s : ℝ)
    [Fact (1 / 2 < s)] where
  /-- The model space. -/
  Model : Type
  [normedAddCommGroup : NormedAddCommGroup Model]
  [normedSpace : NormedSpace ℝ Model]
  [completeSpace : CompleteSpace Model]
  /-- The points. -/
  carrier : Type v
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  /-- The charts. -/
  [chartedSpace : ChartedSpace Model carrier]
  [isManifold : IsManifold 𝓘(ℝ, Model) ∞ carrier]
  /-- The action of the loop group. -/
  [mulAction : MulAction (SobolevLoop E G s) carrier]
  /-- The two-form. -/
  form : (x : carrier) → TangentSpace 𝓘(ℝ, Model) x [⋀^Fin 2]→L[ℝ] ℝ
  /-- The moment map. -/
  momentMap : carrier → LoopConnection E s
  /-- The axioms. -/
  isHamiltonian : IsHamiltonianLoopSpace 𝓘(ℝ, Model) m form momentMap

namespace HamiltonianLoopSpace

variable {m : OrthogonalStructure 𝓘(ℝ, E) G}

instance instNormedAddCommGroupModel (N : HamiltonianLoopSpace.{v} m s) :
    NormedAddCommGroup N.Model :=
  N.normedAddCommGroup

instance instNormedSpaceModel (N : HamiltonianLoopSpace.{v} m s) : NormedSpace ℝ N.Model :=
  N.normedSpace

instance instCompleteSpaceModel (N : HamiltonianLoopSpace.{v} m s) : CompleteSpace N.Model :=
  N.completeSpace

instance instTopologicalSpaceCarrier (N : HamiltonianLoopSpace.{v} m s) :
    TopologicalSpace N.carrier :=
  N.topologicalSpace

instance instT2SpaceCarrier (N : HamiltonianLoopSpace.{v} m s) : T2Space N.carrier :=
  N.t2Space

instance instChartedSpaceCarrier (N : HamiltonianLoopSpace.{v} m s) :
    ChartedSpace N.Model N.carrier :=
  N.chartedSpace

instance instIsManifoldCarrier (N : HamiltonianLoopSpace.{v} m s) :
    IsManifold 𝓘(ℝ, N.Model) ∞ N.carrier :=
  N.isManifold

instance instMulActionCarrier (N : HamiltonianLoopSpace.{v} m s) :
    MulAction (SobolevLoop E G s) N.carrier :=
  N.mulAction

/-- The **restriction** of a Hamiltonian loop group space to an invariant open subset, with the
restricted action, two-form and moment map. It is how the parts of a space over the components of
different dimension of its holonomy manifold become objects.

See more: standard textbooks -/
def restrict (N : HamiltonianLoopSpace.{v} m s) (V : TopologicalSpace.Opens N.carrier)
    (hV : ∀ (γ : SobolevLoop E G s), ∀ x ∈ V, γ • x ∈ V) : HamiltonianLoopSpace.{v} m s :=
  letI : MulAction (SobolevLoop E G s) V :=
    { smul := fun γ x => ⟨γ • (x : N.carrier), hV γ x x.2⟩
      one_smul := fun _ => Subtype.ext (one_smul _ _)
      mul_smul := fun _ _ _ => Subtype.ext (mul_smul _ _ _) }
  ⟨N.Model, V,
    Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) (Subtype.val : V → N.carrier) N.form,
    fun x => N.momentMap x, N.isHamiltonian.restrict V fun _ _ => rfl⟩

/-- `q` presents `N` as the **fibre product** `{(p, A) | Φ p = Hol A}` of a quasi-Hamiltonian
space `M` with the connections over `G`: the map `(q, Ψ)` is a smooth bijection onto this set
whose differential is bijective onto the fibre product of the tangent spaces.

See more: amm-lie-group-valued p.18
Convention: the fibre product is the submanifold of `M × A` cut out by `Φ p = Hol A`; it is characterised by this map, without choosing charts. -/
def IsFibreProduct {d : ℕ} (N : HamiltonianLoopSpace.{v} m s)
    (M : QuasiHamiltonianSpace.{v} m d) (q : N.carrier → M.carrier) : Prop :=
  ContMDiff 𝓘(ℝ, N.Model) (𝓡 d) ∞ q ∧
    Injective (fun x : N.carrier => (q x, N.momentMap x)) ∧
    (∀ p : M.carrier × LoopConnection E s,
      p ∈ Set.range (fun x : N.carrier => (q x, N.momentMap x)) ↔
        M.momentMap p.1 = loopHolonomy p.2 1) ∧
    ∀ (x : N.carrier) (v : TangentSpace (𝓡 d) (q x)) (α : LoopConnection E s),
      (∃! u : TangentSpace 𝓘(ℝ, N.Model) x, mfderiv 𝓘(ℝ, N.Model) (𝓡 d) q x u = v ∧
          mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x u = α) ↔
        mfderiv (𝓡 d) 𝓘(ℝ, E) M.momentMap (q x) v =
          mfderiv 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
            (fun A : LoopConnection E s => (loopHolonomy A 1 : G)) (N.momentMap x) α

end HamiltonianLoopSpace

/-- Two Hamiltonian loop group spaces are **isomorphic** if an equivariant diffeomorphism carries
the two-form and the moment map of one to those of the other.

See more: amm-lie-group-valued p.13
See more: amm-lie-group-valued p.17
Convention: the model spaces may be given differently; the diffeomorphism is between the manifolds. -/
def HamiltonianLoopSpace.IsIsomorphic {m : OrthogonalStructure 𝓘(ℝ, E) G}
    (N N' : HamiltonianLoopSpace.{v} m s) : Prop :=
  ∃ e : N.carrier ≃ₘ⟮𝓘(ℝ, N.Model), 𝓘(ℝ, N'.Model)⟯ N'.carrier,
    (∀ (γ : SobolevLoop E G s) (x : N.carrier), e (γ • x) = γ • e x) ∧
      Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, N'.Model) e N'.form = N.form ∧
        ∀ x, N'.momentMap (e x) = N.momentMap x

/-- `q : N → M` makes the quasi-Hamiltonian space `(M, τ, Φ)` the **holonomy manifold** of the
loop group space `(N, σ, Ψ)`, with the structure of the equivalence theorem: it is the holonomy
manifold of `N`, and `q^* τ = σ + Ψ^* ϖ`.

See more: amm-lie-group-valued p.17
Convention: any space isomorphic to the quotient by the based loops qualifies. -/
def QuasiHamiltonianSpace.IsHolonomyManifoldOf {m : OrthogonalStructure 𝓘(ℝ, E) G} {d : ℕ}
    (M : QuasiHamiltonianSpace.{v} m d) (N : HamiltonianLoopSpace.{v} m s)
    (q : N.carrier → M.carrier) : Prop :=
  IsHolonomyManifold 𝓘(ℝ, N.Model) (𝓡 d) m N.form N.momentMap M.momentMap q ∧
    Manifold.pullback 𝓘(ℝ, N.Model) (𝓡 d) q M.form =
      N.form + Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap
        (loopConnectionForm m)

end LieGroup
