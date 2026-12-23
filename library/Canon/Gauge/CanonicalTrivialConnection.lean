import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.Gauge.PrincipalDivision
import Canon.Lemmas.Gauge.TrivializedBundle

/-!
# The canonical trivial connection on the pullback of a principal bundle to its total space

Let `π : P → M` be a principal `G`-bundle.  The pullback `π^*P → P` of `P` along its own
projection is the fibre product `P ×_M P = {(p, q) | π p = π q}`, a principal `G`-bundle over
`P` through the first factor, and the diagonal `Δ p = (p, p)` is a section of it, which
trivialises it.  For a smooth principal bundle of a Lie group this section singles out one
connection on `π^*P`, the canonical trivial connection `Θ_Δ`, and the connections on `P` pull
back to connections on `π^*P`.

## Main definitions

* `PrincipalBundle.selfPullback P`: the bundle `π^*P → P`, as the fibre product.
* `PrincipalBundle.diagonal P`: the diagonal section `Δ`.
* `PrincipalBundle.IsCanonicalTrivialConnection I I' P hP Θ`: the form `Θ` is the canonical
  trivial connection `Θ_Δ` on `π^*P`, the connection with `Δ^*Θ = 0`.
* `PrincipalBundle.projectionPullback I I' P`: the pullback `π^*` of one-forms with values in the
  Lie algebra, in particular of connections, from `P` to `π^*P`.

## Implementation notes

A point `(p, q)` of the fibre product is `(p, p · g)` for exactly one `g` in the group, the
quotient `p⁻¹ q` (`PrincipalBundle.fiberQuotient`), and `(p, q) ↦ (p, p⁻¹ q)` is a homeomorphism
from the fibre product to `P × G` (`PrincipalBundle.fiberProductHomeomorph`).  The total space
of `π^*P` has the charts of the product `P × G` composed with this homeomorphism; for a smooth
principal bundle a map into `π^*P` is then smooth exactly when its two components are.

The continuity of the quotient uses that the group is a topological group, which every Lie
group is; the instance is assumed beside the Lie group structure since the charts of `π^*P` do
not depend on the model of the group.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace PrincipalBundle

section Topology

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Type*} [TopologicalSpace M]
  (P : PrincipalBundle.{u} G M)

/-- The quotient `p⁻¹ q` of two points `p` and `q` of the total space of a principal bundle over
the same point of the base: the element `g` of the group with `p · g = q`. -/
def fiberQuotient (x : {x : P.E × P.E // P.proj x.1 = P.proj x.2}) : G :=
  Classical.choose (P.exists_smul_eq x.2)

/-- The quotient `g = p⁻¹ q` moves `p` to `q`. -/
theorem smul_fiberQuotient (x : {x : P.E × P.E // P.proj x.1 = P.proj x.2}) :
    op (P.fiberQuotient x) • x.1.1 = x.1.2 :=
  Classical.choose_spec (P.exists_smul_eq x.2)

/-- The quotient of `p` and `q · g` is the quotient of `p` and `q` times `g`. -/
theorem fiberQuotient_smul (x : {x : P.E × P.E // P.proj x.1 = P.proj x.2}) (g : G)
    (h : P.proj x.1.1 = P.proj (op g • x.1.2)) :
    P.fiberQuotient ⟨(x.1.1, op g • x.1.2), h⟩ = P.fiberQuotient x * g :=
  P.smul_left_injective x.1.1 (by
    show op (P.fiberQuotient ⟨(x.1.1, op g • x.1.2), h⟩) • x.1.1 =
      op (P.fiberQuotient x * g) • x.1.1
    rw [P.smul_fiberQuotient, op_mul, mul_smul, P.smul_fiberQuotient])

variable [IsTopologicalGroup G]

/-- The homeomorphism `(p, q) ↦ (p, p⁻¹ q)` from the fibre product `{(p, q) | π p = π q}` of the
total space of a principal bundle with itself to the product of the total space and the group;
its inverse is `(p, g) ↦ (p, p · g)`. -/
def fiberProductHomeomorph : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ≃ₜ P.E × G where
  toFun x := (x.1.1, P.fiberQuotient x)
  invFun y := ⟨(y.1, op y.2 • y.1), (P.proj_smul _ _).symm⟩
  left_inv x := Subtype.ext (Prod.ext rfl (P.smul_fiberQuotient x))
  right_inv y := Prod.ext rfl (P.smul_left_injective y.1 (P.smul_fiberQuotient _))
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (P.continuous_of_smul_eq P.smul_fiberQuotient)
  continuous_invFun := P.continuous_fiberProduct_mk_smul

/-- The pullback `π^*P → P` of a principal `G`-bundle `π : P → M` along its own projection, as
the fibre product `P ×_M P = {(p, q) | π p = π q}`: a principal `G`-bundle over the total space
of `P` whose projection is `(p, q) ↦ p` and on which the group acts by `(p, q) · g = (p, q · g)`.
It is trivial, by the homeomorphism `(p, q) ↦ (p, p⁻¹ q)` to the product. -/
def selfPullback : PrincipalBundle.{u} G P.E :=
  letI : MulAction Gᵐᵒᵖ {x : P.E × P.E // P.proj x.1 = P.proj x.2} :=
    { smul := fun g x ↦ ⟨(x.1.1, g • x.1.2), x.2.trans (P.proj_smul g x.1.2).symm⟩
      one_smul := fun x ↦ Subtype.ext (Prod.ext rfl (one_smul _ _))
      mul_smul := fun g h x ↦ Subtype.ext (Prod.ext rfl (mul_smul _ _ _)) }
  { E := {x : P.E × P.E // P.proj x.1 = P.proj x.2}
    continuousSMul := ⟨((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_fst.smul (continuous_snd.comp (continuous_subtype_val.comp
        continuous_snd)))).subtype_mk _⟩
    proj := fun x ↦ x.1.1
    proj_smul := fun _ _ ↦ rfl
    exists_trivialization := fun b ↦
      ⟨{ toOpenPartialHomeomorph := P.fiberProductHomeomorph.toOpenPartialHomeomorph
         baseSet := univ
         open_baseSet := isOpen_univ
         source_eq := rfl
         target_eq := by simp
         proj_toFun := fun _ _ ↦ rfl }, mem_univ b, fun x _ g ↦ P.fiberQuotient_smul x g _⟩ }

/-- The diagonal section `Δ p = (p, p)` of the pullback `π^*P → P` of a principal bundle along
its own projection. -/
def diagonal (p : P.E) : P.selfPullback.E :=
  ⟨(p, p), rfl⟩

end Topology

section Smooth

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [IsTopologicalGroup G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] (P : PrincipalBundle.{u} G M) [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

omit [LieGroup I ∞ G] in
/-- The charts of the total space of the pullback `π^*P → P` of a principal bundle along its own
projection: the charts of the product `P × G` composed with the homeomorphism
`(p, q) ↦ (p, p⁻¹ q)`. -/
instance selfPullbackChartedSpace : ChartedSpace (ModelProd H' H) P.selfPullback.E where
  atlas := (fun c ↦ P.fiberProductHomeomorph.toOpenPartialHomeomorph.trans c) ''
    atlas (ModelProd H' H) (P.E × G)
  chartAt x := P.fiberProductHomeomorph.toOpenPartialHomeomorph.trans
    (chartAt (ModelProd H' H) (P.fiberProductHomeomorph x))
  mem_chart_source x := ⟨mem_univ x, mem_chart_source (ModelProd H' H) (P.fiberProductHomeomorph x)⟩
  chart_mem_atlas x := ⟨_, chart_mem_atlas (ModelProd H' H) (P.fiberProductHomeomorph x), rfl⟩

/-- With these charts the total space of `π^*P` is a smooth manifold. -/
instance selfPullbackIsManifold : IsManifold (I'.prod I) ∞ P.selfPullback.E :=
  P.fiberProductHomeomorph.isManifold_pullback (I'.prod I) ∞

/-- The pullback `π^*P → P` of a principal bundle of a Lie group along its own projection is a
smooth principal bundle, for the charts of the product `P × G`. -/
theorem isSmooth_selfPullback : P.selfPullback.IsSmooth I' I (I'.prod I) :=
  isSmooth_of_homeomorph I' I P.selfPullback P.fiberProductHomeomorph (fun _ ↦ rfl) fun g x ↦
    Prod.ext rfl (P.fiberQuotient_smul x g _)

/-- The **canonical trivial connection** `Θ_Δ` on the pullback `π^*P → P` of a smooth principal
`G`-bundle `π : P → M` along its own projection: `Θ` is the canonical trivial connection when it
is a connection on `π^*P = P ×_M P`, an element of the affine space of connections of `π^*P`,
whose pullback `Δ^*Θ` by the diagonal section `Δ p = (p, p)` vanishes, as a one-form on `P` with
values in the Lie algebra.

See more: freed-remarks-chern-simons p.29

Convention: `π^*P` is `PrincipalBundle.selfPullback`, the fibre product over `P` by the first factor, charted as `P × G` by `(p, q) ↦ (p, p⁻¹ q)`; a connection is a one-form on the total space with values in the Lie algebra (`PrincipalBundle.connections`). Exactly one `Θ` has the property. -/
def IsCanonicalTrivialConnection (_hP : P.IsSmooth IM I I')
    (Θ : ∀ x : P.selfPullback.E, TangentSpace (I'.prod I) x →L[ℝ] GroupLieAlgebra I G) : Prop :=
  Θ ∈ P.selfPullback.connections I (I'.prod I) (P.isSmooth_selfPullback I I') ∧
    ∀ (p : P.E) (v : TangentSpace I' p),
      Θ (P.diagonal p) (mfderiv I' (I'.prod I) P.diagonal p v) = 0

omit [LieGroup I ∞ G] [IsManifold I' ∞ P.E] in
/-- The pullback `π^*` of one-forms with values in the Lie algebra, in particular of connections,
along the projection `π` of a principal `G`-bundle `π : P → M`, from the total space of `P` to
the total space of the pullback bundle `π^*P → P`: the linear map that sends `Θ` to its pullback
by the map `π^*P → P`, `(p, q) ↦ q`, which covers `π`.  The value of `π^*Θ` at `(p, q)` on a
tangent vector `v` is the value of `Θ` at `q` on the image of `v` under the derivative of this
map.  The map is smooth when the principal bundle is; at a point where it is not differentiable
`π^*Θ` is zero. -/
def projectionPullback :
    (∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) →ₗ[ℝ]
      ∀ x : P.selfPullback.E, TangentSpace (I'.prod I) x →L[ℝ] GroupLieAlgebra I G where
  toFun Θ x := Θ x.1.2 ∘L mfderiv (I'.prod I) I' (fun y : P.selfPullback.E ↦ y.1.2) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Smooth

end PrincipalBundle
