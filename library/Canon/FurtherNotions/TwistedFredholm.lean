import Canon.KTheory.TwistedBundle
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Twisted equivariant K-theory by Fredholm operators

Graded Hilbert bundles twisted by `(φ, τ, c)`, equivariant families of odd self-adjoint Fredholm
operators on them, the group of such families up to homotopy, and the two gradations of a family.
-/

noncomputable section

open KTheory Bundle
open scoped InnerProductSpace

namespace FurtherNotions

/-- A graded Hilbert bundle on the groupoid of a group acting on a space, twisted by `(φ, τ, c)`: a
product bundle whose fibre is a Hilbert space, with a lift of the action to the extended group, an
element over `g` acting unitarily or antiunitarily by `φ g`, the circle by scalars and the
distinguished lifts by their phases, and with a gradation by self-adjoint involutions that an
element over `g` keeps or reverses by `c g`.  Over a paracompact Hausdorff space, if `τ.kernel` has
finite index, locally trivial bundles with a strongly continuous action embed in product bundles, by
`FurtherNotions.LocalHilbertBundle.exists_embedding`, and give the same K-theory, by
`FurtherNotions.FredholmK.bijective_toLocal`.  Over a compact space one bundle that contains every other
gives it already, by `FurtherNotions.FredholmK.exists_universalHilbertBundle`.

See more: standard textbooks
See more: Gomi, Freed–Moore K-theory, Section 3
See more: moore-segal-dbranes-ktheory-2d-tft p.67
Convention: Freed and Moore's setting: an extension of a discrete group by the circle, not of a compact Lie group; any such bundle, not only one with all irreducibles infinitely often, as K-theory takes; a product, as by Kuiper all of infinite rank over a compact space are; action and gradation norm continuous. In full: in Freed and Moore's setting, one extension of a discrete group by the circle, not that of a compact Lie group; the bundle is a product, as by Kuiper's theorem every Hilbert bundle with fibres of infinite dimension over a compact space is; action and gradation are norm continuous. Locally trivial bundles with strongly continuous action and gradation give the same K-theory.
-/
structure TwistedHilbertBundle (τ : EquivariantTwist) where
  /-- The fibre. -/
  fiber : Type
  /-- Its norm. -/
  [normedAddCommGroup : NormedAddCommGroup fiber]
  /-- Its inner product. -/
  [innerProductSpace : InnerProductSpace ℂ fiber]
  /-- It is complete: a Hilbert space. -/
  [completeSpace : CompleteSpace fiber]
  /-- The action of an element of the extended group, from the fibre over `x` to that over `g x`. -/
  op : τ.extension.carrier → C(τ.space, fiber →L[ℝ] fiber)
  /-- The action is multiplicative. -/
  op_mul : ∀ e e' x v, op (e * e') x v = op e (τ.act (τ.extension.ext.rightHom e') x) (op e' x v)
  /-- The circle acts by scalars. -/
  op_inl : ∀ (z : Circle) x v, op (τ.extension.ext.inl z) x v = (z : ℂ) • v
  /-- The distinguished lifts act by their phases. -/
  op_lift : ∀ (n : τ.kernel) x v, op (τ.lift n) x v = (τ.scalar n x : ℂ) • v
  /-- Elements with `φ = 1` act unitarily and those with `φ = -1` antiunitarily. -/
  inner_op : ∀ e x v w, ⟪op e x v, op e x w⟫_ℂ =
    signConj (τ.antilinearSign (τ.extension.ext.rightHom e)) ⟪v, w⟫_ℂ
  /-- The gradation. -/
  grading : C(τ.space, fiber →L[ℂ] fiber)
  /-- It is self-adjoint. -/
  isSelfAdjoint_grading : ∀ x, IsSelfAdjoint (grading x)
  /-- It is an involution. -/
  grading_grading : ∀ x v, grading x (grading x v) = v
  /-- It has the parity `c` with respect to the action. -/
  op_grading : ∀ e x v, op e x (grading x v) =
    ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
      grading (τ.act (τ.extension.ext.rightHom e) x) (op e x v)

instance {τ : EquivariantTwist} (H : TwistedHilbertBundle τ) : NormedAddCommGroup H.fiber :=
  H.normedAddCommGroup

instance {τ : EquivariantTwist} (H : TwistedHilbertBundle τ) : InnerProductSpace ℂ H.fiber :=
  H.innerProductSpace

instance {τ : EquivariantTwist} (H : TwistedHilbertBundle τ) : CompleteSpace H.fiber :=
  H.completeSpace

/-- A continuous equivariant family of odd self-adjoint Fredholm operators on a twisted graded
Hilbert bundle.  The square of each operator is `1` up to a compact operator.  Over a compact space
this changes nothing: every equivariant family of odd self-adjoint Fredholm operators is joined by
such families to one of this kind
(`FurtherNotions.TwistedHilbertBundle.exists_joinedIn_fredholmFamilies`), and two families of this kind
are homotopic exactly when such families join them
(`FurtherNotions.TwistedHilbertBundle.homotopic_iff_joinedIn_fredholmFamilies`).  Families on locally
trivial bundles that are only strongly continuous, while their squares less `1` are norm continuous,
give the same K-theory over a paracompact Hausdorff space, if `τ.kernel` has finite index, by
`FurtherNotions.FredholmK.bijective_toLocal`.

See more: standard textbooks
See more: Gomi, Freed–Moore K-theory, Section 3
See more: moore-segal-dbranes-ktheory-2d-tft p.67
Convention: in Freed and Moore's setting, one extension of a discrete group by the circle, not that of a compact Lie group; Fredholm operators are normalised to have square `1` modulo compact operators, as in Kasparov's groups and in the Fredholm model of twisted K-theory; the family is norm continuous.
-/
structure TwistedHilbertBundle.OddFredholm {τ : EquivariantTwist} (H : TwistedHilbertBundle τ) where
  /-- The operators. -/
  toFun : C(τ.space, H.fiber →L[ℂ] H.fiber)
  /-- They are self-adjoint. -/
  isSelfAdjoint : ∀ x, IsSelfAdjoint (toFun x)
  /-- They are odd. -/
  odd : ∀ x v, toFun x (H.grading x v) = -H.grading x (toFun x v)
  /-- Their squares are `1` up to compact operators. -/
  isCompactOperator : ∀ x, IsCompactOperator (toFun x * toFun x - 1 : H.fiber →L[ℂ] H.fiber)
  /-- They have the parity `c` with respect to the action. -/
  op_toFun : ∀ e x v, H.op e x (toFun x v) =
    ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
      toFun (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v)

/-- A twisted graded Hilbert bundle with a family of odd Fredholm operators. Over a compact
Hausdorff space, if `τ.kernel` has finite index, their classes in `FurtherNotions.FredholmK` correspond
to the classes of Karoubi's triples of a bundle with two gradations
(`FurtherNotions.FredholmK.existsUnique_addEquiv`).

See more: standard textbooks
See more: Gomi, Freed–Moore K-theory, Section 3
See more: moore-segal-dbranes-ktheory-2d-tft p.67
Convention: in Freed and Moore's setting, one extension of a discrete group by the circle, not that of a compact Lie group.
-/
structure TwistedFredholm (τ : EquivariantTwist) where
  /-- The bundle. -/
  bundle : TwistedHilbertBundle τ
  /-- The operators. -/
  operator : bundle.OddFredholm

namespace TwistedFredholm

variable {τ : EquivariantTwist}

/-- Two families on one bundle are homotopic if a continuous path of families joins them. -/
def Homotopic (P Q : TwistedFredholm τ) : Prop :=
  ∃ (H : TwistedHilbertBundle τ) (F : unitInterval → H.OddFredholm),
    Continuous (fun p : unitInterval × τ.space => (F p.1).toFun p.2) ∧
    P = ⟨H, F 0⟩ ∧ Q = ⟨H, F 1⟩

/-- `P` is a direct sum of `Q` and `R`: a continuous family of unitary maps carries the actions, the
gradations and the operators to those of the two summands. -/
def IsDirectSum (P Q R : TwistedFredholm τ) : Prop :=
  ∃ f : C(τ.space, P.bundle.fiber →L[ℂ] WithLp 2 (Q.bundle.fiber × R.bundle.fiber)),
    (∀ x, Function.Surjective (f x) ∧ ∀ v, ‖f x v‖ = ‖v‖) ∧
    (∀ e x v, f (τ.act (τ.extension.ext.rightHom e) x) (P.bundle.op e x v) =
      WithLp.toLp 2 (Q.bundle.op e x (f x v).fst, R.bundle.op e x (f x v).snd)) ∧
    (∀ x v, f x (P.bundle.grading x v) =
      WithLp.toLp 2 (Q.bundle.grading x (f x v).fst, R.bundle.grading x (f x v).snd)) ∧
    ∀ x v, f x (P.operator.toFun x v) =
      WithLp.toLp 2 (Q.operator.toFun x (f x v).fst, R.operator.toFun x (f x v).snd)

/-- The relations of the group of Fredholm families. -/
def relations (τ : EquivariantTwist) : AddSubgroup (FreeAbelianGroup (TwistedFredholm τ)) :=
  AddSubgroup.closure
    ({a | ∃ P Q : TwistedFredholm τ, P.Homotopic Q ∧ a = .of P - .of Q} ∪
      {a | ∃ P Q R : TwistedFredholm τ, P.IsDirectSum Q R ∧ a = .of P - .of Q - .of R} ∪
      {a | ∃ P : TwistedFredholm τ,
        (∀ x, P.operator.toFun x * P.operator.toFun x = 1) ∧ a = .of P})

end TwistedFredholm

/-- Twisted equivariant K-theory of degree zero, `^φK^{(τ,c)}(X//G)`, by Fredholm operators: the
equivariant families of odd self-adjoint Fredholm operators on twisted graded Hilbert bundles, up to
homotopy, added by direct sum, a family of invertible operators being zero.  Let `τ.kernel` have
finite index. Over a compact space this is the set of homotopy classes of families on one bundle
that contains every other, by `FurtherNotions.FredholmK.exists_universalHilbertBundle`; if some elements
have `c = -1`, of the families that absorb every family of involutions. Over a paracompact Hausdorff
space families on locally trivial bundles, with the topologies of Atiyah and Segal, give the same
group, by `FurtherNotions.FredholmK.bijective_toLocal`.  If no element of the group is odd, over a
compact Hausdorff space it is also the K-group of twisted bundles of finite rank, a bundle having
the class of the families of which it is the kernel
(`FurtherNotions.FredholmK.existsUnique_addEquiv_moduleClasses`).

See more: standard textbooks
See more: Gomi, Freed–Moore K-theory, Section 3
See more: moore-segal-dbranes-ktheory-2d-tft p.67
Convention: in Freed and Moore's setting, one extension of a discrete group by the circle, not that of a compact Lie group; families on all twisted Hilbert bundles, invertible ones being zero, in place of the homotopy classes on one bundle that contains every other; over a compact space this is the same group.
-/
def FredholmK (τ : EquivariantTwist) : Type 1 :=
  FreeAbelianGroup (TwistedFredholm τ) ⧸ TwistedFredholm.relations τ

instance (τ : EquivariantTwist) : AddCommGroup (FredholmK τ) :=
  inferInstanceAs
    (AddCommGroup (FreeAbelianGroup (TwistedFredholm τ) ⧸ TwistedFredholm.relations τ))

/-- The class of a family of Fredholm operators. Over a compact space, if `τ.kernel` has finite
index, every class is that of a family on one universal bundle, and there two families that absorb
the involutions have the same class exactly when they are homotopic
(`FurtherNotions.FredholmK.exists_universalHilbertBundle`).

See more: standard textbooks
See more: moore-segal-dbranes-ktheory-2d-tft p.67
Convention: in Freed and Moore's setting, one extension of a discrete group by the circle, not that of a compact Lie group.
-/
def FredholmK.mk {τ : EquivariantTwist} (P : TwistedFredholm τ) : FredholmK τ :=
  QuotientAddGroup.mk (FreeAbelianGroup.of P)

/-- The second gradation `-ε exp(π ε F)` of a family `F` of odd Fredholm operators on a bundle with
gradation `ε`.  It is `ε` where `F` is an involution and `-ε` on the kernel of `F`. -/
def TwistedHilbertBundle.OddFredholm.rotated {τ : EquivariantTwist} {H : TwistedHilbertBundle τ}
    (F : H.OddFredholm) (x : τ.space) : H.fiber →L[ℂ] H.fiber :=
  -(H.grading x * NormedSpace.exp ((Real.pi : ℂ) • (H.grading x * F.toFun x)))

/-- The triple `T` is the difference of the two gradations `ε` and `-ε exp(π ε F)` of a family `F`
of odd Fredholm operators: its bundle embeds in the Hilbert bundle, equivariantly, its gradations
are the restrictions of these two, and they agree on the orthogonal complement. Over a compact
Hausdorff space exactly one isomorphism of Karoubi's group with the group of Fredholm families sends
every triple to the families of which it is the difference
(`FurtherNotions.FredholmK.existsUnique_addEquiv`).

See more: Gomi, Freed–Moore K-theory, Section 4
Convention: the gradation `ε` comes first, and the second one is Atiyah and Singer's `-exp(π F ε) ε`, which is `-ε exp(π ε F)`; so if `F` has the kernel `V` and is an involution on its complement, the difference is `V` with the gradations `ε` and `-ε`.
-/
def TwistedFredholm.HasDifference {τ : EquivariantTwist} (P : TwistedFredholm τ)
    (T : GradationTriple τ) : Prop :=
  ∃ ψ : ∀ x, T.toTwistedBundle.bundle.E x →ₗ[ℂ] P.bundle.fiber,
    (∀ x, Function.Injective (ψ x)) ∧
    Continuous (fun p : TotalSpace ℂ T.toTwistedBundle.bundle.E => ψ p.proj p.snd) ∧
    (∀ e x v, ψ _ (T.toTwistedBundle.op e rfl v) = P.bundle.op e x (ψ x v)) ∧
    (∀ x v, ψ x (T.first.toFun x v) = P.bundle.grading x (ψ x v)) ∧
    (∀ x v, ψ x (T.second.toFun x v) = P.operator.rotated x (ψ x v)) ∧
    ∀ x w, (∀ v, ⟪ψ x v, w⟫_ℂ = 0) → P.operator.rotated x w = P.bundle.grading x w

end FurtherNotions

end
