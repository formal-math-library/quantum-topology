/-
Central simple superalgebras over a field.
-/
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super.BrauerClass
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Central simple superalgebras

A *superalgebra* over a field `k` is an algebra `A` with a grading `𝒜 : ZMod 2 → Submodule k A`
(`GradedAlgebra 𝒜`): `𝒜 0` is the even part and `𝒜 1` the odd part. It is *central simple* when
it is finite-dimensional and not zero, has no homogeneous two-sided ideals besides `⊥` and `⊤`,
and its supercentre is `k`: the homogeneous elements `z` with `z a = (-1) ^ (|z| |a|) a z` for
all homogeneous `a` are the scalars.

## Main definitions

* `BrauerWall.IsCentralSimple 𝒜`: the superalgebra graded by `𝒜` is central simple.
* `BrauerWall.CentralSimpleSuperalgebra k`: the central simple superalgebras over `k`.
* `BrauerWall.CentralSimpleSuperalgebra.unit k`: the field itself, in degree `0`.
-/

universe u

namespace BrauerWall

variable {k : Type u} [Field k]

/-- A superalgebra `A` over `k`, graded by `𝒜`, is *central simple* when it is not zero and
finite-dimensional, its only two-sided ideals that are homogeneous are `⊥` and `⊤`, and its
supercentre consists of the scalars: every homogeneous `z` of degree `i` with
`z * a = (-1) ^ (i * j) • (a * z)` for all homogeneous `a` of degree `j` is a scalar. -/
def IsCentralSimple {A : Type u} [Ring A] [Algebra k A] (𝒜 : ZMod 2 → Submodule k A)
    [GradedAlgebra 𝒜] : Prop :=
  Nontrivial A ∧ Module.Finite k A ∧
    (∀ I : Ideal A, I.IsTwoSided → I.IsHomogeneous 𝒜 → I = ⊥ ∨ I = ⊤) ∧
    ∀ (i : ZMod 2) (z : A), z ∈ 𝒜 i →
      (∀ (j : ZMod 2), ∀ a ∈ 𝒜 j, z * a = (-1 : k) ^ (i.val * j.val) • (a * z)) →
      z ∈ Set.range (algebraMap k A)

/-- A *central simple superalgebra* over the field `k`: an algebra with a grading by `ZMod 2`,
into an even and an odd part, that is not zero and finite-dimensional, has no homogeneous
two-sided ideals besides `⊥` and `⊤`, and whose supercentre consists of the scalars.

See more: johnson-freyd-classification-topological-orders p.22; entries p.11851
Convention: the sources take `k` to be the complex numbers or a field of characteristic
different from `2`; the same definition is used for every field. -/
structure CentralSimpleSuperalgebra (k : Type u) [Field k] where
  /-- The underlying algebra. -/
  carrier : Type u
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  /-- The even part and the odd part. -/
  grading : ZMod 2 → Submodule k carrier
  [gradedAlgebra : GradedAlgebra grading]
  isCentralSimple : IsCentralSimple grading

namespace CentralSimpleSuperalgebra

variable (A : CentralSimpleSuperalgebra k)

/-- A central simple superalgebra is a ring. -/
instance instRing : Ring A.carrier :=
  A.ring

/-- A central simple superalgebra is an algebra over the field. -/
instance instAlgebra : Algebra k A.carrier :=
  A.algebra

/-- A central simple superalgebra is graded by its even and its odd part. -/
instance instGradedAlgebra : GradedAlgebra A.grading :=
  A.gradedAlgebra

end CentralSimpleSuperalgebra

section CentralSimple

variable {A : Type u} [Ring A] [Algebra k A] {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜]

/-- A central simple superalgebra is not zero. -/
theorem IsCentralSimple.nontrivial (h : IsCentralSimple 𝒜) : Nontrivial A :=
  h.1

/-- A central simple superalgebra is finite-dimensional. -/
theorem IsCentralSimple.finite (h : IsCentralSimple 𝒜) : Module.Finite k A :=
  h.2.1

/-- The homogeneous two-sided ideals of a central simple superalgebra are `⊥` and `⊤`. -/
theorem IsCentralSimple.simple (h : IsCentralSimple 𝒜) (I : Ideal A) (hI : I.IsTwoSided)
    (hIh : I.IsHomogeneous 𝒜) : I = ⊥ ∨ I = ⊤ :=
  h.2.2.1 I hI hIh

/-- The supercentre of a central simple superalgebra consists of the scalars. -/
theorem IsCentralSimple.supercentral (h : IsCentralSimple 𝒜) (i : ZMod 2) (z : A)
    (hz : Algebra.IsSupercentral 𝒜 i z) : z ∈ Set.range (algebraMap k A) :=
  h.2.2.2 i z hz.1 hz.2

/-- A central simple superalgebra has trivial supercentre and its scalars are faithful. -/
theorem IsCentralSimple.hasTrivialSupercenter (h : IsCentralSimple 𝒜) :
    Algebra.HasTrivialSupercenter 𝒜 :=
  haveI := h.nontrivial
  ⟨(algebraMap k A).injective, h.supercentral⟩

/-- The field, concentrated in degree `0`, is a central simple superalgebra. -/
theorem isCentralSimple_pureEven : IsCentralSimple (TenfoldWay.pureEvenGrading k k) :=
  ⟨inferInstance, inferInstance, fun I _ _ => Ideal.eq_bot_or_top I, fun _ z _ _ => ⟨z, rfl⟩⟩

end CentralSimple

/-- The field `k`, concentrated in degree `0`, as a central simple superalgebra. -/
noncomputable def CentralSimpleSuperalgebra.unit (k : Type u) [Field k] :
    CentralSimpleSuperalgebra k where
  carrier := k
  grading := TenfoldWay.pureEvenGrading k k
  isCentralSimple := isCentralSimple_pureEven

end BrauerWall
