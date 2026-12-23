/-
The classical limit of a weight representation of the h-adic quantum group of a group.
-/
import Canon.Lie.StandardRMatrix
import Canon.LinearAlgebraicGroup.Representation
import Canon.LinearAlgebraicGroup.Torus
import Canon.QuantumGroup.HadicWeightRep

/-!
# Classical limits of weight representations

For a reductive group `G` with maximal torus `T` the reduction modulo `ħ` of a weight
representation of `U_ħ(𝔤)` with weights in `X*(T)` is the differential of an algebraic
representation of `G`.

## Main definitions

* `QuantumGroup.HadicWeightRep.IsClassicalLimit G T e f W R π`: the representation `R` of `G` is
  the classical limit of `W` along the reduction `π`.
-/

open PowerSeries LinearAlgebraicGroup

noncomputable section

namespace QuantumGroup.HadicWeightRep

variable {n : Type*} [Fintype n] [DecidableEq n] (G T : Subgroup (GL n ℂ))
  {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ (lieSubalgebra G T))}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))}
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The data `B`, `α`, `e`, `f` of a quantum group are those of the group `G` with maximal torus
`T`: the group is connected reductive, `e` and `f` are Chevalley generators for the base `α` of
the roots with respect to the Lie algebra of `T`, and the coroot of `α i` for the form `B` is
`⁅e i, f i⁆`, so that the Cartan matrix of `B` is that of `G`. -/
def IsGroupData (B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T)))
    (α : ι → Module.Dual ℂ (lieSubalgebra G T)) (e f : ι → lieAlgebra G) : Prop :=
  IsReductive G ∧ @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)) ∧ IsMaximalTorus G T ∧
    (lieSubalgebra G T).IsChevalleyGenerators α e f ∧
    ∀ i (h : lieSubalgebra G T), (h : lieAlgebra G) = ⁅e i, f i⁆ →
      ∀ l : Module.Dual ℂ (lieSubalgebra G T), 2 * B (α i) l = B (α i) (α i) * l h

/-- The rational representation `R` of the group `G` on `V` is the **classical limit** of the
weight representation `W` of the h-adic quantum group of `G` along the map `π : W → V`. The group
`G` is connected reductive and the data of the quantum group are those of `G`: `T` is a maximal
torus, `e`, `f` are Chevalley generators for the base `α` of the roots with respect to its Lie
algebra and the coroots of the form `B` are the `⁅e i, f i⁆`. Further, `π` is the reduction modulo
`ħ`, onto with kernel `ħ W` and semilinear for the constant coefficient, and it carries the
actions of `x` in the Cartan subalgebra, of `E i` and of
`F i` to the differential of `R` at `x`, `e i` and `f i`. As `G` is connected, this determines `R`
up to an isomorphism compatible with `π`.

See more: standard textbooks
Convention: `T` gives the Cartan subalgebra; unlike `IsDeformation` the group is connected reductive and the classical side is a representation of `G`; `π` identifies `V` with `W / ħ W`. -/
def IsClassicalLimit (e f : ι → lieAlgebra G) (W : HadicWeightRep Λ B α) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (R : Representation ℂ G V)
    (π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V) : Prop :=
  IsGroupData G T B α e f ∧
    Function.Surjective π ∧ (∀ w, π w = 0 → ∃ w', w = (X : ℂ⟦X⟧) • w') ∧ IsRational G R ∧
      ∃ r : lieAlgebra G → Module.End ℂ V, IsDifferential G R r ∧
        (∀ (x : lieSubalgebra G T) (w : W.M), π (W.H x w) = r (x : lieAlgebra G) (π w)) ∧
        (∀ i (w : W.M), π (W.E i w) = r (e i) (π w)) ∧ ∀ i (w : W.M), π (W.F i w) = r (f i) (π w)

end QuantumGroup.HadicWeightRep
