import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Topology.FiberBundle.Constructions
import Canon.Topology.VectorBundle.Classical.Defs
import Canon.Topology.VectorBundle.Constructions
import Canon.Topology.VectorBundle.Complex
import Canon.AlgebraicTopology.CharacteristicClass.StiefelWhitney.Projective
import Canon.AlgebraicTopology.CharacteristicClass.Chern
import Canon.AlgebraicTopology.CharacteristicClass.Universal

open CategoryTheory Opposite Bundle TopPair TensorProduct

local notation:max "ℂ^" n:max => EuclideanSpace ℂ (Fin n)
local notation:max "ℝ^" n:max => EuclideanSpace ℝ (Fin n)

namespace Bundle

/-- The real decomposition `V ⊗ ℂ = V ⊕ iV` of the complexification of a real vector space `V`:
the `ℝ`-linear map `ℂ ⊗[ℝ] V → V × V`, `z ⊗ x ↦ (re z · x, im z · x)`, sending `x + iy` to
`(x, y)`. It is bijective, and carries multiplication by `i` to `J(x, y) = (−y, x)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §15.
See more: Randal-Williams, Characteristic classes and K-theory.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Realification and
complexification').
Catalogue: ht-con-complexification-of-a-vector-bundle. -/
noncomputable def Complexification.reIm (V : Type*) [AddCommGroup V] [Module ℝ V] :
    ℂ ⊗[ℝ] V →ₗ[ℝ] V × V :=
  ((TensorProduct.lid ℝ V).toLinearMap ∘ₗ LinearMap.rTensor V Complex.reLm).prod
    ((TensorProduct.lid ℝ V).toLinearMap ∘ₗ LinearMap.rTensor V Complex.imLm)

section Complexification

set_option linter.unusedVariables false in
/-- The *complexification* `ξ ⊗ ℂ` of a real vector bundle `ξ` with model fibre `F` and fibres
`E b`: the family whose fibre over `b` is the complexification `ℂ ⊗[ℝ] E b` of `E b`, a complex
vector space. Its total space is topologised through `(ξ ⊗ ℂ)_ℝ ≅ ξ ⊕ ξ`
(`Bundle.Complexification.TotalSpace.topologicalSpace`). The model fibre `F` of `ξ` is recorded
so that the total space of `ξ` can be found; `ξ ⊗ ℂ` has model `ℂ ⊗ F`, `ℂⁿ` when `F = ℝⁿ`. The
zero bundle goes to the zero bundle, and over the empty base the family is empty. A `def`, with
its fibre instances given explicitly below.
Original citation: Milnor, Stasheff, Characteristic Classes, §15.
See more: Randal-Williams, Characteristic classes and K-theory.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Realification and
complexification').
Catalogue: ht-con-complexification-of-a-vector-bundle. -/
@[nolint unusedArguments]
def Complexification {B : Type*} (F : Type*) (E : B → Type*) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] (b : B) : Type _ :=
  ℂ ⊗[ℝ] E b

variable {B : Type*} {F : Type*} {E : B → Type*} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)]

/-- The fibre `ℂ ⊗[ℝ] E b` of `ξ ⊗ ℂ` is an additive group.
Original citation: Milnor, Stasheff, Characteristic Classes, §15.
See more: Randal-Williams, Characteristic classes and K-theory.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Realification and
complexification').
Catalogue: ht-con-complexification-of-a-vector-bundle. -/
noncomputable instance Complexification.instAddCommGroup (b : B) :
    AddCommGroup (Complexification F E b) :=
  inferInstanceAs (AddCommGroup (ℂ ⊗[ℝ] E b))

/-- The fibre `ℂ ⊗[ℝ] E b` of `ξ ⊗ ℂ` is a complex vector space, `ℂ` acting on the left factor.
Original citation: Milnor, Stasheff, Characteristic Classes, §15.
See more: Randal-Williams, Characteristic classes and K-theory.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Realification and
complexification').
Catalogue: ht-con-complexification-of-a-vector-bundle. -/
noncomputable instance Complexification.instModule (b : B) :
    Module ℂ (Complexification F E b) :=
  inferInstanceAs (Module ℂ (ℂ ⊗[ℝ] E b))

/-- The fibre of `ξ ⊗ ℂ` over `b` carries the topology of `E b × E b` under `x + iy ↦ (x, y)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §15.
See more: Randal-Williams, Characteristic classes and K-theory.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Realification and
complexification').
Catalogue: ht-con-complexification-of-a-vector-bundle. -/
noncomputable instance Complexification.instTopologicalSpace [∀ b, TopologicalSpace (E b)]
    (b : B) : TopologicalSpace (Complexification F E b) :=
  TopologicalSpace.induced (Complexification.reIm (E b)) inferInstance

/-- The canonical map `E(ξ ⊗ ℂ) → E(ξ ⊕ ξ)`, `⟨b, x + iy⟩ ↦ ⟨b, (x, y)⟩`, the total-space map of
the real isomorphism `(ξ ⊗ ℂ)_ℝ ≅ ξ ⊕ ξ`; the Whitney sum is Mathlib's `E ×ᵇ E` with model
`F × F`. `F'` is the model fibre of `ξ ⊗ ℂ`.
Original citation: Milnor, Stasheff, Characteristic Classes, §15.
See more: Randal-Williams, Characteristic classes and K-theory.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Realification and
complexification').
Catalogue: ht-con-complexification-of-a-vector-bundle. -/
noncomputable def Complexification.toWhitneySum {F' : Type*}
    (x : TotalSpace F' (Complexification F E)) : TotalSpace (F × F) (E ×ᵇ E) :=
  ⟨x.proj, Complexification.reIm (E x.proj) x.snd⟩

/-- The total space `E(ξ ⊗ ℂ)` carries the topology induced by `(ξ ⊗ ℂ)_ℝ ≅ ξ ⊕ ξ`, i.e. by
`Bundle.Complexification.toWhitneySum` from the Whitney sum topology (a subspace of
`E(ξ) × E(ξ)`).
Original citation: Milnor, Stasheff, Characteristic Classes, §15.
See more: Randal-Williams, Characteristic classes and K-theory.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Realification and
complexification').
Catalogue: ht-con-complexification-of-a-vector-bundle. -/
noncomputable instance Complexification.TotalSpace.topologicalSpace {F' : Type*}
    [TopologicalSpace (TotalSpace F E)] : TopologicalSpace (TotalSpace F' (Complexification F E)) :=
  TopologicalSpace.induced Complexification.toWhitneySum inferInstance

end Complexification

variable {T : OrdinaryCohomologyWithCup.{0} ℤ}

/-- The `i`-th *Pontryagin class* `pᵢ(ξ) = (−1)ⁱ c₂ᵢ(ξ ⊗ ℂ) ∈ H⁴ⁱ(B; ℤ)` of a real `n`-plane bundle
`ξ` (model `ℝⁿ`, fibres `E b`), for the system of Chern classes `c`, the complex `n`-plane bundle
structure of `ξ ⊗ ℂ` being given. The odd classes `c₂ᵢ₊₁(ξ ⊗ ℂ)`, of order `2`, are ignored;
the sign avoids signs in later formulas. `pᵢ(ξ) = 0` for `2i > n`; `p₀(ξ) = c₀(ξ ⊗ ℂ)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §15.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 2.5.1; Miller, Lectures on
Algebraic Topology; Kirby–Melvin, Canonical framings for 3-manifolds, arXiv:math/9903056.
Original citation: Hatcher, Vector Bundles and K-Theory, p. 3.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 2.5.1; Moore, Lecture Notes
on Seiberg-Witten Invariants.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Realification and
complexification').
See more: May, A concise course in algebraic topology, §7, Definition, unnumbered (p. 199).
Catalogue: ht-def-pontryagin-class. -/
noncomputable def ChernClasses.pontryaginClass (c : ChernClasses T) (i n : ℕ) {B : Type}
    [TopologicalSpace B] (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace ℝ^n E)] [∀ b, TopologicalSpace (E b)] [FiberBundle ℝ^n E]
    [VectorBundle ℝ ℝ^n E] [FiberBundle ℂ^n (Complexification ℝ^n E)]
    [VectorBundle ℂ ℂ^n (Complexification ℝ^n E)] :
    (incl.op ⋙ T.A ((2 * (2 * i) : ℕ) : ℤ)).obj (op (TopCat.of B)) :=
  ((-1 : ℤ) ^ i) • c.chernClass (2 * i) n (Complexification ℝ^n E)

end Bundle
