import Canon.AlgebraicGeometry.Analytic.Analytification
import Canon.AlgebraicGeometry.Modules.TensorTwist
import Canon.FurtherNotions.ChernClass
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The rational Chern character of a vector bundle on a complex variety

Let `X` be a scheme over a subfield `k` of `ℂ`. A vector bundle `E` on `X`, given by its sheaf of
sections, has a complex vector bundle over the space `X(ℂ)` of complex points. The Chern character
of `E` is formed with the Chern classes of this bundle.

## Main definitions

* `ComplementaryLemmas.ComplexBundle s E`: the total space of the bundle of `E` over `X(ℂ)`.
* `AlgebraicGeometry.Scheme.RationalChernCharacter s E`: the classes `ch_i(E)`.
-/

open CategoryTheory AlgebraicGeometry Scheme

noncomputable section

namespace ComplementaryLemmas

variable {k : Type} [Field k] [Algebra k ℂ] {X : Scheme.{0}} (s : X ⟶ Spec (.of k)) (E : X.Modules)

/-- The fibre of a sheaf of modules `E` at a complex point `x`: the sections of `x^* E`. -/
def ComplexFibre (x : X.ValuedPoints s ℂ) : Type := Γ((Modules.pullback x.1).obj E, ⊤)

namespace ComplexFibre

variable {s E} {x : X.ValuedPoints s ℂ}

instance : AddCommGroup (ComplexFibre s E x) :=
  inferInstanceAs (AddCommGroup Γ((Modules.pullback x.1).obj E, ⊤))

instance : Module Γ(Spec (.of ℂ), ⊤) (ComplexFibre s E x) :=
  inferInstanceAs (Module Γ(Spec (.of ℂ), ⊤) Γ((Modules.pullback x.1).obj E, ⊤))

instance : Module ℂ (ComplexFibre s E x) :=
  Module.compHom _ (Scheme.ΓSpecIso (.of ℂ)).inv.hom

/-- The value at `x` of a section of `E` over an open set that contains `x`. -/
def value {U : X.Opens} (h : ⊤ ≤ x.1 ⁻¹ᵁ U) (e : Γ(E, U)) : ComplexFibre s E x :=
  ((Modules.pullback x.1).obj E).presheaf.map (homOfLE h).op
    (((Modules.pullbackPushforwardAdjunction x.1).unit.app E).app U e)

end ComplexFibre

/-- The total space of the complex vector bundle over `X(ℂ)` with the sheaf of sections `E`: the
pairs of a point and a vector of the fibre there. -/
@[ext]
structure ComplexBundle where
  /-- The point. -/
  point : X.ValuedPoints s ℂ
  /-- The vector. -/
  vector : ComplexFibre s E point

namespace ComplexBundle

/-- Vectors are multiplied by complex numbers. -/
instance : MulAction ℂ (ComplexBundle s E) where
  smul a v := ⟨v.point, a • v.vector⟩
  one_smul v := congrArg (mk v.point) (one_smul ℂ v.vector)
  mul_smul a b v := congrArg (mk v.point) (mul_smul a b v.vector)

variable {s E} in
/-- The vector `∑ a_i e_i(x)` for sections `e_i` over an open set, a point `x` of this set and
complex numbers `a_i`. -/
def combination {U : X.Opens} {n : ℕ} (e : Fin n → Γ(E, U))
    (p : {x : X.ValuedPoints s ℂ // ⊤ ≤ x.1 ⁻¹ᵁ U} × (Fin n → ℂ)) : ComplexBundle s E :=
  ⟨p.1, ∑ i, p.2 i • ComplexFibre.value p.1.2 (e i)⟩

/-- The finest topology for which `∑ a_i e_i(x)` depends continuously on the point `x` and on the
numbers `a_i`, for all sections `e_i` over open sets. -/
instance : TopologicalSpace (ComplexBundle s E) :=
  ⨆ (U : X.Opens) (n : ℕ) (e : Fin n → Γ(E, U)), .coinduced (combination e) inferInstance

/-- The projection to the space of complex points. -/
def proj : C(ComplexBundle s E, X.ValuedPoints s ℂ) where
  toFun := point
  continuous_toFun := continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun _ =>
    continuous_iSup_dom.2 fun _ => continuous_coinduced_dom.2 <|
      continuous_subtype_val.comp continuous_fst

end ComplexBundle

end ComplementaryLemmas

namespace AlgebraicGeometry.Scheme

open ComplementaryLemmas Finset

/-- The **rational Chern character** of a vector bundle `E` on a scheme `X` over a subfield of `ℂ`:
the classes `ch_i(E)` formed with the Chern classes `c_i` of the complex vector bundle of `E` over
`X(ℂ)`. The class `ch_0` is the rank, and `i! ch_i` is the sum of the `i`-th powers of the Chern
roots, which is determined by the `c_i` through Newton's identities.

The classes are in the cohomology of `X(ℂ)` with complex coefficients, which contains the rational
one. The rank of `E` is constant, as it is for connected `X`.
See more: simpson-moduli-ii, p. 17, prose (§6).
Catalogue: rt-def-higgs-bundles-semiharmonic-harmonic-type. -/
structure RationalChernCharacter {k : Type} [Field k] [Algebra k ℂ] {X : Scheme.{0}}
    (s : X ⟶ Spec (.of k)) (E : X.Modules) where
  /-- The rank of `E`. -/
  rank : ℕ
  isLocallyFreeOfRank : Modules.IsLocallyFreeOfRank rank E
  /-- The Chern classes `c_i(E)`. -/
  chernClass : ℕ → ComplexCohomology (X.ValuedPoints s ℂ)
  isChernClasses : IsChernClasses (ComplexBundle.proj s E) rank chernClass
  /-- The classes `ch_i(E)`. -/
  ch : ℕ → ComplexCohomology (X.ValuedPoints s ℂ)
  ch_zero : ch 0 = rank
  newton : ∀ i, i * chernClass i = (-1) ^ (i + 1) *
    ∑ a ∈ antidiagonal i with a.1 < i, (-1) ^ a.1 * chernClass a.1 * (a.2.factorial * ch a.2)

end AlgebraicGeometry.Scheme
