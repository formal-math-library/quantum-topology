/-
Tests for quantized universal enveloping algebras.
-/
import Canon.Hadic.QUEAlgebra
import Canon.Hadic.Antipode.Sanity
import Canon.Hadic.Basic.Sanity
import Canon.Lemmas.Hadic.QUEAlgebra
import Canon.Lemmas.Lie.Sp4Chevalley
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.WordPositivity
import Mathlib.Data.Complex.Basic

/-!
# Tests for QUE-algebras

* Examples: the Drinfeld–Jimbo algebra `U_h(𝔤)` of a finite-dimensional Lie algebra with
  Chevalley generators, over any field of characteristic zero, over `ℂ` at `q = e^{h/2}` and for
  `sp₄` over `ℚ`; the series `U(𝔤)[[h]]` over the enveloping algebra of an abelian Lie algebra
  `𝔤`, with the undeformed structure; the power series ring, whose classical limit is the zero
  Lie algebra.
* Properties: a QUE-algebra has no `h`-torsion, its unit is not a multiple of `h`, its
  coproduct is cocommutative modulo `h`, its antipode is determined by the coproduct and the
  counit; the congruences for the counit and the antipode follow from that for the coproduct.
* Non-examples: the functions on the group `ℤ/2 × ℤ/2`, a topologically free topological Hopf
  algebra whose reduction modulo `h` is not an enveloping algebra; the power series ring with
  the zero map in place of the antipode.
-/

namespace Hadic.QUEAlgebraSanity

open PowerSeries

universe u

/-! ### The Drinfeld–Jimbo algebra -/

section DrinfeldJimbo

open QuantumGroup

/-- **The Drinfeld–Jimbo algebra is a QUE-algebra.**  Let `𝔤` be a finite-dimensional Lie
algebra over a field `K` of characteristic zero with Chevalley generators whose matrix is that
of a Cartan datum `C` with a longest reduced word, and let `t` be a power series with nonzero
constant term.  The algebra `U_h(𝔤)` at `q = e^{t h}`, with its coproduct, its counit and its
antipode, is a QUE-algebra: its classical limit is `U(𝔤)`, the generators `E i`, `F i`, `H i`
reducing to the Chevalley generators. -/
theorem isQUEAlgebra_uhB {I : Type u} [DecidableEq I] [Fintype I] (K : Type u) [Field K]
    [CharZero K] [Algebra ℚ K] (C : CartanDatum I) (t : K⟦X⟧) {g : Type u} [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] {𝔥 : LieSubalgebra K g} (b : LieAlgebra.Basis I 𝔥)
    (w : List I) (hw : C.IsLongestWord w) (ht : constantCoeff t ≠ 0)
    (hb : ∀ i j, b.A i j = C.cartan j i) :
    IsQUEAlgebra K (UhB.comul K C t) (UhB.counit K C t) (UhB.antipode K C t) :=
  UhB.isQUEAlgebra K C t b w hw ht hb

/-- The example of the source: over the complex numbers the formal version of the quantum group
at `q = e^{h/2}`, with `K i = q^{d_i H_i}`, is a QUE-algebra, for every finite-dimensional
complex Lie algebra with Chevalley generators of finite type. -/
theorem isQUEAlgebra_uhB_complex {I : Type} [DecidableEq I] [Fintype I] (C : CartanDatum I)
    {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] {𝔥 : LieSubalgebra ℂ g}
    (b : LieAlgebra.Basis I 𝔥) (w : List I) (hw : C.IsLongestWord w)
    (hb : ∀ i j, b.A i j = C.cartan j i) :
    IsQUEAlgebra ℂ (UhB.comul ℂ C (PowerSeries.C (1 / 2 : ℂ)))
      (UhB.counit ℂ C (PowerSeries.C (1 / 2 : ℂ)))
      (UhB.antipode ℂ C (PowerSeries.C (1 / 2 : ℂ))) :=
  isQUEAlgebra_uhB ℂ C _ b w hw (by rw [constantCoeff_C]; norm_num) hb

/-- A concrete QUE-algebra: `U_h(sp₄)` over `ℚ` at `q = e^{h/2}`, of type `B₂`. -/
theorem isQUEAlgebra_uhB_sp4 :
    IsQUEAlgebra ℚ (UhB.comul ℚ CartanDatum.typeB2 (PowerSeries.C (1 / 2 : ℚ)))
      (UhB.counit ℚ CartanDatum.typeB2 (PowerSeries.C (1 / 2 : ℚ)))
      (UhB.antipode ℚ CartanDatum.typeB2 (PowerSeries.C (1 / 2 : ℚ))) :=
  isQUEAlgebra_uhB ℚ CartanDatum.typeB2 _ LieAlgebra.Sp4Chevalley.basis [0, 1, 0, 1]
    CartanDatum.isLongestWord_typeB2 (by rw [constantCoeff_C]; norm_num)
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl)

end DrinfeldJimbo

/-! ### The series over an enveloping algebra -/

section Enveloping

open EnvelopingSeries

variable {K : Type u} [Field K] {g : Type u} [LieRing g] [LieAlgebra K g]

/-- **The undeformed example.**  For an abelian Lie algebra `𝔤` over a field `K`, the series
`U(𝔤)[[h]]` over the enveloping algebra, with the constant coproduct, counit and antipode, are
a QUE-algebra; its classical limit is `U(𝔤)`. -/
theorem isQUEAlgebra_envelopingSeries (hg : ∀ x y : g, ⁅x, y⁆ = 0) :
    IsQUEAlgebra K (comul K g) (counit K g) (antipodeHom hg).toLinearMap :=
  EnvelopingSeries.isQUEAlgebra hg

/-- The structure of that example: the coproduct, the counit and the antipode are the maps of
algebras over `K⟦X⟧` with `Δ x = x ⊗̂ 1 + 1 ⊗̂ x`, `ε x = 0` and `S x = -x` for `x` in `𝔤`. -/
theorem envelopingSeries_gen (hg : ∀ x y : g, ⁅x, y⁆ = 0) (x : g) :
    comul K g (gen K g x) = tmul K (gen K g x) 1 + tmul K 1 (gen K g x) ∧
      counit K g (gen K g x) = 0 ∧ antipodeHom hg (gen K g x) = -gen K g x :=
  ⟨comul_gen K g x, counit_gen K g x, antipodeHom_gen hg x⟩

end Enveloping

/-! ### The power series ring -/

section PowerSeries

variable (k : Type u) [Field k]

/-- For the power series ring itself the conditions on the module and on the classical limit
are empty: `k⟦X⟧` with a coproduct, a counit and a map `S` is a QUE-algebra exactly when these
make it a topological Hopf algebra.  Its classical limit is the zero Lie algebra. -/
theorem isQUEAlgebra_powerSeries_iff (Δ : k⟦X⟧ →ₐ[k⟦X⟧] completedTensor k k⟦X⟧ k⟦X⟧)
    (ε : k⟦X⟧ →ₐ[k⟦X⟧] k⟦X⟧) (S : k⟦X⟧ →ₗ[k⟦X⟧] k⟦X⟧) :
    IsQUEAlgebra k Δ ε S ↔ IsAntipode k Δ ε S :=
  Hadic.isQUEAlgebra_powerSeries_iff k Δ ε S

/-- The trivial QUE-algebra: the power series ring, with the unit map of the completed tensor
square as coproduct and the identity as counit and as antipode. -/
theorem isQUEAlgebra_powerSeries :
    IsQUEAlgebra k (Algebra.ofId k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧)) (AlgHom.id k⟦X⟧ k⟦X⟧)
      LinearMap.id :=
  isQUEAlgebra_ofId k

/-- The antipode cannot be replaced by the zero map. -/
theorem not_isQUEAlgebra_powerSeries_zero :
    ¬ IsQUEAlgebra k (Algebra.ofId k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧)) (AlgHom.id k⟦X⟧ k⟦X⟧)
      0 := fun h =>
  one_ne_zero (h.isAntipode.bijective.injective
    (show (0 : k⟦X⟧ →ₗ[k⟦X⟧] k⟦X⟧) 1 = (0 : k⟦X⟧ →ₗ[k⟦X⟧] k⟦X⟧) 0 from rfl))

end PowerSeries

/-! ### Properties -/

section Properties

variable {k : Type*} [Field k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- A QUE-algebra has no `h`-torsion. -/
theorem eq_zero_of_X_smul_eq_zero (h : IsQUEAlgebra k Δ ε S) {a : A}
    (ha : (X : k⟦X⟧) • a = 0) : a = 0 :=
  (h.isTopologicallyFree.isAdicComplete_and_torsionFree k).2 a ha

/-- The unit of a QUE-algebra is not a multiple of `h`: the classical limit is not zero. -/
theorem one_ne_X_smul (h : IsQUEAlgebra k Δ ε S) (b : A) : (1 : A) ≠ (X : k⟦X⟧) • b := by
  obtain ⟨𝔤, _, _, π, -, -, hker, -⟩ := h.exists_classicalLimit
  intro h1
  have h2 := congrArg (UniversalEnvelopingAlgebra.counit k 𝔤)
    ((map_one π).symm.trans ((hker 1).mpr ⟨b, h1⟩))
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

/-- A QUE-algebra is not the zero ring. -/
theorem nontrivial (h : IsQUEAlgebra k Δ ε S) : Nontrivial A :=
  ⟨⟨1, 0, fun h10 => one_ne_X_smul h 0 (h10.trans (smul_zero _).symm)⟩⟩

/-- The coproduct of a QUE-algebra is cocommutative modulo `h`: `Δ a - Δᵒᵖ a` is a multiple of
`h` for every `a`, not only for the elements over the Lie algebra. -/
theorem exists_comul_eq_comm_add_X_smul (h : IsQUEAlgebra k Δ ε S) (a : A) :
    ∃ c : completedTensor k A A,
      Δ a = completedTensorComm k A A (Δ a) + (X : k⟦X⟧) • c := by
  obtain ⟨𝔤, _, _, π, hlin, hsurj, hker, hprim⟩ := h.exists_classicalLimit
  exact Hadic.exists_comul_eq_comm_add_X_smul π hlin hsurj hker
    (fun x a ha => (hprim x a ha).1) a

/-- The antipode of a QUE-algebra is determined by its coproduct and its counit. -/
theorem antipode_unique {S' : A →ₗ[k⟦X⟧] A} (h : IsQUEAlgebra k Δ ε S)
    (h' : IsQUEAlgebra k Δ ε S') : S = S' :=
  AntipodeSanity.eq_of_isAntipode h.isAntipode h'.isAntipode

/-- The congruences for the counit and the antipode are consequences of the one for the
coproduct: a topologically free topological Hopf algebra is a QUE-algebra as soon as its
reduction modulo `h` is the enveloping algebra of a Lie algebra whose elements are primitive
for the reduced coproduct. -/
theorem isQUEAlgebra_of_comul (hS : IsAntipode k Δ ε S) (hfree : IsTopologicallyFree k A)
    (hlim : ∃ (𝔤 : Type u) (_ : LieRing 𝔤) (_ : LieAlgebra k 𝔤)
      (π : A →+* UniversalEnvelopingAlgebra k 𝔤),
      (∀ (c : k) (a : A), π ((C c : k⟦X⟧) • a) = c • π a) ∧ Function.Surjective π ∧
      (∀ a : A, π a = 0 ↔ ∃ b : A, a = (X : k⟦X⟧) • b) ∧
      ∀ (x : 𝔤) (a : A), π a = UniversalEnvelopingAlgebra.ι k x →
        ∃ c : completedTensor k A A, Δ a = tmul k a 1 + tmul k 1 a + (X : k⟦X⟧) • c) :
    IsQUEAlgebra k Δ ε S := by
  obtain ⟨𝔤, i1, i2, π, hlin, hsurj, hker, hprim⟩ := hlim
  refine ⟨hS, ⟨𝔤, i1, i2, π, hlin, hsurj, hker, fun x a ha =>
    hS.isPrimitiveModH_of_comul (fun b h1 => ?_) (hprim x a ha)⟩, hfree⟩
  have h2 := congrArg (UniversalEnvelopingAlgebra.counit k 𝔤)
    ((map_one π).symm.trans ((hker 1).mpr ⟨b, h1⟩))
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

end Properties

/-! ### A topological Hopf algebra that is not a QUE-algebra -/

section Quad

attribute [local instance] QuadFun.isAdicComplete

/-- The functions on the group `ℤ/2 × ℤ/2` with values in `k⟦X⟧`, `k` a field in which
`2 ≠ 0`, form a topological Hopf algebra that is topologically free, of rank `4`, and is not a
QUE-algebra: modulo `h` it has no primitive element but zero, so it is not an enveloping
algebra. -/
theorem not_isQUEAlgebra_quadFun (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    IsAntipode k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0) LinearMap.id ∧
      IsTopologicallyFree k (QuadFun k) ∧
      ¬ IsQUEAlgebra k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
        LinearMap.id :=
  ⟨QuadFun.isAntipode k, QuadFun.isTopologicallyFree k, QuadFun.not_isQUEAlgebra k h2⟩

end Quad

end Hadic.QUEAlgebraSanity
