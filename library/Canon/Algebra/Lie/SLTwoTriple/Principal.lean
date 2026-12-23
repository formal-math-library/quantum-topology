import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section

open LieAlgebra LieAlgebra.SpecialLinear TensorProduct

namespace LieAlgebra

variable {ι : Type*} (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Serre relations: for `i ≠ j`, `(ad e_i)^{1 - a_ij} e_j = 0` and
`(ad f_i)^{1 - a_ij} f_j = 0`, in the convention `⁅h_i, e_j⁆ = a_ij e_j` of
`Matrix.ToLieAlgebra`. The exponent is written `(-a_ij).toNat + 1` as there. It equals `1 - a_ij`
for a Cartan matrix (`a_ij ≤ 0`).
See more: Frenkel, Langlands correspondence for loop groups, §A.3.
Catalogue: rt-def-serre-relations. -/
def SatisfiesSerreRelations (A : Matrix ι ι ℤ) (e f : ι → L) : Prop :=
  ∀ i j, i ≠ j → (ad R L (e i) ^ ((-A i j).toNat + 1)) (e j) = 0 ∧
    (ad R L (f i) ^ ((-A i j).toNat + 1)) (f j) = 0

/-- The centraliser `𝔤(s) = {z | ⁅x, z⁆ = 0 for x ∈ s}` of a set `s ⊆ 𝔤`, a Lie subalgebra.
See more: ginzburg-perverse-loop-group, Remark, §1.7, p. 16.
Catalogue: rt-con-graded-abelian-lie-algebra. -/
def centralizer (s : Set L) : LieSubalgebra R L where
  carrier := {z | ∀ x ∈ s, ⁅x, z⁆ = 0}
  add_mem' hy hz x hx := by rw [lie_add, hy x hx, hz x hx, add_zero]
  zero_mem' x _ := lie_zero x
  smul_mem' c z hz x hx := by rw [lie_smul, hz x hx, smul_zero]
  lie_mem' {y z} hy hz x hx := by rw [leibniz_lie, hy x hx, hz x hx, zero_lie, lie_zero, add_zero]

/-- The graded Lie algebra `𝔞 = 𝔤(n)`: its degree-`k` part `𝔞_k` is the `k`-eigenspace of `ad h` on
the centraliser of `n`. Here `n` is the nilpotent and `h` the neutral element of an `sl₂`-triple.
Over a field of characteristic zero, so that distinct integer weights stay distinct.
See more: ginzburg-perverse-loop-group, Remark, §1.7, p. 16.
Catalogue: rt-con-graded-abelian-lie-algebra. -/
def gradedCentralizer (K : Type*) [Field K] [CharZero K] [LieAlgebra K L] (h n : L) (k : ℤ) :
    Submodule K L :=
  (centralizer K {n}).toSubmodule ⊓ (ad K L h).eigenspace (k : K)

namespace Basis

variable {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LieAlgebra K L]
  {H : LieSubalgebra K L} (b : Basis ι H)

/-- The Serre relations of Chevalley generators `b`, with Frenkel's Cartan matrix `a_ij = b.A j i`.
See more: frenkel-langlands-loop-groups, §A.3, prose.
Catalogue: rt-def-serre-relations. -/
def SerreRelations : Prop := SatisfiesSerreRelations K b.A.transpose b.e b.f

/-- `2ρ̌_J` for the simple roots `J`: the element `Σ_{k ∈ J} c_k h_k` of `𝔥` with
`⁅2ρ̌_J, e_j⁆ = 2 e_j` for `j ∈ J` (`c = A_J⁻¹ (2, …, 2)`). It is the neutral element of the
principal `sl₂` of the Levi with simple roots `J`.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 113.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.8.3, unnumbered, step (2), p. 107, prose.
Catalogue: rt-con-principal-sl2-subalgebra. -/
def twoRhoCheckOn (J : Finset ι) : L :=
  ∑ k : J, (Matrix.mulVec ((b.A.submatrix (↑) (↑) : Matrix J J ℤ).map (Int.cast : ℤ → K))⁻¹
    (fun _ => (2 : K)) k) • b.h k

/-- `2ρ̌ = p₀`, the sum of the positive coroots: `2ρ̌_J` for all simple roots.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 113.
See more: frenkel-lectures-langlands-cft, §8.3, unnumbered.
Catalogue: rt-con-principal-sl2-subalgebra. -/
abbrev twoRhoCheck : L := b.twoRhoCheckOn Finset.univ

/-- `p₋₁ = Σ_i f_i`, the principal nilpotent in `𝔫₋` of the Chevalley generators.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 113.
See more: frenkel-lectures-langlands-cft, §8.3, unnumbered.
Catalogue: rt-con-principal-sl2-subalgebra. -/
def principalNilpotent : L := ∑ i, b.f i

/-- `p₁ ∈ 𝔫 = ⟨e_i⟩` completes `{p₋₁, 2ρ̌, p₁}` to an `sl₂`-triple: `⁅2ρ̌, p₁⁆ = 2 p₁`,
`⁅2ρ̌, p₋₁⁆ = -2 p₋₁` and `⁅p₁, p₋₁⁆ = 2ρ̌`.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 113.
See more: frenkel-lectures-langlands-cft, §8.3, unnumbered.
Catalogue: rt-con-principal-sl2-subalgebra. -/
def IsPrincipalSl2Triple (p : L) : Prop :=
  p ∈ LieSubalgebra.lieSpan K L (Set.range b.e) ∧ ⁅b.twoRhoCheck, p⁆ = 2 • p ∧
    ⁅b.twoRhoCheck, b.principalNilpotent⁆ = -(2 • b.principalNilpotent) ∧
    ⁅p, b.principalNilpotent⁆ = b.twoRhoCheck

/-- The principal `sl₂` subalgebra, spanned by `p₋₁`, `2ρ̌` and the `p₁` of principal triples.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 113.
See more: frenkel-lectures-langlands-cft, §8.3, unnumbered.
Catalogue: rt-con-principal-sl2-subalgebra. -/
def principalSl2 : LieSubalgebra K L :=
  LieSubalgebra.lieSpan K L ({b.principalNilpotent, b.twoRhoCheck} ∪ {p | b.IsPrincipalSl2Triple p})

/-- The nilpotent `f = Σ_α f_α ∈ 𝔤*` of a pinning. Here `f_α ∈ (𝔤*)_{-α}` is the dual basis vector
of `e_α`, namely `κ(f_α', ·) / κ(e_α, f_α')` for the Killing form `κ` and any `0 ≠ f_α' ∈ 𝔤_{-α}`.
It depends on the `e_α` only.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.8, unnumbered, p. 105, prose.
Catalogue: rt-not-principal-nilpotent-element-determined-pinning. -/
def pinningNilpotent : Module.Dual K L :=
  ∑ i, (killingForm K L (b.e i) (b.f i))⁻¹ • killingForm K L (b.f i)

/-- `φ : sl₂ → 𝔤` is the pinned `sl₂` of the Levi with simple roots `J`: it sends the standard
nilpotent `e` to `Σ_{α ∈ J} e_α` and the standard `h` to `2ρ̌_J`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.8.3, unnumbered, step (2), p. 107, prose.
Catalogue: rt-def-pinned-sl2-associated-levi-l. -/
def IsPinnedSl2 (J : Finset ι) (φ : sl (Fin 2) K →ₗ⁅K⁆ L) : Prop :=
  φ (single 0 1 zero_ne_one 1) = ∑ i ∈ J, b.e i ∧ φ (singleSubSingle 0 1 1) = b.twoRhoCheckOn J

end Basis

variable (L)

/-- The DG Lie algebra `𝔤_Ω = 𝔤_Ω⁰ ⊕ 𝔤_Ω⁻¹ = 𝔤 ⊕ ε𝔤` as the Lie algebra `R[ε]/ε² ⊗ 𝔤`,
`deg ε = -1`. Its bracket is that of `𝔤` on `𝔤_Ω⁰`, the adjoint action on `𝔤_Ω⁻¹`, and `0` on
`𝔤_Ω⁻¹` (an abelian ideal).
See more: beilinson-drinfeld-hitchin, §7.13.26, unnumbered.
Catalogue: rt-con-dg-lie-algebra-g. -/
abbrev DGOmega : Type _ := DualNumber R ⊗[R] L

namespace DGOmega

/-- The graded components of `𝔤_Ω`: `𝔤_Ω⁰ = 1 ⊗ 𝔤`, `𝔤_Ω⁻¹ = ε ⊗ 𝔤`, the others zero.
See more: beilinson-drinfeld-hitchin, §7.13.26, unnumbered.
Catalogue: rt-con-dg-lie-algebra-g. -/
def component (n : ℤ) : Submodule R (DGOmega R L) :=
  if n = 0 then LinearMap.range ((Algebra.linearMap R (DualNumber R)).rTensor L)
  else if n = -1 then LinearMap.range ((TrivSqZeroExt.inrHom R R).rTensor L) else ⊥

/-- The differential `d : 𝔤_Ω⁻¹ → 𝔤_Ω⁰`, `ε ⊗ x ↦ 1 ⊗ x` (`id_𝔤`), zero on `𝔤_Ω⁰`: `d = ∂/∂ε`.
See more: beilinson-drinfeld-hitchin, §7.13.26, unnumbered.
Catalogue: rt-con-dg-lie-algebra-g. -/
def d : DGOmega R L →ₗ[R] DGOmega R L :=
  (Algebra.linearMap R (DualNumber R) ∘ₗ TrivSqZeroExt.sndHom R R).rTensor L

end DGOmega

end LieAlgebra
