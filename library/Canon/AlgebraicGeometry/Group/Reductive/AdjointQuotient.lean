import Canon.AlgebraicGeometry.Group.Reductive.WeylGroup
import Canon.AlgebraicGeometry.Group.Reductive.PrincipalSL2
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace LieSubalgebra

variable (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The centralizer `𝔤^x = {y ∈ 𝔤 | ⁅x, y⁆ = 0}` of `x` (Ngô's `I_x` on Lie algebras), a Lie
subalgebra; for `x = 0` it is all of `𝔤`.
See more: ngo-lemme-fondamental, §1.2, unnumbered.
Catalogue: nt-def-centralizer-in-a-lie-algebra. -/
def centralizer (x : L) : LieSubalgebra R L where
  carrier := {y | ⁅x, y⁆ = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, lie_add] at ha hb ⊢; rw [ha, hb, add_zero]
  zero_mem' := lie_zero x
  smul_mem' c y hy := by simp only [Set.mem_ofPred_eq, lie_smul] at hy ⊢; rw [hy, smul_zero]
  lie_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [leibniz_lie, ha, hb, zero_lie, lie_zero, add_zero]

end LieSubalgebra

namespace LieAlgebra

variable (K : Type*) {L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- `x ∈ 𝔤^reg`: the centralizer `𝔤^x` has the least dimension among the centralizers of elements
of the finite-dimensional `𝔤`. For reductive `𝔤` this least dimension is the rank `r`.
See more: ngo-lemme-fondamental, §1.2, unnumbered.
See more: decataldo-migliorini-decomposition, §4.2.2, prose.
See more: frenkel-langlands-loop-groups, §3.4.3, p. 86, prose, unnumbered.
Catalogue: nt-def-regular-element-of-a-lie-algebra. -/
def IsCentralizerRegular [FiniteDimensional K L] (x : L) : Prop :=
  ∀ y : L, Module.finrank K (LieSubalgebra.centralizer K x) ≤
    Module.finrank K (LieSubalgebra.centralizer K y)

end LieAlgebra

namespace Representation

variable {k : Type*} [CommRing k] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- The invariant polynomial functions `k[V]^G = (Sym V^∨)^G`, `g` acting by `ρ.dual g`: the
coordinate ring of the adjoint quotient `c = V // G` (of `A_G = 𝔱/W` for `W` acting on `𝔱`).
These are the invariants of the abstract group `G(k)`; they equal those of the group scheme, and
`c = 𝔤 // G`, only when `G(k)` is Zariski-dense (`k` infinite, `G` connected). Over `𝔽_q` they
are the invariants of a finite group.
See more: clay-harmonic-analysis-trace-formula, §14.2, formulas (14.2.1)–(14.2.2).
See more: ngo-lemme-fondamental, §1.1, unnumbered.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
def invariantPolynomials : Subalgebra k (SymmetricAlgebra k (Module.Dual k V)) where
  carrier := {f | ∀ g : G, SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ ρ.dual g) f = f}
  mul_mem' {a b} ha hb g := by rw [map_mul, ha g, hb g]
  add_mem' {a b} ha hb g := by rw [map_add, ha g, hb g]
  algebraMap_mem' c g := AlgHom.commutes _ c

/-- The Chevalley morphism `χ : V → c = Spec k[V]^G`, dual to `k[V]^G ⊆ k[V]`; for `W` acting on
`𝔱` it is `π : 𝔱 → 𝔱/W = A_G`. It is the map to `𝔤 // G` only when `G(k)` is Zariski-dense
(`k` infinite, `G` connected); over `𝔽_q` its target is the quotient by the finite `G(𝔽_q)`.
See more: clay-harmonic-analysis-trace-formula, §14.2, formulas (14.2.1)–(14.2.2).
See more: ngo-lemme-fondamental, §1.1, unnumbered.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
def chevalleyMorphism :
    Spec (.of (SymmetricAlgebra k (Module.Dual k V))) ⟶ Spec (.of (invariantPolynomials ρ)) :=
  Spec.map (CommRingCat.ofHom (invariantPolynomials ρ).val.toRingHom)

/-- `χ` on `k`-points: `χ(x) : k[V]^G → k`, `f ↦ f(x)`. For `GL_n` it sends an invariant to its
value at the matrix `x` (so the coefficients of the characteristic polynomial to those of `x`).
See more: clay-harmonic-analysis-trace-formula, §14.2, formulas (14.2.1)–(14.2.2).
See more: ngo-lemme-fondamental, §1.1, unnumbered.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
def chevalleyPoint (x : V) : invariantPolynomials ρ →ₐ[k] k :=
  (SymmetricAlgebra.lift (Module.Dual.eval k V x)).comp (invariantPolynomials ρ).val

/-- The regular semisimple locus `c^rs ⊆ c = 𝔱/W`: the image under `π` of `𝔱^rs = {∏_α α ≠ 0}`,
for `ρ` the Weyl group on `𝔱` and `α` the roots as linear forms on `𝔱`.
See more: ngo-lemme-fondamental, §1.1, unnumbered.
Catalogue: nt-con-weyl-quotient-map-and-regular-semisimple-locus. -/
def weylQuotientRegularSemisimpleLocus {ι : Type*} [Fintype ι] (α : ι → Module.Dual k V) :
    Set (PrimeSpectrum (invariantPolynomials ρ)) :=
  PrimeSpectrum.comap (invariantPolynomials ρ).val.toRingHom ''
    (PrimeSpectrum.basicOpen (∏ i, SymmetricAlgebra.ι k _ (α i)) : Set _)

/-- The nilpotent cone `N = χ⁻¹(χ(0))`, on `k`-points: the `x` at which every invariant polynomial
takes its value at `0`. For `SL₂(ℝ)` on `𝔰𝔩₂(ℝ)` it is the quadric cone of nilpotent matrices.
It is the cone of nilpotent elements only when `G(k)` is Zariski-dense (`k` infinite, `G`
connected): over `𝔽_q` the invariants of the finite `G(𝔽_q)` separate orbits and `N = {0}`.
See more: clay-harmonic-analysis-trace-formula, §2.3.1, prose.
Catalogue: nt-con-nilpotent-cone. -/
def nilpotentCone : Set V :=
  {x | chevalleyPoint ρ x = chevalleyPoint ρ 0}

/-- The invariant polynomials homogeneous of degree `d`, `k[c]_d = k[V]^G ∩ Sym^d V^∨`: the grading
of `k[c]` by degree, i.e. the weighted `𝔾_m`-action on `c` induced by the homotheties of `V`
(`t` acts on `k[c]_d` by `t^d`). For `W = {±1}` on `𝔱 = k` (type `A₁`) it is `0` in odd degree and
`k · α^d` in even degree `d`.
See more: ngo-lemme-fondamental, §1.2, unnumbered.
Catalogue: nt-def-exponents-of-a-root-system. -/
def homogeneousInvariantPolynomials (d : ℕ) : Submodule k (SymmetricAlgebra k (Module.Dual k V)) :=
  (invariantPolynomials ρ).toSubmodule ⊓ LinearMap.range (SymmetricAlgebra.ι k _) ^ d

/-- The multiplicity of `m` among the exponents `e_i - 1`: `𝔾_m` acts on coordinates of `c` with
weights `e_i`, the degrees of basic invariants. It is the dimension of the degree-`(m+1)` part of
`I₊/I₊²`, `I₊` the invariant polynomials without constant term: `k[c]_{m+1}` modulo the products
`k[c]_i · k[c]_{m+1-i}`, `0 < i < m + 1`. For `GL_n` the exponents are `0, 1, …, n - 1`, for
`SL_n` (root system `A_{n-1}`) `1, …, n - 1`. The value is meaningful for finite-dimensional `V`
over a field; otherwise it is `0` by the convention of `Module.finrank` (an infinite-dimensional
graded piece, or a non-free quotient over a ring that is not a field).
See more: ngo-lemme-fondamental, §1.2, unnumbered.
Catalogue: nt-def-exponents-of-a-root-system. -/
def exponentMultiplicity (m : ℕ) : ℕ :=
  Module.finrank k (homogeneousInvariantPolynomials ρ (m + 1) ⧸
    (⨆ i ∈ Finset.Ioo 0 (m + 1), homogeneousInvariantPolynomials ρ i *
      homogeneousInvariantPolynomials ρ (m + 1 - i)).comap
        (homogeneousInvariantPolynomials ρ (m + 1)).subtype)

end Representation

namespace Representation

variable {k : Type*} [Field k] {G : Type*} [Group G] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra k 𝔤]
  (ρ : Representation k G 𝔤)

/-- A Kostant section `κ : c → 𝔤` for the principal triple `(h, x₊, x₋)` of a pinning, on
coordinate rings: `κ^*` is a section of `χ^* : k[c] ⊆ k[𝔤]` and `κ` lands in the slice
`x₋ + 𝔤^{x₊}`. The element `x₊` is the sum of the simple root vectors, a principal nilpotent, so the
slice has the dimension of `c`. `ρ` is meant to be `Ad`; `c` is `𝔤 // G` only when `G(k)` is
Zariski-dense (`k` infinite, `G` connected), see `invariantPolynomials`.
See more: ngo-lemme-fondamental, equation (1.2.2).
See more: ben-zvi-sakellaridis-venkatesh-relative, §6.7.4, unnumbered.
See more: donagi-pantev-langlands-hitchin, §4.1, unnumbered.
Catalogue: nt-con-kostant-section. -/
structure KostantSection {𝔱 : LieSubalgebra k 𝔤} {Δ : Type*} [Fintype Δ] {x : Δ → 𝔤} {h e f : 𝔤}
    (_ : IsPrincipalSl2Triple 𝔱 x h e f) where
  /-- `κ^* : k[𝔤] → k[c]`. -/
  toAlgHom : SymmetricAlgebra k (Module.Dual k 𝔤) →ₐ[k] invariantPolynomials ρ
  /-- `χ ∘ κ = id`. -/
  comp_val : toAlgHom.comp (invariantPolynomials ρ).val = AlgHom.id k _
  /-- `κ` lands in `x₋ + 𝔤^{x₊}`: each `φ` vanishing on `𝔤^{x₊}` is `φ(x₋)` on the image. -/
  mem_slice : ∀ φ ∈ (LieSubalgebra.centralizer k e).toSubmodule.dualAnnihilator,
    toAlgHom (SymmetricAlgebra.ι k _ φ) = algebraMap k _ (φ f)

end Representation

namespace AlgebraicGeometry.Scheme

open scoped CategoryTheory.MonObj

variable {S : Scheme.{u}} (O ρ : Over S) [GrpObj O] [RightActObj O ρ]

/-- For an `Out(G)`-torsor `ρ = ρ_G` over `X = S` and `Out(G)`-equivariant `χ : 𝔤 → c`, `κ : c → 𝔤`,
`π : 𝔱 → c`: the twists `ḡ, c̄ = ρ ∧^{Out} c, 𝔱̄` and the twisted `χ̄, ε̄ = κ̄, π̄`, with
`χ̄[s, x] = [s, χ x]`, `κ̄[s, a] = [s, κ a]`, `π̄[s, y] = [s, π y]`.
See more: ngo-lemme-fondamental, §1.3.3.
Catalogue: nt-con-characteristic-polynomial-space-chevalley-map-and-kostant-se. -/
structure TwistedChevalley [IsTorsor O ρ] {𝔤 c 𝔱 : Over S} [ModObj O 𝔤] [ModObj O c] [ModObj O 𝔱]
    (χ : 𝔤 ⟶ c) (κ : c ⟶ 𝔤) (π : 𝔱 ⟶ c) where
  /-- `ḡ = ρ ∧^{Out} 𝔤`. -/
  lie : ContractedProduct O ρ 𝔤
  /-- `c̄ = ρ ∧^{Out} c`, the twisted space of characteristic polynomials. -/
  char : ContractedProduct O ρ c
  /-- `𝔱̄ = ρ ∧^{Out} 𝔱`. -/
  cartan : ContractedProduct O ρ 𝔱
  /-- The twisted Chevalley morphism `χ̄ : ḡ → c̄`. -/
  chevalley : lie.obj ⟶ char.obj
  /-- The twisted Kostant section `ε̄ : c̄ → ḡ`. -/
  kostant : char.obj ⟶ lie.obj
  /-- The twisted `π̄ : 𝔱̄ → c̄`. -/
  weylQuotient : cartan.obj ⟶ char.obj
  /-- `χ̄[s, y] = [s, χ y]` on generators `[s, y]` of `ḡ`. -/
  mk_chevalley : ∀ {U : Over S} (s : U ⟶ ρ) (y : U ⟶ 𝔤),
    (show U ⟶ lie.obj from (lie.π.app (op U)).hom (Quot.mk _ (s, y))) ≫ chevalley =
      (char.π.app (op U)).hom (Quot.mk _ (s, y ≫ χ))
  /-- `κ̄[s, a] = [s, κ a]` on generators `[s, a]` of `c̄`. -/
  mk_kostant : ∀ {U : Over S} (s : U ⟶ ρ) (a : U ⟶ c),
    (show U ⟶ char.obj from (char.π.app (op U)).hom (Quot.mk _ (s, a))) ≫ kostant =
      (lie.π.app (op U)).hom (Quot.mk _ (s, a ≫ κ))
  /-- `π̄[s, t] = [s, π t]` on generators `[s, t]` of `𝔱̄`. -/
  mk_weylQuotient : ∀ {U : Over S} (s : U ⟶ ρ) (t : U ⟶ 𝔱),
    (show U ⟶ cartan.obj from (cartan.π.app (op U)).hom (Quot.mk _ (s, t))) ≫ weylQuotient =
      (char.π.app (op U)).hom (Quot.mk _ (s, t ≫ π))

end AlgebraicGeometry.Scheme
