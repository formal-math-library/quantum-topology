import Canon.Algebra.Vertex.Orbifold.TwistedSector
import Canon.RepresentationTheory.FiniteGroup.Character
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.NumberTheory.ModularForms.DedekindEta

noncomputable section

open Complex
open scoped Real UpperHalfPlane

namespace Orbifold

variable {G : Type*} [Group G]

/-- The relabelling `(g, h) ↦ (g^a h^c, g^b h^d)` of a commuting pair (a twist `ℤ² → G`) under
`M = !![a, b; c, d] ∈ SL(2, ℤ)`: precomposition of `(m, n) ↦ g^m h^n` with `M`, a right action.
Here `M` is the matrix acting on `τ` (Mathlib's Möbius action, as in the source's (2.62)
`τ → (aτ + b)/(cτ + d)`, p. 21).

The source prints a different formula on p. 73, with `S` and `T` also given there. The printed
`M` is the matrix on the cycles; this declaration's `M` is the matrix on `τ`, and its formula is
the printed one at the transposed matrix. That the matrix of `S`, and of `T`, on the cycles is
the transpose of its matrix on `τ` is read off (5.50), (5.51) against (2.63); the source does not
say how the `M` of (5.48) acts on `τ`. Taking the matrix on `τ` as the argument is a convention
of this library; no sentence of the sources quoted settles it.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.48)-(5.49).
Catalogue: qt-con-modular-transformation-of-the-twisted-blocks-z-g-h. -/
def modularRelabel (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p : G × G) : G × G :=
  (p.1 ^ M 0 0 * p.2 ^ M 1 0, p.1 ^ M 0 1 * p.2 ^ M 1 1)

/-- The blocks `B` transform under `M` with `τ`-independent factors `ε`: `B_{g,h}(M τ) =
ε(g, h) B_{M(g,h)}(τ)` for commuting `g, h` (5.49); `ε = 1` is (5.48) for the non-chiral `Z(g, h)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.48)-(5.49).
Catalogue: qt-con-modular-transformation-of-the-twisted-blocks-z-g-h. -/
def TransformsUnder (B : G → G → ℍ → ℂ) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (ε : G → G → ℂ) : Prop :=
  ∀ g h, Commute g h → ∀ τ : ℍ,
    B g h (M • τ) = ε g h * B (modularRelabel M (g, h)).1 (modularRelabel M (g, h)).2 τ

/-- `σ` is the `S`-phase of the blocks. The source gives the `S`-transformation of the boxes as
an arrow (p. 73) (each box is drawn with one label at its left and one below it; `{}_x□_y`
stands for the box with `x` at the left and `y` below). In this module's order
`B g h = {}_h□_g` the printed right-hand box `{}_{g⁻¹}□_h` is `B h g⁻¹`, so the law asked is
`B_{g,h}(-1/τ) = σ(g|h) B_{h,g⁻¹}(τ)` for commuting `g, h`.

The source prints the arrow only, with further comment on p. 74. That the arrow is read as this
identity of functions of `τ`, with `-1/τ` (Mathlib's `ModularGroup.S • τ`) in the left-hand
block, is a convention of this library; no sentence of the sources quoted settles it. The phases
are units of `ℂ`, wider than the source's phases (p. 75).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.52), p. 73.
Catalogue: qt-def-modular-s-transformation-phase-g-h-of-a-twisted-chiral-block. -/
def IsSPhase (B : G → G → ℍ → ℂ) (σ : G → G → ℂˣ) : Prop :=
  ∀ g h, Commute g h → ∀ τ : ℍ, B g h (ModularGroup.S • τ) = σ g h * B h g⁻¹ τ

/-- `t` is the `T`-phase `τ(g|h)` at central charge `c`:
`T : {}_h□_g ↦ e^{-2πic/24} τ(g|h) {}_{hg}□_g`, that is
`B_{g,h}(τ + 1) = e^{-2πic/24} τ(g|h) B_{g,hg}(τ)` for commuting `g, h`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.63)-(5.64).
Catalogue: qt-def-modular-t-transformation-phase-g-of-a-twisted-sector. -/
def IsTPhase (B : G → G → ℍ → ℂ) (c : ℂ) (t : G → G → ℂˣ) : Prop :=
  ∀ g h, Commute g h → ∀ τ : ℍ,
    B g h (ModularGroup.T • τ) = cexp (-2 * π * I * c / 24) * t g h * B g (h * g) τ

/-- `c` is the charge-conjugation phase: `C : {}_h□_g ↦ c_g(h) {}_{h⁻¹}□_{g⁻¹}` with `c_g` a
one-dimensional representation of `N_g`; `C` fixes `τ`, so `B_{g,h} = c_g(h) B_{g⁻¹,h⁻¹}`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.58).
Catalogue: qt-def-charge-conjugation-action-on-twisted-chiral-blocks. -/
def IsChargeConjugationPhase (B : G → G → ℍ → ℂ)
    (c : ∀ g : G, Subgroup.centralizer ({g} : Set G) →* ℂˣ) : Prop :=
  ∀ g (h : Subgroup.centralizer ({g} : Set G)) (τ : ℍ), B g h τ = c g h * B g⁻¹ (h : G)⁻¹ τ

variable {X M : Type*} [CommGroup M]

/-- The coboundary `δ₁` in the first argument: `δ₁σ(h₁, h₂|x) = σ(h₁|x) σ(h₂|x) σ(h₁h₂|x)⁻¹`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.54)-(5.56).
Catalogue: qt-def-coboundary-operators-1-2-on-and-the-cocycle-condition-1-2-1. -/
def coboundary₁ (f : G → X → M) (h : G × G) (x : X) : M :=
  f h.1 x * f h.2 x / f (h.1 * h.2) x

/-- The coboundary `δ₂` in the second argument: `δ₂σ(x|g₁, g₂) = σ(x|g₁) σ(x|g₂) σ(x|g₁g₂)⁻¹`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.54)-(5.56).
Catalogue: qt-def-coboundary-operators-1-2-on-and-the-cocycle-condition-1-2-1. -/
def coboundary₂ (f : X → G → M) (x : X) (g : G × G) : M :=
  f x g.1 * f x g.2 / f x (g.1 * g.2)

/-- The cocycle condition `δ₁δ₂σ = 1` on its domain `h₁, h₂ ∈ N_{g₁} ∩ N_{g₂}`. The source does
not impose `δ₁σ = 1`: its examples (5.104), (5.108) violate it.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.54)-(5.56).
Catalogue: qt-def-coboundary-operators-1-2-on-and-the-cocycle-condition-1-2-1. -/
def IsModularCocycle (σ : G → G → M) : Prop :=
  ∀ h₁ h₂ g₁ g₂ : G, Commute h₁ g₁ → Commute h₁ g₂ → Commute h₂ g₁ → Commute h₂ g₂ →
    coboundary₁ (coboundary₂ σ) (h₁, h₂) (g₁, g₂) = 1

open Classical in
/-- The orbifold `S`-matrix in the basis of one-loop characters. The source gives it on p. 75
as a sum over the classes; the body is that sum, term by term: `A`, `B` are the classes `C_A`,
`C_B`; `ρ₁ g` is the label `α` read at `g ∈ C_A` and `ρ₂ h` the label `β` read at `h ∈ C_B`;
the printed `ρ^g_α(x)` is read as the character of the label's representation of `N_g` at `x`
(the reading under which (5.43), p. 72,
`P^g_α = (1/|N_g|) Σ_{h ∈ N_g} ρ^g_α(1) ρ^g_α(h⁻¹) h`, is the projection on the label `α`); `σ`
is taken at `(g, h)`.

Wider than the source, in ways the source does not print: `k` is any field and the labels are
representations on any modules, where the source's labels are the irreducible representations
`R^g_α` of the stabilizer `N_g` ((5.42), p. 72) and its numbers are complex (where `|G|`
vanishes in `k` the factor `(|G|)⁻¹` is `0` by the convention of division by zero, and for a
label that is not finite-dimensional the character is Mathlib's trace: such values carry no
meaning); `ρ₁`, `ρ₂` are arbitrary families, not asked to be one irreducible label carried along
the class; `σ` is any function to the units of `k`, where the source's `σ` is the phase defined
by (5.52).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.62), p. 75.
Catalogue: qt-con-modular-s-matrix-of-the-orbifold-model-in-the-one-loop-chara. -/
def orbifoldSMatrix {k R₁ R₂ : Type*} [Field k] [Fintype G] [AddCommGroup R₁] [Module k R₁]
    [AddCommGroup R₂] [Module k R₂] (σ : G → G → kˣ) (A B : ConjClasses G)
    (ρ₁ : ∀ g : G, Representation k (Subgroup.centralizer ({g} : Set G)) R₁)
    (ρ₂ : ∀ h : G, Representation k (Subgroup.centralizer ({h} : Set G)) R₂) : k :=
  (Fintype.card G : k)⁻¹ * ∑ g : G, ∑ h : G,
    if hgh : ConjClasses.mk g = A ∧ ConjClasses.mk h = B ∧ Commute g h then
      (ρ₁ g).character (⟨h, Subgroup.mem_centralizer_singleton_iff.2 hgh.2.2.eq.symm⟩ :
          Subgroup.centralizer ({g} : Set G))⁻¹ *
        (ρ₂ h).character (⟨g, Subgroup.mem_centralizer_singleton_iff.2 hgh.2.2.eq⟩ :
          Subgroup.centralizer ({h} : Set G))⁻¹ * σ g h
    else 0

/-- The redefined action `R'_g(h) = σ(g|h)⁻¹ R_g(h)` of `N_g` on a twisted sector: a projective
representation whose 2-cocycle `(δ₂σ)(g|h₁, h₂)⁻¹` is a coboundary (the sign is fixed by (5.107)).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.81).
Catalogue: qt-con-redefinition-of-the-stabilizer-representation-to-trivialize. -/
def redefinedRep {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (σ : G → G → kˣ) (g : G)
    (ρ : Representation k (Subgroup.centralizer ({g} : Set G)) V)
    (h : Subgroup.centralizer ({g} : Set G)) : Module.End k V :=
  (((σ g h)⁻¹ : kˣ) : k) • ρ h

/-- Twist fields `φ_g` of the non-local model of an orbifold by `G`. The operators of the model form
an algebra `A`, the direct sum of the spaces `sector g` of operators that create `g`-twisted states.
The untwisted operators `sector 1` are the chiral algebra: a product with one of them keeps the
twist. The operator `φ_g` is `g`-twisted and not zero.

Every `h ∈ G` acts on all of `A` by an algebra map that carries `g`-twisted operators to
`hgh⁻¹`-twisted ones. To act with `h₂` and then with `h₁` is to act with `h₁h₂`, up to a phase
`c_g(h₁, h₂)` on the `g`-twisted operators. So every `h` acts by an automorphism of `A`. On the
chiral algebra the phase is `1`, because algebra maps fix the identity: there `G` acts by true
symmetries, and only the action on the twisted operators is projective.

The source gives the phases for `h₁`, `h₂` in the centralizer `N_g`; here the law is asked of all
pairs, and the phases are units of any field. Operators are multiplied as in an associative algebra,
without their positions. What the source asks of the products of twist fields is not part of this
structure: it is `IsChiralTriple`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
structure NonlocalTwistFields (k G A : Type*) [Field k] [Group G] [Ring A] [Algebra k A] where
  /-- The operators that create `g`-twisted states. -/
  sector : G → Submodule k A
  iSupIndep_sector : iSupIndep sector
  iSup_sector : ⨆ g, sector g = ⊤
  /-- The identity is untwisted. -/
  one_mem : 1 ∈ sector 1
  /-- Products with an untwisted operator, on either side, keep the twist. -/
  mul_mem : ∀ g, ∀ x ∈ sector 1, ∀ y ∈ sector g, x * y ∈ sector g ∧ y * x ∈ sector g
  /-- The operator `φ_g` creating the `g`-twisted sector. -/
  φ : G → A
  φ_mem : ∀ g, φ g ∈ sector g
  φ_ne_zero : ∀ g, φ g ≠ 0
  /-- The action of `h ∈ G` on operators. -/
  act : G → A →ₐ[k] A
  act_mem : ∀ g h, ∀ x ∈ sector g, act h x ∈ sector (h * g * h⁻¹)
  /-- The phase `c_g(h₁, h₂)` of the projective action on the `g`-twisted operators. -/
  phase : G → G → G → kˣ
  act_act : ∀ g h₁ h₂, ∀ x ∈ sector g,
    act h₁ (act h₂ x) = (phase g h₁ h₂ : k) • act (h₁ * h₂) x
  /-- The identity of `G` acts trivially. -/
  act_one : act 1 = AlgHom.id k A

/-- The requirement inducing (5.82): each `φ_{g₁} φ_{g₂} φ_{(g₁g₂)⁻¹}` lies in the chiral algebra,
so `N_{g₁} ∩ N_{g₂}` acts on it by a true representation.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def NonlocalTwistFields.IsChiralTriple {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (T : NonlocalTwistFields k G A) : Prop :=
  ∀ g₁ g₂ h₁ h₂ : G, Commute g₁ h₁ → Commute g₁ h₂ → Commute g₂ h₁ → Commute g₂ h₂ →
    T.act h₁ (T.act h₂ (T.φ g₁ * T.φ g₂ * T.φ (g₁ * g₂)⁻¹)) =
      T.act (h₁ * h₂) (T.φ g₁ * T.φ g₂ * T.φ (g₁ * g₂)⁻¹)

/-- The discrete-torsion phase `ε(g, ·)` as a one-dimensional representation of `N_g`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.3.5, eq. (5.92).
Catalogue: qt-con-permutation-of-one-loop-characters-induced-by-discrete-torsi. -/
def DiscreteTorsion.toChar {k : Type*} [Field k] (ε : DiscreteTorsion G k) (g : G) :
    Subgroup.centralizer ({g} : Set G) →* kˣ where
  toFun h := ε.t g h
  map_one' := by
    change ε.t g 1 = 1
    exact mul_left_cancel (a := ε.t g 1) (by
      rw [mul_one, ← ε.map_mul g 1 1 (.one_right g) (.one_right g), mul_one])
  map_mul' a b := ε.map_mul g a b (Subgroup.mem_centralizer_singleton_iff.1 a.2).symm
    (Subgroup.mem_centralizer_singleton_iff.1 b.2).symm

/-- The permutation `Π : R^g(h) ↦ ε(g, h) R^g(h)` of the labels of the one-loop characters.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.3.5, eq. (5.92).
Catalogue: qt-con-permutation-of-one-loop-characters-induced-by-discrete-torsi. -/
def DiscreteTorsion.permLabel {k R : Type*} [Field k] [AddCommGroup R] [Module k R]
    (ε : DiscreteTorsion G k) (g : G) (ρ : Representation k (Subgroup.centralizer {g}) R) :
    Representation k (Subgroup.centralizer {g}) R :=
  Representation.twistByChar (ε.toChar g) ρ

/-- The gauge-fixed phase `σ(a|b) = e^{2πi k a b / N²}` of a `ℤ_N` orbifold, `a, b ∈ {0, …, N-1}`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4, p. 84, eq. (5.108).
Catalogue: qt-con-gauge-fixed-form-of-the-cocycle-for-a-cyclic-orbifold-group. -/
def cyclicCocycle (N : ℕ) [NeZero N] (k : ℤ) (a b : Multiplicative (ZMod N)) : ℂˣ :=
  Units.mk0 (cexp (2 * π * I * k * ((Multiplicative.toAdd a).val * (Multiplicative.toAdd b).val : ℕ)
    / (N : ℂ) ^ 2)) (Complex.exp_ne_zero _)

/-- The shift-orbifold characters `χ_μ(τ) = η(τ)^{-d} Σ_{p ∈ Λ'*} q^{(p + μ)²/2}` (5.106), `μ` a
representative in `Λ'` of `Λ'/Λ'*`: the characters of the toroidal model on `Λ'*`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4, p. 84, eqs. (5.105)-(5.107).
Catalogue: qt-def-characters-of-the-shift-orbifold-model-and-its-identificatio. -/
def shiftCharacter {d : ℕ} (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (μ : EuclideanSpace ℝ (Fin d)) (τ : ℍ) : ℂ :=
  ModularForm.eta τ ^ (-(d : ℤ)) *
    ∑' p : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin d))) Λ',
      cexp (π * I * ((‖(p : EuclideanSpace ℝ (Fin d)) + μ‖ ^ 2 : ℝ) : ℂ) * τ)

end Orbifold

namespace EvenSelfDualLattice
variable {d : ℕ} (Λ : EvenSelfDualLattice d)

/-- The `α`-twisted sector `H_α` of the shift orbifold (`α ∈ Λ'` a representative): Fock states on
the momenta `|p + α⟩`, `p ∈ Λ`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4, p. 83, eq. (5.100).
Catalogue: qt-def-twisted-hilbert-space-and-chiral-blocks-d-of-the-shift-orbif. -/
abbrev TwistedStateSpace (α : EuclideanSpace ℝ (Fin d)) : Type :=
  {x : EuclideanSpace ℝ (Fin d) // x - α ∈ Λ.carrier} →₀ MvPolynomial (Fin d × ℕ) ℂ

/-- The linear action of the representative `β ∈ Λ'` on `H_α`, `|p + α⟩ ↦ e^{2πi p·β} |p + α⟩`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4, p. 83, eq. (5.100).
Catalogue: qt-def-twisted-hilbert-space-and-chiral-blocks-d-of-the-shift-orbif. -/
def shiftAction (α β : EuclideanSpace ℝ (Fin d)) : Module.End ℂ (Λ.TwistedStateSpace α) :=
  Finsupp.lsum ℂ fun x => cexp (2 * π * I * (inner ℝ (x.1 - α) β : ℝ)) • Finsupp.lsingle x

/-- The chiral block `ₐᵝD(τ) = η(τ)^{-d} Σ_{p ∈ Λ} e^{2πi((p + α)² τ / 2 + p·β)}` at the
representatives `α, β ∈ Λ'`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4, p. 83, eq. (5.100).
Catalogue: qt-def-twisted-hilbert-space-and-chiral-blocks-d-of-the-shift-orbif. -/
def shiftBlock (α β : EuclideanSpace ℝ (Fin d)) (τ : ℍ) : ℂ :=
  ModularForm.eta τ ^ (-(d : ℤ)) * ∑' p : Λ.carrier,
    cexp (2 * π * I * (((‖(p : EuclideanSpace ℝ (Fin d)) + α‖ ^ 2 / 2 : ℝ) : ℂ) * τ +
      (inner ℝ (p : EuclideanSpace ℝ (Fin d)) β : ℝ)))

end EvenSelfDualLattice
