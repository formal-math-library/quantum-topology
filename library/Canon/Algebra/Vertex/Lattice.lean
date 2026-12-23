import Canon.Algebra.Vertex.Super
import Canon.Algebra.Vertex.FreeField.Basic
import Canon.Algebra.Vertex.OperatorAlgebra.Basic
import Canon.Algebra.Lie.Metrized.Basic
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm

open MvPolynomial Matrix

noncomputable section

/-- A Frenkel–Kac cocycle for a `ℤ`-valued form `B`: a bimultiplicative `ε : L × L → {±1}` with
`ε(α, α) = (-1)^{(α, α)/2}`; on an even lattice it forces `ε(α, β) ε(β, α) = (-1)^{(α, β)}`.
See more: none; see the module docstring.
Catalogue: qt-def-frenkel-kac-cocycle. -/
structure FrenkelKacCocycle {L : Type*} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L) where
  /-- The sign `ε(α, β)`. -/
  toFun : L → L → ℤˣ
  map_add_left : ∀ α β γ, toFun (α + β) γ = toFun α γ * toFun β γ
  map_add_right : ∀ α β γ, toFun α (β + γ) = toFun α β * toFun α γ
  map_self : ∀ α, toFun α α = (-1) ^ (B α α / 2)

/-- A Bose–Fermi cocycle for `B` (on `ℤ^n` with `B = toBilin' 1` in the source): a bimultiplicative
`ε : L × L → {±1}` with `ε(α, β) ε(β, α) = (-1)^{(α,α)(β,β) + (α,β)}`.
See more: none; see the module docstring.
Catalogue: qt-def-cocycle-on-the-lattice-z-n-for-the-bose-fermi-correspondence. -/
structure BoseFermiCocycle {L : Type*} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L) where
  /-- The sign `ε(α, β)`. -/
  toFun : L → L → ℤˣ
  map_add_left : ∀ α β γ, toFun (α + β) γ = toFun α γ * toFun β γ
  map_add_right : ∀ α β γ, toFun α (β + γ) = toFun α β * toFun α γ
  map_comm : ∀ α β, toFun α β * toFun β α = (-1) ^ (B α α * B β β + B α β)

namespace ChevalleyLieAlgebra

variable {L : Type*} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}

variable (B) in
/-- The roots `Δ = {α ∈ L | (α, α) = 2}` indexing the root vectors `x_α` of `g(L, ε)`.
See more: none; see the module docstring.
Catalogue: qt-con-chevalley-basis-cocycle-presentation-of-a-simply-laced-lie-a. -/
abbrev Root : Type _ := {α : L // B α α = 2}

/-- The relations of `g(L, ε)` on generators `h_α` (`α ∈ L`) and `x_α` (`α ∈ Δ`): `h` additive,
`[h_α, h_β] = 0`, `[h_α, x_β] = (α, β) x_β`, `[x_α, x_{-α}] = -h_α`,
`[x_α, x_β] = ε(α, β) x_{α+β}` if `α + β ∈ Δ`, and `0` if `α + β ∉ Δ ∪ {0}`.
See more: none; see the module docstring.
Catalogue: qt-con-chevalley-basis-cocycle-presentation-of-a-simply-laced-lie-a. -/
def relations (ε : FrenkelKacCocycle B) : Set (FreeLieAlgebra ℂ (L ⊕ Root B)) :=
  let h := fun α : L => FreeLieAlgebra.of ℂ (Sum.inl α : L ⊕ Root B)
  let x := fun α : Root B => FreeLieAlgebra.of ℂ (Sum.inr α : L ⊕ Root B)
  (Set.range fun p : L × L => h (p.1 + p.2) - h p.1 - h p.2) ∪
    (Set.range fun p : L × L => ⁅h p.1, h p.2⁆) ∪
    (Set.range fun p : L × Root B => ⁅h p.1, x p.2⁆ - (B p.1 p.2 : ℂ) • x p.2) ∪
    {r | ∃ a b : Root B, (a : L) + b = 0 ∧ r = ⁅x a, x b⁆ + h a} ∪
    {r | ∃ a b c : Root B, (a : L) + b = c ∧ r = ⁅x a, x b⁆ - ((ε.toFun a b : ℤ) : ℂ) • x c} ∪
    {r | ∃ a b : Root B, (a : L) + b ≠ 0 ∧ (∀ c : Root B, (a : L) + b ≠ c) ∧ r = ⁅x a, x b⁆}

end ChevalleyLieAlgebra

/-- The simply laced Lie algebra `g(L, ε)` in its Chevalley basis: the complex Lie algebra presented
by `ChevalleyLieAlgebra.relations ε`; for the root lattice of an ADE system it is `g_ℂ`.
See more: none; see the module docstring.
Catalogue: qt-con-chevalley-basis-cocycle-presentation-of-a-simply-laced-lie-a. -/
abbrev ChevalleyLieAlgebra {L : Type*} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
    (ε : FrenkelKacCocycle B) : Type _ :=
  FreeLieAlgebra ℂ (L ⊕ ChevalleyLieAlgebra.Root B) ⧸ LieSubmodule.lieSpan ℂ
    (FreeLieAlgebra ℂ (L ⊕ ChevalleyLieAlgebra.Root B)) (ChevalleyLieAlgebra.relations ε)

/-- The lattice vertex algebra's space `V_L = S(ĥ⁻) ⊗ ℂ[L]` for `L = ℤ^ι`: the component at `β` of
`v` is the Fock polynomial `p` of `p ⊗ e^β`, in the oscillators `X (i, n) = h_i(-n-1)`.
See more: none live (retired: drinfeld-icm-1986 §8.1, p. 833); see the module docstring.
Catalogue: qt-con-lattice-vertex-algebra. -/
abbrev LatticeVertexAlgebra (ι : Type*) : Type _ := (ι → ℤ) →₀ MvPolynomial (ι × ℕ) ℂ

namespace LatticeVertexAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vacuum `𝟙 = 1 ⊗ e^0` of `V_L`.
See more: none live (retired: drinfeld-icm-1986 §8.1, p. 833); see the module docstring.
Catalogue: qt-con-lattice-vertex-algebra. -/
def vacuum : LatticeVertexAlgebra ι := Finsupp.single 0 1

/-- The Heisenberg mode `α(n)`: multiplication by `α(n) = ∑ α_i h_i(n)` for `n < 0`, `(α, β)` on
`p ⊗ e^β` for `n = 0`, and `n ∑_j (α, e_j) ∂/∂h_j(-n)` for `n > 0`.
See more: none; see the module docstring.
Catalogue: qt-not-current-generating-field-of-a-heisenberg-algebra. -/
def heisenbergMode (G : Matrix ι ι ℤ) (α : ι → ℤ) (n : ℤ) : Module.End ℂ (LatticeVertexAlgebra ι) :=
  if n < 0 then
    Finsupp.mapRange.linearMap (LinearMap.mulLeft ℂ (∑ i, (α i : ℂ) • X (i, (-n).toNat - 1)))
  else if n = 0 then Finsupp.lsum ℂ fun β => ((α ⬝ᵥ G *ᵥ β : ℤ) : ℂ) • Finsupp.lsingle β
  else Finsupp.mapRange.linearMap ((n : ℂ) • (mkDerivation ℂ fun v : ι × ℕ =>
    if ((v.2 + 1 : ℕ) : ℤ) = n then C (((α ᵥ* G) v.1 : ℤ) : ℂ) else 0).toLinearMap)

/-- The Heisenberg field `α(z) = ∂q_α(z) = ∑_n α(n) z^{-n-1}`, a field: `α(n) v = 0` for `n ≫ 0`.
See more: none; see the module docstring.
Catalogue: qt-not-current-generating-field-of-a-heisenberg-algebra. -/
def heisenbergField (G : Matrix ι ι ℤ) (α : ι → ℤ) : VertexOperator ℂ (LatticeVertexAlgebra ι) :=
  VertexOperator.of_coeff (fun k => heisenbergMode G α (-k - 1)) fun x => by
    classical
    obtain ⟨N, hN⟩ := ((x.support.biUnion fun β => (x β).vars).image Prod.snd).bddAbove
    refine ⟨-(N : ℤ) - 2, fun k hk => ?_⟩
    by_contra hlt
    apply hk
    simp only [heisenbergMode, show ¬ (-k - 1 < 0) by omega, show -k - 1 ≠ 0 by omega, if_false]
    ext β : 1
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, LinearMap.smul_apply,
      Derivation.coeFn_coe, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hβ : β ∈ x.support
    · rw [derivation_eq_zero_of_forall_mem_vars, smul_zero]
      intro v hv
      rw [mkDerivation_X, if_neg]
      intro hv'
      have := hN (Finset.mem_image_of_mem Prod.snd (Finset.mem_biUnion.2 ⟨β, hβ, hv⟩))
      omega
    · rw [Finsupp.notMem_support_iff.mp hβ, map_zero, smul_zero]

/-- The translation `L_{-1}`: `h_i(-n-1) ↦ (n+1) h_i(-n-2)` on the Fock part, plus `β(-1)` on `e^β`.
See more: none live (retired: drinfeld-icm-1986 §8.1, p. 833); see the module docstring.
Catalogue: qt-con-the-lie-algebra-v-l-1-v-attached-to-a-lattice-vertex-algebra. -/
def translation : Module.End ℂ (LatticeVertexAlgebra ι) :=
  Finsupp.lsum ℂ fun β => Finsupp.lsingle β ∘ₗ
    ((mkDerivation ℂ fun v : ι × ℕ => ((v.2 + 1 : ℕ) : ℂ) • X (v.1, v.2 + 1)).toLinearMap +
      LinearMap.mulLeft ℂ (∑ i, (β i : ℂ) • X (i, 0)))

/-- The coefficients `S_k` of `exp ∑_{n≥0} x_n z^{n+1}/(n+1)`: `(k+1)S_{k+1} = ∑_{n≤k} x_n S_{k-n}`.
See more: none; see the module docstring.
Catalogue: qt-con-vertex-operator. -/
def schurCoeff (x : ℕ → MvPolynomial (ι × ℕ) ℂ) : ℕ → MvPolynomial (ι × ℕ) ℂ
  | 0 => 1
  | k + 1 => ((k + 1 : ℕ) : ℂ)⁻¹ • ∑ n : Fin (k + 1), x n * schurCoeff x (k - n)

/-- The coefficient `Y(X^a ⊗ e^β, z)(X^b ⊗ e^γ)` in `P((z))`, `P` the Fock ring: the normal-ordered
`:∏ (∂^{(n)} h_i(z))^{a(i,n)} X(β, z):`, computed as `a! ε(β,γ) z^{(β,γ)} E⁻(-β, z)` times the
`s^a`-coefficient of `∏ exp(s_v (h_v⁻(z) + h_v⁰(z)))` times `X^b` after the annihilation shift
`h_j(-l-1) ↦ h_j(-l-1) - (β, e_j) z^{-l-1} + ∑_v s_v (-1)^n C(l+n+1, n) (l+1) G_{ij} z^{-l-n-2}`.
See more: none; see the module docstring.
Catalogue: qt-con-borcherds-vertex-operator-state-field-correspondence. -/
def stateFieldCoeff (G : Matrix ι ι ℤ) (s : ℤˣ) (β : ι → ℤ) (a : ι × ℕ →₀ ℕ) (γ : ι → ℤ)
    (b : ι × ℕ →₀ ℕ) : HahnSeries ℤ (MvPolynomial (ι × ℕ) ℂ) :=
  let z : ℤ → ℂ → HahnSeries ℤ (MvPolynomial (ι × ℕ) ℂ) := fun k r => HahnSeries.single k (C r)
  let ser := fun f : ℕ → MvPolynomial (ι × ℕ) ℂ => HahnSeries.ofPowerSeries ℤ _ (PowerSeries.mk f)
  let hv := fun v : ι × ℕ => ser (fun t => ((t + v.2).choose v.2 : ℂ) • X (v.1, t + v.2)) +
    z (-(v.2 : ℤ) - 1) (((-1) ^ v.2 * (G *ᵥ γ) v.1 : ℤ) : ℂ)
  let shift := fun w : ι × ℕ =>
    C (HahnSeries.C (X w) - z (-(w.2 : ℤ) - 1) (((β ᵥ* G) w.1 : ℤ) : ℂ)) + ∑ v ∈ a.support, X v *
      C (z (-(w.2 : ℤ) - v.2 - 2) (((-1) ^ v.2 * (w.2 + v.2 + 1).choose v.2 * (w.2 + 1) *
        G v.1 w.1 : ℤ) : ℂ))
  z (β ⬝ᵥ G *ᵥ γ) ((a.prod fun _ m => (m.factorial : ℂ)) * ((s : ℤ) : ℂ)) *
    ser (schurCoeff fun n => ∑ i, (β i : ℂ) • X (i, n)) *
    coeff a ((∏ v ∈ a.support, ∑ j ∈ Finset.range (a v + 1),
      C (z 0 (j.factorial : ℂ)⁻¹) * (X v * C (hv v)) ^ j) * b.prod fun w m => shift w ^ m)

/-- The Borcherds state–field correspondence `v ↦ Y(v, z)` of `V_L` with cocycle `ε`: on
`X^a ⊗ e^β` it is `:∏ (∂^{(n)} h_i(z))^{a(i,n)} X(β, z):` (creation modes and `e^β` left of the
annihilation and zero modes), extended linearly; `Y(e^β, z) = X(β, z)`, `Y(h(-1)𝟙, z) = h(z)`.
See more: none; see the module docstring.
Catalogue: qt-con-borcherds-vertex-operator-state-field-correspondence. -/
def stateField (G : Matrix ι ι ℤ) (ε : FrenkelKacCocycle (Matrix.toBilin' G)) :
    LatticeVertexAlgebra ι →ₗ[ℂ] VertexOperator ℂ (LatticeVertexAlgebra ι) :=
  Finsupp.lsum ℂ fun β => (basisMonomials (ι × ℕ) ℂ).constr ℂ fun a =>
    Finsupp.lsum ℂ fun γ => (basisMonomials (ι × ℕ) ℂ).constr ℂ fun b => HahnModule.of ℂ
      ((stateFieldCoeff G (ε.toFun β γ) β a γ b).map
        (Finsupp.lsingle (β + γ) : MvPolynomial (ι × ℕ) ℂ →ₗ[ℂ] LatticeVertexAlgebra ι))

/-- The vertex operator `X(α, z) = :exp q_α(z): = e^α z^{α(0)} E⁻(-α, z) E⁺(-α, z)` on `V_L`, with
`E^∓(-α, z) = exp(± ∑_{n>0} α(∓n) z^{±n}/n)` and `e^α e^β = ε(α, β) e^{α+β}`.
See more: none; see the module docstring.
Catalogue: qt-con-vertex-operator. -/
def vertexOperator (G : Matrix ι ι ℤ) (ε : FrenkelKacCocycle (Matrix.toBilin' G)) (α : ι → ℤ) :
    VertexOperator ℂ (LatticeVertexAlgebra ι) :=
  stateField G ε (Finsupp.single α 1)

/-- The space `V_L / L_{-1} V_L`, carrying Borcherds' Lie bracket `[u, v] = u_(0) v`.
See more: none; see the module docstring.
Catalogue: qt-con-the-lie-algebra-v-l-1-v-attached-to-a-lattice-vertex-algebra. -/
abbrev TranslationQuotient (ι : Type*) [Fintype ι] : Type _ :=
  LatticeVertexAlgebra ι ⧸ LinearMap.range (translation (ι := ι))

/-- The zero-mode product `u ↦ u_(0) = X_0(u)` on `V_L`, inducing the bracket of the quotient.
See more: none; see the module docstring.
Catalogue: qt-con-the-lie-algebra-v-l-1-v-attached-to-a-lattice-vertex-algebra. -/
def zeroModeBracket (G : Matrix ι ι ℤ) (ε : FrenkelKacCocycle (Matrix.toBilin' G)) :
    LatticeVertexAlgebra ι →ₗ[ℂ] Module.End ℂ (LatticeVertexAlgebra ι) :=
  LinearMap.proj (0 : ℤ) ∘ₗ VertexOperator.ncoeff ∘ₗ stateField G ε

end LatticeVertexAlgebra
