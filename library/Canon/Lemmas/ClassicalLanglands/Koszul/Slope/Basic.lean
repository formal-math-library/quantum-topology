import Canon.Lemmas.ClassicalLanglands.Koszul.Symbol.Symbol

/-!
# Powers of operators and their filtrations

Let commuting operators `x i` lower a filtration, and let their partners `v i` raise it. The powers
of the `x i` give other filtrations, in which the operators count more.

## Main definitions

* `Koszul.IsPartner`: the partners and their symbols.
* `Koszul.powers`: the values of products of `r` operators.
* `Koszul.slope`: the filtration in which `x i` has the degree `- q κ i - 1`.
-/

namespace Koszul

variable {n : ℕ} {P M : Type*} [CommRing P] [AddCommGroup M] [Module P M]

/-- The partners `v i` of the operators raise the degree by `κ i + 1` and act on the symbols as the
elements `θ i`; the constants keep the degree. -/
structure IsPartner (A : Type*) {n : ℕ} {S M G : Type*} [CommRing A] [CommRing S] [AddCommGroup M]
    [AddCommGroup G] [Module A M] [Algebra A S] [Module S G] (v : Fin n → M →+ M) (κ : Fin n → ℕ)
    (θ : Fin n → S) (K : ℤ → AddSubgroup M) (σ : ℤ → M → G) : Prop where
  apply_mem {m : ℤ} {i : Fin n} {a : M} : a ∈ K m → v i a ∈ K (m + κ i + 1)
  symbol_apply {m : ℤ} {i : Fin n} {a : M} : a ∈ K m → σ (m + κ i + 1) (v i a) = θ i • σ m a
  smul_mem {m : ℤ} {a : M} (r : A) : a ∈ K m → r • a ∈ K m
  symbol_smul {m : ℤ} {a : M} (r : A) : a ∈ K m → σ m (r • a) = algebraMap A S r • σ m a
  apply_smul (i : Fin n) (r : A) (a : M) : v i (r • a) = r • v i a

/-- The sums in `K p` of values of products of `r` operators. -/
def powers (x : Fin n → P) (κ : Fin n → ℕ) (K : ℤ → AddSubgroup M) (r : ℕ) (p : ℤ) :
    AddSubgroup M :=
  AddSubgroup.closure {z | ∃ b : Fin n → ℕ, ∑ i, b i = r ∧
    ∃ y ∈ K (p + ∑ i, (b i * κ i : ℕ)), (∏ i, x i ^ b i) • y = z}

/-- The filtration in which the operator `x i` has the degree `- q κ i - 1`. -/
def slope (x : Fin n → P) (κ : Fin n → ℕ) (K : ℤ → AddSubgroup M) (q : ℕ) (m : ℤ) :
    AddSubgroup M := ⨆ p : ℤ, powers x κ K (q * p - m).toNat p

end Koszul
