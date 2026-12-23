/-
Crystal bases of the modules of a quantum group.
-/
import Canon.Crystal.Lattice
import Canon.Crystal.KashiwaraModule

/-!
# Crystal bases of the modules of a quantum group

The ground field is `ℚ(q) = RatFunc ℚ`, with `q = RatFunc.X`, and `A₀` is the ring of rational
functions regular at `q = 0`.  On a module `M` over the quantum group `U_q(𝔤)` of a root datum
Kashiwara's operators `ẽ_i`, `f̃_i` act, and when `M` is integrable it is the sum of its weight
spaces.  For an `A₀`-submodule `L` of `M`, the quotient `L / q L` is the quotient of `L` by the
submodule of its elements that lie in `q L`.

## Main definitions

* `QuantumGroup.IsCrystalBasis R M L B`: the pair `(L, B)`, with `B` a set of elements of
  `L / q L`, is a crystal basis of the module `M`.
-/

namespace QuantumGroup

open scoped Pointwise

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

/-- A crystal basis `(L, B)` of a module `M` over the quantum group `U_q(𝔤)` of a root datum `R`,
over `ℚ(q)`, at `q = 0`; in the sources `M` is an integrable module.  Write `ẽ_i`, `f̃_i` for
Kashiwara's operators of `M`, `M_ν` for its weight spaces and `A₀` for the ring of the rational
functions regular at `q = 0`.

* `L` is a free `A₀`-submodule of `M` with `ℚ(q) ⊗ L = M`; this is said by asking that `L` be the
  `A₀`-span of a `ℚ(q)`-basis of `M`.
* `B` is a `ℚ`-basis of `L / q L`.
* `L` is stable under all `ẽ_i` and `f̃_i`, and the maps they induce on `L / q L` send `B` into
  `B ∪ {0}`.
* `L` is the sum of its parts `L ∩ M_ν`, and every member of `B` is the class of an element of
  some `L ∩ M_ν`.
* For `b`, `b'` in `B` one has `f̃_i b = b'` if and only if `ẽ_i b' = b`.

The operators `ẽ_i`, `f̃_i` are `QuantumGroup.Uq.kashiwaraE` and `QuantumGroup.Uq.kashiwaraF`,
those of the source on integrable modules, and `M_ν` is `QuantumGroup.weightSpace` for the torus
of `R`.

See more: kashiwara-saito-geometric-crystal p.4
Convention: crystal bases are taken at `q = 0`, as on the cited page and in Kashiwara's theorems: `L` is a lattice over the functions regular at `q = 0` and `B` lies in `L / q L`; a source at `q = ∞` has `q⁻¹` for `q`. Stated for every module, `ẽ_i`, `f̃_i` acting on representatives in `L`. -/
structure IsCrystalBasis (R : LatticeDatum C Λ) (M : Type*) [AddCommGroup M] [Module (RatFunc ℚ) M]
    [Module ℚ M]
    [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
    [IsScalarTower (RatFunc ℚ)
      (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
    (L : Submodule Crystal.regularAtZero M)
    (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))) : Prop where
  /-- `L` is the `A₀`-span of a basis of `M` over `ℚ(q)`. -/
  lattice : ∃ S : Set M, LinearIndependent (RatFunc ℚ) (fun x : S => (x : M)) ∧
    Submodule.span (RatFunc ℚ) S = ⊤ ∧ L = Submodule.span Crystal.regularAtZero S
  /-- The members of `B` are linearly independent over `ℚ`. -/
  basis_indep : LinearIndependent ℚ
    (fun b : B => (b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)))
  /-- The members of `B` span `L / q L` over `ℚ`. -/
  basis_span : Submodule.span ℚ B = ⊤
  /-- Every member of `B` is the class of an element of `L` lying in some weight space. -/
  basis_mem : ∀ b ∈ B, ∃ wt : Λ →+ ℤ, ∃ x : L,
    (x : M) ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M wt ∧
      Submodule.Quotient.mk x = b
  /-- `L` is the sum of its parts in the weight spaces. -/
  weight_sum : L = ⨆ wt : Λ →+ ℤ, L ⊓
    (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M wt).restrictScalars
      Crystal.regularAtZero
  /-- `L` is stable under the operators `ẽ_i`. -/
  stable_e : ∀ i, ∀ x ∈ L,
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i x ∈ L
  /-- `L` is stable under the operators `f̃_i`. -/
  stable_f : ∀ i, ∀ x ∈ L,
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i x ∈ L
  /-- `ẽ_i` maps `B` into `B ∪ {0}`. -/
  e_basis : ∀ (i : I) (x : L), Submodule.Quotient.mk x ∈ B →
    Submodule.Quotient.mk (⟨Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        R M i x, stable_e i x x.2⟩ : L) ∈ B ∨
      (Submodule.Quotient.mk
        (⟨Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i x,
          stable_e i x x.2⟩ : L) :
        ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) = 0
  /-- `f̃_i` maps `B` into `B ∪ {0}`. -/
  f_basis : ∀ (i : I) (x : L), Submodule.Quotient.mk x ∈ B →
    Submodule.Quotient.mk (⟨Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        R M i x, stable_f i x x.2⟩ : L) ∈ B ∨
      (Submodule.Quotient.mk
        (⟨Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i x,
          stable_f i x x.2⟩ : L) :
        ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) = 0
  /-- For `b`, `b'` in `B`: `f̃_i b = b'` if and only if `ẽ_i b' = b`. -/
  f_eq_iff : ∀ (i : I) (x y : L), Submodule.Quotient.mk x ∈ B → Submodule.Quotient.mk y ∈ B →
    ((Submodule.Quotient.mk
        (⟨Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i x,
          stable_f i x x.2⟩ : L) :
        ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) =
          Submodule.Quotient.mk y ↔
      (Submodule.Quotient.mk
        (⟨Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i y,
          stable_e i y y.2⟩ : L) :
        ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) =
          Submodule.Quotient.mk x)

end QuantumGroup
