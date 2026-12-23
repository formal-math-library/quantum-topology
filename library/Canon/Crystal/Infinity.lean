/-
The crystal lattice and the crystal basis of the negative part of a quantum group.
-/
import Canon.Crystal.Lattice
import Canon.Crystal.KashiwaraOperator

/-!
# The crystal `B(∞)`

For a Cartan datum `C`, the negative part of the quantum group is Lusztig's algebra
`f = QuantumGroup.LusztigAlgebraB C` over `ℚ(q)`, with Kashiwara's operators `ẽ_i`, `f̃_i`.

## Main definitions

* `QuantumGroup.LusztigAlgebraB.IsCrystalBasis C L B`: `(L, B)` is a crystal basis of `f`.
* `QuantumGroup.LusztigAlgebraB.crystalLattice C`: the lattice `L(∞)`.
* `QuantumGroup.LusztigAlgebraB.crystal C`: the set `B(∞)` of classes in `L(∞) / q L(∞)`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I)

/-- A crystal basis `(L, B)` of the negative part `f` of the quantum group, for Kashiwara's
operators `ẽ_i`, `f̃_i` of `f`, the ring `A₀` of rational functions regular at `q = 0` and the
weight spaces `f_ν` of `f`; `B` is a set of elements of `L / q L`, the quotient of `L` by the
submodule of its elements that lie in `q L`:

1. `L` is a free `A₀`-submodule of `f` with `ℚ(q) ⊗ L = f`; this is said by asking that `L` be
   the `A₀`-span of a `ℚ(q)`-basis of `f`;
2. `B` is a basis of the `ℚ`-vector space `L / q L`;
3. `ẽ_i L ⊆ L` and `f̃_i L ⊆ L` for every `i`;
4. `ẽ_i B ⊆ B ∪ {0}` and `f̃_i B ⊆ B` for every `i`, for the maps induced on `L / q L`;
5. `L` is the sum of its parts `L_ν = L ∩ f_ν`, and every member of `B` is the class of an
   element of some `L_ν`;
6. for every `i` and every `b` in `B` with `ẽ_i b ≠ 0` one has `b = f̃_i ẽ_i b`.

See more: kashiwara-saito-geometric-crystal p.5
Convention: the action of `ẽ_i`, `f̃_i` on `L / q L` is written on representatives in `L`; the part of `f` of weight `-(ν_1 α_1 + ⋯ + ν_n α_n)` is `LusztigAlgebraB.weightSpace C ν`, where `ν` counts the generators `θ_i`. -/
structure IsCrystalBasis (L : Submodule Crystal.regularAtZero (LusztigAlgebraB C))
    (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))) : Prop where
  /-- `L` is the `A₀`-span of a basis of `f` over `ℚ(q)`. -/
  lattice : ∃ S : Set (LusztigAlgebraB C),
    LinearIndependent (RatFunc ℚ) (fun x : S => (x : LusztigAlgebraB C)) ∧
      Submodule.span (RatFunc ℚ) S = ⊤ ∧ L = Submodule.span Crystal.regularAtZero S
  /-- The members of `B` are linearly independent over `ℚ`. -/
  basis_indep : LinearIndependent ℚ
    (fun b : B => (b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)))
  /-- The members of `B` span `L / q L` over `ℚ`. -/
  basis_span : Submodule.span ℚ B = ⊤
  /-- `L` is stable under the operators `ẽ_i`. -/
  stable_e : ∀ i, ∀ x ∈ L, kashiwaraE C i x ∈ L
  /-- `L` is stable under the operators `f̃_i`. -/
  stable_f : ∀ i, ∀ x ∈ L, kashiwaraF C i x ∈ L
  /-- `ẽ_i` maps `B` into `B ∪ {0}`. -/
  e_basis : ∀ (i : I) (x : L), Submodule.Quotient.mk x ∈ B →
    Submodule.Quotient.mk (⟨kashiwaraE C i x, stable_e i x x.2⟩ : L) ∈ B ∨
      (Submodule.Quotient.mk (⟨kashiwaraE C i x, stable_e i x x.2⟩ : L) :
        ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) = 0
  /-- `f̃_i` maps `B` into `B`. -/
  f_basis : ∀ (i : I) (x : L), Submodule.Quotient.mk x ∈ B →
    Submodule.Quotient.mk (⟨kashiwaraF C i x, stable_f i x x.2⟩ : L) ∈ B
  /-- `L` is the sum of its parts in the weight spaces. -/
  weight_sum : L = ⨆ ν, L ⊓ (weightSpace C ν).restrictScalars Crystal.regularAtZero
  /-- Every member of `B` is the class of an element of `L` lying in some weight space. -/
  basis_mem : ∀ b ∈ B, ∃ ν, ∃ x : L, (x : LusztigAlgebraB C) ∈ weightSpace C ν ∧
    Submodule.Quotient.mk x = b
  /-- For `b` in `B` with `ẽ_i b ≠ 0`: `b = f̃_i ẽ_i b`. -/
  f_e_basis : ∀ (i : I) (x : L), Submodule.Quotient.mk x ∈ B →
    (Submodule.Quotient.mk (⟨kashiwaraE C i x, stable_e i x x.2⟩ : L) :
      ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) ≠ 0 →
    (Submodule.Quotient.mk
        (⟨kashiwaraF C i (kashiwaraE C i x), stable_f i _ (stable_e i x x.2)⟩ : L) :
      ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) = Submodule.Quotient.mk x

/-- The crystal lattice `L(∞)` of the negative part of the quantum group: the submodule over the
ring `A₀` of rational functions regular at `q = 0` spanned by all the elements
`f̃_{i₁} ⋯ f̃_{iᵣ} 1`, `r ≥ 0`, obtained from `1` by Kashiwara's operators.

See more: kashiwara-saito-geometric-crystal p.5 -/
noncomputable def crystalLattice : Submodule Crystal.regularAtZero (LusztigAlgebraB C) :=
  Submodule.span Crystal.regularAtZero (Set.range fun l : List I => (l.map (kashiwaraF C)).prod 1)

/-- The crystal `B(∞)` of the negative part of the quantum group: the set of the nonzero classes
in `L(∞) / q L(∞)` of the elements `f̃_{i₁} ⋯ f̃_{iᵣ} 1`, `r ≥ 0`.

See more: kashiwara-saito-geometric-crystal p.5 -/
def crystal : Set (↥(crystalLattice C) ⧸
    Submodule.comap (crystalLattice C).subtype ((RatFunc.X : RatFunc ℚ) • crystalLattice C)) :=
  {b | b ≠ 0 ∧ ∃ l : List I, ∃ x : crystalLattice C,
    (x : LusztigAlgebraB C) = (l.map (kashiwaraF C)).prod 1 ∧ Submodule.Quotient.mk x = b}

end LusztigAlgebraB

end QuantumGroup
