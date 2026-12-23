/-
Kashiwara's theorem on the crystal bases of the negative part and of the integrable modules.
-/
import Canon.Crystal.CrystalBasis
import Canon.Crystal.Infinity
import Canon.Crystal.HighestWeight
import Canon.Crystal.WeightLatticeCrystal

/-!
# Existence and uniqueness of crystal bases: statement
-/

namespace QuantumGroup

open scoped Pointwise

/-- Kashiwara's theorem on crystal bases, for the quantum group over `ℚ(q)` of a Cartan datum
with a nonempty index set `I` and a weight lattice `W` of the datum on an abelian group `Λ`.

1. `(L(∞), B(∞))` is a crystal basis of the negative part, its lattice meets the weight zero
   part in `A₀ 1` and `B(∞)` contains the class of `1`; it is the only pair with these two
   properties among all pairs `(L, B)` of an `A₀`-submodule `L` stable under the `ẽ_i` and the
   `f̃_i` and a linearly independent subset `B` of `L / q L` that the `f̃_i` send into `B ∪ {0}`.
   In particular it is the only crystal basis with these two properties, whether or not a
   weight decomposition of `L` and `B` is asked of a crystal basis.
2. For every dominant weight `λ` in `Λ`, `(L(λ), B(λ))` is a crystal basis of `V(λ)`, its
   lattice meets the line `ℚ(q) v_λ` of the vectors of weight `λ` in `A₀ v_λ` and `B(λ)` contains
   the class of `v_λ`; it is the only crystal basis `(L, B)` with these two properties.  The
   condition on the lattice reads: `c v_λ` lies in `L` exactly when `c` lies in `A₀`.  The weight
   decomposition of `L(λ)` and `B(λ)` is also stated for the spaces
   `V(λ)_{λ - ν} = (U^-)_{-ν} v_λ`, `ν` a sum of simple roots: `L(λ)` is the sum of its parts in
   them, and every member of `B(λ)` is the class of a vector of one of them.
3. The map `P ↦ P • v_λ` sends `L(∞)` onto `L(λ)` and commutes with the operators `f̃_i` modulo
   `q L(λ)`.  The induced map `π` from `L(∞) / q L(∞)` to `L(λ) / q L(λ)`, which sends the class
   of `P` to the class of `P • v_λ`, carries `B(∞)` onto `B(λ) ∪ {0}`: the image of `B(∞)` under
   `π` is that set.  It restricts to a bijection from the set of the members of `B(∞)` with
   nonzero image onto `B(λ)`; it commutes with the operators `f̃_i`, and with `ẽ_i` on the
   members of `B(∞)` with nonzero image.

The module `V(λ)` is a module over the quantum group whose torus consists of the elements `q ^ h`,
`h` in `Λ* = Hom (Λ, ℤ)`; its crystal bases, its operators `ẽ_i`, `f̃_i` and its weight spaces are
those of this quantum group.  When `Λ*` separates the points of the root lattice, as for a free
abelian group `Λ`, the weight spaces are the spaces `V(λ)_{λ - ν}`; otherwise they are sums of
these, and for this reason 2 also states the decomposition along the spaces `V(λ)_{λ - ν}`
themselves.

The index set is taken nonempty because of 3: for an empty index set, `B(∞)` consists of the
class of `1` alone, which `π` sends to the class of `v_λ`, and `0` is not a value of `π` on
`B(∞)`.

Equality of two pairs is expressed through representatives: the lattices are equal and an
element has its class in one set exactly when it has its class in the other.  The action of
`ẽ_i` and `f̃_i` on a class is expressed through a representative in the lattice.

Convention: `I` is not empty, else `π` never takes the value `0` on `B(∞)`. `λ` is a dominant weight of any weight lattice; crystal bases of `V(λ)` are for the torus `q ^ h`, `h ∈ Hom (Λ, ℤ)`, and 2 also states the weight decomposition along the spaces `(U^-)_{-ν} v_λ`. In 1 uniqueness is among all stable pairs.
Catalogue: qt-thm-newst-028
First proved or stated (we believe): Kashiwara (1991), On crystal bases of the q-analogue of universal enveloping algebras. -/
theorem crystal_basis_existence_uniqueness {I : Type*} [Nonempty I] (C : CartanDatum I)
    {Λ : Type*} [AddCommGroup Λ] (W : WeightLattice C Λ) :
    LusztigAlgebraB.IsCrystalBasis C (LusztigAlgebraB.crystalLattice C)
        (LusztigAlgebraB.crystal C) ∧
      (∀ x : LusztigAlgebraB C,
        x ∈ LusztigAlgebraB.crystalLattice C ∧ x ∈ LusztigAlgebraB.weightSpace C 0 ↔
          x ∈ Submodule.span Crystal.regularAtZero {(1 : LusztigAlgebraB C)}) ∧
      (∃ u : LusztigAlgebraB.crystalLattice C, (u : LusztigAlgebraB C) = 1 ∧
        Submodule.Quotient.mk u ∈ LusztigAlgebraB.crystal C) ∧
      (∀ (L : Submodule Crystal.regularAtZero (LusztigAlgebraB C))
          (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))),
        (∀ i, ∀ x ∈ L, LusztigAlgebraB.kashiwaraE C i x ∈ L) →
          (∀ i, ∀ x ∈ L, LusztigAlgebraB.kashiwaraF C i x ∈ L) →
          LinearIndependent ℚ
            (fun b : B => (b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))) →
          (∀ (i : I) (x y : L), (y : LusztigAlgebraB C) = LusztigAlgebraB.kashiwaraF C i x →
            Submodule.Quotient.mk x ∈ B →
              Submodule.Quotient.mk y ∈ B ∨
                (Submodule.Quotient.mk y :
                  ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) = 0) →
          (∀ x : LusztigAlgebraB C, x ∈ L ∧ x ∈ LusztigAlgebraB.weightSpace C 0 ↔
            x ∈ Submodule.span Crystal.regularAtZero {(1 : LusztigAlgebraB C)}) →
          (∃ u : L, (u : LusztigAlgebraB C) = 1 ∧ Submodule.Quotient.mk u ∈ B) →
          L = LusztigAlgebraB.crystalLattice C ∧
            ∀ (x : L) (y : LusztigAlgebraB.crystalLattice C), (x : LusztigAlgebraB C) = y →
              (Submodule.Quotient.mk x ∈ B ↔
                Submodule.Quotient.mk y ∈ LusztigAlgebraB.crystal C)) ∧
      ∀ (lam : Λ) (hlam : W.IsDominant lam),
        W.IsCrystalBasis (IntegrableModule W lam hlam)
            (IntegrableModule.crystalLattice W lam hlam) (IntegrableModule.crystal W lam hlam) ∧
          (∀ x ∈ IntegrableModule.crystalLattice W lam hlam,
            ∃ (s : Finset (I →₀ ℕ)) (P : (I →₀ ℕ) → LusztigAlgebraB C),
              (∀ ν ∈ s, P ν ∈ LusztigAlgebraB.weightSpace C ν ∧
                P ν • IntegrableModule.vector W lam hlam ∈
                  IntegrableModule.crystalLattice W lam hlam) ∧
              x = ∑ ν ∈ s, P ν • IntegrableModule.vector W lam hlam) ∧
          (∀ b ∈ IntegrableModule.crystal W lam hlam,
            ∃ ν, ∃ P ∈ LusztigAlgebraB.weightSpace C ν,
            ∃ y : IntegrableModule.crystalLattice W lam hlam,
              (y : IntegrableModule W lam hlam) = P • IntegrableModule.vector W lam hlam ∧
                Submodule.Quotient.mk y = b) ∧
          (∀ c : RatFunc ℚ,
            c • IntegrableModule.vector W lam hlam ∈ IntegrableModule.crystalLattice W lam hlam ↔
              c ∈ Crystal.regularAtZero) ∧
          (∃ u : IntegrableModule.crystalLattice W lam hlam,
            (u : IntegrableModule W lam hlam) = IntegrableModule.vector W lam hlam ∧
              Submodule.Quotient.mk u ∈ IntegrableModule.crystal W lam hlam) ∧
          (∀ (L : Submodule Crystal.regularAtZero (IntegrableModule W lam hlam))
              (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))),
            W.IsCrystalBasis (IntegrableModule W lam hlam) L B →
              (∀ c : RatFunc ℚ, c • IntegrableModule.vector W lam hlam ∈ L ↔
                c ∈ Crystal.regularAtZero) →
              (∃ u : L,
                (u : IntegrableModule W lam hlam) = IntegrableModule.vector W lam hlam ∧
                  Submodule.Quotient.mk u ∈ B) →
              L = IntegrableModule.crystalLattice W lam hlam ∧
                ∀ (x : L) (y : IntegrableModule.crystalLattice W lam hlam),
                  (x : IntegrableModule W lam hlam) = y →
                    (Submodule.Quotient.mk x ∈ B ↔
                      Submodule.Quotient.mk y ∈ IntegrableModule.crystal W lam hlam)) ∧
          (∀ y : IntegrableModule W lam hlam, y ∈ IntegrableModule.crystalLattice W lam hlam ↔
            ∃ P ∈ LusztigAlgebraB.crystalLattice C,
              P • IntegrableModule.vector W lam hlam = y) ∧
          (∀ (i : I), ∀ P ∈ LusztigAlgebraB.crystalLattice C,
            LusztigAlgebraB.kashiwaraF C i P • IntegrableModule.vector W lam hlam -
                W.kashiwaraF (IntegrableModule W lam hlam) i
                  (P • IntegrableModule.vector W lam hlam) ∈
              (RatFunc.X : RatFunc ℚ) • IntegrableModule.crystalLattice W lam hlam) ∧
          ∃ π : (↥(LusztigAlgebraB.crystalLattice C) ⧸
              Submodule.comap (LusztigAlgebraB.crystalLattice C).subtype
                ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)) →
              (↥(IntegrableModule.crystalLattice W lam hlam) ⧸
                Submodule.comap (IntegrableModule.crystalLattice W lam hlam).subtype
                  ((RatFunc.X : RatFunc ℚ) • IntegrableModule.crystalLattice W lam hlam)),
            (∀ (P : LusztigAlgebraB.crystalLattice C)
                (y : IntegrableModule.crystalLattice W lam hlam),
              (y : IntegrableModule W lam hlam) =
                  (P : LusztigAlgebraB C) • IntegrableModule.vector W lam hlam →
                π (Submodule.Quotient.mk P) = Submodule.Quotient.mk y) ∧
            π '' LusztigAlgebraB.crystal C = IntegrableModule.crystal W lam hlam ∪ {0} ∧
            Set.BijOn π {b | b ∈ LusztigAlgebraB.crystal C ∧ π b ≠ 0}
              (IntegrableModule.crystal W lam hlam) ∧
            (∀ (i : I) (P Q : LusztigAlgebraB.crystalLattice C)
                (y y' : IntegrableModule.crystalLattice W lam hlam),
              (Q : LusztigAlgebraB C) = LusztigAlgebraB.kashiwaraF C i P →
              (y' : IntegrableModule W lam hlam) =
                W.kashiwaraF (IntegrableModule W lam hlam) i y →
              π (Submodule.Quotient.mk P) = Submodule.Quotient.mk y →
              π (Submodule.Quotient.mk Q) = Submodule.Quotient.mk y') ∧
            ∀ (i : I) (P Q : LusztigAlgebraB.crystalLattice C)
                (y y' : IntegrableModule.crystalLattice W lam hlam),
              Submodule.Quotient.mk P ∈ LusztigAlgebraB.crystal C →
              π (Submodule.Quotient.mk P) ≠ 0 →
              (Q : LusztigAlgebraB C) = LusztigAlgebraB.kashiwaraE C i P →
              (y' : IntegrableModule W lam hlam) =
                W.kashiwaraE (IntegrableModule W lam hlam) i y →
              π (Submodule.Quotient.mk P) = Submodule.Quotient.mk y →
              π (Submodule.Quotient.mk Q) = Submodule.Quotient.mk y' :=
  sorry

end QuantumGroup
