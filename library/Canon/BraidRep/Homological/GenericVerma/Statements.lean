import Canon.Braid.Basic
import Canon.Braid.Homological.HalfTwist
import Canon.Braid.Homological.Representation
import Canon.BraidRep.Homological.GenericVerma
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Lawrence–Krammer–Bigelow representation on highest weight vectors

Jackson and Kerler identify the Lawrence–Krammer–Bigelow representation of the braid group on
`n` strands with the space of highest weight vectors two steps below the top of the `n`-th
tensor power of the generic Verma module of quantum `sl₂`.
-/

open QuantumGroup
open scoped TensorProduct

namespace BraidRep.Homological

/-- **The LKB representation on highest weight vectors of weight two below the top**
(Jackson–Kerler). Let `n ≥ 2`. Let `L_n` be the second homology of the cover of the space of
unordered pairs of points of the disc with the `n` standard punctures, a module over
`Λ = ℤ[Q^{±1}, T^{±1}]`, on which the generator `σ i` acts by the half twist exchanging the
punctures `i` and `i + 1`. Let `K = ℚ(q, s)`, that is a field generated over `ℚ` by two
algebraically independent elements `q` and `s`, let `V` be the generic Verma module of
weight `s` of `U = U_q(sl₂)` and `Ř` its normalised braiding, which fixes `v_0 ⊗ v_0`. Then

* `L_n` is a free `Λ`-module of rank `n (n - 1) / 2`;
* `V` is the Verma module of highest weight `s`: `v_0` generates it, and non-zero multiples
  `w_j` of the basis vectors, `w_0 = v_0`, satisfy `F w_j = w_{j+1}`, `K w_j = s q^{-2j} w_j` and
  `E w_j = [j]_q (s q^{1-j} - s⁻¹ q^{j-1}) / (q - q⁻¹) w_{j-1}`;
* there is an action of the braid group on `V^{⊗n}` in which `σ i` acts by `Ř` on the factors
  `i` and `i + 1`, and it commutes with the action of `U` on `V^{⊗n}` through the coproduct;
* the span of the basis tensors of total index `2` is the eigenspace of `K` for `s^n q^{-4}`;
* the extension of scalars `W_n` to `K` of the highest weight space over `ℤ[q^{±1}, s^{±1}]`
  consists of the vectors of this span that `E` kills, it has dimension `n (n - 1) / 2`, and the
  braid group acts on it by restriction;
* over an algebraic closure `𝔽` of `K` there are a field embedding of `ℚ(Q, T)` sending `Q` and
  `T` to algebraically independent monomials `±q^a s^b` and a non-zero scalar `μ` with an
  isomorphism between `L_n ⊗_Λ 𝔽` and `W_n ⊗_K 𝔽` that carries the action of every `σ i` on the
  first to `μ` times its action on the second.

Catalogue: qt-thm-w-lkb-representation-as-highest-weight-vectors-of
First proved or stated (we believe): Jackson, Kerler (2011), The Lawrence–Krammer–Bigelow representations of the braid groups via U_q(sl_2) [for Krammer's version of the representation]; Bigelow (2001), Braid groups are linear [agreement with homology over a field]; Paoluzzi, Paris (2002), A note on the Lawrence–Krammer–Bigelow representation [freeness of the homology]. -/
theorem lkb_equiv_highestWeight (n : ℕ) (hn : 2 ≤ n) (K : Type) [Field K] [CharZero K]
    (q s : Kˣ) (hind : AlgebraicIndependent ℚ ![(q : K), (s : K)])
    (hgen : IntermediateField.adjoin ℚ ({(q : K), (s : K)} : Set K) = ⊤) :
    Module.Free (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
        (Braid.coverHomology (Braid.standardPunctures n) 2) ∧
      Module.rank (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
        (Braid.coverHomology (Braid.standardPunctures n) 2) = (n.choose 2 : Cardinal) ∧
      (∀ x : ℕ →₀ K, ∃ u : Uq K q (RootDatum.rootLattice CartanDatum.slTwo),
        GenericVerma.rep q s u (Finsupp.single 0 1) = x) ∧
      (∃ c : ℕ → Kˣ, c 0 = 1 ∧ ∀ j : ℕ,
        GenericVerma.rep q s (Uq.K K q _ (Finsupp.single 0 1)) ((c j : K) • Finsupp.single j 1) =
            ((s * q ^ (-2 * (j : ℤ)) : Kˣ) : K) • (c j : K) • Finsupp.single j 1 ∧
          GenericVerma.rep q s (Uq.F K q _ 0) ((c j : K) • Finsupp.single j 1) =
            (c (j + 1) : K) • Finsupp.single (j + 1) 1 ∧
          GenericVerma.rep q s (Uq.E K q _ 0) ((c j : K) • Finsupp.single j 1) =
            (QuantumGroup.qInt q j * ((s : K) * ((q ^ (1 - (j : ℤ)) : Kˣ) : K) -
                ((s⁻¹ : Kˣ) : K) * ((q ^ ((j : ℤ) - 1) : Kˣ) : K)) /
              ((q : K) - ((q⁻¹ : Kˣ) : K))) • (c (j - 1) : K) • Finsupp.single (j - 1) 1) ∧
      GenericVerma.braiding q s (Finsupp.single 0 1 ⊗ₜ[K] Finsupp.single 0 1) =
        Finsupp.single 0 1 ⊗ₜ[K] Finsupp.single 0 1 ∧
      (∃ ρ : Braid.BraidGroup n →* (Module.End K (⨂[K]^n (ℕ →₀ K)))ˣ,
        (∀ i : Fin (n - 1), (ρ (Braid.BraidGroup.σ i)).val =
          TensorPower.adjacentOperator K (ℕ →₀ K) n i (GenericVerma.braiding q s)) ∧
        ∀ (b : Braid.BraidGroup n) (u : Uq K q (RootDatum.rootLattice CartanDatum.slTwo)),
          Commute (ρ b).val (GenericVerma.powRep q s n u)) ∧
      (∀ x : ⨂[K]^n (ℕ →₀ K), x ∈ GenericVerma.level K n 2 ↔
        GenericVerma.weightOperator q s n x =
          ((s : K) ^ n * ((q⁻¹ : Kˣ) : K) ^ 4) • x) ∧
      (∀ x : ⨂[K]^n (ℕ →₀ K), x ∈ GenericVerma.highestBaseChange q s n 2 ↔
        x ∈ GenericVerma.level K n 2 ∧ GenericVerma.powRep q s n (Uq.E K q _ 0) x = 0) ∧
      Module.finrank K (GenericVerma.highestBaseChange q s n 2) = n.choose 2 ∧
      ∃ ρW : Braid.BraidGroup n →* (Module.End K (GenericVerma.highestBaseChange q s n 2))ˣ,
        (∀ (i : Fin (n - 1)) (w : GenericVerma.highestBaseChange q s n 2),
          ((ρW (Braid.BraidGroup.σ i)).val w : ⨂[K]^n (ℕ →₀ K)) =
            TensorPower.adjacentOperator K (ℕ →₀ K) n i (GenericVerma.braiding q s) w) ∧
        ∃ φ : FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) →+* AlgebraicClosure K,
          ∃ (ε δ : ℤˣ) (a b c d : ℤ),
            φ (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) _
                (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (1, 0)))) =
              algebraMap K (AlgebraicClosure K) ((ε : ℤ) * ((q ^ a * s ^ b : Kˣ) : K)) ∧
            φ (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) _
                (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (0, 1)))) =
              algebraMap K (AlgebraicClosure K) ((δ : ℤ) * ((q ^ c * s ^ d : Kˣ) : K)) ∧
            AlgebraicIndependent ℚ
              ![((ε : ℤ) : K) * ((q ^ a * s ^ b : Kˣ) : K),
                ((δ : ℤ) : K) * ((q ^ c * s ^ d : Kˣ) : K)] ∧
            letI : Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (AlgebraicClosure K) :=
              (φ.comp (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) _)).toAlgebra
            ∃ μ : (AlgebraicClosure K)ˣ,
              ∃ f : AlgebraicClosure K ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
                  Braid.coverHomology (Braid.standardPunctures n) 2 ≃ₗ[AlgebraicClosure K]
                  AlgebraicClosure K ⊗[K] GenericVerma.highestBaseChange q s n 2,
                ∀ i : Fin (n - 1),
                  f.toLinearMap ∘ₗ LinearMap.baseChange (AlgebraicClosure K)
                      (Braid.coverHomologyRep (Braid.standardPunctures n) 2
                        (QuotientGroup.mk (Braid.halfTwist n i))).val =
                    ((μ : AlgebraicClosure K) • LinearMap.baseChange (AlgebraicClosure K)
                      (ρW (Braid.BraidGroup.σ i)).val) ∘ₗ f.toLinearMap :=
  sorry

end BraidRep.Homological
