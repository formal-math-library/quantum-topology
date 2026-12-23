/-
Factorisable and standard data of the braiding at a root of unity.
-/
import Canon.ChainFactorization.RMatrix
import Canon.ChainFactorization.RootOfUnityAssumption
import Canon.Hopf.Ribbon
import Canon.Lemmas.StatementNotions.SmallHopf.Definition

/-!
# Data of the braiding for quantum character varieties at roots of unity

For a root of unity `q` of order `ℓ`, the braiding of `Rep_q(G)` depends on the bicharacter `q^B`
of the data `D`.  Two conditions on the data are singled out.

* `ShortProofs.IsFactorisableBraiding D`: with the R-matrix of the data the small quantum group is a
  factorizable Hopf algebra.
* `ShortProofs.IsStandardBraiding D`: the data are those of Ganev, Jordan and Safronov for a
  product of general linear and simple groups.
-/

open QuantumGroup ChainFactorization
open scoped TensorProduct

namespace ShortProofs

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The data `D` give a **factorisable braiding** of the small quantum group: with the R-matrix of
`D` the small quantum group is a factorizable Hopf algebra. Then the representations of the small
quantum group are, as a ribbon category, the relative tensor product of vector spaces and `Rep_q(G)`
over the representations of `G` (`StatementNotions.SmallHopf.exists_isRibbonProduct_iff`).

See more: ganev-jordan-safronov p.18
See more: ganev-jordan-safronov p.19
Convention: the factorizable Hopf algebra `u_q(g)` of Theorem 3.2 as a condition on the form and the root `v` of `q`, of which `v^ℓ = 1` is not asked; it is the quotient Hopf algebra of the subalgebra of p.7 that acts faithfully on `Rep_q(G)`, where `K_μ^ℓ = 1`. 

Equivalently the braiding of its finite-dimensional representations is non-degenerate, at the orders
that the source allows (`ShortProofs.isFactorisableBraiding_iff_hasTrivialMugerCenter`). For the
data of the source it says that the lattice `X^M` of the weights of the transparent objects is `ℓ Λ`
(`ShortProofs.isFactorisableBraiding_iff`). It holds for the braiding of the source, at every group
and order that Assumption 3.1 allows (`ShortProofs.IsStandardBraiding.isFactorisableBraiding`), and
then the objects of the Müger centre of `Rep_q(G)` are those that come from representations of `G`
(`Supplements.SmallHopf.mugerCenter_iff_essImage`).

The small quantum group `SmallHopf G q` is the subalgebra that the `E_i`, the `F_i` and the `K_μ`
generate in the divided power quantum group, modulo the relations `K_μ ^ ℓ = 1`: these generate the
Hopf ideal of the elements that act by zero on every object of finite rank of `Rep_q(G)`, by which
it is the quotient (`StatementNotions.SmallHopf.kernel_eq_span`). Its R-matrix is the tensor `R` whose
action on `V ⊗ W`, for any two of these objects, is the R-matrix that `D` gives to them.

The source takes `q` of odd order `ℓ` and a root `v = q^(1/d)` of `q` with `v ^ ℓ = 1`. Here `q` is
any unit and `v` any root of it for which `R` exists. At the orders that the source allows this
gives no further R-matrices (`ShortProofs.IsFactorisableBraiding.exists_rMatrix_eq`), since `R`
depends on the form and on `v` through the bicharacter `q^B` only. -/
structure IsFactorisableBraiding (D : RibbonDatum G ℂ q) : Prop where
  /-- With the R-matrix of `D` the small quantum group is factorizable. -/
  exists_isFactorizable :
    ∃ R : StatementNotions.SmallHopf G q ⊗[ℂ] StatementNotions.SmallHopf G q,
      (∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
        (Algebra.TensorProduct.map (StatementNotions.SmallHopf.rep V) (StatementNotions.SmallHopf.rep W)
          R) = rMatrix D V W) ∧
      Hopf.IsFactorizable ℂ R

/-- On the summand `P` of the weights, with the simple roots indexed by `S`, the datum is that of
a general linear group `GL_n` and the form `B` of the data `D` is the standard one: there is a
basis `ε` of `P` in which the roots are `ε_p - ε_(p+1)`, the coroots take the differences of
adjacent coordinates and `B (ε_a, ε_b) = δ_ab`, that is `d B (ε_a, ε_b) = d δ_ab`. -/
def IsStandardGLFactor (D : RibbonDatum G ℂ q) (P : Submodule ℤ Λ) (S : Set I) : Prop :=
  ∃ (n : ℕ) (ε : Module.Basis (Fin n) ℤ P) (e : Fin (n - 1) ≃ S),
    (∀ p : Fin (n - 1),
      let p₀ : Fin n := ⟨p, by omega⟩
      let p₁ : Fin n := ⟨p + 1, by omega⟩
      G.root (e p) = (ε p₀ : Λ) - ε p₁ ∧
        ∀ a, G.coroot (e p) (ε a) = (if a = p₀ then 1 else 0) - if a = p₁ then 1 else 0) ∧
      ∀ a b, D.form (ε a) (ε b) = if a = b then D.denom else 0

/-- The data `D` are those of the **standard braiding** of `Rep_q(G)` at a root of unity `q` of
order `ℓ`: `ℓ` is odd and above `1` and prime to the symmetrizers, so not divisible by `3` beside
a factor `G₂`; the root `v` of `q` has `v ^ ℓ = 1`, and `Λ` is the sum of the weight lattices of
general linear factors, on which the form is `(ε_a, ε_b) = δ_ab`, and of simple factors with
Cartan determinant prime to `ℓ`, on which the form is fixed by the roots, the summands being
orthogonal to each other. Such data exist exactly when `G` and `q` satisfy the standing assumption
(`ShortProofs.exists_isStandardBraiding_iff`). They are factorisable
(`ShortProofs.IsStandardBraiding.isFactorisableBraiding`), and any two differ by an automorphism of
the weights that fixes the simple roots and coroots
(`ShortProofs.IsStandardBraiding.exists_addEquiv`), so that neither the decomposition of `G` nor the
denominator of the form matters.

See more: ganev-jordan-safronov p.18
See more: ganev-jordan-safronov p.19
See more: ganev-jordan-safronov p.22
Convention: Assumption 3.1 is contained, `ℓ > 1` as in §3.3.2 (p.22); the sign `φ` of the ribbon structure, which the braiding does not involve, is left free, as are the multiple `d` of the denominator of the form and the identification of `G` with a product of the allowed kinds. -/
structure IsStandardBraiding (D : RibbonDatum G ℂ q) : Prop where
  /-- The order of `q` is above `1`, odd and prime to the symmetrizers. -/
  isFrobeniusOrder : G.IsFrobeniusOrder q
  /-- The chosen root of `q` has `ℓ`-th power one. -/
  qRoot_pow : D.qRoot ^ orderOf q = 1
  /-- The form is the orthogonal sum of the standard forms of the factors. -/
  exists_orthogonal_factors :
    ∃ (m : ℕ) (c : I → Fin m) (P : Fin m → Submodule ℤ Λ), DirectSum.IsInternal P ∧
      (∀ i, G.root i ∈ P (c i)) ∧ (∀ i t, t ≠ c i → ∀ x ∈ P t, G.coroot i x = 0) ∧
      (∀ t, IsStandardGLFactor D (P t) {i | c i = t} ∨
        IsSimpleFactor G (orderOf q) (P t) {i | c i = t}) ∧
      ∀ s t, s ≠ t → ∀ x ∈ P s, ∀ y ∈ P t, D.form x y = 0

end ShortProofs
