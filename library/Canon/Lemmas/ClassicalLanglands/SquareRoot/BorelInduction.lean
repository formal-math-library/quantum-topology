/-
Multiplicative invariants of representations of a Borel subgroup.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusFiltration
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusProduct
import Canon.Lemmas.Comodule.Abelian
import Canon.Lemmas.Comodule.RestrictExact

/-!
# Multiplicative invariants of representations of a Borel subgroup

An invariant of representations that is multiplicative in short exact sequences is determined by
its values on representations that have a non-zero subobject with some property as soon as every
representation has one. For a Borel subgroup `B = T N` it is thus determined by the values on the
representations trivial on `N`.

## Main results

* `FDComod.eq_of_exists_subobject`: induction on the dimension.
* `HopfAlgebra.BorelTorus.eq_of_radical_trivial`: the case of a Borel subgroup.
* `HopfAlgebra.BorelTorus.eq_map_restrict`: the reduction from `G` to its maximal torus.
-/

noncomputable section

open CategoryTheory TensorProduct

universe u v

namespace FDComod

variable {k : Type u} [Field k] {A : Type v} [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- Two invariants multiplicative in short exact sequences are equal if they agree on the objects
with property `P`, and every object is zero with that property or has a non-zero subobject with
it. -/
theorem eq_of_exists_subobject {M : Type*} [Mul M] (P : FDComod k A → Prop)
    (D D' : FDComod k A → M)
    (hD : ∀ S : ShortComplex (FDComod k A), S.ShortExact → D S.X₂ = D S.X₁ * D S.X₃)
    (hD' : ∀ S : ShortComplex (FDComod k A), S.ShortExact → D' S.X₂ = D' S.X₁ * D' S.X₃)
    (hP : ∀ U, P U → D U = D' U) (h₀ : ∀ V : FDComod k A, Subsingleton V → P V)
    (hsub : ∀ V : FDComod k A, Nontrivial V → ∃ (U : FDComod k A) (i : U ⟶ V),
      Function.Injective (Hom.toLinearMap i) ∧ Nontrivial U ∧ P U)
    (V : FDComod k A) : D V = D' V := by
  induction h : Module.finrank k V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact hP V (h₀ V hV)
    · obtain ⟨U, i, hi, hU, hPU⟩ := hsub V hV
      have hS := shortExact_cokernelπ i hi
      have hdim : Module.finrank k V =
          Module.finrank k U + Module.finrank k (cokernel i) := finrank_of_shortExact hS
      have hpos : 0 < Module.finrank k U := Module.finrank_pos
      rw [hD _ hS, hD' _ hS, hP U hPU, ih _ (by omega) (cokernel i) rfl]

end FDComod

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  [P.borel.IsHopfIdeal k] [P.radical.IsHopfIdeal k]

/-- Two invariants of representations of `B` that are multiplicative in short exact sequences
are equal if they agree on the representations on which `N` acts trivially. -/
theorem eq_of_radical_trivial {M : Type*} [Mul M] (D D' : FDComod k (H ⧸ P.borel) → M)
    (hD : ∀ S : ShortComplex (FDComod k (H ⧸ P.borel)), S.ShortExact →
      D S.X₂ = D S.X₁ * D S.X₃)
    (hD' : ∀ S : ShortComplex (FDComod k (H ⧸ P.borel)), S.ShortExact →
      D' S.X₂ = D' S.X₁ * D' S.X₃)
    (hN : ∀ W : FDComod k (H ⧸ P.borel),
      (∀ w : W, P.radicalRestriction.toCoalgHom.toLinearMap.lTensor W (W.coact w) = w ⊗ₜ[k] 1) →
        D W = D' W)
    (V : FDComod k (H ⧸ P.borel)) : D V = D' V := by
  refine FDComod.eq_of_exists_subobject _ D D' hD hD' hN (fun W hW w ↦ ?_)
    (fun W hW ↦ P.exists_invariant_subobject W) V
  rw [Subsingleton.elim w 0]
  simp

/-- An invariant of representations of `G` that factors through one of `B`, multiplicative in
short exact sequences and given on `N`-trivial representations by one of `T` followed by a
homomorphism, is that invariant of the restriction to `T` followed by the homomorphism. -/
theorem eq_map_restrict {A B : Type*} [Monoid A] [Monoid B] (φ : A →* B)
    (dG : FDComod k H → B) (dB : FDComod k (H ⧸ P.borel) → B)
    (dT : FDComod k (AddMonoidAlgebra k X) → A)
    (hB : ∀ S : ShortComplex (FDComod k (H ⧸ P.borel)), S.ShortExact →
      dB S.X₂ = dB S.X₁ * dB S.X₃)
    (hT : ∀ S : ShortComplex (FDComod k (AddMonoidAlgebra k X)), S.ShortExact →
      dT S.X₂ = dT S.X₁ * dT S.X₃)
    (hG : ∀ V : FDComod k H,
      dG V = dB (V.restrict (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom))
    (hN : ∀ W : FDComod k (H ⧸ P.borel),
      (∀ w : W, P.radicalRestriction.toCoalgHom.toLinearMap.lTensor W (W.coact w) = w ⊗ₜ[k] 1) →
        dB W = φ (dT (W.restrict P.torusRestriction.toCoalgHom)))
    (V : FDComod k H) : dG V = φ (dT (V.restrict P.torus.toCoalgHom)) := by
  have h := P.eq_of_radical_trivial dB
    (fun W ↦ φ (dT (W.restrict P.torusRestriction.toCoalgHom))) hB
    (fun S hS ↦ by
      rw [← map_mul]
      exact congrArg φ (hT _ (FDComod.shortExact_map_restrict _ hS)))
    hN (V.restrict (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom)
  have e : P.torusRestriction.toCoalgHom.comp
      (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom = P.torus.toCoalgHom :=
    CoalgHom.ext fun a ↦ rfl
  rw [hG, h, FDComod.restrict_restrict, e]

end HopfAlgebra.BorelTorus
