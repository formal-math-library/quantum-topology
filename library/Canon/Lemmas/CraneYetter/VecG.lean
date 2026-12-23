/-
Representatives of the simple objects of graded vector spaces for the Crane–Yetter state sum.
-/
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.TensorCat.Modular

/-!
# Representatives of the simple objects of graded vector spaces

The state sum of Crane, Kauffman and Yetter is computed with a family of representatives of
the simple objects and bases of the coupling spaces.  For the graded vector spaces of a finite
abelian group `G` with the braiding of an abelian 3-cocycle `(ω, c)` and the twist
`θ_g = c g g * χ g` of a character `χ` with values of square `1`, the classes of simple
objects are the elements of `G`, the object `δ_g` of the class of `g` has dimension `χ g`, and
the dimensions of any family of representatives add up as those of the `δ_g`.

* `TensorCat.SimpleClass.nonempty_iso_out_of_mk_eq`: a family with a simple object in each
  class consists of isomorphic copies of the chosen representatives.
* `TensorCat.VecG.finsum_ribbonScalarDim_pow_twist_trans_charAut`: the sum of the `n`-th
  powers of the dimensions of a family of representatives is the sum of the `χ g ^ n`.
* `TensorCat.VecG.finsum_ribbonScalarDim_sq_twist_trans_charAut`: the sum of the squares of
  the dimensions of a family of representatives is the order of `G`.
* `TensorCat.VecG.exists_representatives_twist_trans_charAut`: the family of the `δ_g`
  satisfies the requirements of the state sum when the order of `G` is not zero in `k`.
-/

universe u v

open CategoryTheory MonoidalCategory Module

namespace TensorCat

/-- A family with a simple object in each class of simple objects consists of isomorphic
copies of the chosen representatives of the classes. -/
theorem SimpleClass.nonempty_iso_out_of_mk_eq {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] {S : SimpleClass C → C}
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) (a : SimpleClass C) :
    Nonempty (S a ≅ a.out) := by
  obtain ⟨_, h⟩ := hS a
  exact (SimpleClass.mk_eq_mk_iff (S a) a.out).1 (h.trans (SimpleClass.mk_out a).symm)

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)
  (χ : G →* kˣ)

/-- For the twist `c g g * χ g` of a character `χ`, the sum of the `n`-th powers of the
dimensions of a family of representatives of the simple objects is the sum of the `n`-th
powers of the values of `χ`. -/
theorem finsum_ribbonScalarDim_pow_twist_trans_charAut
    (S : SimpleClass (VecG k (toCocycle ζ)) → VecG k (toCocycle ζ))
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) (n : ℕ) :
    ∑ᶠ a, ribbonScalarDim k (twist ζ ≪≫ charAut (toCocycle ζ) χ) (S a) ^ n =
      ∑ᶠ g : G, (χ g : k) ^ n := by
  rw [← finsum_comp_equiv (simpleClassEquiv k (toCocycle ζ))]
  refine finsum_congr fun g => ?_
  obtain ⟨e⟩ := SimpleClass.nonempty_iso_out_of_mk_eq hS (simpleClassEquiv k (toCocycle ζ) g)
  rw [ribbonScalarDim_eq_of_iso k _ e, ribbonScalarDim,
    endScalar_ribbonDim_twist_trans_charAut_out]

/-- For the twist `c g g * χ g` of a character `χ` with values of square `1` on a finite
abelian group, the sum of the squares of the dimensions of a family of representatives of the
simple objects is the order of the group. -/
theorem finsum_ribbonScalarDim_sq_twist_trans_charAut [Finite G] (hχ : ∀ g, χ g ^ 2 = 1)
    (S : SimpleClass (VecG k (toCocycle ζ)) → VecG k (toCocycle ζ))
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) :
    ∑ᶠ a, ribbonScalarDim k (twist ζ ≪≫ charAut (toCocycle ζ) χ) (S a) ^ 2 =
      (Nat.card G : k) := by
  rw [finsum_ribbonScalarDim_pow_twist_trans_charAut ζ χ S hS 2]
  have h1 : ∀ g, (χ g : k) ^ 2 = 1 := fun g => by
    rw [← Units.val_pow_eq_pow_val, hχ, Units.val_one]
  simp only [h1]
  have := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul, mul_one]

/-- For the graded vector spaces of a finite abelian group whose order is not zero in `k`,
with the twist `c g g * χ g` of a character `χ` with values of square `1`, the family of the
one-dimensional objects `δ_g` represents every class of simple objects, contains the unit
object, has the scalars as endomorphisms and the non-zero dimensions `χ g`, the sum of the
squares of its dimensions is the order of the group, and its coupling spaces have bases. -/
theorem exists_representatives_twist_trans_charAut [Finite G] (hχ : ∀ g, χ g ^ 2 = 1)
    (hG : (Nat.card G : k) ≠ 0) :
    ∃ (S : SimpleClass (VecG k (toCocycle ζ)) → VecG k (toCocycle ζ))
      (_ : ∀ a b c : SimpleClass (VecG k (toCocycle ζ)),
        Basis (Fin (finrank k (S a ⊗ S b ⟶ S c))) k (S a ⊗ S b ⟶ S c)),
      (∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) ∧
        (∃ a, S a = 𝟙_ (VecG k (toCocycle ζ))) ∧
        (∀ a, finrank k (S a ⟶ S a) = 1) ∧
        (∀ a, ribbonScalarDim k (twist ζ ≪≫ charAut (toCocycle ζ) χ) (S a) ≠ 0) ∧
        (∑ᶠ a, ribbonScalarDim k (twist ζ ≪≫ charAut (toCocycle ζ) χ) (S a) ^ 2) ≠ 0 := by
  classical
  let S : SimpleClass (VecG k (toCocycle ζ)) → VecG k (toCocycle ζ) := fun a =>
    single k (toCocycle ζ) ((simpleClassEquiv k (toCocycle ζ)).symm a)
  have hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a := fun a =>
    ⟨inferInstance, (simpleClassEquiv_apply k _ _).symm.trans (Equiv.apply_symm_apply _ a)⟩
  have hfin : ∀ X Y : VecG k (toCocycle ζ), Module.Finite k (X ⟶ Y) :=
    IsLocallyFinite.finite_hom
  refine ⟨S, fun _ _ _ => Module.finBasis k _, hS, ⟨simpleClassEquiv k (toCocycle ζ) 1, ?_⟩,
    fun a => ?_, fun a => ?_, ?_⟩
  · change single k _ ((simpleClassEquiv k _).symm (simpleClassEquiv k _ 1)) = 𝟙_ _
    rw [Equiv.symm_apply_apply]
    rfl
  · rw [finrank_single_hom_single, if_pos rfl]
  · rw [ribbonScalarDim, endScalar_ribbonDim_twist_trans_charAut_single]
    exact (χ _).ne_zero
  · rw [finsum_ribbonScalarDim_sq_twist_trans_charAut ζ χ hχ S hS]
    exact hG

end VecG

end TensorCat
