import Canon.Braid.Magnus.Statements
import Canon.Lemmas.Braid.Magnus.NonMultiplicative
import Canon.Lemmas.Braid.Magnus.Universal
import Canon.Lemmas.Braid.UniversalVassiliev

/-!
# Universality of the Magnus expansion as a Vassiliev invariant of pure braids: proof

The proof of the theorem of Chmutov, Duzhin and Mostovoy on the Magnus expansion of pure braids.
-/

namespace Braid

open ChordDiagram MonoidAlgebra GroupAlgebra GradedCompletion

/-- The Magnus expansion of pure braids is a universal Vassiliev invariant, it is injective, and
it is not multiplicative on three or more strands.

Route: the book states the theorem after the facts of §12.3.1–12.3.2, which are used as follows.
Singular braids with `n` double points span the `n`-th power of the augmentation ideal:
`Braid.span_singular_eq_augPow` (with `Braid.PureBraidGroup.eq_normalClosure`). Combing
`P_{m+1} ≅ F_m ⋊ P_m` (`Braid.combing`, `Braid.magnus_combing_symm`) and the lemma that this
product is almost direct (`Braid.single_pureArtin_sub_single_mem_augPow_two`) give, with the
description of the powers of the augmentation ideal of an almost direct product of §12.1.7
(`GroupAlgebra.augPow_le_fil`) and Magnus' theorem for free groups
(`FreeGroup.magnusAlg_mem_degreeGE`, `FreeGroup.magnusAlg_prod_of_sub_one`), that the expansion
maps the `n`-th power into the series of degree at least `n`: `Braid.magnusLin_mem_degreeGE`.
The identification of chord diagrams with the graded pieces is the canonical map
`Braid.canonical`, onto by `Braid.map_canonical_gradedPart`; the leading term of the expansion
is a left inverse of it (`Braid.grLeading_canonical`), whence
`Braid.mem_augPow_succ_of_leading_eq_zero`, `Braid.exists_leading_eq`,
`Braid.leading_eq_chordDiagram` and the isomorphism `Braid.exists_gradedEquiv_magnus`; its
inverse is the canonical map `Braid.diagramClass` on the diagrams with `n` chords, which is
the part of degree `n` of `Braid.canonical` (`Braid.diagramClass_eq_mk_iff`,
`Braid.leading_eq_of_diagramClass_eq`). The
factorization of Vassiliev invariants is
`Braid.IsUniversalVassiliev.exists_linearMap_of_isVassilievOn`, injectivity is
`Braid.magnus_injective`, separation is `Braid.exists_isVassilievOn_intCast_ne`, and
non-multiplicativity is `Braid.exists_magnus_mul_ne`.
Departure: the book takes integer coefficients; here they lie in any commutative ring of
characteristic zero, with the same argument. The factorization of the invariants of order at
most `n` through the expansion rests on the fact that every series is a value of the expansion
up to terms of high degree (`Braid.IsUniversalVassiliev.exists_lin_sub_mem_degreeGE`).
The book uses that combed diagrams form a basis of the horizontal chord diagrams;
here only that they span is used (`ChordDiagram.HorizontalAlgebra.combed_induction`), the
independence being replaced by the left inverse above. Injectivity is not read off from the
combed factors: it follows from the injectivity on graded pieces and the separation of pure
braids by integer-valued functions that kill a power of the augmentation ideal
(`Braid.dimSeparated_pureBraidGroup`). Non-multiplicativity is shown on the pair `A₀₁⁻¹`, `A₀₂`
in degree three, where the book only remarks that combing is not multiplicative. -/
theorem magnus_universal_vassiliev_proved (R : Type*) [CommRing R] [CharZero R] (m : ℕ)
    (hm : 1 ≤ m) :
    (∀ n : ℕ,
      Submodule.span R {x : MonoidAlgebra R ↥(PureBraidGroup m) |
          ∃ s : SingularBraidMonoid m, SingularBraidMonoid.toPerm m s = 1 ∧
            s.doublePoints = n ∧
            MonoidAlgebra.mapDomain Subtype.val x = SingularBraidMonoid.desingularize R m s} =
        (MonoidAlgebra.augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R) ∧
    IsUniversalVassiliev (magnus R m) ∧
    (∀ n : ℕ, ∀ x ∈ MonoidAlgebra.augmentationIdealB R ↥(PureBraidGroup m) ^ n, ∀ d < n,
      GradedCompletion.component (HorizontalAlgebra.gradedPart R m) d
        (Finsupp.linearCombination R (magnus R m) x.coeff) = 0) ∧
    (∀ n : ℕ,
      ∃ e : (↥((MonoidAlgebra.augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R) ⧸
            ((MonoidAlgebra.augmentationIdealB R ↥(PureBraidGroup m) ^ (n + 1)).restrictScalars
              R).submoduleOf
              ((MonoidAlgebra.augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R))
          ≃ₗ[R] ↥(HorizontalAlgebra.gradedPart R m n),
        (∀ x : ↥((MonoidAlgebra.augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R),
          (e (Submodule.Quotient.mk x) : HorizontalAlgebra R m) =
            GradedCompletion.component (HorizontalAlgebra.gradedPart R m) n
              (Finsupp.linearCombination R (magnus R m) x.val.coeff)) ∧
        ∀ D : ↥(HorizontalAlgebra.gradedPart R m n), e.symm D = diagramClass R m n D) ∧
    (∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module R V] (v : BraidGroup m → V),
      IsVassilievOn 1 n v →
      ∃ w : ↥(GradedCompletion (HorizontalAlgebra.gradedPart R m)) →ₗ[R] V,
        (∀ y : ↥(GradedCompletion (HorizontalAlgebra.gradedPart R m)),
          (∀ d ≤ n, GradedCompletion.component (HorizontalAlgebra.gradedPart R m) d y = 0) →
          w y = 0) ∧
        ∀ β : ↥(PureBraidGroup m), v β = w (magnus R m β)) ∧
    Function.Injective (magnus R m) ∧
    (∀ β γ : ↥(PureBraidGroup m), β ≠ γ →
      ∃ (n : ℕ) (v : BraidGroup m → R), IsVassilievOn 1 n v ∧ v β ≠ v γ) ∧
    (3 ≤ m → ∃ β γ : ↥(PureBraidGroup m), magnus R m (β * γ) ≠ magnus R m β * magnus R m γ) := by
  have _ := hm
  have hZ : IsUniversalVassiliev (magnus R m) := fun s hs => by
    obtain ⟨y, hy, hys⟩ := exists_subgroupIncl_eq_desingularize R hs
    exact ⟨y, hys.symm, fun d hd => mem_degreeGE.1 (magnusLin_mem_degreeGE R m hy) d hd,
      leading_eq_chordDiagram hs hys.symm⟩
  refine ⟨fun n => ?_, hZ, fun n x hx => ?_, fun n => exists_gradedEquiv_magnus R m n,
    fun n V _ _ v hv => ?_, magnus_injective R m,
    fun β γ h => exists_isVassilievOn_intCast_ne R m h, fun h => exists_magnus_mul_ne R m h⟩
  · rw [augmentationIdeal_pow_restrictScalars]
    exact span_singular_eq_augPow R m n
  · have hx' : x ∈ augPow R ↥(PureBraidGroup m) n := by
      rw [← augmentationIdeal_pow_restrictScalars]
      exact hx
    exact fun d hd => mem_degreeGE.1 (magnusLin_mem_degreeGE R m hx') d hd
  · obtain ⟨w, hw, hvw⟩ := hZ.exists_linearMap_of_isVassilievOn hv
    exact ⟨w, fun y hy => hw y (mem_degreeGE.2 fun d hd => hy d (Nat.lt_succ_iff.mp hd)), hvw⟩

end Braid
