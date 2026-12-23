import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Dimension
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Truncation
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalCospan

/-!
# The double cosets of the unipotent radical on two charts are presented

A high truncation of a positively graded group is the whole group, so on a two-chart covering,
twisted by a point of the torus, the double cosets of the radical of a Borel subgroup of a
connected reductive group are presented, in the dimension given by the sum over the positive
roots of `h¹ - h⁰` of their lines. Its dimension is the number of positive roots.

## Main results

* `HopfAlgebra.BorelTorus.presented_radicalCospan`: the presentation.
* `HopfAlgebra.BorelTorus.ringKrullDim_radical`: the dimension of the radical.
-/

noncomputable section

open CategoryTheory TensorProduct BunUnipotent

universe u v w

namespace PositiveGradedBialgebra.Generators

open HopfAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜]
  {I : Type v} [Finite I] (G : Generators (k := k) 𝒜 I) (hA : IsPositiveGrading deg 𝒜)

/-- A truncation above every coordinate, as an extension of the group by nothing. -/
def topExtension (m : ℕ) (hm : ∀ i, deg (G.degree i) ≤ m) :
    VectorExtension (pointsFunctor k H) (G.truncation hA m) (Fin 0 → k) where
  proj :=
    { app := fun A => GrpCat.ofHom (G.toTruncation hA m A)
      naturality := fun A B f => GrpCat.hom_ext (MonoidHom.ext fun g => rfl) }
  incl _ _ := 1
  incl_add _ _ _ := (one_mul _).symm
  incl_injective A x y _ := by
    have h : ∀ z : A ⊗[k] (Fin 0 → k), z = 0 := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul a v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [h x, h y]
  map_incl _ _ := map_one _
  proj_surjective A := G.toTruncation_surjective hA m A
  proj_eq_one_iff A g := by
    refine ⟨fun h => ⟨0, ((G.toTruncation_bijective hA m hm A).1 ?_).symm⟩, ?_⟩
    · exact h.trans (map_one _).symm
    · rintro ⟨_, rfl⟩
      exact map_one _
  commute _ _ _ := (one_mul _).trans (mul_one _).symm

end PositiveGradedBialgebra.Generators

namespace HopfAlgebra.BorelTorus

open PositiveGradedBialgebra

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (P : BorelTorus k H X) [P.radical.IsHopfIdeal k] (hH : IsReductive k H)

include hH in
/-- The unipotent radical has generators in the positive roots. -/
theorem exists_generators_radical [DecidableEq X] : ∃ (deg : X →+ ℤ) (I : Type u) (_ : Fintype I)
    (G : Generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading I),
    IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading ∧
      (∀ i, G.degree i ∈ P.positiveRoots) := by
  obtain ⟨deg, hA, -, -, h0⟩ := P.exists_isPositiveGrading_radical hH
  obtain ⟨I, ⟨G⟩⟩ := exists_generators
    (CharacterAction.conjugation P.isNormalised_radical).grading
  have : Algebra.FiniteType k (H ⧸ P.radical) :=
    .of_surjective (Ideal.Quotient.mkₐ k P.radical) (Ideal.Quotient.mkₐ_surjective k P.radical)
  have : Finite I := G.finite hA
  refine ⟨deg, I, Fintype.ofFinite I, G, hA, fun i => ?_⟩
  by_contra hi
  have h := G.finrank_degreeDerivations hA (G.degree i)
  rw [h0 _ hi, finrank_bot] at h
  have : Nonempty {j : I // G.degree j = G.degree i} := ⟨⟨i, rfl⟩⟩
  exact Nat.card_pos.ne h

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Truncations carry the twist of the radical to their twists. -/
theorem proj_radicalTwist [DecidableEq X] {deg : X →+ ℤ} {I : Type v} [Finite I]
    (G : Generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading I)
    (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
    {R : CommAlgCat.{u} k} (t : Multiplicative X →* R) (m : ℕ) (hm : ∀ i, deg (G.degree i) ≤ m)
    (A : CommAlgCat.{u} k) (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A)) :
    (G.topExtension hA m hm).proj.app _ ((P.radicalTwist t).app A g) =
      (G.twist hA t m).app A ((G.topExtension hA m hm).proj.app _ g) := by
  refine Eq.trans ?_ (G.twist_toTruncation hA t m A g).symm
  exact congrArg (G.toTruncation hA m _)
    ((CharacterAction.conjugation P.isNormalised_radical).act_eq_scale G hA
      (chartCharacter t A) g)

include hH in
/-- **The double cosets of the radical on two charts are presented**, in the dimension given by
the sum over the positive roots of `h¹ - h⁰` of their lines. -/
theorem presented_radicalCospan {R₀ R₁ R : CommAlgCat.{u} k} (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R)
    (t : Multiplicative X →* R)
    (hker : ∀ α ∈ P.positiveRoots,
      FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁ (t (Multiplicative.ofAdd α)))))
    (hcoker : ∀ α ∈ P.positiveRoots,
      FiniteDimensional k (R ⧸ LinearMap.range (lineDifference a₀ a₁ (t (Multiplicative.ofAdd α)))))
    (d : X → ℤ) (hd : ∀ α ∈ P.positiveRoots, d α =
      (Module.finrank k (R ⧸ LinearMap.range
          (lineDifference a₀ a₁ (t (Multiplicative.ofAdd α)))) : ℤ) -
        Module.finrank k (LinearMap.ker (lineDifference a₀ a₁ (t (Multiplicative.ofAdd α))))) :
    (P.radicalCospan a₀ a₁ t).Presented (∑ᶠ α ∈ P.positiveRoots, d α) := by
  classical
  obtain ⟨deg, I, _, G, hA, hmem⟩ := P.exists_generators_radical hH
  have := fun i => hker _ (hmem i)
  have := fun i => hcoker _ (hmem i)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i, deg (G.degree i) ≤ (m : ℤ) :=
    ⟨Finset.univ.sup fun i => (deg (G.degree i)).toNat, fun i =>
      (Int.self_le_toNat _).trans (Int.ofNat_le.mpr
        (Finset.le_sup (f := fun i => (deg (G.degree i)).toNat) (Finset.mem_univ i)))⟩
  have ht : ∀ (A : CommAlgCat.{u} k) (y : Fin 0 → R ⊗[k] A),
      (P.radicalTwist t).app A ((G.topExtension hA m hm).inclCoord
        (A := (chartFunctor R).obj A) y) = (G.topExtension hA m hm).inclCoord
        (A := (chartFunctor R).obj A) fun i => ((0 : Fin 0 → R) i ⊗ₜ[k] (1 : A)) * y i :=
    fun _ _ => map_one _
  have : ∀ i : Fin 0, FiniteDimensional k
      (LinearMap.ker (lineDifference a₀ a₁ ((0 : Fin 0 → R) i))) := fun i => i.elim0
  have : ∀ i : Fin 0, FiniteDimensional k
      (R ⧸ LinearMap.range (lineDifference a₀ a₁ ((0 : Fin 0 → R) i))) := fun i => i.elim0
  have h := presented_chartCospan (G.topExtension hA m hm) a₀ a₁ (P.radicalTwist t)
    (G.twist hA t m) (P.proj_radicalTwist G hA t m hm) 0 ht (G.presented_truncation hA t a₀ a₁ m)
  convert h using 1
  · rfl
  rw [Fintype.sum_empty, add_zero,
    Finset.filter_true_of_mem fun i _ => hm i, ← P.sum_degree_eq_finsum_positiveRoots hH hA G d]
  exact Finset.sum_congr rfl fun i _ => hd _ (hmem i)

include hH in
/-- The dimension of the unipotent radical is the number of positive roots. -/
theorem ringKrullDim_radical :
    ringKrullDim (H ⧸ P.radical) = Nat.card P.positiveRoots := by
  classical
  obtain ⟨deg, I, _, G, hA, hmem⟩ := P.exists_generators_radical hH
  have hsum := P.sum_degree_eq_finsum_positiveRoots hH hA G fun _ => (1 : ℕ)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  rw [G.ringKrullDim_eq hA, Nat.card_eq_fintype_card, hsum]
  have hfin : P.positiveRoots.Finite := (Set.finite_range G.degree).subset fun α hα => by
    obtain ⟨-, -, -, h1, -⟩ := P.exists_isPositiveGrading_radical hH
    have h := G.finrank_degreeDerivations hA α
    rw [h1 α hα] at h
    obtain ⟨⟨i, hi⟩⟩ := (Nat.card_ne_zero.mp (by omega :
      Nat.card {i : I // G.degree i = α} ≠ 0)).1
    exact ⟨i, hi⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, smul_eq_mul, mul_one,
    ← Nat.card_eq_card_finite_toFinset hfin]

end HopfAlgebra.BorelTorus
