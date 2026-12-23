/-
The proof of the classification of braided categories with the fusion rules of O(N) or Sp(N).
-/
import Canon.KazhdanWenzl.FusionClassification.Statements
import Canon.Lemmas.FurtherTheory.AssociatedFusion.Labels
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.OrthogonalOne
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RingModel
import Canon.Lemmas.StatementNotions.TubaWenzl.FiniteQuotient

/-!
# The classification of braided categories with the fusion rules of `O(N)` or `Sp(N)`, proved

* `TubaWenzl.fusion_category_classification_proved`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl

universe v u

namespace TubaWenzl

/-- **Classification of braided categories with the fusion rules of `O(N)` or `Sp(N)` fusion
categories** (Tuba and Wenzl).

Route: Tuba–Wenzl, Theorems 9.3 and 9.4 with the lists of Sections 6.2 and 7.7, and with tangles for
both groups: the vector representation of the quantum group of `𝔰𝔭_{2N}` satisfies the Kauffman
relations, so every associated category is a quotient of the Kauffman category
(`TubaWenzl.isAssociatedFusionCategory_iff`). The tangles give the parity
(`TubaWenzl.IsKauffmanQuotient.exists_parity`) and the order of `q ^ 2` the labels
(`TubaWenzl.IsAssociatedFusionCategory.exists_labelling`). In the second part the generator of the
given category is invertible if the kink value `r` is a sign. Then `C` is one of the two categories
with an invertible generator or the twist of one (`TubaWenzl.exists_orthogonalOne_model`), and these
belong to `O(1)` and, at order `2N + 1`, to `Sp(N)`
(`TubaWenzl.IsKauffmanQuotient.exists_isVectorFusionCategory_of_sq`). Otherwise the order of `q ^ 2`
gives a second bound, and a walk rule labels the quotient by the diagrams of the two bounds. So `C`
has these labels, and its eigenvalues are those of a reference category with the same bounds
(`TubaWenzl.IsKauffmanQuotient.exists_hasBoundModel`). As in Theorem 8.5, tangles then give all
endomorphisms of the tensor powers (`TubaWenzl.isKauffmanQuotient_of_reference`). Departure: this
makes `C`, or its twist along the parity, a quotient of the Kauffman category itself, where the
source recovers it from its monoidal algebra (Theorems 4.8 and 3.5). -/
theorem fusion_category_classification_proved :
    let parity : ∀ {A : Type u} [Category.{v} A] [Preadditive A] [MonoidalCategory A],
        A → Grading (Multiplicative (ZMod 2)) A → Prop :=
      fun {A} _ _ _ V γ => ∀ (W : A) (n : ℕ), Simple W →
        Nontrivial (W ⟶ BraidRep.tensorPow V n) → γ.component (Multiplicative.ofAdd (n : ZMod 2)) W
    ∀ (symplectic : Bool) (N : ℕ),
      (∀ (D : Type u) [Category.{v} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
        [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] (V : D) (q : ℂ),
          IsAssociatedFusionCategory symplectic N q V → IsOfFinOrder q ∧ IsFusion ℂ D ∧
            (symplectic = true → IsVectorFusionCategory .C N q V) ∧
            (symplectic = false → ∃ r : ℂ, (r = q ^ (N - 1) ∨ Odd N ∧ r = -q ^ (N - 1)) ∧
              IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹))) ∧
            (∃ (S : Set YoungDiagram) (X : YoungDiagram → D),
              S.Finite ∧ IsBoxRuleLabelling S X) ∧ ∃ γ, parity V γ) ∧
      ∀ (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
        [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [IsSemisimple C]
        [IsTensor ℂ C],
        (∃ (D₀ : Type u) (_ : Category.{v} D₀) (_ : Abelian D₀) (_ : Linear ℂ D₀)
          (_ : MonoidalCategory D₀) (_ : MonoidalPreadditive D₀) (_ : MonoidalLinear ℂ D₀)
          (_ : BraidedCategory D₀) (V₀ : D₀) (q₀ : ℂ),
            IsAssociatedFusionCategory symplectic N q₀ V₀ ∧ IsGrothendieckEquivalent D₀ C) →
        ∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D)
          (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
          (_ : BraidedCategory D) (V : D) (q : ℂ),
            IsAssociatedFusionCategory symplectic N q V ∧ IsGrothendieckEquivalent D C ∧
            (IsTensorEquivalent ℂ C D ∨
              ∃ (γ : Grading (Multiplicative (ZMod 2)) D) (ξ : ℂˣ) (hξ : ξ ^ 4 = 1),
                parity V γ ∧ (ξ : ℂ) ^ 2 = -1 ∧
                  IsTensorEquivalent ℂ C (ParityTwist γ ξ hξ).1) := by
  intro parity symplectic N
  constructor
  · intro D _ _ _ _ _ _ _ V q h
    have := h.isFusion
    obtain ⟨M, S, -, hS, X, hX, -⟩ := h.exists_labelling
    obtain ⟨-, hN, r, l, hl, -, hd, hG, hK⟩ := isAssociatedFusionCategory_iff.1 h
    refine ⟨h.isOfFinOrder, h.isFusion, ?_, ?_, ⟨S, X, hS, hX⟩,
      hK.exists_parity.imp fun _ h => h.2⟩
    · intro hs
      rcases hG with ⟨hs', -⟩ | ⟨-, hNl, rfl⟩
      · simp [hs] at hs'
      · exact (isVectorFusionCategory_iff_isKauffmanQuotient rfl).2
          ⟨hN, hl.eq_orderOf ▸ hNl, hd, hK⟩
    · intro hs
      rcases hG with ⟨-, -, hr⟩ | ⟨hs', -⟩
      · exact ⟨r, hr, hK⟩
      · simp [hs] at hs'
  intro C _ _ _ _ _ _ _ _ _ ⟨D₀, _, _, _, _, _, _, _, V₀, q₀, hA, hC⟩
  obtain ⟨_, hN, r, l, hl, hl1, hd, hG, hK⟩ := isAssociatedFusionCategory_iff.1 hA
  have hfin := GrothendieckRing.finite_simpleClasses ℂ D₀
  have hq₀ : q₀ ≠ 0 := hA.isOfFinOrder.isUnit.ne_zero
  by_cases hr : r ^ 2 = 1
  · -- the generator is invertible
    obtain ⟨i, hi⟩ := hC
    obtain ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, _, V, c, hc, hfinD, hDK, hiso, heq⟩ :=
      exists_orthogonalOne_model hq₀ hr hK i hi
    obtain ⟨q, h⟩ : ∃ q, IsAssociatedFusionCategory symplectic N q V := by
      rcases hG with ⟨rfl, hNl, hr1⟩ | ⟨rfl, -, -⟩
      · have h1 : (q₀ ^ 2) ^ (N - 1) = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]
          rcases hr1 with rfl | ⟨-, rfl⟩
          · exact hr
          · rwa [neg_sq] at hr
        obtain rfl : N = 1 := by
          have := Nat.eq_zero_of_dvd_of_lt (hl.dvd_of_pow_eq_one _ h1) (by omega)
          omega
        have hT : IsTensor ℂ D := (hDK (q₀ - q₀⁻¹)).isTensor hq₀ one_ne_zero
        have hD : IsFusion ℂ D :=
          { isMultifusion_of_finite_simpleClasses ℂ D hfinD with unit_end := hT.unit_end }
        have hd1 := loop_eq_one_of_sq (q := q₀) (sq_eq_one_iff.2 hc)
        refine ⟨q₀, isAssociatedFusionCategory_iff.2 ⟨hD, le_rfl, c, l, hl, hl1, ?_, Or.inl ⟨rfl,
          hNl, hc.imp (by simp) fun h => ⟨odd_one, by simpa using h⟩⟩, ?_⟩⟩ <;> rw [hd1]
        exacts [one_ne_zero, hDK _]
      · obtain ⟨q, -, hq⟩ := IsKauffmanQuotient.exists_isVectorFusionCategory_of_sq hN hc hDK
        exact ⟨q, hq.isAssociatedFusionCategory⟩
    exact ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, q, h, hiso, heq⟩
  have hb : Bound (!symplectic) l N q₀ r := by
    rcases hG with ⟨rfl, hNl, hr1⟩ | ⟨rfl, hNl, hr1⟩
    · refine ⟨lt_of_le_of_ne hN fun e => hr ?_, hNl, hr1⟩
      subst e
      rcases hr1 with rfl | ⟨-, rfl⟩ <;> simp
    · exact ⟨lt_of_le_of_ne hNl fun e => hr (sq_eq_one_of_order (hl.eq_orderOf ▸ e.symm) hr1),
        hr1⟩
  obtain ⟨-, -, D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, _, V, q, r', l', hl', hb', -, hd', hK', hiso, heq⟩ :=
    hK.exists_hasBoundModel hN hl hb hd hfin hC
  have hfinD : (GrothendieckRing.simpleClasses D).Finite := by
    obtain ⟨i, hi⟩ := hC
    obtain ⟨j, hj⟩ := hiso
    exact Set.Finite.of_finite_image (hj.trans hi.symm ▸ hfin.image i) j.injective.injOn
  have h := StatementNotions.isAssociatedFusionCategory_of_bound hN hl' hb' hd' hK' hfinD
  rw [Bool.not_not] at h
  exact ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, q, h, hiso, heq⟩

end TubaWenzl
