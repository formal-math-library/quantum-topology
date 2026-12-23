/-
The mapping class group of genus two acts on the genus two spherical DAHA.
-/
import Canon.Bridge.Proofs.DAHA.GenusTwo.HexagonCurves
import Canon.Bridge.Proofs.Surface.GenusTwo.TwistAction
import Canon.DAHA.GenusTwo.Statements
import Canon.Lemmas.DAHA.GenusTwo.Generic
import Canon.Lemmas.DAHA.GenusTwo.TwistFamily
import Canon.Lemmas.DAHA.GenusTwo.TwistRelations

/-!
# The action of the mapping class group of genus two

The twists of the six loops satisfy the relations of six points, and the mapping class group of a
surface of genus two has no others besides the hyperelliptic class, so it acts.
-/

open scoped Manifold ContDiff

noncomputable section

namespace GenusTwoDAHA

/-- Six elements with the relations of the hexagon of loops are the images of the six twists of a
standard system under exactly one homomorphism. -/
theorem IsStandardLoopSystem.existsUnique_hom {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    {Sg : Surface.ClosedOriented S 2} {C : Loop → Set S} (hC : IsStandardLoopSystem Sg C)
    {t : Loop → Surface.Mod Sg.orientation (∅ : Set S)}
    (ht : ∀ l, Surface.IsPositiveDehnTwist Sg.orientation ∅ (C l) (t l)) {G : Type*} [Group G]
    (τ : Loop → G)
    (hcomm : ∀ i j, ¬ HexAdjacent i j → Commute (τ (hexLoop i)) (τ (hexLoop j)))
    (hbraid : ∀ i j, HexAdjacent i j → τ (hexLoop i) * τ (hexLoop j) * τ (hexLoop i) =
      τ (hexLoop j) * τ (hexLoop i) * τ (hexLoop j))
    (hfull : (τ (.A 0) * τ (.B 2) * τ (.A 1) * τ (.B 0) * τ (.A 2)) ^ 6 = 1)
    (hrev : τ (.A 2) * τ (.B 0) * τ (.A 1) * τ (.B 2) * τ (.A 0) *
      (τ (.A 0) * τ (.B 2) * τ (.A 1) * τ (.B 0) * τ (.A 2)) = 1)
    (hrot : τ (.A 0) * τ (.B 2) * τ (.A 1) * τ (.B 0) * τ (.A 2) * τ (.A 2) =
      τ (.B 1) * (τ (.A 0) * τ (.B 2) * τ (.A 1) * τ (.B 0) * τ (.A 2))) :
    ∃! ρ : Surface.Mod Sg.orientation (∅ : Set S) →* G, ∀ l, ρ (t l) = τ l := by
  obtain ⟨T, e, b, ts, eps, c, H, hT, hc, hb, he⟩ := hC.exists_plumbed_twists ht
  have hy : SphereBraid.IsSixPoint fun i : ℕ => (τ (hexLoop (i : ZMod 6)))⁻¹ := by
    refine ⟨fun i j h₁ h₂ h₃ => ?_, fun i h₁ h₂ => ?_, ?_, ?_⟩
    · refine (Commute.inv_inv (hcomm _ _ ?_)).eq
      have := (by decide : ∀ i j : Fin 6, i.val + 2 ≤ j.val → 1 ≤ i.val →
        ¬ HexAdjacent ((i.val : ℕ) : ZMod 6) ((j.val : ℕ) : ZMod 6)) ⟨i, by omega⟩ ⟨j, by omega⟩
      exact this h₂ h₁
    · have hadj : HexAdjacent (i : ZMod 6) ((i + 1 : ℕ) : ZMod 6) :=
        (by decide : ∀ i : Fin 5, HexAdjacent ((i.val : ℕ) : ZMod 6) ((i.val + 1 : ℕ) : ZMod 6))
          ⟨i, by omega⟩
      have := congrArg (fun z => z⁻¹) (hbraid _ _ hadj)
      simpa only [mul_inv_rev, mul_assoc] using this
    · refine inv_injective ?_
      simp only [mul_inv_rev, inv_inv, inv_one, ← mul_assoc]
      simp only [← mul_assoc] at hrev
      exact hrev
    · have hQ := eq_inv_of_mul_eq_one_right hrev
      simp only [mul_inv_rev, ← mul_assoc] at hQ
      exact (congrArg (fun z => z ^ 6) hQ).symm.trans hfull
  obtain ⟨ρ, hρ, huniq⟩ := H.existsUnique_hom hc hb hT e (fun i => t (hexLoop (i : ZMod 6))) he
    (hC.closure_positiveTwists_eq_top ht) (fun i => τ (hexLoop (i : ZMod 6))) hy hrev hrot
  refine ⟨ρ, fun l => ?_, fun ρ' hρ' => huniq ρ' fun i _ => hρ' _⟩
  have := hρ (hexIndex l).val (Nat.le_of_lt_succ (hexIndex l).val_lt)
  rwa [ZMod.natCast_zmod_val, hexLoop_hexIndex] at this

/-- The mapping class group of a closed surface of genus two acts on the genus two spherical
DAHA.

Route: as published up to the presentation. The Macdonald elements are eigenvectors of the A
operators (`knotOperator_A_macdonaldElement`), so that the twists of the A loops are conjugations by
Gaussian operators (`twistA_eq_conj`), and those of the B loops are their transports. The lemmas on
their action on the generators and on the relations of the knot operators are
`isHexagonTwist_loopTwist`, and the proposition on the rotation is `IsHexagonTwist.rotation_apply`.
Departure: no presentation of the mapping class group is cited. The twists of a standard system
generate the group (`IsStandardLoopSystem.closure_positiveTwists_eq_top`) and are those of six
plumbed bands (`exists_plumbed_twists`), whose action on the fundamental group, seen in the orbifold
group of the sphere with six cone points, shows that they have only the relations of six points
(`IsPlumbed.lift_eq_one`). -/
theorem exists_twistAutomorphisms_and_mappingClassGroup_action_proved :
    ∃ Ψ : (Fin 3 → ℤ) → symmetricPolynomials (ParameterField ℚ),
      IsMacdonaldFamily (qFourth ℚ) (tFourth ℚ) (fun j => (Ψ j : RatFun (ParameterField ℚ))) ∧
      LinearIndependent (ParameterField ℚ) (fun j : {j // IsAdmissible j} => Ψ j) ∧
      Submodule.span (ParameterField ℚ) (Set.range Ψ) = ⊤ ∧
      (∀ j, IsAdmissible j → ∀ k : Fin 3,
        knotOperator (qFourth ℚ) (tFourth ℚ) (.A k) (Ψ j) =
          ((qFourth ℚ : ParameterField ℚ) ^ (2 * j k) *
              (tFourth ℚ : ParameterField ℚ) ^ (2 : ℤ) +
            (qFourth ℚ : ParameterField ℚ) ^ (-(2 * j k)) *
              (tFourth ℚ : ParameterField ℚ) ^ (-2 : ℤ)) •
            (Ψ j : RatFun (ParameterField ℚ))) ∧
      ∃ τ : Loop → (sphericalDAHA (qFourth ℚ) (tFourth ℚ) ≃ₐ[ParameterField ℚ]
          sphericalDAHA (qFourth ℚ) (tFourth ℚ)),
        IsTwistFamily (qFourth ℚ) (tFourth ℚ) τ ∧
        (∀ k : Fin 3, ∃ G : symmetricPolynomials (ParameterField ℚ) ≃ₗ[ParameterField ℚ]
            symmetricPolynomials (ParameterField ℚ),
          (∀ j, IsAdmissible j → G (Ψ j) =
            ((qFourth ℚ : ParameterField ℚ) ^ (j k * j k) *
              (tFourth ℚ : ParameterField ℚ) ^ (2 * j k)) •
              Ψ j) ∧
          ∀ a, (τ (.A k) a :
              Module.End (ParameterField ℚ) (symmetricPolynomials (ParameterField ℚ))) =
            G.symm.toLinearMap ∘ₗ
              (a : Module.End (ParameterField ℚ) (symmetricPolynomials (ParameterField ℚ))) ∘ₗ
                G.toLinearMap) ∧
        (∀ i k : Fin 3, Commute (τ (.A i)) (τ (.A k)) ∧ Commute (τ (.B i)) (τ (.B k))) ∧
        (∀ k : Fin 3, Commute (τ (.A k)) (τ (.B k))) ∧
        (∀ i k : Fin 3, i ≠ k →
          τ (.A i) * τ (.B k) * τ (.A i) = τ (.B k) * τ (.A i) * τ (.B k)) ∧
        (τ (.A 0) * τ (.B 2) * τ (.A 1) * τ (.B 0) * τ (.A 2)) ^ 6 = 1 ∧
        ((τ (.A 2) * τ (.B 0) * τ (.A 1) * τ (.B 2) * τ (.A 0)) *
          (τ (.A 0) * τ (.B 2) * τ (.A 1) * τ (.B 0) * τ (.A 2))) ^ 2 = 1 ∧
        (∀ l : Loop, Commute ((τ (.A 2) * τ (.B 0) * τ (.A 1) * τ (.B 2) * τ (.A 0)) *
          (τ (.A 0) * τ (.B 2) * τ (.A 1) * τ (.B 0) * τ (.A 2))) (τ l)) ∧
        (τ (.A 0) * τ (.B 2) * τ (.A 1)) ^ 4 = τ (.A 2) ^ 2 ∧
        ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
          [IsManifold (𝓡 2) ∞ S] [T2Space S] (Sg : Surface.ClosedOriented S 2)
          (C : Loop → Set S), IsStandardLoopSystem Sg C →
          ∀ t : Loop → Surface.Mod Sg.orientation (∅ : Set S),
            (∀ l, Surface.IsPositiveDehnTwist Sg.orientation ∅ (C l) (t l)) →
            Subgroup.closure {t (.A 0), t (.B 2), t (.A 1), t (.B 0), t (.A 2)} = ⊤ ∧
            ∃! ρ : Surface.Mod Sg.orientation (∅ : Set S) →*
                (sphericalDAHA (qFourth ℚ) (tFourth ℚ) ≃ₐ[ParameterField ℚ]
                  sphericalDAHA (qFourth ℚ) (tFourth ℚ)),
              ∀ l, ρ (t l) = τ l := by
  have h := isGeneric_parameters
  have hcb := loopTwist_commute_braid (u := qFourth ℚ) (w := tFourth ℚ) h
  have hrel := loopTwist_relations (u := qFourth ℚ) (w := tFourth ℚ) h
  refine ⟨macdonaldElement (qFourth ℚ) (tFourth ℚ), ?_⟩
  refine ⟨isMacdonaldFamily_macdonaldElement h qtBracket_parameters_neg_one_two, ?_⟩
  refine ⟨linearIndependent_macdonaldElement h, ?_⟩
  refine ⟨span_macdonaldElement h, ?_⟩
  refine ⟨fun j hj k => knotOperator_A_macdonaldElement h hj k, ?_⟩
  refine ⟨loopTwist h, isTwistFamily_loopTwist h qtBracket_parameters_neg_one_two, ?_⟩
  refine ⟨fun k => ⟨gaussianOperator h k,
    fun j hj => gaussianOperator_macdonaldElement h hj k, fun a => twistA_eq_conj h k a⟩, ?_⟩
  refine ⟨hcb.1, hcb.2.1, hcb.2.2, hrel.1, ?_⟩
  refine ⟨(congrArg (fun z => z ^ 2) hrel.2.1).trans (one_pow 2), ?_⟩
  refine ⟨fun l => Eq.subst (motive := fun z => Commute z (loopTwist h l)) hrel.2.1.symm
    (Commute.one_left _), hrel.2.2.1, ?_⟩
  have K := isHexagonTwist_loopTwist h
  exact fun S _ _ _ _ Sg C hC t ht => ⟨hC.closure_positiveTwists_eq_top ht,
    hC.existsUnique_hom ht (loopTwist h) (fun i j hij => K.commute hij)
      (fun i j hij => K.braid hij) hrel.1 hrel.2.1 hrel.2.2.2⟩

end GenusTwoDAHA
