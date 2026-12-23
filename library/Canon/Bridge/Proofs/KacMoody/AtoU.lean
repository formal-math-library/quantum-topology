/-
Shifted words of Rouquier's algebra and of the 2-category of Khovanov and Lauda.
-/
import Canon.Bridge.Proofs.KacMoody.ColourExhaustion
import Canon.Bridge.Proofs.KTheory.StrictIso
import Canon.KacMoody.TwoCategory.Proofs
import Canon.Lemmas.KacMoody.StandardDatum
import Canon.Lemmas.KacMoody.Spanning.Datum

/-!
# Shifted words of Rouquier's algebra and of the 2-category of Khovanov and Lauda

Brundan's isomorphism gives equivalences of the categories
of shifted 1-morphisms that send a shifted word to the same shifted word and commute with shifts.

## Main statements

* `KacMoody.exists_shiftedHom_equivalence_U`: the equivalences.
-/

universe u v w

noncomputable section

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory QuantumGroup

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {C : CartanDatum I} {α : I → X}
  {h : I → X →+ ℤ} {k : Type w} [Field k]

/-- The matrix of Khovanov and Lauda gives a graded datum. -/
theorem isGradedDatum_standardDatum (hα : ∀ i j, h i (α j) = C.cartan i j) :
    IsGradedDatum C α h k (standardDatum k C) :=
  ⟨hα, fun _ => if_pos rfl, Fact.out⟩

/-- Strict pseudofunctors send composites to composites, up to equalities of objects. -/
theorem heq_map_comp {B D : Type*} [Bicategory B] [Bicategory D] (Φ : StrictPseudofunctor B D)
    {a b c : B} {a' b' c' : D} (ha : Φ.obj a = a') (hb : Φ.obj b = b') (hc : Φ.obj c = c')
    (f : a ⟶ b) (g : b ⟶ c) (f' : a' ⟶ b') (g' : b' ⟶ c') (hf : HEq (Φ.map f) f')
    (hg : HEq (Φ.map g) g') : HEq (Φ.map (f ≫ g)) (f' ≫ g') := by
  subst ha hb hc
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact heq_of_eq (Φ.map_comp f g)

/-- Strict pseudofunctors send identities to identities, up to an equality of objects. -/
theorem heq_map_id {B D : Type*} [Bicategory B] [Bicategory D] (Φ : StrictPseudofunctor B D)
    {a : B} {a' : D} (ha : Φ.obj a = a') : HEq (Φ.map (𝟙 a)) (𝟙 a') := by
  subst ha
  exact heq_of_eq (Φ.map_id a)

/-- Bubble parameters compatible with a matrix whose leading coefficients are units are those
of these units. -/
theorem exists_scalars_of_isBubbleCompatible {Q : I → I → MvPolynomial (Fin 2) k}
    {c : X → I → kˣ} [hc : Fact (IsBubbleCompatible α h Q c)]
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hunit : ∀ i j, i ≠ j →
      IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat))) :
    ∃ t : I → I → kˣ, (∀ i, t i i = 1) ∧
      (∀ i j, i ≠ j →
        (Q i j).coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) = (t i j : k)) ∧
      ∀ lam i j, c (lam + α j) i = t i j * c lam i := by
  classical
  refine ⟨fun i j => if hij : i = j then 1 else (hunit i j hij).unit, fun i => dif_pos rfl,
    fun i j hij => by simp only [dif_neg hij, IsUnit.unit_spec], fun lam i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceDIte, one_mul, hc.out.1]
  · simp only [dif_neg hij]
    refine Units.ext ?_
    rw [Units.val_mul, IsUnit.unit_spec, hc.out.2 lam i j hij, hα]

/-- Brundan's isomorphism gives equivalences of the categories of shifted 1-morphisms that fix
shifted words. -/
theorem exists_shiftedHom_equivalence_U {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
    [Fact (IsBubbleCompatible α h Q c)] (H : IsGradedDatum C α h k Q)
    (hsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hunit : ∀ i j, i ≠ j →
      IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat))) (lam mu : X) :
    letI := U.grading k α h Q c C H.coroot_root H.diag H.weighted
    letI := H.grading
    ∃ (K : ShiftedHom H lam mu ⥤
        ((Shifted.mk (U.obj k α h Q c lam) :
          Shifted (U k α h Q c)) ⟶
            Shifted.mk (U.obj k α h Q c mu))) (_ : K.Additive),
      K.IsEquivalence ∧ SplitGrothendieck.CommutesWithShift K ∧ ∀ (w : List (Letter I))
          (hw : wordAct (act α) w lam = mu) (t : ℤ),
        K.obj (Shifted.Hom.mk (homMk w hw) t) =
          Shifted.shift (show (U.obj k α h Q c lam ⟶
            U.obj k α h Q c mu) from homMk w hw) t := by
  obtain ⟨t, ht₁, ht, hc⟩ := exists_scalars_of_isBubbleCompatible (c := c) H.coroot_root hunit
  obtain ⟨Φ, hiso, hlin, hdeg, hobj, hEF, -, -⟩ :=
    exists_strictPseudofunctor_bijective_proved C α h H.coroot_root k Q H.diag hsymm H.weighted t
      ht ht₁ c hc
  let := A.grading k α h Q C H.coroot_root H.diag H.weighted
  let := U.grading k α h Q c C H.coroot_root H.diag H.weighted
  obtain ⟨K, hK, hKe, hKs, hKobj⟩ := Φ.exists_shiftedFunctor hiso
    (fun a b f g η θ => by simpa using hlin a b f g 1 η θ) hdeg
    (A.obj k α h Q lam) (A.obj k α h Q mu) _ _ (hobj lam)
    (hobj mu)
  refine ⟨K, hK, hKe, hKs, fun w hw t => hKobj _ t _ ?_⟩
  clear hKobj hKs hKe hK K
  induction w generalizing mu with
  | nil =>
    obtain rfl : lam = mu := hw
    exact heq_map_id Φ (hobj lam)
  | cons l w ih =>
    obtain rfl : act α l (wordAct (act α) w lam) = mu := hw
    refine heq_map_comp Φ (a := A.obj k α h Q lam)
      (b := A.obj k α h Q (wordAct (act α) w lam))
      (c := A.obj k α h Q (act α l (wordAct (act α) w lam)))
      (hobj _) (hobj _) (hobj _) ⟨w, rfl⟩ ⟨[l], rfl⟩ ⟨w, rfl⟩ ⟨[l], rfl⟩ (ih _ rfl) ?_
    obtain ⟨e, i⟩ := l
    have hE : ∀ (μ ν : X) (hw : μ + α i = ν),
        HEq (Φ.map (A.E k α h Q i μ ν hw))
          (U.E k α h Q c i μ ν hw) := by
      rintro μ _ rfl
      exact (hEF i μ).1
    have hF : ∀ (μ ν : X) (hw : μ - α i = ν),
        HEq (Φ.map (A.F k α h Q i μ ν hw))
          (U.F k α h Q c i μ ν hw) := by
      rintro μ _ rfl
      exact (hEF i μ).2.1
    rcases Int.units_eq_one_or e with rfl | rfl
    · exact hE _ _ (by simp [act])
    · exact hF _ _ (by simp [act, sub_eq_add_neg])

end KacMoody
