/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FoundationalLemmas.SuspensionSquare.ShiftEquivalence
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.NaturalShifts

/-!
# The suspension of a localisation of complexes

A complex, the cone of its identity and its translate give a suspension square in every stable
infinity-category that is a localisation of the complexes at the quasi-isomorphisms, naturally in
the complex.  So suspension is there the translate of complexes, and loops are the inverse
translate.

See more: Lurie, *Higher algebra*, Sections 1.1.2 and 1.3.5.

## Main results

* `InfinityCat.areNaturallyEquivalent_suspensionTarget`: families of suspension squares.
* `InfinityCat.DerivedHo.areNaturallyEquivalent_comp_suspension`: suspension is the translate.
* `InfinityCat.DerivedHo.areNaturallyEquivalent_comp_pow`: composites of suspensions and loops.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat InfinityFoundations InfinityCat.DerivedHo
  FoundationalLemmas.SuspensionSquare CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- The last corner of a family of suspension squares is the suspension of the first one. -/
theorem areNaturallyEquivalent_suspensionTarget {C X : SSet.{u}} (hC : IsStableCategory C)
    {S L : C ⟶ C} (h : AreShiftFunctors C S L) (Z : X ⟶ (suspensionDiagrams C : SSet.{u})) :
    AreNaturallyEquivalent ((Z ≫ suspensionSource C) ≫ S) (Z ≫ suspensionTarget C) := by
  obtain ⟨⟨s, hs₀, hs₁⟩, -⟩ := h
  have e := ((areNaturallyEquivalent_comp_section
    (isEquivalence_suspensionFirstCorner_of_stable hC) hs₀).comp_right
      (suspensionTarget C)).comp_left Z
  rw [Category.id_comp] at e
  have h₁ : ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0)) ≫ s ≫
      suspensionTarget C = suspensionSource C ≫ S := by
    rw [← hs₁]
    rfl
  rw [Category.assoc, h₁, ← Category.assoc] at e
  exact e

end InfinityCat

namespace InfinityCat.DerivedHo

attribute [local instance 2000] Preorder.smallCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  {C : SSet.{max u v}} (hC : IsStableCategory C) {L : nerve (CochainComplex A ℤ) ⟶ C}
  (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) L)
  {S Λ : End C} (h : AreShiftFunctors C S Λ)

include hC hL h

/-- **The suspension of a localisation of complexes is the translate of complexes.** -/
theorem areNaturallyEquivalent_comp_suspension :
    AreNaturallyEquivalent (L ≫ S) (nerveMap (shiftFunctor (CochainComplex A ℤ) (1 : ℤ)) ≫ L) := by
  have := hC.quasicategory
  have := quasicategory_derivedInfinityCategory A
  obtain ⟨R, η, hη, hq⟩ := exists_fibrantReplacement.{w} A
  obtain ⟨T, hT, hTL⟩ := exists_isEquivalence_of_isLocalizationAt hq hL
  have hTL := areNaturallyEquivalent_of_natEquiv hTL
  let q := nerveMap R ≫ derivedOfFibrant A
  obtain ⟨Z, hZ⟩ := SatakeTheory.StableHomotopy.exists_suspensionFamily
    (CoherentNerve.squareFamily (coneSquare A) ≫ q) fun x => by
      rw [← Category.assoc, CoherentNerve.const_squareFamily]
      exact coneSquare_mem hη _
  have hcorner (i) : Z ≫ (suspensionDiagrams _).ι ≫ evalAt _ (unitSquareVertex i i) =
      nerveMap ((coneSquare A).obj (i, i)) ≫ q := by
    rw [hZ, ← Category.assoc, CoherentNerve.squareFamily_corner]
  have hp : SSet.PreservesSmallColimits.{max u v} T := hT.preservesSmallColimits
  let M := suspensionDiagramsMap (F := T)
    ((preservesSmallColimits_iff T).1 hp (Λ[2, 0] : SSet.{max u v}) fun _ => inferInstance)
    fun x hx => isZeroVertex_app_of_preservesSmallColimits hp hC.exists_zero hx
  have h₀ : (Z ≫ M) ≫ suspensionSource C = q ≫ T := by
    rw [Category.assoc, suspensionDiagramsMap_source, ← Category.assoc]
    exact congrArg (· ≫ T) (hcorner 0)
  have h₁ : (Z ≫ M) ≫ suspensionTarget C =
      nerveMap (shiftFunctor (CochainComplex A ℤ) (1 : ℤ)) ≫ q ≫ T := by
    rw [Category.assoc, suspensionDiagramsMap_target, ← Category.assoc]
    exact (congrArg (· ≫ T) (hcorner 1)).trans (Category.assoc _ _ _)
  have e := areNaturallyEquivalent_suspensionTarget hC h (Z ≫ M)
  rw [h₀, h₁] at e
  exact (hTL.comp_right S).symm.trans (e.trans (hTL.comp_left _))

omit hC h [IsGrothendieckAbelian.{w} A] in
/-- The translate by zero is the identity. -/
theorem areNaturallyEquivalent_translate_zero [Quasicategory C] :
    AreNaturallyEquivalent (nerveMap (shiftFunctor (CochainComplex A ℤ) (0 : ℤ)) ≫ L) L :=
  areNaturallyEquivalent_of_natEquiv (natEquiv_nerveMap_comp_of_app (G := 𝟭 _) hL.1
    (shiftFunctorZero (CochainComplex A ℤ) ℤ).hom fun K =>
      (inferInstance : QuasiIso ((shiftFunctorZero (CochainComplex A ℤ) ℤ).hom.app K)))

omit hC h [IsGrothendieckAbelian.{w} A] in
/-- The translate by a sum is a composite. -/
theorem areNaturallyEquivalent_translate_add [Quasicategory C] (a b : ℤ) :
    AreNaturallyEquivalent (nerveMap (shiftFunctor (CochainComplex A ℤ) (a + b)) ≫ L)
      (nerveMap (shiftFunctor (CochainComplex A ℤ) a) ≫
        nerveMap (shiftFunctor (CochainComplex A ℤ) b) ≫ L) :=
  areNaturallyEquivalent_of_natEquiv (natEquiv_nerveMap_comp_of_app
    (G := shiftFunctor _ a ⋙ shiftFunctor _ b) hL.1
      (shiftFunctorAdd (CochainComplex A ℤ) a b).hom fun K =>
        (inferInstance : QuasiIso ((shiftFunctorAdd (CochainComplex A ℤ) a b).hom.app K)))

/-- **Loops of a localisation of complexes are the inverse translate of complexes.** -/
theorem areNaturallyEquivalent_comp_loop :
    AreNaturallyEquivalent (L ≫ Λ)
      (nerveMap (shiftFunctor (CochainComplex A ℤ) (-1 : ℤ)) ≫ L) := by
  have := hC.quasicategory
  let N := nerveMap (shiftFunctor (CochainComplex A ℤ) (-1 : ℤ))
  have e : AreNaturallyEquivalent (N ≫ L ≫ S) L :=
    ((areNaturallyEquivalent_comp_suspension hC hL h).comp_left N).trans
      ((areNaturallyEquivalent_translate_add hL (-1) 1).symm.trans
        (areNaturallyEquivalent_translate_zero hL))
  have e' := (areNaturallyEquivalent_suspension_loop hC h).comp_left (N ≫ L)
  rw [Category.comp_id] at e'
  refine (e.comp_right Λ).symm.trans ?_
  simpa only [Category.assoc] using e'

/-- **A composite of suspensions and loops of a localisation of complexes is a translate.** -/
theorem areNaturallyEquivalent_comp_pow (m k : ℕ) :
    AreNaturallyEquivalent (L ≫ (S ^ m) ≫ (Λ ^ k))
      (nerveMap (shiftFunctor (CochainComplex A ℤ) ((m : ℤ) - k)) ≫ L) := by
  have := hC.quasicategory
  have hadd {F G : C ⟶ C} {a b : ℤ} (hF : AreNaturallyEquivalent (L ≫ F)
      (nerveMap (shiftFunctor (CochainComplex A ℤ) a) ≫ L)) (hG : AreNaturallyEquivalent (L ≫ G)
      (nerveMap (shiftFunctor (CochainComplex A ℤ) b) ≫ L)) : AreNaturallyEquivalent (L ≫ F ≫ G)
      (nerveMap (shiftFunctor (CochainComplex A ℤ) (a + b)) ≫ L) := by
    have e := (hF.comp_right G).trans (by simpa only [Category.assoc] using hG.comp_left _)
    simpa only [Category.assoc] using e.trans (areNaturallyEquivalent_translate_add hL a b).symm
  have hpow {F : End C} {a : ℤ} (hF : AreNaturallyEquivalent (L ≫ F)
      (nerveMap (shiftFunctor (CochainComplex A ℤ) a) ≫ L)) (n : ℕ) :
      AreNaturallyEquivalent (L ≫ (F ^ n : End C))
        (nerveMap (shiftFunctor (CochainComplex A ℤ) (n * a)) ≫ L) := by
    induction n with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul]
      exact (Category.comp_id L).symm ▸ (areNaturallyEquivalent_translate_zero hL).symm
    | succ n ih =>
      rw [pow_succ', Nat.cast_succ, add_one_mul]
      exact hadd ih hF
  have e := hadd (hpow (areNaturallyEquivalent_comp_suspension hC hL h) m)
    (hpow (areNaturallyEquivalent_comp_loop hC hL h) k)
  rwa [mul_one, mul_neg_one, ← sub_eq_add_neg] at e

omit hL in
/-- The same for the localisation of a category with a replacement `r`, on which `t` is the
translate. -/
theorem areNaturallyEquivalent_comp_pow_of_replacement {K : Type (max u v)} [Category.{v} K]
    {l : nerve K ⟶ C} {i : K ⥤ CochainComplex A ℤ} {r : CochainComplex A ℤ ⥤ K}
    (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)))
      (nerveMap r ≫ l)) (hr : AreNaturallyEquivalent l (nerveMap i ≫ nerveMap r ≫ l)) {m k : ℕ}
    {t : K ⥤ K} (e : i ⋙ shiftFunctor (CochainComplex A ℤ) ((m : ℤ) - k) ≅ t ⋙ i) :
    AreNaturallyEquivalent (l ≫ (S ^ m) ≫ (Λ ^ k)) (nerveMap t ≫ l) := by
  have := hC.quasicategory
  let W : C ⟶ C := (S ^ m) ≫ (Λ ^ k)
  have e₁ : AreNaturallyEquivalent ((nerveMap r ≫ l) ≫ W) _ :=
    areNaturallyEquivalent_comp_pow hC hL h m k
  have e₂ := areNaturallyEquivalent_of_natEquiv (natEquiv_nerveMap_comp_of_app hL.1 e.hom
    fun K => (inferInstance : QuasiIso (e.hom.app K)))
  refine (hr.comp_right W).trans (AreNaturallyEquivalent.trans ?_ (hr.symm.comp_left _))
  exact (Category.assoc (nerveMap i) (nerveMap r ≫ l) W ▸ e₁.comp_left (nerveMap i)).trans e₂

end InfinityCat.DerivedHo
