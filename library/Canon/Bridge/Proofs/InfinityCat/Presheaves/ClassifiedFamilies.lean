import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FamilyAdjoint
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifierUnique
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaEvaluation
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# Functors to spaces classifying the arrows out of the values of a functor

Equivalences over a base of left fibrations compose, reverse and pull back, so being classified by
a functor to spaces pulls back and determines the functor.  If a functor `V : Y ⟶ A` has a
universal family of arrows from `k ≫ y`, for a Yoneda embedding `y` of `J`, to `g`, then the
arrows of `A` out of the values of `V` are classified by the values `g (a, x) (k x)`: so two such
families along one functor have naturally equivalent values.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.2 and Section 5.2.1.

## Main results

* `InfinityFoundations.IsClassifiedBySpaces.natEquiv`: uniqueness of the classifying functor.
* `InfinityCat.IsUniversalFamily.isClassifiedBySpaces`: the arrows out of the values.
* `InfinityCat.IsUniversalFamily.natEquiv_evaluation`: values of families along one functor.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {S T X X' Y Y' Z : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}

/-- An equivalence over the base of left fibrations can be inverted. -/
theorem IsEquivalenceOver.exists_symm (hp : leftFibrations p) (hq : leftFibrations q) {e : X ⟶ Y}
    (he : IsEquivalenceOver p q e) : ∃ e', IsEquivalenceOver q p e' := by
  obtain ⟨he₁, g, hg, ⟨-, Φ, Φ₀, Φ₁, hΦ, -⟩, -, Ψ, Ψ₀, Ψ₁, hΨ, -⟩ := he
  obtain ⟨Φ', Φ'₀, Φ'₁, hΦ'⟩ := hp.exists_reverse_over Φ Φ₀ Φ₁ hΦ
  obtain ⟨Ψ', Ψ'₀, Ψ'₁, hΨ'⟩ := hq.exists_reverse_over Ψ Ψ₀ Ψ₁ hΨ
  exact ⟨g, hg, e, he₁,
    hq.areNaturallyEquivalentOver Ψ' Ψ'₀ Ψ'₁ (by rw [hΨ', Category.id_comp, Category.assoc, he₁,
      hg]),
    hp.areNaturallyEquivalentOver Φ' Φ'₀ Φ'₁ (by rw [hΦ', Category.id_comp, Category.assoc, hg,
      he₁])⟩

/-- Equivalences over the base of left fibrations compose. -/
theorem IsEquivalenceOver.trans_of_leftFibrations (hp : leftFibrations p) (hr : leftFibrations r)
    {e : X ⟶ Y} {e' : Y ⟶ Z} (he : IsEquivalenceOver p q e) (he' : IsEquivalenceOver q r e') :
    IsEquivalenceOver p r (e ≫ e') := by
  refine hp.isEquivalenceOver_of_fibrewise hr _ (by rw [Category.assoc, he'.1, he.1]) fun b => ?_
  convert (he.isWeakEquivalence_onFibre (SSet.const b)).comp
    (he'.isWeakEquivalence_onFibre (SSet.const b)) using 1
  refine pullback.hom_ext ?_ ?_
  · simp only [pullback.lift_fst, Category.assoc,
      SSet.leftFibrations.onFibre_fst_assoc]
  · simp only [pullback.lift_snd, Category.comp_id, Category.assoc]

/-- An equivalence over the base of left fibrations pulls back to one. -/
theorem IsEquivalenceOver.exists_of_isPullback (hp : leftFibrations p) (hq : leftFibrations q)
    {e : X ⟶ Y} (he : IsEquivalenceOver p q e) {a : T ⟶ S} {i : X' ⟶ X} {p' : X' ⟶ T}
    (hX : IsPullback i p' p a) {j : Y' ⟶ Y} {q' : Y' ⟶ T} (hY : IsPullback j q' q a) :
    ∃ e', IsEquivalenceOver p' q' e' :=
  let e' : X' ⟶ Y' := hY.lift (i ≫ e) p' (by rw [Category.assoc, he.1, hX.w])
  ⟨e', SSet.leftFibrations.isEquivalenceOver_of_fibrewise
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hX hp)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hY hq) e' (hY.lift_snd _ _ _)
    fun _ => isWeakEquivalence_onFibre_of_isPullback he.1 he.isWeakEquivalence_onFibre hX hY
      (hY.lift_snd _ _ _) (hY.lift_fst _ _ _) _⟩

/-- A pullback pulled back along a map of bases is the pullback along the composite. -/
theorem isPullback_map_snd {A E : SSet.{u}} (f : E ⟶ A) {m : S ⟶ A} (a : T ⟶ S) {m' : T ⟶ A}
    (h : a ≫ m = m') :
    IsPullback (pullback.map f m' f m (𝟙 E) a (𝟙 A)
        (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, h]))
      (pullback.snd f m') (pullback.snd f m) a := by
  subst h
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f m)
  rw [pullback.lift_fst, Category.comp_id]
  exact IsPullback.of_hasPullback f (a ≫ m)

end InfinityCat

namespace InfinityFoundations

open InfinityCat

variable {B B' E E' : SSet.{w + 1}} {p : E ⟶ B} {p' : E' ⟶ B'} {F G : B ⟶ kanComplexNerve.{w}}

/-- A classified fibration is a left fibration. -/
theorem leftFibrations_classifiedFibration_proj (F : B ⟶ kanComplexNerve.{w}) :
    SSet.leftFibrations (classifiedFibration.proj F) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (IsPullback.of_hasPullback F pointedSpacesProjection).flip
    leftFibrations_pointedSpacesProjection

/-- Being classified by a functor pulls back. -/
theorem IsClassifiedBySpaces.comp (h : IsClassifiedBySpaces p F) {a : B' ⟶ B} {i : E' ⟶ E}
    (hX : IsPullback i p' p a) : IsClassifiedBySpaces p' (a ≫ F) := by
  obtain ⟨hp, χ, hχ⟩ := h
  refine ⟨MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hX hp, ?_⟩
  refine hχ.exists_of_isPullback hp (leftFibrations_classifiedFibration_proj F) hX
    (j := classifiedFibration.baseChange a F) ?_
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback F pointedSpacesProjection.{w}).flip
  rw [show classifiedFibration.baseChange a F ≫ pullback.snd F pointedSpacesProjection.{w} =
    pullback.snd _ _ from (pullback.lift_snd _ _ _).trans (Category.comp_id _)]
  exact (IsPullback.of_hasPullback (a ≫ F) pointedSpacesProjection.{w}).flip

/-- **The functor classifying a left fibration is unique up to equivalence.** -/
theorem IsClassifiedBySpaces.natEquiv [SSet.Quasicategory B] (hF : IsClassifiedBySpaces p F)
    (hG : IsClassifiedBySpaces p G) : SSet.NatEquiv F G := by
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} :=
    SSet.quasicategory_infinityCategoryOfSpaces
  obtain ⟨hp, χ, hχ⟩ := hF
  obtain ⟨-, χ', hχ'⟩ := hG
  obtain ⟨e, he⟩ := hχ.exists_symm hp (leftFibrations_classifiedFibration_proj F)
  exact areNaturallyEquivalent_iff_natEquiv.1 (areNaturallyEquivalent_of_isEquivalenceOver
    (he.trans_of_leftFibrations (leftFibrations_classifiedFibration_proj F)
      (leftFibrations_classifiedFibration_proj G) hχ'))

end InfinityFoundations

namespace InfinityCat

open SSet.TwistedArrow InfinityFoundations

variable {A Y J K : SSet.{w + 1}} [Quasicategory A] [Quasicategory Y] [Quasicategory J]
  [∀ n, Small.{w} (J.obj n)] {y : J ⟶ presheaves.{w} J} {k : Y ⟶ J}
  {g : A ⊗ Y.op ⟶ presheaves.{w} J} {V : Y ⟶ A}
  {φ : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj (presheaves.{w} J)}

/-- **The arrows out of the values of the functor of a universal family into presheaves are
classified by the values of its targets.** -/
theorem IsUniversalFamily.isClassifiedBySpaces (hy : IsYonedaEmbedding y)
    (hu : IsUniversalFamily (k ≫ y) g V φ) (hφ : IsArrowFamily (k ≫ y) g V φ) :
    IsClassifiedBySpaces
      (pullback.snd A.twistedDiagonal (lift (snd A Y.op ≫ opFunctor.map V) (fst A Y.op)))
      (lift (snd A Y.op ≫ opFunctor.map k) g ≫ evaluation J) := by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory (presheaves.{w} J) := inferInstance
  obtain ⟨χ, hχ⟩ := hu.exists_isEquivalenceOver hφ
  obtain ⟨htw, χy, hχy⟩ := hy
  obtain ⟨ψ, -, hψ⟩ := exists_isYonedaEvaluation ⟨htw, χy, hχy⟩ hχy
  have hl : ∀ {B X : SSet.{w + 1}} [Quasicategory X] (m : B ⟶ X.op ⊗ X),
      SSet.leftFibrations (pullback.snd X.twistedDiagonal m) := fun m =>
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _) (SSet.TwistedArrow.leftFibrations_twistedDiagonal _)
  -- the arrows of the family
  have hq : SSet.leftFibrations (arrowsBetween.proj (k ≫ y) g ≫ (β_ A Y.op).hom) :=
    (MorphismProperty.cancel_right_of_respectsIso SSet.leftHornInclusions.{w + 1}.rlp _ _).2
      leftFibrations_arrowsBetween
  obtain ⟨e₁, he₁⟩ := hχ.exists_of_isPullback (hl _) hq
    (isPullback_map_snd A.twistedDiagonal (β_ A Y.op).hom
      (m' := lift (snd A Y.op ≫ opFunctor.map V) (fst A Y.op))
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)))
    (IsPullback.of_horiz_isIso (fst := 𝟙 (arrowsBetween (k ≫ y) g))
      (snd := arrowsBetween.proj (k ≫ y) g) ⟨by rw [Category.id_comp]⟩)
  -- the Yoneda lemma
  have hY : IsClassifiedBySpaces (mapsFromRepresentables.proj y) (evaluation J) :=
    ⟨hl _, ψ, hψ⟩
  obtain ⟨hp, e₂, he₂⟩ := hY.comp (isPullback_map_snd (presheaves.{w} J).twistedDiagonal
    (lift (snd A Y.op ≫ opFunctor.map k) g)
    (m' := lift (snd A Y.op ≫ opFunctor.map (k ≫ y)) g)
    (CartesianMonoidalCategory.hom_ext _ _
      (by simp [Functor.map_comp, Category.assoc]) (by simp)))
  exact ⟨hl _, e₁ ≫ e₂, he₁.trans_of_leftFibrations (hl _)
    (leftFibrations_classifiedFibration_proj _) he₂⟩

variable [Quasicategory K] [∀ n, Small.{w} (K.obj n)] {y' : K ⟶ presheaves.{w} K} {k' : Y ⟶ K}
  {g' : A ⊗ Y.op ⟶ presheaves.{w} K}
  {φ' : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj (presheaves.{w} K)}

/-- **Universal families along one functor have naturally equivalent values.** -/
theorem IsUniversalFamily.natEquiv_evaluation (hy : IsYonedaEmbedding y)
    (hy' : IsYonedaEmbedding y') (hu : IsUniversalFamily (k ≫ y) g V φ)
    (hφ : IsArrowFamily (k ≫ y) g V φ) (hu' : IsUniversalFamily (k' ≫ y') g' V φ')
    (hφ' : IsArrowFamily (k' ≫ y') g' V φ') :
    SSet.NatEquiv (lift (snd A Y.op ≫ opFunctor.map k) g ≫ evaluation J)
      (lift (snd A Y.op ≫ opFunctor.map k') g' ≫ evaluation K) :=
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  (hu.isClassifiedBySpaces hy hφ).natEquiv (hu'.isClassifiedBySpaces hy' hφ')

end InfinityCat

namespace SSet.TwistedArrow

/-- Exchanging the ends identifies the arrows from `c` to `d` with those of the opposite. -/
theorem isPullback_flipIso {B C : SSet.{u}} (c : B ⟶ C.op) (d : B ⟶ C) :
    IsPullback (pullback.fst C.twistedDiagonal (lift c d) ≫ (flipIso C).inv)
      (pullback.snd C.twistedDiagonal (lift c d)) C.op.twistedDiagonal
      (lift (d ≫ toOpOp C) c) := by
  let s : C.op ⊗ C ⟶ C.op.op ⊗ C.op := lift (snd _ _ ≫ toOpOp C) (fst _ _)
  have : IsIso (toOpOp C) := inferInstanceAs (IsIso (opFunctorCompOpFunctorIso.inv.app C))
  have : IsIso s :=
    ⟨lift (snd _ _) (fst _ _ ≫ inv (toOpOp C)),
      CartesianMonoidalCategory.hom_ext _ _ (by simp [s]) (by simp [s]),
      CartesianMonoidalCategory.hom_ext _ _ (by simp [s]) (by simp [s])⟩
  have h : IsPullback (flipIso C).inv C.twistedDiagonal C.op.twistedDiagonal s :=
    IsPullback.of_horiz_isIso ⟨CartesianMonoidalCategory.hom_ext _ _
      (by simp only [s, Category.assoc, twistedDiagonal_fst, lift_fst]
          rw [flipIso_inv_toOp, ← twistedDiagonal_snd, Category.assoc])
      (by simp only [s, Category.assoc, twistedDiagonal_snd, lift_snd]
          rw [flipIso_inv_toSelf, ← twistedDiagonal_fst])⟩
  have e : lift c d ≫ s = lift (d ≫ toOpOp C) c := by simp [s]
  rw [← e]
  exact (IsPullback.of_hasPullback _ _).paste_horiz h

end SSet.TwistedArrow
