import Canon.AlgebraicTopology.StableHomotopy.AndersonDual.Sanity
import Canon.AlgebraicTopology.StableHomotopy.HermitianLine
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.AndersonSpectrum.Sanity
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.EquivariantMaps.Sanity
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.TheorySpaces
import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive.Sanity
import Canon.AlgebraicTopology.StableHomotopy.SuperLine.Sanity
import Canon.CobordismProgram.SpectrumMaps.Sanity
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.LevelPoints
import Canon.Lemmas.Supplements.SymmetryType.TwoStabilizations
import Canon.Lemmas.Supplements.TheorySpaces.KilledHopf
import Canon.Lemmas.Supplements.TheorySpaces.NonconstantFamily
import Canon.Lemmas.Supplements.TheorySpaces.PullbackSuspension
import Canon.Lemmas.Supplements.TheorySpaces.ReflectionPullback
import Canon.Lemmas.Supplements.TheorySpaces.SignFamilies
import Canon.Lemmas.Supplements.TheorySpaces.TrivialGroup
import Canon.Lemmas.FurtherNotions.TheorySpaces.DeltaSpan
import Canon.Lemmas.FurtherNotions.TheorySpaces.SpaceInvariance
import Canon.Lemmas.FurtherNotions.TheorySpaces.SpanClasses
import Canon.Lemmas.FurtherNotions.TheorySpaces.StabilizationInvariance
import Canon.Lemmas.FurtherNotions.TheorySpaces.TrivialActionNotFull
import Canon.Lemmas.FurtherProofs.ReflectionComparison.PrimaryCharacter
import Canon.Lemmas.StableHomotopy.IntegerShift
import Canon.Lemmas.StableHomotopy.NegativeStems
import Canon.Lemmas.StableHomotopy.ReflectionTrivialAction

/-!
# Tests for the spaces of reflection positive theories

* Positive theories are the constant families and the maps to `A_pos`, a summand of the Hermitian
  theories, which are the maps to `A_H`: not every Hermitian theory is positive.
* For a trivial group the positive definite theories in dimension `n` have the classes of super
  `n`-lines, the characters of the `n`-th stable stem. In dimension one the theory under a Hermitian
  one has two Hermitian structures, and one of them is positive definite.
* The components of the theories on a span are the classes of maps of spans to that of the target.
  The positive part of a theory and its theory with reflection structure restrict to the same
  Hermitian theory, and the diagram (8.9) is a homotopy pullback. So a theory with reflection
  structure is reflection positive exactly if its Hermitian theory is positive definite. In
  dimension `n ≥ 3` the space does not depend on the stabilization.
* For `SO(m)` in dimension one, where the source needs `ρ₁` onto `O(1)` and the formula is kept, the
  classes of theories are the characters of the first stable stem; there are at least two. With
  `Ω² S` in place of `Iℤ(1)` they are the integers, and with `Ω S` there is only one. Some theory
  with reflection structure is not reflection positive.
* For `O(m)` the positive part of a theory is of order two. For `O(1)` in dimension one some
  positive definite theory is not the positive part of a reflection positive one.
-/

namespace FurtherNotions.TheorySpacesSanity

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram Supplements
  FurtherNotions.TheorySpaces
open FurtherTheory.FusionLoops.HigherCat (mapπ₀_eq_of_homotopyClass_mk_eq)
open CobordismProgram.SpectrumMapsSanity (vertexOf spectrumMapsFunctor_map_vertexOf
  spectrumMapsFunctor_op_map_vertexOf homotopyClassesEquiv homotopyClassesEquiv_map
  homotopyClassesEquiv_op_map homotopyClassesEquiv_vertexOf)
open MonoidalCategory SymmetryType SymmetryType.Stabilization SymmetryType.ReflectionPositiveSanity
  StiefelThom
open scoped BraidedCategory

noncomputable section

/-! ### The spectrum `A_pos` -/

/-- The maps from `Bℤ/2₊` to `A` as homotopy fixed points of the trivial action: a map out of `Bℤ/2`
is an invariant one out of `Eℤ/2`. -/
def familiesToFixedPoints (A : SequentialSpectrum.{0}) :
    functionSpectrum A (MilnorJoin.Base ℤˣ) ⟶
      ((GSpectrum.trivial ℤˣ).obj A).preHomotopyFixedPoints where
  app _ := ⟨fun f => ⟨ContinuousMap.comp (β := MilnorJoin.Base ℤˣ) f ⟨_, continuous_quot_mk⟩,
    fun g _ => congrArg (ContinuousMap.toFun f) (Quotient.sound ⟨g, rfl⟩)⟩,
    Continuous.subtype_mk (ContinuousMap.continuous_precomp _) _⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- **The maps from `Bℤ/2₊` to `A` are the homotopy fixed points of the trivial action.** -/
theorem bijective_familiesToFixedPoints (A : SequentialSpectrum.{0}) (n : ℕ) :
    Function.Bijective (SequentialSpectrum.Hom.app (familiesToFixedPoints A) n) := by
  refine ⟨fun f g h => ContinuousMap.ext (Quotient.ind fun x => ?_), fun φ => ?_⟩
  · exact congrArg (fun ψ => ψ.1 x) h
  · have hφ (a b : MilnorJoin ℤˣ) : MulAction.orbitRel ℤˣ _ a b → φ.1 a = φ.1 b := by
      rintro ⟨g, rfl⟩
      exact φ.2 g b
    exact ⟨⟨Quotient.lift φ.1 hφ, φ.1.continuous.quotient_lift hφ⟩, rfl⟩

/-- The points of `A_pos` are constant maps: the value does not depend on the point of `Bℤ/2`. -/
theorem positiveLines_apply {A : SequentialSpectrum.{0}} {n : ℕ} (f : (positiveLines A).space n)
    (x : MilnorJoin.Base ℤˣ) :
    ContinuousMap.toFun f.1 x = SequentialSpectrum.Hom.app (positiveLines.value A) n f := by
  obtain ⟨_, _, rfl⟩ := f
  rfl

/-- Every point of `A` is the value of exactly one point of `A_pos`. For the spectrum `A_H` of all
maps from `Bℤ/2` this fails, as there are maps that are not constant. -/
theorem bijective_positiveLines_value (A : SequentialSpectrum.{0}) (n : ℕ) :
    Function.Bijective (SequentialSpectrum.Hom.app (positiveLines.value A) n) :=
  ⟨fun f g h => Subtype.ext (ContinuousMap.ext fun x =>
      (positiveLines_apply f x).trans (h.trans (positiveLines_apply g x).symm)),
    fun a => ⟨⟨SequentialSpectrum.Hom.app (pullbackToHermitian A) n a, a, rfl⟩, rfl⟩⟩

/-- The inclusion of `A_pos` in the maps from `Bℤ/2₊` to `A`. -/
def positiveLinesIncl (A : SequentialSpectrum.{0}) :
    positiveLines A ⟶ functionSpectrum A (MilnorJoin.Base ℤˣ) where
  app _ := ⟨Subtype.val, continuous_subtype_val⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The map (6.44) is split by the value at a point, so that `A_pos`, its image, is a summand. -/
theorem isImageOfSplit_positiveLines (A : SequentialSpectrum.{0}) :
    GSpectrum.IsImageOfSplit (SequentialSpectrum.toHomotopyCategory.map (pullbackToHermitian A))
      (SequentialSpectrum.toHomotopyCategory.map (positiveLinesIncl A)) :=
  ⟨SequentialSpectrum.toHomotopyCategory.mapIso (positiveLines.iso A).symm,
    SequentialSpectrum.toHomotopyCategory.map_comp (positiveLines.iso A).inv (positiveLinesIncl A)⟩

/-! ### Hermitian and positive theories -/

/-- The square of a homotopy fibre product commutes on components. -/
theorem mapπ₀_hoPullback_fst_comp {X Y Z : SSet.{0}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (x : SSet.π₀ (hoPullback f g)) :
    SSet.mapπ₀ f (SSet.mapπ₀ (hoPullback.fst f g) x) =
      SSet.mapπ₀ g (SSet.mapπ₀ (hoPullback.snd f g) x) :=
  (SSet.mapπ₀_comp_apply _ _ x).symm.trans ((congrFun (mapπ₀_eq_of_homotopyClass_mk_eq
    (mk_hoPullback_fst_comp f g)) x).trans (SSet.mapπ₀_comp_apply _ _ x))

/-- A change of the target alone is composition. -/
theorem conjugationMap_target (X : GSpectrum.{0} ℤˣ) {Y Y' : GSpectrum.{0} ℤˣ} (h : Y ⟶ Y') :
    conjugationMap (𝟙 X) h = (spectrumMapsFunctor.obj (op X.toSequentialSpectrum)).map h.hom :=
  (congrArg (fun k => NatTrans.app k _ ≫ _) (spectrumMapsFunctor.map_id _)).trans
    (Category.id_comp _)

/-- The map under the equivariant map that a map of spectra gives for the trivial actions is the map
itself. -/
theorem constantFixedPoint_underlying (P A : SequentialSpectrum.{0}) : constantFixedPoint P A ≫
    homotopyFixedPoints.forget (discreteSSet ℤˣ) (conjugationMaps ((GSpectrum.trivial ℤˣ).obj P)
      ((GSpectrum.trivial ℤˣ).obj A)) = 𝟙 _ := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun a => ?_)
  exact (underlying_app n ((constantFixedPoint P A).app n a)).trans
    ((spectrumMaps P A).map_id_apply n a)

/-- The equivariant maps for the trivial actions are the families over the classifying space
`Bℤ/2`. Those that a map of spectra gives are the constant ones, and the map under an equivariant
map is the value of the family at the vertex. -/
theorem exists_iso_constantFixedPoint (P A : SequentialSpectrum.{0}) :
    ∃ e : (ihom (nerve (SingleObj ℤˣ))).obj (spectrumMaps P A) ≅
        equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) ((GSpectrum.trivial ℤˣ).obj A),
      ihomConstMap (nerve (SingleObj ℤˣ)) (spectrumMaps P A) ≫ e.hom = constantFixedPoint P A ∧
        ∀ v, e.hom ≫ underlying _ _ = ihomEvalAt (nerve (SingleObj ℤˣ)) _ v := by
  refine ⟨@asIso _ _ _ _ _ (isIso_nerveToFixedPoints (Y := conjugationMaps
    ((GSpectrum.trivial ℤˣ).obj P) ((GSpectrum.trivial ℤˣ).obj A))
      (smulApp_conjugationMaps_trivial P A)), rfl, fun v => ?_⟩
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun a => ?_)
  have h : (universalSpaceQuotient ℤˣ).app n (fun _ => oneApp (discreteSSet ℤˣ) n) =
      (nerve (SingleObj ℤˣ)).map (n.unop.const ⦋0⦌ 0).op v := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (inv_mul_cancel (1 : ℤˣ)).trans (v.map_id 0).symm
  refine (underlying_app n ((nerveToFixedPoints
    (smulApp_conjugationMaps_trivial P A)).app n a)).trans ?_
  exact congrArg (a.app n (𝟙 n)) h

/-- Not every equivariant map for the trivial actions is a constant family. -/
theorem exists_notMem_range_constantFixedPoint : ∃ (P A : SequentialSpectrum.{0})
    (x : SSet.π₀ (equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) ((GSpectrum.trivial ℤˣ).obj A))),
      x ∉ Set.range (SSet.mapπ₀ (constantFixedPoint P A)) := by
  obtain ⟨y, hy⟩ := Supplements.TheorySpaces.exists_notMem_range_ihomConstMap
    (P := SequentialSpectrum.sphereSpectrum) ⟨Iso.refl _⟩
  obtain ⟨e, he, -⟩ := exists_iso_constantFixedPoint SequentialSpectrum.sphereSpectrum
    (dimensionTarget 1 andersonDual)
  have h := (@isWeakEquivalence_of_isIso _ _ e.hom e.isIso_hom).bijective_mapπ₀
  refine ⟨_, _, SSet.mapπ₀ e.hom y, ?_⟩
  rintro ⟨z, hz⟩
  refine hy ⟨z, h.1 (Eq.trans ?_ hz)⟩
  exact (SSet.mapπ₀_comp_apply _ _ z).symm.trans (congrArg (fun k => SSet.mapπ₀ k z) he)

/-- The underlying map of a constant family is the map itself. -/
theorem constantFamily_underlying (P A : SequentialSpectrum.{0}) :
    constantFamily P A ≫ underlying _ _ = (spectrumMapsFunctor.obj (op P)).map A.loopUnit := by
  refine (Category.assoc _ _ _).trans ((congrArg (constantFixedPoint P A ≫ ·)
    ((map_underlying _ _).trans (congrArg (_ ≫ ·) (conjugationMap_target _ _)))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (constantFixedPoint_underlying P A)).trans (Category.id_comp _))

section Hermitian

variable {P A F A₀ : SequentialSpectrum.{0}}

/-- **Positive theories are the constant families over `Bℤ/2`.** By (6.43) Hermitian theories are
the families, and the family of a positive theory is the constant one of a map from `P` to `A`. -/
theorem exists_isWeakEquivalence_constant (P A : SequentialSpectrum.{0}) :
    ∃ g : (ihom (nerve (SingleObj ℤˣ))).obj (spectrumMaps P A) ⟶
        equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) (familyTarget A),
      IsWeakEquivalence g ∧ IsWeakEquivalence (hermitianFamily P A) ∧
        IsWeakEquivalence (positiveMaps.toMap P A) ∧ positiveMaps.toFamily P A =
          positiveMaps.toMap P A ≫ ihomConstMap (nerve (SingleObj ℤˣ)) (spectrumMaps P A) ≫ g := by
  obtain ⟨e, he, -⟩ := exists_iso_constantFixedPoint P A
  let k := equivariantMaps.map (𝟙 ((GSpectrum.trivial ℤˣ).obj P)) (familyUnit A)
  have hk : constantFamily P A = ihomConstMap _ _ ≫ e.hom ≫ k :=
    (congrArg (· ≫ k) he.symm).trans (Category.assoc _ _ _)
  exact ⟨e.hom ≫ k, (@isWeakEquivalence_of_isIso _ _ e.hom e.isIso_hom).comp
      (isWeakEquivalence_equivariantMaps_map _ _ (MorphismProperty.id_mem _ _)
        (borelWeakEquivalences_familyUnit A)), isWeakEquivalence_hermitianFamily P A,
    isWeakEquivalence_toMap P A, congrArg (positiveMaps.toMap P A ≫ ·) hk⟩

/-- The class of the map of spectra of a positive theory. -/
def positiveClassesEquiv (P A : SequentialSpectrum.{0}) :
    SSet.π₀ (positiveMaps P A) ≃ SequentialSpectrum.HomotopyClasses P A :=
  (Equiv.ofBijective _ (isWeakEquivalence_toMap P A).bijective_mapπ₀).trans
    (homotopyClassesEquiv P A)

theorem componentOfClass_positiveClassesEquiv (y : SSet.π₀ (positiveMaps P A)) :
    componentOfClass (positiveClassesEquiv P A y) = SSet.mapπ₀ (positiveMaps.toMap P A) y :=
  have h (u : SequentialSpectrum.HomotopyClasses P A) :
      homotopyClassesEquiv P A (componentOfClass u) = u :=
    (congrArg (_ ≫ ·) (homotopyMap_componentOfClass u)).trans
      (@IsIso.inv_hom_id_assoc _ _ _ _ _ (SpectrumMapsSanity.isIso_evaluation P) _ u)
  (homotopyClassesEquiv P A).injective (h _)

/-- The family of a positive theory with the map `u` is the class of `u` for the trivial actions,
with values in the equivalent spectrum `Ω (A ∧ S¹)`. -/
theorem mapπ₀_toFamily (y : SSet.π₀ (positiveMaps P A)) :
    SSet.mapπ₀ (positiveMaps.toFamily P A) y =
      equivariantClassesEquiv ((GSpectrum.trivial ℤˣ).obj P) (familyTarget A)
        ((Action.trivialHomotopyFunctor ℤˣ).map (positiveClassesEquiv P A y) ≫
          (GSpectrum.toBorelHomotopyCategory ℤˣ).map (familyUnit A)) := by
  let D := PositivitySpan.constant (GSpectrum.trivial ℤˣ) P
  let Q := GSpectrum.toBorelHomotopyCategory ℤˣ
  obtain ⟨t, ht⟩ := (PositivitySpan.bijective_toPositive (F := GSpectrum.trivial ℤˣ)
    (WC := GSpectrum.borelWeakEquivalences ℤˣ) (WD := SequentialSpectrum.weakEquivalences)
    (fun _ _ _ h => h) (X := D) (MorphismProperty.id_mem _ _) A).2 (positiveClassesEquiv P A y)
  obtain ⟨b, h₁, h₂⟩ := PositivitySpan.exists_boundary
    (GSpectrum.isInvertedBy_trivial_comp_toBorelHomotopyCategory ℤˣ) t
  have hb : PositivitySpan.toBulk t =
      (Action.trivialHomotopyFunctor ℤˣ).map (PositivitySpan.toPositive t) := by
    have e₁ : PositivitySpan.toBulk t = b :=
      ((Category.id_comp _).symm.trans ((congrArg (· ≫ _) (Q.map_id _)).symm.trans h₁)).trans
        ((congrArg (b ≫ ·) (Q.map_id _)).trans (Category.comp_id _))
    exact e₁.trans (((Category.comp_id _).symm.trans ((congrArg (b ≫ ·) (Q.map_id _)).symm.trans
      h₂)).trans ((congrArg (· ≫ _) (Q.map_id _)).trans (Category.id_comp _)))
  let x := spanClassesEquiv D A t
  have e₁ : SSet.mapπ₀ (hoPullback.snd _ _) x = y := by
    refine (isWeakEquivalence_toMap P A).bijective_mapπ₀.1 ((SSet.mapπ₀_comp_apply _ _ x).symm.trans
      ((mapπ₀_snd_spanClassesEquiv A t).trans ((congrArg componentOfClass ht).trans
        (componentOfClass_positiveClassesEquiv y))))
  have e₂ : positiveMaps.toFamily P A ≫ equivariantMaps.map D.proj (𝟙 _) =
      positiveMaps.toFamily P A :=
    (congrArg (_ ≫ ·) (equivariantMaps.map_id _ _)).trans (Category.comp_id _)
  have e₃ := (mapπ₀_hoPullback_fst_comp _ _ x).trans (congrArg (fun k => SSet.mapπ₀ k _) e₂)
  refine (congrArg _ e₁.symm).trans (e₃.symm.trans ((congrArg _
    (mapπ₀_fst_spanClassesEquiv A t)).trans ((mapπ₀_equivariantMaps_target (familyEval A) _).trans
      (congrArg (equivariantClassesEquiv _ _) ((Category.assoc _ _ _).trans
        (congrArg₂ (· ≫ ·) (hb.trans (congrArg _ ht)) (barStarClass_comp_familyEval A)))))))

/-- The class of the equivariant map that a map of spectra gives for the trivial actions is that of
the map. -/
theorem mapπ₀_constantFixedPoint (u : SequentialSpectrum.HomotopyClasses P A) :
    SSet.mapπ₀ (constantFixedPoint P A) (componentOfClass u) =
      equivariantClassesEquiv _ _ ((Action.trivialHomotopyFunctor ℤˣ).map u) := by
  obtain ⟨y, rfl⟩ := (positiveClassesEquiv P A).surjective u
  refine (isWeakEquivalence_equivariantMaps_map (𝟙 _) (familyUnit A) (MorphismProperty.id_mem _ _)
    (borelWeakEquivalences_familyUnit A)).bijective_mapπ₀.1 ?_
  rw [componentOfClass_positiveClassesEquiv]
  exact (SSet.mapπ₀_comp_apply _ _ _).symm.trans ((SSet.mapπ₀_comp_apply _ _ _).symm.trans
    ((mapπ₀_toFamily y).trans (mapπ₀_equivariantMaps_target (familyUnit A) _).symm))

/-- **Hermitian theories are the maps to `A_H`, positive ones the maps to `A_pos`**, and (8.4) is
composition with `A_pos → A_H`: here `F` is `A_H`, the map `p` is (6.44) and `i` is its image. -/
theorem exists_equiv_superLines
    {ev : GSpectrum.BorelHomotopyClasses ((GSpectrum.trivial ℤˣ).obj F)
      (GSpectrum.deltaTwist (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj A)))}
    {p : SequentialSpectrum.HomotopyClasses A F} (hp : GSpectrum.IsPullbackToHermitian ev p)
    {i : SequentialSpectrum.HomotopyClasses A₀ F} (hi : GSpectrum.IsImageOfSplit p i) :
    ∃ (a : ∀ P, SequentialSpectrum.HomotopyClasses P F ≃
          SSet.π₀ (equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) (barStarTwist A)))
      (b : ∀ P, SequentialSpectrum.HomotopyClasses P A₀ ≃ SSet.π₀ (positiveMaps P A)),
      (∀ {P P' : SequentialSpectrum.{0}} (f : P' ⟶ P) (v : SequentialSpectrum.HomotopyClasses P F),
        a P' (SequentialSpectrum.toHomotopyCategory.map f ≫ v) =
          SSet.mapπ₀ (equivariantMaps.map ((GSpectrum.trivial ℤˣ).map f) (𝟙 _)) (a P v)) ∧
      ∀ (P : SequentialSpectrum.{0}) (v : SequentialSpectrum.HomotopyClasses P A₀),
        SSet.mapπ₀ (hermitianFamily P A) (a P (v ≫ i)) =
          SSet.mapπ₀ (positiveMaps.toFamily P A) (b P v) := by
  obtain ⟨e, rfl⟩ := hi
  let T := Action.trivialHomotopyFunctor ℤˣ
  let b (P) : SequentialSpectrum.HomotopyClasses P A₀ ≃ SSet.π₀ (positiveMaps P A) :=
    (e.symm.homToEquiv (Z := _)).trans (positiveClassesEquiv P A).symm
  refine ⟨hermitianClassesEquiv hp.1, b, hermitianClassesEquiv_map hp.1, fun P v => ?_⟩
  let u : SequentialSpectrum.HomotopyClasses P A := v ≫ e.inv
  have hu : positiveClassesEquiv P A (b P v) = u := (positiveClassesEquiv P A).apply_symm_apply u
  have h₁ : v ≫ i = u ≫ e.hom ≫ i := by simp [u]
  have h₂ : T.map (e.hom ≫ i) ≫ ev = GSpectrum.barStarClass A := hp.2
  have h₃ : T.map (v ≫ i) ≫ ev = T.map (positiveClassesEquiv P A (b P v)) ≫
      GSpectrum.barStarClass A :=
    (congrArg (fun k => T.map k ≫ ev) h₁).trans ((congrArg (· ≫ ev) (T.map_comp _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg₂ (fun w k => T.map w ≫ k) hu.symm h₂)))
  exact ((congrArg (fun k => SSet.mapπ₀ (hermitianFamily P A) (equivariantClassesEquiv _ _ k))
    h₃).trans (mapπ₀_equivariantMaps_target (familyEval A) _)).trans
      ((congrArg (equivariantClassesEquiv _ _) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (barStarClass_comp_familyEval A)))).trans (mapπ₀_toFamily _).symm)

/-- The map under the family of a positive theory is the map of the positive theory. -/
theorem toFamily_underlying (P A : SequentialSpectrum.{0}) :
    positiveMaps.toFamily P A ≫ underlying _ _ =
      positiveMaps.toMap P A ≫ (spectrumMapsFunctor.obj (op P)).map A.loopUnit :=
  (Category.assoc _ _ _).trans
    (congrArg (positiveMaps.toMap P A ≫ ·) (constantFamily_underlying P A))

theorem mapπ₀_underlying_toFamily (y : SSet.π₀ (positiveMaps P A)) :
    SSet.mapπ₀ (underlying _ _) (SSet.mapπ₀ (positiveMaps.toFamily P A) y) =
      SSet.mapπ₀ ((spectrumMapsFunctor.obj (op P)).map A.loopUnit)
        (SSet.mapπ₀ (positiveMaps.toMap P A) y) :=
  (SSet.mapπ₀_comp_apply _ _ y).symm.trans ((congrArg (fun k => SSet.mapπ₀ k y)
    (toFamily_underlying P A)).trans (SSet.mapπ₀_comp_apply _ _ y))

/-- Positive theories are a summand of the Hermitian ones: (8.4) is injective on components. -/
theorem injective_toFamily (P A : SequentialSpectrum.{0}) :
    Function.Injective (SSet.mapπ₀ (positiveMaps.toFamily P A)) := fun x y h =>
  (isWeakEquivalence_toMap P A).bijective_mapπ₀.1
    ((isWeakEquivalence_spectrumMapsFunctor_map P _ A.weakEquivalences_loopUnit).bijective_mapπ₀.1
      ((mapπ₀_underlying_toFamily x).symm.trans
        ((congrArg (SSet.mapπ₀ _) h).trans (mapπ₀_underlying_toFamily y))))

/-- A Hermitian theory that is not positive, for the sphere spectrum and values in `Σ² Iℤ(1)`: a
family over `Bℤ/2` that is not constant. -/
theorem exists_notMem_range_of_iso_sphere
    (hP : Nonempty (SequentialSpectrum.toHomotopyCategory.obj P ≅
      SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum)) :
    ∃ x : SSet.π₀ (equivariantMaps ((GSpectrum.trivial ℤˣ).obj P)
        (familyTarget (dimensionTarget 1 andersonDual))),
      x ∉ Set.range (SSet.mapπ₀ (positiveMaps.toFamily P (dimensionTarget 1 andersonDual))) := by
  obtain ⟨y, hy⟩ := Supplements.TheorySpaces.exists_notMem_range_ihomConstMap hP
  obtain ⟨g, hg, -, -, h⟩ := exists_isWeakEquivalence_constant P (dimensionTarget 1 andersonDual)
  refine ⟨SSet.mapπ₀ g y, ?_⟩
  rintro ⟨z, hz⟩
  refine hy ⟨SSet.mapπ₀ (positiveMaps.toMap _ _) z, hg.bijective_mapπ₀.1 (Eq.trans ?_ hz)⟩
  exact ((SSet.mapπ₀_comp_apply _ _ _).symm.trans (SSet.mapπ₀_comp_apply _ _ _).symm).trans
    (congrArg (fun k => SSet.mapπ₀ k z) h.symm)

/-- Hermitian theories are the families over `Bℤ/2`, and the map under a theory is the value of the
family at the vertex. -/
theorem exists_equiv_atVertex (P A : SequentialSpectrum.{0}) (v : (nerve (SingleObj ℤˣ)) _⦋0⦌) :
    ∃ e : SSet.π₀ (equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) (familyTarget A)) ≃
        SSet.π₀ ((ihom (nerve (SingleObj ℤˣ))).obj (spectrumMaps P A)),
      ∀ x, SSet.mapπ₀ (underlying _ _) x = SSet.mapπ₀ ((spectrumMapsFunctor.obj (op P)).map
        A.loopUnit) (SSet.mapπ₀ (ihomEvalAt _ _ v) (e x)) := by
  obtain ⟨e, -, he⟩ := exists_iso_constantFixedPoint P A
  let k := equivariantMaps.map (𝟙 ((GSpectrum.trivial ℤˣ).obj P)) (familyUnit A)
  have hk : IsWeakEquivalence (e.hom ≫ k) :=
    (@isWeakEquivalence_of_isIso _ _ e.hom e.isIso_hom).comp
      (isWeakEquivalence_equivariantMaps_map _ _ (MorphismProperty.id_mem _ _)
        (borelWeakEquivalences_familyUnit A))
  let g := Equiv.ofBijective _ hk.bijective_mapπ₀
  have hg : (e.hom ≫ k) ≫ underlying _ _ =
      ihomEvalAt _ _ v ≫ (spectrumMapsFunctor.obj (op P)).map A.loopUnit := by
    refine (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) ((map_underlying _ _).trans
      (congrArg (_ ≫ ·) (conjugationMap_target _ _)))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (he v))
  exact ⟨g.symm, fun x => (congrArg (SSet.mapπ₀ _) (g.apply_symm_apply x).symm).trans
    ((SSet.mapπ₀_comp_apply _ _ _).symm.trans
      ((congrArg (fun k => SSet.mapπ₀ k _) hg).trans (SSet.mapπ₀_comp_apply _ _ _)))⟩

/-- For the sphere spectrum and values in `Σ² Iℤ(1)` the map under a Hermitian theory has two
Hermitian structures up to isomorphism, and exactly one of them is positive. -/
theorem card_hermitian_of_iso_sphere
    (hP : Nonempty (SequentialSpectrum.toHomotopyCategory.obj P ≅
      SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum))
    (x : SSet.π₀ (equivariantMaps ((GSpectrum.trivial ℤˣ).obj P)
        (familyTarget (dimensionTarget 1 andersonDual)))) :
    Nat.card {x' // SSet.mapπ₀ (underlying _ _) x' = SSet.mapπ₀ (underlying _ _) x} = 2 ∧
      ∃! y, SSet.mapπ₀ (underlying _ _) (SSet.mapπ₀ (positiveMaps.toFamily P _) y) =
        SSet.mapπ₀ (underlying _ _) x := by
  let A := dimensionTarget 1 andersonDual
  let v : (nerve (SingleObj ℤˣ)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star ℤˣ)
  obtain ⟨e, he⟩ := exists_equiv_atVertex P A v
  have h := (isWeakEquivalence_spectrumMapsFunctor_map P _
    A.weakEquivalences_loopUnit).bijective_mapπ₀
  have h' := (isWeakEquivalence_toMap P A).bijective_mapπ₀
  constructor
  · refine (Nat.card_congr (e.subtypeEquiv fun x' => ?_)).trans
      (Supplements.TheorySpaces.card_families_sphere hP v (SSet.mapπ₀ (ihomEvalAt _ _ v) (e x)))
    rw [he, he]
    exact h.1.eq_iff
  · obtain ⟨y, hy⟩ := h'.2 (SSet.mapπ₀ (ihomEvalAt _ _ v) (e x))
    have hx := (he x).trans (congrArg (SSet.mapπ₀ _) hy.symm)
    exact ⟨y, (mapπ₀_underlying_toFamily y).trans hx.symm, fun y' hy' =>
      h'.1 (h.1 ((mapπ₀_underlying_toFamily y').symm.trans (hy'.trans hx)))⟩

end Hermitian

/-! ### Positive definite theories -/

section PositiveDefinite

variable (n : ℕ) {k : ℕ} {G : Type} [Group G] [TopologicalSpace G]
  (ρ : G →ₜ* Matrix.orthogonalGroup (Fin k) ℝ)

/-- The loops in the shift of `Σᵏ MTG` are equivalent to `Σᵏ MTG`. -/
theorem nonempty_iso_loop_shiftOne : Nonempty (SequentialSpectrum.toHomotopyCategory.obj
    (SequentialSpectrum.madsenTillmannSuspension ρ) ≅ SequentialSpectrum.toHomotopyCategory.obj
      (SequentialSpectrum.madsenTillmannSuspension ρ).shiftOne.loop) :=
  ⟨Localization.Construction.wIso ((SequentialSpectrum.madsenTillmannSuspension ρ).loopUnit ≫
      SequentialSpectrum.loopMap (suspensionToShift (MilnorJoin G) true ρ.toMonoidHom))
    (SequentialSpectrum.weakEquivalences.comp_mem _ _
      (SequentialSpectrum.weakEquivalences_loopUnit _)
      ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2
        (weakEquivalences_suspensionToShift _)))⟩

/-- The families over `Bℤ/2` are the Hermitian theories of Definition 8.3 (i), by (6.43). -/
theorem isWeakEquivalence_hermitianTheories : IsWeakEquivalence
    (hermitianFamily _ _ : hermitianTheories n ρ ⟶ hermitianFamilies n ρ) :=
  isWeakEquivalence_hermitianFamily _ _

/-- **Positive definite theories are the maps from `Σᵏ MTG` to `(Σ^{n+1} Iℤ(1))_pos`**, Hermitian
ones those to `(Σ^{n+1} Iℤ(1))_H`, and (8.4) is composition with the inclusion `i`. -/
theorem exists_equiv_positiveDefinite {F A₀ : SequentialSpectrum.{0}}
    {ev : GSpectrum.BorelHomotopyClasses ((GSpectrum.trivial ℤˣ).obj F)
      (GSpectrum.deltaTwist (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj
        (SequentialSpectrum.suspension^[n + 1] andersonDual))))}
    {p : SequentialSpectrum.HomotopyClasses (SequentialSpectrum.suspension^[n + 1] andersonDual) F}
    (hp : GSpectrum.IsPullbackToHermitian ev p) {i : SequentialSpectrum.HomotopyClasses A₀ F}
    (hi : GSpectrum.IsImageOfSplit p i) :
    ∃ (a : SequentialSpectrum.HomotopyClasses (SequentialSpectrum.madsenTillmannSuspension ρ) F ≃
          SSet.π₀ (hermitianTheories n ρ))
      (b : SequentialSpectrum.HomotopyClasses (SequentialSpectrum.madsenTillmannSuspension ρ) A₀ ≃
          SSet.π₀ (positiveDefiniteTheories n ρ)),
      ∀ v, SSet.mapπ₀ (hermitianFamily _ _) (a (v ≫ i)) =
        SSet.mapπ₀ (positiveDefiniteTheories.toHermitian n ρ) (b v) := by
  obtain ⟨a, b, -, h⟩ := exists_equiv_superLines hp hi
  obtain ⟨e⟩ := nonempty_iso_loop_shiftOne ρ
  exact ⟨(e.homFromEquiv (Z := _)).trans (a _), (e.homFromEquiv (Z := _)).trans (b _), fun v =>
    (congrArg (fun w => SSet.mapπ₀ (hermitianFamily _ _) (a _ w))
      (Category.assoc e.inv v i).symm).trans (h _ (e.inv ≫ v))⟩

/-- **Points alone**: for a trivial group and `n ≥ 1` the classes of positive definite theories in
dimension `n` are the characters of the `n`-th stable stem, as for super `n`-lines. -/
theorem nonempty_equiv_character_positiveDefinite {n k : ℕ} (hn : 1 ≤ n) {G : Type} [Group G]
    [Subsingleton G] [TopologicalSpace G] (ρ : G →ₜ* Matrix.orthogonalGroup (Fin k) ℝ) :
    Nonempty (SSet.π₀ (positiveDefiniteTheories n ρ) ≃
      (SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup n →* ℂˣ)) := by
  obtain ⟨i⟩ := nonempty_iso_loop_shiftOne ρ
  obtain ⟨s⟩ := TheorySpaces.nonempty_madsenTillmannSuspension_iso_sphereSpectrum ρ
  obtain ⟨e⟩ := SequentialSpectrum.nonempty_mulEquiv_homotopyGroup_iterate_suspension
    andersonDual (n + 1) (-(n : ℤ) - 1)
  obtain ⟨d⟩ := AndersonSpectrumSanity.nonempty_mulEquiv_andersonDual hn
  have h : (-(n : ℤ) - 1 + (n + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
  rw [h] at e
  exact ⟨(positiveClassesEquiv _ _).trans (((i.symm ≪≫ s).homCongr (Iso.refl _)).trans
    ((SequentialSpectrum.sphereHomotopyClassesEquiv _).trans (e.trans d).toEquiv))⟩

/-- **Definition 8.3 and (8.4)**: for the spectrum `F` of Hermitian super lines, `Iℤ(1)_H`, and the
spectrum `L` of positive definite ones, `Iℤ(1)_pos`, the Hermitian theories are the maps
`Σᵏ MTG → Σ^{n+1} F`, the positive definite ones are the maps `Σᵏ MTG → Σ^{n+1} L`, and (8.4) is
composition with the suspended inclusion of `L` in `F`. -/
theorem exists_equiv_positiveHermitianLines {F : SequentialSpectrum.{0}}
    {ev : GSpectrum.BorelHomotopyClasses ((GSpectrum.trivial ℤˣ).obj F)
      (GSpectrum.deltaTwist (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj andersonDual)))}
    (L : GSpectrum.PositiveHermitianLines ev) :
    ∃ (a : SequentialSpectrum.HomotopyClasses (SequentialSpectrum.madsenTillmannSuspension ρ)
          (SequentialSpectrum.suspension^[n + 1] F) ≃ SSet.π₀ (hermitianTheories n ρ))
      (b : SequentialSpectrum.HomotopyClasses (SequentialSpectrum.madsenTillmannSuspension ρ)
          (SequentialSpectrum.suspension^[n + 1] L.spectrum) ≃
            SSet.π₀ (positiveDefiniteTheories n ρ)),
      ∀ v, SSet.mapπ₀ (hermitianFamily _ _)
          (a (v ≫ Supplements.TheorySpaces.suspendClass (n + 1) L.incl)) =
        SSet.mapπ₀ (positiveDefiniteTheories.toHermitian n ρ) (b v) :=
  have ⟨_, _, hp, hi⟩ :=
    Supplements.TheorySpaces.exists_isPullbackImage_suspendClass (n + 1) L.isImage.2.2
  exists_equiv_positiveDefinite n ρ hp hi

/-- Positivity is a condition on a Hermitian theory, not a datum: (8.4) is injective on
components. -/
theorem injective_toHermitian :
    Function.Injective (SSet.mapπ₀ (positiveDefiniteTheories.toHermitian n ρ)) :=
  injective_toFamily _ _

/-- The map under a Hermitian theory, from `Σᵏ MTG` to `Σ^{n+1} Iℤ(1)`, with the source and the
target replaced by equivalent spectra. -/
abbrev underlyingTheory : hermitianFamilies n ρ ⟶
    spectrumMaps (SequentialSpectrum.madsenTillmannSuspension ρ).shiftOne.loop
      (dimensionTarget n andersonDual).suspension.loop :=
  underlying _ _

/-- **Hermitian super lines**: for a trivial group in dimension one the theory under a Hermitian
theory has two Hermitian structures up to isomorphism, and exactly one of them is positive
definite. -/
theorem card_hermitianFamilies_of_subsingleton [Subsingleton G]
    (x : SSet.π₀ (hermitianFamilies 1 ρ)) :
    Nat.card {x' // SSet.mapπ₀ (underlyingTheory 1 ρ) x' =
        SSet.mapπ₀ (underlyingTheory 1 ρ) x} = 2 ∧
      ∃! y, SSet.mapπ₀ (underlyingTheory 1 ρ)
        (SSet.mapπ₀ (positiveDefiniteTheories.toHermitian 1 ρ) y) =
          SSet.mapπ₀ (underlyingTheory 1 ρ) x :=
  have ⟨e⟩ := nonempty_iso_loop_shiftOne ρ
  have ⟨i⟩ := TheorySpaces.nonempty_madsenTillmannSuspension_iso_sphereSpectrum ρ
  card_hermitian_of_iso_sphere ⟨e.symm ≪≫ i⟩ x

/-- **Not every Hermitian theory is positive definite**: for a trivial group in dimension one there
is a Hermitian super line that is not positive definite. -/
theorem exists_notMem_range_toHermitian [Subsingleton G] : ∃ x : SSet.π₀ (hermitianFamilies 1 ρ),
    x ∉ Set.range (SSet.mapπ₀ (positiveDefiniteTheories.toHermitian 1 ρ)) :=
  have ⟨e⟩ := nonempty_iso_loop_shiftOne ρ
  have ⟨i⟩ := TheorySpaces.nonempty_madsenTillmannSuspension_iso_sphereSpectrum ρ
  exists_notMem_range_of_iso_sphere ⟨e.symm ≪≫ i⟩

end PositiveDefinite

/-! ### The square of a span -/

section Square

variable (A : SequentialSpectrum.{0}) (S : PositivitySpan GSpectrum.signLoopFunctor)

/-- The theory with reflection structure of a theory on a span. -/
abbrev reflectionPart : ((spanTheories A).obj (op S)).left ⟶
    equivariantMaps (GSpectrum.deltaTwistFunctor.obj S.bulk) (barStarTwist A) :=
  ((spanTheories A).obj (op S)).hom ≫ CartesianMonoidalCategory.fst _ _

/-- The positive part of a theory on a span. -/
abbrev positiveTheory : ((spanTheories A).obj (op S)).left ⟶ positiveMaps S.positive.loop A :=
  ((spanTheories A).obj (op S)).hom ≫ CartesianMonoidalCategory.snd _ _

theorem reflectionPart_eq : reflectionPart A S = hoPullback.fst _ _ :=
  CartesianMonoidalCategory.lift_fst _ _

theorem positiveTheory_eq : positiveTheory A S = hoPullback.snd _ _ :=
  CartesianMonoidalCategory.lift_snd _ _

/-- **The theories with reflection structure are the equivariant maps to `A^γ`**: smashing with
`S^{σ-1}` changes neither the classes of maps nor their restrictions. -/
theorem exists_equiv_reflectionTheories :
    ∃ e : ∀ X : GSpectrum.{0} ℤˣ,
        GSpectrum.BorelHomotopyClasses X (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj A)) ≃
          SSet.π₀ (equivariantMaps (GSpectrum.deltaTwistFunctor.obj X) (barStarTwist A)),
      ∀ {X X' : GSpectrum.{0} ℤˣ} (f : X' ⟶ X) (u : GSpectrum.BorelHomotopyClasses X
          (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj A))),
        e X' ((GSpectrum.toBorelHomotopyCategory ℤˣ).map f ≫ u) =
          SSet.mapπ₀ (equivariantMaps.map (GSpectrum.deltaTwistFunctor.map f) (𝟙 _)) (e X u) := by
  let D := FurtherNotions.ReflectionComparison.hoDelta
  let Q := GSpectrum.toBorelHomotopyCategory ℤˣ
  have hD : D.FullyFaithful := .ofFullyFaithful _
  let Y := GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj A)
  let e (X : GSpectrum.{0} ℤˣ) : GSpectrum.BorelHomotopyClasses X Y ≃
      SSet.π₀ (equivariantMaps (GSpectrum.deltaTwistFunctor.obj X) (barStarTwist A)) :=
    (hD.homEquiv (X := Q.obj X) (Y := Q.obj Y)).trans (equivariantClassesEquiv _ _)
  refine ⟨e, fun {X X'} f u => (congrArg (equivariantClassesEquiv _ _) ?_).trans
    (equivariantClassesEquiv_map (GSpectrum.deltaTwistFunctor.map f) (𝟙 (barStarTwist A))
      (D.map u))⟩
  have h : D.map (Q.map f) = Q.map (GSpectrum.deltaTwistFunctor.map f) :=
    (Category.id_comp _).trans rfl
  refine (D.map_comp _ _).trans ((congrArg (· ≫ D.map u) h).trans (congrArg (Q.map _ ≫ ·) ?_))
  exact (Category.comp_id _).symm.trans (congrArg (D.map u ≫ ·) (Q.map_id _).symm)

/-- The theory with reflection structure and the positive part restrict to the same Hermitian
theory. -/
theorem mapπ₀_incl_reflectionPart (x : SSet.π₀ ((spanTheories A).obj (op S)).left) :
    SSet.mapπ₀ (equivariantMaps.map (GSpectrum.deltaTwistFunctor.map S.incl) (familyEval A))
        (SSet.mapπ₀ (reflectionPart A S) x) =
      SSet.mapπ₀ (positiveMaps.toFamily S.positive.loop A ≫
          equivariantMaps.map (GSpectrum.deltaTwistFunctor.map S.proj ≫ deltaEval S.positive) (𝟙 _))
        (SSet.mapπ₀ (positiveTheory A S) x) := by
  rw [reflectionPart_eq, positiveTheory_eq]
  exact mapπ₀_hoPullback_fst_comp _ _ x

variable {S} {S' : PositivitySpan GSpectrum.signLoopFunctor} (f : S ⟶ S')

/-- The theory with reflection structure of the restriction of a theory is the restriction of that
of the theory. -/
theorem map_comp_reflectionPart : ((spanTheories A).map f.op).left ≫ reflectionPart A S =
    reflectionPart A S' ≫ equivariantMaps.map (GSpectrum.deltaTwistFunctor.map f.bulk) (𝟙 _) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ CartesianMonoidalCategory.fst _ _)
    (Arrow.w ((spanTheories A).map f.op))).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (CartesianMonoidalCategory.tensorHom_fst _ _)).trans
        (Category.assoc _ _ _).symm)))

/-- The positive part of the restriction of a theory is the restriction of its positive part. -/
theorem map_comp_positiveTheory : ((spanTheories A).map f.op).left ≫ positiveTheory A S =
    positiveTheory A S' ≫ positiveMaps.restrict (SequentialSpectrum.loopMap f.positive) A :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ CartesianMonoidalCategory.snd _ _)
    (Arrow.w ((spanTheories A).map f.op))).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (CartesianMonoidalCategory.tensorHom_snd _ _)).trans
        (Category.assoc _ _ _).symm)))

/-- The classes of theories on a span are the classes of maps of spans to a span `Z` with the bulk
`A^γ` and the positive spectrum `A ∧ S¹`, whose legs are equivalences. So a theory consists of an
equivariant map from the bulk to `A^γ`, a map from the positive spectrum to `A ∧ S¹` and a homotopy
between them on the boundary. A map of spans restricts the classes. -/
theorem exists_equiv_spanClasses : ∃ Z : PositivitySpan GSpectrum.signLoopFunctor,
    (Z.bulk = GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj A) ∧ Z.positive = A.suspension ∧
      GSpectrum.borelWeakEquivalences ℤˣ Z.incl ∧ GSpectrum.borelWeakEquivalences ℤˣ Z.proj) ∧
    ∃ e : ∀ S, PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences S Z ≃ SSet.π₀ ((spanTheories A).obj (op S)).left,
      ∀ {S S' : PositivitySpan GSpectrum.signLoopFunctor} (f : S ⟶ S')
        (u : PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
          SequentialSpectrum.weakEquivalences S' Z),
        e S (PositivitySpan.restrict f u) = SSet.mapπ₀ ((spanTheories A).map f.op).left (e S' u) :=
  ⟨targetSpan A, ⟨rfl, rfl, MorphismProperty.id_mem _ _,
      borelWeakEquivalences_gammaTwistToSignLoop A⟩,
    fun S => (deltaClassesEquiv S A).trans (spanClassesEquiv (deltaSpan.obj S) A), fun f u =>
      (congrArg (spanClassesEquiv _ A) (deltaClassesEquiv_restrict f u)).trans
        (spanClassesEquiv_restrict A (deltaSpan.map f) _)⟩

variable (S)

/-- When the leg to the bulk is an equivalence, a theory is its positive part, up to homotopy. -/
theorem bijective_positiveTheory (hS : GSpectrum.borelWeakEquivalences ℤˣ S.incl) :
    Function.Bijective (SSet.mapπ₀ (positiveTheory A S)) := by
  rw [positiveTheory_eq]
  exact (isWeakEquivalence_positivityPullback_snd (deltaSpan.obj S)
    (FurtherNotions.ReflectionComparison.borelWeakEquivalences_deltaTwist_map _ hS) A).bijective_mapπ₀

end Square

/-- Every symmetry type has a reflection positive theory, the trivial one. -/
theorem nonempty_reflectionPositiveTheories {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    {S : SymmetryType (m + 1) H} (T : S.Stabilization) :
    Nonempty (SSet.π₀ (reflectionPositiveTheories T)) := by
  obtain ⟨Z, -, e, -⟩ := exists_equiv_spanClasses (theoryTarget m andersonDual)
  let f (X : PositivitySpan GSpectrum.signLoopFunctor) : X ⟶ Z :=
    { bulk := 0
      boundary := 0
      positive := 0
      incl_comm := by rw [Limits.comp_zero, Limits.zero_comp]
      proj_comm := by
        rw [Limits.zero_comp]
        exact GSpectrum.hom_ext
          (SequentialSpectrum.hom_ext fun _ _ => Path.ext (funext fun _ => rfl)) }
  exact ⟨e (T.reflectionLift.span 0) ((PositivitySpan.weakEquivalences _ _ _).Q.map (f _))⟩

/-- The theories with reflection structure (8.5) have the classes of the equivariant maps from
`Σⁿ MTH_n^β` to `Σ^{n+1} Iℤ(1)^γ`. -/
theorem nonempty_equiv_reflectionTheories {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    {S : SymmetryType (m + 1) H} (T : S.Stabilization) :
    Nonempty (GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension 0)
      (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj (theoryTarget m andersonDual))) ≃
        SSet.π₀ (reflectionTheories T)) :=
  ⟨(exists_equiv_reflectionTheories (theoryTarget m andersonDual)).choose _⟩

/-- The Hermitian theories may be read on the middle of the span of (8.1), as the space over which
the homotopy pullback (8.9) is formed. -/
theorem isWeakEquivalence_hermitianToMiddle {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    {S : SymmetryType (m + 1) H} (T : S.Stabilization) : IsWeakEquivalence (hermitianToMiddle T) :=
  isWeakEquivalence_equivariantMaps_map _ _
    (Supplements.TheorySpaces.borelWeakEquivalences_deltaSpan_proj T)
    (MorphismProperty.id_mem _ _)

/-- The map of (8.9) to the positive definite theories, the restriction to `H_{n-1}`. -/
abbrev toPositive {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
    (T : S.Stabilization) :
    reflectionPositiveTheories T ⟶ positiveDefiniteTheories (m + 1) (T.lowerRep 0) :=
  hoPullback.snd _ _

/-- For the span of the first map of (8.1) the homotopy pullback of a span is the space of
reflection positive theories, with its maps to the theories with reflection structure and to the
positive definite theories. -/
theorem spanTheories_span {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    {S : SymmetryType (m + 1) H} (T : S.Stabilization) :
    (spanTheories (theoryTarget m andersonDual)).obj (op (T.reflectionLift.span 0)) =
      Arrow.mk (CartesianMonoidalCategory.lift (reflectionPositiveTheories.toReflection T)
        (toPositive T)) :=
  rfl

/-- The square of (8.9) commutes on components: the theory with reflection structure and the
positive definite theory of a reflection positive theory have the same Hermitian theory. -/
theorem mapπ₀_toMiddle_toReflection {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    {S : SymmetryType (m + 1) H} (T : S.Stabilization)
    (x : SSet.π₀ (reflectionPositiveTheories T)) :
    SSet.mapπ₀ (reflectionTheories.toMiddle T)
        (SSet.mapπ₀ (reflectionPositiveTheories.toReflection T) x) =
      SSet.mapπ₀ (hermitianToMiddle T) (SSet.mapπ₀ (positiveDefiniteTheories.toHermitian _ _)
        (SSet.mapπ₀ (toPositive T) x)) :=
  (mapπ₀_hoPullback_fst_comp _ _ x).trans (SSet.mapπ₀_comp_apply _ _ _)

/-- **Reflection positivity is a condition on the Hermitian theory**, as in (8.14): a theory with
reflection structure comes from a reflection positive one exactly if its Hermitian theory is
positive definite. -/
theorem mem_range_toReflection_iff {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    {S : SymmetryType (m + 1) H} (T : S.Stabilization) (r : SSet.π₀ (reflectionTheories T)) :
    r ∈ Set.range (SSet.mapπ₀ (reflectionPositiveTheories.toReflection T)) ↔
      ∃ y, SSet.mapπ₀ (hermitianToMiddle T)
          (SSet.mapπ₀ (positiveDefiniteTheories.toHermitian _ _) y) =
        SSet.mapπ₀ (reflectionTheories.toMiddle T) r := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (mapπ₀_toMiddle_toReflection T x).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective r
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective y
    have : SSet.KanComplex (middleFamilies T) :=
      inferInstanceAs (SSet.KanComplex (equivariantMaps _ _))
    obtain ⟨z, hz⟩ := Bridge.exists_hoPullback_point (reflectionTheories.toMiddle T)
      (positiveDefiniteTheories.toHermitian _ _ ≫ hermitianToMiddle T) hy.symm
    exact ⟨SSet.π₀.mk z, congrArg SSet.π₀.mk hz⟩

/-- **The right square of (8.9)**: the space of reflection positive theories, with its two maps, is
the homotopy pullback of the map (8.6) from the theories with reflection structure to the Hermitian
ones and of the map (8.4) from the positive definite ones. Here the Hermitian theories are read as
families over `Bℤ/2`, and (8.6) is the map, determined up to homotopy, that becomes restriction to
the middle of the span of (8.1) when the Hermitian theories are read there. -/
theorem exists_isWeakEquivalence_hoPullback {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    {S : SymmetryType (m + 1) H} (T : S.Stabilization) :
    IsWeakEquivalence (hermitianToMiddle T) ∧
      ∃ (f : reflectionTheories T ⟶ hermitianTheories (m + 1) (T.lowerRep 0))
        (φ : reflectionPositiveTheories T ⟶ hoPullback (f ≫ hermitianFamily _ _)
          (positiveDefiniteTheories.toHermitian (m + 1) (T.lowerRep 0))),
        HomotopyClass.mk ((f ≫ hermitianFamily _ _) ≫ hermitianToMiddle T) =
            HomotopyClass.mk (reflectionTheories.toMiddle T) ∧
          IsWeakEquivalence φ ∧
          HomotopyClass.mk (φ ≫ hoPullback.fst _ _) =
            HomotopyClass.mk (reflectionPositiveTheories.toReflection T) ∧
          HomotopyClass.mk (φ ≫ hoPullback.snd _ _) = HomotopyClass.mk (toPositive T) := by
  let A := theoryTarget m andersonDual
  let D := deltaSpan.obj (T.reflectionLift.span 0)
  let Y := barStarTwist A
  have hD := TheorySpaces.borelWeakEquivalences_deltaSpan_proj T
  let c := TheorySpaces.spanClass D (𝟙 D.positive) hD
  have hc : (GSpectrum.toBorelHomotopyCategory ℤˣ).map D.proj ≫ c =
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map D.incl :=
    (congrArg (_ ≫ ·) ((congrArg (· ≫ _) ((GSpectrum.toBorelHomotopyCategory ℤˣ).map_id _)).trans
      (Category.id_comp _))).trans ((Localization.Construction.wIso D.proj hD).hom_inv_id_assoc _)
  obtain ⟨f, hf⟩ := HomotopyClass.mk_surjective (TheorySpaces.restrictClass Y c)
  obtain ⟨φ, hφ, h₁, h₂⟩ := TheorySpaces.exists_isWeakEquivalence_positivityPullback D
    (𝟙 D.positive) A hD (SequentialSpectrum.weakEquivalences.id_mem _) hf
  refine ⟨isWeakEquivalence_hermitianToMiddle T, f, φ, ?_, hφ, h₁, h₂.trans
    (congrArg HomotopyClass.mk ((congrArg (_ ≫ ·) (restriction_id _ _)).trans
      (Category.comp_id _)))⟩
  have h := (TheorySpaces.restrictClass_comp Y
    ((GSpectrum.toBorelHomotopyCategory ℤˣ).map D.proj) c).symm.trans
      ((congrArg (TheorySpaces.restrictClass Y) hc).trans (TheorySpaces.restrictClass_map Y D.incl))
  rw [← hf, TheorySpaces.restrictClass_map] at h
  have e₁ : (f ≫ hermitianFamily D.positive A) ≫ equivariantMaps.map D.proj (𝟙 _) =
      (f ≫ equivariantMaps.map D.proj (𝟙 Y)) ≫ equivariantMaps.map (𝟙 _) (familyEval A) :=
    (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (equivariantMaps.map_comm _ _)).trans
      (Category.assoc _ _ _).symm)
  have e₂ : equivariantMaps.map D.incl (𝟙 Y) ≫ equivariantMaps.map (𝟙 _) (familyEval A) =
      equivariantMaps.map D.incl (familyEval A) := by
    rw [← equivariantMaps.map_comp, Category.id_comp, Category.id_comp]
  exact (congrArg HomotopyClass.mk e₁).trans ((HomotopyClass.mk_comp_congr_left h _).trans
    (congrArg HomotopyClass.mk e₂))

/-- **The space does not depend on the stabilization**: in dimension `n ≥ 3` a symmetry type has
one, and the spaces of theories of any two are isomorphic. -/
theorem nonempty_iso_of_stabilizations {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    (hm : 2 ≤ m) (S : SymmetryType (m + 1) H) : Nonempty S.Stabilization ∧ ∀ T T' : S.Stabilization,
      Nonempty (reflectionPositiveTheories T ≅ reflectionPositiveTheories T') :=
  ⟨FurtherNotions.nonempty_stabilization S (Nat.succ_le_succ hm), fun T T' =>
    have ⟨_, b, _⟩ := exists_iso_comparison hm T T'
    ⟨b⟩⟩

/-- In dimension one a symmetry type does not determine its stabilization, which is therefore a
datum: the groups `Spin(1 + k)` and `SO(1 + k) × {±1}` stabilize the same symmetry type. -/
theorem exists_isEmpty_isomorphism : ∃ (S : SymmetryType 1 ℤˣ) (T T' : S.Stabilization),
    IsEmpty (T.Isomorphism T') :=
  have ⟨S, hS⟩ := SymmetryType.DefsSanity.exists_symmetryType_ρ_eq_one
  ⟨S, SpinTower.stabilization S hS, unitsProductStabilization S hS,
    isEmpty_isomorphism_spin_product S hS⟩

/-! ### The groups `SO(m)` in dimension one -/

/-- The homotopy groups of the target are those of `J`, shifted by `n + 1`. -/
theorem nonempty_mulEquiv_homotopyGroup_theoryTarget (m : ℕ) (J : SequentialSpectrum.{0}) (k : ℤ) :
    Nonempty ((theoryTarget m J).homotopyGroup (k + (m + 1 + 1 : ℕ)) ≃* J.homotopyGroup k) :=
  SequentialSpectrum.nonempty_mulEquiv_homotopyGroup_iterate_suspension J (m + 1 + 1) k

/-- When the leg of a span to the bulk is a weak equivalence, the theories on it are the maps out of
the positive spectrum, up to homotopy. This holds for the spans of (8.1) and for the spans that they
give when they are smashed with `S^{σ-1}`. -/
theorem nonempty_equiv_of_incl (A : SequentialSpectrum.{0}) :
    (∀ S : PositivitySpan GSpectrum.signLoopFunctor, GSpectrum.borelWeakEquivalences ℤˣ S.incl →
      Nonempty (SSet.π₀ ((spanTheories A).obj (op S)).left ≃
        SequentialSpectrum.HomotopyClasses S.positive.loop A)) ∧
    ∀ D : PositivitySpan (GSpectrum.trivial ℤˣ), GSpectrum.borelWeakEquivalences ℤˣ D.incl →
      Nonempty (SSet.π₀ (positivityPullback D A) ≃
        SequentialSpectrum.HomotopyClasses D.positive A) :=
  ⟨fun S hS => ⟨(Equiv.ofBijective _ (bijective_positiveTheory A S hS)).trans
      (positiveClassesEquiv _ _)⟩,
    fun D hD => ⟨(Equiv.ofBijective _
      (isWeakEquivalence_positivityPullback_snd D hD A).bijective_mapπ₀).trans
        (positiveClassesEquiv _ _)⟩⟩

/-- For `SO(m)` in dimension one the positive spectrum of (8.1) is the sphere spectrum. -/
theorem nonempty_iso_positive_special (L : (Stabilization.special (0 + 1)).ReflectionLift) :
    Nonempty (SequentialSpectrum.toHomotopyCategory.obj (deltaSpan.obj (L.span 0)).positive ≅
      SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum.{0}) := by
  let W := SequentialSpectrum.weakEquivalences.{0}
  obtain ⟨g, hg⟩ := exists_weakEquivalence_shiftOne_pointSpectrum
  have e₃ : W.Q.obj ((Stabilization.special (0 + 1)).lowerSpectrum 0).shiftOne.loop ≅
      W.Q.obj pointSpectrum.shiftOne.loop :=
    Localization.Construction.wIso (SequentialSpectrum.loopMap g)
      ((SequentialSpectrum.weakEquivalences_loopMap_iff g).2 hg)
  have e₄ : W.Q.obj pointSpectrum.suspension.loop ≅ W.Q.obj pointSpectrum.shiftOne.loop :=
    Localization.Construction.wIso (SequentialSpectrum.loopMap pointShift)
      ((SequentialSpectrum.weakEquivalences_loopMap_iff pointShift).2 weakEquivalences_pointShift)
  have e₅ : W.Q.obj pointSpectrum ≅ W.Q.obj pointSpectrum.suspension.loop :=
    Localization.Construction.wIso pointSpectrum.loopUnit pointSpectrum.weakEquivalences_loopUnit
  exact ⟨e₃ ≪≫ e₄.symm ≪≫ e₅.symm ≪≫ pointLoops.iso SequentialSpectrum.sphereFundamentalLoops⟩

/-- **Reflection positivity is a condition**: for `SO(m)` in dimension one some theory with
reflection structure is not reflection positive, since its Hermitian theory is not positive. -/
theorem exists_notMem_range_toReflection :
    ∃ r : SSet.π₀ (reflectionTheories (Stabilization.special (0 + 1))),
      r ∉ Set.range (SSet.mapπ₀
        (reflectionPositiveTheories.toReflection (Stabilization.special (0 + 1)))) := by
  let T := Stabilization.special (0 + 1)
  obtain ⟨x, hx⟩ := exists_notMem_range_of_iso_sphere
    (nonempty_iso_positive_special T.reflectionLift)
  have h : IsWeakEquivalence (reflectionTheories.toMiddle T) :=
    isWeakEquivalence_equivariantMaps_map _ _
      (FurtherNotions.ReflectionComparison.borelWeakEquivalences_deltaTwist_map _
        (borelWeakEquivalences_span_incl_special T.reflectionLift))
      (borelWeakEquivalences_familyEval _)
  obtain ⟨r, hr⟩ := h.bijective_mapπ₀.2 (SSet.mapπ₀ (hermitianToMiddle T) x)
  refine ⟨r, ?_⟩
  rintro ⟨z, rfl⟩
  exact hx ⟨_, (isWeakEquivalence_hermitianToMiddle T).bijective_mapπ₀.1
    ((mapπ₀_toMiddle_toReflection T z).symm.trans hr)⟩

/-- For the groups `SO(m)` in dimension one a theory is its positive part, an element of
`π₀ (Σ² J)`. -/
theorem nonempty_equiv_special (L : (Stabilization.special (0 + 1)).ReflectionLift)
    (J : SequentialSpectrum.{0}) :
    Nonempty (SSet.π₀ (theoriesInto L J) ≃ (theoryTarget 0 J).homotopyGroup 0) := by
  obtain ⟨e⟩ := (nonempty_equiv_of_incl (theoryTarget 0 J)).1 (L.span 0)
    (borelWeakEquivalences_span_incl_special L)
  obtain ⟨i⟩ := nonempty_iso_positive_special L
  exact ⟨e.trans ((i.homCongr (Iso.refl _)).trans
    (SequentialSpectrum.sphereHomotopyClassesEquiv _))⟩

/-- The degree of the target is `n + 1`: for `SO(m)` in dimension one and `J = Ω² S` the classes of
theories are the integers `π₀ S`, and for `J = Ω S` there is only one. -/
theorem nonempty_equiv_int_special (L : (Stabilization.special (0 + 1)).ReflectionLift) :
    Nonempty (SSet.π₀ (theoriesInto L SequentialSpectrum.sphereSpectrum.{0}.loop.loop) ≃ ℤ) ∧
      Subsingleton (SSet.π₀ (theoriesInto L SequentialSpectrum.sphereSpectrum.{0}.loop)) := by
  let S := SequentialSpectrum.sphereSpectrum.{0}
  have h (J : SequentialSpectrum.{0}) :
      Nonempty (SSet.π₀ (theoriesInto L J) ≃ J.homotopyGroup (-2)) := by
    obtain ⟨e⟩ := nonempty_equiv_special L J
    obtain ⟨f⟩ := nonempty_mulEquiv_homotopyGroup_theoryTarget 0 J (-2)
    exact ⟨e.trans f.toEquiv⟩
  constructor
  · obtain ⟨e⟩ := h S.loop.loop
    exact ⟨e.trans (((S.loop.loopHomotopyGroupEquiv (-2)).trans
      ((S.loopHomotopyGroupEquiv (-2 + 1)).trans
        SequentialSpectrum.sphereHomotopyGroupZeroEquiv.symm)).toEquiv.trans Multiplicative.toAdd)⟩
  · obtain ⟨e⟩ := h S.loop
    have := SequentialSpectrum.subsingleton_homotopyGroup_sphereSpectrum_of_neg.{0} (-2 + 1)
      (by norm_num)
    exact (e.trans (S.loopHomotopyGroupEquiv (-2)).toEquiv).subsingleton

/-- For `SO(m)` in dimension one the classes of theories are the characters of the first stable
stem, because the target is the suspension `Σ² Iℤ(1)`, which shifts the homotopy groups by two. This
is the formula outside the domain of the source, which needs `ρ₁` onto `O(1)` in dimension one. -/
theorem nonempty_equiv_character_special :
    Nonempty (SSet.π₀ (reflectionPositiveTheories (Stabilization.special (0 + 1))) ≃
      (SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup 1 →* ℂˣ)) ∧
    ∀ (J : SequentialSpectrum.{0}) (k : ℤ),
      Nonempty ((theoryTarget 0 J).homotopyGroup (k + 2) ≃* J.homotopyGroup k) := by
  refine ⟨?_, nonempty_mulEquiv_homotopyGroup_theoryTarget 0⟩
  obtain ⟨c⟩ := nonempty_equiv_special (Stabilization.special (0 + 1)).reflectionLift andersonDual
  obtain ⟨e⟩ := nonempty_mulEquiv_homotopyGroup_theoryTarget 0 andersonDual (-2)
  obtain ⟨d⟩ := AndersonSpectrumSanity.nonempty_mulEquiv_andersonDual le_rfl
  exact ⟨c.trans (e.trans d).toEquiv⟩

/-- There is more than one theory for `SO(m)` in dimension one, as the Hopf map is not zero. -/
theorem nontrivial_special :
    Nontrivial (SSet.π₀ (reflectionPositiveTheories (Stabilization.special (0 + 1)))) := by
  obtain ⟨c⟩ := nonempty_equiv_special (Stabilization.special (0 + 1)).reflectionLift andersonDual
  obtain ⟨e⟩ := nonempty_mulEquiv_homotopyGroup_theoryTarget 0 andersonDual (-2)
  have := AndersonSpectrumSanity.nontrivial_andersonDual
  exact (c.trans e.toEquiv).nontrivial

/-! ### The groups `O(m)` -/

/-- The effect of a class of maps of spectra on homotopy groups. -/
abbrev onGroup {X Y : SequentialSpectrum.{0}} (k : ℤ) (u : SequentialSpectrum.HomotopyClasses X Y) :
    X.homotopyGroup k →* Y.homotopyGroup k :=
  ((SequentialSpectrum.hoHomotopyGroupCommGrp k).map u).hom

theorem onGroup_map_comp {X Y Z : SequentialSpectrum.{0}} (k : ℤ) (f : X ⟶ Y)
    (u : SequentialSpectrum.HomotopyClasses Y Z) (v : X.homotopyGroup k) :
    onGroup k (SequentialSpectrum.toHomotopyCategory.map f ≫ u) v =
      onGroup k u (f.homotopyGroupMap k v) :=
  DFunLike.congr_fun (congrArg CommGrpCat.Hom.hom ((SequentialSpectrum.hoHomotopyGroupCommGrp
    k).map_comp (SequentialSpectrum.toHomotopyCategory.map f) u)) v

theorem onGroup_comp_map {X Y Z : SequentialSpectrum.{0}} (k : ℤ)
    (u : SequentialSpectrum.HomotopyClasses X Y) (f : Y ⟶ Z) (v : X.homotopyGroup k) :
    onGroup k (u ≫ SequentialSpectrum.toHomotopyCategory.map f) v =
      f.homotopyGroupMap k (onGroup k u v) :=
  DFunLike.congr_fun (congrArg CommGrpCat.Hom.hom ((SequentialSpectrum.hoHomotopyGroupCommGrp
    k).map_comp u (SequentialSpectrum.toHomotopyCategory.map f))) v

/-- Restriction along an equivariant map restricts the underlying maps. -/
theorem map_comp_underlying {X X' : GSpectrum.{0} ℤˣ} (f : X' ⟶ X) (Y : GSpectrum.{0} ℤˣ) :
    equivariantMaps.map f (𝟙 Y) ≫ underlying X' Y = underlying X Y ≫ restriction f.hom _ :=
  (map_underlying f (𝟙 Y)).trans (congrArg (underlying X Y ≫ ·)
    ((congrArg (restriction f.hom _ ≫ ·) ((spectrumMapsFunctor.obj _).map_id _)).trans
      (Category.comp_id _)))

/-- The map of spectra under an equivariant map to `A^γ ∧ S^{σ-1}`, with the values in the
equivalent spectrum `Ω (A ∧ S¹)`. -/
abbrev underlyingFamily (X : GSpectrum.{0} ℤˣ) (A : SequentialSpectrum.{0}) :
    equivariantMaps X (barStarTwist A) ⟶ spectrumMaps X.toSequentialSpectrum A.suspension.loop :=
  equivariantMaps.map (𝟙 X) (familyEval A) ≫ underlying X (familyTarget A)

section Bulk

variable {D : PositivitySpan (GSpectrum.trivial ℤˣ)} {A : SequentialSpectrum.{0}}
  (x : SSet.π₀ (positivityPullback D A))

/-- The class of the map under the theory with reflection structure of a theory on a span. -/
def bulkClass : SequentialSpectrum.HomotopyClasses D.bulk.toSequentialSpectrum A.suspension.loop :=
  homotopyClassesEquiv _ _
    (SSet.mapπ₀ (underlyingFamily D.bulk A) (SSet.mapπ₀ (hoPullback.fst _ _) x))

/-- On the boundary the map under the theory is that of its positive part. -/
theorem incl_comp_bulkClass : SequentialSpectrum.toHomotopyCategory.map D.incl.hom ≫ bulkClass x =
    SequentialSpectrum.toHomotopyCategory.map D.proj.hom ≫
      positiveClassesEquiv _ _ (SSet.mapπ₀ (hoPullback.snd _ _) x) ≫
        SequentialSpectrum.toHomotopyCategory.map A.loopUnit := by
  let Q := SequentialSpectrum.toHomotopyCategory.{0}
  let y : SSet.π₀ (positiveMaps D.positive A) := SSet.mapπ₀ (hoPullback.snd _ _) x
  let r : SSet.π₀ (equivariantMaps D.bulk (barStarTwist A)) := SSet.mapπ₀ (hoPullback.fst _ _) x
  have e₀ : equivariantMaps.map (𝟙 _) (familyEval A) ≫ equivariantMaps.map D.incl (𝟙 _) =
      equivariantMaps.map D.incl (familyEval A) := by
    rw [← equivariantMaps.map_comp, Category.comp_id, Category.comp_id]
  have e₁ : equivariantMaps.map D.incl (familyEval A) ≫ underlying _ _ =
      underlyingFamily D.bulk A ≫ restriction D.incl.hom _ :=
    (congrArg (· ≫ underlying _ _) e₀.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (map_comp_underlying D.incl _)).trans (Category.assoc _ _ _).symm))
  have e₂ : (positiveMaps.toFamily D.positive A ≫ equivariantMaps.map D.proj (𝟙 _)) ≫
      underlying _ _ = positiveMaps.toMap D.positive A ≫
        (spectrumMapsFunctor.obj (op D.positive)).map A.loopUnit ≫ restriction D.proj.hom _ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (map_comp_underlying D.proj _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (toFamily_underlying _ A)).trans
        (Category.assoc _ _ _))))
  have h := (congrArg (fun k => SSet.mapπ₀ k r) e₁).symm.trans
    ((SSet.mapπ₀_comp_apply _ _ r).trans ((congrArg (SSet.mapπ₀ (underlying _ _))
      (mapπ₀_hoPullback_fst_comp _ _ x)).trans ((SSet.mapπ₀_comp_apply _ _ y).symm.trans
        (congrArg (fun k => SSet.mapπ₀ k y) e₂))))
  refine (homotopyClassesEquiv_op_map _ _ _).symm.trans ((congrArg (homotopyClassesEquiv _ _)
    ((SSet.mapπ₀_comp_apply _ _ r).symm.trans (h.trans ((SSet.mapπ₀_comp_apply _ _ y).trans
      (SSet.mapπ₀_comp_apply _ _ _))))).trans ((homotopyClassesEquiv_op_map _ _ _).trans ?_))
  exact congrArg (Q.map D.proj.hom ≫ ·) (homotopyClassesEquiv_map _ _ _)

/-- The map under the theory is invariant under the involution of the bulk. -/
theorem actMap_comp_bulkClass :
    SequentialSpectrum.toHomotopyCategory.map (D.bulk.actMap (-1)) ≫ bulkClass x = bulkClass x := by
  let Q := SequentialSpectrum.toHomotopyCategory.{0}
  have ha : (familyTarget A).actMap (-1) = 𝟙 _ := by
    have hs (n : ℕ) : ∀ y, ((GSpectrum.trivial ℤˣ).obj A).suspension.act n (-1) y = y :=
      Quot.ind fun _ => rfl
    exact SequentialSpectrum.hom_ext fun n l => Path.ext (funext fun t => hs n _)
  have hc : bulkClass x = homotopyClassesEquiv _ _ (SSet.mapπ₀ (underlying _ _) (SSet.mapπ₀
      (equivariantMaps.map (𝟙 _) (familyEval A)) (SSet.mapπ₀ (hoPullback.fst _ _) x))) :=
    congrArg (homotopyClassesEquiv _ _) (SSet.mapπ₀_comp_apply _ _ _)
  refine (congrArg (_ ≫ ·) hc).trans ((underlying_comm _ (-1)).trans ?_)
  exact (congrArg₂ (· ≫ ·) hc.symm ((congrArg Q.map ha).trans (Q.map_id _))).trans
    (Category.comp_id _)

/-- If the involution inverts the homotopy of the bulk, the map under the theory is one on homotopy
groups without torsion. -/
theorem onGroup_bulkClass (k : ℤ)
    (hb : ∀ w, SequentialSpectrum.Hom.homotopyGroupMap (D.bulk.actMap (-1)) k w = w⁻¹) (w) :
    onGroup k (bulkClass x) w * onGroup k (bulkClass x) w = 1 := by
  have h : onGroup k (bulkClass x) w⁻¹ = onGroup k (bulkClass x) w :=
    (congrArg (onGroup k (bulkClass x)) (hb w).symm).trans
      ((onGroup_map_comp k _ _ w).symm.trans
        (congrArg (fun f => onGroup k f w) (actMap_comp_bulkClass x)))
  exact mul_eq_one_iff_eq_inv.2 (h.symm.trans (map_inv _ _))

/-- The values of the positive part are of order two if the involution inverts the homotopy of the
bulk. -/
theorem positive_mul_self (k : ℤ) (hp : Function.Surjective (D.proj.hom.homotopyGroupMap k))
    (hb : ∀ w, SequentialSpectrum.Hom.homotopyGroupMap (D.bulk.actMap (-1)) k w = w⁻¹)
    (z : D.positive.homotopyGroup k) :
    onGroup k (positiveClassesEquiv _ _ (SSet.mapπ₀ (hoPullback.snd _ _) x)) z *
      onGroup k (positiveClassesEquiv _ _ (SSet.mapπ₀ (hoPullback.snd _ _) x)) z = 1 := by
  obtain ⟨v, rfl⟩ := hp z
  have h : onGroup k (bulkClass x) (D.incl.hom.homotopyGroupMap k v) =
      A.loopUnit.homotopyGroupMap k (onGroup k (positiveClassesEquiv _ _
        (SSet.mapπ₀ (hoPullback.snd _ _) x)) (D.proj.hom.homotopyGroupMap k v)) :=
    (onGroup_map_comp k D.incl.hom _ v).symm.trans
      ((congrArg (fun f => onGroup k f v) (incl_comp_bulkClass x)).trans
        ((onGroup_map_comp k D.proj.hom _ v).trans (onGroup_comp_map k _ A.loopUnit _)))
  refine (A.weakEquivalences_loopUnit k).1 ((map_mul _ _ _).trans (Eq.trans ?_ (map_one _).symm))
  exact (congrArg₂ (· * ·) h.symm h.symm).trans (onGroup_bulkClass x k hb _)

end Bulk

/-- For the groups `O(m)` the involution inverts the homotopy of the bulk, smashed with
`S^{σ-1}`. -/
theorem homotopyGroupMap_actMap_full {m : ℕ} (L : (Stabilization.full (m + 1)).ReflectionLift)
    (k : ℤ) (w) :
    SequentialSpectrum.Hom.homotopyGroupMap ((deltaSpan.obj (L.span 0)).bulk.actMap (-1)) k w =
      w⁻¹ := by
  obtain ⟨v, rfl⟩ := (SequentialSpectrum.weakEquivalences_loopUnit
    (L.span 0).bulk.toSequentialSpectrum k).2 w
  refine (GSpectrum.homotopyGroupMap_actHom_deltaTwist (L.span 0).bulk k v).trans ?_
  refine congrArg (fun y => (SequentialSpectrum.Hom.homotopyGroupMap _ k y)⁻¹) ?_
  have hb := ExtendedSanity.bijective_extendedHom_full (m + 1)
  obtain ⟨γ₀, hγ₀⟩ := (hb 0).2 (-1, 1)
  let T := Stabilization.full (m + 1)
  refine StiefelThom.homotopyGroupMap_actMap_eq_self (sign (T.extendedRep 0))
    (rotation (T.extendedRep 0)) (T.extendedEmbedding 0).toMonoidHom
    (congrArg Prod.fst hγ₀) (congrArg Prod.snd hγ₀) (fun g => (hb 1).1 ?_) true k v
  have e : T.extendedHom 1 ((T.extendedEmbedding 0).toMonoidHom γ₀) = (-1, 1) :=
    (congrArg (fun a : ℤˣ × Matrix.orthogonalGroup (Fin (m + 1 + 0)) ℝ =>
      ((a.1, Matrix.orthogonalGroup.succEmbedding (m + 1 + 0) a.2) :
        ℤˣ × Matrix.orthogonalGroup (Fin (m + 1 + 1)) ℝ)) hγ₀).trans (Prod.ext rfl (map_one _))
  rw [map_mul, map_mul, e]
  exact Prod.ext (mul_comm _ _) ((one_mul _).trans (mul_one _).symm)

/-- On unoriented manifolds the positive part of a theory is of order two: the numbers that such a
theory takes are signs. -/
theorem positive_mul_self_full {m : ℕ} (L : (Stabilization.full (m + 1)).ReflectionLift)
    {J : SequentialSpectrum.{0}} (x : SSet.π₀ (theoriesInto L J)) (k : ℤ)
    (z : (L.span 0).positive.loop.homotopyGroup k) :
    onGroup k (positiveClassesEquiv _ _ (SSet.mapπ₀ (positiveTheory _ _) x)) z *
      onGroup k (positiveClassesEquiv _ _ (SSet.mapπ₀ (positiveTheory _ _) x)) z = 1 := by
  rw [positiveTheory_eq]
  exact positive_mul_self (D := deltaSpan.obj (L.span 0)) x k
    (MorphismProperty.comp_mem (GSpectrum.borelWeakEquivalences ℤˣ) _ _
      (FurtherNotions.ReflectionComparison.borelWeakEquivalences_deltaTwist_map _
        (L.borelWeakEquivalences_span_proj 0)) (borelWeakEquivalences_deltaEval _) k).2
    (homotopyGroupMap_actMap_full L k) z

/-- On unoriented manifolds the positive definite part of a reflection positive theory is of order
two: the numbers that such a theory takes are signs. -/
theorem toPositive_mul_self_full {m : ℕ}
    (x : SSet.π₀ (reflectionPositiveTheories (Stabilization.full (m + 1)))) (k : ℤ)
    (z : ((Stabilization.full (m + 1)).lowerSpectrum 0).shiftOne.loop.homotopyGroup k) :
    onGroup k (positiveClassesEquiv _ _ (SSet.mapπ₀ (toPositive _) x)) z *
      onGroup k (positiveClassesEquiv _ _ (SSet.mapπ₀ (toPositive _) x)) z = 1 := by
  have h := positive_mul_self_full (J := andersonDual) (Stabilization.full (m + 1)).reflectionLift
    x k z
  rw [positiveTheory_eq] at h
  exact h

/-- For `O(m)` in dimension one a map out of the positive spectrum need not be the positive part of
a theory. -/
theorem exists_positive_not_theory_full :
    ∃ (L : (Stabilization.full (0 + 1)).ReflectionLift) (J : SequentialSpectrum.{0})
      (p : SequentialSpectrum.HomotopyClasses (L.span 0).positive.loop (theoryTarget 0 J)),
      ∀ x : SSet.π₀ (theoriesInto L J),
        positiveClassesEquiv _ _ (SSet.mapπ₀ (positiveTheory _ _) x) ≠ p := by
  let T := Stabilization.full (0 + 1)
  obtain ⟨L⟩ := ReflectionLiftSanity.nonempty_reflectionLift_full 0
  let Z := (L.span 0).positive.loop
  let w : theoryTarget 0 Z.loop.loop ⟶ Z :=
    SequentialSpectrum.suspensionMap Z.loop.loopCounit ≫ Z.loopCounit
  have hw : SequentialSpectrum.weakEquivalences w :=
    SequentialSpectrum.weakEquivalences.comp_mem _ _
      (SequentialSpectrum.weakEquivalences_suspensionMap _
        (SequentialSpectrum.weakEquivalences_loopCounit _))
      (SequentialSpectrum.weakEquivalences_loopCounit _)
  refine ⟨L, Z.loop.loop, (Localization.Construction.wIso w hw).inv, fun x hx => ?_⟩
  -- every class in `π₀` of the positive spectrum would be of order two
  have h2 : ∀ z : Z.homotopyGroup 0, z * z = 1 := fun z => by
    have h := positive_mul_self_full L x 0 z
    rw [hx] at h
    refine ((SequentialSpectrum.homotopyGroupMulEquivOfIso
      (Localization.Construction.wIso w hw).symm 0).injective ?_)
    exact (map_mul _ z z).trans (h.trans (map_one _).symm)
  -- but it contains `π₀` of the point spectrum, an infinite cyclic group
  let g : T.lowerSpectrum 0 ⟶ pointSpectrum :=
    spectrumMap (φ := (1 : T.lowerGroup 0 →* Unit))
      (fun _ => Subtype.ext (Matrix.ext fun i => i.elim0)) (f := fun _ => ()) (fun _ _ => rfl)
      continuous_const true
  let i : pointSpectrum ⟶ T.lowerSpectrum 0 :=
    spectrumMap (φ := (1 : Unit →* T.lowerGroup 0))
      (fun _ => Subtype.ext (Matrix.ext fun i => i.elim0))
      (f := fun _ => MilnorJoin.vertex 1) (fun _ _ => (one_smul _ _).symm) continuous_const true
  have hig : i ≫ g = 𝟙 _ := by
    refine SequentialSpectrum.hom_ext fun q z => ?_
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  let e := (SequentialSpectrum.homotopyGroupMulEquivOfIso
    (pointLoops.iso SequentialSpectrum.sphereFundamentalLoops) 0).trans
      SequentialSpectrum.sphereHomotopyGroupZeroEquiv.symm
  let z₀ := e.symm (Multiplicative.ofAdd 1)
  let s : T.lowerSpectrum 0 ⟶ Z :=
    (T.lowerSpectrum 0).loopUnit ≫ SequentialSpectrum.loopMap (lowerShift T 0)
  have hs : Function.Injective (s.homotopyGroupMap 0) :=
    (SequentialSpectrum.weakEquivalences.comp_mem _ _
      (SequentialSpectrum.weakEquivalences_loopUnit _)
      ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2
        (weakEquivalences_suspensionToShift _)) 0).1
  have h1 : i.homotopyGroupMap 0 z₀ * i.homotopyGroupMap 0 z₀ = 1 :=
    hs ((map_mul _ _ _).trans ((h2 _).trans (map_one _).symm))
  have h3 : z₀ * z₀ = 1 := by
    have h := congrArg (g.homotopyGroupMap 0) h1
    rw [map_mul, map_one, ← SequentialSpectrum.Hom.homotopyGroupMap_comp, hig] at h
    exact (congrArg₂ (· * ·) (SequentialSpectrum.Hom.homotopyGroupMap_id 0 _)
      (SequentialSpectrum.Hom.homotopyGroupMap_id 0 _)).symm.trans h
  have h4 := congrArg e h3
  rw [map_mul, map_one, e.apply_symm_apply] at h4
  exact absurd (congrArg Multiplicative.toAdd h4) (by decide)

/-- For a map `i : B → M` that kills an element of `π_{m-1} B`, some class of maps from `B` to
`Σ^m Iℤ(1)` is not the restriction of a class on `M` that is trivial on `π_m`. -/
theorem exists_ne_comp {B M K : SequentialSpectrum.{0}} {m : ℤ} (hK : K.IsAndersonDual m)
    (i : SequentialSpectrum.HomotopyClasses B M)
    (hB : ∀ a : B.homotopyGroup (m - 1) →* Multiplicative ℂ, a = 1) {t : B.homotopyGroup (m - 1)}
    (ht : t ≠ 1) (hit : onGroup (m - 1) i t = 1) :
    ∃ v : SequentialSpectrum.HomotopyClasses B K, ∀ u : SequentialSpectrum.HomotopyClasses M K,
      onGroup m u = 1 → i ≫ u ≠ v := by
  obtain ⟨Φ, hΦ₁, hΦ₂, hΦ₃⟩ := hK.exists_exact
  obtain ⟨χ, -, -, hχ, -⟩ := FurtherProofs.ReflectionComparison.exists_character_ne_one ht
  refine ⟨Multiplicative.toAdd (Φ B χ), fun u hu h => hχ (Units.ext ?_)⟩
  obtain ⟨ψ, hψ⟩ := (hΦ₂ M u).1 hu
  have h₁ : Φ B (ψ.comp (onGroup (m - 1) i)) = Φ B χ :=
    (hΦ₃ M B i ψ).trans (congrArg Multiplicative.ofAdd
      ((congrArg (fun x => i ≫ Multiplicative.toAdd x) hψ).trans h))
  obtain ⟨a, ha⟩ := (hΦ₁ B (χ / ψ.comp (onGroup (m - 1) i))).1
    ((map_div (Φ B) _ _).trans (div_eq_one.2 h₁.symm))
  have h₂ := ha t
  have h₃ : ψ.comp (onGroup (m - 1) i) t = 1 := (congrArg ψ hit).trans (map_one ψ)
  rw [hB a, MonoidHom.div_apply, h₃, div_one] at h₂
  exact h₂.trans Complex.exp_zero

/-- The first homotopy group of the sphere spectrum has no homomorphisms to `ℂ` if there is an
Anderson dual. -/
theorem eq_one_of_isAndersonDual {d : ℤ} {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual d)
    (a : SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup 1 →* Multiplicative ℂ) : a = 1 := by
  obtain ⟨H, -, θ, -, -, hH, hR, -⟩ := hJ
  obtain ⟨e⟩ := SequentialSpectrum.nonempty_mulEquiv_homotopyGroup_neg_character H θ hR 1
  have := hH.2 (-((1 : ℕ) : ℤ)) (by norm_num)
  exact e.symm.injective (Subsingleton.elim _ _)

/-- For `O(m)` in dimension one the positive spectrum of (8.1) is the sphere spectrum. -/
theorem nonempty_iso_positive_full (L : (Stabilization.full (0 + 1)).ReflectionLift) :
    Nonempty (SequentialSpectrum.toHomotopyCategory.obj (deltaSpan.obj (L.span 0)).positive ≅
      SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum.{0}) := by
  have : Subsingleton ((Stabilization.full (0 + 1)).lowerGroup 0) := by
    refine ⟨fun a b => Subtype.ext ((ExtendedSanity.bijective_extendedHom_full (0 + 1) 0).1
      (Prod.ext (a.2.1.trans b.2.1.symm) (Subtype.ext (Matrix.ext fun i k => ?_))))⟩
    exact (a.2.2 i k (.inl (Nat.zero_le _))).trans (b.2.2 i k (.inl (Nat.zero_le _))).symm
  obtain ⟨i⟩ := nonempty_iso_loop_shiftOne ((Stabilization.full (0 + 1)).lowerRep 0)
  obtain ⟨s⟩ := TheorySpaces.nonempty_madsenTillmannSuspension_iso_sphereSpectrum
    ((Stabilization.full (0 + 1)).lowerRep 0)
  exact ⟨i.symm ≪≫ s⟩

/-- A positive theory on a span that is not the positive part of a theory, if the leg to the bulk
kills an element of the first homotopy group and the involution inverts the homotopy of the bulk. -/
theorem exists_notMem_range_snd {D : PositivitySpan (GSpectrum.trivial ℤˣ)}
    {A : SequentialSpectrum.{0}} {m k : ℤ} (hk : m - 1 = k) (hA : A.IsAndersonDual m)
    (hD : SequentialSpectrum.weakEquivalences D.proj.hom)
    (hb : ∀ w, SequentialSpectrum.Hom.homotopyGroupMap (D.bulk.actMap (-1)) m w = w⁻¹)
    (hB : ∀ a : D.positive.homotopyGroup k →* Multiplicative ℂ, a = 1)
    {t : D.boundary.toSequentialSpectrum.homotopyGroup k} (ht : t ≠ 1)
    (ht' : D.incl.hom.homotopyGroupMap k t = 1) :
    ∃ y : SSet.π₀ (positiveMaps D.positive A),
      y ∉ Set.range (SSet.mapπ₀ (hoPullback.snd _ _ : positivityPullback D A ⟶ _)) := by
  subst hk
  let Q := SequentialSpectrum.toHomotopyCategory.{0}
  let j : Q.obj D.boundary.toSequentialSpectrum ≅ Q.obj D.positive :=
    Localization.Construction.wIso D.proj.hom hD
  let l : Q.obj A ≅ Q.obj A.suspension.loop :=
    Localization.Construction.wIso A.loopUnit A.weakEquivalences_loopUnit
  let e := SequentialSpectrum.homotopyGroupMulEquivOfIso j (m - 1)
  obtain ⟨v, hv⟩ := exists_ne_comp hA (Q.map D.incl.hom) (fun a => MonoidHom.ext fun z =>
    (congrArg a (e.symm_apply_apply z)).symm.trans
      (DFunLike.congr_fun (hB (a.comp e.symm.toMonoidHom)) (e z))) ht ht'
  refine ⟨(positiveClassesEquiv D.positive A).symm (j.inv ≫ v), ?_⟩
  rintro ⟨x, hx⟩
  refine hv (bulkClass x ≫ l.inv) (MonoidHom.ext fun w => ?_) ?_
  · obtain ⟨κ, hκ, -, -⟩ := hA.exists_homotopyClasses_eq
    have h₁ : onGroup m (bulkClass x ≫ l.inv) w = onGroup m l.inv (onGroup m (bulkClass x) w) :=
      DFunLike.congr_fun (congrArg CommGrpCat.Hom.hom
        ((SequentialSpectrum.hoHomotopyGroupCommGrp m).map_comp (bulkClass x) l.inv)) w
    have h₃ : onGroup m (bulkClass x ≫ l.inv) w * onGroup m (bulkClass x ≫ l.inv) w = 1 := by
      rw [h₁, ← map_mul, onGroup_bulkClass x m hb w, map_one]
    have h₄ := congrArg (fun z => Multiplicative.toAdd (κ z)) h₃
    simp only [map_mul, map_one, toAdd_mul, toAdd_one, add_self_eq_zero] at h₄
    exact hκ (h₄.trans (map_one κ).symm)
  · have h₁ : positiveClassesEquiv D.positive A (SSet.mapπ₀ (hoPullback.snd _ _) x) = j.inv ≫ v :=
      (congrArg _ hx).trans (Equiv.apply_symm_apply _ _)
    have h₂ := (incl_comp_bulkClass x).trans
      (congrArg (fun u => Q.map D.proj.hom ≫ u ≫ Q.map A.loopUnit) h₁)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ l.inv) h₂).trans ?_)
    change (j.hom ≫ (j.inv ≫ v) ≫ l.hom) ≫ l.inv = v
    simp

/-- An element that the leg to the bulk kills is killed after smashing with `S^{σ-1}`. -/
theorem homotopyGroupMap_loopUnit_eq_one {S : PositivitySpan GSpectrum.signLoopFunctor} {k : ℤ}
    {t : S.boundary.toSequentialSpectrum.homotopyGroup k}
    (ht : S.incl.hom.homotopyGroupMap k t = 1) :
    (deltaSpan.obj S).incl.hom.homotopyGroupMap k
      (S.boundary.toSequentialSpectrum.loopUnit.homotopyGroupMap k t) = 1 :=
  (SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ k t).symm.trans
    ((congrArg (fun f => SequentialSpectrum.Hom.homotopyGroupMap f k t)
      (SequentialSpectrum.loopUnit_naturality S.incl.hom).symm).trans
        ((SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ k t).trans
          ((congrArg _ ht).trans (map_one _))))

/-- **For `O(1)` not every positive definite theory is the positive part of a theory** in dimension
one: the Hopf map dies in the Thom spectrum `Σ MTO(1)`, so that no unoriented theory has an odd
line. -/
theorem exists_notMem_range_toPositive :
    ∃ y : SSet.π₀ (positiveDefiniteTheories 1 ((Stabilization.full (0 + 1)).lowerRep 0)),
      y ∉ Set.range (SSet.mapπ₀ (toPositive (Stabilization.full (0 + 1)))) := by
  let L := (Stabilization.full (0 + 1)).reflectionLift
  have hG := (ExtendedSanity.bijective_extendedHom_full (0 + 1) 0)
  have hm : (-1 : Matrix (Fin (0 + 1 + 0)) (Fin (0 + 1 + 0)) ℝ) * -1 = 1 := by simp
  obtain ⟨g, hg⟩ := hG.2 (1, ⟨-1, (Matrix.mem_orthogonalGroup_iff _ _).2 (by simp)⟩)
  obtain ⟨t, ht, ht'⟩ := TheorySpaces.Conic.exists_ne_one_incl_eq_one L (congrArg Prod.fst hg)
    (congrArg (fun a => (a.2 : Matrix (Fin 1) (Fin 1) ℝ)) hg) (hG.1 (by
      rw [map_mul, hg, map_one]
      exact Prod.ext (one_mul _) (Subtype.ext hm)))
  have hJ := isExponentialFiber_andersonDual.isAndersonDual
  have hA : (theoryTarget 0 andersonDual).IsAndersonDual 2 := by
    simpa using! hJ.iterate_suspension (0 + 1 + 1)
  have hB (a : (deltaSpan.obj (L.span 0)).positive.homotopyGroup 1 →* Multiplicative ℂ) :
      a = 1 := by
    obtain ⟨i⟩ := nonempty_iso_positive_full L
    let e := SequentialSpectrum.homotopyGroupMulEquivOfIso i 1
    exact MonoidHom.ext fun z => (congrArg a (e.symm_apply_apply z)).symm.trans
      (DFunLike.congr_fun (eq_one_of_isAndersonDual hJ (a.comp e.symm.toMonoidHom)) (e z))
  have h₁ : (L.span 0).boundary.toSequentialSpectrum.loopUnit.homotopyGroupMap 1 t ≠ 1 := fun h =>
    ht ((SequentialSpectrum.weakEquivalences_loopUnit _ 1).1 (h.trans (map_one _).symm))
  exact exists_notMem_range_snd (by norm_num) hA
    (TheorySpaces.borelWeakEquivalences_deltaSpan_proj _) (homotopyGroupMap_actMap_full L 2) hB h₁
      (homotopyGroupMap_loopUnit_eq_one ht')

end

end FurtherNotions.TheorySpacesSanity
