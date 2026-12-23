import Canon.Lemmas.ComplementaryLemmas.DerivedFunctor.KanOpposite
import Canon.RepresentationTheory.Lie.Localization
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Left derived functors on bounded-above complexes

Let `A` be an abelian category with enough projective objects.  A functor on bounded-above complexes
that inverts the quasi-isomorphisms of complexes of projective objects has a left derived functor,
and agrees with it on complexes of projective objects.  This is the dual of Mathlib's result on
injective objects: the opposite of the category of bounded-above complexes in `A` is the category of
bounded-below complexes in the opposite category.  Every additive functor gives such a functor.

## Main results

* `ComplementaryLemmas.DerivedFunctor.hasLeftDerivedFunctor_of_projective`: existence.
* `ComplementaryLemmas.DerivedFunctor.isIso_app_of_projective`: values at complexes of projective objects.
* `ComplementaryLemmas.DerivedFunctor.hasLeftDerivedFunctor_mapMinusQ`: additive functors.
-/

noncomputable section

open CategoryTheory CochainComplex Functor Limits Opposite

namespace ComplementaryLemmas.DerivedFunctor

variable {A : Type*} [Category* A] [Abelian A]

set_option backward.isDefEq.respectTransparency.types false in
/-- A map of complexes is a quasi-isomorphism if and only if its opposite is. -/
theorem quasiIso_opEquivalence_functor_map_iff {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    QuasiIso ((opEquivalence A).functor.map f.op) ↔ QuasiIso f := by
  have key (i : ℤ) : QuasiIsoAt ((opEquivalence A).functor.map f.op) i ↔ QuasiIsoAt f (-i) := by
    rw [quasiIsoAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
      quasiIsoAt_iff' f (-(i + 1)) (-i) (-(i - 1)) (by simp; lia) (by simp; lia)]
    exact ShortComplex.quasiIso_opMap_iff
      ((HomologicalComplex.shortComplexFunctor' A (.up ℤ) (-(i + 1)) (-i) (-(i - 1))).map f)
  rw [quasiIso_iff, quasiIso_iff]
  exact ⟨fun h i ↦ by simpa using (key (-i)).mp (h (-i)), fun h i ↦ (key i).mpr (h (-i))⟩

/-- A complex is bounded above if and only if its opposite is bounded below. -/
theorem inverseImage_plus_opEquivalence_functor :
    (CochainComplex.plus Aᵒᵖ).inverseImage (opEquivalence A).functor =
      (CochainComplex.minus A).op := by
  ext K
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, (isStrictlyLE_iff _ _).mpr fun i hi ↦ ?_⟩
    have h : IsZero (K.unop.X (- -i)) :=
      (((opEquivalence A).functor.obj K).isZero_of_isStrictlyGE n (-i) (by lia)).unop
    rwa [neg_neg] at h
  · rintro ⟨n, hn⟩
    exact ⟨-n, (isStrictlyGE_iff _ _).mpr fun i hi ↦
      (K.unop.isZero_of_isStrictlyLE n (-i) (by lia)).op⟩

/-- A bounded-below complex in the opposite category is a bounded-above complex. -/
def plusOpEquivalence : Plus Aᵒᵖ ≌ (Minus A)ᵒᵖ :=
  ((opEquivalence A).congrFullSubcategory inverseImage_plus_opEquivalence_functor).symm.trans
    (CochainComplex.minus A).opEquivalence

/-- The equivalence `plusOpEquivalence` respects and reflects quasi-isomorphisms. -/
theorem inverseImage_quasiIso_plusOpEquivalence_functor :
    (Minus.quasiIso A).op.inverseImage plusOpEquivalence.functor = Plus.quasiIso Aᵒᵖ := by
  ext K L f
  refine (quasiIso_opEquivalence_functor_map_iff
    ((opEquivalence A).inverse.map f.hom).unop).symm.trans ?_
  exact (HomologicalComplex.quasiIso Aᵒᵖ (.up ℤ)).arrow_mk_iso_iff
    (Arrow.isoOfNatIso (opEquivalence A).counitIso (.mk f.hom))

/-- The equivalence `plusOpEquivalence` as a morphism for the quasi-isomorphisms. -/
def plusOpLocalizerMorphism :
    LocalizerMorphism (Plus.quasiIso Aᵒᵖ) (Minus.quasiIso A).op where
  functor := plusOpEquivalence.functor
  map := inverseImage_quasiIso_plusOpEquivalence_functor.ge

instance : (plusOpLocalizerMorphism (A := A)).functor.IsEquivalence :=
  inferInstanceAs plusOpEquivalence.functor.IsEquivalence

instance : (plusOpLocalizerMorphism (A := A)).IsInduced where
  inverseImage_eq := inverseImage_quasiIso_plusOpEquivalence_functor

variable (A) in
/-- Bounded-above complexes of projective objects, in the opposite category. -/
def projectiveLocalizerMorphism :=
  (Plus.localizerMorphism Aᵒᵖ).comp plusOpLocalizerMorphism

instance [EnoughProjectives A] : (projectiveLocalizerMorphism A).IsRightDerivabilityStructure :=
  have : (Minus.quasiIso A).RespectsIso := by
    dsimp only [Minus.quasiIso]
    infer_instance
  LocalizerMorphism.isRightDerivabilityStructure_of_equivalences
    (T := Plus.localizerMorphism Aᵒᵖ) (L := .id _) (R := plusOpLocalizerMorphism) (Iso.refl _)

/-- A bounded-above complex of projective objects comes from a complex in the source of
`projectiveLocalizerMorphism`. -/
theorem exists_iso_op_of_projective (K : Minus A) (hK : ∀ i, Projective (K.obj.X i)) :
    ∃ M, Nonempty ((projectiveLocalizerMorphism A).functor.obj M ≅ op K) := by
  let K' : Plus Aᵒᵖ := plusOpEquivalence.inverse.obj (op K)
  let M : CochainComplex (InjectiveObject Aᵒᵖ) ℤ :=
    HomologicalComplex.liftObjectProperty _ K'.obj fun i ↦
      have := hK (-i)
      inferInstanceAs (Injective (op (K.obj.X (-i))))
  obtain ⟨n, hn⟩ := K'.property
  exact ⟨⟨M, n, (isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _) _).mp hn⟩,
    ⟨plusOpEquivalence.counitIso.app (op K)⟩⟩

section

variable {H : Type*} [Category* H] {F : Minus A ⥤ H}
  (hF : ∀ ⦃K L : Minus A⦄ (f : K ⟶ L), (∀ i, Projective (K.obj.X i)) →
    (∀ i, Projective (L.obj.X i)) → Minus.quasiIso A f → IsIso (F.map f))
include hF

/-- The opposite of a functor that inverts quasi-isomorphisms of complexes of projective objects can
be derived. -/
theorem derives_op : (projectiveLocalizerMorphism A).Derives F.op := by
  intro K L f hf
  have hP (M : Plus (InjectiveObject Aᵒᵖ)) (i : ℤ) :
      Projective (((projectiveLocalizerMorphism A).functor.obj M).unop.obj.X i) :=
    inferInstanceAs (Projective (M.obj.X (-i)).obj.unop)
  have := hF ((projectiveLocalizerMorphism A).functor.map f).unop (hP L) (hP K)
    ((projectiveLocalizerMorphism A).map f hf)
  exact inferInstanceAs (IsIso (F.map ((projectiveLocalizerMorphism A).functor.map f).unop).op)

/-- **Left derived functors on bounded-above complexes exist** in an abelian category with enough
projective objects, for functors that invert quasi-isomorphisms of complexes of projective
objects. -/
theorem hasLeftDerivedFunctor_of_projective [EnoughProjectives A] :
    F.HasLeftDerivedFunctor (Minus.quasiIso A) := by
  have := (derives_op hF).hasPointwiseRightDerivedFunctor
  have := HasRightDerivedFunctor.hasLeftKanExtension F.op (Minus.quasiIso A).Q.op
    (Minus.quasiIso A).op
  exact (hasLeftDerivedFunctor_iff F (Minus.quasiIso A).Q _).mpr
    (hasRightKanExtension_of_op (Minus.quasiIso A).Q F)

/-- The left derived functor of `F` agrees with `F` on complexes of projective objects. -/
theorem isIso_app_of_projective [EnoughProjectives A] {D : Type*} [Category* D] {L : Minus A ⥤ D}
    [L.IsLocalization (Minus.quasiIso A)] (LF : D ⥤ H) (α : L ⋙ LF ⟶ F)
    [LF.IsLeftDerivedFunctor α (Minus.quasiIso A)] (K : Minus A)
    (hK : ∀ i, Projective (K.obj.X i)) : IsIso (α.app K) := by
  have := IsLeftDerivedFunctor.isRightKanExtension LF α (Minus.quasiIso A)
  let β : F.op ⟶ L.op ⋙ LF.op := NatTrans.op α
  have : LF.op.IsRightDerivedFunctor β (Minus.quasiIso A).op := ⟨isLeftKanExtension_op LF α⟩
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_op_of_projective K hK
  have h := (derives_op hF).isIso_of_isRightDerivedFunctor β M
  rw [NatTrans.isIso_app_iff_of_iso β e] at h
  exact (isIso_op_iff (α.app K)).mp h

end

variable {B : Type*} [Category* B] [Abelian B] (F : A ⥤ B) [F.Additive]

/-- An additive functor preserves quasi-isomorphisms of bounded-above complexes of projective
objects. -/
theorem quasiIso_mapHomologicalComplex_of_projective {K L : Minus A} (f : K ⟶ L)
    (hK : ∀ i, Projective (K.obj.X i)) (hL : ∀ i, Projective (L.obj.X i))
    (hf : Minus.quasiIso A f) :
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f.hom) := by
  obtain ⟨m, _⟩ := K.property
  obtain ⟨n, _⟩ := L.property
  have := isKProjective_of_projective K.obj m
  have := isKProjective_of_projective L.obj n
  obtain ⟨e, he⟩ := (IsKProjective.quasiIso_iff f.hom).mp hf
  exact homotopyEquivalences_le_quasiIso _ _ _ ⟨F.mapHomotopyEquiv e,
    congrArg (F.mapHomologicalComplex (.up ℤ)).map he⟩

/-- The left derived functor of an additive functor, with values in the derived category. -/
instance hasLeftDerivedFunctor_mapMinusQ [EnoughProjectives A] [HasDerivedCategory B] :
    F.mapMinusQ.HasLeftDerivedFunctor (Minus.quasiIso A) :=
  hasLeftDerivedFunctor_of_projective fun _ _ f hK hL hf ↦
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso B (.up ℤ)) _
      (quasiIso_mapHomologicalComplex_of_projective F f hK hL hf)

/-- The left derived functor of an additive functor, with values in the localization of
bounded-above complexes. -/
instance hasLeftDerivedFunctor_mapMinus [EnoughProjectives A] :
    (F.mapMinus ⋙ (Minus.quasiIso B).Q).HasLeftDerivedFunctor (Minus.quasiIso A) :=
  hasLeftDerivedFunctor_of_projective fun _ _ f hK hL hf ↦
    Localization.inverts (Minus.quasiIso B).Q (Minus.quasiIso B) _
      (quasiIso_mapHomologicalComplex_of_projective F f hK hL hf)

end ComplementaryLemmas.DerivedFunctor
