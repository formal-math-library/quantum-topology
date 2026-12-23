import Canon.Bridge.Proofs.InfinityCat.PrLimits.MappingPullback
import Canon.Lemmas.InfinityCat.CoherentStrictSquare
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison

/-!
# Mapping spaces of `PrL` into a strict pullback along an isofibration

Maps that preserve small colimits between presentable infinity-categories form unions of
components of the cores of all maps.  So composition with an isofibration is a Kan fibration of
the mapping spaces of `PrL`, and a strict pullback along an isofibration gives strict pullbacks
of them, since colimits in such a pullback are computed in the corners.

## Main results

* `InfinityCat.PresentableObj.isPullback_eHomWhiskerLeft`,
  `InfinityCat.PresentableObj.fibration_eHomWhiskerLeft`.
-/

universe w u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite Limits HomotopicalAlgebra

open SSet.modelCategoryQuillen

namespace InfinityCat.PresentableObj

variable (T : PresentableObj.{w, u}) {A B X : PresentableObj.{w, u}}

/-- Composition with a morphism, on mapping spaces, is composition with its map. -/
theorem eHomWhiskerLeft_ι (p : A ⟶ B) :
    eHomWhiskerLeft SSet T p ≫ (mappingSpace T B).ι =
      (mappingSpace T A).ι ≫ (ihom T.carrier).map p.1 := by
  ext d w
  change ((eHomWhiskerLeft SSet T p).app d w).1 = _
  refine (congrArg Subtype.val (CoherentNerve.eHomWhiskerLeft_app T p d w)).trans ?_
  refine Functor.functorHom_ext fun d' θ => ?_
  rfl

/-- Cocontinuity is constant on the components of the cores of maps between presentable
infinity-categories. -/
theorem preservesSmallColimits_iff_of_edge
    (e : (core (sHom T.carrier X.carrier) : SSet.{u}) _⦋1⦌) :
    SSet.PreservesSmallColimits.{w}
        ((homEquiv' T.carrier X.carrier).symm ((sHom T.carrier X.carrier).δ 1 e.1)) ↔
      SSet.PreservesSmallColimits.{w}
        ((homEquiv' T.carrier X.carrier).symm ((sHom T.carrier X.carrier).δ 0 e.1)) := by
  have hX := fun (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) =>
    hasColimitsOfShape_of_isCocomplete X.isPresentable.1 hK
  have h := CatTransfer.areNaturallyEquivalent_of_edge
    (X := (⟨T.carrier, inferInstance⟩ : SSet.QCat.{u}))
    (Y := (⟨X.carrier, inferInstance⟩ : SSet.QCat.{u}))
    (f := (homEquiv' T.carrier X.carrier).symm ((sHom T.carrier X.carrier).δ 1 e.1))
    (g := (homEquiv' T.carrier X.carrier).symm ((sHom T.carrier X.carrier).δ 0 e.1)) e
    (Subtype.ext ((homEquiv' T.carrier X.carrier).apply_symm_apply _).symm)
    (Subtype.ext ((homEquiv' T.carrier X.carrier).apply_symm_apply _).symm)
  exact ⟨fun hv => preservesSmallColimits_of_areNaturallyEquivalent hX hv h,
    fun hv => preservesSmallColimits_of_areNaturallyEquivalent hX hv h.symm⟩

/-- **Composition with an isofibration is a Kan fibration of mapping spaces of `PrL`.** -/
theorem fibration_eHomWhiskerLeft {g : A ⟶ B} (hg : IsIsofibration g.1) :
    Fibration (eHomWhiskerLeft SSet T g) := by
  have := CatObj.fibration_eHomWhiskerLeft (forget.{w, u}.obj T)
    (A := forget.{w, u}.obj A) (B := forget.{w, u}.obj B) (g := g.1) hg
  refine @fibration_inf_fullSubcomplex _ _ _ _ _ this _ _ _ ?_
    (fun e => preservesSmallColimits_iff_of_edge T e)
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  have h1 := congrArg Subtype.val (CoherentNerve.eHomWhiskerLeft_app T g d x)
  have h2 := congrArg Subtype.val (CoherentNerve.eHomWhiskerLeft_app (forget.{w, u}.obj T)
    (Y := forget.{w, u}.obj A) (Y' := forget.{w, u}.obj B) g.1 d
    ((Subcomplex.homOfLE (inf_le_left : mappingSpace T A ≤ _)).app d x))
  exact h1.trans (h2.trans rfl).symm

variable {P : PresentableObj.{w, u}} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ X} {g : B ⟶ X}

/-- A map into a strict pullback along an inner fibration preserves small colimits when its two
composites do. -/
theorem preservesSmallColimits_iff_of_isPullback (sq : IsPullback a.1 b.1 f.1 g.1)
    (hg : InnerFibration g.1) (z : T.carrier ⟶ P.carrier) :
    SSet.PreservesSmallColimits.{w} z ↔
      SSet.PreservesSmallColimits.{w} (z ≫ a.1) ∧ SSet.PreservesSmallColimits.{w} (z ≫ b.1) := by
  refine ⟨fun hz => ⟨preservesSmallColimits_comp hz a.2, preservesSmallColimits_comp hz b.2⟩,
    fun ⟨ha, hb⟩ => (preservesSmallColimits_iff z).2 fun K hK h x hc => ?_⟩
  have := hg
  have hbz := (preservesSmallColimits_iff _).1 hb K hK h x hc
  refine IsColimitCocone.of_isPullback_innerFibration sq ?_ ?_ ?_ ?_
  · rw [← Category.assoc, hc.1, SSet.const_comp]
  · rw [Category.assoc]
    exact (preservesSmallColimits_iff _).1 ha K hK h x hc
  · rw [Category.assoc]
    exact hbz
  · rw [Category.assoc, Category.assoc, ← Category.assoc]
    exact (preservesSmallColimits_iff _).1 g.2 K hK _ _ hbz

/-- **A strict pullback along an inner fibration gives one of mapping spaces of `PrL`.** -/
theorem isPullback_eHomWhiskerLeft (sq : IsPullback a.1 b.1 f.1 g.1) (hg : InnerFibration g.1) :
    IsPullback (eHomWhiskerLeft SSet T a) (eHomWhiskerLeft SSet T b)
      (eHomWhiskerLeft SSet T f) (eHomWhiskerLeft SSet T g) := by
  refine isPullback_subcomplex (sq.map (ihom T.carrier)) (eHomWhiskerLeft_ι T a)
    (eHomWhiskerLeft_ι T b) (eHomWhiskerLeft_ι T f) (eHomWhiskerLeft_ι T g)
    fun d z ha hb => ⟨mem_core_of_isPullback T.carrier hg sq z ha.1 hb.1, fun v => ?_⟩
  refine (preservesSmallColimits_iff_of_isPullback T sq hg _).2 ⟨?_, ?_⟩
  · have h := ha.2 v
    change SSet.PreservesSmallColimits.{w} ((homEquiv' _ _).symm _) at h
    erw [← NatTrans.naturality_apply] at h
    exact h
  · have h := hb.2 v
    change SSet.PreservesSmallColimits.{w} ((homEquiv' _ _).symm _) at h
    erw [← NatTrans.naturality_apply] at h
    exact h

end InfinityCat.PresentableObj
