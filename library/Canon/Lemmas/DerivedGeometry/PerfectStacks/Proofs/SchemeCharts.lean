import Canon.Lemmas.DerivedGeometry.AffineMorphism.OpenIntersection
import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.AffinePushforwardHomology
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoverPoints
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive

/-!
# Finitely many affine charts of sheaves

The evaluation at a dg point that is initial in an affine open is pullback to the open followed by
an equivalence, as sheaves on the affine open are the modules over the algebra of the point.  So
on a prestack with affine diagonal it has a fully faithful colimit preserving right adjoint, whose
homology at the initial point of another affine open is read at the intersection.  A finite affine
open cover thus gives finitely many evaluations with such right adjoints that jointly detect zero.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.Prestack.exists_chart_pushforward`: the right adjoint at one affine open.
* `DerivedGeometry.PerfectStacks.exists_affine_charts`: the charts of a finite affine open cover.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat InfinityCat.LocalComma

noncomputable section

namespace DerivedGeometry

namespace Prestack

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}

/-- Sheaves on a prestack with a strongly initial dg point are the modules over its algebra. -/
theorem isEquivalence_underlyingEvaluation_initial {U : Prestack k}
    {o : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (ho : IsStronglyInitial o) :
    InfinityCat.IsEquivalence (underlyingEvaluation U o) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := hM.1
  have : InnerFibration (modProj ((dgPoints.algebra U).app _ o)) :=
    ⟨MorphismProperty.of_isPullback (P := innerFibrations) (isPullback_mod _)
      (mem_innerFibrations _)⟩
  have : Quasicategory (underlying (modProj ((dgPoints.algebra U).app _ o)) : SSet.{u + 1}) :=
    quasicategory_fibre (modProj _) _
  obtain ⟨e, he, hei⟩ :=
    exists_isEquivalence_of_isStronglyInitial (isCoCartesianFibration_moduleFamilyProj k) U ho
  rwa [show underlyingEvaluation U o = e from
    (cancel_mono (underlying (modProj _)).ι).1 ((Subcomplex.lift_ι _ _).trans hei.symm)]

/-- An upward closed set is determined by a vertex that is strongly initial in it. -/
theorem eq_setOf_edge {K : SSet.{u + 1}} {P : Set (K _⦋0⦌)}
    (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P) {y : K _⦋0⦌}
    {hy : y ∈ (InfinityCat.fullSubcomplex K P).obj (op ⦋0⦌)}
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex K P : SSet.{u + 1})) ⟨y, hy⟩) :
    P = {x | Nonempty (Edge y x)} := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun ⟨e⟩ =>
    hP y x e ((vertex_mem_fullSubcomplex_iff _).1 hy)⟩
  obtain ⟨e⟩ := hinit.nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
  exact ⟨e.map (InfinityCat.fullSubcomplex K P).ι⟩

/-- **The pushforward from one affine open.**  Evaluation at a dg point that is initial in an open
has a fully faithful right adjoint that preserves small colimits, and at the initial point of
another open the homology of its values is read at a point initial in the intersection. -/
theorem exists_chart_pushforward (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdiag : HasAffineDiagonal X.proj) {P : Set (X.points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) X.proj P)
    {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (hy : y.1.1 ∈ (InfinityCat.fullSubcomplex X.points P).obj (op ⦋0⦌))
    (hinit : IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex X.points P : SSet.{u + 1})) ⟨y.1.1, hy⟩) :
    ∃ G : (underlying (modProj ((dgPoints.algebra X).app _ y)) : SSet.{u + 1}) ⟶ QCoh X,
      SSet.PreservesSmallColimits.{u} G ∧
      Nonempty ((hoFunctor.map (underlyingEvaluation X y)).toFunctor ⊣
        (hoFunctor.map G).toFunctor) ∧
      (hoFunctor.map G).toFunctor.Full ∧ (hoFunctor.map G).toFunctor.Faithful ∧
      ∀ {Q : Set (X.points _⦋0⦌)} (_ : IsZariskiOpen (animatedAlgebras.piZero k) X.proj Q)
        {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
        (hz : z.1.1 ∈ (InfinityCat.fullSubcomplex X.points Q).obj (op ⦋0⦌))
        (_ : IsStronglyInitial
          (X := (InfinityCat.fullSubcomplex X.points Q : SSet.{u + 1})) ⟨z.1.1, hz⟩),
        ∃ (w : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
          (hw : w ∈ (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
            {x | x.1.1 ∈ P ∩ Q}).obj (op ⦋0⦌)),
          IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
            {x | x.1.1 ∈ P ∩ Q} : SSet.{u + 1})) ⟨w, hw⟩ ∧
          ∀ b n, (∀ a, ((valueTuple X (G.app _ b) z).obj a).toDGModule.HomologyVanishes n) ↔
            ∀ a, ((valueTuple X (G.app _ b) w).obj a).toDGModule.HomologyVanishes n := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have hP' : ∀ a b, Edge a b → a ∈ P → b ∈ P := fun _ _ e => hP.mem_of_edge e
  let U := subprestack X hP'
  let j : U ⟶ X := subprestackMap X hP'
  let o : (dgPoints U : SSet.{u + 1}) _⦋0⦌ := ⟨(⟨y.1.1, hy⟩, y.1.2), y.2⟩
  have ho : IsStronglyInitial o := isStronglyInitial_dgPoint_of_point hT U hinit
  have hoy : (dgPointsMap j).app _ o = y := rfl
  have hj : SSet.leftFibrations (dgPointsMap j) := leftFibrations_dgPointsMap_subprestackMap X hP'
  have haff := isAffineMorphism_dgPointsMap_of_isStronglyInitial hT hdiag j hj ⟨_, hinit⟩
  obtain ⟨hXs, -, -⟩ := qcoh_stable_cocomplete hM exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange X
  obtain ⟨hUs, -, -⟩ := qcoh_stable_cocomplete hM exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange U
  have hX := hXs.quasicategory
  have hU := hUs.quasicategory
  obtain ⟨Gj, adjj, hmono, -, hGjc, hval⟩ := exists_affinePushforward j hj haff hX hU
  have hinv := hmono (mono_dgPointsMap_subprestackMap X hP')
  -- sheaves on the open are the modules at the point
  have hE := isEquivalence_underlyingEvaluation_initial (U := U) ho
  have hD : Quasicategory (underlying (modProj ((dgPoints.algebra X).app _ y)) : SSet.{u + 1}) :=
    hE.2.1
  let D : SSet.QCat.{u + 1} :=
    ⟨(underlying (modProj ((dgPoints.algebra X).app _ y)) : SSet.{u + 1}), hD⟩
  let E : (⟨_, hU⟩ : SSet.QCat.{u + 1}) ⟶ D := ObjectProperty.homMk (underlyingEvaluation U o)
  obtain ⟨Ψ, ⟨a₁⟩, -, -, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence (Φ := E) hE
  obtain ⟨adjE⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 ⟨a₁⟩
  obtain ⟨adj⟩ := Adjunction.nonempty_comp adjj adjE
  have hev : underlyingPullback j ≫ underlyingEvaluation U o = underlyingEvaluation X y := by
    refine (cancel_mono (underlying (modProj ((dgPoints.algebra X).app _ y))).ι).1 ?_
    refine Eq.trans ?_ (Subcomplex.lift_ι _ _).symm
    have h : pullback j ≫ evaluation U o ≫ (Mod ((dgPoints.algebra X).app _ y)).ι =
        evaluation X y ≫ (Mod ((dgPoints.algebra X).app _ y)).ι := pullback_evaluation_ι j o
    have h' : pullback j ≫ evaluation U o = evaluation X y :=
      (cancel_mono (Mod ((dgPoints.algebra X).app _ y)).ι).1 ((Category.assoc _ _ _).trans h)
    rw [← h']
    rfl
  obtain ⟨ffj⟩ := adjj.isInvertibleTransformation_counit_iff_fullyFaithful.1 hinv
  have hΨe : InfinityCat.IsEquivalence Ψ.hom := by
    have := D.property
    have h : AreNaturallyEquivalent (Ψ.hom ≫ E.hom) (𝟙 D.obj) :=
      areNaturallyEquivalent_of_isIso ε.hom (hm := ε.isIso_hom)
    exact hE.of_comp_right
      ((isEquivalence_of_isIso (𝟙 D.obj)).of_areNaturallyEquivalent h.symm)
  have := isEquivalence_hoFunctor_map hΨe
  have hG : (hoFunctor.map (Ψ.hom ≫ Gj.hom)).toFunctor =
      (hoFunctor.map Ψ.hom).toFunctor ⋙ HoCat.functor Gj := by
    rw [Functor.map_comp]
    rfl
  have ff : (hoFunctor.map (Ψ.hom ≫ Gj.hom)).toFunctor.FullyFaithful := by
    rw [hG]
    exact (Functor.FullyFaithful.ofFullyFaithful _).comp ffj
  refine ⟨Ψ.hom ≫ Gj.hom,
    PresentableObj.preservesSmallColimits_comp hΨe.preservesSmallColimits hGjc,
    ⟨?_⟩, ff.full, ff.faithful, fun {Q} hQ z hz hzinit => ?_⟩
  · rw [← hev]
    exact adj.homotopyCategoryAdjunction
  -- the initial point of the intersection
  have : Quasicategory (dgPoints X : SSet.{u + 1}) := quasicategory_dgPoints X
  obtain ⟨hy', hy''⟩ := isStronglyInitial_dgPoints_of_open hT hP hy hinit
  obtain ⟨hz', hz''⟩ := isStronglyInitial_dgPoints_of_open hT hQ hz hzinit
  let P' : Set ((dgPoints X : SSet.{u + 1}) _⦋0⦌) := {x | x.1.1 ∈ P}
  let Q' : Set ((dgPoints X : SSet.{u + 1}) _⦋0⦌) := {x | x.1.1 ∈ Q}
  have hup : ∀ {R : Set (X.points _⦋0⦌)}, IsZariskiOpen (animatedAlgebras.piZero k) X.proj R →
      SSet.leftFibrations (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
        {x | x.1.1 ∈ R}).ι := fun hR =>
    leftFibrations_fullSubcomplex_ι _ fun _ _ e =>
      hR.mem_of_edge (e.map ((dgPoints X).ι ≫ fst _ _))
  obtain ⟨s, hs, hsz⟩ := exists_isStronglyInitial_slice z
  obtain ⟨v, hv⟩ := (exists_isStronglyInitial_pointFibreProduct_iff (dgPointsMap j) z).1 (haff z)
  obtain ⟨t, ht, htv⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback hj
    (altSlice.leftFibrations_forget _) (hup hP) (hup hQ) ho hs hy'' hz'' hoy.symm hsz.symm hv
  let c := (Limits.pullback.fst (dgPointsMap j) (altSlice.forget _)).app _ v
  let φ := (isPullback_fullSubcomplex_inter Q' P').isoPullback
  let t' := φ.inv.app _ t
  have ht' : IsStronglyInitial t' := (isStronglyInitial_app_iff_of_isIso φ.inv t).2 ht
  have hswap : Q' ∩ P' = {x | x.1.1 ∈ P ∩ Q} := Set.inter_comm Q' P'
  have key : ∀ {R} (_ : Q' ∩ P' = R), ∃ hw, IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) R : SSet.{u + 1}))
        ⟨t'.1, hw⟩ := by
    rintro _ rfl
    exact ⟨t'.2, ht'⟩
  obtain ⟨hw, hwinit⟩ := key hswap
  refine ⟨t'.1, hw, hwinit, fun b n => ?_⟩
  have htc : t'.1 = (dgPointsMap j).app _ c := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      ((isPullback_fullSubcomplex_inter Q' P').isoPullback_inv_fst) (op ⦋0⦌)) t
    rw [NatTrans.comp_app_apply] at e
    exact (congrArg Subtype.val e).trans htv
  rw [htc, ← valueTuple_pullback j, NatTrans.comp_app_apply]
  refine (forall_homologyVanishes_affinePushforward_iff hq (hval hq z v hv) _ n).trans ?_
  -- pushing forward and restricting back changes nothing
  have := ffj.full
  have := ffj.faithful
  have i := asIso (adjj.homotopyCategoryAdjunction.counit.app
    (SSet.hoObj (Ψ.hom.app _ b) : hoFunctor.obj (QCoh U : SSet.{u + 1})))
  let i' := (hoFunctor.map (underlyingEvaluation U c)).toFunctor.mapIso i
  exact ⟨forall_tupleOf_of_retract ⟨i'.hom, i'.inv, i'.hom_inv_id⟩
      (fun M => M.HomologyVanishes n) (fun g h hg hN => hN.of_maps g h hg),
    forall_tupleOf_of_retract ⟨i'.inv, i'.hom, i'.inv_hom_id⟩
      (fun M => M.HomologyVanishes n) (fun g h hg hN => hN.of_maps g h hg)⟩

end Prestack

namespace PerfectStacks

open Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **The affine charts of a finite affine open cover**: finitely many evaluations with fully
faithful colimit preserving right adjoints that jointly detect zero, with the homology of the
values of the right adjoints at the intersections. -/
theorem exists_affine_charts (hT : InfinityCat.IsEquivalence (toAnimated k)) (X : Prestack k)
    (hdiag : HasAffineDiagonal X.proj)
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj) :
    ∃ (m : ℕ) (c : Fin m → (dgPoints X : SSet.{u + 1}) _⦋0⦌)
      (G : ∀ i, (underlying (modProj ((dgPoints.algebra X).app _ (c i))) : SSet.{u + 1}) ⟶ QCoh X),
      (∀ i, IsAffineOpenPoint X (c i).1.1) ∧
      (∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) →
        ∃ i, Nonempty (Edge (c i).1.1 x)) ∧
      (∀ i, SSet.PreservesSmallColimits.{u} (G i)) ∧
      (∀ i, SSet.PreservesSmallColimits.{u} (underlyingEvaluation X (c i))) ∧
      (∀ i, Nonempty ((hoFunctor.map (underlyingEvaluation X (c i))).toFunctor ⊣
        (hoFunctor.map (G i)).toFunctor)) ∧
      (∀ i, (hoFunctor.map (G i)).toFunctor.Full) ∧
      (∀ i, (hoFunctor.map (G i)).toFunctor.Faithful) ∧
      (∀ M, (∀ i, IsZero ((hoFunctor.map (underlyingEvaluation X (c i))).toFunctor.obj M)) →
        IsZero M) ∧
      ∀ (i : Fin m) {P Q : Set (X.points _⦋0⦌)}
        (_ : IsZariskiOpen (animatedAlgebras.piZero k) X.proj P)
        (hy : (c i).1.1 ∈ (InfinityCat.fullSubcomplex X.points P).obj (op ⦋0⦌))
        (_ : IsStronglyInitial
          (X := (InfinityCat.fullSubcomplex X.points P : SSet.{u + 1})) ⟨(c i).1.1, hy⟩)
        (_ : IsZariskiOpen (animatedAlgebras.piZero k) X.proj Q)
        {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
        (hz : z.1.1 ∈ (InfinityCat.fullSubcomplex X.points Q).obj (op ⦋0⦌))
        (_ : IsStronglyInitial
          (X := (InfinityCat.fullSubcomplex X.points Q : SSet.{u + 1})) ⟨z.1.1, hz⟩),
        ∃ (w : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
          (hw : w ∈ (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
            {x | x.1.1 ∈ P ∩ Q}).obj (op ⦋0⦌)),
          IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
            {x | x.1.1 ∈ P ∩ Q} : SSet.{u + 1})) ⟨w, hw⟩ ∧
          ∀ b n, (∀ a, ((valueTuple X ((G i).app _ b) z).obj a).toDGModule.HomologyVanishes n) ↔
            ∀ a, ((valueTuple X ((G i).app _ b) w).obj a).toDGModule.HomologyVanishes n := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_dgAlgebra k
  obtain ⟨m, c, hc, hfield⟩ := exists_dgPoints_cover hT hcov
  choose P hP hmem hinit using hc
  choose G hGc hadj hfull hfaith hvals using fun i =>
    exists_chart_pushforward hT hdiag (hP i) (hmem i) (hinit i)
  obtain ⟨hst, -, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange X
  have := hst.quasicategory
  have : ∀ i, Quasicategory
      (underlying (modProj ((dgPoints.algebra X).app _ (c i))) : SSet.{u + 1}) := fun i =>
    isStableCategory_underlying_modProj.quasicategory
  refine ⟨m, c, G, fun i => ⟨P i, hP i, hmem i, hinit i⟩, hfield, hGc, fun i => ?_, hadj, hfull,
    hfaith,
    fun M hM => ?_, fun i P' Q hP' hy hi hQ z hz hzinit => ?_⟩
  · exact (preservesSmallColimits_iff _).2 fun K hK d x hd => (hdet K hK d x hd.1).1 hd (c i)
  · let : Preadditive (hoFunctor.obj (Prestack.QCoh X : SSet.{u + 1})) := hoPreadditive hst
    let : ∀ i, Preadditive (hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra X).app _ (c i))) : SSet.{u + 1})) := fun i =>
      hoPreadditive isStableCategory_underlying_modProj
    exact isZero_of_isZero_evaluation hT (fun i => ⟨P i, hP i, hmem i, hinit i⟩) hfield M hM
  · obtain rfl : P' = P i := (eq_setOf_edge (fun _ _ e => hP'.mem_of_edge e) hi).trans
      (eq_setOf_edge (fun _ _ e => (hP i).mem_of_edge e) (hinit i)).symm
    exact hvals i hQ hz hzinit

end PerfectStacks

end DerivedGeometry

end
