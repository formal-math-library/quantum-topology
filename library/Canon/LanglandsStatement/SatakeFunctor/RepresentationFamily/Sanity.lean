import Canon.LanglandsStatement.SatakeFunctor.BaseColours
import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.Hopf.GeometricPoints
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.LanglandsTheory.RepresentationTests.BaseSheaves
import Canon.Lemmas.LanglandsTheory.RepresentationTests.BaseTuples
import Canon.Lemmas.LanglandsTheory.RepresentationTests.CentralProduct
import Canon.Lemmas.LanglandsTheory.RepresentationTests.CentralWitness
import Canon.Lemmas.LanglandsTheory.RepresentationTests.ColourSheaves
import Canon.Lemmas.LanglandsTheory.RepresentationTests.EmptyTarget
import Canon.Lemmas.LanglandsTheory.RepresentationTests.FamilyLaws
import Canon.Lemmas.LanglandsTheory.RepresentationTests.RanSheaves
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistAutomorphism
import Canon.Lemmas.LanglandsTheory.RepresentationTransport.Basic
import Canon.Lemmas.LanglandsTheory.Tori.TwistEquivalence
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ColourPoints
import Canon.Lemmas.SatakeTheory.Existence.PositionFibres
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.Lifts
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SplitPositions

/-!
# Tests for the families of representations

* The objects over a colour of Hecke kind are the quasi-coherent sheaves on the tuples with a map
  to `W` from the de Rham stack of their formal neighbourhood, over the locus in a power of the
  curve where different clusters are disjoint.
* The sheaves on the source's prestack over the Ran space are the limit of the objects over the
  powers of the curve.
* Over the colours of base kind the family is that of the crystals on tuples, for every target.
* Over every tuple of colours and for every prestack there are objects, the free modules; each
  lies over its tuple, and has its modules at the parts of this very tuple.
* The family is a coCartesian fibration over the operators: a symmetric monoidal category in the
  operadic form, each operation carrying sheaves to their tensor products pulled back, as its
  values on the parts show.
* For a target without points each Hecke colour has one object, so the family is not that of
  crystals on tuples alone.
* Over the one-label colour there is a sheaf with different modules at two different maps from
  the neighbourhood, so the family sees more than the tuples.
* Twisting by a local system that exchanges two values exchanges the modules at them, so it moves
  that sheaf; for the trivial action it moves nothing.
* The twists fix the crystals on tuples; a twisted sheaf has at a point the modules at the
  twisted point.
* A sheaf on a power of the target gives an object, so a representation with a sheaf on the power
  of `pt/G` does; over distinct points it has the modules of the sheaf at all families of values,
  and over coincident points an object has those of a sheaf on one copy of the target.
* Twists keep the colours and compose as the actions do, and are equivalences where the actions
  are inverse.
* On simplices of every degree a twist acts on the bundles at the marked points, and for a local
  system of the centre of a group it multiplies them by its values; on the classifying prestack of
  the multiplicative group one twist inverts automorphisms, and another multiplies them by those of
  the local system, which need not be `1`.
-/

namespace LanglandsStatement.RepresentationFamilySanity

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory
open RepresentationFamilyFixtures RepresentationPointsFixtures

noncomputable section

variable {k : Type u} [Field k] [CharZero k]

/-- Over every tuple of colours there is an object. -/
theorem exists_object (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (W : Prestack k)
    (σ : ComposableArrows FactorisationOperad.{u + 1} 0) :
    ∃ F : (representationFamily X W) _⦋0⦌, (representationFamily.proj X W).app _ F = σ :=
  ⟨casesObject _ _ σ (SSet.const ⟨true⟩), rfl⟩

omit [CharZero k] in
/-- **The modules are at the parts of the very tuples over which a simplex lies**: the source of
the map `F.2.1` that gives them is the space of the points over the parts of `F.1`, so no colour is
read at another position. -/
theorem proj_app (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (W : Prestack k)
    {d : SimplexCategoryᵒᵖ} (F : (representationFamily X W).obj d) :
    (representationFamily.proj X W).app d F = F.1 :=
  rfl

/-- The family is a coCartesian fibration over the operators, so every operation has a functor. -/
theorem isCoCartesianFibration_proj (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (W : Prestack k) : IsCoCartesianFibration (representationFamily.proj X W) :=
  LanglandsSpectral.isCoCartesianFibration_representationFamily X W

/-- Along every operator an object has a coCartesian transport whose values on parts are
coCartesian edges of modules: the pullback of the tensor product of the inputs. -/
theorem exists_transport_values (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (W : Prestack k) (σ : ComposableArrows FactorisationOperad.{u + 1} 1)
    (x : (representationFamily X W) _⦋0⦌) (hx : (representationFamily.proj X W).app _ x =
      σ.whiskerLeft (SimplexCategory.δ (1 : Fin 2)).toOrderHom.monotone.functor) :
    ∃ e : (representationFamily X W) _⦋1⦌,
      (representationFamily.proj X W).app _ e = σ ∧ (representationFamily X W).δ 1 e = x ∧
      IsCoCartesianEdge (representationFamily.proj X W) e ∧
      ∀ z, IsCoCartesianEdge (moduleFamilyProj k) (e.2.1.app (op ⦋1⦌) z) :=
  LanglandsTheory.exists_coCartesian_transport X W σ x hx

/-- The source's prestack over `Ran(X)`, of the finite subsets of points with a map to `W` from the
de Rham stack of their formal neighbourhood: it is given by its restrictions to the powers of the
curve, the spaces of tuples with such a map. -/
structure SpreadOverRan (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (W : Prestack k) where
  /-- The prestack. -/
  total : Prestack k
  /-- The finite subset of points. -/
  toRan : total ⟶ Prestack.ranSpace X
  /-- A tuple with a map from its neighbourhood, as the set of its entries with this map. -/
  restrict (I : SurjectionIndex.{u}) : spreadPrestack X W (ULift.down I).carrier ⟶ total
  isPullback (I : SurjectionIndex.{u}) : IsPullback (Prestack.Hom.points (restrict I))
    (Prestack.Hom.points (spreadProj X W _)) (Prestack.Hom.points toRan)
    (Prestack.Hom.points (LanglandsSpectral.tupleRange X _))
  diagonal {I J : SurjectionIndex.{u}} (f : I ⟶ J) :
    spreadDiagonal X W (ULift.down f).toFun ≫ restrict I = restrict J

/-- The restrictions of quasi-coherent sheaves on it to the powers of the curve. -/
def SpreadOverRan.sheaves {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {W : Prestack k}
    (Y : SpreadOverRan X W) : Cone (spreadSheaves X W) where
  pt := (Prestack.QCoh Y.total : SSet.{u + 1})
  π :=
    { app I := Prestack.underlyingPullback (Y.restrict I)
      naturality := (LanglandsTheory.restrictedSheaves Y.diagonal).π.naturality }

/-- **The family gives back the sheaves over the Ran space**: the source's prestack over `Ran(X)`
exists, its quasi-coherent sheaves are the limit of those on its restrictions to the powers of the
curve, and these are the objects of the family over the colours with one cluster. -/
theorem sheaves_over_ran (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (W : Prestack k) :
    Nonempty (SpreadOverRan X W) ∧ (∀ Y : SpreadOverRan X W, Nonempty (IsLimit Y.sheaves)) ∧
      ∀ n, ∃ F : (Prestack.QCoh (spreadPrestack X W (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) ⟶
        fibre (representationFamily.proj X W) (wholeVertex.{u} n), IsEquivalence F :=
  ⟨⟨{ total := _
      toRan := LanglandsSpectral.ranSpreadProj X W
      restrict := fun _ => LanglandsSpectral.spreadRange X W _
      isPullback := fun _ => LanglandsSpectral.isPullback_spreadRange X W _
      diagonal := fun f => LanglandsSpectral.spreadDiagonal_spreadRange X W
        (ULift.down f).surjective }⟩,
    fun Y => LanglandsTheory.nonempty_isLimit_restrictedSheaves Y.diagonal Y.isPullback,
    fun n => ⟨_, SatakeTheory.isEquivalence_fromSpreadSheaves X W n⟩⟩

/-- **Over a colour of Hecke kind the objects are quasi-coherent sheaves** on the restriction `T` of
the source's prestack to the locus `M` in a power of the curve where points of different clusters
are disjoint. -/
theorem exists_isEquivalence_fibre {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {W : Prestack k} (Y : SpreadOverRan X W) (c : FactorisationColour.{u + 1})
    (hc : c.isHecke = true) (M : Subfunctor (tupleFunctor X (ULift.{u} c.Label)))
    (hM : ∀ R x, x ∈ M.obj R ↔ IsClusterDisjoint X c fun i => x.down ⟨i⟩) {T : Prestack k}
    (j : T ⟶ Y.total)
    (q : T.points ⟶ (nerveElements (animatedAlgebras.reducedPiZero k) M.toFunctor).left)
    (sq : IsPullback (Prestack.Hom.points j) q (Prestack.Hom.points Y.toRan)
      ((elementsOverMap _ M.ι).left ≫ Prestack.Hom.points (LanglandsSpectral.tupleRange X _))) :
    ∃ F : (Prestack.QCoh T : SSet.{u + 1}) ⟶ fibre (representationFamily.proj X W)
        (ComposableArrows.mk₀ ⟨FinPtd.of 1, fun _ => c⟩), IsEquivalence F := by
  have h := Y.isPullback (ULift.up ⟨ULift.{u} c.Label⟩)
  let l := h.lift (Prestack.Hom.points j) (q ≫ (elementsOverMap _ M.ι).left) (by
    exact sq.w.trans (Category.assoc _ _ _).symm)
  have hl : l ≫ Prestack.Hom.points (Y.restrict _) = Prestack.Hom.points j := h.lift_fst _ _ _
  refine LanglandsTheory.exists_isEquivalence_fibre X W c hc M hM
    (ObjectProperty.homMk (Over.homMk l ?_)) q (.of_right (hl.symm ▸ sq) (h.lift_snd _ _ _) h)
  exact (congrArg (l ≫ ·) (Prestack.Hom.points_proj (Y.restrict _)).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans (Prestack.Hom.points_proj j)))

/-- **Over colours of base kind the family is that of the crystals on tuples.** -/
theorem exists_tupleSheaves (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (W : Prestack k) :
    ∃ φ : (tupleSheaves X : SSet.{u + 1}) ⟶ representationFamily X W,
      φ ≫ representationFamily.proj X W = (tupleSheaves X).ι ≫ sheafFamily.proj _ _ ∧
      ∀ (d : SimplexCategoryᵒᵖ) (F : (representationFamily X W).obj d),
        (∀ i a, ((((representationFamily.proj X W).app d F).obj i).colour a).isHecke = false) →
          ∃! G, φ.app d G = F :=
  ⟨representationPullback X W, by
    rw [representationPullback, Category.assoc]
    exact congrArg ((tupleSheaves X).ι ≫ ·) (sheafFamily.pullback_proj _ _ _),
    fun _ F hF => LanglandsTheory.existsUnique_representationPullback_eq F hF⟩

/-- So over the colour of base kind with one label there are different objects for every target. -/
theorem exists_ne_baseLabel (W : Prestack k) :
    ∃ F G : (representationFamily (CentralTwistFixtures.spectrum k) W) _⦋0⦌,
      F.1 = LanglandsTheory.baseLabel ∧ G.1 = LanglandsTheory.baseLabel ∧ F ≠ G := by
  obtain ⟨φ, hφ, h⟩ := exists_tupleSheaves (CentralTwistFixtures.spectrum k) W
  obtain ⟨F, G, hF, hG, hne⟩ := LanglandsTheory.exists_ne_tupleSheaves k
  have e (F) : (φ.app (op ⦋0⦌) F).1 = F.1.1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋0⦌)) F :)
  have hb : ∀ i a, (((φ.app (op ⦋0⦌) G).1.obj i).colour a).isHecke = false := by
    rw [(e G).trans hG]
    exact fun _ _ => rfl
  exact ⟨φ.app _ F, φ.app _ G, (e F).trans hF, (e G).trans hG, fun he =>
    hne ((h _ (φ.app _ G) hb).unique he rfl)⟩

/-- A sheaf on the power of the target pulls back along the bundles at the marked points to an
object over the colour with that many labels. -/
def pullbackObject (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) {W : Prestack k} (n : ℕ)
    (E : (Prestack.QCoh (prestackPower W (n + 1)) : SSet.{u + 1}) _⦋0⦌) :
    (representationFamily X W) _⦋0⦌ :=
  ⟨wholeVertex n, markedEvaluation X W n ≫ Prestack.sectionMap _ E, by
    refine ⟨?_, fun e _ =>
      Prestack.isCoCartesianEdge_sectionMap E ((markedEvaluation X W n).app _ e)⟩
    have h : markedEvaluation X W n ≫ Prestack.dgPoints.algebra (prestackPower W (n + 1)) =
        wholePartPoints.algebra X W n := by
      rw [markedEvaluation, toDgPoints]
      exact (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)
    rw [Category.assoc, Prestack.sectionMap_proj, comp_lift, SSet.comp_const, h, partPoints.base]
    refine congrArg (lift _) ?_
    rw [toFinPtd_vertex]
    ext d x
    rfl⟩

/-- Every representation of a power of `G` with a sheaf on the power of `pt/G` gives an object of
the family, over the colour with that many labels. -/
theorem exists_object_representation (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
    (η : classifyingPoints k H ⟶ BG.obj) (n : ℕ) (V : PowerRepresentation k H (n + 1))
    (E : (Prestack.QCoh (prestackPower BG (n + 1)) : SSet.{u + 1}) _⦋0⦌)
    (hE : IsRepresentationSheaf (powerClassifyingMap η (n + 1)) V E) :
    ∃ F : (representationFamily X BG) _⦋0⦌,
      (representationFamily.proj X BG).app _ F = wholeVertex.{u} n ∧
        IsGivenByRepresentation X η n V F := by
  refine ⟨pullbackObject X n E, rfl, rfl, E, hE, ?_⟩
  have : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  exact (Category.id_comp (markedEvaluation X BG n ≫ Prestack.sectionMap _ E)).symm ▸
    CatTransfer.areNaturallyEquivalentOver_rfl (q := moduleFamilyProj k) _

omit [CharZero k] in
/-- **A target without points leaves one object** over each colour of Hecke kind. -/
theorem object_unique_emptyTarget (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) {n : ℕ}
    (F G : (representationFamily X (LanglandsTheory.emptyPrestack k)) _⦋0⦌)
    (hF : (representationFamily.proj X (LanglandsTheory.emptyPrestack k)).app _ F = wholeVertex n)
    (hG : (representationFamily.proj X (LanglandsTheory.emptyPrestack k)).app _ G = wholeVertex n) :
    F = G :=
  LanglandsTheory.representationFamily_eq_of_isEmpty X _ LanglandsTheory.isEmpty_emptyPrestack F G hF hG

/-- The modules of an object over the colour with `n + 1` labels along a family of bundles on the
neighbourhoods of the marked points. -/
def valuesAlong {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {W : Prestack k} {n : ℕ}
    (F : (representationFamily X W) _⦋0⦌) (hF : F.1 = wholeVertex n) {K : SSet.{u + 1}}
    (p : K ⟶ wholePartPoints X W n) : K ⟶ moduleFamily k :=
  p ≫ eqToHom (congrArg (partPoints _) hF.symm) ≫ F.2.1

open LanglandsTheory.RepresentationObject in
/-- The point `p`, for the de Rham prestack of the line, lies over the rational points `a`. -/
def LiesOver {n : ℕ} (a : Fin (n + 1) → k)
    (p : Δ[0] ⟶ wholePartPoints (line k) (schemeDeRham (line k)) n) : Prop :=
  p ≫ wholePartPoints.algebra _ _ n = SSet.yonedaEquiv.symm (algebraVertex (groundSemifree k)) ∧
    p ≫ wholePartPoints.point _ _ n ≫ (representationPoints _ _).hom = rationalTupleVertex a

omit [CharZero k] in
/-- Over coincident points of the line an object has one module for each point of one copy of
`W(k)`: the fibre is that of sheaves on `W`, not on a power of it. -/
theorem module_coincident_points {n : ℕ}
    (F : (representationFamily (line k) (schemeDeRham (line k))) _⦋0⦌) (hF : F.1 = wholeVertex n)
    {c : k} {p p' : Δ[0] ⟶ wholePartPoints (line k) (schemeDeRham (line k)) n}
    (hp : LiesOver (fun _ => c) p) (hp' : LiesOver (fun _ => c) p')
    (h : p ≫ markedValue (line k) (schemeDeRham (line k)) n 0 =
      p' ≫ markedValue (line k) (schemeDeRham (line k)) n 0) :
    valuesAlong F hF p = valuesAlong F hF p' := by
  have one (x : SubOperation FactorisationOperad.toFinPtd (wholeVertex.{u} n)) :
      x = LanglandsTheory.RepresentationObject.wholePart n := by
    obtain ⟨f, l, t, h₁, h₂, r⟩ := x
    obtain rfl := Subsingleton.elim (α := Fin 1) f 0
    obtain rfl := Subsingleton.elim (α := Fin 1) l 0
    obtain rfl := Subsingleton.elim (α := Fin 1) t 0
    obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have part (q : Δ[0] ⟶ wholePartPoints (line k) (schemeDeRham (line k)) n) :
      q ≫ pullback.fst _ _ =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (LanglandsTheory.RepresentationObject.wholePart n)) :=
    SSet.yonedaEquiv.injective
      ((ComposableArrows.ext₀ (one _)).trans (Equiv.apply_symm_apply _ _).symm)
  exact LanglandsTheory.representationFamily_value_eq_of_coincident c F hF p p' (part p) (part p')
    (hp.1.trans hp'.1.symm) hp.2 hp'.2 h

/-- **Over distinct points of the line the fibre is that of sheaves on the product** of one copy
of `W(k)` for each point: the object of a sheaf `E` on the power has, at a point over the tuple `a`
with any prescribed family of values `b`, the module of `E` at the point of the power with the
factors `b`. -/
theorem module_distinct_points {n : ℕ} (a b : Fin (n + 1) → k) (ha : Function.Injective a)
    (E : (Prestack.QCoh (prestackPower (schemeDeRham (line k)) (n + 1)) : SSet.{u + 1}) _⦋0⦌) :
    ∃ p, LiesOver a p ∧
      (∀ i, p ≫ markedValue (line k) (schemeDeRham (line k)) n i =
        SSet.yonedaEquiv.symm (LanglandsTheory.RepresentationObject.deRhamPoint (b i))) ∧
      valuesAlong (pullbackObject (line k) n E) rfl p =
        p ≫ markedEvaluation (line k) (schemeDeRham (line k)) n ≫ Prestack.sectionMap _ E := by
  obtain ⟨g, hg⟩ := LanglandsTheory.RepresentationObject.exists_markedValue_eq a b ha
  refine ⟨LanglandsTheory.RepresentationObject.rationalVertex g a,
    ⟨(pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _),
      LanglandsTheory.RepresentationObject.rationalVertex_hom g a⟩, fun i => ?_,
    congrArg (_ ≫ ·) (Category.id_comp _)⟩
  exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    ((hg i).trans (Equiv.apply_symm_apply _ _).symm))

/-- A sheaf tells two maps out of one neighbourhood apart. -/
theorem separatingSheaf_values :
    (separatingSheaf k).2.1.app _ (SSet.yonedaEquiv (partVertex k false)) ≠
      (separatingSheaf k).2.1.app _ (SSet.yonedaEquiv (partVertex k true)) :=
  separatingSheaf_separates k

/-- The twist by the value that exchanges the two exchanges the modules at them. -/
theorem twist_separatingSheaf_value :
    ((representationFamily.twist (CentralTwistFixtures.spectrum k) (swapAction k)
        (CentralTwistFixtures.constantSystem k true)).app _ (separatingSheaf k)).2.1.app _
        (SSet.yonedaEquiv (partVertex k false)) =
      (separatingSheaf k).2.1.app _ (SSet.yonedaEquiv (partVertex k true)) := by
  exact congrArg (fun z => (separatingSheaf k).2.1.app (op ⦋0⦌) z)
    ((SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (partVertex_twist k false _ _)))

/-- So that twist is not the identity. -/
theorem twist_ne_id :
    representationFamily.twist (CentralTwistFixtures.spectrum k) (swapAction k)
      (CentralTwistFixtures.constantSystem k true) ≠ 𝟙 _ := by
  intro h
  have e : (representationFamily.twist (CentralTwistFixtures.spectrum k) (swapAction k)
      (CentralTwistFixtures.constantSystem k true)).app _ (separatingSheaf k) =
        separatingSheaf k :=
    (congrArg (fun f => f.app (op ⦋0⦌) (separatingSheaf k)) h :)
  have e' := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj e).2)
  exact separatingSheaf_values (k := k) ((congrArg
    (fun f => f.app (op ⦋0⦌) (SSet.yonedaEquiv (partVertex k false))) e').symm.trans
      twist_separatingSheaf_value)

omit [CharZero k] in
/-- The modules of a twisted sheaf at a point are those of the sheaf at the point twisted once. -/
theorem twist_value (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) {W V : Prestack k}
    (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V) :
    ∃ ha hω, ∀ {d : SimplexCategoryᵒᵖ} (F : (representationFamily X W).obj d),
      ((representationFamily.twist X m τ).app d F).2.1 =
        partPoints.map
          (dgPointsOverMap (a := representationPoints.toAlgebras X W)
            (a' := representationPoints.toAlgebras X W) (representationTwist X m τ).left ha) hω
              F.1 ≫ F.2.1 :=
  ⟨(Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (representationTwist X m τ))),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·)
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (Over.w (representationTwist X m τ))))))), fun _ => rfl⟩

/-- The trivial action twists nothing. -/
theorem twist_fst (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (W V : Prestack k)
    (τ : schemeDeRham X ⟶ V) :
    representationFamily.twist X (W := W) (Over.homMk (pullback.fst W.proj V.proj) rfl) τ = 𝟙 _ :=
  LanglandsTheory.representationFamily_twist_eq_id X _ τ (pullback.lift_fst _ _ _)

/-- The twist keeps the colours. -/
theorem twist_keeps_colours (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    {W V : Prestack k} (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj)
    (τ : schemeDeRham X ⟶ V) :
    representationFamily.twist X m τ ≫ representationFamily.proj X W =
      representationFamily.proj X W :=
  representationFamily.twist_proj X m τ

/-- A point of `W` and a point of the curve: the first is acted on by the value of `τ` at the
second. -/
def actAtPoints (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) {W V : Prestack k}
    (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V) :
    pullback W.proj (schemeDeRham X).proj ⟶ pullback W.proj (schemeDeRham X).proj :=
  pullback.lift
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Prestack.Hom.points τ)
      (by rw [Category.assoc, Prestack.Hom.points_proj, pullback.condition]) ≫ m.left)
    (pullback.snd _ _) ((LanglandsTheory.actAt_proj m τ).trans pullback.condition)

/-- A local system whose values act as nothing twists no sheaf. -/
theorem twist_of_acts_trivially (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    {W V : Prestack k} (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj)
    (τ : schemeDeRham X ⟶ V) (h : actAtPoints X m τ = 𝟙 _) :
    representationFamily.twist X m τ = 𝟙 _ :=
  LanglandsTheory.representationFamily_twist_eq_id X m τ ((pullback.lift_fst _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst _ _) h).trans (Category.id_comp _)))

/-- Twists compose contravariantly, as the actions of the values do. -/
theorem twist_comp (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) {W V : Prestack k}
    (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ τ' τ'' : schemeDeRham X ⟶ V)
    (h : actAtPoints X m τ ≫ actAtPoints X m τ' = actAtPoints X m τ'') :
    representationFamily.twist X m τ' ≫ representationFamily.twist X m τ =
      representationFamily.twist X m τ'' :=
  LanglandsTheory.representationFamily_twist_comp X m τ τ' τ''
    ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst _ _) h).trans (pullback.lift_fst _ _ _))))

/-- Acting by the values of `τ` and then by those of `τ'` is homotopic over algebras to doing
nothing. -/
def ActsInversely (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) {W V : Prestack k}
    (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ τ' : schemeDeRham X ⟶ V) :
    Prop :=
  ∃ K : pullback W.proj (schemeDeRham X).proj ⊗ Δ[1] ⟶ W.points,
    K ≫ W.proj = fst _ _ ≫ pullback.fst _ _ ≫ W.proj ∧ SSet.ι₀ ≫ K = pullback.fst _ _ ∧
      SSet.ι₁ ≫ K = actAtPoints X m τ ≫ actAtPoints X m τ' ≫ pullback.fst _ _

/-- If the values of two local systems act inversely, in both orders, the twist by either is an
equivalence over the operators. -/
theorem twist_equivalence (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    {W V : Prestack k} (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj)
    (τ τ' : schemeDeRham X ⟶ V) (h : ActsInversely X m τ τ') (h' : ActsInversely X m τ' τ) :
    IsEquivalenceOver (representationFamily.proj X W) (representationFamily.proj X W)
      (representationFamily.twist X m τ) :=
  LanglandsTheory.isEquivalenceOver_twist m τ τ' fun p hp => by
    have act (σ : schemeDeRham X ⟶ V) :
        actAtPoints X m σ ≫ pullback.fst _ _ = LanglandsTheory.actAt m σ := pullback.lift_fst _ _ _
    simp only [ActsInversely, act] at h h'
    obtain rfl | rfl : p = (τ, τ') ∨ p = (τ', τ) := by simpa using hp
    exacts [h, h']

/-- The exchange done twice gives the modules of the sheaf back. -/
theorem twist_twist_separatingSheaf_value (b : Bool) :
    ((representationFamily.twist (CentralTwistFixtures.spectrum k) (swapAction k)
          (CentralTwistFixtures.constantSystem k true) ≫
        representationFamily.twist (CentralTwistFixtures.spectrum k) (swapAction k)
          (CentralTwistFixtures.constantSystem k true)).app _
        (separatingSheaf k)).2.1.app _ (SSet.yonedaEquiv (partVertex k b)) =
      (separatingSheaf k).2.1.app _ (SSet.yonedaEquiv (partVertex k b)) :=
  LanglandsTheory.representationFamily_twist_twist_value b

/-- Every twisted sheaf has along `p` the modules of the sheaf along `p'`. -/
def TwistMoves (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) {W V : Prestack k}
    (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V) {n : ℕ}
    {K : SSet.{u + 1}} (p p' : K ⟶ wholePartPoints X W n) : Prop :=
  ∀ (F : (representationFamily X W) _⦋0⦌) (hF : F.1 = wholeVertex n),
    valuesAlong ((representationFamily.twist X m τ).app _ F) hF p = valuesAlong F hF p'

/-- The value of a local system at a marked point. -/
def systemValue (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (W : Prestack k)
    {V : Prestack k} (τ : schemeDeRham X ⟶ V) (n : ℕ) (i : Fin (n + 1)) :
    wholePartPoints X W n ⟶ V.points :=
  pointMark X W n i ≫ operationIncidencePoint X ≫ Prestack.Hom.points τ

omit [CharZero k] in
/-- Along any simplex of bundles over the marked colour the twisted sheaves have the modules of the
sheaves along the simplex with the same marked points whose bundle at each of them is acted on by
the value of the local system there; on edges, automorphisms are acted on too. -/
theorem twist_marked_values (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    {W V : Prestack k} (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj)
    (τ : schemeDeRham X ⟶ V) {n : ℕ} {K : SSet.{u + 1}} (p : K ⟶ wholePartPoints X W n) :
    ∃ p', TwistMoves X m τ p p' ∧ ∀ i, p' ≫ pointMark X W n i = p ≫ pointMark X W n i ∧
      ∃ h, p' ≫ markedValue X W n i =
        p ≫ pullback.lift (markedValue X W n i) (systemValue X W τ n i) h ≫ m.left := by
  obtain ⟨ha, hω, e⟩ := twist_value X m τ
  refine ⟨p ≫ LanglandsTheory.twistPoints X m τ n ha hω, fun F hF => ?_, fun i =>
    ⟨(Category.assoc _ _ _).trans (congrArg (p ≫ ·)
      (LanglandsTheory.markedPoint_twist X m τ n ha hω i)),
      ?_, (Category.assoc _ _ _).trans
        (congrArg (p ≫ ·) (LanglandsTheory.markedValue_twist X m τ n ha hω i ?_))⟩⟩
  · have e := e F
    obtain ⟨σ, f⟩ := F
    obtain rfl : σ = wholeVertex n := hF
    exact congrArg (p ≫ ·) e
  all_goals
    simp only [systemValue, Category.assoc, Prestack.Hom.points_proj, operationIncidencePoint_proj]
    exact (markedValue_proj X W n i).trans (((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) pullback.condition.symm).trans ((Category.assoc _ _ _).symm.trans
        (Category.assoc _ _ _).symm))).trans ((congrArg (· ≫ operationTuples.toAlgebras X)
          (pointMark_hom X W n i)).symm.trans (Category.assoc _ _ _)))

section Centre

variable {H Hz : Type u} [CommRing H] [HopfAlgebra k H] [CommRing Hz] [HopfAlgebra k Hz]
  {i : H →ₐc[k] Hz} (hi : IsCentreInclusion i) {BG BZ : Prestack k}
  (η : classifyingPoints k H ⟶ BG.obj) (ηZ : classifyingPoints k Hz ⟶ BZ.obj)

/-- Where `b` and `z` are families of trivial torsors of a group `G` and its centre `Z`, the family
`b'` of `G`-torsors is the image of the pair under the multiplication `G × Z ⟶ G`. -/
def IsCentralMultiple {K : SSet.{u + 1}} (b : K ⟶ BG.points) (z : K ⟶ BZ.points)
    (b' : K ⟶ BG.points) : Prop :=
  ∀ q, q ≫ classifyingPair η ηZ ≫ pullback.fst _ _ = b →
    q ≫ classifyingPair η ηZ ≫ pullback.snd _ _ = z →
      AreNaturallyEquivalentOver BG.proj b' (q ≫ (ClassicalPrestack.animatedPointsMap
        (classifyingMap (centreMultiplication hi))).left ≫ η.left)

omit [CharZero k] in
variable {hi η ηZ} in
/-- **A local system of the centre multiplies bundles by its values**: for the action of the centre
the twisted sheaves have, along every family of bundles, the modules of the sheaves along the family
whose bundle at each marked point is multiplied by the value of the local system there. -/
theorem twist_isCentralAction (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}
    (hm : IsCentralAction η ηZ hi m) (τ : schemeDeRham X ⟶ BZ) {n : ℕ} {K : SSet.{u + 1}}
    (p : K ⟶ wholePartPoints X BG n) :
    ∃ p', TwistMoves X m τ p p' ∧ ∀ i, IsCentralMultiple hi η ηZ (p ≫ markedValue X BG n i)
      (p ≫ systemValue X BG τ n i) (p' ≫ markedValue X BG n i) := by
  obtain ⟨p', e, hp⟩ := twist_marked_values X m τ p
  refine ⟨p', e, fun i q hG hZ => ?_⟩
  obtain ⟨h, hv⟩ := (hp i).2
  have hq : p ≫ pullback.lift (markedValue X BG n i) (systemValue X BG τ n i) h =
      q ≫ classifyingPair η ηZ := pullback.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (pullback.lift_fst _ _ _)).trans
      (hG.symm.trans (Category.assoc _ _ _).symm)))
    ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (pullback.lift_snd _ _ _)).trans
      (hZ.symm.trans (Category.assoc _ _ _).symm)))
  rw [hv, ← Category.assoc, hq, Category.assoc]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left q hm.2.2

end Centre

/-- The group element along an edge of the classifying prestack, with its algebra. -/
def automorphismAt {H : Type u} [CommRing H] [HopfAlgebra k H]
    (w : (Δ[1] : SSet.{u + 1}) ⟶ (CentralTwistFixtures.reducedClassifying k H).points) :
    Σ R : CommAlgCat.{u} k, HopfAlgebra.Points k H R :=
  let c : ComposableArrows (ActedFunctor.QuotientPoint
      (ActedFunctor.point (affineGroupFunctor k H))) 1 :=
    SSet.yonedaEquiv (w ≫ Subfunctor.ι _ ≫ CartesianMonoidalCategory.fst _ _)
  ⟨(c.obj 1).base, (c.map' 0 1).elem⟩

/-- The three edges lie over one algebra, and the third automorphism is the product of the first
two. -/
def IsProductOfAutomorphisms {H : Type u} [CommRing H] [HopfAlgebra k H]
    (v w z : (Δ[1] : SSet.{u + 1}) ⟶ (CentralTwistFixtures.reducedClassifying k H).points) : Prop :=
  ∃ (R : CommAlgCat.{u} k) (g h : HopfAlgebra.Points k H R),
    automorphismAt v = ⟨R, g⟩ ∧ automorphismAt w = ⟨R, h⟩ ∧ automorphismAt z = ⟨R, g * h⟩

/-- The classifying prestack of the multiplicative group, by its points in reduced algebras. -/
abbrev BGm : Prestack ℚ :=
  CentralTwistFixtures.reducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ)

/-- The trivial torsors as points of it. -/
abbrev toBGm : classifyingPoints ℚ (AddMonoidAlgebra ℚ ℤ) ⟶ BGm.obj :=
  CentralTwistFixtures.toReducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ)

/-- The multiplicative group is commutative. -/
theorem mul_comm_gm (R : CommAlgCat.{0} ℚ)
    (a b : (affineGroupFunctor ℚ (AddMonoidAlgebra ℚ ℤ)).obj R) : a * b = b * a :=
  mul_comm (G := HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) R) a b

/-- On the classifying prestack of the multiplicative group a twist moves automorphisms: along
some edge with automorphism `g ≠ g⁻¹` the twisted sheaves have the modules of the sheaves along one
with automorphism `g⁻¹`. -/
theorem twist_moves_automorphisms :
    ∃ (m : Over.mk (pullback.fst BGm.proj (CentralTwistFixtures.twoPoints ℚ).proj ≫ BGm.proj) ⟶
        BGm.obj)
      (p p' : (Δ[1] : SSet.{1}) ⟶ wholePartPoints (CentralTwistFixtures.spectrum ℚ) BGm 0)
      (R : CommAlgCat.{0} ℚ) (g : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) R), g ≠ g⁻¹ ∧
      TwistMoves _ m (CentralTwistFixtures.constantSystem ℚ true) p p' ∧
      automorphismAt (p ≫ markedValue _ BGm 0 0) = ⟨R, g⟩ ∧
      automorphismAt (p' ≫ markedValue _ BGm 0 0) = ⟨R, g⁻¹⟩ := by
  obtain ⟨g₀, hg⟩ := LanglandsTheory.TwistAutomorphism.exists_point_ne_inv
  have hG := mul_comm_gm
  have haut : ∀ w, automorphismAt (k := ℚ) (H := AddMonoidAlgebra ℚ ℤ) w =
      LanglandsTheory.TwistAutomorphism.edgeElement w := fun w => rfl
  obtain ⟨ha, hω, e⟩ := twist_value (CentralTwistFixtures.spectrum ℚ)
    (LanglandsTheory.TwistAutomorphism.inversionAction hG)
    (CentralTwistFixtures.constantSystem ℚ true)
  refine ⟨LanglandsTheory.TwistAutomorphism.inversionAction hG,
    LanglandsTheory.TwistAutomorphism.loopPart hG g₀,
    LanglandsTheory.TwistAutomorphism.loopPart hG g₀ ≫ LanglandsTheory.twistPoints _
      (LanglandsTheory.TwistAutomorphism.inversionAction hG) _ 0 ha hω,
    RepresentationFamilyFixtures.groundReduced ℚ,
    LanglandsTheory.TwistAutomorphism.pointAt g₀ (RepresentationFamilyFixtures.groundReduced ℚ), hg,
    fun F hF => ?_,
    ((congrArg automorphismAt
      (LanglandsTheory.TwistAutomorphism.markedValue_loopPart hG g₀)).trans (haut _)).trans
      (LanglandsTheory.TwistAutomorphism.edgeElement_groundLoop hG g₀),
    ((congrArg automorphismAt ((Category.assoc _ _ _).trans
      (LanglandsTheory.TwistAutomorphism.markedValue_loopPart_twist hG g₀ ha hω))).trans
        (haut _)).trans
        (LanglandsTheory.TwistAutomorphism.edgeElement_groundLoop_inverse hG g₀)⟩
  have e := e F
  obtain ⟨σ, f⟩ := F
  obtain rfl : σ = wholeVertex 0 := hF
  exact congrArg (_ ≫ ·) e

/-- **Twists multiply automorphisms**: for the multiplication of bundles of the multiplicative group
the twisted sheaves have, along every edge of bundles, the modules of the sheaves along the edge
whose automorphism at each marked point is multiplied by that of the local system there. -/
theorem exists_twist_centre_multiplicative (X : Over (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) :
    ∃ m : Over.mk (pullback.fst BGm.proj BGm.proj ≫ BGm.proj) ⟶ BGm.obj,
      ∀ (τ : schemeDeRham X ⟶ BGm) {n : ℕ} (p : (Δ[1] : SSet.{1}) ⟶ wholePartPoints X BGm n),
        ∃ p', TwistMoves X m τ p p' ∧ ∀ i, IsProductOfAutomorphisms (p ≫ markedValue X BGm n i)
          (p ≫ systemValue X BGm τ n i) (p' ≫ markedValue X BGm n i) := by
  refine ⟨LanglandsTheory.CentralProduct.productAction mul_comm_gm, fun τ n p => ?_⟩
  obtain ⟨p', e, hp⟩ := twist_marked_values X _ τ p
  refine ⟨p', e, fun i => ?_⟩
  obtain ⟨h, hv⟩ := (hp i).2
  obtain ⟨R, a, b, ha, hb, hab⟩ := LanglandsTheory.CentralProduct.exists_edgeElement_mul mul_comm_gm
    (p ≫ pullback.lift _ _ h)
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at ha hb hab
  exact ⟨R, a, b, ha, hb, (congrArg automorphismAt hv).trans hab⟩

/-- Some local system of the multiplicative group has an automorphism other than `1` at a marked
point, so the twist by it changes an automorphism of bundles. -/
theorem exists_twist_centre_moves :
    ∃ (τ : schemeDeRham (CentralTwistFixtures.spectrum ℚ) ⟶ BGm)
      (p : (Δ[1] : SSet.{1}) ⟶ wholePartPoints (CentralTwistFixtures.spectrum ℚ) BGm 0)
      (R : CommAlgCat.{0} ℚ) (h : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) R),
      automorphismAt (p ≫ systemValue _ BGm τ 0 0) = ⟨R, h⟩ ∧ h ≠ 1 := by
  obtain ⟨g, hg⟩ := LanglandsTheory.CentralWitness.exists_point_ne_one
  have hne : (LanglandsTheory.TwistAutomorphism.pointAt g
      ((LanglandsTheory.CentralWitness.lineChain ℚ).obj 1))⁻¹ ≠ 1 := fun h => hg _
    LanglandsTheory.CentralWitness.nontrivial_lineChain_one (inv_eq_one.1 h)
  exact ⟨_, LanglandsTheory.CentralWitness.linePart g, _, _,
    LanglandsTheory.CentralWitness.exists_edge_automorphism g, hne⟩

omit [CharZero k] in
/-- The twists keep the crystals on tuples. -/
theorem representationPullback_twist {W V : Prestack k}
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V) :
    representationPullback X W ≫ representationFamily.twist X m τ =
      representationPullback X W := by
  unfold representationPullback representationFamily.twist
  rw [Category.assoc]
  refine congrArg ((tupleSheaves X).ι ≫ ·) ?_
  exact LanglandsTheory.sheafFamily_pullback_comp (Over.w (representationTwist X m τ)) _ _ _ _ _ _

end

end LanglandsStatement.RepresentationFamilySanity
