import Canon.DerivedGeometry.NegatedSheaves
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.FibrewisePower.Maps
import Canon.LanglandsStatement.SatakeFunctor.CrystalFamily
import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints
import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.Lemmas.InfinityCat.ElementsBaseChange

/-!
# The objects given by representations

Over the identity operation of the colour with one cluster of `n + 1` labels and of Hecke kind a
point of the spaces on which representations live has a bundle at each of its marked points, so
the points map to the power `(pt/G)ⁿ⁺¹`.  The object given by a representation of `Gⁿ⁺¹` is the
pullback of its sheaf on this power.

## Main definitions

* `LanglandsStatement.markedPoint X n i`: the marked point with the label `i`.
* `LanglandsStatement.markedEvaluation X BG n`: the bundles at the marked points.
* `LanglandsStatement.IsGivenByRepresentation X η n V F`: `F` is the object given by `V`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace LanglandsStatement

/-- The tuple with one colour, of Hecke kind with `n + 1` labels in one cluster. -/
abbrev wholeVertex (n : ℕ) : ComposableArrows FactorisationOperad.{u + 1} 0 :=
  ComposableArrows.mk₀ ⟨FinPtd.of 1, fun _ => FactorisationColour.whole n true⟩

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  (BG : Prestack k) (n : ℕ)

/-- The parts of the one-colour tuple, with an algebra. -/
abbrev WholePartWithAlgebra (k : Type u) [Field k] (n : ℕ) : Type (u + 1) :=
  SubOperation FactorisationOperad.toFinPtd.{u + 1} (wholeVertex.{u} n) × CommAlgCat.{u} k

/-- Their operations. -/
abbrev wholePartOperation (k : Type u) [Field k] (n : ℕ) :
    WholePartWithAlgebra k n ⥤ OperationWithAlgebra k :=
  (SubOperation.toOperation (wholeVertex n)).prod (𝟭 _)

omit [CharZero k] in
/-- Along the parts of the one-colour tuple the labels of the output stay. -/
theorem labelMap_wholePartOperation {p p' : WholePartWithAlgebra k n} (f : p ⟶ p')
    (i : Fin (n + 1)) :
    FactorisationOperation.labelMap ((wholePartOperation k n).map f).1 i = i :=
  rfl

omit [CharZero k] in
variable {n} in
/-- A restricted tuple keeps its point at each label. -/
theorem operationPairFunctor_map_label {p p' : WholePartWithAlgebra k n} (f : p ⟶ p')
    {x : OperationTuple X ((wholePartOperation k n).obj p)}
    {x' : OperationTuple X ((wholePartOperation k n).obj p')}
    (h : (operationTupleFunctor X).map ((wholePartOperation k n).map f) ⟨x⟩ = ⟨x'⟩)
    (i : Fin (n + 1)) :
    (operationPairFunctor X).map ((wholePartOperation k n).map f) ⟨(x, x.1 i)⟩ = ⟨(x', x'.1 i)⟩ :=
  congrArg ULift.up (Prod.ext (congrArg ULift.down h)
    ((congrArg (fun l => (algSpec (CommRingCat.of k)).map ((wholePartOperation k n).map f).2.op ≫
      x.1 l) (labelMap_wholePartOperation n f i).symm).trans
        (congrFun (congrArg Subtype.val (congrArg ULift.down h)) i)))

/-- Along the parts of the one-colour tuple a label stays, so a tuple with its point at a given
label is a family of incidences. -/
def markedIncidenceFunctor (i : Fin (n + 1)) :
    (wholePartOperation k n ⋙ operationTupleFunctor X).Elements ⥤
      (operationIncidenceProperty X).FullSubcategory where
  obj e := ⟨⟨(wholePartOperation k n).obj e.1, ⟨(e.2.down, e.2.down.1 i)⟩⟩,
    rfl, fun _ => ⟨i, by simp⟩⟩
  map f := ObjectProperty.homMk (CategoryOfElements.homMk _ _ ((wholePartOperation k n).map f.1)
    (operationPairFunctor_map_label X f.1 f.2 i))
  map_id e := ObjectProperty.hom_ext _ (CategoryOfElements.ext _ _ _
    ((wholePartOperation k n).map_id _))
  map_comp f g := ObjectProperty.hom_ext _ (CategoryOfElements.ext _ _ _
    ((wholePartOperation k n).map_comp _ _))

/-- The points over the one-colour tuple of the spaces on which representations live, with dg
algebras. -/
abbrev wholePartPoints : SSet.{u + 1} :=
  partPoints (pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
    representationPoints.toOperation X BG) (wholeVertex n)

/-- The dg algebra of a point. -/
abbrev wholePartPoints.algebra : wholePartPoints X BG n ⟶ DGAlgebra k :=
  pullback.snd _ _ ≫ pullback.snd _ _

/-- The point of the spaces of a point. -/
abbrev wholePartPoints.point : wholePartPoints X BG n ⟶ (representationPoints X BG).left :=
  pullback.snd _ _ ≫ pullback.fst _ _

/-- The part and the animated algebra of a point. -/
abbrev wholePartPoints.base : wholePartPoints X BG n ⟶
    nerve (SubOperation FactorisationOperad.toFinPtd.{u + 1} (wholeVertex.{u} n)) ⊗
      animatedAlgebras k :=
  lift (pullback.fst _ _) (wholePartPoints.point X BG n ≫ representationPoints.toAlgebras X BG)

/-- Parts and animated algebras, as parts with algebras. -/
def wholePartChains :
    nerve (SubOperation FactorisationOperad.toFinPtd.{u + 1} (wholeVertex.{u} n)) ⊗
        animatedAlgebras k ⟶
      nerve (WholePartWithAlgebra k n) :=
  (_ ◁ animatedAlgebras.reducedPiZero k) ≫
    { app := fun _ => ↾fun x => x.1.prod' x.2
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }

/-- The tuples of `n + 1` points in one cluster, over the parts of the one-colour tuple: the power
`Xⁿ⁺¹`. -/
abbrev wholePower : SSet.{u + 1} :=
  (nerveElements (wholePartChains n) (wholePartOperation k n ⋙ operationTupleFunctor X)).left

/-- The tuple of a point, over the parts. -/
def wholePartTuple : wholePartPoints X BG n ⟶ wholePower X n :=
  have := isIso_nerveElementsPrecomp (wholePartChains (k := k) n) (wholePartOperation k n)
    (operationTupleFunctor X)
  pullback.lift (wholePartPoints.base X BG n)
      (wholePartPoints.point X BG n ≫ (representationPoints X BG).hom ≫ pullback.snd _ _)
      (by
        refine Eq.trans ?_ ((congrArg (wholePartPoints.point X BG n ≫ ·)
          ((congrArg ((representationPoints X BG).hom ≫ ·) (pullback.condition
            (f := reducedChains (k := k))
            (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X))))).trans
              (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _).symm)
        ext d p
        have e := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
          (f := nerveMap (SubOperation.toOperation (π := FactorisationOperad.toFinPtd)
            (wholeVertex n)))
          (g := pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
            representationPoints.toOperation X BG)) d) p
        exact congrArg (fun z : ComposableArrows FactorisationOperation.{u + 1} _ => z.prod'
          ((animatedAlgebras.reducedPiZero k).app d
            ((wholePartPoints.point X BG n ≫ representationPoints.toAlgebras X BG).app d p))) e) ≫
    inv (nerveElementsPrecomp (wholePartChains n) (wholePartOperation k n)
      (operationTupleFunctor X))

omit [CharZero k] in
/-- The tuple of a point keeps its part and algebra. -/
theorem wholePartTuple_fst :
    wholePartTuple X BG n ≫ pullback.fst _ _ = wholePartPoints.base X BG n := by
  have := isIso_nerveElementsPrecomp (wholePartChains (k := k) n) (wholePartOperation k n)
    (operationTupleFunctor X)
  rw [wholePartTuple, Category.assoc]
  erw [← nerveElementsPrecomp_fst (wholePartChains n) (wholePartOperation k n)
    (operationTupleFunctor X), IsIso.inv_hom_id_assoc, pullback.lift_fst]

omit [CharZero k] in
/-- The tuple of a point is its tuple. -/
theorem wholePartTuple_snd :
    wholePartTuple X BG n ≫ pullback.snd _ _ ≫
        nerveMap (elementsPrecomp (wholePartOperation k n) (operationTupleFunctor X)) =
      wholePartPoints.point X BG n ≫ (representationPoints X BG).hom ≫ pullback.snd _ _ := by
  have := isIso_nerveElementsPrecomp (wholePartChains (k := k) n) (wholePartOperation k n)
    (operationTupleFunctor X)
  rw [wholePartTuple, Category.assoc]
  erw [← nerveElementsPrecomp_snd (wholePartChains n) (wholePartOperation k n)
    (operationTupleFunctor X), IsIso.inv_hom_id_assoc, pullback.lift_snd]

/-- The marked point with the label `i`: the `i`-th of the copies of the power `Xⁿ⁺¹` that map to
the incidence takes a tuple `(x₀, …, xₙ)` to the pair of the tuple and `xᵢ`, which lies on the union
of the graphs. Here `X` may be any scheme over any field; in the sources it is a smooth complete
curve over an algebraically closed field of characteristic zero.

See more: glc-ii-kac-moody-fle p.294 ; gaitsgory-outline-gl2 p.32
Convention: de Rham form: points over the reduced ring, where a point of the incidence divisor is a point in the union of the graphs; labels `0, …, n`, points may coincide (gaitsgory-outline-gl2 p.32 has distinct ones). -/
def markedPoint (i : Fin (n + 1)) : wholePower X n ⟶ (operationIncidence X).left :=
  pullback.lift (pullback.fst _ _ ≫ (nerveMap (SubOperation.toOperation (wholeVertex n)) ▷ _))
    (pullback.snd _ _ ≫ nerveMap (markedIncidenceFunctor X n i))
    (by
      ext d p
      exact congrArg (fun z : ComposableArrows (WholePartWithAlgebra k n) _ =>
        z ⋙ wholePartOperation k n) (ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := wholePartChains (k := k) n)
            (g := nerveMap (CategoryOfElements.π
              (wholePartOperation k n ⋙ operationTupleFunctor X)))) d) p))

/-- The marked point of a point of the spaces: that of its tuple. -/
def pointMark (i : Fin (n + 1)) :
    wholePartPoints X BG n ⟶ (operationIncidence X).left :=
  wholePartTuple X BG n ≫ markedPoint X n i

omit [CharZero k] in
/-- The marked point of a point lies over its tuple. -/
theorem pointMark_hom (i : Fin (n + 1)) :
    pointMark X BG n i ≫ (operationIncidence X).hom =
      wholePartPoints.point X BG n ≫ (representationPoints X BG).hom := by
  refine pullback.hom_ext (f := reducedChains (k := k))
    (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X))) ?_ ?_
  · refine (Category.assoc _ _ _).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (wholePartTuple X BG n ≫ ·) ((congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))).trans ?_
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (wholePartTuple_fst X BG n)).trans ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc]
      exact (pullback.condition.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)).trans
        rfl
    · rw [Category.assoc, whiskerRight_snd, lift_snd]
      rfl
  · refine (Category.assoc _ _ _).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (wholePartTuple X BG n ≫ ·) ((congrArg (_ ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((pullback.lift_snd_assoc _ _ _ _).trans
        (Category.assoc _ _ _)))).trans ?_
    exact (wholePartTuple_snd X BG n).trans (Category.assoc _ _ _).symm

/-- The bundle at the marked point with a given label. -/
def markedValue (i : Fin (n + 1)) : wholePartPoints X BG n ⟶ BG.points :=
  pullback.lift (wholePartPoints.point X BG n) (pointMark X BG n i)
      (pointMark_hom X BG n i).symm ≫
    (mappingFibration.eval (operationIncidence X)
      ((Over.pullback (operationTuples.toAlgebras X)).obj BG.obj)).left ≫ pullback.fst _ _

omit [CharZero k] in
/-- The bundle at a marked point is over the algebra. -/
theorem markedValue_proj (i : Fin (n + 1)) :
    markedValue X BG n i ≫ BG.proj =
      wholePartPoints.algebra X BG n ≫ toAnimated k := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (pullback.condition (f := BG.proj) (g := operationTuples.toAlgebras X))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ operationTuples.toAlgebras X)
        (Over.w (mappingFibration.eval (operationIncidence X)
          ((Over.pullback (operationTuples.toAlgebras X)).obj BG.obj)))))))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ operationTuples.toAlgebras X) ((pullback.lift_snd_assoc _ _ _ _).trans
    (pointMark_hom X BG n i))).trans ?_
  exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·)
    (pullback.condition (f := representationPoints.toAlgebras X BG) (g := toAnimated k))).trans
      (Category.assoc _ _ _).symm))

/-- The discrete simplicial set of the labels. -/
abbrev labelSet (n : ℕ) : SSet.{u + 1} :=
  (Functor.const _).obj (ULift.{u + 1} (Fin n))

/-- The power of a prestack over animated algebras. -/
def prestackPower (W : Prestack k) (n : ℕ) : Prestack k :=
  ⟨fibrewisePower (labelSet n) W.obj, fibrewisePower.leftFibrations_hom W.property _⟩

/-- A family indexed by the labels, as one map. -/
def labelFamily {m : ℕ} {T Y : SSet.{u + 1}} (f : Fin m → (T ⟶ Y)) : labelSet m ⊗ T ⟶ Y where
  app d := ↾fun x => (f x.1.down).app d x.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    NatTrans.naturality_apply (f x.1.down) θ x.2

/-- A family with all members over one map lies over it. -/
theorem labelFamily_comp {m : ℕ} {T Y Z : SSet.{u + 1}} (f : Fin m → (T ⟶ Y)) (g : Y ⟶ Z)
    (h : T ⟶ Z) (e : ∀ i, f i ≫ g = h) : labelFamily f ≫ g = snd _ _ ≫ h := by
  ext d x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (e x.1.down) d) x.2

/-- A map to the points with dg algebras of their algebras is a map to the dg points. -/
def toDgPoints {Y : Prestack k} {T : SSet.{u + 1}} (p : T ⟶ Y.points) (a : T ⟶ DGAlgebra k)
    (h : p ≫ Y.proj = a ≫ toAnimated k) : T ⟶ (Prestack.dgPoints Y : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (lift p a) (by
    rintro d _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) x)

/-- The bundles at the marked points: a point of the spaces over the one-colour tuple of `n + 1`
labels, a map from the neighbourhood of its tuple to `BG` with its dg algebra, goes to the point
of the power `BGⁿ⁺¹` whose factor `i` is the value of the map at the marked point with the label
`i`, with the same dg algebra. Here `X` may be any scheme over any field; in the source it is a
smooth complete curve over an algebraically closed field of characteristic zero.

See more: gaitsgory-outline-gl2 p.32
Convention: this is the map to the product of one copy of the prestack for each index, of which the source says that it identifies the fibre over distinct points with the product; the map alone is defined, for every tuple and for any prestack in place of pt/G. -/
def markedEvaluation : wholePartPoints X BG n ⟶
    (Prestack.dgPoints (prestackPower BG (n + 1)) : SSet.{u + 1}) :=
  let f : Over.mk (wholePartPoints.algebra X BG n ≫ toAnimated k) ⟶
      (prestackPower BG (n + 1)).obj :=
    fibrewisePower.lift (labelFamily fun i => markedValue X BG n i)
      (labelFamily_comp _ _ _ fun i => markedValue_proj X BG n i)
  toDgPoints f.left (wholePartPoints.algebra X BG n) (Over.w f)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {BG}

/-- The projection of `Gᵐ` to a factor, on classifying prestacks. -/
def powerClassifyingProj {m : ℕ} (i : Fin m) : powerClassifying k H m ⟶ classifyingPoints k H :=
  ClassicalPrestack.animatedPointsMap
    { obj := fun a => ⟨a.base, PUnit.unit⟩
      map := fun f => ⟨f.base, f.elem i, rfl⟩
      map_id := fun _ => ActedFunctor.QuotientPoint.Hom.ext rfl rfl
      map_comp := fun _ _ => ActedFunctor.QuotientPoint.Hom.ext rfl rfl
      w := rfl }

/-- A map from the classifying prestack of `G` gives one from that of `Gᵐ` to the power. -/
def powerClassifyingMap (η : classifyingPoints k H ⟶ BG.obj) (m : ℕ) :
    powerClassifying k H m ⟶ (prestackPower BG m).obj :=
  fibrewisePower.lift (labelFamily fun i => (powerClassifyingProj i ≫ η).left)
    (labelFamily_comp _ _ _ fun i => Over.w (powerClassifyingProj i ≫ η))

/-- **The object given by a representation** `V` of `Gⁿ⁺¹`, among the sheaves on the spaces over
the one-colour tuple of `n + 1` labels: the image of the one representation `V` under pullback
along evaluation at the marked points, that is, the pullback along the bundles at the marked
points of a sheaf on `(pt/G)ⁿ⁺¹` that is the sheaf of `V`. Here `X` may be any scheme over any field
of characteristic zero and `G` any affine group scheme; in the sources `X` is a smooth complete
curve, over an algebraically closed field in the first two, and `G` an algebraic group. On the
classifying stack of `G` every representation gives such an object
(`LanglandsTheory.exists_isGivenByRepresentation`), and two objects given by one representation are
naturally equivalent (`LanglandsTheory.areNaturallyEquivalentOver_of_isGivenByRepresentation`). For
one label these are the values of a monoidal functor of `V`:
`SatakeTheory.exists_isGivenBy_representationFunctor`.

See more: gaitsgory-outline-gl2 p.32 ; glc-ii-kac-moody-fle p.295 ; glc-i-construction-functor p.10
Convention: one finite-dimensional `V` and its image under (B.61) as in B.14.24, a predicate on objects, not a functor of `V`; de Rham discs of gaitsgory-outline-gl2 p.32 for the incidence divisor: graphs enter by reduced points; pt/G is any prestack under the classifying one; equality: natural equivalence. -/
def IsGivenByRepresentation (η : classifyingPoints k H ⟶ BG.obj) (n : ℕ)
    (V : PowerRepresentation k H (n + 1))
    (F : (sheafFamily (representationPoints.toOperation X BG)
      (representationPoints.toAlgebras X BG)) _⦋0⦌) : Prop :=
  ∃ (h : F.1 = wholeVertex n)
    (E : (Prestack.QCoh (prestackPower BG (n + 1)) : SSet.{u + 1}) _⦋0⦌),
    IsRepresentationSheaf (powerClassifyingMap η (n + 1)) V E ∧
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (eqToHom (congrArg (partPoints _) h.symm) ≫ F.2.1)
      (markedEvaluation X BG n ≫ Prestack.sectionMap _ E)

end LanglandsStatement

end
