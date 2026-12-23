import Canon.ClassicalLanglands.MarkedPoints
import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.MappingBaseChange
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# A prestack spread over the powers of a curve

For a scheme `X` over `k`, a prestack `W` and a set of labels `ι`, the prestack `W_{X^ι}` has as
points over an animated algebra `A` a point `x` of `(X^ι)_dR` over `A` and a map to `W` from the de
Rham stack, relative to `A`, of the formal neighbourhood of `x` in `X`.  A map from `T` to that
relative de Rham stack is a map `A → B` to the algebra `B` of `T` and a point of `X` over
`(π₀ B)_red` that lies in the graphs of the image of `x`; so the prestack is a mapping object of
discrete left fibrations over `(X^ι)_dR`, and it is strictly functorial in `ι`.

## Main definitions

* `LanglandsStatement.tuplesDeRham X ι`: the prestack `(X^ι)_dR`.
* `LanglandsStatement.incidenceDeRham X ι`: the de Rham incidence over it.
* `LanglandsStatement.spreadPrestack X W ι`: the prestack `W_{X^ι}`.
* `LanglandsStatement.spreadDiagonal X W φ`: its map along the diagonal of `φ : ι → κ`, with
  `LanglandsStatement.spreadDiagonal_id` and `LanglandsStatement.spreadDiagonal_comp`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))
  {ι κ μ : Type u}

/-- The spectrum of an algebra over `k`, as a scheme over `Spec k`. -/
abbrev specOver : CommAlgCat.{u} k ⥤ (Over (Spec (CommRingCat.of k)))ᵒᵖ :=
  (algSpec (CommRingCat.of k)).rightOp

/-- The tuples of points of `X` over commutative algebras. -/
abbrev tupleFunctor (ι : Type u) : CommAlgCat.{u} k ⥤ Type (u + 1) :=
  specOver ⋙ ClassicalLanglands.markedPoints X ι ⋙ uliftFunctor.{u + 1}

/-- The tuples with a point in the union of their graphs, over commutative algebras. -/
abbrev incidenceFunctor (ι : Type u) : CommAlgCat.{u} k ⥤ Type (u + 1) :=
  specOver ⋙ ClassicalLanglands.markedIncidence X ι ⋙ uliftFunctor.{u + 1}

/-- The tuple of an incidence. -/
abbrev incidenceTuple (ι : Type u) : incidenceFunctor X ι ⟶ tupleFunctor X ι :=
  Functor.whiskerLeft specOver
    (Functor.whiskerRight (ClassicalLanglands.markedIncidenceProj X) uliftFunctor.{u + 1})

/-- The diagonal of a map of labels, on tuples over commutative algebras. -/
abbrev tupleDiagonal (φ : ι → κ) : tupleFunctor X κ ⟶ tupleFunctor X ι :=
  Functor.whiskerLeft specOver
    (Functor.whiskerRight (ClassicalLanglands.markedPointsDiagonal X φ) uliftFunctor.{u + 1})

/-- The prestack `(X^ι)_dR`: a point over an animated algebra `A` is a tuple of points of `X`
over `(π₀ A)_red`, indexed by `ι`.  Here `X` is any scheme over any commutative ring `k`; in the
source it is a smooth and complete curve over a field of characteristic zero.

See more: gaitsgory-outline-gl2 p.31 ; gaitsgory-outline-gl2 p.28
Convention: prestacks are left fibrations over animated algebras, and this one is the base change of the category of elements of the tuples along the functor to reduced quotients of π₀; it is the term (X^I)_dR in the presentation of the Ran space as a colimit, for any set of labels I. -/
def tuplesDeRham (ι : Type u) : Prestack k :=
  ⟨nerveElements (animatedAlgebras.reducedPiZero k) (tupleFunctor X ι),
    leftFibrations_elementsOver _ _⟩

/-- The map `(X^κ)_dR ⟶ (X^ι)_dR` of a map of labels `φ : ι → κ`: the tuple `x` goes to `x ∘ φ`,
a diagonal when `φ` is surjective.  Here `X` is any scheme over any commutative ring `k`; in the
source it is a smooth and complete curve over a field of characteristic zero.

See more: gaitsgory-outline-gl2 p.31
Convention: any map of labels is allowed; those of surjections are the diagonal embeddings of 4.1.2. -/
def tuplesDiagonal (φ : ι → κ) : tuplesDeRham X κ ⟶ tuplesDeRham X ι :=
  ObjectProperty.homMk (elementsOverMap _ (tupleDiagonal X φ))

/-- The diagonals are discrete left fibrations. -/
theorem isDiscreteLeftFibration_tuplesDiagonal (φ : ι → κ) :
    IsDiscreteLeftFibration (Prestack.Hom.points (tuplesDiagonal X φ)) := by
  refine (isDiscreteLeftFibration_nerveElements _ _).of_comp ?_
  exact (congrArg IsDiscreteLeftFibration
    (Over.w (elementsOverMap (animatedAlgebras.reducedPiZero k) (tupleDiagonal X φ)))).mpr
      (isDiscreteLeftFibration_nerveElements _ _)

/-- The incidence over `(X^ι)_dR`: over a tuple `x` of points over `(π₀ A)_red`, the points of
`X` over `(π₀ A)_red` in the union of the graphs of `x`.  Here `X` is any scheme over any
commutative ring `k`; in the source it is a smooth and complete curve over a field of
characteristic zero.

See more: gaitsgory-outline-gl2 p.32
Convention: this is (D_x)_dR of 4.2.1 relative to the test algebra, D_x the formal completion along the graphs: its points over A are points over (π₀ A)_red, which for separated X are those lying set-theoretically in the union of the graphs. -/
def incidenceDeRham (ι : Type u) : Over (tuplesDeRham X ι).points :=
  Over.mk (elementsOverMap (animatedAlgebras.reducedPiZero k) (incidenceTuple X ι)).left

/-- The prestack `W` pulled back to `(X^ι)_dR`. -/
abbrev targetOverTuples (W : Prestack k) (ι : Type u) : Over (tuplesDeRham X ι).points :=
  (Over.pullback (tuplesDeRham X ι).proj).obj W.obj

/-- The points of a prestack form a quasicategory. -/
instance quasicategory_points (Y : Prestack k) : SSet.Quasicategory Y.points :=
  have := animatedAlgebras.quasicategory k
  have := SSet.leftFibrations.innerFibration Y.property
  SSet.quasicategory_of_innerFibration Y.proj

/-- The prestack `W_{X^ι}`: a point over an animated algebra `A` is a point `x` of `(X^ι)_dR` over
`A` with a map to `W` over animated algebras from `(D_x)_dR ×_{S_dR} S`, the de Rham stack relative
to `S = Spec A` of the formal neighbourhood `D_x` of `x` in `S × X`.  Here `X` is any scheme over
any commutative ring `k`; in the source it is a smooth and complete curve over a field of
characteristic zero.

See more: gaitsgory-outline-gl2 p.32 ; gaitsgory-outline-gl2 p.31
Convention: the source takes one prestack over Ran(X), the colimit of these; for non-empty finite ι this is its restriction along (X^ι)_dR ⟶ Ran(X) (4.1.2), and the definition is kept for every ι. A map out of the relative de Rham stack is given by its values on incidences over maps out of A. -/
def spreadPrestack (W : Prestack k) (ι : Type u) : Prestack k :=
  ⟨(Over.map (tuplesDeRham X ι).proj).obj
      (mappingFibration (incidenceDeRham X ι) (targetOverTuples X W ι)),
    MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _
      (mappingFibration.leftFibrations_hom (S := (tuplesDeRham X ι).points)
        (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ W.property))
      (tuplesDeRham X ι).property⟩

/-- The point of `(X^ι)_dR` of a point of `W_{X^ι}`.  Here `X` is any scheme over any commutative
ring `k`; in the source it is a smooth and complete curve over a field of characteristic zero.

See more: gaitsgory-outline-gl2 p.32
Convention: over (X^ι)_dR in place of Ran(X), as spreadPrestack is the source's prestack restricted along (X^ι)_dR ⟶ Ran(X). -/
def spreadProj (W : Prestack k) (ι : Type u) : spreadPrestack X W ι ⟶ tuplesDeRham X ι :=
  ObjectProperty.homMk (Over.homMk (mappingFibration _ _).hom rfl)

/-- A tuple `x` and a point in the graphs of `x ∘ φ` give an incidence over `x`. -/
def incidenceOfPair (φ : ι → κ) :
    elementPairs (incidenceTuple X ι) (tupleDiagonal X φ) ⟶ incidenceFunctor X κ where
  app R := ↾fun p => ULift.up ⟨(p.1.2.down, p.1.1.down.1.2), by
    intro t
    obtain ⟨i, hi⟩ := p.1.1.down.2 t
    refine ⟨φ i, hi.trans ?_⟩
    rw [show p.1.1.down.1.1 = p.1.2.down ∘ φ from congrArg ULift.down p.2]
    rfl⟩
  naturality R R' f := by
    ext p
    rfl

theorem incidenceOfPair_tuple (φ : ι → κ) :
    incidenceOfPair X φ ≫ incidenceTuple X κ =
      elementPairs.snd (incidenceTuple X ι) (tupleDiagonal X φ) :=
  rfl

/-- The incidence pulled back along a diagonal maps to the incidence. -/
def incidenceRestrict (φ : ι → κ) :
    (Over.pullback (Prestack.Hom.points (tuplesDiagonal X φ))).obj (incidenceDeRham X ι) ⟶
      incidenceDeRham X κ :=
  Over.homMk (elementsOverPair _ _ _ (incidenceOfPair X φ)) (by
    have := isIso_elementPairsComparison (animatedAlgebras.reducedPiZero k) (incidenceTuple X ι)
      (tupleDiagonal X φ)
    refine (cancel_epi (elementPairsComparison (animatedAlgebras.reducedPiZero k)
      (incidenceTuple X ι) (tupleDiagonal X φ))).1 ?_
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (elementPairsComparison_elementsOverPair _ _ _ _)).trans ?_)
    refine (congrArg CommaMorphism.left (elementsOverMap_comp _ _ _).symm).trans ?_
    exact (elementPairsComparison_snd _ _ _).symm)

/-- The target pulled back to two powers, along a diagonal. -/
def targetRestrict (W : Prestack k) (φ : ι → κ) :
    (Over.map (Prestack.Hom.points (tuplesDiagonal X φ))).obj (targetOverTuples X W κ) ⟶
      targetOverTuples X W ι :=
  Over.homMk (pullback.lift (pullback.fst W.proj (tuplesDeRham X κ).proj)
      (pullback.snd _ _ ≫ Prestack.Hom.points (tuplesDiagonal X φ))
      (by rw [Category.assoc, Prestack.Hom.points_proj]; exact pullback.condition))
    (pullback.lift_snd _ _ _)

/-- The map `W_{X^κ} ⟶ W_{X^ι}` along the diagonal of `φ : ι → κ`: a point `x` with a map out of
its neighbourhood goes to `x ∘ φ` with the restriction to the neighbourhood of that.  Here `X` is
any scheme over any commutative ring `k`; in the source it is a smooth and complete curve over a
field of characteristic zero.

See more: gaitsgory-outline-gl2 p.32 ; gaitsgory-outline-gl2 p.31
Convention: the map of the restrictions to (X^κ)_dR and (X^ι)_dR of the source's prestack over Ran(X) along a diagonal of 4.1.2; φ may be any map of labels. -/
def spreadDiagonal (W : Prestack k) (φ : ι → κ) :
    spreadPrestack X W κ ⟶ spreadPrestack X W ι :=
  ObjectProperty.homMk (Over.homMk
    (mappingFibration.pushBase (isDiscreteLeftFibration_tuplesDiagonal X φ)
      (incidenceRestrict X φ) (targetRestrict X W φ)).left
    (by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Over.w
        (mappingFibration.pushBase (isDiscreteLeftFibration_tuplesDiagonal X φ)
          (incidenceRestrict X φ) (targetRestrict X W φ)))).trans ?_)
      exact (Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Prestack.Hom.points_proj (tuplesDiagonal X φ)))))

/-- The diagonal of the identity is the identity. -/
theorem tuplesDiagonal_id : tuplesDiagonal X (id : ι → ι) = 𝟙 _ :=
  ObjectProperty.hom_ext _ ((congrArg (elementsOverMap _)
    (show tupleDiagonal X (id : ι → ι) = 𝟙 _ from rfl)).trans (elementsOverMap_id _ _))

/-- Diagonals compose. -/
theorem tuplesDiagonal_comp (φ : ι → κ) (ψ : κ → μ) :
    tuplesDiagonal X (ψ ∘ φ) = tuplesDiagonal X ψ ≫ tuplesDiagonal X φ :=
  ObjectProperty.hom_ext _ ((congrArg (elementsOverMap _)
    (show tupleDiagonal X (ψ ∘ φ) = tupleDiagonal X ψ ≫ tupleDiagonal X φ from rfl)).trans
      (elementsOverMap_comp _ _ _))

/-- The value of `incidenceRestrict` at pairs of elements. -/
theorem comparison_incidenceRestrict (φ : ι → κ) :
    elementPairsComparison (animatedAlgebras.reducedPiZero k) (incidenceTuple X ι)
        (tupleDiagonal X φ) ≫ (incidenceRestrict X φ).left =
      (elementsOverMap (animatedAlgebras.reducedPiZero k) (incidenceOfPair X φ)).left :=
  elementPairsComparison_elementsOverPair _ _ _ _

/-- Along the identity an incidence stays as it is. -/
theorem incidenceRestrict_id :
    (incidenceRestrict X (id : ι → ι)).left = pullback.fst _ _ := by
  have := isIso_elementPairsComparison (animatedAlgebras.reducedPiZero k) (incidenceTuple X ι)
    (tupleDiagonal X id)
  refine (cancel_epi (elementPairsComparison (animatedAlgebras.reducedPiZero k)
    (incidenceTuple X ι) (tupleDiagonal X id))).1 ((comparison_incidenceRestrict X id).trans ?_)
  refine Eq.trans (congrArg (fun e => (elementsOverMap _ e).left) ?_)
    (elementPairsComparison_fst _ _ _).symm
  ext R p
  exact ULift.ext _ _ (Subtype.ext (Prod.ext (congrArg ULift.down p.2).symm rfl))

/-- An incidence over `x ∘ (ψ ∘ φ)` gives one over `(x ∘ ψ) ∘ φ`. -/
def pairsPush (φ : ι → κ) (ψ : κ → μ) :
    elementPairs (incidenceTuple X ι) (tupleDiagonal X (ψ ∘ φ)) ⟶
      elementPairs (incidenceTuple X ι) (tupleDiagonal X φ) where
  app R := ↾fun p => ⟨(p.1.1, (tupleDiagonal X ψ).app R p.1.2), p.2⟩

/-- An incidence over `x ∘ (ψ ∘ φ)` gives one over `x ∘ ψ`, with the tuple `x`. -/
def pairsPull (φ : ι → κ) (ψ : κ → μ) :
    elementPairs (incidenceTuple X ι) (tupleDiagonal X (ψ ∘ φ)) ⟶
      elementPairs (incidenceTuple X κ) (tupleDiagonal X ψ) where
  app R := ↾fun p => ⟨((incidenceOfPair X φ).app R ((pairsPush X φ ψ).app R p), p.1.2), rfl⟩
  naturality R R' f := by
    ext p
    rfl

/-- Restriction of incidences along a composite is the composite of the restrictions. -/
theorem incidenceRestrict_comp (φ : ι → κ) (ψ : κ → μ) :
    (incidenceRestrict X (ψ ∘ φ)).left = pullback.lift
      (pullback.lift (pullback.fst (incidenceDeRham X ι).hom _)
          (pullback.snd (incidenceDeRham X ι).hom (Prestack.Hom.points (tuplesDiagonal X (ψ ∘ φ))) ≫
            Prestack.Hom.points (tuplesDiagonal X ψ))
          (by rw [Category.assoc, show Prestack.Hom.points (tuplesDiagonal X ψ) ≫
              Prestack.Hom.points (tuplesDiagonal X φ) =
              Prestack.Hom.points (tuplesDiagonal X (ψ ∘ φ)) from
                (congrArg Prestack.Hom.points (tuplesDiagonal_comp X φ ψ)).symm]
              exact pullback.condition) ≫ (incidenceRestrict X φ).left)
      (pullback.snd (incidenceDeRham X ι).hom _)
      (by rw [Category.assoc]; erw [Over.w (incidenceRestrict X φ)]
          exact pullback.lift_snd _ _ _) ≫ (incidenceRestrict X ψ).left := by
  let r := animatedAlgebras.reducedPiZero k
  have := isIso_elementPairsComparison r (incidenceTuple X ι) (tupleDiagonal X (ψ ∘ φ))
  refine (cancel_epi (elementPairsComparison r (incidenceTuple X ι)
    (tupleDiagonal X (ψ ∘ φ)))).1 ((comparison_incidenceRestrict X _).trans ?_)
  have h₁ : elementPairsComparison r (incidenceTuple X ι) (tupleDiagonal X (ψ ∘ φ)) ≫
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫
        (elementsOverMap r (tupleDiagonal X ψ)).left) (by
          rw [Category.assoc, ← Over.comp_left, ← elementsOverMap_comp]
          exact pullback.condition) =
      (elementsOverMap r (pairsPush X φ ψ)).left ≫
        elementPairsComparison r (incidenceTuple X ι) (tupleDiagonal X φ) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, elementPairsComparison_fst,
        elementPairsComparison_fst, ← Over.comp_left, ← elementsOverMap_comp]
      rfl
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, elementPairsComparison_snd,
        reassoc_of% elementPairsComparison_snd, ← Over.comp_left, ← elementsOverMap_comp,
        ← Over.comp_left, ← elementsOverMap_comp]
      rfl
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ (incidenceRestrict X ψ).left)
    (?_ : (elementsOverMap r (pairsPull X φ ψ)).left ≫
      elementPairsComparison r (incidenceTuple X κ) (tupleDiagonal X ψ) = _))
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (comparison_incidenceRestrict X ψ)).symm
    exact (congrArg (fun e => (elementsOverMap r e).left) (show incidenceOfPair X (ψ ∘ φ) =
      pairsPull X φ ψ ≫ incidenceOfPair X ψ from rfl)).trans
        (congrArg CommaMorphism.left (elementsOverMap_comp r (pairsPull X φ ψ) _))
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, elementPairsComparison_fst, ← Over.comp_left, ← elementsOverMap_comp]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg _ (pullback.lift_fst _ _ _)).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ (incidenceRestrict X φ).left) h₁).symm
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (comparison_incidenceRestrict X φ)).symm
      exact (congrArg (fun e => (elementsOverMap r e).left) (show pairsPull X φ ψ ≫
        elementPairs.fst (incidenceTuple X κ) (tupleDiagonal X ψ) =
          pairsPush X φ ψ ≫ incidenceOfPair X φ from rfl)).trans
            (congrArg CommaMorphism.left (elementsOverMap_comp r (pairsPush X φ ψ) _))
    · rw [Category.assoc, elementPairsComparison_snd, ← Over.comp_left, ← elementsOverMap_comp]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact (elementPairsComparison_snd r _ _).symm.trans
        (congrArg _ (pullback.lift_snd _ _ _)).symm

/-- Along the identity of labels the map is the identity. -/
theorem spreadDiagonal_id (W : Prestack k) :
    spreadDiagonal X W (id : ι → ι) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (mappingFibration.pushBase_id _
      (congrArg Prestack.Hom.points (tuplesDiagonal_id X)) _ (incidenceRestrict_id X) _ (by
        refine pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm) ?_
        refine (pullback.lift_snd _ _ _).trans ?_
        rw [tuplesDiagonal_id]
        exact (Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The maps along diagonals compose. -/
theorem spreadDiagonal_comp (W : Prestack k) (φ : ι → κ) (ψ : κ → μ) :
    spreadDiagonal X W (ψ ∘ φ) = spreadDiagonal X W ψ ≫ spreadDiagonal X W φ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (mappingFibration.pushBase_comp (isDiscreteLeftFibration_tuplesDiagonal X φ)
      (isDiscreteLeftFibration_tuplesDiagonal X ψ)
      (isDiscreteLeftFibration_tuplesDiagonal X (ψ ∘ φ))
      (congrArg Prestack.Hom.points (tuplesDiagonal_comp X φ ψ)) _ _ _
      (incidenceRestrict_comp X φ ψ) _ _ _ (by
        refine pullback.hom_ext ?_ ?_
        · refine (pullback.lift_fst _ _ _).trans ?_
          exact ((Category.assoc _ _ _).trans ((congrArg _ (pullback.lift_fst _ _ _)).trans
            (pullback.lift_fst _ _ _))).symm
        · refine (pullback.lift_snd _ _ _).trans ?_
          refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg _
            (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (pullback.lift_snd _ _ _))))).symm
          rw [tuplesDiagonal_comp]
          exact (Category.assoc _ _ _).symm)))

end LanglandsStatement

end
