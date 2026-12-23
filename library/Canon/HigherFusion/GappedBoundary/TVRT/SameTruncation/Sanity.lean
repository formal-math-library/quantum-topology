import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherFusion.GappedBoundary.CircleValue.Sanity
import Canon.HigherFusion.GappedBoundary.TVRT.SameTruncation
import Canon.Lemmas.CircleCore.Uniqueness.Truncation
import Canon.Lemmas.CobordismSingularities.Structured.RestrictedValues
import Canon.Lemmas.HigherFusion.GappedBoundary.CircleParity
import Canon.Lemmas.HigherFusion.GappedBoundary.CommonLiftedTruncation
import Canon.Lemmas.HigherFusion.GappedBoundary.CommonTruncation
import Canon.Lemmas.HigherFusion.GappedBoundary.UnitTheory
import Canon.Lemmas.Supplements.FramedPoints.Uniqueness
import Canon.Lemmas.FurtherNotions.FramedPoints.Theory

/-!
# Tests for framed theories with the same truncation

* Having the same truncation is an equivalence relation, and equivalent theories are so related.
* If two theories have the same truncation, then their truncations in the sense of
  `HigherFusion.truncation` are one functor, followed by equivalences to the two targets.
* Theories with the same truncation have equivalent values at closed 1-manifolds and at all bordisms
  of dimensions two and three between them.
* Values at points are forgotten. The theory that counts framed points with signs and the one that
  counts them twice have the same truncation, but they are not equivalent.
* The identity of the framed bordisms and the theory constant at the empty manifold have different
  truncations: they differ at the circles.
* The truncation of a Turaev–Viro theory determines the Drinfeld centre of the fusion category at
  the point, and nothing but this centre is the value at the bounding circle of all Turaev–Viro
  theories with that truncation.
-/

noncomputable section

namespace HigherFusion.SameTruncationSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {T T' : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj}

/-- It is an equivalence relation. -/
theorem equivalence_haveSameTruncation : Equivalence (HaveSameTruncation (A := A)) :=
  ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- Equivalent theories have the same truncation. -/
theorem haveSameTruncation_of_equivalent
    (h : SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma 3 3) A).core) T = SSet.π₀.mk T') :
    HaveSameTruncation T T' :=
  congrArg (SSet.mapπ₀ (symmMonoidalFun.restrictAlong (subGamma.ι (PBordFrGamma 3 3) _ _) A)) h

/-- **The truncations are the same.** If `T` and `T'` have the same truncation, then one functor `t`
on the bordisms of dimensions one to three gives the truncation of both: its target `W` is
equivalent to the targets of the two truncations, and these are `t` followed by the equivalences.
Here the truncations are those of `HigherFusion.truncation`, at any empty manifold `e`. -/
theorem exists_common_truncation (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (h : HaveSameTruncation T T') (e : Obj ((PBordFrGamma 3 3).obj (0 : ℕ))) :
    ∃ (W : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (t : loopGamma 1 (PBordFrGamma 3 3) e ⟶ W)
      (a : W ⟶ truncationTarget e T) (a' : W ⟶ truncationTarget e T'),
      (∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
        (∀ m K, IsWeakEquivalence ((a'.app m).app K)) ∧
          symmMonoidalFun.ofNatTrans (t ≫ a) = truncation e T ∧
            symmMonoidalFun.ofNatTrans (t ≫ a') = truncation e T' :=
  exists_truncation_span kA h e

/-- The same holds one universe up, for the truncations from which `truncationIn` is made. -/
theorem exists_common_liftedTruncation (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (h : HaveSameTruncation T T') :
    ∃ (W : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) (t : framedBordLoop.{1} ⟶ W)
      (a : W ⟶ truncationTarget emptyBordBase (liftedTheory T))
      (a' : W ⟶ truncationTarget emptyBordBase (liftedTheory T')),
      (∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
        (∀ m K, IsWeakEquivalence ((a'.app m).app K)) ∧
          symmMonoidalFun.ofNatTrans (t ≫ a) = liftedTruncation T ∧
            symmMonoidalFun.ofNatTrans (t ≫ a') = liftedTruncation T' :=
  exists_liftedTruncation_span kA h

/-- Theories with the same truncation have equivalent values at every bordism `p` of positive
dimension. -/
theorem π₀_mk_evalAt_eq (h : HaveSameTruncation T T') (k : (Fin 3 → SimplexCategory)ᵒᵖ)
    (p : ((positiveBord.obj (1 : ℕ)).obj k) _⦋0⦌) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt A k p.1).app (op ⦋0⦌) T) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt A k p.1).app (op ⦋0⦌) T') := by
  have key (Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj) :
      (symmMonoidalFun.evalAt A k p.1).app (op ⦋0⦌) Z =
        (symmMonoidalFun.evalAt A k p).app (op ⦋0⦌) (restrictToPositive Z) :=
    (symmMonoidalFun.evalAt_precomp_image (subGamma.ι (PBordFrGamma 3 3) _ _) ((1 : ℕ), k) p
      Z).symm
  rw [key, key]
  exact congrArg (SSet.mapπ₀ (symmMonoidalFun.evalAt A k p)) h

/-- Selections of intervals, unions and parts of empty bordisms are empty. -/
theorem map_eq_empty {m m' : SegalGamma} (g : m ⟶ m') {k k' : (Fin 3 → SimplexCategory)ᵒᵖ}
    (φ : k ⟶ k') {s : (((PBordFrGamma 3 3).obj m).obj k) _⦋0⦌} (h : s.1.2 = fun _ => ∅) :
    ((((PBordFrGamma 3 3).map g).app k').app (op ⦋0⦌)
      ((((PBordFrGamma 3 3).obj m).map φ).app (op ⦋0⦌) s)).1.2 = fun _ => ∅ :=
  funext fun _ => Set.iUnion_eq_empty.2 fun β => Set.iUnion_eq_empty.2 fun _ =>
    Set.eq_empty_of_forall_notMem fun z hz => by
      have := hz.1
      rw [h] at this
      exact this

/-- A closed 1-manifold, as a bordism of positive dimension. -/
def closedCurve (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌)
    (h : HasEmptyEnds p) : ((positiveBord.obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌ :=
  ⟨p, fun g v => ⟨fun φ => by
    rw [show v = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _),
      CategoryTheory.Functor.map_id]
    let u : zeroIndex 3 ⟶ endIndex := fun i => SimplexCategory.const _ _ 0
    have hφ : φ = (endHom ((φ.unop 0).toOrderHom 0)).op ≫ u.op := by
      refine Quiver.Hom.unop_inj (funext fun i =>
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_)))
      obtain rfl : x = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine Fin.cases rfl (fun i => ?_) i
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [hφ, Functor.map_comp]
    exact map_eq_empty g u.op (h _), fun _ => trivial⟩⟩

/-- The identity theory of the framed bordisms and the theory constant at the empty manifold have
different truncations: the first takes the two framed circles to different components. -/
theorem not_haveSameTruncation_id (e : NUpleSimplicialSpace.Obj ((PBordFrGamma 3 3).obj (0 : ℕ))) :
    ¬ HaveSameTruncation (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma 3 3)))
      (symmMonoidalFun.ofNatTrans (unitTrans (PBordFrGamma 3 3) e)) := fun h => by
  have h₀ := π₀_mk_evalAt_eq h _ (closedCurve boundingCircle hasEmptyEnds_boundingCircle)
  have h₁ := π₀_mk_evalAt_eq h _ (closedCurve nonBoundingCircle hasEmptyEnds_nonBoundingCircle)
  rw [MonoidalFunSanity.evalAt_ofNatTrans, MonoidalFunSanity.evalAt_ofNatTrans,
    unitTrans_app_one] at h₀ h₁
  exact π₀_boundingCircle_ne_nonBoundingCircle (h₀.trans h₁.symm)

/-- **Values at points are forgotten.** A commutative monoid is a symmetric monoidal 3-category with
identity morphisms only. All theories with values in it have the same truncation. -/
theorem haveSameTruncation_monoid {M : Type} [AddCommMonoid M]
    (T T' : (symmMonoidalFun (PBordFrGamma 3 3) ((gammaConst 3).obj (AddCommMonCat.of M))).Obj) :
    HaveSameTruncation T T' := by
  obtain ⟨f, rfl⟩ := FurtherNotions.FramedPoints.exists_ofNatTrans_eq T
  obtain ⟨g, rfl⟩ := FurtherNotions.FramedPoints.exists_ofNatTrans_eq T'
  have key (f : PBordFrGamma 3 3 ⟶ (gammaConst 3).obj (AddCommMonCat.of M)) :
      restrictToPositive (symmMonoidalFun.ofNatTrans f) =
        symmMonoidalFun.ofNatTrans (subGamma.ι (PBordFrGamma 3 3) _ _ ≫ f) :=
    coherentNat.precomp_ofNatTrans _ _
  unfold HaveSameTruncation
  rw [key, key]
  congr 2
  refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun K => ?_))
  refine discrete_hom_ext fun p => funext fun β => ?_
  let v : K ⟶ op (zeroIndex 3) := Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (K.unop i) 0
  have he : ((((PBordFrGamma 3 3).obj (1 : ℕ)).map v).app (op ⦋0⦌)
      ((((PBordFrGamma 3 3).map (SegalGamma.segalMorphism m β)).app K).app (op ⦋0⦌) p.1)).1.2 =
        fun _ => ∅ := by
    have h := (p.2 (SegalGamma.segalMorphism m β) (𝟙 _)).1 v
    rw [CategoryTheory.Functor.map_id] at h
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app
      (((PBordFrGamma 3 3).map (SegalGamma.segalMorphism m β)).naturality v) (op ⦋0⦌)) p.1
    exact (congrArg (fun s : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj
      (op (zeroIndex 3))) _⦋0⦌ => s.1.2) h').symm.trans h
  have hp : ∀ f : PBordFrGamma 3 3 ⟶ (gammaConst 3).obj (AddCommMonCat.of M),
      (((f.app m).app K).app (op ⦋0⦌) p.1 : Fin m → M) β = 0 := fun f =>
    (Supplements.FramedPoints.app_eq_value f p.1 β).trans
      ((Supplements.FramedPoints.value_map f v _).symm.trans
        (Supplements.FramedPoints.value_eq_zero f he))
  exact (hp f).trans (hp g).symm

/-- Theories that are not equivalent can have the same truncation: for example the theory that
counts framed points with signs, and the theory that counts them twice. -/
theorem exists_haveSameTruncation_ne :
    ∃ T T' : (symmMonoidalFun (PBordFrGamma 3 3)
      ((gammaConst 3).obj (AddCommMonCat.of ℤ))).core _⦋0⦌,
        HaveSameTruncation T T' ∧ SSet.π₀.mk T ≠ SSet.π₀.mk T' := by
  let d := (gammaConst 3).map (AddCommMonCat.ofHom (AddMonoidHom.mulRight (2 : ℤ)))
  refine ⟨symmMonoidalFun.ofNatTrans pointCountGamma,
    symmMonoidalFun.ofNatTrans (pointCountGamma ≫ d), haveSameTruncation_monoid _ _, fun h => ?_⟩
  have h₁ (f : PBordFrGamma 3 3 ⟶ (gammaConst 3).obj (AddCommMonCat.of ℤ)) :
      discreteHomEquiv (symmMonoidalFun.evalObj _ (PBordFrGamma.signedPoint 3 1))
        (SSet.π₀.mk (symmMonoidalFun.ofNatTrans f)) =
          ((f.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) (PBordFrGamma.signedPoint 3 1) :=
    MonoidalFunSanity.evalObj_ofNatTrans _ _
  have h₂ := (h₁ pointCountGamma).symm.trans ((congrArg _ h).trans (h₁ (pointCountGamma ≫ d)))
  have h₃ := (pointCountGamma_signedPoint 1).symm.trans (h₂.trans (congrArg
    (fun x => ((d.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) x)
      (pointCountGamma_signedPoint 1)))
  have h₄ : (1 : ℤ) = 1 * 2 := congrFun h₃ 0
  simp at h₄

section TuraevViro

open TensorCat CircleValueTests

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {Φ Φ' : FinTensorCat.{0, 0, 1} ℂ} {T T' : (symmMonoidalFun (PBordFrGamma 3 3) E.model).Obj}

/-- Let the Turaev–Viro theory `T` have the fusion category `Φ` at the point. A braided category is
the value at the bounding circle of all Turaev–Viro theories with the truncation of `T` if and only
if it is the Drinfeld centre of `Φ`. -/
theorem forall_isCircleValue_iff [AdditionalLemmas.CircleCore.HasClosedSurfaces]
    {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] (hΦ : IsFusionCat Φ)
    (hT : IsEquivalentObj (E.tc.obj (1 : ℕ)) (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
      ((PBordFrGamma.evalPoint 3 E.model).app (op ⦋0⦌) T)) (E.pres.obj Φ)) :
    (∀ T', HaveSameTruncation T T' → E.IsCircleValue (E.theoryIn T') B) ↔ IsCentreOf B Φ :=
  ⟨fun h => (isCircleValue_theoryIn_iff hΦ hT).1 (h T rfl),
    fun h _ e => ((isCircleValue_theoryIn_iff hΦ hT).2 h).of_haveSameTruncation e⟩

/-- Turaev–Viro theories with the same truncation have fusion categories with the same Drinfeld
centre at the point. -/
theorem isBraidedEquivalent_of_haveSameTruncation [AdditionalLemmas.CircleCore.HasClosedSurfaces]
    (hΦ : IsFusionCat Φ) (hΦ' : IsFusionCat Φ')
    (hT : IsEquivalentObj (E.tc.obj (1 : ℕ)) (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
      ((PBordFrGamma.evalPoint 3 E.model).app (op ⦋0⦌) T)) (E.pres.obj Φ))
    (hT' : IsEquivalentObj (E.tc.obj (1 : ℕ)) (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
      ((PBordFrGamma.evalPoint 3 E.model).app (op ⦋0⦌) T')) (E.pres.obj Φ'))
    (h : HaveSameTruncation T T') :
    IsBraidedEquivalent ℂ (DrinfeldCenter Φ.carrier) (DrinfeldCenter Φ'.carrier) :=
  (isCircleValue_theoryIn_iff hΦ' hT').1
    ((forall_isCircleValue_iff hΦ hT).2 (IsBraidedEquivalent.refl ℂ _) T' h)

end TuraevViro

end HigherFusion.SameTruncationSanity

end
