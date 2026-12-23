import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Cartesian

/-!
# Constant diagrams of pairs

The diagram with constant value a pair `P` classifies the projection of the product with `P`, as a
pair coCartesian fibration and as a pair Cartesian fibration.

## Main definitions and results

* `ComplementaryLemmas.prodPair`, `ComplementaryLemmas.prodPairFst`: products of pairs.
* `ComplementaryLemmas.isCoclassifiedBy_const`, `ComplementaryLemmas.isClassifiedBy_const`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  Limits

noncomputable section

namespace ComplementaryLemmas

/-- The edges in the image of a constant map are ingressive. -/
theorem ingressive_const {A C : SSet.{u}} [C.Quasicategory] (I : PairStructure C) (x : C _⦋0⦌)
    (a : A _⦋1⦌) : I.mem ((SSet.const x : A ⟶ C).app _ a) :=
  (congrArg (fun φ => I.mem (C.map (Quiver.Hom.op φ) x))
    (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) (SimplexCategory.σ 0) _)).mp
      (ingressive_of_isInvertibleEdge I (isInvertibleEdge_id x))

variable {X B P : Pair.{u}} {p : X ⟶ B} {r : X.carrier ⟶ P.carrier}

/-- **A constant diagram classifies the projection of a product**, here a product of a pair with
equivalences as ingressive edges and the value. -/
theorem isCoclassifiedBy_const_of_isPullback
    (sq : IsPullback r p.hom (terminalMap _) (terminalMap _))
    (hB : ∀ e, B.ingressive.mem e → IsEquivalenceEdge e)
    (hX : ∀ e, X.ingressive.mem e ↔
      B.ingressive.mem (p.hom.app _ e) ∧ P.ingressive.mem (r.app _ e)) :
    p.IsCoclassifiedBy (SSet.const (pairVertex P)) := by
  have := P.quasicategory
  have := B.quasicategory
  have := HomInitial.quasicategory_point.{u}
  have hP := isCoCartesianFibration_point (terminalMap P.carrier)
  refine ⟨⟨hB, isCocartesianFibration_of_isPullback sq, fun η F ⟨H, _, h₀, h₁, hH⟩ e he => ?_⟩, ?_⟩
  · have key : AreNaturallyEquivalent (pullback.fst _ _ ≫ r) (F ≫ pullback.fst _ _ ≫ r) := by
      refine ⟨H ≫ r, ?_, ?_, fun d => ?_⟩
      · rw [← Category.assoc, h₀]
      · rw [← Category.assoc, h₁, Category.assoc]
      · have hd : IsCoCartesianEdge (terminalMap P.carrier)
            (yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ H ≫ r)) := by
          rw [← Category.assoc, SSet.yonedaEquiv_comp]
          exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hP sq _).2
            ((isCocartesianEdge_iff _ _).1 (hH d))
        exact (isInvertibleEdge_iff_edge _).2 (hd.isInvertibleEdge_of_base hP.1 (Edge.mk' _)
          (isInvertibleEdge_point _))
    refine (hX _).2 ⟨?_, (ingressive_app_iff P.ingressive key e).1 ((hX _).1 he).2⟩
    exact (congrArg (fun φ : fiber p.hom _ ⟶ B.carrier => B.ingressive.mem (φ.app _ (F.app _ e)))
      (pullback.condition (f := p.hom) (g := SSet.const (B.carrier.δ 0 η)))).mpr
        (ingressive_const B.ingressive _ _)
  · obtain ⟨e, he, hi⟩ := exists_isClassifyingEquivalence_const sq
    refine ⟨e, he, fun s a => ?_⟩
    obtain ⟨i, rfl, hq, hr⟩ := hi s
    refine (ingressive_app_iff P.ingressive hr a).trans (Iff.trans ?_ (hX _).symm)
    exact ⟨fun h => ⟨(congrArg (fun φ : P.carrier ⟶ B.carrier => B.ingressive.mem (φ.app _ a))
      hq).mpr (ingressive_const B.ingressive s a), h⟩, fun h => h.2⟩

/-! ### The Cartesian case -/

/-- The opposite of a constant diagram of pairs is constant. -/
theorem isOppositeDiagram_const {K : SSet.{u + 1}} (P : Pair.{u}) :
    IsOppositeDiagram (SSet.const (pairVertex P) : K ⟶ _) (SSet.const (pairVertex (pairOp P))) :=
  let v : TwistedMaps pairCategory.{u}.Obj := show pairCategory.{u}.Obj from P
  ⟨SSet.const ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm v)), rfl, rfl⟩

/-- **A constant diagram classifies the projection of a product** as a Cartesian fibration. -/
theorem isClassifiedBy_const_of_isPullback
    (sq : IsPullback r p.hom (terminalMap _) (terminalMap _))
    (hB : ∀ e, B.ingressive.mem e → IsEquivalenceEdge e)
    (hX : ∀ e, X.ingressive.mem e ↔
      B.ingressive.mem (p.hom.app _ e) ∧ P.ingressive.mem (r.app _ e)) :
    p.IsClassifiedBy (SSet.const (pairVertex P)) := by
  have := P.quasicategory
  have := B.quasicategory
  have h : Pair.Hom.IsCoclassifiedBy (pairOpMap p) (SSet.const (pairVertex (pairOp P))) :=
    isCoclassifiedBy_const_of_isPullback (r := opFunctor.map r) (isPullback_op sq)
      (fun e he => (isEquivalenceEdge_op_iff e).2 (hB _ he)) fun e => hX (opObjEquiv e)
  have := HomInitial.quasicategory_point.{u}
  have : P.carrier.op.Quasicategory := (pairOp P).quasicategory
  have hP := isCoCartesianFibration_point (terminalMap P.carrier.op)
  refine ⟨⟨hB, isCartesianFibration_of_isPullback sq, fun η F ⟨H, _, h₀, h₁, hH⟩ e he => ?_⟩,
    _, isOppositeDiagram_const P, h⟩
  · have key : AreNaturallyEquivalent (F ≫ pullback.fst _ _ ≫ r) (pullback.fst _ _ ≫ r) := by
      refine ⟨H ≫ r, ?_, ?_, fun d => ?_⟩
      · rw [← Category.assoc, h₀, Category.assoc]
      · rw [← Category.assoc, h₁]
      · let x := yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ H)
        have hd := (Straightening.isCoCartesianEdge_app_iff_of_isPullback hP (isPullback_op sq) _).2
          ((isCartesianEdge_iff_isCoCartesianEdge_op x).1 (hH d))
        exact (isInvertibleEdge_opEdge_iff _).1 (isInvertibleEdge_of_edge_eq
          (f := Edge.mk' (opObjEquiv.symm (r.app _ x))) (congrArg (fun z => opObjEquiv.symm z)
            (SSet.yonedaEquiv_comp _ r).symm) ((isInvertibleEdge_iff_edge _).2
              (hd.isInvertibleEdge_of_base hP.1 (Edge.mk' _) (isInvertibleEdge_point _))))
    refine (hX _).2 ⟨?_, (ingressive_app_iff P.ingressive key e).2 ((hX _).1 he).2⟩
    exact (congrArg (fun φ : fiber p.hom _ ⟶ B.carrier => B.ingressive.mem (φ.app _ (F.app _ e)))
      (pullback.condition (f := p.hom) (g := SSet.const (B.carrier.δ 1 η)))).mpr
        (ingressive_const B.ingressive _ _)

/-! ### Products of pairs -/

/-- A product is a pullback over the point. -/
theorem isPullback_snd_fst (K A : SSet.{u}) :
    IsPullback (snd K A) (fst K A) (terminalMap _) (terminalMap _) :=
  IsPullback.of_forall_isPullback_app fun _ => (Types.isPullback_iff _ _ _ _).2
    ⟨ConcreteCategory.hom_ext _ _ fun _ => point_obj_eq _ _, fun _ _ h => Prod.ext h.2 h.1,
      fun a k _ => ⟨(k, a), rfl, rfl⟩⟩

/-- A product of infinity-categories is an infinity-category. -/
theorem quasicategory_prod (K A : SSet.{u}) [K.Quasicategory] [A.Quasicategory] :
    (K ⊗ A : SSet.{u}).Quasicategory :=
  have := ((isCoCartesianFibration_point (terminalMap A)).of_isPullback (isPullback_snd_fst K A)).1
  quasicategory_of_innerFibration (fst K A)

/-- The product of two pairs: an edge is ingressive when both of its parts are. -/
def prodPair (P Q : Pair.{u}) : Pair.{u} where
  carrier := P.carrier ⊗ Q.carrier
  quasicategory :=
    have := P.quasicategory
    have := Q.quasicategory
    quasicategory_prod P.carrier Q.carrier
  ingressive :=
    have := P.quasicategory
    have := Q.quasicategory
    have := quasicategory_prod P.carrier Q.carrier
    { mem := fun e => P.ingressive.mem e.1 ∧ Q.ingressive.mem e.2
      equivalence_mem := fun e he =>
        ⟨(comapStructure P.ingressive (fst P.carrier Q.carrier)).equivalence_mem e he,
          (comapStructure Q.ingressive (snd P.carrier Q.carrier)).equivalence_mem e he⟩
      comp_mem := fun σ h₂ h₀ =>
        ⟨P.ingressive.comp_mem σ.1 h₂.1 h₀.1, Q.ingressive.comp_mem σ.2 h₂.2 h₀.2⟩ }

/-- The first projection of a product of pairs. -/
def prodPairFst (P Q : Pair.{u}) : prodPair P Q ⟶ P :=
  Pair.Hom.mk (fst _ _) fun _ h => h.1

variable (S : SSet.{u}) [S.Quasicategory] (P)

/-- **The constant diagram at a pair classifies the projection of the product** of an
infinity-category with that pair, as a pair coCartesian fibration. -/
theorem isCoclassifiedBy_const :
    (prodPairFst (Pair.minimal S) P).IsCoclassifiedBy (SSet.const (pairVertex P)) :=
  isCoclassifiedBy_const_of_isPullback (isPullback_snd_fst _ _) (fun _ h => h) fun _ => Iff.rfl

/-- **The constant diagram at a pair classifies the projection of the product** of an
infinity-category with that pair, as a pair Cartesian fibration. -/
theorem isClassifiedBy_const :
    (prodPairFst (Pair.minimal S) P).IsClassifiedBy (SSet.const (pairVertex P)) :=
  isClassifiedBy_const_of_isPullback (isPullback_snd_fst _ _) (fun _ h => h) fun _ => Iff.rfl

end ComplementaryLemmas
