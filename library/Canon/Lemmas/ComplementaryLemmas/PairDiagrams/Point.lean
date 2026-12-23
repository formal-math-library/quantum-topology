import Canon.AlgebraicTopology.Quasicategory.Cocartesian
import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.PairVertex
import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.TraceFunctor.Cone

/-!
# Fibrations that are constant

A product with an infinity-category is a Cartesian and a coCartesian fibration over the other
factor, classified by a constant diagram.  Products are taken as pullbacks over the point.

## Main results

* `ComplementaryLemmas.isCocartesianFibration_iff`: the two descriptions of coCartesian fibrations agree.
* `ComplementaryLemmas.isCocartesianFibration_of_isPullback`,
  `ComplementaryLemmas.isCartesianFibration_of_isPullback`
* `ComplementaryLemmas.exists_isClassifyingEquivalence_const`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  Limits

noncomputable section

namespace ComplementaryLemmas

/-- The two descriptions of coCartesian edges agree. -/
theorem isCocartesianEdge_iff {X S : SSet.{u}} (p : X ⟶ S) (e : X _⦋1⦌) :
    IsCocartesianEdge p e ↔ IsCoCartesianEdge p e :=
  ⟨fun h n σ τ hw he => by
    obtain ⟨l⟩ := (h n σ τ he ⟨hw⟩).exists_lift
    exact ⟨l.l, l.fac_left, l.fac_right⟩,
  fun h n σ τ he sq => by
    obtain ⟨l, hl, hr⟩ := h n σ τ sq.w he
    exact ⟨⟨⟨l, hl, hr⟩⟩⟩⟩

/-- The two descriptions of coCartesian fibrations agree. -/
theorem isCocartesianFibration_iff {X S : SSet.{u}} (p : X ⟶ S) :
    IsCocartesianFibration p ↔ IsCoCartesianFibration p := by
  refine and_congr (innerFibration_iff p).symm ?_
  simp only [isCocartesianEdge_iff]

/-- A map is a Cartesian fibration if its opposite is a coCartesian one. -/
theorem isCartesianFibration_of_op {X S : SSet.{u}} {p : X ⟶ S} [SSet.InnerFibration p]
    (hp : IsCoCartesianFibration (opFunctor.map p)) : SSet.IsCartesianFibration p := by
  refine ⟨inferInstance, fun y f hf => ?_⟩
  obtain ⟨e, he, hpe, hc⟩ := hp.2 (opObjEquiv.symm y) (opObjEquiv.symm f)
    ((op_δ S 1 _).trans (congrArg opObjEquiv.symm hf))
  exact ⟨opObjEquiv e, (congrArg opObjEquiv (op_δ X 1 e)).symm.trans (congrArg opObjEquiv he),
    congrArg opObjEquiv hpe, (isCartesianEdge_iff_isCoCartesianEdge_op _).2 hc⟩

/-- The map to the point. -/
abbrev terminalMap (X : SSet.{u}) : X ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from X

/-- Every edge of the point is invertible. -/
theorem isInvertibleEdge_point (e : (Δ[0] : SSet.{u}) _⦋1⦌) :
    (Δ[0] : SSet.{u}).IsInvertibleEdge e :=
  ⟨(Edge.InvStruct.invStructId (stdSimplex.obj₀Equiv.symm 0)).ofEq (point_obj_eq _ _)⟩

/-- Every edge of the point is an equivalence. -/
theorem isEquivalenceEdge_point (e : (Δ[0] : SSet.{u}) _⦋1⦌) : IsEquivalenceEdge e :=
  have := HomInitial.quasicategory_point.{u}
  (isInvertibleEdge_iff_isIso_homMk (Edge.mk' e)).1 (isInvertibleEdge_point e)

/-- The fibre of an infinity-category over a vertex of the point is equivalent to it. -/
theorem isEquivalence_fiber_point {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ Δ[0])
    (s : (Δ[0] : SSet.{u}) _⦋0⦌) : IsEquivalence (pullback.fst _ _ : fiber p s ⟶ X) := by
  have : IsIso (SSet.const s : (Δ[0] : SSet.{u}) ⟶ Δ[0]) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const s) (𝟙 _)]
    infer_instance
  have := quasicategory_of_iso (asIso (pullback.fst _ _ : fiber p s ⟶ X)).symm
  exact isEquivalence_of_isIso _

/-- A simplicial set is its product with the point. -/
theorem isPullback_id_terminalMap (X : SSet.{u}) :
    IsPullback (𝟙 X) (terminalMap X) (terminalMap X) (terminalMap Δ[0]) :=
  have : IsIso (terminalMap (Δ[0] : SSet.{u})) :=
    (stdSimplex.isTerminalObj₀.uniqueUpToIso stdSimplex.isTerminalObj₀).isIso_hom
  IsPullback.of_horiz_isIso ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩

section Product

variable {E K A : SSet.{u}} {q : E ⟶ K} {r : E ⟶ A}

/-- The opposite of a product is a product. -/
theorem isPullback_op (sq : IsPullback r q (terminalMap _) (terminalMap _)) :
    IsPullback (opFunctor.map r) (opFunctor.map q) (terminalMap _) (terminalMap _) :=
  have : opFunctor.{u}.IsEquivalence := inferInstanceAs opEquivalence.{u}.functor.IsEquivalence
  (sq.map opFunctor).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (IsTerminal.uniqueUpToIso (stdSimplex.isTerminalObj₀.isTerminalObj opFunctor _)
      stdSimplex.isTerminalObj₀) (by simp) (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

variable [A.Quasicategory]

/-- A product with an infinity-category is coCartesian fibred over the other factor. -/
theorem isCocartesianFibration_of_isPullback (sq : IsPullback r q (terminalMap _) (terminalMap _)) :
    IsCocartesianFibration q :=
  (isCocartesianFibration_iff q).2 ((isCoCartesianFibration_point (terminalMap A)).of_isPullback sq)

/-- A product with an infinity-category is Cartesian fibred over the other factor. -/
theorem isCartesianFibration_of_isPullback (sq : IsPullback r q (terminalMap _) (terminalMap _)) :
    SSet.IsCartesianFibration q :=
  have : A.op.Quasicategory := SSet.JoyalHorn.quasicategory_op
  have := ((isCoCartesianFibration_point (terminalMap A)).of_isPullback sq).1
  isCartesianFibration_of_op
    ((isCoCartesianFibration_point (terminalMap A.op)).of_isPullback (isPullback_op sq))

end Product

/-- A diagram over the point classifies its value, compatibly with the inclusion of the value. -/
theorem exists_isClassifyingEquivalence_point
    (D : SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}) ⟶ CatInfty.{u}) (t : Δ[0] _⦋0⦌) :
    ∃ g : catElements D ⟶ (CatInfty.obj (D.app _ ⟨t⟩)).obj,
      IsClassifyingEquivalence D (terminalMap _) g ∧
        AreNaturallyEquivalent (𝟙 _) (catElements.inclusion D t ≫ g) := by
  have := HomInitial.quasicategory_point.{u}
  have : (CatInfty.obj (D.app _ ⟨t⟩)).obj.Quasicategory := (CatInfty.obj (D.app _ ⟨t⟩)).property
  have := isIso_fibre_ι_point (catElements.proj D) t
  have hF := isEquivalence_fibreInclusion D t
  obtain ⟨h₁, h₂, -⟩ := id hF
  have hD := isCoCartesianFibration_catElementsProj D
  have := hD.1
  have : Quasicategory (catElements D) := quasicategory_of_innerFibration (catElements.proj D)
  have he : IsEquivalence (catElements.inclusion D t) :=
    hF.comp (isEquivalence_of_isIso (fibre (catElements.proj D) t).ι)
  obtain ⟨-, -, g, hg₁, hg₂⟩ := id he
  have hg : IsEquivalence g := ⟨inferInstance, inferInstance, _, hg₂.symm, hg₁.symm⟩
  exact ⟨g, ⟨isCoCartesianFibration_point _, hg.isEquivalenceOver hD
    (isCoCartesianFibration_point _) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩, hg₁⟩

/-- **A product with a pair is classified by the constant diagram**, and the inclusions of the value
are the inclusions of the copies of the pair. -/
theorem exists_isClassifyingEquivalence_const {E K : SSet.{u}} {P : Pair.{u}} {q : E ⟶ K}
    {r : E ⟶ P.carrier} (sq : IsPullback r q (terminalMap _) (terminalMap _)) :
    ∃ e : catElements (SSet.const (pairVertex P) ≫ PairInfty.forget :
        SSet.uliftFunctor.{u + 1, u}.obj K ⟶ _) ⟶ E,
      IsClassifyingEquivalence (SSet.const (pairVertex P) ≫ PairInfty.forget) q e ∧
        ∀ s : K _⦋0⦌, ∃ i : P.carrier ⟶ E, catElements.inclusion _ s ≫ e = i ∧
          i ≫ q = SSet.const s ∧ AreNaturallyEquivalent (𝟙 P.carrier) (i ≫ r) := by
  have := P.quasicategory
  let D : SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}) ⟶ CatInfty.{u} :=
    SSet.const (PairInfty.forget.app _ (pairVertex P))
  let t : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨g, hg, hgi⟩ := exists_isClassifyingEquivalence_point D t
  obtain ⟨e, he, heq⟩ := hg.2.exists_baseChange (isCoCartesianFibration_catElementsProj D) hg.1
    (isPullback_elementsPull CatObj.forget (terminalMap K) D) sq
  refine ⟨e, ⟨(isCoCartesianFibration_point (terminalMap P.carrier)).of_isPullback sq, heq⟩,
    fun s => ⟨_, rfl, ?_, ?_⟩⟩
  · exact (congrArg (catElements.inclusion
      (SSet.uliftFunctor.{u + 1, u}.map (terminalMap K) ≫ D) s ≫ ·) heq.1).trans
        (CatTransfer.catElements_inclusion_proj _ s)
  · let i : P.carrier ⟶ catElements (SSet.uliftFunctor.{u + 1, u}.map (terminalMap K) ≫ D) :=
      catElements.inclusion (SSet.uliftFunctor.{u + 1, u}.map (terminalMap K) ≫ D) s
    let j (t' : (Δ[0] : SSet.{u}) _⦋0⦌) : P.carrier ⟶ catElements D := catElements.inclusion D t'
    have hi : i ≫ e ≫ r = j t ≫ g :=
      (congrArg (i ≫ ·) he).trans (congrArg (· ≫ g)
        ((inclusion_comp_elementsPull D (terminalMap K) s).trans
          (congrArg j (point_obj_eq ((terminalMap K).app _ s) t))))
    exact hi.symm ▸ hgi

end ComplementaryLemmas
