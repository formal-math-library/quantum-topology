import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Witnesses.Unique

/-!
# The values of the diagram of a pair fibration

The values of the diagram that classifies a pair fibration are its fibres, with their ingressive
edges.

## Main results

* `ComplementaryLemmas.exists_value_of_isCoclassifiedBy`
* `ComplementaryLemmas.exists_value_of_isClassifiedBy`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat Limits

namespace ComplementaryLemmas

variable {X B : Pair.{u}} {p : X ⟶ B}

/-- **The values of the diagram that classifies a pair coCartesian fibration are the fibres.** -/
theorem exists_value_of_isCoclassifiedBy
    {F : SSet.uliftFunctor.{u + 1, u}.obj B.carrier ⟶ PairInfty.{u}} (hp : p.IsCoclassifiedBy F)
    (s : B.carrier _⦋0⦌) :
    ∃ g : (PairInfty.obj (F.app _ ⟨s⟩)).carrier ⟶ fiber p.hom s, IsEquivalence g ∧
      ∀ a, (PairInfty.obj (F.app _ ⟨s⟩)).ingressive.mem a ↔
        (Pair.fibreIngressive p s).mem (g.app _ a) := by
  obtain ⟨hp, e, he, hi⟩ := hp
  have := he.1.1
  have := (isCoCartesianFibration_catElementsProj (F ≫ PairInfty.forget)).1
  let i := ComparisonTheorems.EquivalentOver.fiberIso p.hom s
  have h := (isEquivalence_fibreInclusion (F ≫ PairInfty.forget) s).comp
    (he.2.isEquivalence_fibreMap s)
  have : Quasicategory (fibre p.hom s : SSet.{u}) := h.2.1
  have : Quasicategory (fiber p.hom s) := quasicategory_of_iso i.symm
  exact ⟨_, h.comp (isEquivalence_of_isIso i.inv), fun a => (hi s a).trans (Iff.of_eq
    (congrArg (fun φ : (fibre p.hom s : SSet.{u}) ⟶ X.carrier => X.ingressive.mem (φ.app _
      ((elements.fibreInclusion _ _ s ≫ InfinityCat.fibreMap e he.2.1 s).app _ a)))
        (fiberIso_inv_fst p.hom s).symm))⟩

/-- The values of an opposite diagram are the opposite pairs. -/
theorem obj_of_isOppositeDiagram {K : SSet.{u + 1}} {F G : K ⟶ PairInfty.{u}}
    (h : IsOppositeDiagram F G) (k : K _⦋0⦌) :
    PairInfty.obj (G.app _ k) = pairOp (PairInfty.obj (F.app _ k)) := by
  obtain ⟨H, rfl, rfl⟩ := h
  rfl

/-- The fibre of the opposite of a map is the opposite of the fibre. -/
theorem exists_fiber_op_iso {Y S : SSet.{u}} (q : Y ⟶ S) (s : S _⦋0⦌) :
    ∃ c : fiber (opFunctor.map q) (opObjEquiv.symm s) ≅ (fiber q s).op,
      c.hom ≫ opFunctor.map (pullback.fst _ _) = pullback.fst _ _ := by
  let i := ComparisonTheorems.EquivalentOver.fiberIso (opFunctor.map q) (opObjEquiv.symm s)
  refine ⟨i ≪≫ (fibreOpIso q s).symm ≪≫
    opFunctor.mapIso (ComparisonTheorems.EquivalentOver.fiberIso q s).symm, ?_⟩
  have h : (fibreOpIso q s).inv ≫ opFunctor.map (fibre q s).ι =
      (fibre (opFunctor.map q) (opObjEquiv.symm s)).ι := rfl
  have h' : i.hom ≫ (fibre (opFunctor.map q) (opObjEquiv.symm s)).ι = pullback.fst _ _ := by
    rw [← fiberIso_inv_fst, i.hom_inv_id_assoc]
  change (i.hom ≫ (fibreOpIso q s).inv ≫ opFunctor.map
    (ComparisonTheorems.EquivalentOver.fiberIso q s).inv) ≫ _ = _
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, fiberIso_inv_fst, h, h']

/-- **The values of the diagram that classifies a pair Cartesian fibration are the fibres.** -/
theorem exists_value_of_isClassifiedBy
    {F : SSet.uliftFunctor.{u + 1, u}.obj B.carrier.op ⟶ PairInfty.{u}} (hp : p.IsClassifiedBy F)
    (s : B.carrier _⦋0⦌) :
    ∃ g : (PairInfty.obj (F.app _ ⟨opObjEquiv.symm s⟩)).carrier ⟶ fiber p.hom s, IsEquivalence g ∧
      ∀ a, (PairInfty.obj (F.app _ ⟨opObjEquiv.symm s⟩)).ingressive.mem a ↔
        (Pair.fibreIngressive p s).mem (g.app _ a) := by
  obtain ⟨hp, G, ⟨H, rfl, rfl⟩, hG⟩ := hp
  obtain ⟨g, hg, hi⟩ := exists_value_of_isCoclassifiedBy hG (opObjEquiv.symm s)
  obtain ⟨c, hc⟩ := exists_fiber_op_iso p.hom s
  let P := PairInfty.obj ((H ≫ CoherentNerve.mapOfEnriched (TwistedMaps.target _)).app _
    ⟨opObjEquiv.symm s⟩)
  have := P.quasicategory
  have := hp.2.1.1
  have := quasicategory_fibre p.hom s
  have : Quasicategory (fiber p.hom s) :=
    quasicategory_of_iso (ComparisonTheorems.EquivalentOver.fiberIso p.hom s).symm
  have h₁ : (fiber (opFunctor.map p.hom) (opObjEquiv.symm s)).Quasicategory := hg.2.1
  have h₂ : Quasicategory (fiber p.hom s).op := quasicategory_of_iso c
  have := SSet.opFunctor_isEquivalence.{u}
  obtain ⟨f, hf⟩ := opFunctor.{u}.map_surjective (X := P.carrier) (g ≫ c.hom)
  refine ⟨f, isEquivalence_of_op
    (hf ▸ hg.comp (isEquivalence_of_isIso c.hom)), fun a => (hi (opObjEquiv.symm a)).trans ?_⟩
  have h : opFunctor.map (f ≫ pullback.fst _ _) = g ≫ pullback.fst _ _ := by
    rw [Functor.map_comp, hf]
    exact (Category.assoc _ _ _).trans (congrArg (g ≫ ·) hc)
  exact Iff.of_eq (congrArg (fun φ : P.carrier.op ⟶ X.carrier.op =>
    X.ingressive.mem (opObjEquiv (φ.app _ (opObjEquiv.symm a)))) h.symm)

end ComplementaryLemmas
