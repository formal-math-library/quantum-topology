import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Cartesian
import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Unique
import Canon.Lemmas.InfinityCat.CatTransfer.ClassifiedHomotopy
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.FreeLinear.TrivialFibrationEquivalence

/-!
# Classified fibrations of pairs are unique

Equivalent diagrams of pairs classify the same pair fibrations, the opposites of a diagram are
equivalent, and a diagram determines the fibration that it classifies.

## Main results

* `ComplementaryLemmas.isCoclassifiedBy_of_areNaturallyEquivalent`
* `ComplementaryLemmas.areNaturallyEquivalent_of_isOppositeDiagram`
* `ComplementaryLemmas.exists_isEquivalenceOver_of_isCoclassifiedBy`
* `ComplementaryLemmas.exists_isEquivalence_of_isClassifiedBy`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat Limits

namespace ComplementaryLemmas

/-- The infinity-category of pairs is an infinity-category. -/
instance quasicategory_pairInfty : PairInfty.{u}.Quasicategory :=
  have : ∀ P Q : pairCategory.{u}.Obj, KanComplex (sHom P Q) := fun P Q => kanComplex_pairHom P Q
  inferInstanceAs (SimplicialNerve pairCategory.{u}.Obj).Quasicategory

/-- The functor that an edge of the infinity-category of pairs is preserves ingressive edges. -/
theorem ingressive_functor {v w : PairInfty.{u} _⦋0⦌} (e : Edge v w)
    {a : (PairInfty.obj v).carrier _⦋1⦌} (ha : (PairInfty.obj v).ingressive.mem a) :
    (PairInfty.obj w).ingressive.mem
      ((CatInfty.functor (e.map PairInfty.forget)).hom.app _ a) := by
  obtain ⟨s, rfl, rfl⟩ := e
  have h := ((EnrichedFunctor.map (C := SimplicialThickening (ULift.{u} (Fin 2)))
    (D := pairCategory.{u}.Obj) s ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (homEquiv' _ _
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))).2
        (𝟙 _) a ha
  exact h

/-- The functor that an equivalence of pairs is matches the ingressive edges. -/
theorem ingressive_functor_iff {v w : PairInfty.{u} _⦋0⦌} {e : Edge v w}
    (he : InfinityCat.IsInvertibleEdge e) (a : (PairInfty.obj v).carrier _⦋1⦌) :
    (PairInfty.obj v).ingressive.mem a ↔ (PairInfty.obj w).ingressive.mem
      ((CatInfty.functor (e.map PairInfty.forget)).hom.app _ a) := by
  refine ⟨ingressive_functor e, fun h => ?_⟩
  obtain ⟨g, l, ⟨s⟩, -⟩ := he
  have := (PairInfty.obj v).quasicategory
  have hs := CatTransfer.areNaturallyEquivalent_functor_compStruct (s.map PairInfty.forget)
  rw [Edge.map_id, CatTransfer.functor_edgeId] at hs
  exact (ingressive_app_iff (PairInfty.obj v).ingressive hs a).2 (ingressive_functor g h)

section Coclassified

variable {X X' B : Pair.{u}} {p : X ⟶ B} {p' : X' ⟶ B}
  {F F' : SSet.uliftFunctor.{u + 1, u}.obj B.carrier ⟶ PairInfty.{u}}

/-- **Equivalent diagrams of pairs classify the same pair coCartesian fibrations.** -/
theorem isCoclassifiedBy_of_areNaturallyEquivalent (h : AreNaturallyEquivalent F F')
    (hp : p.IsCoclassifiedBy F') : p.IsCoclassifiedBy F := by
  have := B.quasicategory
  have := X.quasicategory
  obtain ⟨H, rfl, rfl, hH⟩ := h
  obtain ⟨hp, f', hf', hi⟩ := hp
  obtain ⟨f, hf, hc⟩ := hf'.exists_of_transformation (H ≫ PairInfty.forget)
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm fun k =>
      isInvertibleEdge_of_edge_eq (f := (Edge.mk' (SSet.yonedaEquiv
        (lift (const k) (𝟙 Δ[1]) ≫ H))).map PairInfty.forget) rfl ((hH k).map PairInfty.forget)
  refine ⟨hp, f, hf, fun s a => ?_⟩
  let e : Edge ((ι₀ ≫ H).app _ ⟨s⟩) ((ι₁ ≫ H).app _ ⟨s⟩) := Edge.mk (SSet.yonedaEquiv (lift
    (SSet.const (⟨s⟩ : (SSet.uliftFunctor.{u + 1, u}.obj B.carrier) _⦋0⦌)) (𝟙 Δ[1]) ≫ H))
      (δ_one_component _ _) (δ_zero_component _ _)
  have he : InfinityCat.IsInvertibleEdge e := 
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH ⟨s⟩)
  exact (ingressive_functor_iff he a).trans ((hi s _).trans (ingressive_app_iff X.ingressive
    (hc s (e.map PairInfty.forget) rfl).areNaturallyEquivalent a).symm)

/-- **The diagram of pairs that classifies a pair coCartesian fibration determines it**: two
fibrations classified by equivalent diagrams are equivalent over the base, by an equivalence that
matches the ingressive edges. -/
theorem exists_isEquivalenceOver_of_isCoclassifiedBy (h : AreNaturallyEquivalent F F')
    (hp : p.IsCoclassifiedBy F) (hp' : p'.IsCoclassifiedBy F') :
    ∃ g : X.carrier ⟶ X'.carrier, IsEquivalenceOver p.hom p'.hom g ∧
      ∀ a, X.ingressive.mem a ↔ X'.ingressive.mem (g.app _ a) := by
  have := B.quasicategory
  have hB {Y : Pair.{u}} (q : Y ⟶ B) (hq : q.IsPairCocartesianFibration) (a : Y.carrier _⦋1⦌)
      (ha : Y.ingressive.mem a) : B.carrier.IsInvertibleEdge (q.hom.app _ a) :=
    (isInvertibleEdge_iff_isIso_homMk (Edge.mk' _)).2 (hq.1 _ (q.map_ingressive a ha))
  obtain ⟨hq', f', hf', hi'⟩ := isCoclassifiedBy_of_areNaturallyEquivalent h hp'
  obtain ⟨hq, f, hf, hi⟩ := hp
  exact exists_isEquivalenceOver_of_diagram hf hf' X.ingressive X'.ingressive (hB p hq) (hB p' hq')
    fun s b => (hi s b).symm.trans (hi' s b)

end Coclassified

/-- **The opposites of equal diagrams of pairs are equivalent.** -/
theorem areNaturallyEquivalent_of_isOppositeDiagram {K : SSet.{u + 1}} {F G G' : K ⟶ PairInfty.{u}}
    (h : IsOppositeDiagram F G) (h' : IsOppositeDiagram F G') : AreNaturallyEquivalent G G' := by
  obtain ⟨H, hH, rfl⟩ := h
  obtain ⟨H', hH', rfl⟩ := h'
  have : (SimplicialNerve pairCategory.{u}.Obj).Quasicategory := quasicategory_pairInfty
  exact (areNaturallyEquivalentOver_of_rlp rlp_target
    (hH.trans hH'.symm)).areNaturallyEquivalent.comp_right _

/-- A functor is an equivalence if its opposite is. -/
theorem isEquivalence_of_op {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y}
    (hf : IsEquivalence (opFunctor.map f)) : IsEquivalence f := by
  have : Quasicategory ((opFunctor ⋙ opFunctor).obj X) := hf.op.1
  have : Quasicategory ((opFunctor ⋙ opFunctor).obj Y) := hf.op.2.1
  have e : (opFunctor ⋙ opFunctor).map f ≫ _ = _ := opFunctorCompOpFunctorIso.hom.naturality f
  exact (isEquivalence_of_isIso (opFunctorCompOpFunctorIso.hom.app X)).of_comp_left
    (e ▸ hf.op.comp (isEquivalence_of_isIso (opFunctorCompOpFunctorIso.hom.app Y)))

/-- An equivalence of opposites over the opposite of a base comes from one over the base. -/
theorem exists_isEquivalence_of_op {X X' B : SSet.{u}} [X.Quasicategory] [X'.Quasicategory]
    {p : X ⟶ B} {p' : X' ⟶ B} {g : X.op ⟶ X'.op} (hg : g ≫ opFunctor.map p' = opFunctor.map p)
    (he : IsEquivalence g) : ∃ f : X ⟶ X', f ≫ p' = p ∧ IsEquivalence f ∧ opFunctor.map f = g := by
  have := SSet.opFunctor_isEquivalence.{u}
  obtain ⟨f, rfl⟩ := opFunctor.{u}.map_surjective g
  rw [← Functor.map_comp] at hg
  exact ⟨f, opFunctor.map_injective hg, isEquivalence_of_op he, rfl⟩

/-- **The diagram of pairs that classifies a pair Cartesian fibration determines it.** -/
theorem exists_isEquivalence_of_isClassifiedBy {X X' B : Pair.{u}} {p : X ⟶ B} {p' : X' ⟶ B}
    {F : SSet.uliftFunctor.{u + 1, u}.obj B.carrier.op ⟶ PairInfty.{u}} (hp : p.IsClassifiedBy F)
    (hp' : p'.IsClassifiedBy F) :
    ∃ g : X.carrier ⟶ X'.carrier, g ≫ p'.hom = p.hom ∧ IsEquivalence g ∧
      ∀ a, X.ingressive.mem a ↔ X'.ingressive.mem (g.app _ a) := by
  obtain ⟨-, G, hFG, hG⟩ := hp
  obtain ⟨-, G', hFG', hG'⟩ := hp'
  obtain ⟨g, hg, hi⟩ := exists_isEquivalenceOver_of_isCoclassifiedBy
    (areNaturallyEquivalent_of_isOppositeDiagram hFG hFG') hG hG'
  have := (pairOp X).quasicategory
  have := (pairOp X').quasicategory
  have := X.quasicategory
  have := X'.quasicategory
  obtain ⟨f, hf, he, rfl⟩ := exists_isEquivalence_of_op hg.1 hg.isEquivalence
  exact ⟨f, hf, he, fun a => hi (opObjEquiv.symm a)⟩

end ComplementaryLemmas
