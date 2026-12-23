import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Exists
import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Opposite
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.RelativeNerveOpFibre
import Canon.Lemmas.InfinityCat.AdjunctionOp

/-!
# Every pair Cartesian fibration is classified

The opposite of a pair Cartesian fibration is a pair coCartesian fibration, so a functor to the
infinity-category of pairs classifies it, and this functor is the opposite of another one.

## Main results

* `ComplementaryLemmas.isPairCocartesianFibration_pairOpMap`
* `ComplementaryLemmas.exists_isClassifiedBy`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  Limits

namespace ComplementaryLemmas

variable {X B : Pair.{u}} {p : X ⟶ B}

/-- The opposite of a Cartesian fibration is a coCartesian one. -/
theorem isCoCartesianFibration_op {Y S : SSet.{u}} {q : Y ⟶ S} (hq : IsCartesianFibration q) :
    IsCoCartesianFibration (opFunctor.map q) := by
  have := hq.1
  refine ⟨SSet.JoyalHorn.innerFibration_op, fun x f hf => ?_⟩
  obtain ⟨e, h₀, h₁, h₂⟩ := hq.2 (opObjEquiv x) (opObjEquiv f)
    ((congrArg opObjEquiv (op_δ S 1 (opObjEquiv f))).symm.trans (congrArg opObjEquiv hf))
  exact ⟨opObjEquiv.symm e, (op_δ Y 1 e).trans (congrArg opObjEquiv.symm h₀),
    congrArg opObjEquiv.symm h₁, (isCartesianEdge_iff_isCoCartesianEdge_op e).1 h₂⟩

/-- A functor associated to an edge of the opposite of a Cartesian fibration is the opposite of a
Cartesian transport. -/
theorem exists_isCartesianFibreTransport {Y S : SSet.{u}} {q : Y ⟶ S} {η : S _⦋1⦌}
    {T : (fibre (opFunctor.map q) (opObjEquiv.symm (S.δ 0 η)) : SSet.{u}) ⟶
      (fibre (opFunctor.map q) (opObjEquiv.symm (S.δ 1 η)) : SSet.{u})}
    {h : (fibre (opFunctor.map q) (opObjEquiv.symm (S.δ 0 η)) : SSet.{u}) ⊗ Δ[1] ⟶ Y.op}
    (hh : h ≫ opFunctor.map q = snd _ _ ≫ SSet.yonedaEquiv.symm (opObjEquiv.symm η))
    (h₀ : ι₀ ≫ h = (fibre (opFunctor.map q) (opObjEquiv.symm (S.δ 0 η))).ι)
    (h₁ : ι₁ ≫ h = T ≫ (fibre (opFunctor.map q) (opObjEquiv.symm (S.δ 1 η))).ι)
    (hc : ∀ k, IsCoCartesianEdge (opFunctor.map q)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) :
    ∃ F : fiber q (S.δ 0 η) ⟶ fiber q (S.δ 1 η), IsCartesianFibreTransport q η F ∧
      opFunctor.map (F ≫ pullback.fst _ _) =
        opFunctor.map (ComparisonTheorems.EquivalentOver.fiberIso q (S.δ 0 η)).hom ≫
          (fibreOpIso q (S.δ 0 η)).hom ≫ T ≫
            (fibre (opFunctor.map q) (opObjEquiv.symm (S.δ 1 η))).ι := by
  let i := ComparisonTheorems.EquivalentOver.fiberIso q (S.δ 0 η)
  let i' := ComparisonTheorems.EquivalentOver.fiberIso q (S.δ 1 η)
  obtain ⟨H, hH⟩ := exists_opStdFamily_comp_eq (A := fiber q (S.δ 0 η)) (B := Y)
    ((opFunctor.map i.hom ≫ (fibreOpIso q (S.δ 0 η)).hom) ▷ Δ[1] ≫ h)
  have := SSet.opFunctor_isEquivalence.{u}
  obtain ⟨F, hF⟩ := opFunctor.{u}.map_surjective
    (opFunctor.map i.hom ≫ (fibreOpIso q (S.δ 0 η)).hom ≫ T ≫ (fibreOpIso q (S.δ 1 η)).inv ≫
      opFunctor.map i'.inv)
  have hF' : opFunctor.map (F ≫ pullback.fst _ _) = opFunctor.map i.hom ≫
      (fibreOpIso q (S.δ 0 η)).hom ≫ T ≫
        (fibre (opFunctor.map q) (opObjEquiv.symm (S.δ 1 η))).ι := by
    rw [Functor.map_comp, hF, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← Functor.map_comp, fiberIso_inv_fst]
    rfl
  refine ⟨F, ⟨H, opStdFamily_comp_injective ?_, opFunctor.map_injective ?_,
    opFunctor.map_injective ?_, fun k => ?_⟩, hF'⟩
  · rw [Functor.map_comp, reassoc_of% hH, hh, whiskerRight_snd_assoc]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    refine congrArg (fun g => S.map g η) (Quiver.Hom.unop_inj ?_)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
    rfl
  · rw [Functor.map_comp, ← ι₁_opCylinder, Category.assoc, ← opStdFamily_one, hH, hF',
      ι₁_comp_assoc, h₁, Category.assoc]
  · rw [Functor.map_comp, ← ι₀_opCylinder, Category.assoc, ← opStdFamily_one, hH,
      ι₀_comp_assoc, h₀, Category.assoc]
    rfl
  · rw [isCartesianEdge_iff_isCoCartesianEdge_op, ← component_opStdFamily H k, hH,
      lift_whiskerRight_assoc, const_comp]
    exact hc _

/-- In the opposite of a pair Cartesian fibration coCartesian transport preserves ingressive
edges. -/
theorem ingressive_transport_op (hp : p.IsPairCartesianFibration) {η : B.carrier _⦋1⦌}
    {A : SSet.{u}} {H : A ⊗ Δ[1] ⟶ X.carrier.op}
    (hH : IsCoCartesianTransformation (opFunctor.map p.hom) (opObjEquiv.symm η) H) (a : A _⦋1⦌)
    (ha : X.ingressive.mem (opObjEquiv ((ι₀ ≫ H).app _ a))) :
    X.ingressive.mem (opObjEquiv ((ι₁ ≫ H).app _ a)) := by
  have := X.quasicategory
  have := SSet.JoyalHorn.quasicategory_op (S := X.carrier)
  have hc := isCoCartesianFibration_op hp.2.1
  obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc (opEdge (Edge.mk' η))
  let P : PairStructure X.carrier.op := (pairOp X).ingressive
  refine ingressive_transport_of_isAssociatedFunctor hc P hT (fun b hb => ?_) hH a ha
  obtain ⟨h, ⟨hhp, hhc⟩, h₀, h₁⟩ := hT
  obtain ⟨F, hF, e⟩ := exists_isCartesianFibreTransport hhp h₀ h₁ hhc
  let i := ComparisonTheorems.EquivalentOver.fiberIso p.hom (B.carrier.δ 0 η)
  let j := fibreOpIso p.hom (B.carrier.δ 0 η)
  have key := hp.2.2 η F hF (opObjEquiv ((opFunctor.map i.inv).app _ (j.inv.app _ b))) ?_
  · have e' : opFunctor.map i.inv ≫ opFunctor.map (F ≫ pullback.fst _ _) =
        j.hom ≫ T ≫ (fibre (opFunctor.map p.hom) _).ι := by
      rw [e, ← Functor.map_comp_assoc, Iso.inv_hom_id, opFunctor.map_id, Category.id_comp]
    have e'' : (j.inv ≫ opFunctor.map i.inv) ≫ opFunctor.map (F ≫ pullback.fst _ _) =
        T ≫ (fibre (opFunctor.map p.hom) _).ι := by
      rw [Category.assoc, e', Iso.inv_hom_id_assoc]
    exact (congrArg (fun φ : _ ⟶ X.carrier.op => X.ingressive.mem (opObjEquiv (φ.app _ b))) e'').mp
      key
  · have e' : (j.inv ≫ opFunctor.map i.inv) ≫ opFunctor.map (pullback.fst _ _) =
        (fibre (opFunctor.map p.hom) _).ι := by
      rw [Category.assoc, ← Functor.map_comp, fiberIso_inv_fst]
      rfl
    exact (congrArg (fun φ : _ ⟶ X.carrier.op => X.ingressive.mem (opObjEquiv (φ.app _ b))) e').mpr
      hb

/-- **The opposite of a pair Cartesian fibration is a pair coCartesian fibration.**
See more: Barwick, On the algebraic K-theory of higher categories, Definition 3.8. -/
theorem isPairCocartesianFibration_pairOpMap (hp : p.IsPairCartesianFibration) :
    (pairOpMap p).IsPairCocartesianFibration := by
  have := B.quasicategory
  refine ⟨fun e he => (isEquivalenceEdge_op_iff e).2 (hp.1 _ he),
    (isCocartesianFibration_iff _).2 (isCoCartesianFibration_op hp.2.1),
    fun η F ⟨H, hHp, hH₀, hH₁, hHc⟩ e he => ?_⟩
  have key := ingressive_transport_op hp (η := opObjEquiv η) (H := H)
    ⟨hHp, fun k => (isCocartesianEdge_iff _ _).1 (hHc k)⟩ e
  exact (congrArg (fun φ : _ ⟶ X.carrier.op => X.ingressive.mem (opObjEquiv (φ.app _ e))) hH₁).mp
    (key ((congrArg (fun φ : _ ⟶ X.carrier.op => X.ingressive.mem (opObjEquiv (φ.app _ e)))
      hH₀).mpr he))

/-- **Every pair Cartesian fibration is classified** by a functor to the infinity-category of pairs.
See more: Barwick, On the algebraic K-theory of higher categories, Proposition 3.9. -/
theorem exists_isClassifiedBy (hp : p.IsPairCartesianFibration) : ∃ F, p.IsClassifiedBy F := by
  obtain ⟨G, hG⟩ := exists_isCoclassifiedBy (isPairCocartesianFibration_pairOpMap hp)
  obtain ⟨F, hF⟩ := exists_isOppositeDiagram_left G
  exact ⟨F, hp, G, hF, hG⟩

end ComplementaryLemmas
