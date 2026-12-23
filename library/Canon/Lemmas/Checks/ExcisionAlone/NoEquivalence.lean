import Canon.InfinityCat.Adjunction
import Canon.Lemmas.Checks.ExcisionAlone.IsolatedPoints
import Canon.Lemmas.InfinityCat.FunTensorEquivalent
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.SumFamiliesPresentable
import Canon.Lemmas.StratifiedFactorization.ManifoldDiagram
import Canon.Lemmas.Topology.Conical.CategoryOfBasics
import Canon.Lemmas.Topology.Conical.SecondCountable

/-!
# Excision alone does not determine a functor by its values on disks

On second countable manifolds, two ⊗-excisive functors with the same restriction to disks can have
different values on a manifold with infinitely many components.  So restriction to disks is not an
equivalence from all ⊗-excisive functors to disk algebras: homology theories have to be continuous
on sequential unions.

## Main results

* `Checks.ExcisionAlone.exists_isExcisive`: the two functors.
* `Checks.ExcisionAlone.not_isAdjointEquivalence`: restriction is not an equivalence.
-/

open CategoryTheory Opposite Simplicial SSet Topology InfinityCat BManifold
open scoped Cardinal

noncomputable section

namespace Checks.ExcisionAlone

section Determined

variable {V : SSet.{1}}

/-- The `∞`-category of the ⊗-excisive functors, continuous or not. -/
def Excisive (B : CategoryOfBasics) (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q]
    (P : ∀ (X : Type) [TopologicalSpace X], Prop := @SecondCountableTopology) : SSet.QCat.{1} :=
  ⟨(InfinityCat.fullSubcomplex (FunTensor (mfldTensor.proj B P) q : SSet.{1})
      {F | IsExcisive B q ((homVertexEquiv (mfldTensor B P) V).symm F.1)} : SSet.{1}),
    inferInstance⟩

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q] {F F' : mfldTensor B P ⟶ V}

/-- A ⊗-excisive functor as an object. -/
def Excisive.of (hF : IsExcisive B q F) : (Excisive B q P).obj _⦋0⦌ :=
  ⟨⟨homVertexEquiv _ _ F, homVertexEquiv_mem_funTensor hF.1⟩,
    (vertex_mem_fullSubcomplex_iff _).2 (by
      change IsExcisive B q ((homVertexEquiv _ _).symm (homVertexEquiv _ _ F))
      rwa [Equiv.symm_apply_apply])⟩

/-- If restriction to disks is part of an adjoint equivalence, then two ⊗-excisive functors with the
same restriction have equivalent values. -/
theorem exists_isInvertibleEdge {int : AlgDisk B q P ⟶ Excisive B q P}
    {res : Excisive B q P ⟶ AlgDisk B q P} (adj : InfinityCat.Adjunction int res)
    (hres : ∃ R, IsRestriction q R ∧ res.hom = (InfinityCat.fullSubcomplex _ _).ι ≫ R.hom)
    (hadj : adj.IsAdjointEquivalence) (hF : IsExcisive B q F) (hF' : IsExcisive B q F')
    (h : (Disk B P).ι ≫ F = (Disk B P).ι ≫ F') (M : (mfldTensor B P) _⦋0⦌) :
    ∃ (v : V _⦋0⦌) (a : Edge v (F.app _ M)) (b : Edge v (F'.app _ M)),
      IsInvertibleEdge a ∧ IsInvertibleEdge b := by
  obtain ⟨R, hR, hr⟩ := hres
  have hres' {G : mfldTensor B P ⟶ V} (hG : IsExcisive B q G) :
      (res.hom.app _ (Excisive.of hG)).1 = homVertexEquiv _ V ((Disk B P).ι ≫ G) := by
    rw [hr]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) (Excisive.of hG).1) hR
  have e : res.hom.app _ (Excisive.of hF) = res.hom.app _ (Excisive.of hF') :=
    Subtype.ext ((hres' hF).trans ((congrArg _ h).trans (hres' hF').symm))
  let ev : (Excisive B q P).obj ⟶ V :=
    (InfinityCat.fullSubcomplex _ _).ι ≫ Subcomplex.ι _ ≫ evalVertex V M
  have key {G : mfldTensor B P ⟶ V} (hG : IsExcisive B q G) :
      ∃ a : Edge (ev.app _ (int.hom.app _ (res.hom.app _ (Excisive.of hG)))) (G.app _ M),
        IsInvertibleEdge a := by
    let ε := (componentEdge adj.counit adj.ι₀_counit adj.ι₁_counit (Excisive.of hG)).map ev
    have hε : IsInvertibleEdge ε := by
      refine IsInvertibleEdge.map (isInvertibleEdge_of_edge_eq ?_ (hadj.2 (Excisive.of hG))) _
      exact component_eq_app_σ adj.counit (Excisive.of hG)
    exact ⟨ε.ofEq rfl (evalVertex_homVertexEquiv G M), isInvertibleEdge_of_edge_eq (f := ε) rfl hε⟩
  obtain ⟨a, ha⟩ := key hF
  obtain ⟨b, hb⟩ := key hF'
  exact ⟨_, a, b.ofEq (by rw [e]) rfl, ha, isInvertibleEdge_of_edge_eq (f := b) rfl hb⟩

end Determined

/-- An isomorphism between the weights of the members for two properties carries a member with the
one to a member with the other. -/
theorem exists_of_isIso {X : SnglrFam} {p p' : SnglrInfty → Prop}
    (hp : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → p X → p Y)
    (hp' : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → p' X → p' Y)
    (g : (weights p hp).obj X ⟶ (weights p' hp').obj X) [IsIso g] {i : Fin X.card}
    (hi : p (X.mem i)) : ∃ j, p' (X.mem j) := by
  have h : (g.1 i).bind (inv g).1 = some i := congrFun (congrArg Subtype.val (IsIso.hom_inv_id g)) i
  obtain ⟨j, hj, -⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨j, by_contra fun hno => ?_⟩
  have h' := (le_push_weight (x := fun i => p (X.mem i)) (y := True) fun _ => ⟨i, hj, hi⟩).trans
    (g.2 j)
  change weight True ≤ weight (p' (X.mem j)) at h'
  rw [weight_of_true trivial, weight_of_false hno] at h'
  exact absurd h' (by decide)

/-- A disk has finitely many isolated points. -/
theorem not_manyIsolated_of_isDisk {B : CategoryOfBasics} {N : BManifold B} (hN : N ∈ IsDisk B)
    {X : SnglrInfty} (hX : N.space = X.space) : ¬ ManyIsolated X := by
  obtain ⟨ι, hι, U, f, hU, -, hcov⟩ := hN
  unfold ManyIsolated
  rw [← hX]
  exact Set.not_infinite.2 (finite_isolatedPoints_of_cover U f hU hcov)

/-- The discrete manifold of the natural numbers is an object, with infinitely many isolated
points. -/
theorem exists_manyIsolated :
    ∃ (M : (underlying (mfldTensor.proj EntranceSanity.allBasics) : SSet.{1}) _⦋0⦌) (i : _),
      ManyIsolated ((familyOf M.1).mem i) := by
  let σ : SSet.stdSimplex.obj ⦋0⦌ ⟶ snglrNerve :=
    SSet.yonedaEquiv.symm (snglrNerve.vertex Conical.naturals)
  let N : BManifold EntranceSanity.allBasics := ⟨σ, basicsOver.toBsc σ, Category.comp_id _⟩
  have hN : N.space = Conical.naturals :=
    congrArg snglrNerve.space (SSet.yonedaEquiv.apply_symm_apply _)
  obtain ⟨M, hM⟩ := exists_theMember_eq (forgetOn EntranceSanity.allBasics @SecondCountableTopology)
    (d := op ⦋0⦌) ⟨N, (vertex_mem_fullSubcomplex_iff _).2 (by
      change SecondCountableTopology N.space.carrier
      rw [hN]
      exact Conical.secondCountableTopology_naturals)⟩
  have hM' : ((theMember (forgetOn _ @SecondCountableTopology)).app _ M).1 = N :=
    congrArg Subtype.val hM
  have h : (memberSpace M).space = Conical.naturals :=
    (congrArg snglrNerve.space (forget_theMember M)).symm.trans
      ((congrArg BManifold.space hM').trans hN)
  refine ⟨M, onlyMember M, ?_⟩
  unfold ManyIsolated
  rw [h]
  exact infinite_isolatedPoints_naturals

/-- **Excision alone does not determine a functor by its values on disks**: two ⊗-excisive functors
on second countable manifolds with the same restriction to disks and inequivalent values. -/
theorem exists_isExcisive :
    ∃ F F' : mfldTensor EntranceSanity.allBasics ⟶ nerve (SumFam Weight),
      IsExcisive _ (SumFam.proj Weight) F ∧ IsExcisive _ (SumFam.proj Weight) F' ∧
        (Disk _ _).ι ≫ F = (Disk _ _).ι ≫ F' ∧
          ∃ M : (underlying (mfldTensor.proj EntranceSanity.allBasics) : SSet.{1}) _⦋0⦌,
            ∀ (v : _) (a : Edge v (F.app _ M.1)) (b : Edge v (F'.app _ M.1)),
              IsInvertibleEdge a → ¬ IsInvertibleEdge b := by
  let no : SnglrInfty → Prop := fun _ => False
  have hno : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → no X → no Y := fun _ h => h
  obtain ⟨M, i, hi⟩ := exists_manyIsolated
  refine ⟨theory ManyIsolated manyIsolated_of_hom _ _, theory no hno _ _,
    isExcisive_theory _ (isSymMonFunctor_theory _ _ _ _ exists_manyIsolated_of_isExhaustive)
      isSeenAtEnds_manyIsolated,
    isExcisive_theory _ (isSymMonFunctor_theory _ _ _ _ fun _ _ _ h => h.elim)
      fun _ _ _ _ _ _ h => h,
    ι_comp_theory_eq _ _ fun X ⟨N, hN, hX⟩ =>
      iff_of_false (not_manyIsolated_of_isDisk hN hX) fun h => h, M, fun v a b ha hb => ?_⟩
  have hM : M.1.base = SnglrFam.famVertex (familyOf M.1) := SnglrFam.eq_ofNerve_mk₀ _
  obtain ⟨v, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective (a.ofEq rfl (theory_app_vertex _ hM))
  obtain ⟨g, hg⟩ := nerve.edgeMk_surjective (b.ofEq rfl (theory_app_vertex _ hM))
  have := isIso_of_isInvertibleEdge_edgeMk f (hf ▸ isInvertibleEdge_of_edge_eq (f := a) rfl ha)
  have := isIso_of_isInvertibleEdge_edgeMk g (hg ▸ isInvertibleEdge_of_edge_eq (f := b) rfl hb)
  exact (exists_of_isIso manyIsolated_of_hom hno (inv f ≫ g) hi).elim fun _ h => h

/-- **Restriction to disks is not an equivalence from all ⊗-excisive functors to disk algebras**,
with values in a ⊗-presentable symmetric monoidal `∞`-category. -/
theorem not_isAdjointEquivalence :
    ∃ (B : CategoryOfBasics) (V : SSet.{1}) (q : V ⟶ NFin.{1}) (_ : IsSymmetricMonoidal q),
      SymmetricMonoidalInfinityCategory.IsTensorPresentable ℵ₁ ⟨V, q, inferInstance⟩ ∧
        ∀ (int : AlgDisk B q ⟶ Excisive B q)
          (res : Excisive B q ⟶ AlgDisk B q)
          (adj : InfinityCat.Adjunction int res),
          (∃ R, IsRestriction q R ∧ res.hom = (InfinityCat.fullSubcomplex _ _).ι ≫ R.hom) →
            ¬ adj.IsAdjointEquivalence := by
  refine ⟨EntranceSanity.allBasics, nerve (SumFam Weight), SumFam.proj Weight, inferInstance,
    SumFam.isTensorPresentable_of_finite WithBot.add_bot Cardinal.isRegular_aleph_one
      Cardinal.aleph0_lt_aleph_one, fun int res adj hres hadj => ?_⟩
  obtain ⟨F, F', hF, hF', h, M, hM⟩ := exists_isExcisive
  obtain ⟨v, a, b, ha, hb⟩ := exists_isInvertibleEdge adj hres hadj hF hF' h M.1
  exact hM v a b ha hb

end Checks.ExcisionAlone
