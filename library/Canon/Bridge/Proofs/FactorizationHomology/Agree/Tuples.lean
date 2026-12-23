import Canon.Bridge.Proofs.FactorizationHomology.Agree.Square
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ConeSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SegalColimits

/-!
# Paths at tuples of open subsets

Between sections which invert inert maps, two paths with a common start, the second one by
equivalences, the first one by equivalences at single open subsets, are by equivalences at every
tuple of open subsets.

## Main results

* `Canon.DiscsAndOpens.isEquivalenceEdge_tuple_of_commonSource`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst)

universe u

namespace Canon.DiscsAndOpens

open NerveSection

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E}

/-- A tuple of open subsets as a vertex. -/
noncomputable abbrev tupleVertex (U : OpenTuple M.carrier) : (nerve M) _⦋0⦌ :=
  (ofOpens M).ofNerve.app (op ⦋0⦌) (ComposableArrows.mk₀ U)

/-- The projection of a tuple to one of its members. -/
noncomputable def toMember (U : OpenTuple M.carrier) (i : Fin U.index.card) :
    U ⟶ OpenTuple.one (U.member i) :=
  ⟨SegalGamma.proj _ i, fun a b h ↦ by
      by_cases e : a = i
      · exact e ▸ le_rfl
      · exact absurd ((if_neg e).symm.trans h) (Option.some_ne_none b).symm,
    fun a a' b hne h h' ↦ by
      by_cases e : a = i
      · exact absurd ((if_neg fun e' ↦ hne (e.trans e'.symm)).symm.trans h')
          (Option.some_ne_none b).symm
      · exact absurd ((if_neg e).symm.trans h) (Option.some_ne_none b).symm⟩

theorem toMember_inert (U : OpenTuple M.carrier) (i : Fin U.index.card) :
    SegalGamma.IsInert (toMember U i).1 := fun j ↦
  ⟨i, (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) 0 j)), fun a ha ↦ by
    by_contra e
    exact Option.some_ne_none _ ((ha.symm.trans (if_neg e) :))⟩

theorem member_toMember (U : OpenTuple M.carrier) (i a : Fin U.index.card) (j : Fin 1)
    (h : (toMember U i).1.toFun a = some j) :
    U.member a = (OpenTuple.one (U.member i)).member j := by
  by_cases e : a = i
  · exact congrArg U.member e
  · exact absurd ((if_neg e).symm.trans h) (Option.some_ne_none j).symm

/-- The projection of a tuple to one of its members as an edge. -/
noncomputable abbrev memberEdge (U : OpenTuple M.carrier) (i : Fin U.index.card) :
    (nerve M) _⦋1⦌ :=
  (ofOpens M).ofNerve.app (op ⦋1⦌) (ComposableArrows.mk₁ (toMember U i))

theorem δ_memberEdge (U : OpenTuple M.carrier) (i : Fin U.index.card) :
    (nerve M).δ 0 (memberEdge U i) = openVertex M (U.member i) ∧
      (nerve M).δ 1 (memberEdge U i) = tupleVertex U :=
  ⟨(NatTrans.naturality_apply (ofOpens M).ofNerve (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans
      (congrArg ((ofOpens M).ofNerve.app _) (ComposableArrows.ext₀ rfl)),
    (NatTrans.naturality_apply (ofOpens M).ofNerve (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans
      (congrArg ((ofOpens M).ofNerve.app _) (ComposableArrows.ext₀ rfl))⟩

theorem chain_hom_memberEdge (U : OpenTuple M.carrier) (i : Fin U.index.card) :
    (chain (toGamma M).toNerve (memberEdge U i)).hom = SegalGamma.proj U.index.card i :=
  rfl

variable {S : SymmetricMonoidalQuasicategory.{u}}

/-- With a common start the paths are by equivalences at a tuple if they are at its members. -/
theorem isEquivalenceEdge_tuple_of_commonSource
    {Es Et : NerveSection (fst (nerve M) (Δ[1] : SSet.{0}) ≫ (toGamma M).toNerve) S.diagram}
    {H T : NerveSection (toGamma M).toNerve S.diagram}
    (hstart : ∀ e : (nerve M) _⦋1⦌, Es.app (m := op ⦋1⦌) (e, SSet.stdSimplex.const 1 0 _) =
      Et.app (m := op ⦋1⦌) (e, SSet.stdSimplex.const 1 0 _))
    (hs : ∀ e : (nerve M) _⦋1⦌,
      Es.app (m := op ⦋1⦌) (e, SSet.stdSimplex.const 1 1 _) = H.app e)
    (ht : ∀ e : (nerve M) _⦋1⦌,
      Et.app (m := op ⦋1⦌) (e, SSet.stdSimplex.const 1 1 _) = T.app e)
    (hH : ∀ e : ComposableArrows (OpenTuple M.carrier) 1, SegalGamma.IsInert e.hom.1 →
      (∀ i j, e.hom.1.toFun i = some j → e.left.member i = e.right.member j) →
        SSet.IsEquivalenceEdge_o
          (SSet.Edge.mk' (H.app (m := op ⦋1⦌) ((ofOpens M).ofNerve.app _ e))))
    (hT : ∀ e : ComposableArrows (OpenTuple M.carrier) 1, SegalGamma.IsInert e.hom.1 →
      (∀ i j, e.hom.1.toFun i = some j → e.left.member i = e.right.member j) →
        SSet.IsEquivalenceEdge_o
          (SSet.Edge.mk' (T.app (m := op ⦋1⦌) ((ofOpens M).ofNerve.app _ e))))
    (hEt : ∀ x : (nerve M) _⦋0⦌, InvertsPair Et ((nerve M).σ 0 x) wholeInterval)
    (U : OpenTuple M.carrier)
    (hU : ∀ i, InvertsPair Es ((nerve M).σ 0 (openVertex M (U.member i))) wholeInterval) :
    InvertsPair Es ((nerve M).σ 0 (tupleVertex U)) wholeInterval := by
  let v := Es.app (m := op ⦋1⦌) ((nerve M).σ 0 (tupleVertex U), wholeInterval)
  refine (SymmetricMonoidalQuasicategory.isEquivalenceEdge_iff_proj S (m := U.index.card)
    (SSet.Edge.mk' v)).2 fun i ↦ ?_
  let e := memberEdge U i
  have h₁ : SegalGamma.IsInert (ComposableArrows.mk₁ (toMember U i)).hom.1 := toMember_inert U i
  have hEe : InvertsPair Es e (SSet.stdSimplex.const 1 1 _) :=
    (congrArg (fun a ↦ SSet.IsEquivalenceEdge_o (SSet.Edge.mk' a)) (hs e)).mpr
      (hH _ h₁ (member_toMember U i))
  have hTe : InvertsPair Et e (SSet.stdSimplex.const 1 1 _) :=
    (congrArg (fun a ↦ SSet.IsEquivalenceEdge_o (SSet.Edge.mk' a)) (ht e)).mpr
      (hT _ h₁ (member_toMember U i))
  have key : ∀ y (hy : (nerve M).δ 1 e = y) (ha : _ = (chain (toGamma M).toNerve e).obj 0),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.diagram.map
        (eqToHom ha ≫ (chain (toGamma M).toNerve e).hom)).app _
          (Es.app (m := op ⦋1⦌) ((nerve M).σ 0 y, wholeInterval)))) := by
    rintro _ rfl ha
    exact isEquivalenceEdge_side_of_commonSource S.isQuasicategory e (hstart e) hEt hTe hEe
      (InvertsPair.congr (congrArg ((nerve M).σ 0) (δ_memberEdge U i).1).symm rfl (hU i)) ha
  have h := key _ (δ_memberEdge U i).2 rfl
  refine SSet.isEquivalenceEdge_of_edge_eq ?_ h
  exact congrArg (fun f ↦ (S.diagram.map f).app _ v)
    ((Category.id_comp _).trans (chain_hom_memberEdge U i))

end Canon.DiscsAndOpens
