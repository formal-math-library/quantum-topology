/-
The value of a symmetric monoidal map at a family of marked surfaces is the product of the values
at the members.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Picks
import Canon.Bridge.Proofs.FactorizationHomology.Products.PairValues
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFusion
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedProjections
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedReading

/-!
# Pairing in the reading of marked surfaces

The covering morphism that keeps one member of a family of marked surfaces is coCartesian, so a
symmetric monoidal map reads it as a morphism with universal coordinates.  Hence the value of the
reading at a family is the product of the values at its members.

* `isCoCartesianEdge_inertTo`, `isUniversalHom_inertTo`, `index_readHom_inertTo`: the readings of
  these morphisms.
* `markedPicks`: the functors to the members; `isEquivalence_markedPicks`: together they are an
  equivalence.
-/

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface

universe w

/-- Keeping one member is coCartesian among the covering morphisms. -/
theorem isCoCartesianEdge_inertTo (X : coveringClass.{w + 1}.Wide) (i : Fin X.fam.1) :
    IsCoCartesianEdge (Mkd2Op.{w + 1}).2
      ⟨edge (inertTo X i).1, Mkd2Op.edge_mem _ (inertTo X i).2⟩ := by
  refine isCoCartesianEdge_covering _ (isCoCartesianEdge_edge_of_forall_isDisjointUnion _
    fun j inc hinc => ?_)
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : inc = fun l => slot (inertTo X i).1 l.2 :=
    funext fun l => (slot_eq (inertTo X i).1 l.2 (hinc l)).symm
  refine isDisjointUnion_marked _ ⟨fun l l' hne => ?_, fun y => ?_⟩
  · exact absurd (Subtype.ext ((index_inertTo_eq_some.1 l.2).trans
      (index_inertTo_eq_some.1 l'.2).symm)) hne
  · refine ⟨⟨i, index_inertTo_eq_some.2 rfl⟩, y, ?_⟩
    exact (congrArg (fun g : X.fam.2 i ⟶ X.fam.2 i => MarkedPointSurface.forget.map g y)
      (slot_inertTo X i _)).trans (MarkedPointSurface.forget.map_id_apply _ _)

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}

/-- A member of a family, as a family of one member. -/
abbrev memberSingle (Y : {_X : coveringClass.{w + 1}.Wide // True}) (i : Fin Y.1.fam.1) :
    {_X : coveringClass.{w + 1}.Wide // True} :=
  ⟨coveredSingle.obj (memberSurface Y.1 i), trivial⟩

/-- Keeping one member is read with universal coordinates. -/
theorem isUniversalHom_inertTo (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
    (Y : {_X : coveringClass.{w + 1}.Wide // True}) (i : Fin Y.1.fam.1) :
    IsUniversalHom (readHom (markedData 𝔾) (Y := memberSingle Y i) (inertTo Y.1 i)) :=
  isUniversalHom_of_isSymMonFunctor hG (isCoCartesianEdge_inertTo Y.1 i) _
    ((congrArg (fun F : _ ⟶ PrOp.{w} k => F.app (op ⦋1⦌)
      (partEdge (P := coveringPart.{w}) (Y := memberSingle Y i) (inertTo Y.1 i)).edge)
        (CellMap.toHom_ofHom 𝔾)).symm.trans
      ((markedData 𝔾).toHom_app_edge
        (partEdge (P := coveringPart.{w}) (Y := memberSingle Y i) (inertTo Y.1 i))))

/-- The reading of keeping one member keeps that member. -/
theorem index_readHom_inertTo (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    (Y : {_X : coveringClass.{w + 1}.Wide // True}) (i : Fin Y.1.fam.1)
    (l : Fin (readObj (markedData 𝔾) Y).1) :
    PrOp.Fam.Hom.index (readHom (markedData 𝔾) (Y := memberSingle Y i) (inertTo Y.1 i)) l ≠
      none ↔ l = Fin.cast (card_markedData h Y).symm i := by
  have e := index_markedData h (Y := memberSingle Y i) (inertTo Y.1 i)
    (Fin.cast (card_markedData h Y) l)
  replace e : (PrOp.Fam.Hom.index (readHom (markedData 𝔾) (Y := memberSingle Y i)
      (inertTo Y.1 i)) l).map (Fin.cast (card_markedData h (memberSingle Y i))) =
      if Fin.cast (card_markedData h Y) l = i then some (0 : Fin 1) else none :=
    e.trans (congrFun (index_inertTo Y.1 i) (Fin.cast (card_markedData h Y) l))
  by_cases hl : Fin.cast (card_markedData h Y) l = i
  · refine ⟨fun _ => Fin.ext (congrArg Fin.val hl :), fun _ hn => ?_⟩
    have e' := (congrArg (Option.map _) hn).symm.trans (e.trans (if_pos hl))
    exact Option.some_ne_none _ e'.symm
  · exact ⟨fun hn => absurd (Option.map_eq_none_iff.1 (e.trans (if_neg hl))) hn,
      fun hn => (hl (Fin.ext (congrArg Fin.val hn :))).elim⟩

/-- The functors to the members of a family. -/
abbrev markedPicks (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k)
    (Y : {_X : coveringClass.{w + 1}.Wide // True}) :=
  (markedReading 𝔾).picks (X := Y) (Xs := memberSingle Y) fun i => inertTo Y.1 i

theorem exists_eq_single {A : PrOp.Fam.{w} k} (hA : A.1 = 1) :
    ∃ P : Pr.{w, w, w + 1} k, A = PrOp.Fam.single P := by
  obtain ⟨n, Q⟩ := A
  obtain rfl : n = 1 := hA
  exact ⟨Q 0, congrArg (Sigma.mk 1) (funext fun y => congrArg Q (Subsingleton.elim y 0))⟩

/-- **The value at a family is the product of the values at the members.** -/
theorem isEquivalence_markedPicks (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
    (Y : {_X : coveringClass.{w + 1}.Wide // True}) : (markedPicks 𝔾 Y).IsEquivalence := by
  let X₀ := readObj (markedData 𝔾) Y
  let σ : Fin Y.1.fam.1 ≃ Fin X₀.1 := finCongr (card_markedData h Y).symm
  have key : ∀ i, ∃ E : (X₀.2 (σ i)).carrier ⥤ (markedReading 𝔾).obj (memberSingle Y i),
      E.IsEquivalence ∧
        Hom.functor (readHom (markedData 𝔾) (Y := memberSingle Y i) (inertTo Y.1 i)) =
          Pi.eval (fun l => (X₀.2 l).carrier) (σ i) ⋙ E := fun i => by
    obtain ⟨P, hP⟩ := exists_eq_single (card_markedData h (memberSingle Y i))
    obtain ⟨E, hE, -, e⟩ := (isUniversalHom_inertTo hG Y i).exists_comp_oneEval hP (σ i)
      (index_readHom_inertTo h Y i)
    have : (oneIncl hP).IsEquivalence :=
      (CategoryTheory.Equivalence.mk (oneIncl hP) (oneEval hP)
        (eqToIso (oneIncl_comp_oneEval hP).symm)
        (eqToIso (oneEval_comp_oneIncl hP))).isEquivalence_functor
    refine ⟨E ⋙ oneIncl hP, @Functor.isEquivalence_trans _ _ _ _ _ _ E (oneIncl hP) hE this, ?_⟩
    exact (congrArg (_ ⋙ ·) (oneEval_comp_oneIncl hP).symm).trans (congrArg (· ⋙ oneIncl hP) e)
  choose E hE hEeq using key
  have hpi : (Functor.pi E).IsEquivalence :=
    (CategoryTheory.Equivalence.pi fun i => @Functor.asEquivalence _ _ _ _ (E i)
      (hE i)).isEquivalence_functor
  have hcomap : (Pi.comap (fun l => (X₀.2 l).carrier) σ).IsEquivalence :=
    (Pi.equivalenceOfEquiv (fun l => (X₀.2 l).carrier) σ).isEquivalence_inverse
  have e : markedPicks 𝔾 Y = Pi.comap (fun l => (X₀.2 l).carrier) σ ⋙ Functor.pi E :=
    Functor.pi_ext _ _ fun i => hEeq i
  rw [e]
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hcomap hpi

end FactorizationHomology.Bridge

end
