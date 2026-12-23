/-
Khovanov's topological field theory, in the two parts of the library.
-/
import Canon.Bridge.Proofs.BarNatan.Relations
import Canon.Lemmas.BarNatan.KhovanovFunctor
import Canon.Other.Proofs.LinkHomology.BarNatan.KhovanovTQFT
import Canon.Other.Proofs.LinkHomology.BarNatan.ToDotted

/-!
# Khovanov's topological field theory in both forms

A state of a smoothing without ends, the set of its loops that carry `v₋`, is the labelling of its
circles by `x` on that set and `1` off it.  Through this bijection the matrix of a cobordism in
`BarNatan.khovanovFunctor` is its matrix in `Canon.BarNatan.khovanovTQFT`.

## Main definitions

* `BarNatan.stateLabelling`: states as labellings.

## Main results

* `BarNatan.cobordismCoeff_otherCob`;
* `BarNatan.khovanovFunctor_map_apply`;
* `BarNatan.stateDegree_eq_sum_degree`.
-/

noncomputable section

open CategoryTheory
open Canon.LinkHomology (KhovanovLabel)

namespace BarNatan

/-- The loops that carry `v₋` as the labelling of the circles. -/
def stateLabelling (O : Smoothing 0) : Finset O.Loop ≃ (O.Loop → KhovanovLabel) where
  toFun S l := if l ∈ S then .x else .one
  invFun f := Finset.univ.filter fun l => f l = .x
  left_inv S := by ext l; simp
  right_inv f := funext fun l => by cases h : f l <;> simp [h]

/-- The degree of a state is the sum of the degrees of its labels. -/
theorem stateDegree_eq_sum_degree (O : Smoothing 0) (S : Finset O.Loop) :
    O.stateDegree S = ∑ l, (stateLabelling O S l).degree := by
  have h : ∀ l, (stateLabelling O S l).degree = 1 - 2 * (if l ∈ S then (1 : ℤ) else 0) :=
    fun l => by
    by_cases hl : l ∈ S
    · rw [if_pos hl]
      exact congrArg KhovanovLabel.degree (if_pos hl)
    · rw [if_neg hl]
      exact congrArg KhovanovLabel.degree (if_neg hl)
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Smoothing.stateDegree]

variable {O O' : Smoothing 0}

/-- The weight of the circle of a port is that of the port's mark. -/
theorem sum_labelWeight_otherPiece (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop)
    (K : Finset (Port O O')) :
    ∑ a ∈ (C.otherPiece K).boundary,
        Canon.BarNatan.labelWeight (stateLabelling O S) (stateLabelling O' S') a =
      Cobordism.markCount S S' K := by
  show ∑ a ∈ K.image (portAtom O O'), _ = _
  rw [Finset.sum_image (portAtom O O').injective.injOn, ← Fintype.sum_extend_by_zero,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
    Cobordism.markCount, Finset.card_filter, Finset.card_filter]
  congr 1
  · refine Eq.trans ?_ (Fintype.sum_ite_mem _ _)
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ S <;> by_cases hK : (Sum.inr (Sum.inl l) : Port O O') ∈ K <;>
      simp [portAtom, Canon.BarNatan.labelWeight, stateLabelling, hl, hK]
  · refine Eq.trans ?_ (Fintype.sum_ite_mem _ _)
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ S' <;> by_cases hK : (Sum.inr (Sum.inr l) : Port O O') ∈ K <;>
      simp [portAtom, Canon.BarNatan.labelWeight, stateLabelling, hl, hK]

/-- The matrix entries of a cobordism are the same. -/
theorem cobordismCoeff_otherCob (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) :
    Canon.BarNatan.cobordismCoeff ℤ (otherCob C) (stateLabelling O S) (stateLabelling O' S') =
      Cobordism.khovanovEntry C S S' := by
  rw [Canon.BarNatan.cobordismCoeff, Canon.BarNatan.stateValue, otherCob_components,
    Multiset.map_add, Multiset.prod_add, Cobordism.khovanovEntry]
  congr 1
  · rw [Cobordism.otherOpen, Multiset.map_map, Finset.prod_eq_multiset_prod]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun K _ => ?_)
    rw [Function.comp_apply, Canon.BarNatan.componentValue, sum_labelWeight_otherPiece,
      Cobordism.markFactor, Cobordism.otherPiece, genus_surfacePiece]
    simp [surfacePiece]
  · rw [Cobordism.otherClosed, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun g _ => ?_)
    rw [Function.comp_apply, Canon.BarNatan.componentValue, Cobordism.markFactor,
      genus_surfacePiece]
    simp [surfacePiece]

/-- Khovanov's map of one cobordism is the map of that cobordism read among dotted ones. -/
theorem khovanovFunctor_map_homMk_apply (C : Cobordism O O') (v : Finset O.Loop → ℤ)
    (S' : Finset O'.Loop) :
    (khovanovFunctor.map (Cob3l.homMk C)).hom v S' =
      Canon.BarNatan.dottedHomMap ℤ (otherSmoothing O) (otherSmoothing O')
        (Canon.BarNatan.localToDotted _ _ (toUndotted.map (Cob3l.homMk C)).1)
        (fun x => v ((stateLabelling O).symm x)) (stateLabelling O' S') := by
  rw [khovanovFunctor_map_homMk, toUndotted_map_homMk]
  refine Eq.trans ?_ (congrFun (LinearMap.congr_fun
    (Canon.BarNatan.dottedHomMap_localClass ℤ (otherCob C)) _) _).symm
  rw [Canon.BarNatan.cobordismMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine Eq.trans ?_ ((stateLabelling O).sum_comp _)
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.of_apply, cobordismCoeff_otherCob, Equiv.symm_apply_apply, mul_comm]

/-- Khovanov's map of a combination of cobordisms is the map of the same combination read among
dotted cobordisms. -/
theorem khovanovFunctor_map_apply {X Y : Cob3l 0} (f : X ⟶ Y)
    (v : Finset (Cob3l.smoothing X).Loop → ℤ) (S' : Finset (Cob3l.smoothing Y).Loop) :
    (khovanovFunctor.map f).hom v S' =
      Canon.BarNatan.dottedHomMap ℤ (toUndotted.obj X).smoothing (toUndotted.obj Y).smoothing
        (Canon.BarNatan.localToDotted _ _ (toUndotted.map f).1)
        (fun x => v ((stateLabelling _).symm x)) (stateLabelling _ S') := by
  have : (Cob3l.quotient 0).Full :=
    inferInstanceAs (CategoryTheory.Quotient.functor (localRel 0)).Full
  obtain ⟨X, rfl⟩ : ∃ X', (Cob3l.quotient 0).obj X' = X := ⟨_, rfl⟩
  obtain ⟨Y, rfl⟩ : ∃ Y', (Cob3l.quotient 0).obj Y' = Y := ⟨_, rfl⟩
  obtain ⟨x, rfl⟩ := (Cob3l.quotient 0).map_surjective f
  let L : (X ⟶ Y) →+ ℤ := AddMonoidHom.mk'
    (fun z => (khovanovFunctor.map ((Cob3l.quotient 0).map z)).hom v S') fun z w => by
      rw [Functor.map_add, Functor.map_add]
      rfl
  let L' : (X ⟶ Y) →+ ℤ := AddMonoidHom.mk'
    (fun z => Canon.BarNatan.dottedHomMap ℤ _ _
      (Canon.BarNatan.localToDotted _ _ (toUndotted.map ((Cob3l.quotient 0).map z)).1)
      (fun x => v ((stateLabelling _).symm x)) (stateLabelling _ S')) fun z w => by
      rw [Functor.map_add, Functor.map_add,
        show ∀ a b : toUndotted.obj ((Cob3l.quotient 0).obj X) ⟶
          toUndotted.obj ((Cob3l.quotient 0).obj Y), (a + b).1 = a.1 + b.1 from fun _ _ => rfl,
        map_add, map_add]
      rfl
  have hone : ∀ C : Cobordism (Cob3.smoothing X) (Cob3.smoothing Y),
      L (Cob3.freeMk C) = L' (Cob3.freeMk C) := fun C => by
    exact khovanovFunctor_map_homMk_apply C v S'
  suffices L = L' from DFunLike.congr_fun this x
  refine Finsupp.addHom_ext fun C c => ?_
  show L (Finsupp.single C c) = L' (Finsupp.single C c)
  have e : (Finsupp.single C c : X ⟶ Y) = c • Cob3.freeMk (Cob3.cob C) :=
    (Finsupp.smul_single_one C c).symm
  exact (congrArg L e).trans ((map_zsmul L c _).trans ((congrArg (c • ·) (hone _)).trans
    ((map_zsmul L' c _).symm.trans (congrArg L' e.symm))))

end BarNatan
