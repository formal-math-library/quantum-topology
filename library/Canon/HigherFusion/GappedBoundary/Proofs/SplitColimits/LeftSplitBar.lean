/-
The split shape with the first letter kept.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.BarDiagram
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.LevelGlue
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.SplitIndex

/-!
# The bar resolution of a left module against the free right module

Read backwards, the split index category is that of the words with their first letter kept, and
the bar index category is its own mirror. So the bar resolution of a left module and the free
right module is a restriction of the diagram that the left module gives on the split shape.

## Main definitions

* `HigherFusion.BarIndex.reverse`: the mirror of the bar index category.
* `HigherFusion.SplitColimits.leftSplitIncl`: the split shape among the words of a left module.
* `HigherFusion.SplitColimits.SplitIndex.fromReverse`: the map from the shape of bar cocones.

## Main results

* `HigherFusion.SplitColimits.barIncl_moduleToLeftModule`
* `HigherFusion.SplitColimits.isColimitCocone_of_reverse`
-/

noncomputable section

open CategoryTheory Simplicial Opposite Limits HigherCat

namespace HigherFusion

namespace BarIndex

/-- The mirror of the bar index category: the letters are read backwards. -/
def reverse : BarIndex ⥤ BarIndex where
  obj j := j
  map f :=
    ⟨⟨fun x => (f.toOrderHom x.rev).rev,
        fun x y h => Fin.rev_le_rev.2 (f.toOrderHom.monotone (Fin.rev_le_rev.2 h))⟩, by
      change (f.toOrderHom (Fin.rev 0)).rev = _
      rw [Fin.rev_zero, f.map_last, Fin.rev_last], by
      change (f.toOrderHom (Fin.rev (Fin.last _))).rev = _
      rw [Fin.rev_last, f.map_first, Fin.rev_zero]⟩
  map_id j := BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun x => Fin.rev_rev x))
  map_comp f g := BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun x =>
    congrArg (fun t => (g.toOrderHom t).rev) (Fin.rev_rev (f.toOrderHom x.rev)).symm))

/-- The mirror is an involution. -/
theorem reverse_comp_reverse : reverse ⋙ reverse = 𝟭 BarIndex :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (BarIndex.Hom.ext (OrderHom.ext _ _
    (funext fun x => (Fin.rev_rev _).trans (congrArg f.toOrderHom (Fin.rev_rev x)))))

/-- The mirror as an equivalence. -/
def reverseEquivalence : BarIndex ≌ BarIndex :=
  CategoryTheory.Equivalence.mk reverse reverse (eqToIso reverse_comp_reverse.symm)
    (eqToIso reverse_comp_reverse)

end BarIndex

namespace SplitColimits

namespace SplitIndex

/-- The map from the shape of bar cocones, read backwards. -/
def fromReverse : WithTerminal BarIndex ⥤ SplitIndex :=
  WithTerminal.lift (BarIndex.reverse ⋙ forgetFirst) (fun _ => isTerminalPoint.from _)
    fun _ _ _ => isTerminalPoint.hom_ext _ _

/-- The cell of the walking left module given by a chain of the split index category, read
backwards: one segment, from `0` to `1`. -/
def toLeftModulesCell {b : ℕ} (σ : ComposableArrows SplitIndex b) : MonadModulesCell 1 b where
  obj i := if i = 0 then 0 else 1
  obj_monotone i j h := by fin_cases i <;> fin_cases j <;> simp_all
  len r i j _ := if i < j then (σ.obj r).n + 1 else 0
  map r s h i j _ :=
    if hij : i < j then
      ⟨fun x => Fin.cast (if_pos hij).symm
          ((σ.map (homOfLE h)).toOrderHom (Fin.cast (if_pos hij) x).rev).rev,
        fun x y hxy => Fin.rev_le_rev.2 ((σ.map (homOfLE h)).toOrderHom.monotone
          (Fin.rev_le_rev.2 hxy))⟩
    else ⟨fun x => absurd x.isLt (by simp [hij]), fun x => absurd x.isLt (by simp [hij])⟩
  len_add r i j k h h' := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  map_refl r i j h x := by
    by_cases hij : i < j
    · refine Fin.ext ?_
      simp only [hij, dite_true, OrderHom.coe_mk, homOfLE_refl, Fin.val_cast]
      rw [σ.map_id]
      exact congrArg Fin.val (Fin.rev_rev (Fin.cast (if_pos hij) x))
    · exact absurd x.isLt (by simp [hij])
  map_trans r s t h h' i j hij x := by
    by_cases hlt : i < j
    · refine Fin.ext ?_
      simp only [hlt, dite_true]
      rw [← homOfLE_comp h h', σ.map_comp]
      exact congrArg (fun z => (((σ.map (homOfLE h')).toOrderHom z).rev : ℕ))
        (Fin.rev_rev _).symm
    · exact absurd x.isLt (by simp [hlt])
  map_fst r s h i j k hij hjk x y e := by
    have hx : i < j := by
      by_contra hc
      exact absurd x.isLt (by simp [hc])
    obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 1 := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    obtain rfl : x = y := Fin.ext e
    rfl
  map_snd r s h i j k hij hjk x y e := by
    have hx : j < k := by
      by_contra hc
      exact absurd x.isLt (by simp [hc])
    obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ k = 1 := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    simp only [lt_self_iff_false, if_false, zero_add] at e ⊢
    obtain rfl : y = x := Fin.ext e
    rfl
  first_pos r i j h hi hij := by fin_cases i <;> fin_cases j <;> simp_all
  map_first r s h i j hij x hi hne hx := by
    have hlt : i < j := by fin_cases i <;> fin_cases j <;> simp_all
    have hz : Fin.cast (if_pos hlt) x = 0 := Fin.ext hx
    simp only [hlt, dite_true]
    change (((σ.map (homOfLE h)).toOrderHom (Fin.cast (if_pos hlt) x).rev).rev : ℕ) = 0
    rw [hz, Fin.rev_zero, (σ.map (homOfLE h)).map_last, Fin.rev_last]
    rfl
  last_pos r i j h hj hij := by fin_cases i <;> fin_cases j <;> simp_all
  map_last r s h i j hij x hj hne := by fin_cases i <;> fin_cases j <;> simp_all
  two_le r i j h _ hj := by fin_cases j <;> simp at hj
  len_idle r i j h _ hij := by fin_cases i <;> fin_cases j <;> simp_all

end SplitIndex

/-- The split shape, read backwards, among the cells of first index `1` of the walking left
module. -/
def leftSplitIncl : chainShape SplitIndex ⟶ arrowIndexFunctor ⋙ moduleSubShape {2}ᶜ :=
  Functor.whiskerRight
    ({ app := fun K => ↾fun (σ : ComposableArrows SplitIndex (K.unop 0).len) =>
          (⟨SplitIndex.toLeftModulesCell σ, fun i => by
            change (if i = 0 then (0 : Fin 3) else 1) ∈ ({2}ᶜ : Set _)
            split_ifs <;> decide⟩ :
            {v : MonadModulesCell 1 (K.unop 0).len // ∀ i, v.obj i ∈ ({2}ᶜ : Set _)})
       naturality := fun K K' f => by
        ext σ
        rfl } :
      (initFunctor 1).op ⋙ (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve SplitIndex ⟶
        arrowIndexFunctor ⋙ moduleCells {2}ᶜ) discrete

/-- The two ends of that shape among the objects of the walking left module. -/
def leftSplitObject (i : Fin 2) : (moduleCells {2}ᶜ).obj (op (zeroIndex 3)) :=
  ⟨(MonadModulesCell.outerObject i).1.forgetRight, fun _ => MonadModulesCell.forgetRightObj_ne_two
    _⟩

/-- The bar resolution against the free right module is the restriction of the split shape. -/
theorem barIncl_moduleToLeftModule :
    barIncl ≫ Functor.whiskerLeft arrowIndexFunctor moduleToLeftModule =
      chainShapeMap (BarIndex.reverse ⋙ SplitIndex.forgetFirst) ≫ leftSplitIncl := by
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun (σ : ComposableArrows BarIndex (K.unop 0).len) => Subtype.ext ?_)
  refine MonadModulesCell.ext_of_val (funext fun i => by fin_cases i <;> rfl) rfl
    fun r s h i j h' x y e => ?_
  obtain rfl : x = y := Fin.ext e
  change Fin ((BarIndex.toModulesCell σ).len r i j h') at x
  change ((BarIndex.toModulesCell σ).map r s h i j h' x : ℕ) = (SplitIndex.toLeftModulesCell
    (σ ⋙ BarIndex.reverse ⋙ SplitIndex.forgetFirst)).map r s h i j h' x
  by_cases hij : i < j
  · have val : ∀ {M N : ℕ} {f g : Fin M →o Fin N}, f = g → ∀ z, (f z : ℕ) = g z :=
      fun e _ => e ▸ rfl
    refine (val (dif_pos hij) x).trans (Eq.trans ?_ (val (dif_pos hij) x).symm)
    change ((σ.map (homOfLE h)).toOrderHom (Fin.cast (if_pos hij) x) : ℕ) =
      (((σ.map (homOfLE h)).toOrderHom (Fin.cast (if_pos hij) x).rev.rev).rev.rev : ℕ)
    rw [Fin.rev_rev, Fin.rev_rev]
  · exact absurd (x.isLt.trans_eq (if_neg hij)) (Nat.not_lt_zero _)

/-- **Bar cocones that extend along the split shape read backwards are colimit cocones.** -/
theorem isColimitCocone_of_reverse {X : NUpleSimplicialSpace.{0} 2}
    (hX : IsCompleteNFoldSegal X) (c : CoherentMap (chainShape (WithTerminal BarIndex)) X)
    (e : CoherentMap (chainShape SplitIndex) X)
    (he : SSet.π₀.mk
        ((coherentNat.precomp (chainShapeMap SplitIndex.fromReverse) X).app (op ⦋0⦌) e) =
      SSet.π₀.mk c) :
    IsColimitCocone barConeIncl c :=
  isColimitCocone_of_adjunction hX SplitIndex.fromReverse
    ((SplitIndex.prependAdjunction.comp
      BarIndex.reverseEquivalence.symm.toAdjunction).ofNatIsoRight
        (WithTerminal.inclLift _ _ _).symm)
    SplitIndex.isTerminalPoint c e he

end SplitColimits

end HigherFusion
