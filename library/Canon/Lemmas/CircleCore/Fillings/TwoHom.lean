import Canon.HigherFusion.GappedBoundary.CircleValue.FillingHom
import Canon.Lemmas.CircleCore.Fillings.StrictHom
import Canon.Lemmas.CircleCore.StrictGrids

/-!
# States on a closed curve are 2-morphisms

For an injectively fibrant functor from Segal's category with a single cell over `⟨0⟩` in every
level the arrows with the unit at both ends, and the states on a closed curve, are again injectively
fibrant. They are equivalent to the endomorphisms of the unit and to the 2-morphisms from the
identity of the unit to the curve.

## Main results

* `AdditionalLemmas.CircleCore.isWeakEquivalence_loopCellsToHom`
* `AdditionalLemmas.CircleCore.isInjectivelyFibrant_fillings`
* `AdditionalLemmas.CircleCore.isWeakEquivalence_toTwoHom`
* `AdditionalLemmas.CircleCore.isEquivalence_toTwoHom`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ}

/-- The map given by a commuting square depends on its sides, and commutes with maps to its
corner. -/
theorem lift_eq_comp_lift {J : Type*} [Category J] {W W' F G H : J ⥤ SSet.{u}} {f : F ⟶ H}
    {g : G ⟶ H} {p : W ⟶ F} {q : W ⟶ G} (w : p ≫ f = q ≫ g) (ψ : W ⟶ W') {p' : W' ⟶ F}
    {q' : W' ⟶ G} (w' : p' ≫ f = q' ≫ g) (hp : p = ψ ≫ p') (hq : q = ψ ≫ q') :
    hoPullbackFunctor.lift w = ψ ≫ hoPullbackFunctor.lift w' := by
  subst hp hq
  exact NatTrans.ext (funext fun j =>
    (hoPullback.comp_lift (NatTrans.congr_app w' j) (ψ.app j)).symm)

section Strict

variable {X : NUpleSimplicialSpace.{u} (n + 1)} {W : NUpleSimplicialSpace.{u} n} {x y : X.Obj}

/-- Cells with constant ends as arrows, through the strict space of arrows. -/
theorem toHomSpace_eq (a : W ⟶ X.curry _⦋1⦌)
    (h₀ : a ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      AdditionalLemmas.toPoint W ≫ X.objPoint x)
    (h₁ : a ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      AdditionalLemmas.toPoint W ≫ X.objPoint y) :
    toHomSpace a h₀ h₁ = strictHomLift (x := x) (y := y) a (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) ≫
      strictToHom X x y :=
  lift_eq_comp_lift _ _ _ rfl (toPoint_unique _ _)

/-- If all cells with constant ends come from one map, it identifies them with its source. -/
theorem isIso_strictHomLift (a : W ⟶ X.curry _⦋1⦌)
    (h : ∀ i, a ≫ arrowEnd X i = toPoint _ ≫ X.objPoint (![x, y] i))
    (ha : ∀ k l, Function.Injective ((a.app k).app l))
    (ha' : ∀ k l, ∀ T ∈ (strictHomCells X x y k).obj l, T ∈ Set.range ((a.app k).app l)) :
    IsIso (strictHomLift a h) := by
  have hg (k l) : IsIso (((strictHomLift a h).app k).app l) := (isIso_iff_bijective _).2
    ⟨fun T T' h => ha k l (congrArg Subtype.val h), fun T => (ha' k l T.1 T.2).imp
      fun _ h => Subtype.ext h⟩
  have hg' (k) : IsIso ((strictHomLift a h).app k) := NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end Strict

section Unit

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m : SegalGamma}
  (hR : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (e : (R.obj (0 : ℕ)).Obj)

include hR in
/-- The ends of a cell are constant at the unit when they are cells of the unit. -/
theorem hasUnitEnd_iff {k l} (T : (((R.obj m).curry _⦋1⦌).obj k).obj l) (i : Fin 2) :
    HasUnitEnd R m T i ↔ ((arrowEnd (R.obj m) i).app k).app l T ∈
      (pointCells (R.obj m) (gammaBase R e m) k).obj l := by
  have h := objPoint_comp_curryMap (R.map (SegalGamma.unitHom m)) e
  have hs := hR (op ((consFunctor (n + 1)).obj (⦋0⦌, k.unop))) l
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨SSet.stdSimplex.objEquiv.symm (l.unop.const ⦋0⦌ 0), ?_⟩
    rw [← hx, ← h]
    exact congrArg _ (Subsingleton.elim (α := ((R.obj (0 : ℕ)).obj _).obj l) _ _)
  · rintro ⟨t, ht⟩
    rw [← h] at ht
    exact ⟨_, ht⟩

/-- The arrows with the unit at both ends are the strict endomorphisms of the unit. -/
theorem exists_loopCellsIso : ∃ i : loopCells R m ≅
      strictHom (R.obj m) (gammaBase R e m) (gammaBase R e m),
    loopCellsToHom hR e = i.hom ≫ strictToHom _ _ _ := by
  unfold loopCellsToHom
  rw [toHomSpace_eq]
  generalize_proofs h
  have := isIso_strictHomLift (x := gammaBase R e m) (y := gammaBase R e m) (loopCellsι R m) h
    (fun k l => Subtype.val_injective) fun k l T hT => ⟨⟨T, fun i => (hasUnitEnd_iff hR e T i).2 (by
      have := hT i
      fin_cases i <;> exact this)⟩, rfl⟩
  exact ⟨asIso (strictHomLift _ h), rfl⟩

include hR e in
/-- The arrows with the unit at both ends form an injectively fibrant diagram. -/
theorem isInjectivelyFibrant_loopCells (hR' : IsInjectivelyFibrant (Functor.uncurry.obj R)) :
    IsInjectivelyFibrant (loopCells R m) := by
  obtain ⟨i, -⟩ := exists_loopCellsIso (m := m) hR e
  exact isInjectivelyFibrant_of_iso
    (isInjectivelyFibrant_strictHom (isInjectivelyFibrant_obj hR' m)) i.symm

/-- The arrows with the unit at both ends are equivalent to the endomorphisms of the unit. -/
theorem isWeakEquivalence_loopCellsToHom
    (hR' : IsInjectivelyFibrant (Functor.uncurry.obj R)) (k) :
    HigherCat.IsWeakEquivalence ((loopCellsToHom (m := m) hR e).app k) := by
  obtain ⟨i, hi⟩ := exists_loopCellsIso (m := m) hR e
  rw [hi]
  exact (isWeakEquivalence_of_isIso (i.hom.app k)).comp
    (isWeakEquivalence_strictToHom (isInjectivelyFibrant_obj hR' m) k)

/-- Cells between arrows with the unit at both ends that begin at the identity of the unit and end
at a closed curve are states. -/
theorem isFilling_of_mem_strictCells (c : (loopCells R m).Obj) {k l}
    {T : (((loopCells R m).curry _⦋1⦌).obj k).obj l}
    (hT : T ∈ (strictHomCells (loopCells R m) (unitLoop e) c k).obj l) :
    IsFilling (curve c.1) T.1 := by
  have h₁ : ((gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 2))).app k).app l T.1 =
      ((((R.obj m).curry.obj (op ⦋1⦌)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k).app l
        T.1 :=
    (congrArg (fun β => ((gridsMap (R := R) (𝟙 m) (𝟙 ⦋1⦌) β).app k).app l T.1)
      (by decide : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
      (congrArg (fun t => (t.app k).app l T.1)
        (grids_map_right R m (op ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
  have h₀ : ((gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0)).app k).app l T.1 =
      ((((R.obj m).curry.obj (op ⦋1⦌)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k).app l
        T.1 :=
    congrArg (fun t => (t.app k).app l T.1)
      (grids_map_right R m (op ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
  refine ⟨?_, ?_, fun i => ?_⟩
  · obtain ⟨t, ht⟩ := hT 1
    have h₂ : (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op ≫
        ((consFunctor n).map ((𝟙 ⦋0⦌, toZero k.unop) : (⦋0⦌, k.unop) ⟶ (⦋0⦌, zeroIndex n))).op =
          (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op :=
      Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    have h₃ := congrArg (fun t => (((R.obj m).curry.obj (op ⦋1⦌)).map t).app (op ⦋0⦌) c.1) h₂
    rw [Functor.map_comp] at h₃
    refine ⟨(SimplexCategory.const l.unop ⦋0⦌ 0).op, (congrArg _ h₃).trans (Eq.trans ?_ h₁.symm)⟩
    refine Eq.trans ?_ (congrArg (fun t => t.1) ht :)
    exact congrArg (fun q => (q.app k).app l t) (objPoint_comp_curryMap (loopCellsι R m) c).symm
  · obtain ⟨t, ht⟩ := hT 0
    have h₂ := objPoint_comp_curryMap ((curryMap (R.map (SegalGamma.unitHom m))).app (op ⦋1⦌))
      (((R.obj (0 : ℕ)).map (toZero _).op).app _ e)
    have h₃ := objPoint_comp_curryMap (loopCellsι R m) (unitLoop e)
    let x := ((((R.obj (0 : ℕ)).curry.obj (op ⦋1⦌)).objPoint
      (((R.obj (0 : ℕ)).map (toZero _).op).app _ e)).app k).app l t
    have h₄ := congrArg (fun t => (t.app k).app l x)
      (grids_map_gamma R (SegalGamma.unitHom m) (op ⦋1⦌) (op ⦋0⦌))
    refine ⟨x, h₄.trans (Eq.trans ?_ h₀.symm)⟩
    refine Eq.trans ?_ (congrArg (fun t => t.1) ht :)
    exact congrArg (fun q => (q.app k).app l t) (h₂.trans h₃.symm)
  · obtain ⟨x, hx⟩ := T.2 i
    have h₂ := congrArg (fun t => (t.app k).app l x)
      (grids_map_gamma R (SegalGamma.unitHom m) (op ⦋0⦌) (op ⦋1⦌))
    have h₃ := congrArg (fun t => (t.app k).app l T.1)
      (grids_map_left R m (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (op ⦋1⦌))
    exact ⟨x, h₂.trans (hx.trans h₃.symm)⟩

/-- The states on a closed curve are the strict arrows to it from the identity of the unit. -/
theorem exists_fillingsIso (c : (loopCells R m).Obj) :
    ∃ i : Fillings (curve c.1) ≅ strictHom (loopCells R m) (unitLoop e) c,
      Fillings.toTwoHom hR e c =
        i.hom ≫ strictToHom _ _ _ ≫ homSpaceMap (loopCellsToHom hR e) _ _ := by
  have h : ∀ i, Fillings.toLoops ≫ arrowEnd (loopCells R m) i =
      toPoint (Fillings (curve c.1)) ≫ (loopCells R m).objPoint (![unitLoop e, c] i) :=
    Fin.forall_fin_two.2 ⟨Fillings.toLoops_source hR e, Fillings.toLoops_target c⟩
  have := isIso_strictHomLift _ h
    (fun k l T T' h => Subtype.ext (congrArg (fun t => t.1) h :)) fun k l T hT =>
      ⟨⟨T.1, isFilling_of_mem_strictCells e c hT⟩, rfl⟩
  refine ⟨asIso (strictHomLift _ h), ?_⟩
  unfold Fillings.toTwoHom
  rw [toHomSpace_eq, Category.assoc]
  rfl

variable (hR' : IsInjectivelyFibrant (Functor.uncurry.obj R)) (c : (loopCells R m).Obj)

include hR e hR' in
/-- The states on a closed curve form an injectively fibrant diagram. -/
theorem isInjectivelyFibrant_fillings : IsInjectivelyFibrant (Fillings (curve c.1)) := by
  obtain ⟨i, -⟩ := exists_fillingsIso hR e c
  exact isInjectivelyFibrant_of_iso
    (isInjectivelyFibrant_strictHom (isInjectivelyFibrant_loopCells hR e hR')) i.symm

include hR' in
/-- **States are 2-morphisms**: the states on a closed curve are equivalent to the 2-morphisms from
the identity of the unit to the curve. -/
theorem isWeakEquivalence_toTwoHom (k) :
    HigherCat.IsWeakEquivalence ((Fillings.toTwoHom hR e c).app k) := by
  have hL := isInjectivelyFibrant_loopCells (m := m) hR e hR'
  obtain ⟨i, hi⟩ := exists_fillingsIso hR e c
  rw [hi]
  exact (isWeakEquivalence_of_isIso (i.hom.app k)).comp ((isWeakEquivalence_strictToHom hL k).comp
    (isWeakEquivalence_homSpaceMapOfEq_app _ rfl rfl (kanComplex_obj hL)
      (kanComplex_homSpace_obj (kanComplex_obj (isInjectivelyFibrant_obj hR' m)) _ _)
      (isWeakEquivalence_loopCellsToHom hR e hR') k))

end Unit

/-- **The category of states is that of 2-morphisms** from the identity of the unit to the curve, in
an injectively fibrant diagram of threefold Segal spaces. -/
theorem isEquivalence_toTwoHom {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} {m : SegalGamma}
    (hR : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (e : (R.obj (0 : ℕ)).Obj)
    (hR' : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hS : IsNFoldSegal (R.obj m))
    (c : (loopCells R m).Obj) : (hoCat.map (Fillings.toTwoHom (n := 1) hR e c)).IsEquivalence := by
  refine isEquivalence_hoCat_map_of_target _ (isWeakEquivalence_toTwoHom hR e hR' c)
    (kanComplex_obj (isInjectivelyFibrant_fillings hR e hR' c))
    (kanComplex_homSpace_obj (kanComplex_homSpace_obj
      (kanComplex_obj (isInjectivelyFibrant_obj hR' m)) _ _) _ _)
    (BraidedDualizability.FFT.isSegalSpace_zeroSlice_of_isNFoldSegal
      ((hS.homSpace _ _).homSpace _ _))

end AdditionalLemmas.CircleCore
