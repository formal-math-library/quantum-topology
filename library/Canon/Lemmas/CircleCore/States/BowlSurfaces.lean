/-
The surfaces of a bowl.
-/
import Canon.Lemmas.CircleCore.Geometry.Bowl.Sheet
import Canon.Lemmas.CircleCore.Geometry.Bowl.Surface
import Canon.Lemmas.CircleCore.Geometry.FramedGraphs
import Canon.Lemmas.CircleCore.States.BowlValues
import Canon.Lemmas.CircleCore.States.SheetPlaces

/-!
# The surfaces of a bowl

The bowl with the core and the disc with the core are surfaces with a place below them. The falling
side of the bowl is a sheet over the disc, and the place for the states on the disc is a part of the
bowl.

## Main definitions

* `AdditionalLemmas.CircleCore.Bowl.capBordism`: the surface from the core to the disc.
* `AdditionalLemmas.CircleCore.Bowl.discSheet`: the falling side as a sheet over the disc.

## Main results

* `AdditionalLemmas.CircleCore.Bowl.hasPlaceBelow_top`, `AdditionalLemmas.CircleCore.Bowl.hasPlaceBelow_deep`:
  surfaces with a place below them.
* `AdditionalLemmas.CircleCore.Bowl.hasPlace`: the place for the states on the disc.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore.Bowl

/-- The surface in the pit from the core to the disc. -/
@[simps]
def capStack : Stack 1 where
  M := deepCap
  c := ![-206, -189]
  contDiff := contDiff_cap.add contDiff_well
  mono := Fin.monotone_iff_le_succ.2 fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    exact (by norm_num : (-206 : ℝ) ≤ -189)
  regular j q hq := by
    fin_cases j
    · exact exists_fderiv_ne_zero_of_isCut isCut_deepCap hq
    · exact exists_fderiv_deepCap_ne_zero hq.1

theorem isInside_capStack : capStack.IsInside hollow := fun q hq => by
  have h₁ : cap q + well q ≤ -189 + 1 := hq
  refine mem_interior_hollow ?_
  by_contra! h₂
  rw [cap, well_of_ge (by linarith)] at h₁
  linarith

/-- This surface in one colour. -/
def capColouring : Colouring capStack 1 :=
  capStack.colouring isInside_capStack (colouring.isCompact 0) hollow_subset

/-- **From the core to the disc.** -/
def capBordism : (Discs.Bord 1 1).Obj := capColouring.bordism 0

/-- This surface with pits round it. -/
def capChart : Chart capBordism := ⟨capStack, capColouring, rfl, capColouring.wholePlate⟩

/-- At its upper end there is the disc. -/
theorem face_zero_cap :
    objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) capBordism = colouring.bordism 0 := by
  refine (capChart.face 0 rfl).bordism_eq.symm.trans ?_
  refine Colouring.bordism_congr (funext fun j => ?_) fun _ q t ht => deepCap_eq_iff ht.1.le
  obtain rfl := Fin.fin_one_eq_zero j
  rfl

/-- The surface as a part of the bowl. -/
theorem capBordism_eq :
    capBordism = (isPlanar_deepCap.select .id (pick ![1, 2])).arePlanar.cell := by
  refine Colouring.bordism_eq_cell _ ?_ ?_ fun β q t _ => ?_
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j <;> rfl
  · obtain rfl := Fin.fin_one_eq_zero β
    exact Iff.rfl

/-- **At their lower ends there is the core.** -/
theorem face_one_cap : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) capBordism =
    objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) surface.bordism := by
  let δ₁ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 1
  refine (objMap_level δ₁ capBordism).trans (Eq.trans ?_ (objMap_level δ₁ surface.bordism).symm)
  rw [capBordism_eq, bordism_surface]
  refine ArePlanar.eq_of_iff _ _ (ArePlanar.reindex_level _ δ₁) (ArePlanar.reindex_level _ δ₁)
    ?_ fun β q t hq => ?_
  · exact CutGrid.ext rfl (funext fun j => by fin_cases j; rfl)
  · obtain rfl := Fin.fin_one_eq_zero β
    have ht : t < -206 + 1 := hq.2.2
    refine ((top_eq_iff_or (by linarith)).trans (or_iff_right fun e => ?_)).symm
    linarith [le_bowl q]

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) {M : ℕ}
  (hc : IsConstantOnClusters f M) (hM : 1 ≤ M) {x : (R.obj (1 : ℕ)).Obj}

/-- The bowl with the core is a surface with a place below it. -/
theorem hasPlaceBelow_top : HasPlaceBelow h₀
    ((cells h₀ hc hM).top.face (gridFace 1 ![1] ![0, 1] ![0, 1, 4]))
      (objMap ((gridsHom f).app _) surface.bordism) where
  upper := (Cell.face_face _ _ _).trans ((isPlanar_top.arePlanar.face_eq_of_select _ _
    (CutGrid.select_congr _)).trans (congrArg (cellValue f) bordism_surface.symm))
  low := isPlanar_top.arePlanar.face_face_eq_unitObj h₀ fun j _ q hq => by
    obtain rfl := Fin.fin_one_eq_zero j
    exact (lt_top q).not_gt ((show top q < -208 + 1 from hq.2.2).trans_eq (by norm_num))
  side i := isPlanar_top.arePlanar.face_face_eq_unitObj h₀ fun j _ q hq => by
    obtain rfl := Fin.fin_one_eq_zero j
    exact notMem_of_abs_along_lt (abs_lt_of_top_lt hq.2.2).2 (![0, 1] i) hq.1

/-- The disc with the core is a surface with a place below it. -/
theorem hasPlaceBelow_deep : HasPlaceBelow h₀
    ((cells h₀ hc hM).deep.face (gridFace 1 ![0, 1] ![0, 1] ![0, 1, 2]))
      (objMap ((gridsHom f).app _) capBordism) where
  upper := by
    have e := arePlanar_deep.face_eq (f := f) (isPlanar_deepCap.select .id (pick ![1, 2])).arePlanar
      (γ := ![0, 1]) (α := ![0, 1]) (β := ![1, 2]) (hα := by decide) (hβ := by decide)
        (CutGrid.select_congr _) fun j q t _ => by
          fin_cases j
          simp [Fin.exists_fin_succ]
    rw [← capBordism_eq] at e
    exact (Cell.face_face _ _ _).trans ((congrArg (cellValue f _).face gridObj_hom_ext).trans e)
  low := arePlanar_deep.face_face_eq_unitObj h₀ fun j hj q hq => by
    fin_cases j
    · exact hj rfl
    · exact (le_deepCap q).not_gt ((show deepCap q < -208 + 1 from hq.2.2).trans (by norm_num))
  side i := arePlanar_deep.face_face_eq_unitObj h₀ fun j _ q hq =>
    notMem_of_abs_along_lt (abs_along_lt_deep hq.2.2) (![0, 1] i) hq.1

/-- **The falling side over the disc.** -/
def discSheet : SheetOver (colouring.bordism 0) :=
  ⟨⟨stack, colouring, rfl, ground⟩, sideSheet⟩

/-- The falling side and the surface beside it. -/
theorem arePlanar_floor : ArePlanar (grid.select (pick ![1, 2]) (pick ![2, 3])) ![fall, cap] :=
  (arePlanar_pieces.isPlanar 2).arePlanar.cons (arePlanar_pieces.isPlanar 0) fun β q hq e => by
    obtain rfl := Fin.fin_one_eq_zero β
    exact absurd (arePlanar_pieces.disjoint 0 2 q hq e) (by decide)

/-- **The place for the states on the disc** is a part of the bowl. -/
theorem hasPlace (h : IsAdapted f x) : (discSheet.wellSheet h).HasPlace
    ((cells h₀ hc hM).pieces.face (gridFace 2 ![1, 0, 2] ![0, 1] ![0, 1]))
      ((cells h₀ hc hM).sides.face (gridFace 1 ![1, 0] ![0, 1] ![0, 1, 2])) := by
  have e₁ : (cellValue f arePlanar_pieces.cell).face (gridFace 2 ![1, 0, 2] ![0, 1] ![0, 1]) =
      cellValue f arePlanar_floor.cell :=
    arePlanar_pieces.face_eq _ (grid.select_select _ _ _ _ (by decide) (by decide))
      fun j q t _ => by fin_cases j <;> simp [Fin.exists_fin_succ]
  have e₂ : (cellValue f arePlanar_sides.cell).face (gridFace 1 ![1, 0] ![0, 1] ![0, 1, 2]) =
      cellValue f isPlanar_side.arePlanar.cell :=
    arePlanar_sides.face_eq _ (grid.select_select _ _ _ _ (by decide) (by decide))
      fun j q t _ => by
        fin_cases j
        simp [Fin.exists_fin_succ]
  change WellSheet.HasPlace _ ((cellValue f arePlanar_pieces.cell).face _)
    ((cellValue f arePlanar_sides.cell).face _)
  rw [e₁, e₂]
  refine discSheet.hasPlace h ?_ rfl (grid.select_select _ _ _ _ (by decide) (by decide))
    arePlanar_floor isPlanar_side sub_eq_fall (fun q hq => ?_) (fun q hq => ?_) fun q => ?_
  · exact congrArg (cuts _) (funext fun j => congrArg levels (by fin_cases j <;> rfl))
  · have h₁ : 5 / 2 < discHeight disc q := not_le.1 fun h => hq (mem_iUnion.2 ⟨0, h⟩)
    exact (congrArg (fall q + ·) (pit_of_ge h₁.le)).trans (add_zero _)
  · obtain ⟨_, hq⟩ := mem_iUnion.1 hq
    exact (show (-192 : ℝ) + 1 ≤ -190 by norm_num).trans (side_mem hq).1.le
  · exact (show (-192 : ℝ) + 1 = -191 by norm_num).trans_le (le_cap q)

end AdditionalLemmas.CircleCore.Bowl

end
