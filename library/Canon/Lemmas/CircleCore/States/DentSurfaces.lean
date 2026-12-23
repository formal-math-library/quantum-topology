/-
A sheet with a dent over the bounding circle.
-/
import Canon.Lemmas.CircleCore.Geometry.Dent.Sheet
import Canon.Lemmas.CircleCore.States.DentValues
import Canon.Lemmas.CircleCore.States.SheetPlaces

/-!
# The bounding circle under a dent

From the level of the bounding circle on, a sheet with a dent is a sheet over this circle. The place
for the states on the circle is a part of the whole sheet.

## Main definitions

* `AdditionalLemmas.CircleCore.Dent.circleSheet`: the sheet over the circle.

## Main results

* `AdditionalLemmas.CircleCore.Dent.hasPlace`: the place for the states.
-/

open CategoryTheory Simplicial HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore.Dent

/-- **The surface in the pit is the bounding circle.** -/
theorem bordism_colouring : colouring.bordism 0 = Discs.circle := by
  let φ := (consFunctor 2).map (𝟙 ⦋1⦌ ×ₘ toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))
  let Q := (PlanarFamily.ofGraph isGraphBordism_circle).reindex fun i => (φ i).toOrderHom
  have e : Discs.circle = Q.toTuple := by
    rw [← PlanarFamily.toTuple_reindex, PlanarFamily.toTuple_circle]
    rfl
  have hI : levelCuts (fun _ : Fin 1 => (0 : ℝ)) monotone_const 0 = Q.I := by
    funext i
    match i with
    | 0 =>
      exact IntSimplex.ext (funext fun | 0 => rfl | 1 => rfl) (funext fun | 0 => rfl | 1 => rfl)
    | 1 => exact IntSimplex.ext rfl (funext fun _ => funext fun _ => zero_add 1)
    | 2 => rfl
  rw [e]
  exact toTuple_eq_of_iff hI fun _ _ _ _ => Iff.rfl

/-- **The sheet with the dent over the bounding circle.** -/
def circleSheet : SheetOver Discs.circle :=
  ⟨⟨stack, colouring, bordism_colouring, ground⟩, dentSheet⟩

theorem le_circleHeight (q : ℝ × ℝ) : -1 ≤ circleHeight q := by
  rw [Bowl.circleHeight_eq]
  linarith [sq_nonneg (Bowl.across q), sq_nonneg (Bowl.along q)]

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj}

/-- **The place for the states on the circle** is a part of the sheet with the dent. -/
theorem hasPlace (h : IsAdapted f x) : (circleSheet.wellSheet h).HasPlace (cells f).low
    ((cells f).total.face (gridFace 1 ![1] ![0, 1] ![0, 1, 3])) := by
  have H : IsPlanar (grid.select (pick ![0, 3]) (pick ![0, 1, 3])) dent := isPlanar_select _ _
  have e : (cells f).total.face (gridFace 1 ![1] ![0, 1] ![0, 1, 3]) =
      cellValue f H.arePlanar.cell :=
    arePlanar_total.face_eq_of_select _ _ (grid.select_select _ _ _ _ (by decide) (by decide))
  have h₁ (q : ℝ × ℝ) : (-3 : ℝ) + 1 ≤ circleHeight q :=
    (show (-3 : ℝ) + 1 ≤ -1 by norm_num).trans (le_circleHeight q)
  rw [e]
  refine circleSheet.hasPlace h ?_ rfl (grid.select_select _ _ _ _ (by decide) (by decide))
    arePlanar_low H sub_eq_plain (fun q hq => ?_) (fun q hq => ?_) h₁
  · exact congrArg (cuts _) (funext fun j => congrArg levels (by fin_cases j <;> rfl))
  · exact dent_of_ge (not_le.1 fun h => hq (mem_iUnion.2 ⟨0, h⟩)).le
  · obtain ⟨_, hq⟩ := mem_iUnion.1 hq
    exact (h₁ q).trans (dent_mem hq).1

end AdditionalLemmas.CircleCore.Dent

end
