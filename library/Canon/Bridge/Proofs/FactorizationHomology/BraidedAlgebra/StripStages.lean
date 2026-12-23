/-
Projections after the standard embeddings of strips and after embeddings beside a kept plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Motions
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Picks

/-!
# Strips and projections

The projections after the whiskered multiplications, after the whiskered units and after an
embedding of two planes beside a third are picked planes, or picked planes followed by the
embedding on one plane.

## Main results

* `FactorizationHomology.Bridge.besideEmbedding_comp_planeProj_zero` and its companions.
* `FactorizationHomology.Bridge.besideEmbedding_one_mulMap`, `besideRight_mulMap`.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

theorem map_eq_of_complexMap {l m m' : ℕ} {n : ℕ} {f : PlanesEmbedding l m}
    {g : PlanesEmbedding m' n} {i : Fin l} {j : Fin m'}
    (h : complexMap f i = complexMap g j) : f.map i = g.map j :=
  funext fun p => planeCoords.symm.injective
    (by simpa [complexMap] using congrFun h (planeCoords.symm p))

/-! ### Two planes beside a third -/

theorem besideEmbedding_comp_planeProj_zero (f : PlanesEmbedding 2 1) :
    (besideEmbedding 1 f).toHom.{u} ≫ planeProj 0 = pick (firstTwo 1) ≫ f.toHom := by
  refine toHom_comp_planeProj_eq_pick _ _ (firstTwo_injective 1) (fun a => ?_) (fun i => ?_)
    fun a => map_eq_of_complexMap ?_
  · fin_cases a <;>
      simp [besideEmbedding, firstTwo, firstPlace, Subsingleton.elim (α := Fin 1) (f.index _) 0]
  · fin_cases i
    · exact fun h => (h 0 rfl).elim
    · exact fun h => (h 1 rfl).elim
    · exact fun _ => by simp [besideEmbedding, keptPlace]
  · fin_cases a
    · exact complexMap_besideEmbedding_first f _ (by decide)
    · exact complexMap_besideEmbedding_first f _ (by decide)

theorem besideEmbedding_comp_planeProj_one (f : PlanesEmbedding 2 1) :
    (besideEmbedding 1 f).toHom.{u} ≫ planeProj 1 = planeProj (2 : Fin 3) := by
  refine toHom_comp_planeProj _ (by simp [besideEmbedding, keptPlace])
    (complexMap_besideEmbedding_kept f _ (by decide)) fun i hi => ?_
  fin_cases i <;> simp_all [besideEmbedding, firstPlace, Fin.ext_iff]

theorem besideRight_comp_planeProj_zero (f : PlanesEmbedding 2 1) :
    (besideRight f).toHom.{u} ≫ planeProj 0 = planeProj (0 : Fin 3) := by
  refine toHom_comp_planeProj _ (by rw [index_besideRight]; rfl)
    (by rw [complexMap_besideRight]; rfl) fun i hi => ?_
  rw [index_besideRight]
  fin_cases i <;> simp_all

theorem besideRight_comp_planeProj_one (f : PlanesEmbedding 2 1) :
    (besideRight f).toHom.{u} ≫ planeProj 1 =
      pick (Fin.succ : Fin 2 → Fin 3) ≫ f.toHom := by
  refine toHom_comp_planeProj_eq_pick _ _ (Fin.succ_injective 2) (fun a => ?_) (fun i => ?_)
    fun a => map_eq_of_complexMap ?_
  · rw [index_besideRight]
    fin_cases a <;> rfl
  · rw [index_besideRight]
    fin_cases i
    · exact fun _ => by simp
    · exact fun h => (h 0 rfl).elim
    · exact fun h => (h 1 rfl).elim
  · rw [complexMap_besideRight]
    fin_cases a <;> rfl

theorem besideEmbedding_one_mulMap : besideEmbedding 1 mulMap = mulLeftMap := by
  refine eq_of_complexMap (funext fun i => ?_) fun i z => ?_
  · fin_cases i <;> rfl
  · fin_cases i
    · rw [complexMap_besideEmbedding_first _ _ (by decide), mulMap, mulLeftMap]
      simp [complexMap_strips, -Complex.ofReal_exp]
    · rw [complexMap_besideEmbedding_first _ _ (by decide), mulMap, mulLeftMap]
      simp [complexMap_strips, -Complex.ofReal_exp]
    · rw [complexMap_besideEmbedding_kept _ _ (by decide), mulLeftMap]
      simp [complexMap_strips, Complex.re_add_im]

theorem besideRight_mulMap : besideRight mulMap = mulRightMap := by
  refine eq_of_complexMap ?_ fun i z => ?_
  · rw [index_besideRight]
    rfl
  · rw [complexMap_besideRight, mulRightMap, mulMap]
    fin_cases i <;> simp [complexMap_strips, -Complex.ofReal_exp, Complex.re_add_im]

/-! ### Units -/

theorem unitLeftMap_comp_planeProj_zero :
    unitLeftMap.toHom.{u} ≫ planeProj 0 = pick (Fin.elim0 : Fin 0 → Fin 1) ≫ unitMap.toHom :=
  toHom_comp_planeProj_eq_pick _ _ (fun i => i.elim0) (fun a => a.elim0)
    (fun _ _ => by simp [unitLeftMap, strips]) fun a => a.elim0

theorem unitLeftMap_comp_planeProj_one :
    unitLeftMap.toHom.{u} ≫ planeProj 1 = planeProj (0 : Fin 1) := by
  refine toHom_comp_planeProj _ rfl (funext fun z => ?_) fun i hi => ?_
  · rw [unitLeftMap, complexMap_strips]
    simp [Complex.re_add_im]
  · exact absurd (Subsingleton.elim i 0) hi

theorem unitRightMap_comp_planeProj_zero :
    unitRightMap.toHom.{u} ≫ planeProj 0 = planeProj (0 : Fin 1) := by
  refine toHom_comp_planeProj _ rfl (funext fun z => ?_) fun i hi => ?_
  · rw [unitRightMap, complexMap_strips]
    simp [Complex.re_add_im]
  · exact absurd (Subsingleton.elim i 0) hi

theorem unitRightMap_comp_planeProj_one :
    unitRightMap.toHom.{u} ≫ planeProj 1 = pick (Fin.elim0 : Fin 0 → Fin 1) ≫ unitMap.toHom :=
  toHom_comp_planeProj_eq_pick _ _ (fun i => i.elim0) (fun a => a.elim0)
    (fun _ _ => by simp [unitRightMap, strips]) fun a => a.elim0

theorem spreadConfig_drop_one :
    spreadConfig (Canon.DiscConfiguration.drop 1) = unitLeftMap := by
  refine eq_of_complexMap (funext fun i => ?_) fun i z => ?_
  · fin_cases i; rfl
  · rw [complexMap_spreadConfig, unitLeftMap, complexMap_strips]
    simp [Canon.DiscConfiguration.drop, spreadMap_zero_one, Complex.re_add_im]

theorem drop_one_comp_swap :
    (spreadConfig (Canon.DiscConfiguration.drop 1)).comp
        (spreadConfig (Canon.DiscConfiguration.relabel (Canon.swapFirst 0))) = unitRightMap := by
  rw [spreadConfig_drop_one, spreadConfig_relabel_swapFirst]
  refine eq_of_complexMap (funext fun i => ?_) fun i z => ?_
  · fin_cases i; rfl
  · rw [complexMap_comp, Function.comp_apply, unitRightMap, unitLeftMap, swapMap,
      complexMap_strips, complexMap_strips, complexMap_strips]
    simp [Complex.re_add_im]

end FactorizationHomology.Bridge

end
