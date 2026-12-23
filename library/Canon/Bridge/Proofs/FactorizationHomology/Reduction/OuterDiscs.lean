/-
The isotopies of associativity and unit of planes side by side.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSites
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.UnmarkedReading
import Canon.FactorizationHomology.Coefficient

/-!
# Planes multiplied in turn

* `FactorizationHomology.Bridge.mulFirstPlanes`, `mulLastPlanes`: two of three planes multiplied.
* `planesAssoc`: the associativity isotopy of three planes; its strips are `assocStrip`.
* `planesUnit`: the isotopy of a plane beside no plane.
-/

universe u w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface IncreasingMap

/-- A strip of the plane, without marks. -/
abbrev planeStrip (a : IncreasingMap) : plane.{u} ⟶ plane :=
  unmarkedFunctor.map (Surface.planeProd a IncreasingMap.id)

theorem planeStrip_comp (a b : IncreasingMap) :
    planeStrip.{u} a ≫ planeStrip b = planeStrip (a.comp b) :=
  (unmarkedFunctor.map_comp _ _).symm

theorem continuous_planeStrip {T : Type*} [TopologicalSpace T] (a : T → IncreasingMap)
    (ha : Continuous fun q : T × ℝ => a q.1 q.2) : Continuous fun t => planeStrip.{u} (a t) :=
  (continuous_unmarkedFunctor_map _ _).comp (Surface.continuous_planeProd _ _ ha continuous_snd)

/-- The strips of the associativity isotopy of three planes. -/
def assocStrip (t : I) : Fin 3 → IncreasingMap :=
  ![mix t (negExp.comp negExp) (IncreasingMap.id.comp negExp),
    mix t (exp.comp negExp) (negExp.comp exp),
    mix t (IncreasingMap.id.comp exp) (exp.comp exp)]

theorem assocStrip_lt (t : I) :
    (∀ x y, assocStrip t 0 x < assocStrip t 1 y) ∧ ∀ x y, assocStrip t 1 x < assocStrip t 2 y :=
  ⟨fun x y => (mix_lt (negExp_comp_negExp_lt x) (negExp_neg x)).trans
      (lt_mix (exp_comp_negExp_gt y) (negExp_comp_exp_gt y)),
    fun x y => (mix_lt (exp_comp_negExp_lt x) (negExp_comp_exp_lt x)).trans
      (lt_mix (exp_pos y) (exp_comp_exp_gt y))⟩

theorem disjoint_planeStrip {a b : IncreasingMap} (h : ∀ x y, a x < b y) :
    Disjoint (range (MarkedPointSurface.forget.map (planeStrip.{u} a)))
      (range (MarkedPointSurface.forget.map (planeStrip.{u} b))) :=
  disjoint_unmarked_planeProd fun x y => (h x y).ne

/-- The first two of three planes multiplied. -/
abbrev mulFirstPlanes : markedTriple plane.{w + 1} plane plane ⟶ markedPair plane plane :=
  joinFirst leftHalf rightHalf (𝟙 plane) disjoint_halves
    (fun _ hq => absurd hq (Finset.notMem_empty _)) (hits_id _)

/-- The last two of three planes multiplied. -/
abbrev mulLastPlanes : markedTriple plane.{w + 1} plane plane ⟶ markedPair plane plane :=
  besideMulHom plane

/-- Three planes in the strips of the associativity isotopy. -/
def planesAssocAt (t : I) : markedTriple plane.{u} plane plane ⟶ markedOne plane :=
  tripleTo (planeStrip (assocStrip t 0)) (planeStrip (assocStrip t 1))
    (planeStrip (assocStrip t 2)) (disjoint_planeStrip (assocStrip_lt t).1)
    (disjoint_planeStrip fun x y => ((assocStrip_lt t).1 x 0).trans ((assocStrip_lt t).2 0 y))
    (disjoint_planeStrip (assocStrip_lt t).2) fun _ hq => absurd hq (Finset.notMem_empty _)

theorem continuous_assocStrip (i : Fin 3) :
    Continuous fun q : I × ℝ => assocStrip q.1 i q.2 := by
  fin_cases i <;> exact continuous_mix _ _

/-- The associativity isotopy of planes side by side. -/
def planesAssoc : Path (mulFirstPlanes.{w} ≫ planesMulHom) (mulLastPlanes ≫ planesMulHom) where
  toFun := planesAssocAt
  continuous_toFun := continuous_tripleTo _ _ _
    (continuous_planeStrip _ (continuous_assocStrip 0))
    (continuous_planeStrip _ (continuous_assocStrip 1))
    (continuous_planeStrip _ (continuous_assocStrip 2)) _ _ _ _
  source' := (tripleTo_congr
      ((congrArg planeStrip (mix_zero _ _)).trans (planeStrip_comp negExp negExp).symm)
      ((congrArg planeStrip (mix_zero _ _)).trans (planeStrip_comp exp negExp).symm)
      ((congrArg planeStrip (mix_zero _ _)).trans (Category.id_comp _).symm) _ _ _ _
      (disjoint_planeStrip (a := negExp.comp negExp) (b := exp.comp negExp) fun x y =>
        (negExp_comp_negExp_lt x).trans (exp_comp_negExp_gt y))
      (disjoint_planeStrip (a := negExp.comp negExp) (b := IncreasingMap.id.comp exp) fun _ y =>
        (negExp_neg _).trans (exp_pos y))
      (disjoint_planeStrip (a := exp.comp negExp) (b := IncreasingMap.id.comp exp) fun x y =>
        (exp_comp_negExp_lt x).trans (exp_pos y))
      fun _ hq => absurd hq (Finset.notMem_empty _)).trans
    (joinFirst_pairTo _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  target' := (tripleTo_congr
      ((congrArg planeStrip (mix_one _ _)).trans (Category.id_comp _).symm)
      ((congrArg planeStrip (mix_one _ _)).trans (planeStrip_comp negExp exp).symm)
      ((congrArg planeStrip (mix_one _ _)).trans (planeStrip_comp exp exp).symm) _ _ _ _
      (disjoint_planeStrip (a := IncreasingMap.id.comp negExp) (b := negExp.comp exp) fun x _ =>
        (negExp_neg x).trans (exp_pos _))
      (disjoint_planeStrip (a := IncreasingMap.id.comp negExp) (b := exp.comp exp) fun x _ =>
        (negExp_neg x).trans (exp_pos _))
      (disjoint_planeStrip (a := negExp.comp exp) (b := exp.comp exp) fun x y =>
        (negExp_comp_exp_lt x).trans (exp_comp_exp_gt y))
      fun _ hq => absurd hq (Finset.notMem_empty _)).trans
    (joinLast_pairTo _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- A plane beside no plane multiplied, moved to the plane itself. -/
def planesUnit : Path (addEmpty plane.{w + 1} (Surface.plane false) ≫ planesMulHom)
    (𝟙 (markedOne plane)) where
  toFun t := unmarkedFamilies.map (Disk2Op.unitIsotopy negExp (unitInterval.symm t)).toHom
  continuous_toFun := (continuous_unmarkedFamilies_map _ _).comp
    ((Disk2Op.PlanesEmbedding.continuous_toHom (Disk2Op.unitIsotopy negExp) _ (fun _ => rfl)
      (Disk2Op.continuous_unitIsotopy negExp)).comp unitInterval.continuous_symm)
  source' := markedHom_ext fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [unitInterval.symm_zero]
    exact congrArg (fun m => (Sum.inr ⟨(0 : Fin 1), m⟩ :
        Fam.Component (markedOne plane).fam (markedOne plane).fam (0 : Fin 1)))
      ((congrArg planeStrip (mix_one _ _)).trans (Category.id_comp _).symm)
  target' := markedHom_ext fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [unitInterval.symm_one]
    exact congrArg (fun m => (Sum.inr ⟨(0 : Fin 1), m⟩ :
        Fam.Component (markedOne plane).fam (markedOne plane).fam (0 : Fin 1)))
      (((congrArg planeStrip (mix_zero _ _)).trans
        (congrArg unmarkedFunctor.map Surface.planeProd_id)).trans (unmarkedFunctor.map_id _))

end FactorizationHomology.Bridge

end
