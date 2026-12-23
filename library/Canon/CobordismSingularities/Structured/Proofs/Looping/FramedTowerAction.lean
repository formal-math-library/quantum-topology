import Canon.CobordismSingularities.Proofs.Looping.FramedTower
import Canon.CobordismSingularities.Proofs.Looping.SuspensionAction
import Canon.CobordismSingularities.Structured.Proofs.Collar.PointEquivariance
import Canon.CobordismSingularities.Structured.Proofs.Looping.OrthogonalSimplices
import Canon.Lemmas.HigherCat.Equivariant

/-!
# The orthogonal group along the tower of the framed bordisms

A homomorphism `O(d) → O(n)` lets `O(d)` rotate framings, hence act on the iterated suspension of
the framed bordisms of dimension `n`.  Thickening keeps the values, so it is equivariant.  Along
`g ↦ diag(g, 1)` the map of the thickened bordisms to the datum below that of the point is
equivariant too, `O(d)` rotating there all strata by `diag(g, 1)`.

## Main definitions

* `CobordismSingularities.Looping.framedModObj ρ N X`: the action on framed bordisms.
* `CobordismSingularities.Looping.pointBelowModObj hc h X`: that on the datum below the point.

## Main results

* `CobordismSingularities.Looping.isModHom_thickenTower_app`
* `CobordismSingularities.Looping.isModHom_pointBelowTower_app`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismSingularities.Collar (pointBelowHom blockMatrix)

noncomputable section

namespace CobordismSingularities.Looping

variable {d n : ℕ}

/-- The action on framed bordisms through a homomorphism to the group of their dimension. -/
abbrev framedModObj (ρ : Matrix.orthogonalGroup (Fin d) ℝ →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    (N : ℕ) (X : Local.Index N) :
    ModObj (orthSimplices d) ((Functor.uncurry.obj (PBordFrGamma n N)).obj X) :=
  ((Mod.comap (extSing.map ρ)).obj (((PBordFrGamma.mod n N).obj X.1).obj X.2)).mod

/-- The iterated thickening of framed bordisms. -/
abbrev thickenTowerFr (n d₀ i : ℕ) : (iterSusp i).obj (Functor.uncurry.obj (PBordFrGamma n d₀)) ⟶
    Functor.uncurry.obj (PBordFrGamma n (d₀ + i)) :=
  thickenTower (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d₀ i

variable (ρ : Matrix.orthogonalGroup (Fin d) ℝ →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)

/-- The structure maps are equivariant. -/
theorem isModHom_framed_map (N : ℕ) {X X' : Local.Index N} (f : X ⟶ X') :
    letI := framedModObj ρ N X
    letI := framedModObj ρ N X'
    IsModHom (orthSimplices d) ((Functor.uncurry.obj (PBordFrGamma n N)).map f) := by
  let _ := framedModObj ρ N X
  let _ := framedModObj ρ N X'
  refine (isModHom_iff_smulApp _ _ _ _).2 fun L g p ↦ ?_
  exact (congrArg (StableStrTuple.reindex fun i => (f.2.unop i).toOrderHom)
    (StableStrTuple.rotate_gamma (k := fun i => (X.2.unop i).len) (m := X.1)
      (ρ.toContinuousMap.comp g) f.1.hom.toFun p)).trans
    (StableStrTuple.rotate_reindex (ρ.toContinuousMap.comp g) _ _)

/-- The thickening is equivariant. -/
theorem isModHom_thickenSusp_app (N : ℕ) (X : Local.Index (N + 1)) :
    letI := framedModObj ρ N
    haveI := fun (Y Y' : Local.Index N) (f : Y ⟶ Y') ↦ isModHom_framed_map ρ N f
    letI := suspModObj (orthSimplices d) (Functor.uncurry.obj (PBordFrGamma n N)) X
    letI := framedModObj ρ (N + 1) X
    IsModHom (orthSimplices d) ((thickenSuspFr n N).app X) := by
  let _ := framedModObj ρ N
  have _ := fun (Y Y' : Local.Index N) (f : Y ⟶ Y') ↦ isModHom_framed_map ρ N f
  let _ := suspModObj (orthSimplices d) (Functor.uncurry.obj (PBordFrGamma n N)) X
  let _ := framedModObj ρ (N + 1) X
  refine (isModHom_iff_smulApp _ _ _ _).2 fun L g
    (p : HeadPair (Functor.uncurry.obj (PBordFrGamma n N)) X L) ↦ ?_
  exact thickenHead_rotate (k := fun i => (X.2.unop i).len) (q := X.1) (l := L.unop.len)
    (ρ.toContinuousMap.comp g) p.1.1.toOrderHom p.1.2

/-- **The iterated thickening is equivariant.** -/
theorem isModHom_thickenTower_app (d₀ i : ℕ) (X : Local.Index (d₀ + i)) :
    letI := framedModObj ρ d₀
    haveI := fun (Y Y' : Local.Index d₀) (f : Y ⟶ Y') ↦ isModHom_framed_map ρ d₀ f
    letI := iterSuspModObj (orthSimplices d) (Functor.uncurry.obj (PBordFrGamma n d₀)) i X
    letI := framedModObj ρ (d₀ + i) X
    IsModHom (orthSimplices d) ((thickenTowerFr n d₀ i).app X) := by
  let _ := framedModObj ρ d₀
  have _ := fun (Y Y' : Local.Index d₀) (f : Y ⟶ Y') ↦ isModHom_framed_map ρ d₀ f
  induction i with
  | zero =>
    let _ := framedModObj ρ (d₀ + 0) X
    let _ := iterSuspModObj (orthSimplices d) (Functor.uncurry.obj (PBordFrGamma n d₀)) 0 X
    exact (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ ↦ rfl
  | succ i ih =>
    let A := (iterSusp i).obj (Functor.uncurry.obj (PBordFrGamma n d₀))
    let B := Functor.uncurry.obj (PBordFrGamma n (d₀ + i))
    let _ : ∀ Y, ModObj (orthSimplices d) (A.obj Y) := iterSuspModObj (orthSimplices d) _ i
    let _ : ∀ Y, ModObj (orthSimplices d) (B.obj Y) := framedModObj ρ (d₀ + i)
    have _ : ∀ (Y Y' : Local.Index (d₀ + i)) (f : Y ⟶ Y'), IsModHom (orthSimplices d) (A.map f) :=
      fun _ _ f ↦ isModHom_iterSusp_obj_map _ i f
    have _ : ∀ (Y Y' : Local.Index (d₀ + i)) (f : Y ⟶ Y'), IsModHom (orthSimplices d) (B.map f) :=
      fun _ _ f ↦ isModHom_framed_map ρ (d₀ + i) f
    let T : A ⟶ B := thickenTowerFr n d₀ i
    have _ : ∀ Y, IsModHom (orthSimplices d) (T.app Y) := ih
    let _ := suspModObj (orthSimplices d) A X
    let _ := suspModObj (orthSimplices d) B X
    let _ := framedModObj ρ (d₀ + i + 1) X
    have _ := isModHom_arrowSusp_map_app (orthSimplices d) T X
    have _ : IsModHom (orthSimplices d) ((thickenSuspFr n (d₀ + i)).app X) :=
      isModHom_thickenSusp_app ρ (d₀ + i) X
    exact (inferInstance :
      IsModHom (orthSimplices d) (((arrowSusp (d₀ + i)).map T).app X ≫ (thickenSuspFr n
          (d₀ + i)).app X))

/-! ### The datum below that of the point -/

variable {N c : ℕ}

/-- `diag(g, 1)` with no coordinate kept is `g`. -/
theorem blockMatrix_self (h : d ≤ d) (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    blockMatrix h g = g := by
  refine Subtype.ext (Matrix.ext fun p q => ?_)
  rw [Collar.blockMatrix_apply, dif_pos ⟨p.isLt, q.isLt⟩]

/-- The action of `O(d)`, `d ≤ N - (c + 1)`, on the bordisms of the datum below that of the point
of codimension `c + 1`. -/
abbrev pointBelowModObj (hc : c + 1 ≤ N) (h : d ≤ N - (c + 1)) (X : Local.Index N) :
    ModObj (orthSimplices d) ((Functor.uncurry.obj (Collar.pointDatum N c hc).below.bord).obj X) :=
  ((Mod.comap (extSing.map (blockMatrix h))).obj
    (((Collar.pointBelowMod N c hc).obj X.1).obj X.2)).mod

/-- The thickened framed bordisms go equivariantly to the datum below that of the point. -/
theorem isModHom_eqToHom_pointBelowHom (hc : c + 1 ≤ N) (e : d = N - (c + 1))
    (he : Functor.uncurry.obj (PBordFrGamma (d + 1) N) =
      Functor.uncurry.obj (PBordFrGamma (N - (c + 1) + 1) N)) (X : Local.Index N) :
    letI := framedModObj (blockInclusion d) N X
    letI := pointBelowModObj hc e.le X
    IsModHom (orthSimplices d) ((eqToHom he ≫ pointBelowHom hc).app X) := by
  subst e
  let _ := framedModObj (blockInclusion (N - (c + 1))) N X
  let _ := pointBelowModObj hc (le_refl _) X
  rw [eqToHom_refl, Category.id_comp]
  refine (isModHom_iff_smulApp _ _ _ _).2 fun L g p ↦ ?_
  let _ := Collar.framedRotationModObj (N - (c + 1)) N X
  let _ := Collar.shapeModObj (Collar.isRotationStableGraphs_pointBelow hc) X
  refine ((isModHom_iff_smulApp _ _ _ _).1 (Collar.pointBelowHomIsModHom hc X) L g p).trans ?_
  exact congrArg (fun γ => Collar.rotateShapeTuple (Collar.isRotationStableGraphs_pointBelow hc) γ
    (((pointBelowHom hc).app X).app L p)) (ContinuousMap.ext fun s => (blockMatrix_self _ _).symm)

/-- **The suspended framed bordisms go equivariantly to the datum below that of the point.** -/
theorem isModHom_pointBelowTower_app (m k : ℕ) (X : Local.Index (m + 1 + k)) :
    letI := framedModObj (blockInclusion m) (m + 1)
    haveI := fun (Y Y' : Local.Index (m + 1)) (f : Y ⟶ Y') ↦
      isModHom_framed_map (blockInclusion m) (m + 1) f
    letI := iterSuspModObj (orthSimplices m) (Functor.uncurry.obj (PBordFrGamma (m + 1)
        (m + 1))) k X
    letI := pointBelowModObj (show k + 1 ≤ m + 1 + k by omega)
      (show m ≤ m + 1 + k - (k + 1) by omega) X
    IsModHom (orthSimplices m) ((pointBelowTower m k).app X) := by
  let _ := framedModObj (blockInclusion m) (m + 1)
  have _ := fun (Y Y' : Local.Index (m + 1)) (f : Y ⟶ Y') ↦
    isModHom_framed_map (blockInclusion m) (m + 1) f
  let _ := iterSuspModObj (orthSimplices m) (Functor.uncurry.obj (PBordFrGamma (m + 1) (m + 1))) k X
  let _ := framedModObj (blockInclusion m) (m + 1 + k) X
  let _ := pointBelowModObj (show k + 1 ≤ m + 1 + k by omega)
      (show m ≤ m + 1 + k - (k + 1) by omega) X
  have _ := isModHom_thickenTower_app (blockInclusion m) (m + 1) k X
  have e : m = m + 1 + k - (k + 1) := by omega
  have _ := isModHom_eqToHom_pointBelowHom (show k + 1 ≤ m + 1 + k by omega) e
    (congrArg (fun j => Functor.uncurry.obj (PBordFrGamma (j + 1) (m + 1 + k))) e) X
  exact (inferInstance : IsModHom (orthSimplices m) ((thickenTowerFr (m + 1) (m + 1) k).app X ≫
    (eqToHom (congrArg (fun j => Functor.uncurry.obj (PBordFrGamma (j + 1) (m + 1 + k))) e) ≫
      pointBelowHom _).app X))

end CobordismSingularities.Looping

end
