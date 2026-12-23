import Canon.CobordismSingularities.Collar.Proofs.EmptyLink
import Canon.CobordismSingularities.Collar.Proofs.Thicken
import Canon.CobordismSingularities.Proofs.Looping.Cone
import Canon.CobordismSingularities.Proofs.Looping.DualsTarget
import Canon.CobordismSingularities.Proofs.Looping.Geometry.Inverse
import Canon.CobordismSingularities.Proofs.Looping.Shapes
import Canon.CobordismSingularities.Proofs.Looping.Step

/-!
# The wall of the unlooped cone

The wall of the cone of a height is, folded along its first direction, the standard point, so
the targets with duals see it as the framed bordisms of one dimension less.

## Main results

* `CobordismSingularities.Collar.loopMap_wallTuple_coneVertex`: the folded wall of the cone.
* `CobordismSingularities.Collar.isEquivFor_cellNat_coneWall`: the equivalence.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord CobordismLow CobordismLow.Local
open HigherCat hiding toPoint
open CobordismProgram.Retract (IsEquivFor)
open CobordismProgram.Fold (FrGraph frameCoord)
open CobordismSingularities.Test (FrGraph' padValue coneVertex IsConeHeight pathProfile
  pathIntervals curveGraph sum_curveFrame)

noncomputable section

namespace CobordismSingularities.Collar

variable {m d l q : ℕ} {k : Fin (d + 1) → ℕ}

/-- The wall of a thickened graph is the thickened wall. -/
theorem wallOff_thickenGraph (G : Set (FrGraph m d l)) :
    wallOff (thickenGraph '' G) = thickenGraph '' wallOff G := by
  ext w
  constructor
  · rintro ⟨z, hz, hzw⟩
    refine ⟨(((w.1.1.1, z.1.1.2), (w.1.2.1, z.1.2.2)), w.2), ?_, ?_⟩
    · have e : ((((shiftInf 0 w.1.1.1, z.1.1.2), (shiftInf 0 w.1.2.1, z.1.2.2)),
          TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) PUnit.unit (padValue w.2.2)) :
          FrGraph m d l) = z := by
        refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_
        · exact (congrArg (fun u : FrGraph m (d + 1) l => u.1.1.1) hzw).symm
        · exact (congrArg (fun u : FrGraph m (d + 1) l => u.1.2.1) hzw).symm
        · exact (congrArg (fun u : FrGraph m (d + 1) l => u.2) hzw).symm
      show _ ∈ G
      rw [e]
      exact hz
    · refine Prod.ext (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)) rfl
      · exact congrArg (fun u : FrGraph m (d + 1) l => u.1.1.2) hzw
      · exact congrArg (fun u : FrGraph m (d + 1) l => u.1.2.2) hzw
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, rfl⟩

/-- A sequence is zero when, behind a new first entry zero, it vanishes after the first entry. -/
theorem eq_zero_of_shiftInf_eq_extendZero {v : ℕ → ℝ} {a : ℝ}
    (h : shiftInf 0 v = extendZero 1 fun _ => a) : v = 0 := by
  funext p
  simpa [extendZero, shiftInf] using congrFun h (p + 1)

variable {h h' : ℝ → ℝ}

/-- The wall of the cone: the origin of `ℝ^∞` at the middle of the first direction, framed by the
later directions. -/
theorem mem_wallOff_coneVertex (hh : IsConeHeight h h') (w : FrGraph' m (m + 1) 0) :
    w ∈ wallOff ((coneVertex m hh).1.1.2 0) ↔ w.1.1.1 = 0 ∧ w.1.1.2.1 0 = 1 / 2 ∧
      w.1.1.2 ∈ boxFamily (pathIntervals m 0) ∧ w.1.2.1 = 0 ∧
      w.1.2.2 = Fin.cases 0 fun j => w.2.2 j := by
  have hτ : ExtSimplex.stepTime (fun _ : Fin (0 + 1) => (0 : ℝ)) w.1.1.2.2 = 0 := by
    simp [ExtSimplex.stepTime, ExtSimplex.affine]
  have hP : ∀ σ, (pathProfile hh).toFun 0 σ = σ - h σ := fun σ => by simp [pathProfile]
  have hlast : (padValue w.2.2 : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) = 0 := by
    simp [padValue]
  have hcast : ∀ j : Fin m, (padValue w.2.2 : EuclideanSpace ℝ (Fin (m + 1))) j.castSucc =
      w.2.2 j := fun j => by simp [padValue]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, -⟩
    rw [hτ, hP] at h3
    rw [hτ, sum_curveFrame] at h4
    change (0 : ℝ) = 0 + w.1.1.2.1 0 - 1 / 2 - h (0 + w.1.1.2.1 0 - 1 / 2) at h3
    have hσ : 0 + w.1.1.2.1 0 - 1 / 2 = 0 := (hh.position _).resolve_left fun hp => by
      rw [← h3, mul_zero] at hp
      exact lt_irrefl _ hp
    refine ⟨eq_zero_of_shiftInf_eq_extendZero h1, by linarith, h2,
      eq_zero_of_shiftInf_eq_extendZero (congrArg Prod.fst h4 :), ?_⟩
    refine (congrArg Prod.snd h4 :).trans (funext fun i => ?_)
    induction i using Fin.cases with
    | zero =>
      show (padValue w.2.2 : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) * _ * _ = 0
      rw [hlast, zero_mul, zero_mul]
    | succ j => exact hcast j
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hx : shiftInf 0 w.1.1.1 = 0 := by
      rw [h1]
      funext p
      cases p <;> rfl
    have hv : shiftInf 0 w.1.2.1 = 0 := by
      rw [h4]
      funext p
      cases p <;> rfl
    refine ⟨⟨?_, h3, ?_, ?_⟩, le_refl (0 : ℝ)⟩
    · show shiftInf 0 w.1.1.1 = extendZero 1 fun _ => (shiftInf 0 w.1.1.1) 0
      rw [hx]
      funext p
      simp [extendZero]
    · rw [hτ, hP, h2]
      show shiftInf 0 w.1.1.1 0 = _
      simp only [show shiftInf 0 w.1.1.1 0 = (0 : ℝ) from rfl, zero_add, sub_self, hh.zero]
    · rw [hτ, sum_curveFrame]
      refine Prod.ext ?_ ?_
      · show shiftInf 0 w.1.2.1 = extendZero 1 fun _ =>
          (padValue w.2.2 : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) * _ * _
        rw [hv, hlast]
        funext p
        simp [extendZero]
      · refine h5.trans (funext fun i => ?_)
        induction i using Fin.cases with
        | zero =>
          show (0 : ℝ) = (padValue w.2.2 : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) * _ * _
          rw [hlast, zero_mul, zero_mul]
        | succ j => exact (hcast j).symm

/-- The triples of the standard point. -/
theorem mem_point_graph (z : FrGraph' m m 0) : z ∈ (PBordFrGamma.point m).1.2 (0 : Fin 1) ↔
    z.1.1.1 = 0 ∧ z.1.1.2 ∈ boxFamily (fun _ : Fin m => IntSimplex.unitFamily 0 0) ∧
      z.1.2.1 = 0 ∧ z.1.2.2 = fun j => z.2.2 j := by
  have h0 : ∀ v : Fin 0 → ℝ, extendZero 0 v = 0 := fun v => funext fun p => by simp [extendZero]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨h0 q.1.1.1, q.2.1, h0 q.1.2.1, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨(((Fin.elim0 : Fin 0 → ℝ), z.1.1.2), ((Fin.elim0 : Fin 0 → ℝ), z.1.2.2)), h2, ?_⟩, ?_⟩
    · exact (verticalSpace_box (fun _ : Fin m => IntSimplex.unitFamily 0 0)
        ((Fin.elim0, z.1.1.2) : Total 0 m 0) h2).symm ▸ Submodule.mem_top
    · refine Prod.ext (Prod.ext (Prod.ext ((h0 Fin.elim0).trans h1.symm) rfl)
        (Prod.ext ((h0 Fin.elim0).trans h3.symm) rfl)) ?_
      exact TotalSpace.ext rfl (heq_of_eq (congrArg (WithLp.toLp 2) h4))

/-- The wall of the cone as a cell of the framed bordisms of one dimension less. -/
abbrev coneWall (m : ℕ) (hh : IsConeHeight h h') :
    (((PBordFrGamma m (m + 1)).obj (1 : ℕ)).obj
      (op (Looping.arrowOver (zeroIndex m)))) _⦋0⦌ :=
  wallTuple (coneVertex m hh)

/-- **The folded wall of the cone is the point.** -/
theorem loopMap_wallTuple_coneVertex (hh : IsConeHeight h h') :
    ((Looping.loopMap (EuclideanSpace ℝ (Fin m)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin m)))
        0 (le_refl m)).app (Looping.arrowAt (zeroIndex m))).app (op ⦋0⦌) (coneWall m hh) =
      ((Functor.uncurry.obj (PBordFrGamma m m)).map (Looping.cellArrow (zeroIndex m))).app (op ⦋0⦌)
        (PBordFrGamma.point m) := by
  refine Subtype.ext (Prod.ext ?_ (funext fun γ => ?_))
  · rfl
  · change Fin (1 * 1) at γ
    have hγ : finProdFinEquiv.symm γ = ((0 : Fin 1), (0 : Fin 1)) := Subsingleton.elim _ _
    show Looping.foldGraph 0 '' (_ ∩ Looping.gapSet _ _) = _
    have hG : ∀ w : FrGraph' m (m + 1) 0, w ∈ (wallTuple (coneVertex m hh)).1.2
        (finProdFinEquiv.symm γ).2 ↔ w.1.1.1 = 0 ∧ w.1.1.2.1 0 = 1 / 2 ∧
          w.1.1.2 ∈ boxFamily (pathIntervals m 0) ∧ w.1.2.1 = 0 ∧
          w.1.2.2 = Fin.cases 0 fun j => w.2.2 j := fun w => by
      rw [hγ]
      exact mem_wallOff_coneVertex hh w
    have hf : (Looping.cellArrow (zeroIndex m)).1.hom.toFun (1 : Fin 2) = γ.succ := by
      have h := congrArg (fun t : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ) ↦
        (t.hom.toFun (1 : Fin 2)).val) (SegalGamma.oneSmashRightIso.inv_hom_id_app (1 : ℕ))
      refine Fin.ext
        (((SegalGamma.oneSmashRightIso_hom_app_hom_toFun_val 1 _).symm.trans h).trans ?_)
      show 1 = γ.val + 1
      omega
    ext z
    constructor
    · rintro ⟨w, ⟨hw, -⟩, rfl⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := (hG w).1 hw
      have hbox : ((Looping.foldGraph 0 w).1.1.2 : (Fin m → ℝ) × ExtSimplex 0) ∈
          boxFamily (fun _ : Fin m => IntSimplex.unitFamily 0 0) := fun i => h3 i.succ
      refine ⟨Set.mem_iUnion₂.2 ⟨0, hf, (mem_point_graph _).2 ⟨?_, hbox, ?_, ?_⟩⟩, hbox⟩
      · show Looping.insertInf 0 _ w.1.1.1 = 0
        rw [h1, h2, Looping.squash_half]
        funext p
        simp [Looping.insertInf]
      · show Looping.insertInf 0 _ w.1.2.1 = 0
        rw [h4, h5]
        funext p
        simp [Looping.insertInf]
      · show Fin.tail w.1.2.2 = _
        rw [h5]
        rfl
    · rintro ⟨hz, -⟩
      obtain ⟨β, -, hzβ⟩ := Set.mem_iUnion₂.1 hz
      obtain rfl : β = 0 := Subsingleton.elim _ _
      obtain ⟨h1, h2, h3, h4⟩ := (mem_point_graph z).1 hzβ
      let w : FrGraph' m (m + 1) 0 :=
        (((0, (Fin.cons (1 / 2) z.1.1.2.1, z.1.1.2.2)),
          (0, Fin.cases 0 fun j => z.2.2 j)), z.2)
      refine ⟨w, ⟨(hG w).2 ⟨rfl, rfl, fun i => ?_, rfl, rfl⟩, ?_⟩, ?_⟩
      · induction i using Fin.cases with
        | zero =>
          show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
          norm_num
        | succ i => exact h2 i
      · show Looping.Gap (pathIntervals m 0 0) (finProdFinEquiv.symm γ).1 (1 / 2) _
        rw [show (finProdFinEquiv.symm γ).1 = (0 : Fin 1) from congrArg Prod.fst hγ]
        show (1 / 4 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 3 / 4
        norm_num
      · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_)) rfl
        · show Looping.insertInf 0 (Looping.squash (1 / 2)) 0 = z.1.1.1
          rw [h1, Looping.squash_half]
          funext p
          simp [Looping.insertInf]
        · show Looping.insertInf 0 _ 0 = z.1.2.1
          rw [h3]
          funext p
          simp [w, Looping.insertInf]
        · show Fin.tail (Fin.cases 0 fun j => z.2.2 j : Fin (m + 1) → ℝ) = _
          rw [h4]
          rfl

/-- The folding is a weak equivalence at every index, so targets see it as an equivalence. -/
theorem isEquivFor_loopMap {n d : ℕ} (hnd : n ≤ d)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)} (hC : IsTarget C) :
    IsEquivFor C (Looping.loopMap (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) 0 hnd) :=
  .of_isLocal (isLocal_of_levelwise (Looping.isWeakEquivalence_loopMap_app _ _ 0 hnd)) hC

/-- The standard point is seen as the unlooped framed bordisms by the looping of a target with
duals. -/
theorem isEquivFor_cellNat_point_loopTarget {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1)}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor (Looping.loopTarget C) ((UnitPart.looped 0 (zeroIndex m)).cellNat
      (PBordFrGamma.point m) (Looping.isTrivialOn_looped_zero (PBordFrGamma.point m))) := by
  have hC' := Looping.isSymmetricMonoidalComplete_loopTarget hC
  cases m with
  | zero => exact Looping.isEquivFor_cellNat_point_zero hC'
  | succ d =>
    exact Looping.isEquivFor_cellNat_looped_zero (isTarget_of_isSymmetricMonoidalComplete hC') _
      (CobordismProgram.Retract.isEquivFor_pointElement hC' (Looping.hasDuals_loopTarget hC hD))

/-- **The wall of the cone is the framed bordisms of one dimension less**, as closed 1-morphisms,
for targets with duals. -/
theorem isEquivFor_cellNat_coneWall (hh : IsConeHeight h h')
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1)} (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C)
    (hp : (UnitPart.looped 1 (Looping.arrowOver (zeroIndex m))).IsTrivialOn
      (coneWall m hh)) :
    IsEquivFor C ((UnitPart.looped 1 (Looping.arrowOver (zeroIndex m))).cellNat
      (coneWall m hh) hp) := by
  revert hp
  rw [← Looping.extendPart_looped 0 (zeroIndex m)]
  intro hp
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  exact Looping.isEquivFor_cellNat_of_looped hT
    (isTarget_of_isSymmetricMonoidalComplete (Looping.isSymmetricMonoidalComplete_loopTarget hC))
    (Looping.shapeMap _) (Looping.isEquivFor_shapeMap _ hT)
    (Looping.shapeMap_app_top _) _ (isEquivFor_loopMap le_rfl hT)
    (coneWall m hh) hp (PBordFrGamma.point m) _ (loopMap_wallTuple_coneVertex hh)
    (isEquivFor_cellNat_point_loopTarget hC hD)

end CobordismSingularities.Collar
