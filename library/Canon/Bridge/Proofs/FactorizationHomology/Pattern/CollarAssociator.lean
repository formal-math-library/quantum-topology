/-
The isotopy of attaching two planes one after the other, as a path of discs of the glued pieces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.JointPath
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Pair

/-!
# Two planes attached along a collar

The two planes of the associativity isotopy of the attachments, preceded by the axial family from
the two round halves to the two half-planes, form a path of planes from the halves of the attached
plane to the attached plane and its pushed copy.  At the collar of a gluing pattern all its stages
run along the axis, so their discs are steady pairs.

## Main definitions

* `FactorizationHomology.Bridge.attachedPlane`: the plane attached along a collar.
* `FactorizationHomology.Bridge.attachPairPath`: from its two halves to its two half-planes.
* `FactorizationHomology.Bridge.attachAssocPlanes`: the planes of the associativity isotopy.
* `FactorizationHomology.Bridge.collarAssocPath`: the path of discs at a gluing pattern.

## Main results

* `FactorizationHomology.Bridge.isSteady_collarAssocPath`.
-/

open Set Topology CategoryTheory
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open IncreasingMap Disk2Op

section Collar

variable {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)

/-- The plane attached along a collar. -/
def attachedPlane : PlanesInto S 1 :=
  ⟨fun _ => Surface.planeProd beyond IncreasingMap.id ≫ c,
    fun _ _ h => absurd (Subsingleton.elim _ _) h⟩

/-- The components of the two planes of the associativity isotopy at a time. -/
def assocComponent (t : I) : Fin 2 → (Surface.plane.{u} false ⟶ S) :=
  ![Surface.planeProd (mix t (negExp.comp beyond) (beyond.comp IncreasingMap.squeeze))
      IncreasingMap.id ≫ c,
    Surface.planeProd (mix t (exp.comp beyond) beyond) IncreasingMap.id ≫ c]

theorem pairwise_assocComponent (t : I) :
    Pairwise (Function.onFun Disjoint fun i =>
      range (Surface.Hom.toContinuousMap (assocComponent c t i))) := by
  have h : Disjoint (range (Surface.Hom.toContinuousMap (assocComponent c t 0)))
      (range (Surface.Hom.toContinuousMap (assocComponent c t 1))) := by
    rw [disjoint_range_iff]
    exact Surface.forget_map_planeProd_comp_ne c fun x y => ((Mfld2Op.attachAssoc_lt t x y).2).ne
  intro i j hij
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, h, h.symm, absurd rfl hij]

/-- The two planes of the associativity isotopy at a time. -/
def assocPlanesAt (t : I) : PlanesInto S 2 :=
  ⟨assocComponent c t, pairwise_assocComponent c t⟩

theorem continuous_assocPlanesAt : Continuous fun t => assocPlanesAt c t := by
  refine (continuous_pi fun i => ?_).subtype_mk _
  fin_cases i <;> exact Mfld2Op.continuous_planeProd_mix_comp c _ _

/-- At the start they are the two half-planes of the attached plane. -/
theorem assocPlanesAt_zero : assocPlanesAt c 0 = (attachedPlane c).precomp mulMap := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · change Surface.planeProd (mix 0 _ _) IncreasingMap.id ≫ c =
      Surface.planeProd negExp IncreasingMap.id ≫
        Surface.planeProd beyond IncreasingMap.id ≫ c
    rw [mix_zero, ← Category.assoc, Surface.planeProd_comp, IncreasingMap.id_comp]
  · change Surface.planeProd (mix 0 _ _) IncreasingMap.id ≫ c =
      Surface.planeProd exp IncreasingMap.id ≫ Surface.planeProd beyond IncreasingMap.id ≫ c
    rw [mix_zero, ← Category.assoc, Surface.planeProd_comp, IncreasingMap.id_comp]

/-- The path of the two planes of the associativity isotopy. -/
def attachAssocPlanes : Path ((attachedPlane c).precomp mulMap) (assocPlanesAt c 1) where
  toFun := assocPlanesAt c
  continuous_toFun := continuous_assocPlanesAt c
  source' := assocPlanesAt_zero c
  target' := rfl

/-- The path from the two halves of the attached plane to its two half-planes. -/
def attachPairPath : Path
    ((attachedPlane c).precomp (spreadConfig (Canon.DiscConfiguration.pair 0)))
    ((attachedPlane c).precomp mulMap) where
  toFun t := (attachedPlane c).precomp (pairFamily t)
  continuous_toFun := (attachedPlane c).continuous_precomp pairFamily (fun _ => 0)
    (fun _ => funext fun _ => Subsingleton.elim _ _) fun i => by
      refine (planeCoords.continuous.comp ((isTame_pairFamily.continuous_map i).comp
        (continuous_fst.prodMk (planeCoords.symm.continuous.comp continuous_snd)))).congr
          fun q => ?_
      simp [complexMap]
  source' := congrArg (attachedPlane c).precomp pairFamily_zero
  target' := congrArg (attachedPlane c).precomp pairFamily_one

/-- A product in a collar keeps the axis. -/
theorem planeProd_comp_axis (a : IncreasingMap) (x : ℝ) :
    Surface.Hom.toContinuousMap (Surface.planeProd a IncreasingMap.id ≫ c)
        (ModelDisk.ofPlane (planePoint (x : ℂ))) =
      Surface.Hom.toContinuousMap c (ModelDisk.ofPlane (planePoint (a x : ℂ))) := by
  rw [Surface.Hom.toContinuousMap_comp]
  refine congrArg (Surface.Hom.toContinuousMap c)
    ((ModelDisk.ofPlane_toPlane _).symm.trans (congrArg ModelDisk.ofPlane ?_))
  refine (Surface.toPlane_forget_map_planeProd _ _ _).trans (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [planePoint_zero, planePoint_one, PlaneMap.prod_apply_zero,
    PlaneMap.prod_apply_one, ModelDisk.toPlane_ofPlane]

theorem attachPairPath_axis (t : I) (i : Fin 2) (x : ℝ) : ∃ y : ℝ,
    Surface.Hom.toContinuousMap ((attachPairPath c t).1 i)
        (ModelDisk.ofPlane (planePoint (x : ℂ))) =
      Surface.Hom.toContinuousMap c (ModelDisk.ofPlane (planePoint (y : ℂ))) := by
  have e : (pairFamily t).map i (planePoint (x : ℂ)) =
      planePoint ((complexMap (pairFamily t) i x).re : ℂ) := by
    rw [(isAxial_pairFamily t).ofReal_re]
    exact (planeCoords.apply_symm_apply _).symm
  refine ⟨beyond (complexMap (pairFamily t) i x).re, ?_⟩
  refine (PlanesInto.precomp_apply _ _ _ _).trans ?_
  rw [e]
  exact planeProd_comp_axis c beyond _

theorem assocPlanesAt_axis (t : I) (i : Fin 2) (x : ℝ) : ∃ y : ℝ,
    Surface.Hom.toContinuousMap ((assocPlanesAt c t).1 i)
        (ModelDisk.ofPlane (planePoint (x : ℂ))) =
      Surface.Hom.toContinuousMap c (ModelDisk.ofPlane (planePoint (y : ℂ))) := by
  fin_cases i <;> exact ⟨_, planeProd_comp_axis c _ x⟩

end Collar

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- The disc of the joint of the collar is that of the attached plane. -/
theorem planesDiscs_attachedPlane :
    planesDiscs P 1 (attachedPlane (GluingPattern.collarHom.{u} P)) = (collarJoint P).disc := by
  have e : joinPlanes (GluingPattern.collarHom.{u} P) (GluingPattern.isProperAtEnd_collarHom P)
      ⟨(fun i => i.elim0), fun i => i.elim0⟩ =
      attachedPlane (GluingPattern.collarHom.{u} P) :=
    Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; rfl)
  rw [← e, planesDiscs_joinPlanes]
  exact Canon.DiscEmbeddings.ext fun i z => by rw [Fin.eq_zero i]; rfl

/-- At the end the two planes are the attached plane and its pushed copy, exchanged. -/
theorem assocPlanesAt_collar_one :
    assocPlanesAt (GluingPattern.collarHom.{u} P) 1 =
      (joinPlanes (GluingPattern.collarHom.{u} P) (GluingPattern.isProperAtEnd_collarHom P)
        (attachedPlane (GluingPattern.collarHom.{u} P))).precomp
        (spreadConfig (Canon.DiscConfiguration.relabel (Canon.swapFirst 0))) := by
  rw [spreadConfig_relabel_swapFirst]
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · change Surface.planeProd (mix 1 _ _) IncreasingMap.id ≫ GluingPattern.collarHom.{u} P =
      Surface.planeProd IncreasingMap.id IncreasingMap.id ≫
        (Surface.planeProd beyond IncreasingMap.id ≫ GluingPattern.collarHom.{u} P) ≫
          Surface.push (GluingPattern.collarHom.{u} P) _ IncreasingMap.squeeze fixesNonpos_squeeze
    rw [Surface.planeProd_id, Category.id_comp, Category.assoc, Surface.comp_push,
      ← Category.assoc, Surface.planeProd_comp, IncreasingMap.id_comp, mix_one]
  · change Surface.planeProd (mix 1 _ _) IncreasingMap.id ≫ GluingPattern.collarHom.{u} P =
      Surface.planeProd IncreasingMap.id IncreasingMap.id ≫
        Surface.planeProd beyond IncreasingMap.id ≫ GluingPattern.collarHom.{u} P
    rw [Surface.planeProd_id, Category.id_comp, mix_one]

theorem collarAssocPath_source :
    (Canon.DiscConfiguration.pair 0).precomp (collarJoint P).disc = planesDiscs P 2
      ((attachedPlane (GluingPattern.collarHom.{u} P)).precomp
        (spreadConfig (Canon.DiscConfiguration.pair 0))) := by
  rw [← precomp_planesDiscs, planesDiscs_attachedPlane]

theorem collarAssocPath_target :
    (Canon.DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
        ((collarJoint P).joinEmbedding (collarJoint P).disc) =
      planesDiscs P 2 (assocPlanesAt (GluingPattern.collarHom.{u} P) 1) := by
  rw [assocPlanesAt_collar_one, ← precomp_planesDiscs, planesDiscs_joinPlanes,
    planesDiscs_attachedPlane]

/-- From the two halves of the disc of the collar to the disc and its image, through the planes of
the associativity isotopy. -/
def collarAssocPath :
    Path ((Canon.DiscConfiguration.pair 0).precomp (collarJoint P).disc)
      ((Canon.DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
        ((collarJoint P).joinEmbedding (collarJoint P).disc)) :=
  (((attachPairPath (GluingPattern.collarHom.{u} P)).trans
    (attachAssocPlanes (GluingPattern.collarHom.{u} P))).map
      (planesDiscs P 2).continuous).cast (collarAssocPath_source.{u} P)
        (collarAssocPath_target.{u} P)

/-- The stages of the path are steady pairs. -/
theorem isSteady_collarAssocPath (t : I) :
    IsSteady (ofPattern P) (collarAssocPath.{u} P t) :=
  Canon.forall_path_trans (Q := fun g => IsSteady (ofPattern P) (planesDiscs P 2 g))
    (attachPairPath (GluingPattern.collarHom.{u} P))
    (attachAssocPlanes (GluingPattern.collarHom.{u} P))
    (fun s => isSteady_planesDiscs_of_axis P _ (attachPairPath_axis _ s))
    (fun s => isSteady_planesDiscs_of_axis P _ (assocPlanesAt_axis _ s)) t

end FactorizationHomology.Bridge

end
