/-
Two planes beside two discs, attached along a collar one after the other.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.CollarAssociator
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.CollarBeside
import Canon.FactorizationHomology.MarkedSurface

/-!
# Two planes beside two discs

Two planes go to the two discs beside a surface.  Multiplying these discs beside the surface is
multiplying them, attaching the first of them beside the surface gives the joined plane beside a
disc, and the isotopy of the associativity of the attachment gives, preceded by the halves of a
disc, a tame path of pairs of planes of the surface.

## Main definitions

* `FactorizationHomology.Bridge.twiceDiscs`: two planes to the two discs.
* `FactorizationHomology.Bridge.tameAssocPath`: the tame path of the associativity.

## Main results

* `withTwoDisks_hom_ext`, `attachMulHom_comp_memberHom_one`.
* `twiceDiscs_attachMulHom`, `twiceDiscs_attachLeftHom`.
-/

open CategoryTheory Topology InfinityCat InfinityCat.OperadicNerve
open Canon (DiscConfiguration swapFirst)

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open Disk2Op Mfld2Op

variable (S : Surface.{w + 1} false)

/-- Multiplying two discs beside a surface keeps the surface. -/
theorem attachMulHom_comp_memberHom_zero :
    attachMulHom S ≫ Fam.memberHom (withDisk S) 0 = Fam.memberHom (withTwoDisks S) 0 := by
  refine Subtype.ext (funext fun i => ?_)
  refine (Fam.comp_apply _ _ i).trans ?_
  match i with
  | 0 =>
    refine (Fam.compComponent_inr_of_eq_inr _ (Fam.memberHom_apply_self (withDisk S) 0)).trans ?_
    refine Eq.trans ?_ (Fam.memberHom_apply_self (withTwoDisks S) 0).symm
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Category.comp_id _)))
  | 1 =>
    refine (Fam.compComponent_inr_of_eq_inl _
      (Fam.memberHom_apply_of_ne (withDisk S) (show (1 : Fin 2) ≠ 0 by decide))).trans ?_
    exact (Fam.memberHom_apply_of_ne (withTwoDisks S) (show (1 : Fin 3) ≠ 0 by decide)).symm
  | 2 =>
    refine (Fam.compComponent_inr_of_eq_inl _
      (Fam.memberHom_apply_of_ne (withDisk S) (show (1 : Fin 2) ≠ 0 by decide))).trans ?_
    exact (Fam.memberHom_apply_of_ne (withTwoDisks S) (show (2 : Fin 3) ≠ 0 by decide)).symm

/-- Keeping the first disc is forgetting the surface and keeping the first plane. -/
theorem forgetFirstHom_comp_planeProj_zero :
    forgetFirstHom S ≫ planeProj 0 = Fam.memberHom (withTwoDisks S) 1 := by
  refine Subtype.ext (funext fun i => ?_)
  refine (Fam.comp_apply _ _ i).trans ?_
  match i with
  | 0 => exact (Fam.memberHom_apply_of_ne (withTwoDisks S) (show (0 : Fin 3) ≠ 1 by decide)).symm
  | 1 =>
    refine (Fam.compComponent_inr_of_eq_inr _ (pickComponent_apply
      (σ := fun _ : Fin 1 => (0 : Fin 2)) (Function.injective_of_subsingleton _) 0)).trans ?_
    refine Eq.trans ?_ (Fam.memberHom_apply_self (withTwoDisks S) 1).symm
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Category.id_comp _)))
  | 2 =>
    refine (Fam.compComponent_inr_of_eq_inl _
      (pickComponent_eq_inl (σ := fun _ : Fin 1 => (0 : Fin 2)) fun _ => (show (0 : Fin 2) ≠ 1 by decide))).trans ?_
    exact (Fam.memberHom_apply_of_ne (withTwoDisks S) (show (2 : Fin 3) ≠ 1 by decide)).symm

/-- Keeping the second disc is forgetting the surface and keeping the second plane. -/
theorem forgetFirstHom_comp_planeProj_one :
    forgetFirstHom S ≫ planeProj 1 = Fam.memberHom (withTwoDisks S) 2 := by
  refine Subtype.ext (funext fun i => ?_)
  refine (Fam.comp_apply _ _ i).trans ?_
  match i with
  | 0 => exact (Fam.memberHom_apply_of_ne (withTwoDisks S) (show (0 : Fin 3) ≠ 2 by decide)).symm
  | 2 =>
    refine (Fam.compComponent_inr_of_eq_inr _ (pickComponent_apply
      (σ := fun _ : Fin 1 => (1 : Fin 2)) (Function.injective_of_subsingleton _) 0)).trans ?_
    refine Eq.trans ?_ (Fam.memberHom_apply_self (withTwoDisks S) 2).symm
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Category.id_comp _)))
  | 1 =>
    refine (Fam.compComponent_inr_of_eq_inl _
      (pickComponent_eq_inl (σ := fun _ : Fin 1 => (1 : Fin 2)) fun _ => (show (1 : Fin 2) ≠ 0 by decide))).trans ?_
    exact (Fam.memberHom_apply_of_ne (withTwoDisks S) (show (1 : Fin 3) ≠ 2 by decide)).symm

variable {S}

/-- A morphism to a surface beside two discs is given by the surface and the two discs. -/
theorem withTwoDisks_hom_ext
    {X : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)}
    (f g : X ⟶ withTwoDisks S)
    (h₀ : f ≫ attachMulHom S ≫ Fam.memberHom (withDisk S) 0 =
      g ≫ attachMulHom S ≫ Fam.memberHom (withDisk S) 0)
    (h₁ : f ≫ forgetFirstHom S = g ≫ forgetFirstHom S) : f = g := by
  rw [attachMulHom_comp_memberHom_zero] at h₀
  refine Fam.hom_ext_memberHom f g fun j => ?_
  match j with
  | 0 => exact h₀
  | 1 =>
    exact (congrArg (f ≫ ·) (forgetFirstHom_comp_planeProj_zero S).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ planeProj _) h₁).trans
        ((Category.assoc _ _ _).trans
          (congrArg (g ≫ ·) (forgetFirstHom_comp_planeProj_zero S)))))
  | 2 =>
    exact (congrArg (f ≫ ·) (forgetFirstHom_comp_planeProj_one S).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ planeProj _) h₁).trans
        ((Category.assoc _ _ _).trans
          (congrArg (g ≫ ·) (forgetFirstHom_comp_planeProj_one S)))))

variable (S)

/-- Multiplying two discs beside a surface and forgetting it is multiplying them. -/
theorem attachMulHom_comp_memberHom_one :
    attachMulHom S ≫ Fam.memberHom (withDisk S) 1 = forgetFirstHom S ≫ mulMap.toHom := by
  refine Subtype.ext (funext fun i => ?_)
  refine (Fam.comp_apply _ _ i).trans (Eq.trans ?_ (Fam.comp_apply _ _ i).symm)
  fin_cases i
  · exact Fam.compComponent_inr_of_eq_inl _
      (Fam.memberHom_apply_of_ne (withDisk S) (show (0 : Fin 2) ≠ 1 by decide))
  all_goals
    refine (Fam.compComponent_inr_of_eq_inr _ (Fam.memberHom_apply_self (withDisk S) 1)).trans ?_
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The components of two planes to the two discs. -/
def twiceComponent : ∀ i : Fin 2, Surface.plane.{w + 1} false ⟶ (withTwoDisks S).2 (![1, 2] i)
  | 0 => 𝟙 _
  | 1 => 𝟙 _

theorem twiceComponent_ne (i i' : Fin 2) (h : i < i')
    (x x' : (Surface.forget.{w + 1} false).obj (Surface.plane.{w + 1} false)) :
    (⟨![1, 2] i, (Surface.forget false).map (twiceComponent S i) x⟩ :
      Σ j, (Surface.forget false).obj ((withTwoDisks S).2 j)) ≠
        ⟨![1, 2] i', (Surface.forget false).map (twiceComponent S i') x'⟩ := by
  fin_cases i <;> fin_cases i'
  all_goals first
    | exact absurd h (by decide)
    | exact Fam.sigma_mk_ne_of_fst (show (1 : Fin 3) ≠ 2 by decide) _ _

/-- Two planes to the two discs beside a surface. -/
def twiceDiscs : planes.{w + 1} 2 ⟶ withTwoDisks S :=
  Fam.Hom.ofIndexed ![1, 2] (twiceComponent S) (fun _ => Surface.injective_forget_false_map _)
    (twiceComponent_ne S)

/-- Forgetting the surface gives the two planes. -/
theorem twiceDiscs_forgetFirstHom : twiceDiscs S ≫ forgetFirstHom S = 𝟙 _ := by
  refine Subtype.ext (funext fun i => ?_)
  refine (Fam.comp_apply _ _ i).trans ?_
  fin_cases i
  all_goals
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Category.id_comp _)))

variable {S} (g : TamePlanes S 0)

/-- Forgetting the discs keeps nothing. -/
theorem twiceDiscs_fst :
    twiceDiscs S ≫ attachMulHom S ≫ Fam.memberHom (withDisk S) 0 =
      pick Fin.elim0 ≫ g.planes.toHom := by
  rw [attachMulHom_comp_memberHom_zero]
  refine Subtype.ext (funext fun i => ?_)
  refine (Fam.comp_apply _ _ i).trans (Eq.trans ?_ (Fam.comp_apply _ _ i).symm)
  refine Eq.trans ?_ (congrArg (Fam.compComponent · _)
    (pickComponent_eq_inl (σ := (Fin.elim0 : Fin 0 → Fin 2)) fun j => j.elim0).symm)
  match (i : Fin 2) with
  | 0 =>
    exact Fam.compComponent_inr_of_eq_inl _
      (Fam.memberHom_apply_of_ne (withTwoDisks S) (show (1 : Fin 3) ≠ 0 by decide))
  | 1 =>
    exact Fam.compComponent_inr_of_eq_inl _
      (Fam.memberHom_apply_of_ne (withTwoDisks S) (show (2 : Fin 3) ≠ 0 by decide))

/-- Multiplying the two discs is multiplying the planes beside no others. -/
theorem twiceDiscs_attachMulHom :
    twiceDiscs S ≫ attachMulHom S = mulMap.toHom ≫ besideDisc S 0 g := by
  refine Fam.hom_ext_memberHom _ _ fun j => ?_
  fin_cases j
  · refine (Category.assoc _ _ _).trans ((twiceDiscs_fst g).trans (Eq.symm ?_))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (besideDisc_fst g)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.planes.toHom) ?_)
    exact hom_ext_planeProj fun i => i.elim0
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (attachMulHom_comp_memberHom_one S)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mulMap.toHom)
      (twiceDiscs_forgetFirstHom S)).trans (Category.id_comp _))).trans (Eq.symm ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((besideDisc_snd g).trans
      planeProj_zero)).trans (Category.comp_id _))

variable (c : Surface.plane.{w + 1} false ⟶ S) (hc : Surface.IsProperAtEnd c)

/-- Attaching the first disc gives the attached plane beside a disc. -/
theorem twiceDiscs_attachLeftHom :
    twiceDiscs S ≫ attachLeftHom c hc =
      pick (swapFirst 0).symm ≫ besideDisc S 1 (TamePlanes.attach c hc 0 g) := by
  refine Subtype.ext (funext fun i => ?_)
  refine (Fam.comp_apply _ _ i).trans (Eq.trans ?_ (Fam.comp_apply _ _ i).symm)
  fin_cases i
  · refine Eq.trans ?_ (congrArg (Fam.compComponent · _) (pickComponent_apply
      (σ := (swapFirst 0).symm) (Equiv.injective _) 1)).symm
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq rfl))
  · refine Eq.trans ?_ (congrArg (Fam.compComponent · _) (pickComponent_apply
      (σ := (swapFirst 0).symm) (Equiv.injective _) 0)).symm
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq rfl))

/-! ### The path -/

/-- The strips of the associativity isotopy in one plane. -/
def assocStrips (t : unitInterval) : PlanesEmbedding 2 1 :=
  strips (fun _ => 0) (fun i => IncreasingMap.mix t
      (![IncreasingMap.negExp.comp IncreasingMap.beyond,
        IncreasingMap.exp.comp IncreasingMap.beyond] i)
      (![IncreasingMap.beyond.comp IncreasingMap.squeeze, IncreasingMap.beyond] i))
    fun i i' h _ x y => by
      fin_cases i <;> fin_cases i'
      all_goals first
        | exact absurd h (by decide)
        | exact ((attachAssoc_lt t x y).2).ne

theorem isTame_assocStrips : IsTame assocStrips :=
  isTame_strips_mix _ _ _ continuous_id _

/-- The collar as one plane. -/
def collarPlane : TamePlanes S 1 :=
  ⟨⟨fun _ => c, fun _ _ h => absurd (Subsingleton.elim _ _) h⟩⟩

/-- The planes of the associativity isotopy are strips in the collar. -/
theorem precomp_assocStrips (t : unitInterval) :
    ((collarPlane c).precomp (assocStrips t)).planes = assocPlanesAt c t := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> rfl

include hc in
/-- The plane attached to no plane is the attached plane. -/
theorem planes_attach_zero :
    (TamePlanes.attach c hc 0 g).planes = attachedPlane c := by
  refine Subtype.ext (funext fun i => ?_)
  obtain rfl : i = 0 := Fin.eq_zero i
  rfl

/-- At the end the two planes are the attached plane and its pushed copy, exchanged. -/
theorem assocPlanesAt_one :
    assocPlanesAt c 1 = ((TamePlanes.attach c hc 1 (TamePlanes.attach c hc 0 g)).precomp
      (spreadConfig (DiscConfiguration.relabel (swapFirst 0)))).planes := by
  rw [spreadConfig_relabel_swapFirst]
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · change Surface.planeProd (IncreasingMap.mix 1 _ _) IncreasingMap.id ≫ c =
      Surface.planeProd IncreasingMap.id IncreasingMap.id ≫
        (Surface.planeProd IncreasingMap.beyond IncreasingMap.id ≫ c) ≫
          Surface.push c hc IncreasingMap.squeeze IncreasingMap.fixesNonpos_squeeze
    rw [Surface.planeProd_id, Category.id_comp, Category.assoc, Surface.comp_push,
      ← Category.assoc, Surface.planeProd_comp, IncreasingMap.id_comp, IncreasingMap.mix_one]
  · change Surface.planeProd (IncreasingMap.mix 1 _ _) IncreasingMap.id ≫ c =
      Surface.planeProd IncreasingMap.id IncreasingMap.id ≫
        Surface.planeProd IncreasingMap.beyond IncreasingMap.id ≫ c
    rw [Surface.planeProd_id, Category.id_comp, IncreasingMap.mix_one]

/-- The tame path from the halves of the attached plane to its halves by half-planes. -/
def tamePairPath :
    Path ((TamePlanes.attach c hc 0 g).precomp (spreadConfig (DiscConfiguration.pair 0)))
      ((TamePlanes.attach c hc 0 g).precomp mulMap) where
  toFun t := (TamePlanes.attach c hc 0 g).precomp (pairFamily t)
  continuous_toFun := TamePlanes.continuous_precomp continuous_const isTame_pairFamily
  source' := by rw [pairFamily_zero]
  target' := by rw [pairFamily_one]

/-- The tame path of the planes of the associativity isotopy. -/
def tameAssocPlanes :
    Path ((TamePlanes.attach c hc 0 g).precomp mulMap)
      ((TamePlanes.attach c hc 1 (TamePlanes.attach c hc 0 g)).precomp
        (spreadConfig (DiscConfiguration.relabel (swapFirst 0)))) where
  toFun t := (collarPlane c).precomp (assocStrips t)
  continuous_toFun := TamePlanes.continuous_precomp continuous_const isTame_assocStrips
  source' := TamePlanes.ext ((precomp_assocStrips c 0).trans ((assocPlanesAt_zero c).trans
    (congrArg (·.precomp mulMap) (planes_attach_zero g c hc).symm)))
  target' := TamePlanes.ext ((precomp_assocStrips c 1).trans (assocPlanesAt_one g c hc))

/-- From the halves of the attached plane to the attached plane and its pushed copy, through the
isotopy of the associativity. -/
def tameAssocPath :
    Path ((TamePlanes.attach c hc 0 g).precomp (spreadConfig (DiscConfiguration.pair 0)))
      ((TamePlanes.attach c hc 1 (TamePlanes.attach c hc 0 g)).precomp
        (spreadConfig (DiscConfiguration.relabel (swapFirst 0)))) :=
  (tamePairPath g c hc).trans (tameAssocPlanes g c hc)

/-- Two planes to the discs, along the isotopy of the associativity, are its planes. -/
theorem twiceDiscs_attachAssocPath (t : unitInterval) :
    twiceDiscs S ≫ attachAssocPath c hc t = (tameAssocPlanes g c hc t).planes.toHom := by
  refine Eq.trans ?_ (congrArg PlanesInto.toHom (precomp_assocStrips c t)).symm
  refine Subtype.ext (funext fun i => ?_)
  refine (Fam.comp_apply _ _ i).trans ?_
  fin_cases i
  all_goals
    refine (Fam.compComponent_inr_of_eq_inr _ rfl).trans ?_
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Category.id_comp _)))

end FactorizationHomology.Bridge

end
