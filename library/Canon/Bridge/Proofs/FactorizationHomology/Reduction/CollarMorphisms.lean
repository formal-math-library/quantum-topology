/-
A punctured surface beside the disc of its collar carried to the site of the puncture.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.CollarElements
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CollarSite
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureAttachments
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.UnmarkedReading

/-!
# A surface beside a disc as a pair

A surface without marks beside a disc, seen among the marked surfaces, is the pair of the surface
and the plane. For a punctured surface this carries attaching along the collar to the site of the
puncture, so the action of the collar is attaching at that site.

* `FactorizationHomology.Bridge.unmarkedPart`: the reading at the families without marks.
* `FactorizationHomology.Bridge.withDiskPairHom`: the surface beside a disc as the pair.
* `FactorizationHomology.Bridge.punctureMorphisms`: the morphisms to the site of the puncture.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

variable {k : Type w} [Field k] (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k)

/-- The reading at the families without marks. -/
abbrev unmarkedPart :
    DiskFunctor.{w, w + 1} (fullPart IsFamily.{w}).continuous_comp IsFamily.{w} :=
  (markedReading 𝔾).comap (hC := (fullPart IsFamily.{w}).continuous_comp) unmarkedFamilies
    continuous_unmarkedFamilies_map (fun _ _ => trivial)

/-- Keeping one member of a family without marks is keeping that member. -/
theorem unmarkedFamilies_map_memberHom
    (Z : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false))
    (i : Fin Z.1) :
    unmarkedFamilies.map (Fam.memberHom Z i) = inertTo (unmarkedFamilies.obj Z) i :=
  FamClass.wide_ext ((Subtype.ext (funext fun j => by
    change mapComponent (U' := MarkedPointSurface.forget.{w + 1})
        (hC' := MarkedPointSurface.continuous_comp.{w + 1})
        (hC := Surface.continuous_comp.{w + 1} false) unmarkedFunctor
        ((Fam.memberHom Z i).1 j) = (Fam.memberHom (unmarkedFamilies.obj Z).fam i).1 j
    by_cases hj : j = i
    · subst hj
      exact (congrArg (mapComponent unmarkedFunctor) (Fam.memberHom_apply_self Z j)).trans
        ((congrArg (fun g => (Sum.inr ⟨(0 : Fin 1), g⟩ : Fam.Component (unmarkedFamilies.obj Z).fam
            (Fam.singleObj _ _ ((unmarkedFamilies.obj Z).fam.2 j)) j))
          (unmarkedFunctor.map_id (Z.2 j))).trans
          (Fam.memberHom_apply_self (unmarkedFamilies.obj Z).fam j).symm)
    · exact (congrArg (mapComponent unmarkedFunctor) (Fam.memberHom_apply_of_ne Z hj)).trans
        (Fam.memberHom_apply_of_ne (unmarkedFamilies.obj Z).fam hj).symm)).trans
      (inertTo_val (unmarkedFamilies.obj Z) i).symm)

variable (S' : Surface.{w + 1} false)

/-- The components of the morphism from the surface beside a disc to the pair. -/
def withDiskPairComponent : ∀ i : Fin 2,
    (unmarkedFamilies.obj (Mfld2Op.withDisk S')).fam.2 i ⟶
      (markedPair (unmarked S') plane.{w + 1}).fam.2 i
  | 0 => 𝟙 (unmarked S')
  | 1 => 𝟙 plane

/-- The surface beside a disc, seen without marks, as the pair of the surface and the plane. -/
def withDiskPairHom :
    unmarkedFamilies.obj (Mfld2Op.withDisk S') ⟶ markedPair (unmarked S') plane :=
  ⟨Fam.Hom.ofIndexed (X := (unmarkedFamilies.obj (Mfld2Op.withDisk S')).fam)
      (Y := (markedPair (unmarked S') plane).fam) id (withDiskPairComponent S')
      (fun _ => injective_markedForget_map _)
      fun _ _ h _ _ => Fam.sigma_mk_ne_of_fst h.ne _ _,
    coversMarks_of_marks_eq_empty _ fun j => by fin_cases j <;> rfl⟩

/-- Keeping the surface is keeping the first member of the pair. -/
theorem withDiskPairHom_fst :
    withDiskPairHom S' ≫ inertTo (markedPair (unmarked S') plane) (0 : Fin 2) =
      unmarkedFamilies.map (Fam.memberHom (Mfld2Op.withDisk S') 0) := by
  rw [unmarkedFamilies_map_memberHom]
  refine markedHom_ext fun i => (comp_inertTo_apply _ _ i).trans ?_
  refine Eq.trans ?_ (congrFun (congrArg Subtype.val
    (inertTo_val (unmarkedFamilies.obj (Mfld2Op.withDisk S')) (0 : Fin 2))) i).symm
  fin_cases i
  · exact (comp_member_self (X := unmarkedFamilies.obj (Mfld2Op.withDisk S'))
      (Y := markedPair (unmarked S') plane) (i := (0 : Fin 2)) (j := (0 : Fin 2))
      (𝟙 (unmarked S'))).trans (Fam.memberHom_apply_self
      (unmarkedFamilies.obj (Mfld2Op.withDisk S')).fam (0 : Fin 2)).symm
  · exact (comp_member_ne (X := unmarkedFamilies.obj (Mfld2Op.withDisk S'))
      (Y := markedPair (unmarked S') plane) (i := (1 : Fin 2)) (j := (0 : Fin 2))
      (j' := (1 : Fin 2)) (show (1 : Fin 2) ≠ 0 by decide) (𝟙 plane)).trans
      (Fam.memberHom_apply_of_ne (unmarkedFamilies.obj (Mfld2Op.withDisk S')).fam
        (i := (1 : Fin 2)) (j := (0 : Fin 2))
        (show (1 : Fin 2) ≠ 0 by decide)).symm

/-- Keeping the disc is keeping the second member of the pair. -/
theorem withDiskPairHom_snd :
    withDiskPairHom S' ≫ inertTo (markedPair (unmarked S') plane) (1 : Fin 2) =
      unmarkedFamilies.map (Fam.memberHom (Mfld2Op.withDisk S') 1) := by
  rw [unmarkedFamilies_map_memberHom]
  refine markedHom_ext fun i => (comp_inertTo_apply _ _ i).trans ?_
  refine Eq.trans ?_ (congrFun (congrArg Subtype.val
    (inertTo_val (unmarkedFamilies.obj (Mfld2Op.withDisk S')) (1 : Fin 2))) i).symm
  fin_cases i
  · exact (comp_member_ne (X := unmarkedFamilies.obj (Mfld2Op.withDisk S'))
      (Y := markedPair (unmarked S') plane) (i := (0 : Fin 2)) (j := (1 : Fin 2))
      (j' := (0 : Fin 2)) (show (0 : Fin 2) ≠ 1 by decide) (𝟙 (unmarked S'))).trans
      (Fam.memberHom_apply_of_ne (unmarkedFamilies.obj (Mfld2Op.withDisk S')).fam
        (i := (0 : Fin 2)) (j := (1 : Fin 2))
        (show (0 : Fin 2) ≠ 1 by decide)).symm
  · exact (comp_member_self (X := unmarkedFamilies.obj (Mfld2Op.withDisk S'))
      (Y := markedPair (unmarked S') plane) (i := (1 : Fin 2)) (j := (1 : Fin 2))
      (𝟙 plane)).trans (Fam.memberHom_apply_self
      (unmarkedFamilies.obj (Mfld2Op.withDisk S')).fam (1 : Fin 2)).symm

variable {S'} {S : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {c : Surface.plane.{w + 1} false ⟶ S'}
  (hp : Surface.IsProperAtEnd c)

/-- A pair with the components of an attachment is that attachment. -/
theorem withDiskPairHom_pairTo {f : unmarked S' ⟶ unmarked S'}
    {g : plane.{w + 1} ⟶ unmarked S'} (hd hc)
    (hf : f = unmarkedFunctor.map (Surface.push c hp IncreasingMap.squeeze
      IncreasingMap.fixesNonpos_squeeze))
    (hg : g = unmarkedFunctor.map (Surface.planeProd IncreasingMap.beyond IncreasingMap.id ≫ c)) :
    withDiskPairHom S' ≫ pairTo f g hd hc = unmarkedFamilies.map (Mfld2Op.attachHom c hp) := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact comp_pairTo_zero (A := unmarked S') (B := plane.{w + 1})
      (T := unmarkedFamilies.obj (Mfld2Op.withDisk S')) (i := (0 : Fin 2)) f g hd hc
      (𝟙 (unmarked S')) ((Category.id_comp _).trans hf)
  · exact comp_pairTo_one (A := unmarked S') (B := plane.{w + 1})
      (T := unmarkedFamilies.obj (Mfld2Op.withDisk S')) (i := (1 : Fin 2)) f g hd hc
      (𝟙 plane) ((Category.id_comp _).trans hg)

/-- Attaching along the collar is attaching at the puncture. -/
theorem withDiskPairHom_insHom (hcj : c ≫ j = Surface.punctureMap ≫ e) :
    withDiskPairHom S' ≫ insHom hr = unmarkedFamilies.map (Mfld2Op.attachHom c hp) := by
  unfold insHom outHom
  exact withDiskPairHom_pairTo hp _ _ (congrArg unmarkedFunctor.map (insHom_eq hr hcj hp).1)
    (congrArg unmarkedFunctor.map (insHom_eq hr hcj hp).2)

variable {𝔾} (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  {A : Type*} [Category A] (K : PlaneCoordinates (unmarkedPart 𝔾) A)
  {M : Type*} [Category M] (eM : M ≌ (unmarkedPart 𝔾).obj ⟨Mfld2Op.single S', trivial⟩)
  [(pairingFunctor K (X₀ := ⟨Mfld2Op.single S', trivial⟩)
    (Xd := ⟨Mfld2Op.withDisk S', trivial⟩) (Fam.memberHom (Mfld2Op.withDisk S') 0)
    (Fam.memberHom (Mfld2Op.withDisk S') 1)).IsEquivalence]

/-- The morphisms carrying the punctured surface beside the disc of its collar to the site of the
puncture. -/
def punctureMorphisms (hcj : c ≫ j = Surface.punctureMap ≫ e) :
    SiteMorphisms (collarElements K (h₀ := trivial) trivial eM c hp) (punctureSite h hG hr) where
  disc := 𝟙 _
  base := 𝟙 _
  withDisc := withDiskPairHom S'
  withDisc_fst := (withDiskPairHom_fst S').trans (Category.comp_id _).symm
  withDisc_snd := (withDiskPairHom_snd S').trans (Category.comp_id _).symm
  withDisc_attach := (withDiskPairHom_insHom hr hp hcj).trans (Category.comp_id _).symm

end FactorizationHomology.Bridge

end
