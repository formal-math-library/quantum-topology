import Canon.CobordismSingularities.Proofs.Looping.Connected
import Canon.Lemmas.FurtherTheory.BordismLooping.StrictModels
import Canon.Lemmas.HigherCat.LoopingSlice

/-!
# Symmetric monoidal functors on loops

Equivalences of symmetric monoidal functors are equalities in the homotopy category of `Γ`-objects.
A functor out of a symmetric monoidal higher category with contractible spaces of objects is there
determined by its values on loops at the unit, also when the levels of the source are no Kan
complexes.

## Main results

* `CobordismSingularities.Looping.π₀_mk_eq_iff_ho_map_strictify`: equivalent functors.
* `CobordismSingularities.Looping.ho_map_eq_of_loops`: functors on loops.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace CobordismLow
open Published3.VogtTheorem (levelwise toMorphism toMorphism_ofNatTrans bijective_toMorphism)

noncomputable section

namespace CobordismSingularities.Looping

section General

variable {n : ℕ} {X A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Strict maps agree in the homotopy category exactly when their functors are equivalent. -/
theorem ho_map_eq_iff (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) {a b : X ⟶ A} :
    (ho n).map a = (ho n).map b ↔ SSet.π₀.mk (X := (symmMonoidalFun X A).core)
      (symmMonoidalFun.ofNatTrans a) = SSet.π₀.mk (symmMonoidalFun.ofNatTrans b) := by
  let L := (levelwise.{0} (Local.Index n)).Q
  let p : Functor.uncurry.obj X ⊗ (CategoryTheory.Prod.snd SegalGamma
      (Fin n → SimplexCategory)ᵒᵖ ⋙ (cell n).obj (zeroIndex n)) ⟶ Functor.uncurry.obj X := fst _ _
  have : IsIso p := ⟨symmMonoidalFun.pointCell X, FurtherTheory.fst_pointCell X, lift_fst _ _⟩
  have h (c : X ⟶ A) : toMorphism L (SSet.π₀.mk (symmMonoidalFun.ofNatTrans c)) =
      L.map p ≫ (ho n).map c :=
    (toMorphism_ofNatTrans L _).trans (L.map_comp _ _)
  refine Iff.trans ?_ (bijective_toMorphism L fun i ↦ kA i.1 i.2).1.eq_iff
  exact (cancel_epi (L.map p)).symm.trans (iff_of_eq (congrArg₂ Eq (h a).symm (h b).symm))

/-- Symmetric monoidal functors are equivalent exactly when their strict models agree in the
homotopy category. -/
theorem π₀_mk_eq_iff_ho_map_strictify (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    {Z Z' : (symmMonoidalFun X A).Obj} :
    SSet.π₀.mk (X := (symmMonoidalFun X A).core) Z = SSet.π₀.mk Z' ↔
      (ho n).map (symmMonoidalFun.strictify Z) = (ho n).map (symmMonoidalFun.strictify Z') := by
  refine Iff.trans ?_ ((iff_of_eq (congrArg₂ Eq (FurtherTheory.π₀_mk_postcompObj_resolutionUnit Z)
    (FurtherTheory.π₀_mk_postcompObj_resolutionUnit Z'))).trans
      (ho_map_eq_iff fun _ _ ↦ inferInstance).symm)
  exact (Bridge.isWeakEquivalence_postcomp _ (β := Functor.uncurry.map
    (symmMonoidalFun.resolutionUnit A)) (fun i ↦
      symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A i.1 i.2)
        (fun i ↦ kA i.1 i.2) fun i ↦
          symmMonoidalFun.kanComplex_resolution_obj_obj A i.1 i.2).bijective_mapπ₀.1.eq_iff.symm

end General

section Loops

variable {d : ℕ} {P B A C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)}

/-- Forgetting the base point of loops is natural. -/
theorem loopGammaMap_comp_loopGammaToLoopCells (f : P ⟶ A) {e : (P.obj (0 : ℕ)).Obj}
    {e' : (A.obj (0 : ℕ)).Obj} (h : objMap (f.app (0 : ℕ)) e = e') :
    loopGammaMap 1 f h ≫ loopGammaToLoopCells A e' = loopGammaToLoopCells P e ≫ loopCellsMap f := by
  subst h
  exact NatTrans.ext (funext fun m ↦ homSpaceMapOfEq_comp_homSpaceToRelHom _ _
    (f.naturality (SegalGamma.unitHom m)) e e (objMap_app_gammaBase_of_eq f rfl m)
      (objMap_app_gammaBase_of_eq f rfl m))

/-- Both ends of paths have the same loops. -/
theorem ho_map_loopCellsMap_ev (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) :
    (ho d).map (loopCellsMap (pathGamma.ev A 0)) =
      (ho d).map (loopCellsMap (pathGamma.ev A 1)) := by
  have kP (m : SegalGamma) (K : (Fin (d + 1) → SimplexCategory)ᵒᵖ) :
      SSet.KanComplex (((pathGamma A).obj m).obj K) := by
    have := kA m K
    exact kanComplex_pathSpace _
  have hc (m : SegalGamma) (K : (Fin (d + 1) → SimplexCategory)ᵒᵖ) :
      HigherCat.IsWeakEquivalence (((FurtherTheory.constPath A).app m).app K) := by
    have := kA m K
    refine (isWeakEquivalence_pathSpace_ev ((A.obj m).obj K) 0).of_comp_right ?_
    exact Eq.mpr (congrArg HigherCat.IsWeakEquivalence (pathSpace.const_ev _ 0))
      (isWeakEquivalence_id _)
  have : IsIso ((ho d).map (loopCellsMap (FurtherTheory.constPath A))) := isIso_ho_map _ fun m K ↦
    isWeakEquivalence_relHomMap_app _ _ ((FurtherTheory.constPath A).naturality _) (kA _) (kA _)
      (kP _) (kP _) (hc _) (hc _) K
  rw [← cancel_epi ((ho d).map (loopCellsMap (FurtherTheory.constPath A))), ← Functor.map_comp,
    ← Functor.map_comp, ← loopCellsMap_comp, ← loopCellsMap_comp, FurtherTheory.constPath_ev,
    FurtherTheory.constPath_ev]

/-- Maps that agree in the homotopy category agree there on loops. -/
theorem ho_map_loopCellsMap_eq (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) {u v : P ⟶ A}
    (h : (ho (d + 1)).map u = (ho (d + 1)).map v) :
    (ho d).map (loopCellsMap u) = (ho d).map (loopCellsMap v) := by
  let η := symmMonoidalFun.resolutionUnit A
  have kR := symmMonoidalFun.kanComplex_resolution_obj_obj A
  have hη := symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A
  have : IsIso ((ho d).map (loopCellsMap η)) := isIso_ho_map _ fun m K ↦
    isWeakEquivalence_relHomMap_app _ _ (η.naturality _) (kA _) (kA _) (kR _) (kR _) (hη _) (hη _) K
  obtain ⟨β, h₀, h₁⟩ := FurtherTheory.exists_homotopy_strictify kA ((ho_map_eq_iff kA).1 h)
  rw [symmMonoidalFun.strictify_ofNatTrans] at h₀ h₁
  rw [← cancel_mono ((ho d).map (loopCellsMap η)), ← Functor.map_comp, ← Functor.map_comp,
    ← loopCellsMap_comp, ← loopCellsMap_comp, ← h₀, ← h₁, loopCellsMap_comp, loopCellsMap_comp,
    Functor.map_comp, ho_map_loopCellsMap_ev kR, ← Functor.map_comp]

/-- A map that consists of levelwise equivalences and is injective extends maps into the cobar
construction on a target. -/
theorem exists_comp_eq_comp_toModel (i : P ⟶ B) (hi : ∀ m K, Mono ((i.app m).app K))
    (hw : ∀ m K, HigherCat.IsWeakEquivalence ((i.app m).app K)) (hC : IsSymmetricMonoidal C)
    (u : P ⟶ C) : ∃ u' : B ⟶ Functor.curry.obj (Local.model C), i ≫ u' = u ≫ toModel C := by
  have (p : Local.Index (d + 1)) : Mono ((Functor.uncurry.map i).app p) := hi p.1 p.2
  obtain ⟨v, hv⟩ := Local.isInjectivelyFibrant_model (isTarget_of_isSymmetricMonoidal hC)
    (Functor.uncurry.map i) (NatTrans.mono_of_mono_app _)
    (fun p ↦ (Bridge.isWeakEquivalence_iff _).2 (hw p.1 p.2))
    (Functor.uncurry.map u ≫ Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))
  exact ⟨curryHom v, (curryHom_comp i v).symm.trans
    ((congrArg curryHom hv).trans (curryHom_comp u _))⟩

/-- **Maps out of a connected symmetric monoidal higher category are determined by their loops**,
also when only an equivalent one has Kan levels. -/
theorem ho_map_eq_of_loops (i : P ⟶ B) (hi : ∀ m K, Mono ((i.app m).app K))
    (hw : ∀ m K, HigherCat.IsWeakEquivalence ((i.app m).app K)) (hB : IsSymmetricMonoidal B)
    (h₀ : ∀ (m : SegalGamma) (L : Fin (d + 1) → SimplexCategory), L 0 = ⦋0⦌ →
      HigherCat.IsWeakEquivalence (toUnit ((B.obj m).obj (op L)))) (hC : IsSymmetricMonoidal C)
    {e : (P.obj (0 : ℕ)).Obj} {e' : (B.obj (0 : ℕ)).Obj} (he : objMap (i.app (0 : ℕ)) e = e')
    (hl : ∀ m K, HigherCat.IsWeakEquivalence (((loopGammaMap 1 i he).app m).app K)) {u v : P ⟶ C}
    (h : (ho d).map (loopGammaToLoopCells P e ≫ loopCellsMap u) =
      (ho d).map (loopGammaToLoopCells P e ≫ loopCellsMap v)) :
    (ho (d + 1)).map u = (ho (d + 1)).map v := by
  obtain ⟨u', hu⟩ := exists_comp_eq_comp_toModel i hi hw hC u
  obtain ⟨v', hv⟩ := exists_comp_eq_comp_toModel i hi hw hC v
  have : IsIso ((ho d).map (loopGammaMap 1 i he)) := isIso_ho_map _ hl
  have : IsIso ((ho d).map (loopGammaToLoopCells B e')) :=
    isIso_ho_map _ (isWeakEquivalence_loopGammaToLoopCells_app hB e')
  have : IsIso ((ho (d + 1)).map (toModel C)) := isIso_ho_map _ isWeakEquivalence_toModel_app
  have key {w : P ⟶ C} {w' : B ⟶ Functor.curry.obj (Local.model C)}
      (hw' : i ≫ w' = w ≫ toModel C) : (ho d).map (loopGammaMap 1 i he) ≫
        (ho d).map (loopGammaToLoopCells B e') ≫ (ho d).map (loopCellsMap w') =
      (ho d).map (loopGammaToLoopCells P e ≫ loopCellsMap w) ≫
        (ho d).map (loopCellsMap (toModel C)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Category.assoc,
      loopGammaMap_comp_loopGammaToLoopCells, Category.assoc, Category.assoc, ← loopCellsMap_comp,
      ← loopCellsMap_comp, hw']
  have h₁ : (ho d).map (loopCellsMap u') = (ho d).map (loopCellsMap v') := by
    have h₂ := (key hu).trans ((congrArg (· ≫ _) h).trans (key hv).symm)
    rwa [cancel_epi, cancel_epi] at h₂
  have h₂ := ho_map_eq_of_loopCellsMap hB h₀ (isSymmetricMonoidal_curry_model hC) h₁
  rw [← cancel_mono ((ho (d + 1)).map (toModel C)), ← Functor.map_comp, ← Functor.map_comp, ← hu,
    ← hv, Functor.map_comp, h₂, ← Functor.map_comp]

/-- A levelwise equivalence is one on loops, if the loops are the arrows on both sides. -/
theorem isWeakEquivalence_loopGammaMap_app (i : P ⟶ B)
    (hw : ∀ m K, HigherCat.IsWeakEquivalence ((i.app m).app K))
    (kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K))
    (h₀ : ∀ (m : SegalGamma) (L : Fin (d + 1) → SimplexCategory), L 0 = ⦋0⦌ →
      HigherCat.IsWeakEquivalence (toUnit ((B.obj m).obj (op L))))
    {e : (P.obj (0 : ℕ)).Obj} {e' : (B.obj (0 : ℕ)).Obj} (he : objMap (i.app (0 : ℕ)) e = e')
    (hP : ∀ m K, HigherCat.IsWeakEquivalence
      (iteratedLooping.toCell 1 (P.obj m) (gammaBase P e m) K))
    (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((loopGammaMap 1 i he).app m).app K) := by
  have hc : HigherCat.IsWeakEquivalence
      (iteratedLooping.toCell 1 (B.obj m) (gammaBase B e' m) K.unop) :=
    (isWeakEquivalence_id _).comp (isWeakEquivalence_homSpace_fst (kB m) _ _ K.unop (h₀ m _ rfl))
  refine hc.of_comp_right ?_
  exact Eq.mpr (congrArg HigherCat.IsWeakEquivalence (iteratedLoopingMap_app_comp_toCell 1 (i.app m)
    (objMap_app_gammaBase_of_eq i he m) K.unop)) ((hP m K.unop).comp (hw m _))

end Loops

end CobordismSingularities.Looping
