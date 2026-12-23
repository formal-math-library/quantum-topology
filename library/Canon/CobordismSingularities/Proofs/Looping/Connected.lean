import Canon.CobordismSingularities.Proofs.Looping.Comparison
import Canon.CobordismSingularities.Proofs.Looping.Target
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.SegalLevels
import Canon.Lemmas.HigherCat.DeloopingMonoidal
import Canon.Lemmas.Links3.HomotopyCoherent.VogtTheorem

/-!
# Connected symmetric monoidal higher categories

A symmetric monoidal higher category with contractible spaces of objects is the delooping of its
loops. So two symmetric monoidal functors out of it are equivalent as soon as they are on loops.

## Main definitions

* `CobordismSingularities.Looping.ho n`: the functor from `Γ`-objects to their homotopy category.

## Main results

* `CobordismSingularities.Looping.isWeakEquivalence_deloopingRanCounit`: recognition of deloopings.
* `CobordismSingularities.Looping.ho_map_eq_of_loopCellsMap`: functors on loops.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  CobordismLow
open HigherCat.NUpleSimplicialSpace (curryMap relHomMap)
open Published3.VogtTheorem (levelwise)

noncomputable section

namespace CobordismSingularities.Looping

variable {d : ℕ}

/-! ### Naturality -/

/-- The map of deloopings given by a map of `Γ`-objects. -/
def deloopingMap {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} (a : A ⟶ B) :
    delooping A ⟶ delooping B :=
  Functor.whiskerLeft SegalGamma.smashRight
    (Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map a) (deloopingSpaceFunctor d))

/-- The maps into the loopings of the deloopings are natural. -/
theorem comp_toLoopCells {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} (a : A ⟶ B) :
    a ≫ toLoopCells B = toLoopCells A ≫ loopCellsMap (deloopingMap a) := by
  refine NatTrans.ext (funext fun m ↦ ?_)
  have ha : a.app m ≫ (toArrows B).app m =
      (toArrows A).app m ≫ (curryMap ((deloopingMap a).app m)).app (op ⦋1⦌) := by
    refine NatTrans.ext (funext fun K ↦ ?_)
    let o := SegalGamma.oneSmashRightIso.inv.app m
    show (a.app m).app K ≫ 𝟙 _ ≫ (B.map o).app K ≫ 𝟙 _ =
      (𝟙 _ ≫ (A.map o).app K ≫ 𝟙 _) ≫ (a.app _).app K
    rw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
    exact congrArg (fun t ↦ t.app K) (a.naturality o).symm
  have hb : a.app m ≫ toBase B m =
      toBase A m ≫ (curryMap ((deloopingMap a).app (0 : ℕ))).app (op ⦋0⦌) := by
    refine NatTrans.ext (funext fun K ↦ ?_)
    let o := toOrigin m ((⦋0⦌ : SimplexCategory).len * 0)
    show (a.app m).app K ≫ (B.map o).app K ≫ 𝟙 _ =
      ((A.map o).app K ≫ 𝟙 _) ≫ (a.app _).app K
    rw [Category.comp_id, Category.comp_id]
    exact congrArg (fun t ↦ t.app K) (a.naturality o).symm
  show a.app m ≫ toLoopCellsApp B m = toLoopCellsApp A m ≫
    relHomMap ((deloopingMap a).app (0 : ℕ)) ((deloopingMap a).app m)
      ((deloopingMap a).naturality (SegalGamma.unitHom m))
  dsimp only [toLoopCellsApp, relHomMap]
  apply comp_lift_eq_lift_map
  · exact ha
  · rw [comp_lift, lift_map, hb]

/-- The map of loopings of a composite. -/
theorem loopCellsMap_comp {X Y Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)} (f : X ⟶ Y)
    (g : Y ⟶ Z) : loopCellsMap (f ≫ g) = loopCellsMap f ≫ loopCellsMap g :=
  NatTrans.ext (funext fun m ↦ NUpleSimplicialSpace.relHomMap_comp _ _
    (f.naturality (SegalGamma.unitHom m)) _ _ (g.naturality (SegalGamma.unitHom m)))

/-- The map of right Kan extensions given by a map of diagrams. -/
def loopRanMap {M M' : Local.Diagram (d + 1)} (h : M ⟶ M') : loopRan M ⟶ loopRan M' :=
  (deloopIndex d).ran.map h

/-- The counit of the delooping of the right Kan extension is natural. -/
theorem deloopingRanCounit_naturality {M M' : Local.Diagram (d + 1)} (h : M ⟶ M') :
    deloopingRanCounit M ≫ Functor.curry.map h =
      deloopingMap (Functor.curry.map (loopRanMap h)) ≫ deloopingRanCounit M' := by
  refine NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun L ↦ ?_))
  show ((deloopingRanCounit M).app m).app L ≫ h.app (m, L) =
    (loopRanMap h).app ((deloopIndex d).obj (m, L)) ≫ ((deloopingRanCounit M').app m).app L
  rw [deloopingRanCounit_app_app, deloopingRanCounit_app_app]
  exact (congrArg (fun t ↦ t.app ((m, L) : Local.Index (d + 1)))
    ((loopRanAdjunction d).counit.naturality h)).symm

/-- The comparison of the right Kan extension with the looping is natural. -/
theorem loopRanToLoopCells_naturality {M M' : Local.Diagram (d + 1)} (h : M ⟶ M') :
    Functor.curry.map (loopRanMap h) ≫ loopRanToLoopCells M' =
      loopRanToLoopCells M ≫ loopCellsMap (Functor.curry.map h) := by
  rw [loopRanToLoopCells, loopRanToLoopCells, ← Category.assoc, comp_toLoopCells, Category.assoc,
    Category.assoc, ← loopCellsMap_comp, ← loopCellsMap_comp, deloopingRanCounit_naturality]

/-! ### Connected targets -/

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)}

/-- The comparison of the looped target with the looping is a weak equivalence. -/
theorem isWeakEquivalence_loopTargetToLoopCells (hC : IsSymmetricMonoidal C) (m : SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((loopTargetToLoopCells C).app m).app K) :=
  isWeakEquivalence_loopTargetToLoopCells_app hC (fun K ↦ (Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_loopRanToLoopCells_app K.unop (isTarget_of_isSymmetricMonoidal hC))) m K

/-- The looped target is symmetric monoidal. -/
theorem isSymmetricMonoidal_loopTarget (hC : IsSymmetricMonoidal C) :
    IsSymmetricMonoidal (loopTarget C) :=
  have hM := isSymmetricMonoidal_curry_model hC
  (isSymmetricMonoidal_iff_of_levelwise (loopTargetToLoopCells C)
    (kanComplex_loopTarget_obj_obj (isTarget_of_isSymmetricMonoidal hC))
    (kanComplex_loopCells_obj_obj hM) (isWeakEquivalence_loopTargetToLoopCells hC)).2
      (isSymmetricMonoidal_loopCells hM)

/-- Arrows with ends in `U` are all arrows, if `U` has the same objects. -/
theorem isWeakEquivalence_relHom_fst {U X : NUpleSimplicialSpace.{0} (d + 1)} (u : U ⟶ X)
    (kU : ∀ L, SSet.KanComplex (U.obj L)) (kX : ∀ L, SSet.KanComplex (X.obj L))
    {K : (Fin d → SimplexCategory)ᵒᵖ}
    (hu : HigherCat.IsWeakEquivalence (((curryMap u).app (op ⦋0⦌)).app K)) :
    HigherCat.IsWeakEquivalence (hoPullback.fst (X.ends.app K)
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app K)) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((U.curry _⦋0⦌).obj K) := kU _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((U.curry _⦋0⦌).obj K) ((U.curry _⦋0⦌).obj K)
  exact isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
    (isWeakEquivalence_tensorHom_of_kanComplex hu hu)

/-- The values are the arrows of the delooping. -/
theorem isIso_toArrows (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) : IsIso (toArrows A) := by
  dsimp only [toArrows]
  infer_instance

/-- The comparison followed by the projection to arrows. -/
theorem loopTargetToLoopCells_fst (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((loopTargetToLoopCells C).app m).app K ≫ hoPullback.fst _ _ =
      ((toArrows (loopTarget C)).app m).app K ≫ ((deloopingRanCounit (Local.model C)).app m).app
        (op ((consFunctor d).obj (⦋1⦌, K.unop))) := by
  dsimp only [loopTargetToLoopCells, loopRanToLoopCells, loopCellsMap, relHomMap, toLoopCells,
    toLoopCellsApp, NatTrans.comp_app, hoPullbackFunctor.lift, hoPullbackFunctor.map]
  erw [NatTrans.comp_app]
  dsimp only
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_fst _ _ _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.lift_fst _)).trans ?_)
  rfl

/-- The cobar construction has contractible objects if the diagram has. -/
theorem isWeakEquivalence_toUnit_model {m : SegalGamma} {L : (Fin (d + 1) → SimplexCategory)ᵒᵖ}
    (h : HigherCat.IsWeakEquivalence (toUnit ((C.obj m).obj L))) :
    HigherCat.IsWeakEquivalence (toUnit (((Functor.curry.obj (Local.model C)).obj m).obj L)) :=
  (isWeakEquivalence_toModel_app m L).of_comp_left (by rwa [comp_toUnit])

/-- **A connected symmetric monoidal higher category is the delooping of its loops.** -/
theorem isWeakEquivalence_deloopingRanCounit (hC : IsSymmetricMonoidal C)
    (h₀ : ∀ (m : SegalGamma) (L : Fin (d + 1) → SimplexCategory), L 0 = ⦋0⦌ →
      HigherCat.IsWeakEquivalence (toUnit ((C.obj m).obj (op L))))
    (m : SegalGamma) (L : (Fin (d + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((deloopingRanCounit (Local.model C)).app m).app L) := by
  have hT := isTarget_of_isSymmetricMonoidal hC
  have hM := isSymmetricMonoidal_curry_model hC
  have hL := isSymmetricMonoidal_loopTarget hC
  have kL := kanComplex_loopTarget_obj_obj hT
  have kM : ∀ (m : SegalGamma) (L : (Fin (d + 1) → SimplexCategory)ᵒᵖ), SSet.KanComplex
      (((Functor.curry.obj (Local.model C)).obj m).obj L) := fun m k ↦
    (Local.isInjectivelyFibrant_model hT).kanComplex_obj (m, k)
  have hD := hL.delooping kL
  have hM₀ : ∀ (m : SegalGamma) (L : Fin (d + 1) → SimplexCategory), L 0 = ⦋0⦌ →
      HigherCat.IsWeakEquivalence
        (toUnit (((Functor.curry.obj (Local.model C)).obj m).obj (op L))) :=
    fun m L e ↦ isWeakEquivalence_toUnit_model (h₀ m L e)
  let K : (Fin d → SimplexCategory) := fun j ↦ L.unop j.succ
  let φ := Functor.whiskerRight (curryMap ((deloopingRanCounit (Local.model C)).app m))
    ((evaluation _ _).obj (op K))
  have h := FusionFieldTheory.isWeakEquivalence_app_of_isSegalSpace φ
    ((hD.1 m).1.isSegalSpace_curry_comp_evaluation K)
    ((hM.1 m).1.isSegalSpace_curry_comp_evaluation K) ?_ ?_ (L.unop 0).len
  · have e : L = op ((consFunctor d).obj (L.unop 0, K)) :=
      congrArg op (funext (Fin.cases rfl fun _ ↦ rfl))
    rw [e]
    exact h
  · exact (hM₀ m ((consFunctor d).obj (⦋0⦌, K)) rfl).of_comp_right
      (Eq.mpr (congrArg HigherCat.IsWeakEquivalence (comp_toUnit _))
        (hL.isWeakEquivalence_toUnit_delooping_obj_obj m ((consFunctor d).obj (⦋0⦌, K)) rfl))
  · let A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1) := Functor.curry.obj (Local.model C)
    have hu : HigherCat.IsWeakEquivalence
        (((curryMap (A.map (SegalGamma.unitHom m))).app (op ⦋0⦌)).app (op K)) :=
      (hM₀ m ((consFunctor d).obj (⦋0⦌, K)) rfl).of_comp_right
        (Eq.mpr (congrArg HigherCat.IsWeakEquivalence (comp_toUnit _)) (hM₀ (0 : ℕ) _ rfl))
    have := isIso_toArrows (loopTarget C)
    have ha : HigherCat.IsWeakEquivalence (((toArrows (loopTarget C)).app m).app (op K)) :=
      isWeakEquivalence_of_isIso _
    refine ha.of_comp_left ?_
    exact Eq.mp (congrArg HigherCat.IsWeakEquivalence (loopTargetToLoopCells_fst m (op K)))
      ((isWeakEquivalence_loopTargetToLoopCells hC m (op K)).comp
        (isWeakEquivalence_relHom_fst _ (kM _) (kM _) hu))

/-! ### The homotopy category -/

/-- The functor from `Γ`-objects to their homotopy category. -/
abbrev ho (n : ℕ) : (SegalGamma ⥤ NUpleSimplicialSpace.{0} n) ⥤
    (levelwise.{0} (Local.Index n)).Localization :=
  Functor.uncurry ⋙ (levelwise (Local.Index n)).Q

/-- Levelwise equivalences are invertible in the homotopy category. -/
theorem isIso_ho_map {n : ℕ} {X Y : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (f : X ⟶ Y)
    (hf : ∀ m K, HigherCat.IsWeakEquivalence ((f.app m).app K)) : IsIso ((ho n).map f) :=
  Localization.inverts (levelwise (Local.Index n)).Q (levelwise (Local.Index n)) _
    fun i ↦ hf i.1 i.2

/-- Deloopings of maps that agree in the homotopy category agree there. -/
theorem ho_map_deloopingMap {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} {a b : A ⟶ B}
    (h : (ho d).map a = (ho d).map b) :
    (ho (d + 1)).map (deloopingMap a) = (ho (d + 1)).map (deloopingMap b) := by
  let K := (Functor.whiskeringLeft _ _ SSet.{0}).obj (deloopIndex d) ⋙
    (levelwise (Local.Index (d + 1))).Q
  have hK : K.map (Functor.uncurry.map a) = K.map (Functor.uncurry.map b) :=
    AreEqualizedByLocalization.map_eq_of_isInvertedBy (W := levelwise (Local.Index d)) h K
      fun X Y f hf ↦ Localization.inverts (levelwise (Local.Index (d + 1))).Q
        (levelwise (Local.Index (d + 1))) _ fun i ↦ hf ((deloopIndex d).obj i)
  have hn (c : A ⟶ B) : Functor.uncurry.map (deloopingMap c) ≫ (uncurryDeloopingIso B).hom =
      (uncurryDeloopingIso A).hom ≫ Functor.whiskerLeft (deloopIndex d) (Functor.uncurry.map c) :=
    NatTrans.ext (funext fun i ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  have e (c : A ⟶ B) := congrArg (levelwise (Local.Index (d + 1))).Q.map (hn c)
  refine (cancel_mono ((levelwise (Local.Index (d + 1))).Q.map (uncurryDeloopingIso B).hom)).1 ?_
  refine ((Functor.map_comp _ _ _).symm.trans (e a)).trans (Eq.trans ?_
    ((Functor.map_comp _ _ _).symm.trans (e b)).symm)
  rw [Functor.map_comp, Functor.map_comp]
  exact congrArg (_ ≫ ·) hK

/-- The map to the cobar construction is natural. -/
theorem toModel_naturality {X Y : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)} (f : X ⟶ Y) :
    toModel X ≫ Functor.curry.map (Canon.InjectiveReplacement.map (Functor.uncurry.map f)) =
      f ≫ toModel Y :=
  (congrArg curryHom (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map f))).trans
    (curryHom_comp f _)

/-- **Maps out of a connected symmetric monoidal higher category are determined by their loops**,
in the homotopy category. -/
theorem ho_map_eq_of_loopCellsMap {X : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)}
    (hX : IsSymmetricMonoidal X) (h₀ : ∀ (m : SegalGamma) (L : Fin (d + 1) → SimplexCategory),
      L 0 = ⦋0⦌ → HigherCat.IsWeakEquivalence (toUnit ((X.obj m).obj (op L))))
    (hC : IsSymmetricMonoidal C) {f g : X ⟶ C}
    (h : (ho d).map (loopCellsMap f) = (ho d).map (loopCellsMap g)) :
    (ho (d + 1)).map f = (ho (d + 1)).map g := by
  let r (f : X ⟶ C) := Canon.InjectiveReplacement.map (Functor.uncurry.map f)
  have kX := fun m K ↦ (isTarget_of_isSymmetricMonoidal hX).kan (m, K)
  have kM := fun m K ↦ (Local.isInjectivelyFibrant_model
    (isTarget_of_isSymmetricMonoidal hX)).kanComplex_obj (m, K)
  have i₁ : IsIso ((ho d).map (loopCellsMap (toModel X))) := isIso_ho_map _ fun m K ↦
    NUpleSimplicialSpace.isWeakEquivalence_relHomMap_app _ _ ((toModel X).naturality _) (kX _)
      (kX _) (kM _) (kM _) (isWeakEquivalence_toModel_app _) (isWeakEquivalence_toModel_app _) K
  have i₂ : IsIso ((ho d).map (loopRanToLoopCells (Local.model C))) :=
    isIso_ho_map _ (isWeakEquivalence_loopTargetToLoopCells hC)
  have i₃ : IsIso ((ho (d + 1)).map (deloopingRanCounit (Local.model X))) :=
    isIso_ho_map _ (isWeakEquivalence_deloopingRanCounit hX h₀)
  have i₄ : IsIso ((ho (d + 1)).map (toModel C)) := isIso_ho_map _ isWeakEquivalence_toModel_app
  have h₁ : (ho d).map (loopCellsMap (Functor.curry.map (r f))) =
      (ho d).map (loopCellsMap (Functor.curry.map (r g))) := by
    rw [← cancel_epi ((ho d).map (loopCellsMap (toModel X))), ← Functor.map_comp,
      ← Functor.map_comp, ← loopCellsMap_comp, ← loopCellsMap_comp, toModel_naturality,
      toModel_naturality, loopCellsMap_comp, loopCellsMap_comp, Functor.map_comp, h,
      ← Functor.map_comp]
  have h₂ : (ho d).map (Functor.curry.map (loopRanMap (r f))) =
      (ho d).map (Functor.curry.map (loopRanMap (r g))) := by
    rw [← cancel_mono ((ho d).map (loopRanToLoopCells (Local.model C))), ← Functor.map_comp,
      ← Functor.map_comp, loopRanToLoopCells_naturality, loopRanToLoopCells_naturality,
      Functor.map_comp, h₁, ← Functor.map_comp]
  have h₃ : (ho (d + 1)).map (Functor.curry.map (r f)) =
      (ho (d + 1)).map (Functor.curry.map (r g)) := by
    rw [← cancel_epi ((ho (d + 1)).map (deloopingRanCounit (Local.model X))), ← Functor.map_comp,
      ← Functor.map_comp, deloopingRanCounit_naturality, deloopingRanCounit_naturality,
      Functor.map_comp, ho_map_deloopingMap h₂, ← Functor.map_comp]
  rw [← cancel_mono ((ho (d + 1)).map (toModel C)), ← Functor.map_comp, ← Functor.map_comp,
    ← toModel_naturality, ← toModel_naturality, Functor.map_comp, h₃, ← Functor.map_comp]

end CobordismSingularities.Looping
