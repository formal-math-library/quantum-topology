import Canon.CobordismSingularities.Proofs.Looping.Cells
import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Adjoints
import Canon.CobordismGeneral.Values.Proofs.Targets.Adjointable
import Canon.CobordismLow.Powers.Proofs.Completeness

/-!
# Duals of objects of the looped target

A map from the delooping of a symmetric monoidal `Γ`-object `A` to a complete one is fully
faithful on the arrows when it makes `A` equivalent to the arrows with both ends over `⟨0⟩`, as
both spaces of objects are then contractible. So adjoints of the 1-morphisms of the target are
reflected: `A` has duals for objects. In particular the looped target of a complete symmetric
monoidal `Γ`-object with adjoints of 1-morphisms has duals for objects.

## Main results

* `CobordismSingularities.Looping.admitsAdjoints_deloopingSpace_of_loopCells`
* `CobordismSingularities.Looping.admitsAdjoints_deloopingSpace_loopTarget`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge CobordismLow
open HigherCat.NUpleSimplicialSpace (curryMap relHom relHomMap objMap homSpaceMap homSpaceMapOfEq
  homSpaceToRelHom)
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)

noncomputable section

namespace CobordismSingularities.Looping

/-- A map between weakly contractible simplicial sets is a weak equivalence. -/
theorem isWeakEquivalence_of_toUnit {X Y : SSet.{0}} (f : X ⟶ Y)
    (hX : IsWeakEquivalence (toUnit X)) (hY : IsWeakEquivalence (toUnit Y)) :
    IsWeakEquivalence f :=
  IsWeakEquivalence.of_comp_right hY (by rwa [show f ≫ toUnit Y = toUnit X from toUnit_unique _ _])

variable {n : ℕ}

/-- With contractible objects in the source, the arrows between the images of two objects are
all arrows with ends in the source. -/
theorem isWeakEquivalence_homSpaceToRelHom {U X : NUpleSimplicialSpace.{0} (n + 1)} (u : U ⟶ X)
    (kU : ∀ M, SSet.KanComplex (U.obj M)) (kX : ∀ M, SSet.KanComplex (X.obj M)) (e e' : U.Obj)
    (K : Fin n → SimplexCategory)
    (h : IsWeakEquivalence (toUnit (U.obj (op ((consFunctor n).obj (⦋0⦌, K)))))) :
    IsWeakEquivalence ((homSpaceToRelHom u e e').app (op K)) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj (op K)) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op K)) := kX _
  have : SSet.KanComplex ((U.curry _⦋0⦌).obj (op K)) := kU _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op K)) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj (op K)) ((X.curry _⦋0⦌).obj (op K))
  have : SSet.KanComplex ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj (op K)) :=
    kanComplex_tensor ((U.curry _⦋0⦌).obj (op K)) ((U.curry _⦋0⦌).obj (op K))
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{0})).obj (op K)) := kanComplex_stdSimplex_zero
  have := kanComplex_stdSimplex_zero.{0}
  have := kanComplex_tensor ((U.curry _⦋0⦌).obj (op K)) ((U.curry _⦋0⦌).obj (op K))
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj (op K)) ((X.curry _⦋0⦌).obj (op K))
  have h' : IsWeakEquivalence (toUnit ((U.curry _⦋0⦌).obj (op K))) := h
  dsimp only [homSpaceToRelHom, hoPullbackFunctor.map]
  refine isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) ?_
    (isWeakEquivalence_id _) _ _
  exact isWeakEquivalence_lift_of_isWeakEquivalence_toUnit ((U.objPoint e).app (op K))
      ((U.objPoint e').app (op K)) h' h'

section Arrows

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- A symmetric monoidal `Γ`-object is the arrows of its delooping with ends over `⟨0⟩`. -/
theorem isWeakEquivalence_toLoopCells (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) (m : SegalGamma)
    (K : Fin n → SimplexCategory) :
    IsWeakEquivalence (((toLoopCells A).app m).app (op K)) := by
  let u := (delooping A).map (SegalGamma.unitHom m)
  have kD := fun m => kanComplex_delooping_obj_obj kA m
  have : SSet.KanComplex ((((delooping A).obj m).curry _⦋1⦌).obj (op K)) := kD m _
  have k₀ : SSet.KanComplex ((((delooping A).obj m).curry _⦋0⦌).obj (op K)) := kD m _
  have kU : SSet.KanComplex ((((delooping A).obj (0 : ℕ)).curry _⦋0⦌).obj (op K)) := kD _ _
  have := kanComplex_tensor ((((delooping A).obj m).curry _⦋0⦌).obj (op K))
    ((((delooping A).obj m).curry _⦋0⦌).obj (op K))
  have kT := kanComplex_tensor ((((delooping A).obj (0 : ℕ)).curry _⦋0⦌).obj (op K))
    ((((delooping A).obj (0 : ℕ)).curry _⦋0⦌).obj (op K))
  have : SSet.KanComplex ((((delooping A).obj (0 : ℕ)).curry _⦋0⦌ ⊗
    ((delooping A).obj (0 : ℕ)).curry _⦋0⦌).obj (op K)) := kT
  have : SSet.KanComplex ((((delooping A).obj m).curry _⦋0⦌ ⊗
    ((delooping A).obj m).curry _⦋0⦌).obj (op K)) :=
    kanComplex_tensor ((((delooping A).obj m).curry _⦋0⦌).obj (op K))
      ((((delooping A).obj m).curry _⦋0⦌).obj (op K))
  have hI : IsIso (toArrows A) := by unfold toArrows; infer_instance
  have hI₁ : IsIso ((toArrows A).app m) := NatIso.isIso_app_of_isIso (toArrows A) m
  have h₀ : ∀ m', IsWeakEquivalence (toUnit ((((delooping A).obj m').curry _⦋0⦌).obj (op K))) :=
    fun m' => hA.isWeakEquivalence_toUnit_delooping_obj_obj m' _ rfl
  have hu : IsWeakEquivalence (((curryMap u).app (op ⦋0⦌)).app (op K)) :=
    isWeakEquivalence_of_toUnit _ (h₀ _) (h₀ m)
  have hfst : IsWeakEquivalence
      (hoPullback.fst (((delooping A).obj m).ends.app (op K))
        (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op K))) :=
    isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
      (isWeakEquivalence_tensorHom_of_kanComplex hu hu)
  refine IsWeakEquivalence.of_comp_right hfst ?_
  dsimp only [toLoopCells, toLoopCellsApp, hoPullbackFunctor.lift]
  erw [hoPullback.lift_fst]
  exact @isWeakEquivalence_of_isIso _ _ _ (NatIso.isIso_app_of_isIso ((toArrows A).app m) (op K))

end Arrows

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)}

/-- Every object of the delooping at `⟨1⟩` comes from one at `⟨0⟩`. -/
theorem exists_objMap_unitHom (x : ((delooping A).obj (1 : ℕ)).Obj) :
    ∃ e, objMap ((delooping A).map (SegalGamma.unitHom (1 : ℕ))) e = x := by
  let L := fun j : Fin (n + 1) => zeroIndex (n + 2) j.succ
  let w := (SegalGamma.smashRight.map (SegalGamma.unitHom (1 : ℕ))).app
    (SegalGamma.ofSimplex.obj (op ⦋0⦌))
  let v := toOrigin ((SegalGamma.smashRight.obj (1 : ℕ)).obj (SegalGamma.ofSimplex.obj (op ⦋0⦌)))
    ((⦋0⦌ : SimplexCategory).len * 0)
  refine ⟨((A.map v).app (op L)).app (op ⦋0⦌) x, ?_⟩
  show ((A.map w).app (op L)).app (op ⦋0⦌) (((A.map v).app (op L)).app (op ⦋0⦌) x) = x
  exact congrArg (fun t => (t.app (op L)).app (op ⦋0⦌) x)
    ((A.map_comp v w).symm.trans ((congrArg A.map
      (hom_ext_of_eq_zero (Nat.zero_mul _) (v ≫ w) (𝟙 _))).trans (A.map_id _)))

/-- The bar construction is the delooping at `⟨1⟩`. -/
def deloopingValueOneIso (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) :
    (delooping A).obj (1 : ℕ) ≅ deloopingSpace A :=
  (deloopingSpaceFunctor _).mapIso
    (Functor.isoWhiskerRight SegalGamma.smashRightOneIso A ≪≫ A.leftUnitor)

variable (f : delooping A ⟶ B) (hA : IsSymmetricMonoidal A)
  (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
  (hB : IsSymmetricMonoidalComplete B)
  (hf : ∀ K, IsWeakEquivalence (((toLoopCells A ≫ loopCellsMap f).app (1 : ℕ)).app (op K)))

include hA kA hB hf in
/-- **The map is fully faithful at `⟨1⟩`.** -/
theorem isWeakEquivalence_homSpaceMap_app (x y : ((delooping A).obj (1 : ℕ)).Obj)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMap (f.app (1 : ℕ)) x y).app K) := by
  obtain ⟨e, rfl⟩ := exists_objMap_unitHom x
  obtain ⟨e', rfl⟩ := exists_objMap_unitHom y
  obtain ⟨K⟩ := K
  have kD := fun m => kanComplex_delooping_obj_obj kA m
  have kB : ∀ (m : SegalGamma) M, SSet.KanComplex ((B.obj m).obj M) :=
    fun m M => (hB.2 m).2.1 M.unop
  have sq := f.naturality (SegalGamma.unitHom (1 : ℕ))
  have hg : ∀ e,
      objMap (f.app (1 : ℕ)) (objMap ((delooping A).map (SegalGamma.unitHom (1 : ℕ))) e) =
      objMap (B.map (SegalGamma.unitHom (1 : ℕ))) (objMap (f.app (0 : ℕ)) e) := fun e =>
    congrArg (fun t => (t.app (op (zeroIndex (n + 2)))).app (op ⦋0⦌) e) sq
  have hmap : IsWeakEquivalence ((relHomMap (f.app (0 : ℕ)) (f.app (1 : ℕ)) sq).app (op K)) :=
    IsWeakEquivalence.of_comp_left (isWeakEquivalence_toLoopCells hA kA (1 : ℕ) K) (hf K)
  have hleft := isWeakEquivalence_homSpaceToRelHom
    ((delooping A).map (SegalGamma.unitHom (1 : ℕ))) (kD _) (kD _) e e' K
    (hA.isWeakEquivalence_toUnit_delooping_obj_obj _ _ rfl)
  have hright := isWeakEquivalence_homSpaceToRelHom (B.map (SegalGamma.unitHom (1 : ℕ))) (kB _)
    (kB _) (objMap (f.app (0 : ℕ)) e) (objMap (f.app (0 : ℕ)) e') K
    (hB.1.isWeakEquivalence_toUnit_obj_zero _)
  have key : ∀ {a b : (B.obj (1 : ℕ)).Obj}
      (ha : objMap (f.app (1 : ℕ))
        (objMap ((delooping A).map (SegalGamma.unitHom (1 : ℕ))) e) = a)
      (hb : objMap (f.app (1 : ℕ))
        (objMap ((delooping A).map (SegalGamma.unitHom (1 : ℕ))) e') = b),
      IsWeakEquivalence ((homSpaceMapOfEq (f.app (1 : ℕ)) ha hb).app (op K)) →
      IsWeakEquivalence ((homSpaceMap (f.app (1 : ℕ))
        (objMap ((delooping A).map (SegalGamma.unitHom (1 : ℕ))) e)
        (objMap ((delooping A).map (SegalGamma.unitHom (1 : ℕ))) e')).app (op K)) := by
    rintro a b rfl rfl h
    exact h
  refine key (hg e) (hg e') (IsWeakEquivalence.of_comp_right hright ?_)
  rw [← NatTrans.comp_app,
    homSpaceMapOfEq_comp_homSpaceToRelHom _ _ sq e e' (hg e) (hg e'), NatTrans.comp_app]
  exact hleft.comp hmap

include hA kA hB hf in
/-- **Duals of objects of a looping.**  If the delooping of `A` maps to `B` so that `A` is the
arrows of `B` with ends over `⟨0⟩` and the 1-morphisms of `B⟨1⟩` have adjoints, then `A` has duals
for objects. -/
theorem admitsAdjoints_deloopingSpace_of_loopCells
    (h : ∀ g, IsAdjointable ((B.obj (1 : ℕ)).cells 1) g) :
    AdmitsAdjoints 1 (deloopingSpace A) := by
  refine AdmitsAdjointCells.admitsAdjoints (fun _ => kA _ _) ?_
  intro c
  let i := deloopingValueOneIso A
  let g := mapPoint (cellsMap 1 i.inv) c
  have hX₀ : IsNFoldSegal ((delooping A).obj (1 : ℕ)) := (hA.delooping kA).1 _
  have hh := isWeakEquivalence_homSpaceMap_app f hA kA hB hf
  obtain ⟨z, hz, e, -⟩ := (h (mapPoint (cellsMap 1 (f.app (1 : ℕ))) g)).exists_right
  obtain ⟨ω, hω, e₁, -⟩ := CobordismGeneral.Algebras.exists_isAdjunctionCell_right_of_map
    _ hX₀ (hB.2 _) hh g hz e
  obtain ⟨z', hz', e', -⟩ := (h (mapPoint (cellsMap 1 (f.app (1 : ℕ))) g)).exists_left
  obtain ⟨ω', hω', e₂, -⟩ := CobordismGeneral.Algebras.exists_isAdjunctionCell_left_of_map
    _ hX₀ (hB.2 _) hh g hz' e'
  have hc : mapPoint (cellsMap 1 i.hom) g = c :=
    congrArg (fun t => ((t : deloopingSpace A ⟶ deloopingSpace A).app
      (op ((cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) c) i.inv_hom_id
  exact hc ▸ HasAdjointCells.map (φ := cellsMap 1 i.hom) ⟨⟨ω, hω, e₁⟩, ⟨ω', hω', e₂⟩⟩

/-- The 1-morphisms of the model of a complete target with adjoints are adjointable. -/
theorem isAdjointable_cells_curry_model
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)} (hC : IsSymmetricMonoidalComplete C)
    (hA : AdmitsAdjoints 1 (C.obj (1 : ℕ)))
    (g : levelPoint
      (NUpleSimplicialSpace.cells 1 ((Functor.curry.obj (Local.model C)).obj (1 : ℕ))) 1) :
    IsAdjointable (NUpleSimplicialSpace.cells 1 ((Functor.curry.obj (Local.model C)).obj (1 : ℕ)))
      g := by
  let F : C ⟶ Functor.curry.obj (Local.model C) :=
    Functor.currying.unitIso.hom.app C ≫
      Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))
  have hF : ∀ (m : SegalGamma) k, HigherCat.IsWeakEquivalence ((F.app m).app k) := fun m k =>
    (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, k)))
  exact CobordismGeneral.Values.isAdjointable_cells_of_levelwise
    (X' := (Functor.curry.obj (Local.model C)).obj (1 : ℕ)) (hC.2 (1 : ℕ))
    (F.app (1 : ℕ)) (fun k => hF _ k) (Nat.succ_lt_succ (Nat.succ_pos n)) hA g

/-- **Duals of objects of the looped target**: they exist when the 1-morphisms of the target have
adjoints, once the looped target is symmetric monoidal and is the looping at `⟨1⟩`. -/
theorem admitsAdjoints_deloopingSpace_loopTarget
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)} (hC : IsSymmetricMonoidalComplete C)
    (hA : AdmitsAdjoints 1 (C.obj (1 : ℕ))) (hL : IsSymmetricMonoidal (loopTarget C))
    (hcmp : ∀ K, IsWeakEquivalence
      (((loopRanToLoopCells (Local.model C)).app (1 : ℕ)).app (op K))) :
    AdmitsAdjoints 1 (deloopingSpace (loopTarget C)) := by
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex (((loopTarget C).obj m).obj K) := fun m K =>
    kanComplex_uncurry_loopTarget_obj (Local.isTarget_of_isSymmetricMonoidalComplete hC) (m, K)
  exact admitsAdjoints_deloopingSpace_of_loopCells (A := loopTarget C)
    (B := Functor.curry.obj (Local.model C)) (deloopingRanCounit (Local.model C)) hL kA
    (Local.isSymmetricMonoidalComplete_curry_model hC) hcmp
    (isAdjointable_cells_curry_model hC hA)

end CobordismSingularities.Looping
