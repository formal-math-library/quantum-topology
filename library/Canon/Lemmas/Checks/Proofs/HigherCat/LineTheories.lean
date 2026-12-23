import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FramedTheories
import Canon.Lemmas.HigherCat.UnitCell
import Canon.Lemmas.FurtherProofs.Anomaly.Proofs.PointInvertible
import Canon.Models.FurtherNotions.InvertibleLines

/-!
# The invertible one-dimensional theories

A one-dimensional framed theory with values in vector spaces is determined by its value at the
point, which is any finite-dimensional space. It is invertible exactly when this space is a line.

## Main results

* `Checks.InvertibleTheories.isInvertibleTheory_iff_finrank_eq_one`
* `Checks.InvertibleTheories.exists_theory_isInvertibleTheory_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLurie
open HigherCat.NUpleSimplicialSpace TensorCat

noncomputable section

namespace Checks.InvertibleTheories

section Trivial

variable {n : ℕ} (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (e : (C.obj (0 : ℕ)).Obj)

/-- A unit object is its own inverse. -/
theorem isInvertibleObj_gammaBase : IsInvertibleObj C (gammaBase C e (1 : ℕ)) := by
  refine ⟨gammaBase C e (1 : ℕ), gammaBase C e (2 : ℕ), e, ?_, ?_, ?_⟩
  all_goals
    rw [objMap_map_gammaBase]
    exact IsEquivalentObj.refl _ _

/-- The trivial theory is invertible. -/
theorem isInvertibleTheory_unitObj :
    symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.unitObj A C e) := by
  refine ⟨fun x => ?_, fun j _ _ f => ?_⟩
  · refine Eq.mpr (congrArg (IsInvertibleObj C) (symmMonoidalFun.evalAt_unitObj A C e
      (op (zeroIndex n)) x)) ?_
    rw [unitCell_zeroIndex]
    exact isInvertibleObj_gammaBase C e
  · have h := isInvertible_degenerate ((C.obj (1 : ℕ)).cellLine j)
      (unitCell C e (1 : ℕ) (op ((cellIndexFunctor j n).obj (⦋0⦌, ⦋0⦌))))
    have h₂ : (((C.obj (1 : ℕ)).cellLine j).σ 0).app (op ⦋0⦌)
        (unitCell C e (1 : ℕ) (op ((cellIndexFunctor j n).obj (⦋0⦌, ⦋0⦌)))) =
        unitCell C e (1 : ℕ) (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌))) :=
      unitCell_map_level C e (1 : ℕ) _
    exact ((symmMonoidalFun.evalAt_unitObj A C e
      (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌))) f).trans h₂.symm) ▸ h

end Trivial

section Point

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The value of a theory at the point. -/
abbrev pointValue (Z : (symmMonoidalFun (liftGamma.{u} (PBordFrGamma n n)) C).Obj) :
    (C.obj (1 : ℕ)).Obj :=
  (liftedEvalPoint n C).app (op ⦋0⦌) Z

/-- The value at an object is the value at the corresponding cell. -/
theorem evalObj_app {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (p : (A.obj (1 : ℕ)).Obj)
    (Z : (symmMonoidalFun A C).Obj) : (symmMonoidalFun.evalObj C p).app (op ⦋0⦌) Z =
      (symmMonoidalFun.evalAt C (op (zeroIndex n)) p).app (op ⦋0⦌) Z :=
  congrArg (fun f : (symmMonoidalFun A C).core ⟶ (C.obj (1 : ℕ)).core => f.app (op ⦋0⦌) Z)
    (symmMonoidalFun.evalObj_eq C p)

/-- Framed theories with equivalent values at the point lie in one path component. -/
theorem π₀_mk_eq_of_isEquivalentObj (hn : 1 ≤ n) (hC : IsSymmetricMonoidalComplete C)
    {Z Z' : (symmMonoidalFun (liftGamma.{u} (PBordFrGamma n n)) C).Obj}
    (h : IsEquivalentObj (C.obj (1 : ℕ)) (pointValue Z) (pointValue Z')) :
    SSet.π₀.mk (X := (symmMonoidalFun (liftGamma.{u} (PBordFrGamma n n)) C).core) Z =
      SSet.π₀.mk Z' := by
  obtain ⟨φ, hφ, hw⟩ := AnyUniverse.exists_equivalence_liftedEvalPoint hn hC
  have hφ' : ∀ z, (fullyDualizableCore C hC).ι.app _ (φ.app (op ⦋0⦌) z) = pointValue z :=
    fun z => ConcreteCategory.congr_hom (NatTrans.congr_app hφ _) z
  have h' := (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).1 h
  rw [← hφ' Z, ← hφ' Z'] at h'
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := (hC.2 _).2.1 (zeroIndex n)
  obtain ⟨e⟩ := BraidedDualizability.FFTEngine.nonempty_edge_fullyDualizableCore hC _ _
    (nonempty_edge_of_π₀_mk_eq _ h')
  exact hw.bijective_mapπ₀.1
    ((SSet.mapπ₀_mk _ _).trans ((SSet.π₀.sound e).trans (SSet.mapπ₀_mk _ _).symm))

/-- Every fully dualizable object is the value of a theory at the point. -/
theorem exists_isEquivalentObj_pointValue (hn : 1 ≤ n) (hC : IsSymmetricMonoidalComplete C)
    (x : (C.obj (1 : ℕ)).Obj) (hx : IsFullyDualizable C x) :
    ∃ Z : (symmMonoidalFun (liftGamma.{u} (PBordFrGamma n n)) C).Obj,
      IsEquivalentObj (C.obj (1 : ℕ)) (pointValue Z) x := by
  obtain ⟨φ, hφ, hw⟩ := AnyUniverse.exists_equivalence_liftedEvalPoint hn hC
  let a : (fullyDualizableCore C hC : SSet.{u}) _⦋0⦌ := ⟨x, fun v => by
    rwa [show v = 𝟙 _ from Subsingleton.elim _ _, op_id, (C.obj (1 : ℕ)).core.map_id]⟩
  obtain ⟨z, hz⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk a)
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective z
  refine ⟨Z, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2 ?_⟩
  have h := congrArg (SSet.mapπ₀ (fullyDualizableCore C hC).ι)
    ((SSet.mapπ₀_mk _ _).symm.trans hz)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  exact (congrArg (fun f : (symmMonoidalFun (liftGamma.{u} (PBordFrGamma n n)) C).core ⟶
    (C.obj (1 : ℕ)).core => SSet.π₀.mk (f.app (op ⦋0⦌) Z)) hφ).symm.trans h

end Point

variable (K : Type u) [Field K]

/-- The vector spaces form a complete symmetric monoidal `(∞, 1)`-category. -/
theorem isSymmetricMonoidalComplete_vectGamma : IsSymmetricMonoidalComplete (vectGamma K) :=
  ⟨isSymmetricMonoidal_vectGamma K, isCompleteNFoldSegal_gammaNerve_obj _⟩

/-- **A one-dimensional framed theory with values in vector spaces is invertible exactly when its
value at the point is a line.** -/
theorem isInvertibleTheory_iff_finrank_eq_one
    (Z : (symmMonoidalFun (liftGamma.{u + 1} (PBordFrGamma 1 1)) (vectGamma K)).Obj) :
    symmMonoidalFun.IsInvertibleTheory Z ↔
      Module.finrank K (vectGamma.space K (pointValue Z)) = 1 := by
  constructor
  · intro h
    exact (isInvertibleObj_vectGamma_iff K _).1
      (Eq.mpr (congrArg (IsInvertibleObj (vectGamma K)) (evalObj_app _ Z)) (h.1 _))
  · intro h
    have hC := isSymmetricMonoidalComplete_vectGamma K
    let e : ((vectGamma K).obj (0 : ℕ)).Obj :=
      isoNervePoint (TensorFamily.free K fun _ : Fin 0 => ModuleCat.of K K)
    refine FurtherProofs.isInvertibleTheory_congr_of_π₀_mk_eq hC
      (π₀_mk_eq_of_isEquivalentObj le_rfl hC ?_) (isInvertibleTheory_unitObj _ _ e)
    refine (isEquivalentObj_vectGamma_iff K _ _).2 ?_
    have h₁ : pointValue (symmMonoidalFun.unitObj _ (vectGamma K) e) =
        gammaBase (vectGamma K) e (1 : ℕ) :=
      (evalObj_app _ _).trans ((symmMonoidalFun.evalAt_unitObj _ _ e _ _).trans
        (unitCell_zeroIndex _ e _))
    rw [h₁]
    have h₂ := finrank_space_unit K e (SegalGamma.unitHom (1 : ℕ))
    have := Module.finite_of_finrank_eq_succ h
    have := Module.finite_of_finrank_eq_succ h₂
    exact ⟨LinearEquiv.ofFinrankEq _ _ (h₂.trans h.symm)⟩

/-- **For every finite-dimensional space `V` there is a theory with `V` at the point, invertible
exactly when `V` is a line.** -/
theorem exists_theory_isInvertibleTheory_iff (V : ModuleCat.{u} K) [Module.Finite K V] :
    ∃ Z : (symmMonoidalFun (liftGamma.{u + 1} (PBordFrGamma 1 1)) (vectGamma K)).Obj,
      Nonempty (vectGamma.space K (pointValue Z) ≃ₗ[K] V) ∧
        (symmMonoidalFun.IsInvertibleTheory Z ↔ Module.finrank K V = 1) := by
  obtain ⟨Z, hZ⟩ := exists_isEquivalentObj_pointValue le_rfl
    (isSymmetricMonoidalComplete_vectGamma K) (vectGamma.object K V)
    ((isFullyDualizable_vectGamma_iff K _).2
      (Module.Finite.equiv (vectGamma.spaceObjectEquiv K V).symm))
  obtain ⟨i⟩ := (isEquivalentObj_vectGamma_iff K _ _).1 hZ
  have j := i.trans (vectGamma.spaceObjectEquiv K V)
  exact ⟨Z, ⟨j⟩, by rw [isInvertibleTheory_iff_finrank_eq_one, j.finrank_eq]⟩

end Checks.InvertibleTheories

end
