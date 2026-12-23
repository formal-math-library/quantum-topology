import Canon.CobordismSingularities.Proofs.Looping.Connected

/-!
# The delooping is unique

A symmetric monoidal higher category with one object up to isomorphism is the delooping of its
loops. So the connected delooping of `A` is the only one with one object whose loops are `A`.

* `HigherCat.nonempty_delooping_iso`
-/

open CategoryTheory CartesianMonoidalCategory Simplicial Opposite
open CobordismSingularities.Looping

namespace HigherCat

/-- A map of `Γ`-objects that is an equivalence at every level is one on deloopings. -/
theorem isIso_ho_map_deloopingMap {d : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (a : A ⟶ B) (ha : ∀ m K, IsWeakEquivalence ((a.app m).app K)) :
    IsIso ((ho (d + 1)).map (deloopingMap a)) :=
  isIso_ho_map _ fun _ _ ↦ ha _ _

/-- **The delooping is the only one.** Let `C` be a symmetric monoidal (n+1)-fold Segal space whose
spaces of objects are contractible and whose loops are `A`. Then `C` is the delooping of `A`, up to
equivalence. -/
theorem nonempty_delooping_iso {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (hC : IsSymmetricMonoidal C)
    (h₀ : ∀ (m : SegalGamma) (L : Fin (n + 1) → SimplexCategory), L 0 = ⦋0⦌ →
      IsWeakEquivalence (toUnit ((C.obj m).obj (op L))))
    {e : (C.obj (0 : ℕ)).Obj} (f : loopGamma 1 C e ⟶ A)
    (hf : ∀ m K, IsWeakEquivalence ((f.app m).app K)) :
    Nonempty ((ho (n + 1)).obj (delooping A) ≅ (ho (n + 1)).obj C) := by
  have kC := fun m K ↦ (isTarget_of_isSymmetricMonoidal hC).kan (m, K)
  have kM := fun m K ↦ (CobordismLow.Local.isInjectivelyFibrant_model
    (isTarget_of_isSymmetricMonoidal hC)).kanComplex_obj (m, K)
  have := isIso_ho_map_deloopingMap f hf
  have := isIso_ho_map_deloopingMap _ (isWeakEquivalence_loopGammaToLoopCells_app hC e)
  have := isIso_ho_map_deloopingMap (loopCellsMap (toModel C)) fun m K ↦
    NUpleSimplicialSpace.isWeakEquivalence_relHomMap_app _ _ ((toModel C).naturality _) (kC _)
      (kC _) (kM _) (kM _) (isWeakEquivalence_toModel_app _) (isWeakEquivalence_toModel_app _) K
  have := isIso_ho_map_deloopingMap _ (isWeakEquivalence_loopTargetToLoopCells hC)
  have i := isIso_ho_map _ (isWeakEquivalence_deloopingRanCounit hC h₀)
  have := isIso_ho_map (toModel C) isWeakEquivalence_toModel_app
  exact ⟨(asIso ((ho (n + 1)).map (deloopingMap f))).symm ≪≫
    asIso ((ho (n + 1)).map (deloopingMap (loopGammaToLoopCells C e))) ≪≫
    asIso ((ho (n + 1)).map (deloopingMap (loopCellsMap (toModel C)))) ≪≫
    (asIso ((ho (n + 1)).map (deloopingMap (loopTargetToLoopCells C)))).symm ≪≫
    @asIso _ _ _ _ _ i ≪≫
    (asIso ((ho (n + 1)).map (toModel C))).symm⟩

end HigherCat
