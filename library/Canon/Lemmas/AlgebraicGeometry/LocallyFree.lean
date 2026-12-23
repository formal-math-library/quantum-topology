/-
Vector bundles as locally free sheaves.
-/
import Canon.AlgebraicGeometry.Modules.VectorBundle

/-!
# Vector bundles as locally free sheaves

A sheaf of modules on a scheme is a vector bundle exactly when each point has an open neighbourhood
on which it is isomorphic to a finite power of the structure sheaf.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isVectorBundle_iff_exists_restrict_iso`: the characterisation.
-/

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The equivalence of the modules over an open with those on the open sends free sheaves to free
sheaves. -/
theorem nonempty_overEquiv_free_iso (U : X.Opens) (I : Type u) :
    Nonempty ((overEquiv U).functor.obj (SheafOfModules.free (R := X.ringCatSheaf.over U) I) ≅
      SheafOfModules.free (R := (U : Scheme.{u}).ringCatSheaf) I) := by
  let F : SheafOfModules (X.ringCatSheaf.over U) ⥤ SheafOfModules (U : Scheme.{u}).ringCatSheaf :=
    (overEquiv U).functor
  have : PreservesColimitsOfShape (Discrete I) F :=
    (overEquiv U).toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  exact ⟨(SheafOfModules.mapFreeIso F I (Iso.refl _)).symm⟩

/-- A sheaf is free on an open exactly when it has generating sections over it that are a basis. -/
theorem exists_generatingSections_iff {M : X.Modules} (U : X.Opens) (I : Type u) :
    Nonempty (M.restrict U.ι ≅ SheafOfModules.free (R := (U : Scheme.{u}).ringCatSheaf) I) ↔
      ∃ σ : (SheafOfModules.over M U).GeneratingSections, IsIso σ.π ∧ Nonempty (σ.I ≃ I) := by
  let iso : (overEquiv U).functor.obj (SheafOfModules.over M U) ≅ M.restrict U.ι :=
    (overFunctorEquiv U).app M
  obtain ⟨f⟩ := nonempty_overEquiv_free_iso U I
  constructor
  · rintro ⟨e⟩
    let g : SheafOfModules.free I ≅ SheafOfModules.over M U :=
      ((overEquiv U).functor.preimageIso (iso ≪≫ e ≪≫ f.symm)).symm
    refine ⟨(SheafOfModules.free.generatingSections I).ofEpi g.hom, ?_, ⟨Equiv.refl _⟩⟩
    rw [SheafOfModules.GeneratingSections.ofEpi_π]
    have : IsIso (SheafOfModules.free.generatingSections (R := X.ringCatSheaf.over U) I).π :=
      inferInstance
    exact IsIso.comp_isIso' this (Iso.isIso_hom g)
  · rintro ⟨σ, hσ, ⟨ε⟩⟩
    exact ⟨iso.symm ≪≫ (overEquiv U).functor.mapIso ((asIso σ.π).symm ≪≫
      SheafOfModules.freeFunctor.mapIso ε.toIso) ≪≫ f⟩

/-- **Vector bundles are the locally free sheaves of finite rank**: each point has an open
neighbourhood on which the module is isomorphic to `O^n` for some `n`. -/
theorem isVectorBundle_iff_exists_restrict_iso {M : X.Modules} :
    M.IsVectorBundle ↔ ∀ x : X, ∃ (U : X.Opens) (n : ℕ), x ∈ U ∧ Nonempty (M.restrict U.ι ≅
      SheafOfModules.free (R := (U : Scheme.{u}).ringCatSheaf) (ULift.{u} (Fin n))) := by
  constructor
  · rintro ⟨q, hq, hf⟩ x
    obtain ⟨V, f, ⟨i, ⟨g⟩⟩, hx⟩ := q.coversTop ⊤ x trivial
    have := (hf.isFiniteType i).finite
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (q.generators i).I
    exact ⟨q.X i, n, g.le hx, (exists_generatingSections_iff _ _).2
      ⟨q.generators i, hq.isIso i, ⟨e.trans Equiv.ulift.symm⟩⟩⟩
  · intro h
    choose U n hx hU using h
    choose σ hσ ε using fun x => (exists_generatingSections_iff _ _).1 (hU x)
    let q : SheafOfModules.LocalGeneratorsData.{u} M :=
      { I := X, X := U, generators := σ
        coversTop := (Opens.coversTop_iff (T := X) U).2
          (top_unique fun x _ => Opens.mem_iSup.2 ⟨x, hx x⟩) }
    exact ⟨q, { isIso := hσ },
      { isFiniteType := fun x => { finite := Finite.of_equiv _ (ε x).some.symm } }⟩

end AlgebraicGeometry.Scheme.Modules
