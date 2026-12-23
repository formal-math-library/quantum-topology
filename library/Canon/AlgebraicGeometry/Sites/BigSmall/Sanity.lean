import Canon.AlgebraicGeometry.Sites.BigSmall
import Mathlib.AlgebraicGeometry.Morphisms.Etale

universe u

open CategoryTheory Opposite Bicategory Limits ZeroObject

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- On the small étale site, the sections of `F_et` over the terminal object `X → X` are the
global sections of `F`: `Hom(O_X, F) ≃ Γ(X, F)`. -/
theorem nonempty_extendAlong_etaleForget_obj_id_equiv_sections (F : X.Modules) :
    Nonempty ((extendAlong (Etale.forget X) F).obj (op (Etale.mk (𝟙 X))) ≃
      SheafOfModules.sections F) :=
  ⟨(Pseudofunctor.presheafHomObjHomEquiv
    (F := Modules.pseudofunctor.comp Adj.forget₁)).symm.trans
      (SheafOfModules.unitHomEquiv F)⟩

/-- The extension of the zero module has a single section over the terminal object. -/
theorem subsingleton_extendAlong_zero_obj_id :
    Subsingleton ((extendAlong (𝟭 (Over X)) (0 : X.Modules)).obj (op (Over.mk (𝟙 X)))) :=
  (Pseudofunctor.presheafHomObjHomEquiv
    (F := Modules.pseudofunctor.comp Adj.forget₁)).symm.subsingleton_congr.mpr
      ⟨fun φ ψ ↦ (isZero_zero X.Modules).eq_of_tgt φ ψ⟩

/-- On the fpqc site, the sections of `F_fpqc` over `X → X` are the global sections of `F`:
`Hom(O_X, F) ≃ Γ(X, F)`. -/
theorem nonempty_extendFpqc_obj_id_equiv_sections (F : X.Modules) :
    Nonempty ((extendFpqc F).obj (op (Over.mk (𝟙 X))) ≃ SheafOfModules.sections F) :=
  ⟨(Pseudofunctor.presheafHomObjHomEquiv
    (F := Modules.pseudofunctor.comp Adj.forget₁)).symm.trans
      (SheafOfModules.unitHomEquiv F)⟩

/-- The fpqc extension of the zero module has a single section over every `X`-scheme
`p : U → X`: `p^* 0` is a zero object, since `p^*` is a left adjoint. -/
theorem subsingleton_extendFpqc_zero_obj (U : Over X) :
    Subsingleton ((extendFpqc (0 : X.Modules)).obj (op U)) := by
  have : (Scheme.Modules.pullback U.hom).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  exact ⟨fun φ ψ ↦
    ((Scheme.Modules.pullback U.hom).map_isZero (isZero_zero _)).eq_of_tgt φ ψ⟩

/-- The fpqc extension restricts, along the inclusion of the small étale site, to the étale
extension `F_et`. -/
theorem etaleForget_op_comp_extendFpqc (F : X.Modules) :
    (Etale.forget X).op ⋙ extendFpqc F = extendAlong (Etale.forget X) F :=
  rfl

end AlgebraicGeometry.Scheme.Modules
