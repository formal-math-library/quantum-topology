import Canon.ClassicalLanglands.TensorSheaf
import Canon.ClassicalLanglands.ConnectionAlong.Sanity
import Canon.Lemmas.ClassicalLanglands.Fourier.TensorAffine
import Canon.Lemmas.ClassicalLanglands.RelativeTensor.TensorFunctions

/-!
# Tests for the tensor product of a module with a D-module pulled back

The product with zero on either side is zero, and functions on `X` move across the product. The
product with the functions is the module itself; on the tangent point it is not zero. For
quasi-coherent modules it is the tensor product of the inverse image with the module.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry Limits

namespace ClassicalLanglands.TensorSheafSanity

open ConnectionAlong ConnectionAlongSanity

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- The product with a zero D-module is zero. -/
theorem tensorSheaf_isZero (p : Z ⟶ X) (P : Z.left.Modules)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsZero M) :
    IsZero (tensorSheaf p P M) := by
  have : (forgetAction X).Additive := { map_add := rfl }
  exact (moduleBimodule p P).sheafTensor.map_isZero
    ((SheafOfModules.forget _).map_isZero ((forgetAction X).map_isZero hM))

lemma eq_zero_of_isZero {Y : Scheme.{u}} {N : Y.Modules} (h : IsZero N) {V : Y.Opens}
    (s : Γ(N, V)) : s = 0 :=
  @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero ((SheafOfModules.forget _ ⋙
    PresheafOfModules.evaluation _ (op V)).map_isZero h)) _ _

variable (p : Z ⟶ X) (P : Z.left.Modules)

/-- The product with a zero module is zero. -/
theorem tensorSheaf_isZero_right (hP : IsZero P)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) : IsZero (tensorSheaf p P M) := by
  have := (PresheafOfModules.sheafificationAdjunction
    (𝟙 Z.left.ringCatSheaf.obj)).left_adjoint_additive
  refine (PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)).map_isZero
    (X := (moduleBimodule p P).tensorObj (underlyingModule M))
    ((IsZero.iff_id_eq_zero _).2 (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
      (LinearMap.ext fun x => ?_)))
  refine DFunLike.congr_fun ((moduleBimodule p P).tensor_ext (M := underlyingModule M)
    (U := V.unop) (φ := AddMonoidHom.id _) (ψ := 0) fun U (t : Γ(P, V.unop)) m => ?_) x
  have ht : t = (0 : Γ(Z.left, V.unop)) • t :=
    (eq_zero_of_isZero hP t).trans (eq_zero_of_isZero hP _).symm
  exact (congrArg (fun t => (moduleBimodule p P).tmul (M := underlyingModule M) U t m) ht).trans
    (((moduleBimodule p P).smul_tmul U 0 t m).symm.trans (zero_smul _ _))

variable {p P}

/-- The section `t ⊗ m` of the product. -/
def tensorClass {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens}
    {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (t : Γ(P, V)) (m : DSections M U) :
    Γ(tensorSheaf p P M, V) :=
  (moduleBimodule p P).sheafTmul (M := underlyingModule M) ⟨U, h⟩ t m

/-- Functions on `X` move across the product: `a t ⊗ m = t ⊗ a m`. -/
theorem tensorClass_pullSection {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (a : Γ(X.left, U)) (t : Γ(P, V))
    (m : DSections M U) :
    tensorClass h (pullSection p h a • t) m = tensorClass h t (functionSMul M a m) :=
  congrArg _ ((moduleBimodule p P).act_tmul (M := underlyingModule M) ⟨U, h⟩ a t m)

variable (p P) in
/-- The product with the functions on `X` is the module itself. -/
theorem nonempty_functions_iso : Nonempty (tensorSheaf p P (structureModule X) ≅ P) :=
  nonempty_tensorSheaf_structureModule_iso p P

/-- On the tangent point the product of the functions with themselves is not zero. -/
theorem tensorSheaf_tangentPoint_not_isZero (K : Type u) [Field K] :
    ¬ IsZero (tensorSheaf (𝟙 (tangentPoint K)) (functionsModule (tangentPoint K))
      (structureModule (tangentPoint K))) := fun h => by
  obtain ⟨e⟩ := nonempty_functions_iso (𝟙 (tangentPoint K)) (functionsModule (tangentPoint K))
  exact eps_ne_zero K (eq_zero_of_isZero (N := functionsModule (tangentPoint K)) (V := ⊤)
    (h.of_iso e.symm) (eps K))

/-- For quasi-coherent modules it is the inverse image of the D-module tensored with the
module. -/
theorem nonempty_tensorSheaf_iso (p : Z ⟶ X) (P : Z.left.Modules) [P.IsQuasicoherent]
    (M : DModule X) : Nonempty (tensorSheaf p P M.obj ≅ Scheme.Modules.tensorObj
      ((Scheme.Modules.pullback p.left).obj ((forgetAction X).obj M.obj)) P) :=
  have : ((forgetAction X).obj M.obj : X.left.Modules).IsQuasicoherent := M.property
  have := isIso_moduleTensorComparison p ((forgetAction X).obj M.obj) P
  ⟨asIso (moduleTensorComparison p ((forgetAction X).obj M.obj) P)⟩

end ClassicalLanglands.TensorSheafSanity

end
