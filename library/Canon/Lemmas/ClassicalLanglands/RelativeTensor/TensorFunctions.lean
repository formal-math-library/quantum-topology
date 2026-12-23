import Canon.ClassicalLanglands.TensorSheaf
import Canon.Lemmas.ClassicalLanglands.RelativeTensor.SheafTensorHom

/-!
# The tensor product with the functions

For `p : Z ⟶ X` and an `O_Z`-module `P`, multiplication `t ⊗ a ↦ a t` is an isomorphism
`p^* O_X ⊗ P ≅ P`.

## Main results

* `ClassicalLanglands.ConnectionAlong.nonempty_tensorSheaf_structureModule_iso`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands.ConnectionAlong

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

variable (p : Z ⟶ X) (P : Z.left.Modules)

/-- The presheaf of modules underlying the structure sheaf as a D-module. -/
abbrev functionsPresheaf (X : Over (Spec (CommRingCat.of k))) :
    PresheafOfModules.{u} X.left.ringCatSheaf.obj :=
  underlyingModule (structureModule X)

/-- The product `(t, a) ↦ a t` on the sections over one open. -/
def multiplyPair {V : Z.left.Opens} (U : RelativeBimodule.Nhds p.left.base V) :
    Γ(P, V) →+ Γ(X.left, U.1) →+ Γ(P, V) :=
  AddMonoidHom.mk' (fun t => AddMonoidHom.mk' (fun a => pullSection p U.2 a • t) fun a b =>
      (congrArg (fun r : Γ(Z.left, V) => r • t) (map_add (pullSection p U.2) a b)).trans
        (add_smul _ _ t))
    fun t t' => AddMonoidHom.ext fun _ => smul_add _ t t'

/-- Multiplication is defined on the tensor product with the functions. -/
theorem exists_multiply : ∃ ψ : tensorSheaf p P (structureModule X) ⟶ P,
    ∀ (V : Z.left.Opens) (U : RelativeBimodule.Nhds p.left.base V) (t : Γ(P, V))
      (a : Γ(X.left, U.1)),
      ψ.val.app (op V) ((moduleBimodule p P).sheafTmul (M := functionsPresheaf X) U t a) =
        pullSection p U.2 a • t :=
  (moduleBimodule p P).exists_sheafTensor_hom (M := functionsPresheaf X) P
    (fun V U => multiplyPair p P U)
    (fun V U (s : Γ(Z.left, V)) (t : Γ(P, V)) (a : Γ(X.left, U.1)) =>
      smul_comm (pullSection p U.2 a) s t)
    (fun V U (r : Γ(X.left, U.1)) (t : Γ(P, V)) (a : Γ(X.left, U.1)) => by
      change pullSection p U.2 a • (pullSection p U.2 r • t : Γ(P, V)) =
        pullSection p U.2 (restrictSections X le_rfl r * a) • t
      rw [restrictSections_self, map_mul, smul_smul, mul_comm])
    (fun V _ U' j (t : Γ(P, V)) _ => (congrArg (fun r : Γ(Z.left, V) => r • t)
      (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE p.left U'.2 j.op) _)).symm)
    (fun V V' i U t a => (Scheme.Modules.map_smul P i (pullSection p U.2 a) t).trans
      (congrArg (fun r : Γ(Z.left, V') => r • restrictModuleSection P i.le t)
        (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map p.left U.2 i.op) a)))

/-- The class of `t ⊗ 1` over one open. -/
def tmulOne (V : Z.left.Opens) :
    Γ(P, V) →+ (moduleBimodule p P).TensorObj (functionsPresheaf X) V :=
  AddMonoidHom.mk' (fun t => (moduleBimodule p P).tmul (M := functionsPresheaf X)
    ⟨⊤, fun _ _ => trivial⟩ t (1 : Γ(X.left, ⊤)))
    fun t t' => (moduleBimodule p P).add_tmul _ t t' _

lemma tmul_eq_tmulOne {V : Z.left.Opens} (U : RelativeBimodule.Nhds p.left.base V) (t : Γ(P, V))
    (a : Γ(X.left, U.1)) :
    (moduleBimodule p P).tmul (M := functionsPresheaf X) U t a =
      tmulOne p P V (pullSection p U.2 a • t) := by
  refine Eq.trans ?_ (((moduleBimodule p P).act_tmul (M := functionsPresheaf X) U a t
    (1 : Γ(X.left, U.1))).symm.trans (Eq.trans ?_ ((moduleBimodule p P).tmul_map
      (M := functionsPresheaf X) (V := ⟨⊤, fun _ _ => trivial⟩) (V' := U) (homOfLE le_top)
      (show Γ(P, V) from pullSection p U.2 a • t) (1 : Γ(X.left, ⊤)))))
  · refine congrArg _ (?_ : a = restrictSections X le_rfl a * 1)
    rw [restrictSections_self, mul_one]
  · exact congrArg _ (map_one (restrictSections X le_top)).symm

lemma tmulOne_bijective (V : Z.left.Opens) : Function.Bijective (tmulOne p P V) := by
  obtain ⟨ψ, hψ⟩ := exists_multiply p P
  let g : (moduleBimodule p P).TensorObj (functionsPresheaf X) V →+ Γ(P, V) :=
    (ψ.val.app (op V)).hom.toAddMonoidHom.comp
      ((toSheafify (Opens.grothendieckTopology Z.left)
        ((moduleBimodule p P).tensorObj (functionsPresheaf X)).presheaf).app (op V)).hom
  refine Function.bijective_iff_has_inverse.2 ⟨g, fun t => ?_, fun x => ?_⟩
  · refine (hψ V _ t 1).trans ?_
    rw [map_one, one_smul]
  · refine DFunLike.congr_fun ((moduleBimodule p P).tensor_ext
      (φ := (tmulOne p P V).comp g) (ψ := .id _) fun U t a => ?_) x
    exact (congrArg (tmulOne p P V) (hψ V U t a)).trans (tmul_eq_tmulOne p P U t a).symm

/-- The map `t ↦ t ⊗ 1` of presheaves of modules. -/
def toTensorFunctions : P.val ⟶ (moduleBimodule p P).tensorObj (functionsPresheaf X) :=
  PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom (tmulOne p P V.unop)
      naturality _ _ i := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun t =>
        ((moduleBimodule p P).restrict_tmul (M := functionsPresheaf X) i.unop
          ⟨⊤, fun _ _ => trivial⟩ t (1 : Γ(X.left, ⊤))).symm) }
    fun _ s t => ((moduleBimodule p P).smul_tmul (M := functionsPresheaf X)
      ⟨⊤, fun _ _ => trivial⟩ s t (1 : Γ(X.left, ⊤))).symm

/-- The tensor product with the functions is the module itself. -/
theorem nonempty_tensorSheaf_structureModule_iso :
    Nonempty (tensorSheaf p P (structureModule X) ≅ P) := by
  have : IsIso ((PresheafOfModules.toPresheaf _).map (toTensorFunctions p P)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun V =>
      (ConcreteCategory.isIso_iff_bijective _).2 (tmulOne_bijective p P V.unop)
  have := isIso_of_reflects_iso (toTensorFunctions p P) (PresheafOfModules.toPresheaf _)
  exact ⟨(PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)).mapIso
    (asIso (toTensorFunctions p P)).symm ≪≫ (asIso (PresheafOfModules.sheafificationAdjunction
      (𝟙 Z.left.ringCatSheaf.obj)).counit).app P⟩

end ClassicalLanglands.ConnectionAlong
