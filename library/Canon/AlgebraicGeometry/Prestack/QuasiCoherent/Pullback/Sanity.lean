import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Pullback
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.AlgebraicGeometry.Limits

universe w u

open CategoryTheory Opposite Simplicial

noncomputable section

/-- Agreement: on `f : A → B` the functor `A ↦ A-mod` is restriction of scalars along `f`.
Catalogue: ht-con-the-functor-a-a-mod. -/
theorem AlgCat.moduleCatRestrictScalarsPseudofunctor_map (k : Type u) [CommRing k]
    {A B : AlgCat.{u} k} (f : A ⟶ B) :
    ((AlgCat.moduleCatRestrictScalarsPseudofunctor k).map f.op.toLoc).toFunctor =
      ModuleCat.restrictScalars.{u} f.hom.toRingHom :=
  rfl

/-- The value of `A ↦ A-mod` at every `k`-algebra `A` is the category of `A`-modules (not of
`k`-modules).
Catalogue: ht-con-the-functor-a-a-mod. -/
theorem AlgCat.moduleCatRestrictScalarsPseudofunctor_obj (k : Type u) [CommRing k]
    (A : AlgCat.{u} k) :
    Nonempty ((AlgCat.moduleCatRestrictScalarsPseudofunctor k).obj ⟨op A⟩ ≌ ModuleCat.{u} A) :=
  ⟨CategoryTheory.Equivalence.refl⟩

/-- Degenerate case: at the zero algebra (any `A` with `Subsingleton A`) every object of the
value of `A ↦ A-mod` has a subsingleton carrier.
Catalogue: ht-con-the-functor-a-a-mod. -/
theorem AlgCat.moduleCatRestrictScalarsPseudofunctor_obj_subsingleton (k : Type u) [CommRing k]
    (A : AlgCat.{u} k) [Subsingleton A]
    (M : (AlgCat.moduleCatRestrictScalarsPseudofunctor k).obj ⟨op A⟩) :
    Subsingleton (ModuleCat.carrier (M : ModuleCat.{u} A)) :=
  let N : ModuleCat.{u} A := M
  Module.subsingleton A N

namespace AlgebraicGeometry

/-- `QCoh(Spec R) ≃ R-mod` (for `R = k`: `QCoh(Spec k) = k-mod`).
Catalogue: ht-con-quasi-coherent-sheaves-on-an-affine-scheme. -/
theorem AffineScheme.moduleCatPushforwardPseudofunctor_obj_Spec (R : CommRingCat.{u}) :
    Nonempty (AffineScheme.moduleCatPushforwardPseudofunctor.obj
      ⟨AffineScheme.Spec.obj (op R)⟩ ≌ ModuleCat.{u} R) :=
  ⟨ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm⟩

/-- Covariance through `f_*`: `f : S → S'` goes to restriction of scalars along
`Γ(f) : Γ(S') → Γ(S)`.
Catalogue: ht-con-quasi-coherent-sheaves-on-an-affine-scheme. -/
theorem AffineScheme.moduleCatPushforwardPseudofunctor_map {S S' : AffineScheme.{u}}
    (f : S ⟶ S') :
    (AffineScheme.moduleCatPushforwardPseudofunctor.map f.toLoc).toFunctor =
      ModuleCat.restrictScalars.{u} (AffineScheme.Γ.map f.op).hom :=
  rfl

/-- Degenerate case: on the empty affine scheme `Spec 0` every object of `QCoh` has a
subsingleton carrier.
Catalogue: ht-con-quasi-coherent-sheaves-on-an-affine-scheme. -/
theorem AffineScheme.moduleCatPushforwardPseudofunctor_obj_Spec_punit_subsingleton
    (M : AffineScheme.moduleCatPushforwardPseudofunctor.obj
      ⟨AffineScheme.Spec.obj (op (CommRingCat.of PUnit.{u + 1}))⟩) :
    Subsingleton (ModuleCat.carrier (M : ModuleCat.{u}
      (AffineScheme.Γ.obj (op (AffineScheme.Spec.obj (op (CommRingCat.of PUnit.{u + 1}))))))) := by
  let S := AffineScheme.Spec.obj (op (CommRingCat.of PUnit.{u + 1}))
  have : IsEmpty (AffineScheme.forgetToScheme.obj S) :=
    inferInstanceAs (IsEmpty (AlgebraicGeometry.Spec (.of PUnit.{u + 1})))
  have : Subsingleton (AffineScheme.Γ.obj (op S)) :=
    inferInstanceAs (Subsingleton Γ(AffineScheme.forgetToScheme.obj S, ⊤))
  let N : ModuleCat.{u} (AffineScheme.Γ.obj (op S)) := M
  exact Module.subsingleton (AffineScheme.Γ.obj (op S)) N

/-- Morphisms of `(Sch^aff)_{Z,open}` are automatically open embeddings.
Catalogue: ht-con-the-category-of-open-affine-subschemes-of-a-scheme. -/
theorem Scheme.AffineOpenEmbeddings.isOpenImmersion_hom {Z : Scheme.{u}}
    {x y : Z.AffineOpenEmbeddings} (g : x ⟶ y) :
    IsOpenImmersion (AffineScheme.forgetToScheme.map g.hom.left) := by
  have : IsOpenImmersion y.obj.hom := y.property
  have : IsOpenImmersion (AffineScheme.forgetToScheme.map g.hom.left ≫ y.obj.hom) := by
    rw [CostructuredArrow.w g.hom]
    exact x.property
  exact IsOpenImmersion.of_comp _ y.obj.hom

/-- A basic open `D(r) = Spec R[1/r] → Spec R` is an object of `(Sch^aff)_{Spec R,open}`
(it is neither an isomorphism nor a closed embedding in general).
Catalogue: ht-con-the-category-of-open-affine-subschemes-of-a-scheme. -/
theorem Scheme.isAffineOpenEmbedding_basicOpen (R : CommRingCat.{u}) (r : R) :
    (Spec R).IsAffineOpenEmbedding (CostructuredArrow.mk
      (Y := AffineScheme.Spec.obj (op (CommRingCat.of (Localization.Away r))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway r

/-- Degenerate case: the empty scheme has an open affine chart, `Spec 0 → ∅`, so
`(Sch^aff)_{∅,open}` is nonempty.
Catalogue: ht-con-the-category-of-open-affine-subschemes-of-a-scheme. -/
theorem Scheme.AffineOpenEmbeddings.nonempty_empty :
    Nonempty (∅ : Scheme.{u}).AffineOpenEmbeddings := by
  let S := AffineScheme.Spec.obj (op (CommRingCat.of PUnit.{u + 1}))
  have : IsEmpty (AffineScheme.forgetToScheme.obj S) :=
    inferInstanceAs (IsEmpty (Spec (.of PUnit.{u + 1})))
  let z : AffineScheme.forgetToScheme.obj S ⟶ ∅ := isInitialOfIsEmpty.to _
  exact ⟨⟨CostructuredArrow.mk z, isOpenImmersion_of_isEmpty z⟩⟩

/-- `oblv_A ∘ (3.6) = f_*`: restricting the `f_* O_X`-module `f_* M` along `O_Y → f_* O_X` is
Mathlib's direct image of sheaves of modules.
Catalogue: ht-con-comparison-functor-from-qcoh-y-to-a-modules-in-qcoh-y. -/
theorem Scheme.Modules.pushforwardAsModule_restrictScalars {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Scheme.Modules.pushforwardAsModule f ⋙ SheafOfModules.restrictScalars f.toRingCatSheafHom =
      Scheme.Modules.pushforward f :=
  rfl

/-- `(3.6)` sends `O_X` to `A = f_* O_X` itself, as a module over itself.
Catalogue: ht-con-comparison-functor-from-qcoh-y-to-a-modules-in-qcoh-y. -/
theorem Scheme.Modules.pushforwardAsModule_obj_unit {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pushforwardAsModule f).obj (SheafOfModules.unit X.ringCatSheaf) =
      SheafOfModules.unit f.directImageRing :=
  rfl

/-- Degenerate case: for `X` empty, `A = f_* O_X` is zero, so every sheaf of `A`-modules (every
object of the target of (3.6)) has subsingleton sections over every open of `Y`.
Catalogue: ht-con-comparison-functor-from-qcoh-y-to-a-modules-in-qcoh-y. -/
theorem Scheme.Modules.pushforwardAsModule_subsingleton_of_isEmpty {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsEmpty X] (M : SheafOfModules.{u} f.directImageRing) (U : Y.Opens) :
    Subsingleton (M.val.obj (op U)) := by
  have : Subsingleton (f.directImageRing.obj.obj (op U)) :=
    inferInstanceAs (Subsingleton Γ(X, f ⁻¹ᵁ U))
  exact Module.subsingleton (f.directImageRing.obj.obj (op U)) (M.val.obj (op U))

namespace AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)
  (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)

/-- The empty prestack. -/
abbrev initialPrestack : AffineScheme.{u}ᵒᵖ ⥤ Type u := (Functor.const _).obj PEmpty

/-- Degenerate case: `QCoh*_PreStk` sends the empty prestack to the point (a limit over the empty
diagram): any two `n`-simplices of `QCoh(∅)` agree.
Catalogue: ht-con-pullback-of-quasi-coherent-sheaves. -/
theorem qcohFunctor_obj_initial (n : SimplexCategoryᵒᵖ)
    (α β : (Q.qcohFunctor.obj (op initialPrestack.{u})).obj n) : α = β :=
  Subtype.ext (NatTrans.ext (funext fun i => PEmpty.elim i.2))

variable {Y} in
/-- `QCoh*_PreStk(f)` is `f^*`: for `f : Y' → Y` and an affine point `y' : S → Y'`,
`y'^* ∘ f^* = (f ∘ y')^*`.
Catalogue: ht-con-pullback-of-quasi-coherent-sheaves. -/
theorem qcohFunctor_map_restrict {Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y' ⟶ Y)
    (i : Y'.Elements) :
    Q.qcohFunctor.map f.op ≫ Q.restrict Y' i = Q.restrict Y ((CategoryOfElements.map f).obj i) := by
  ext n : 2
  rfl

variable {Y} in
/-- `f^* O_Y = O_{Y'}`.
Catalogue: ht-con-pullback-of-quasi-coherent-sheaves. -/
theorem qcohFunctor_map_unit {Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y' ⟶ Y) :
    (Q.qcohFunctor.map f.op).app _ (Q.unit Y) = Q.unit Y' :=
  Subtype.ext (NatTrans.ext (funext fun _ => SSet.comp_const _ _))

end AffineQCoh

end AlgebraicGeometry

end
