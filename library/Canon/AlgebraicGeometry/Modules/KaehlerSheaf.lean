import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Elements
/-!
# Exterior powers of sheaves of modules and relative differentials

The exterior powers of a presheaf of modules, and of a sheaf of modules on a scheme. For a morphism
of schemes `f : X ⟶ S` the file defines the sheaf of relative differentials `Ω_{X/S}`, its universal
derivation `O_X → Ω_{X/S}`, and the sheaves of relative differential forms `Ω^j_{X/S}`.
-/

universe u

open CategoryTheory Opposite

namespace PresheafOfModules

variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- The sections `O(U)` of a presheaf of commutative rings, read through `forget₂`, form a
commutative ring.
Original citation: Hartshorne, Algebraic Geometry.
See more: Schnell, Complex Manifolds.
Catalogue: nt-def-sheaf-of-differential. -/
local instance (X : Cᵒᵖ) : CommRing ((R ⋙ forget₂ _ RingCat).obj X) :=
  inferInstanceAs (CommRing (R.obj X))

/-- The exterior power `∧^n M` of a presheaf of modules over a presheaf of commutative rings `R`:
`U ↦ ∧^n_{R(U)} M(U)`, with restriction `m₁ ∧ ⋯ ∧ mₙ ↦ m₁|_V ∧ ⋯ ∧ mₙ|_V`.
Original citation: Hartshorne, Algebraic Geometry.
See more: Stacks Project, Tags 01CG and 08RP.
Catalogue: nt-def-sheaf-of-differential. -/
noncomputable def exteriorPower (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) (n : ℕ) :
    PresheafOfModules.{u} (R ⋙ forget₂ _ _) :=
  let φ : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y), AlternatingMap (R.obj X) (M.obj X)
      ((ModuleCat.restrictScalars ((R ⋙ forget₂ _ RingCat).map f).hom).obj
        ((M.obj Y).exteriorPower n)) (Fin n) := fun f =>
    { toFun := fun m => _root_.exteriorPower.ιMulti _ n (fun i => M.restrictₛₗ f (m i))
      map_update_add' := fun m i x y => by
        simp only [Function.apply_update (fun _ => M.restrictₛₗ f), map_add]
        exact (_root_.exteriorPower.ιMulti _ n).map_update_add _ i _ _
      map_update_smul' := fun m i c x => by
        simp only [Function.apply_update (fun _ => M.restrictₛₗ f), LinearMap.map_smulₛₗ]
        exact (_root_.exteriorPower.ιMulti _ n).map_update_smul _ i _ _
      map_eq_zero_of_eq' := fun m i j h hij =>
        (_root_.exteriorPower.ιMulti _ n).map_eq_zero_of_eq _ (congrArg _ h) hij }
  { obj X := (M.obj X).exteriorPower n
    map {X Y} f := ModuleCat.ofHom
        (Y := (ModuleCat.restrictScalars ((R ⋙ forget₂ _ RingCat).map f).hom).obj
          ((M.obj Y).exteriorPower n))
      (_root_.exteriorPower.alternatingMapLinearEquiv (φ f))
    map_id X := by
      refine ModuleCat.hom_ext (_root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun m => ?_))
      erw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
        ModuleCat.hom_ofHom, _root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      exact congrArg (_root_.exteriorPower.ιMulti _ n) (funext fun i => by
        show M.map (𝟙 X) (m i) = m i
        rw [map_id]; rfl)
    map_comp {X Y Z} f g := by
      refine ModuleCat.hom_ext (_root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun m => ?_))
      erw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
        ModuleCat.hom_ofHom, _root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      show _ = _root_.exteriorPower.alternatingMapLinearEquiv (φ g)
        (_root_.exteriorPower.alternatingMapLinearEquiv (φ f) (_root_.exteriorPower.ιMulti _ n m))
      rw [_root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      exact (congrArg (_root_.exteriorPower.ιMulti _ n)
        (funext fun i => by
          show M.map (f ≫ g) (m i) = M.map g (M.map f (m i))
          rw [map_comp]; rfl)).trans
          (_root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (φ g)
            (fun i => M.map f (m i))).symm }

end PresheafOfModules

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

/-- The exterior power `∧^n_{O_X} M` of a sheaf of `O_X`-modules: the sheaf associated to the
presheaf `U ↦ ∧^n_{Γ(X, U)} Γ(M, U)`.
Original citation: Hartshorne, Algebraic Geometry.
See more: Stacks Project, Tags 01CG and 08RP.
Catalogue: nt-def-sheaf-of-differential. -/
noncomputable def Modules.exteriorPower (M : X.Modules) (n : ℕ) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModules.exteriorPower (R := X.presheaf) M.val n)

/-- The adjunct `f⁻¹O_S → O_X` of `f^# : O_S → f_* O_X` under the adjunction `f⁻¹ ⊣ f_*` of
presheaves of commutative rings (`f⁻¹` the presheaf inverse image, a left Kan extension).
Original citation: Hartshorne, Algebraic Geometry.
See more: Stacks Project, Tags 01CG and 08RP.
Catalogue: nt-def-sheaf-of-differential. -/
noncomputable def Hom.inverseImageAdjunct (f : X ⟶ S) :
    (TopCat.Presheaf.pullback CommRingCat.{u} f.base).obj S.presheaf ⟶ X.presheaf :=
  ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).homEquiv _ _).symm f.c

/-- The presheaf of relative differentials of `f : X ⟶ S`: the presheaf of `O_X`-modules
`U ↦ Ω_{O_X(U)/(f⁻¹O_S)(U)}`, for the adjunct `f⁻¹O_S → O_X` of `f^# : O_S → f_* O_X`.
Original citation: Hartshorne, Algebraic Geometry.
See more: Stacks Project, Tags 01CG and 08RP.
Catalogue: nt-def-sheaf-of-differential. -/
noncomputable def Hom.relativeDifferentialsPresheaf (f : X ⟶ S) : X.PresheafOfModules :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
    (((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).homEquiv _ _).symm
      f.c)

/-- The sheaf of relative differentials `Ω_{X/S}` of a morphism of schemes `f : X ⟶ S`: the sheaf
of `O_X`-modules associated to `U ↦ Ω_{O_X(U)/(f⁻¹O_S)(U)}`.
Original citation: Hartshorne, Algebraic Geometry.
See more: Stacks Project, Tags 01CG and 08RP.
Catalogue: nt-def-sheaf-of-differential. -/
noncomputable def Hom.relativeDifferentialsSheaf (f : X ⟶ S) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj f.relativeDifferentialsPresheaf

/-- The universal derivation `d_{X/S} : O_X → Ω_{X/S}` of `f : X ⟶ S`: the universal derivation
`O_X → Ω^pre_{X/S}` of the presheaf `U ↦ Ω_{O_X(U)/(f⁻¹O_S)(U)}`, followed by the sheafification
unit `Ω^pre_{X/S} → Ω_{X/S}`. It is a derivation over the adjunct `f⁻¹O_S → O_X`, so it kills
`f⁻¹O_S`. Its target is spelled as the sheafification of `Ω^pre_{X/S}`, which is
`relativeDifferentialsSheaf f` by definition.
Original citation: Hartshorne, Algebraic Geometry.
See more: Stacks Project, Tags 01CG and 08RP.
Catalogue: nt-def-sheaf-of-differential. -/
noncomputable def Hom.relativeDifferentialsSheafDerivation (f : X ⟶ S) :
    ((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).obj
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        (PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
          f.inverseImageAdjunct))).Derivation' f.inverseImageAdjunct :=
  (PresheafOfModules.DifferentialsConstruction.derivation' f.inverseImageAdjunct).postcomp
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      (PresheafOfModules.DifferentialsConstruction.relativeDifferentials' f.inverseImageAdjunct))

/-- The sheaf of relative `j`-forms `Ω^j_{X/S} = ∧^j_{O_X} Ω_{X/S}` of `f : X ⟶ S`.
Original citation: Hartshorne, Algebraic Geometry.
See more: Stacks Project, Tags 01CG and 08RP.
Catalogue: nt-def-sheaf-of-differential. -/
noncomputable def Hom.relativeDifferentialForms (f : X ⟶ S) (j : ℕ) : X.Modules :=
  f.relativeDifferentialsSheaf.exteriorPower j

end AlgebraicGeometry.Scheme
