import Canon.DerivedGeometry.DModules
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Maps of D-modules over maps of schemes

A map of left D-modules over `f : Y ⟶ X` from `M` on `X` to `N` on `Y` is a map of `O`-modules
`M → f_* N` that respects the connections. For smooth `X` and `Y` over a field of characteristic
zero these are the `D_Y`-linear maps out of the inverse image `O_Y ⊗ f⁻¹M` with its induced action
of `D_Y`. Complexes of quasi-coherent D-modules on varying schemes form a category with these maps,
over the opposite of the category of schemes; inverting quasi-isomorphisms on each scheme turns its
coCartesian maps into derived inverse images.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

variable {k : Type u} [CommRing k]

section Connection

variable {X : Over (Spec (CommRingCat.of k))} (M : SheafOfModules.{u} (differentialOperatorSheaf X))

attribute [local instance] sectionsAlgebra

/-- The sections of a sheaf of D-modules on an open. -/
abbrev DSections (U : X.left.Opens) : Type u :=
  M.val.obj (op U)

/-- Restriction of sections of a sheaf of D-modules. -/
def restrictDSection {U U' : X.left.Opens} (h : U' ≤ U) : DSections M U →+ DSections M U' :=
  (M.val.presheaf.map (homOfLE h).op).hom

/-- An operator on `U` acting on a sheaf of D-modules. -/
def operatorSMul {U : X.left.Opens} (v : differentialOperatorsOn X U) (m : DSections M U) :
    DSections M U :=
  HSMul.hSMul (α := (differentialOperatorSheaf X).obj.obj (op U)) v m

/-- A function acting on a sheaf of D-modules. -/
def functionSMul {U : X.left.Opens} (a : Γ(X.left, U)) (m : DSections M U) : DSections M U :=
  operatorSMul M (mulOn X U a) m

/-- A vector field on an open, as a differential operator: it obeys the Leibniz rule on every
smaller open. -/
def IsVectorField {U : X.left.Opens} (v : differentialOperatorsOn X U) : Prop :=
  ∀ (V : {V : X.left.Opens // V ≤ U}) (a b : Γ(X.left, V.1)),
    v.1 V (a * b) = a * v.1 V b + b * v.1 V a

/-- `∑ i, d(a i) ⊗ n i` represents the covariant derivative of the section `m` on `U`: a vector
field `v` on any smaller open sends `m` to `∑ i, v(a i) • n i`. -/
def RepresentsDerivative (U : X.left.Opens) (m : DSections M U) {r : ℕ}
    (a : Fin r → Γ(X.left, U)) (n : Fin r → DSections M U) : Prop :=
  ∀ (U' : X.left.Opens) (h : U' ≤ U) (v : differentialOperatorsOn X U'), IsVectorField v →
    operatorSMul M v (restrictDSection M h m) =
      ∑ i, functionSMul M (v.1 ⟨U', le_rfl⟩ (restrictSections X h (a i)))
        (restrictDSection M h (n i))

end Connection

variable {X Y Z : Over (Spec (CommRingCat.of k))}

/-- A map of left D-modules over `f : Y ⟶ X` from a D-module `M` on `X` to a D-module `N` on `Y`:
a map `M → f_* N` that is linear over functions and commutes with the connections, in that it
carries every expression `∑ d(a i) ⊗ n i` of the covariant derivative of a section to one of the
covariant derivative of its image.

See more: standard textbooks
Convention: on smooth schemes over a field of characteristic zero, the standard setting, these are the maps `f^*M → N` linear over all differential operators; elsewhere the same conditions are a stated default, which can be weaker than that linearity. -/
@[ext]
structure DModuleMap (f : Y ⟶ X) (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) where
  /-- The map on the sections over each open. -/
  app (U : X.left.Opens) : DSections M U →+ DSections N (f.left ⁻¹ᵁ U)
  /-- The map commutes with restriction. -/
  app_restrict {U U' : X.left.Opens} (h : U' ≤ U) (m : DSections M U) :
    app U' (restrictDSection M h m) =
      restrictDSection N ((Opens.map f.left.base).map (homOfLE h)).le (app U m)
  /-- The map is semilinear over the map on functions. -/
  app_smul (U : X.left.Opens) (a : Γ(X.left, U)) (m : DSections M U) :
    app U (functionSMul M a m) = functionSMul N ((f.left.app U).hom a) (app U m)
  /-- The map commutes with the connections. -/
  app_derivative (U : X.left.Opens) (m : DSections M U) {r : ℕ} (a : Fin r → Γ(X.left, U))
    (n : Fin r → DSections M U) :
    RepresentsDerivative M U m a n →
      RepresentsDerivative N (f.left ⁻¹ᵁ U) (app U m) (fun i => (f.left.app U).hom (a i))
        (fun i => app U (n i))

namespace DModuleMap

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {L : SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- The identity map of a D-module over the identity. -/
def id (M : SheafOfModules.{u} (differentialOperatorSheaf X)) : DModuleMap (𝟙 X) M M where
  app _ := AddMonoidHom.id _
  app_restrict _ _ := rfl
  app_smul _ _ _ := rfl
  app_derivative _ _ _ _ _ h := h

/-- Composition of maps of D-modules over maps of schemes. -/
def comp {f : Y ⟶ X} {g : Z ⟶ Y} (φ : DModuleMap f M N) (ψ : DModuleMap g N L) :
    DModuleMap (g ≫ f) M L where
  app U := (ψ.app (f.left ⁻¹ᵁ U)).comp (φ.app U)
  app_restrict h m := (congrArg (ψ.app _) (φ.app_restrict h m)).trans (ψ.app_restrict _ _)
  app_smul U a m := (congrArg (ψ.app _) (φ.app_smul U a m)).trans (ψ.app_smul _ _ _)
  app_derivative U m _ a n h := ψ.app_derivative _ _ _ _ (φ.app_derivative U m a n h)

/-- A morphism of sheaves of D-modules is a map of D-modules over the identity. -/
def ofHom {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (φ : M ⟶ M') :
    DModuleMap (𝟙 X) M M' where
  app U := (φ.val.app (op U)).hom.toAddMonoidHom
  app_restrict h m := PresheafOfModules.naturality_apply φ.val (homOfLE h).op m
  app_smul U a m := (φ.val.app (op U)).hom.map_smul
    (show (differentialOperatorSheaf X).obj.obj (op U) from mulOn X U a) m
  app_derivative U m r a n hm := by
    intro U' (h : U' ≤ U) v hv
    have key : ∀ (w : differentialOperatorsOn X U') (z : DSections M U'),
        (φ.val.app (op U')).hom (operatorSMul M w z) =
          operatorSMul M' w ((φ.val.app (op U')).hom z) := fun w z =>
      (φ.val.app (op U')).hom.map_smul
        (show (differentialOperatorSheaf X).obj.obj (op U') from w) z
    have nat : ∀ z : DSections M U, (φ.val.app (op U')).hom (restrictDSection M h z) =
        restrictDSection M' h ((φ.val.app (op U)).hom z) :=
      fun z => PresheafOfModules.naturality_apply φ.val (homOfLE h).op z
    have hmap := (congrArg (φ.val.app (op U')).hom (hm U' h v hv)).trans (map_sum _ _ _)
    exact ((congrArg (operatorSMul M' v) (nat m)).symm.trans ((key v _).symm.trans hmap)).trans
      (Finset.sum_congr rfl fun i _ => (key _ _).trans (congrArg _ (nat (n i))))

end DModuleMap

variable (P : ObjectProperty (Over (Spec (CommRingCat.of k))))

/-- An object of the category of complexes of quasi-coherent D-modules on schemes over `k` with
the property `P`: such a scheme `X` and a cochain complex of left D_X-modules whose terms are
quasi-coherent over `O_X`. A map from `(X, K)` to `(Y, L)` is a map of schemes `Y ⟶ X` over `k`
with maps of D-modules over it in each degree that commute with the differentials.

See more: standard textbooks
Convention: complexes are indexed cohomologically and have no boundedness condition. -/
structure DModuleComplexes : Type (u + 1) where
  /-- The scheme. -/
  base : P.FullSubcategory
  /-- The complex. -/
  complex : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf base.obj)) ℤ
  /-- Its terms are quasi-coherent over the structure sheaf. -/
  quasicoherent : ∀ n, isQuasicoherentDModule base.obj (complex.X n)

namespace DModuleComplexes

variable {P}

/-- A map of complexes of D-modules on varying schemes. -/
@[ext]
structure Hom (A B : DModuleComplexes P) where
  /-- The map of schemes, in the opposite direction. -/
  base : B.base.obj ⟶ A.base.obj
  /-- The maps in each degree. -/
  map (n : ℤ) : DModuleMap base (A.complex.X n) (B.complex.X n)
  /-- The maps commute with the differentials. -/
  comm (n n' : ℤ) (U : A.base.obj.left.Opens) (m : DSections (A.complex.X n) U) :
    (map n').app U ((A.complex.d n n').val.app (op U) m) =
      (B.complex.d n n').val.app (op (base.left ⁻¹ᵁ U)) ((map n).app U m)

instance : Category.{u} (DModuleComplexes P) where
  Hom := Hom
  id A :=
    { base := 𝟙 A.base.obj
      map := fun _ => DModuleMap.id _
      comm := fun _ _ _ _ => rfl }
  comp φ ψ :=
    { base := ψ.base ≫ φ.base
      map := fun n => (φ.map n).comp (ψ.map n)
      comm := fun n n' U m =>
        (congrArg ((ψ.map n').app _) (φ.comm n n' U m)).trans (ψ.comm n n' _ _) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The projection to the opposite of the category of schemes. -/
def proj : DModuleComplexes P ⥤ P.FullSubcategoryᵒᵖ where
  obj A := op A.base
  map φ := (ObjectProperty.homMk φ.base).op
  map_id _ := rfl
  map_comp _ _ := rfl

end DModuleComplexes

end DerivedGeometry
