/-
Homotopy universality of the derived push-forward of field theories.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Pushforward
import Canon.Lemmas.ChainFactorization.DerivedExtension.Transfer
import Canon.Lemmas.ChainFactorization.DerivedExtension.Deformation

/-!
# Universality of derived push-forwards

Let `f` be a fully faithful monoidal dg functor with invertible comparison maps, over a field.
Assume a functorial flat resolution of modules and that push-forwards of flat field theories are
field theories.  Then derived push-forwards of field theories exist and every one is homotopy
initial.

* `FlatResolution`: a functorial flat resolution.
* `exists_isHomotopyInitial`: the theorem.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory

/-- A functorial resolution of left modules by flat ones. -/
structure FlatResolution (R : Type u) [CommRing R] (A : Type u) [Category.{u} A] [Preadditive A]
    [Linear R A] [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] where
  /-- The resolving functor. -/
  functor : LeftModule.{u, u, u, u} R A ⥤ LeftModule.{u, u, u, u} R A
  /-- The comparison with the module. -/
  ε : functor ⟶ 𝟭 _
  quasiIso_ε : ∀ M, quasiIso (ε.app M)
  isFlat : ∀ M, IsFlat (functor.obj M)

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} (s : Splitting f)

/-- A functorial resolution keeps quasi-isomorphisms. -/
theorem FlatResolution.quasiIso_map (Q : FlatResolution R A)
    {M N : LeftModule.{u, u, u, u} R A} {φ : M ⟶ N} (hφ : quasiIso φ) :
    quasiIso (Q.functor.map φ) := fun a => by
  refine IsHomologyIso.of_comp_left (LinearMap.ext fun x => (Q.functor.map φ).d_app x)
    (Q.quasiIso_ε N a) ?_
  have h := quasiIso_comp (Q.quasiIso_ε M) hφ a
  rwa [← show Q.functor.map φ ≫ Q.ε.app N = Q.ε.app M ≫ φ from Q.ε.naturality φ] at h

variable (R A) in
/-- The flat field theories. -/
abbrev flatTheories : ObjectProperty (FieldTheory.{u, u, u, u} R A) :=
  fun X => IsFlat X.obj

/-- The resolution of a field theory. -/
def theoryResolution (Q : FlatResolution R A) :
    FieldTheory.{u, u, u, u} R A ⥤ (flatTheories R A).FullSubcategory :=
  ObjectProperty.lift _
    (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Q.functor)
      fun X => isHSplit_of_quasiIso (Q.quasiIso_ε X.obj) X.property)
    fun X => Q.isFlat X.obj

/-- The comparison of the resolution of a field theory with it. -/
def theoryResolutionHom (Q : FlatResolution R A) :
    theoryResolution Q ⋙ (flatTheories R A).ι ⟶ 𝟭 _ where
  app X := ObjectProperty.homMk (Q.ε.app X.obj)
  naturality _ _ φ := ObjectProperty.hom_ext _ (Q.ε.naturality φ.hom)

variable (hE : ∀ P : LeftModule.{u, u, u, u} R A, IsFlat P → IsHSplit P →
  IsHSplit (inducedModule s (RelMorphisms.top R A) P))

/-- The push-forward of flat field theories. -/
def theoryPushforward :
    (flatTheories R A).FullSubcategory ⥤ FieldTheory.{u, u, u, u} R B where
  obj X := ⟨inducedModule s (RelMorphisms.top R A) X.obj.obj, hE _ X.property X.obj.property⟩
  map φ := ObjectProperty.homMk (pushforwardMap s φ.hom.hom)
  map_id X := ObjectProperty.hom_ext _ (pushforwardMap_id (M := X.obj.obj) s)
  map_comp φ ψ := ObjectProperty.hom_ext _ (pushforwardMap_comp s φ.hom.hom ψ.hom.hom)

/-- The bijection of the adjunction between push-forward and restriction of theories. -/
def theoryHomEquiv (hf : f.IsHSplit) (Z : (flatTheories R A).FullSubcategory)
    (Y : FieldTheory.{u, u, u, u} R B) :
    ((theoryPushforward s hE).obj Z ⟶ Y) ≃ (Z.obj ⟶ (restrictTheory f hf).obj Y) where
  toFun g := ObjectProperty.homMk (inducedEta s Z.obj.obj ≫ (restrict f).map g.hom)
  invFun h := ObjectProperty.homMk
    (((isPushforward_inducedModule s Z.obj.obj Y.obj).2 h.hom).choose)
  left_inv _ := ObjectProperty.hom_ext _ <| (isPushforward_inducedModule s Z.obj.obj Y.obj).1
    ((isPushforward_inducedModule s Z.obj.obj Y.obj).2 _).choose_spec
  right_inv h := ObjectProperty.hom_ext _
    ((isPushforward_inducedModule s Z.obj.obj Y.obj).2 h.hom).choose_spec

omit [DGSymmetricMonoidalCategory R A] in
/-- Restriction of a composite, after a morphism. -/
theorem comp_restrict_map_comp {B' : Type u} [Category.{u} B'] [Preadditive B'] [Linear R B']
    [ChainDGCategory R B'] [DGSymmetricMonoidalCategory R B'] [DGSymmetricMonoidalCategory R A]
    (f' : DGSymmetricMonoidalFunctor R A B') {M : LeftModule.{u, u, u, u} R A}
    {E₁ E₂ E₃ : LeftModule.{u, u, u, u} R B'} (u : M ⟶ (restrict f').obj E₁) (g : E₁ ⟶ E₂)
    (h : E₂ ⟶ E₃) :
    u ≫ (restrict f').map (g ≫ h) = (u ≫ (restrict f').map g) ≫ (restrict f').map h := by
  rw [Functor.map_comp, Category.assoc]

include s hE in
/-- **Derived push-forwards of field theories exist and are homotopy initial.** -/
theorem exists_isHomotopyInitial (Q : FlatResolution R A) (hf : f.IsHSplit)
    (hff : ∀ a a' : A, Function.Bijective (f.map : (a ⟶ a') → _))
    (Φ : FieldTheory.{u, u, u, u} R A) :
    (∃ (P : LeftModule.{u, u, u, u} R A) (p : P ⟶ Φ.obj) (E : LeftModule.{u, u, u, u} R B)
      (η : P ⟶ (restrict f).obj E), IsDerivedPushforward f p E η) ∧
    ∀ (P : LeftModule.{u, u, u, u} R A) (p : P ⟶ Φ.obj) (E : LeftModule.{u, u, u, u} R B)
      (η : P ⟶ (restrict f).obj E), IsDerivedPushforward f p E η →
      ∃ (hP : IsHSplit P) (hE' : IsHSplit E) (hp : quasiIso p),
        quasiIso η ∧ IsHomotopyInitial (f := f) (hf := hf)
          (Y := (theoryQuasiIso R B).Q.obj ⟨E, hE'⟩)
          ((Localization.isoOfHom (theoryQuasiIso R A).Q (theoryQuasiIso R A)
              (ObjectProperty.homMk p : ⟨P, hP⟩ ⟶ Φ) hp).inv ≫
            (theoryQuasiIso R A).Q.map (ObjectProperty.homMk η :
              ⟨P, hP⟩ ⟶ (restrictTheory f hf).obj ⟨E, hE'⟩)) := by
  refine ⟨⟨Q.functor.obj Φ.obj, Q.ε.app Φ.obj, _, inducedEta s _, Q.isFlat _, Q.quasiIso_ε _,
    isPushforward_inducedModule s _⟩, ?_⟩
  intro P p E η hder
  obtain ⟨hflat, hp, hpush⟩ := hder
  have hP : IsHSplit P := isHSplit_of_quasiIso hp Φ.property
  let i := pushforwardIso s hpush
  have hi : quasiIso i.hom := quasiIso_of_isIso i.hom
  have hE' : IsHSplit E := isHSplit_of_quasiIso' hi (hE P hflat hP)
  have hη : quasiIso η := by
    rw [← inducedEta_pushforwardIso s hpush]
    exact quasiIso_comp (quasiIso_inducedEta s P hff) (quasiIso_restrict_map f hi)
  refine ⟨hP, hE', hp, hη, fun Z => ?_⟩
  let W₁ := theoryQuasiIso.{u, u, u, u} R A
  let W₂ := theoryQuasiIso.{u, u, u, u} R B
  let R₀ := restrictTheory f hf
  let X : FieldTheory.{u, u, u, u} R A := ⟨P, hP⟩
  let Y : FieldTheory.{u, u, u, u} R B := ⟨E, hE'⟩
  let ψ : W₂.Q ⋙ homotopyRestrict f hf ≅ R₀ ⋙ W₁.Q :=
    eqToIso (Localization.Construction.fac _ _)
  have hψ : ∀ U, ψ.inv.app U = 𝟙 _ := fun U => by
    simp only [ψ]
    rfl
  have hε : ∀ U, W₁ ((theoryResolutionHom Q).app U) := fun U => Q.quasiIso_ε U.obj
  have key := exists_bijective_unit_comp (W₁ := W₁) (W₂ := W₂) (L₁ := W₁.Q) (L₂ := W₂.Q)
    (P := flatTheories R A) (Q := theoryResolution Q) (ε := theoryResolutionHom Q)
    (G := theoryPushforward s hE) (R := R₀) hε (theoryHomEquiv s hE hf)
    (fun _ _ φ hφ => Q.quasiIso_map hφ)
    (fun U V φ hφ => quasiIso_pushforwardMap s U.property V.property hφ)
    (fun _ _ φ hφ => quasiIso_restrict_map f hφ)
    (fun φ g => ObjectProperty.hom_ext _
      ((comp_restrict_map_comp f (inducedEta s _) (pushforwardMap s φ.hom.hom) g.hom).trans
        ((congrArg (· ≫ _) (inducedEta_pushforwardMap s φ.hom.hom)).trans (Category.assoc _ _ _))))
    (fun g h => ObjectProperty.hom_ext _ (comp_restrict_map_comp f (inducedEta s _) g.hom h.hom))
    (homotopyRestrict f hf) ψ X Z
  let φ₀ : (theoryResolution Q).obj X ⟶ (⟨X, hflat⟩ : (flatTheories R A).FullSubcategory) :=
    ObjectProperty.homMk ((theoryResolutionHom Q).app X)
  let iso' : (theoryPushforward s hE).obj ⟨X, hflat⟩ ⟶ Y := ObjectProperty.homMk i.hom
  let c := (theoryPushforward s hE).map φ₀ ≫ iso'
  have hc : IsIso (W₂.Q.map c) := Localization.inverts W₂.Q W₂ c
    (quasiIso_comp (quasiIso_pushforwardMap s (Q.isFlat P) hflat (hε X)) hi)
  have hcomp : theoryHomEquiv s hE hf ((theoryResolution Q).obj X) _ (𝟙 _) ≫ R₀.map c =
      (theoryResolutionHom Q).app X ≫ (ObjectProperty.homMk η : X ⟶ R₀.obj Y) := by
    refine ObjectProperty.hom_ext _ ?_
    show (inducedEta s _ ≫ (restrict f).map (𝟙 _)) ≫
        (restrict f).map (pushforwardMap s (Q.ε.app P) ≫ i.hom) = Q.ε.app P ≫ η
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Functor.map_comp, ← Category.assoc,
      inducedEta_pushforwardMap, Category.assoc, inducedEta_pushforwardIso]
  have hcomp' : ∀ g : W₂.Q.obj Y ⟶ Z, derivedUnit W₁ W₁.Q _ _ _ _ R₀ hε
      (theoryHomEquiv s hE hf) X ≫ ψ.inv.app _ ≫
        (homotopyRestrict f hf).map (W₂.Q.map c ≫ g) =
      W₁.Q.map (ObjectProperty.homMk η : X ⟶ R₀.obj Y) ≫ (homotopyRestrict f hf).map g := by
    intro g
    have hn := ψ.inv.naturality c
    simp only [Functor.comp_map] at hn
    rw [Functor.map_comp, ← reassoc_of% hn]
    simp only [derivedUnit, hψ, Category.assoc]
    rw [Iso.inv_comp_eq, Localization.isoOfHom_hom, ← W₁.Q.map_comp_assoc, hcomp,
      W₁.Q.map_comp_assoc]
    exact congrArg (fun t => _ ≫ _ ≫ t) (Category.id_comp _)
  have hbij : Function.Bijective fun g : W₂.Q.obj Y ⟶ Z =>
      W₁.Q.map (ObjectProperty.homMk η : X ⟶ R₀.obj Y) ≫ (homotopyRestrict f hf).map g := by
    convert key.comp (asIso (W₂.Q.map c)).symm.homFromEquiv.bijective using 1
    · exact funext fun g => (hcomp' g).symm
  convert ((Localization.isoOfHom W₁.Q W₁ (ObjectProperty.homMk p : X ⟶ Φ) hp).homFromEquiv
    (Z := (homotopyRestrict f hf).obj Z)).bijective.comp hbij using 1
  funext g
  exact Category.assoc _ _ _

end ChainFactorization.DerivedExtension
