import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety
import Canon.AlgebraicGeometry.Curve.ThetaCharacteristic
import Canon.ClassicalLanglands.Picard.LineBundle
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Limits.IsConnected
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite

namespace AlgebraicGeometry

universe u

variable {κ : Type u} [Field κ]

/-- Isomorphism classes of `𝒪_T`-modules, contravariant in the scheme `T` by pullback.
See more: lurie-ec1, §5, p. 76, unnumbered prose.
Catalogue: ht-def-picard-scheme. -/
noncomputable def Scheme.modulesIsoClasses : Scheme.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj T := Quotient (isIsomorphicSetoid T.unop.Modules)
  map f := ↾(Quotient.map (sa := isIsomorphicSetoid _) (sb := isIsomorphicSetoid _)
    (Scheme.Modules.pullback f.unop).obj fun _ _ ⟨e⟩ => ⟨(Scheme.Modules.pullback f.unop).mapIso e⟩)
  map_id T := by
    ext x
    obtain ⟨L, rfl⟩ := Quotient.exists_rep x
    exact (Quotient.sound ⟨(Scheme.Modules.pullbackId T.unop).app L⟩ :
      Quotient.mk (isIsomorphicSetoid _) ((Scheme.Modules.pullback (𝟙 T.unop)).obj L) =
        Quotient.mk _ L)
  map_comp f g := by
    ext x
    obtain ⟨L, rfl⟩ := Quotient.exists_rep x
    exact (Quotient.sound ⟨((Scheme.Modules.pullbackComp g.unop f.unop).app L).symm⟩ :
      Quotient.mk (isIsomorphicSetoid _) ((Scheme.Modules.pullback (g.unop ≫ f.unop)).obj L) =
        Quotient.mk _ ((Scheme.Modules.pullback g.unop).obj
          ((Scheme.Modules.pullback f.unop).obj L)))

/-- The base change `A ↦ X_A = X ×_{Spec κ} Spec A` of a `κ`-scheme, contravariant in `A`.
See more: lurie-ec1, §5, p. 76, unnumbered prose.
Catalogue: ht-def-picard-scheme. -/
noncomputable def baseChangeFunctor (X : Over (Spec (.of κ))) :
    (CommAlgCat.{u} κ)ᵒᵖ ⥤ Over (Spec (.of κ)) :=
  algSpec (.of κ) ⋙ tensorLeft X

/-- The identity section `e_A : Spec A ⟶ X_A` of the base change of a `κ`-group scheme `X`.
See more: lurie-ec1, §5, p. 76, unnumbered prose.
Catalogue: ht-def-picard-scheme. -/
noncomputable def unitSection (X : Over (Spec (.of κ))) [GrpObj X] (A : CommAlgCat.{u} κ) :
    (algSpec (.of κ)).obj (op A) ⟶ (baseChangeFunctor X).obj (op A) :=
  lift (toUnit _ ≫ η[X]) (𝟙 _)

/-- The Picard functor of a `κ`-group scheme `X` (an abelian variety in the source): on a
`κ`-algebra `A`, the isomorphism classes of line bundles `L` on `X_A` that have a trivialisation
`e_A^* L ≅ 𝒪_{Spec A}` along the identity section; functorial in `A` by pullback.
See more: lurie-ec1, §5, p. 76, unnumbered prose.
Catalogue: ht-def-picard-scheme. -/
noncomputable def picardFunctor (X : Over (Spec (.of κ))) [GrpObj X] :
    CommAlgCat.{u} κ ⥤ Type (u + 1) :=
  Subfunctor.toFunctor (F :=
    (baseChangeFunctor X ⋙ Over.forget _).rightOp ⋙ Scheme.modulesIsoClasses)
  { obj A := {c | ∃ L, c = Quotient.mk (isIsomorphicSetoid _) L ∧ Scheme.Modules.IsInvertible L ∧
      Nonempty ((Scheme.Modules.pullback (unitSection X A).left).obj L ≅ SheafOfModules.unit _)}
    map {A B} g := by
      rintro _ ⟨L, rfl, hL, ⟨ψ⟩⟩
      let h := (algSpec (.of κ)).map g.op
      let m := ((baseChangeFunctor X).map g.op).left
      have hc' : unitSection X B ≫ (baseChangeFunctor X).map g.op = h ≫ unitSection X A := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp only [baseChangeFunctor, Functor.comp_obj, curriedTensor_obj_obj, unitSection,
            Functor.comp_map, curriedTensor_obj_map, lift_whiskerLeft, Category.id_comp, lift_fst,
            lift_snd, comp_lift, comp_toUnit_assoc, Category.comp_id, h]
      have hc : (unitSection X B).left ≫ m = h.left ≫ (unitSection X A).left :=
        congrArg CommaMorphism.left hc'
      refine ⟨(Scheme.Modules.pullback m).obj L, rfl, fun t => ?_, ⟨?_⟩⟩
      · obtain ⟨U, hU, ⟨φ⟩⟩ := hL (m.base t)
        exact ⟨m ⁻¹ᵁ U, hU, ⟨(Scheme.Modules.restrictFunctorIsoPullback (m ⁻¹ᵁ U).ι).app _ ≪≫
          (Scheme.Modules.pullbackComp (m ⁻¹ᵁ U).ι m).app L ≪≫
          (Scheme.Modules.pullbackCongr (morphismRestrict_ι m U).symm).app L ≪≫
          ((Scheme.Modules.pullbackComp (m ∣_ U) U.ι).app L).symm ≪≫
          (Scheme.Modules.pullback (m ∣_ U)).mapIso
            (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L).symm ≪≫ φ) ≪≫
          Scheme.Modules.pullbackUnitIso (m ∣_ U)⟩⟩
      · exact (Scheme.Modules.pullbackComp _ m).app L ≪≫
          (Scheme.Modules.pullbackCongr hc).app L ≪≫
          ((Scheme.Modules.pullbackComp h.left _).app L).symm ≪≫
          (Scheme.Modules.pullback h.left).mapIso ψ ≪≫ Scheme.Modules.pullbackUnitIso h.left }

/-- The Picard scheme `Pic(X)`: a `κ`-scheme whose functor of points on `κ`-algebras is
identified with the Picard functor (`A`-points ↔ rigidified line bundles on `X_A`).
See more: lurie-ec1, §5, p. 76, unnumbered prose.
Catalogue: ht-def-picard-scheme. -/
structure PicardScheme (X : Over (Spec (.of κ))) [GrpObj X] where
  /-- The representing `κ`-scheme. -/
  scheme : Over (Spec (.of κ))
  /-- Its `A`-points are the rigidified line bundles on `X_A`, naturally in `A`. -/
  represents : (algSpec (.of κ)).rightOp ⋙ yoneda.obj scheme ⋙ uliftFunctor.{u + 1} ≅
    picardFunctor X

/-- The `κ`-point of a Picard scheme given by the trivial bundle `𝒪_{X_κ}`.
See more: lurie-ec1, §5, p. 76, unnumbered prose.
Catalogue: nt-def-dual-abelian-variety. -/
noncomputable def PicardScheme.trivialPoint {X : Over (Spec (.of κ))} [GrpObj X]
    (P : PicardScheme X) : (algSpec (.of κ)).obj (op (CommAlgCat.of κ κ)) ⟶ P.scheme :=
  (P.represents.inv.app (CommAlgCat.of κ κ)
    ⟨Quotient.mk (isIsomorphicSetoid _) (SheafOfModules.unit _), _, rfl,
    fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩,
    ⟨Scheme.Modules.pullbackUnitIso _⟩⟩).down

/-- The open subscheme `U ⊆ Pic(X)` as a `κ`-scheme.
See more: lurie-ec1, §5, p. 76, unnumbered prose.
Catalogue: nt-def-dual-abelian-variety. -/
noncomputable def PicardScheme.overOpen {X : Over (Spec (.of κ))} [GrpObj X] (P : PicardScheme X)
    (U : P.scheme.left.Opens) : Over (Spec (.of κ)) :=
  Over.mk (U.ι ≫ P.scheme.hom)

/-- The inclusion `U ⟶ Pic(X)` of an open subscheme, a morphism of `κ`-schemes.
See more: lurie-ec1, §5, p. 76, unnumbered prose.
Catalogue: nt-def-dual-abelian-variety. -/
noncomputable def PicardScheme.overOpenι {X : Over (Spec (.of κ))} [GrpObj X] (P : PicardScheme X)
    (U : P.scheme.left.Opens) : P.overOpen U ⟶ P.scheme :=
  Over.homMk U.ι rfl

/-- The dual abelian variety `X^∨ = Pic⁰(X)` of an abelian variety `X`: a Picard scheme of `X`
together with its identity component, the open connected component of the point of the
trivial bundle, as a commutative `κ`-group scheme with unit that point and product the tensor
product of representing bundles. This realises Lurie's and Poonen's definition; Milne's pair
`(A^∨, P)` with the Poincaré sheaf and its universal property is a characterisation of it, not
realised here.
Original citation: Milne (2008), Abelian Varieties, §8.
See more: Snowden, Course on Mazur's theorem, Lecture 4, Definition of the dual; Kleiman, The Picard
scheme, arXiv:math/0504020 (characterisation: the universal property of `(A^∨, P)`, not realised).
Original citation: Poonen (2017), Rational points on varieties, Definition 5.7.19.
See more: Brion, Some structure theorems for algebraic groups, arXiv:1509.03059, Remarks 6.1.3 (ii);
Bhatt, Abelian varieties; Snowden, Course on Mazur's theorem, Lecture 4.
Original citation: Milne (2008), Abelian Varieties.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (6.19); Bhatt,
Abelian varieties; Snowden, Course on Mazur's theorem, Lecture 4.
See more: tate-bsd-bourbaki, §1, prose.
See more: milne-adt, Notations and Conventions, p. viii, prose.
See more: lurie-ec1, §5, p. 76, unnumbered prose.
See more: frenkel-lectures-langlands-cft, §4.4, p. 54, prose.
Catalogue: nt-def-dual-abelian-variety. -/
structure DualAbelianVariety (X : Over (Spec (.of κ))) [GrpObj X] [IsAbelianVariety X] where
  /-- The Picard scheme `Pic(X)`. -/
  picard : PicardScheme X
  /-- The identity component `Pic⁰(X)`, an open subscheme of `Pic(X)`. -/
  identityComponent : picard.scheme.left.Opens
  /-- It is the connected component of the point of the trivial bundle. -/
  coe_identityComponent : ∀ x ∈ Set.range picard.trivialPoint.left.base,
    (identityComponent : Set picard.scheme.left) = connectedComponent x
  /-- The group law of `Pic⁰(X)`, as a `κ`-scheme. -/
  [commGrpObj : CommGrpObj (picard.overOpen identityComponent)]
  /-- The unit of `Pic⁰(X)` is the point of the trivial bundle. -/
  toUnit_one_comp : toUnit _ ≫ η[picard.overOpen identityComponent] ≫
    picard.overOpenι identityComponent = picard.trivialPoint
  /-- The product of `A`-points of `Pic⁰(X)` represents the tensor product of their bundles. -/
  mul_tensorObj (A : CommAlgCat.{u} κ)
    (a b : (algSpec (.of κ)).obj (op A) ⟶ picard.overOpen identityComponent)
    (L M : ((baseChangeFunctor X).obj (op A)).left.Modules) :
    (picard.represents.hom.app A ⟨a ≫ picard.overOpenι identityComponent⟩).1 =
        Quotient.mk (isIsomorphicSetoid _) L →
      (picard.represents.hom.app A ⟨b ≫ picard.overOpenι identityComponent⟩).1 =
        Quotient.mk (isIsomorphicSetoid _) M →
      (picard.represents.hom.app A ⟨(a * b) ≫ picard.overOpenι identityComponent⟩).1 =
        Quotient.mk (isIsomorphicSetoid _) (Scheme.Modules.tensorObj L M)

attribute [instance] DualAbelianVariety.commGrpObj

/-- The dual abelian variety `X^∨ = Pic⁰(X)` as a `κ`-scheme, a commutative group object.
See more: lurie-ec1, §5, p. 76, unnumbered prose.
Catalogue: nt-def-dual-abelian-variety. -/
noncomputable abbrev DualAbelianVariety.toOver {X : Over (Spec (.of κ))} [GrpObj X]
    [IsAbelianVariety X] (D : DualAbelianVariety X) : Over (Spec (.of κ)) :=
  D.picard.overOpen D.identityComponent

/-- A multiplicative structure on a line bundle `L` on an abelian variety `X`: a commutative group
scheme `X̃ ⟶ X` whose lifts of `t : T ⟶ X` are the trivialisations of `t^*L`, naturally in `T`, with
`G_m = ker(X̃ ⟶ X)` acting by translation: `z` rescales frames by `frame(1)⁻¹ ≫ frame(z) ∈ 𝒪_Tˣ`.
See more: lurie-ec1, §5, p. 76-77, unnumbered prose.
Catalogue: ht-def-multiplicative-line-bundle-2. -/
structure MultiplicativeStructure (X : Over (Spec (.of κ))) [GrpObj X] [IsAbelianVariety X]
    (L : X.left.Modules) where
  /-- The total space `X̃` of the `G_m`-torsor of `L`. -/
  total : Over (Spec (.of κ))
  /-- The group law of `X̃`. -/
  [grpObj : GrpObj total]
  /-- The group law of `X̃` is commutative. -/
  [isCommMonObj : IsCommMonObj total]
  /-- The projection `X̃ ⟶ X`, a homomorphism. -/
  proj : total ⟶ X
  /-- The projection `X̃ ⟶ X` is a homomorphism of group schemes. -/
  [isMonHom : IsMonHom proj]
  /-- Lifts of `t : T ⟶ X` to `X̃` are the trivialisations of `t^*L`. -/
  frame {T : Over (Spec (.of κ))} (t : T ⟶ X) : {e : T ⟶ total // e ≫ proj = t} ≃
    ((Scheme.Modules.pullback t.left).obj L ≅ SheafOfModules.unit T.left.ringCatSheaf)
  /-- The frames are natural in `T`: the frame of `h ≫ e` is the pullback along `h` of the frame
  of `e`, through `(h ≫ t)^*L ≅ h^*t^*L` and `h^*𝒪_T ≅ 𝒪_{T'}`. -/
  frame_comp {T T' : Over (Spec (.of κ))} (h : T' ⟶ T) (t : T ⟶ X)
    (e : {e : T ⟶ total // e ≫ proj = t}) :
    (frame (h ≫ t) ⟨h ≫ e.1, by rw [Category.assoc, e.2]⟩).hom =
      (Scheme.Modules.pullbackComp h.left t.left).inv.app L ≫
        (Scheme.Modules.pullback h.left).map (frame t e).hom ≫
          (Scheme.Modules.pullbackUnitIso h.left).hom
  /-- `G_m = ker(X̃ ⟶ X)` acts by translation: a kernel point `z` rescales the frame of `e` by the
  automorphism `frame(1)⁻¹ ≫ frame(z)` of `𝒪_T`. -/
  frame_mul {T : Over (Spec (.of κ))} (t : T ⟶ X) (e z : T ⟶ total) (he : e ≫ proj = t)
    (hz : z ≫ proj = 1) (hez : (e * z) ≫ proj = t) :
    (frame t ⟨e * z, hez⟩).hom = (frame t ⟨e, he⟩).hom ≫
      (frame 1 ⟨1, MonObj.one_comp proj⟩).inv ≫ (frame 1 ⟨z, hz⟩).hom

attribute [instance] MultiplicativeStructure.grpObj MultiplicativeStructure.isCommMonObj
  MultiplicativeStructure.isMonHom

/-- A line bundle `L` on an abelian variety `X` is multiplicative if it is invertible and its
`G_m`-torsor carries a commutative group structure extending `X` by `G_m`.
See more: lurie-ec1, §5, p. 76-77, unnumbered prose.
Catalogue: ht-def-multiplicative-line-bundle-2. -/
def Scheme.Modules.IsMultiplicative (X : Over (Spec (.of κ))) [GrpObj X] [IsAbelianVariety X]
    (L : X.left.Modules) : Prop :=
  L.IsInvertible ∧ Nonempty (MultiplicativeStructure X L)

/-- The `κ`-algebra structure `κ ⟶ Γ(X, 𝒪_X)` of a `κ`-scheme.
See more: lurie-ec1, Notation 6.7.4.
Catalogue: ht-not-euler-characteristic-of-a-coherent-sheaf. -/
noncomputable def Scheme.structureRingHom (X : Over (Spec (.of κ))) :
    κ →+* X.left.ringCatSheaf.obj.obj (op ⊤) :=
  ((Scheme.ΓSpecIso (.of κ)).inv ≫ X.hom.appTop).hom

/-- Global sections `Γ(X, -)` of `𝒪_X`-modules are additive.
See more: lurie-ec1, Notation 6.7.4.
Catalogue: ht-not-euler-characteristic-of-a-coherent-sheaf. -/
instance Scheme.Modules.evaluation_additive (X : Scheme.{u}) (U : X.Opensᵒᵖ) :
    (SheafOfModules.evaluation.{u} X.ringCatSheaf U).Additive :=
  inferInstanceAs (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ U).Additive

/-- Sheaf cohomology `Hⁿ(X; L) = RⁿΓ(X, -)(L)` of an `𝒪_X`-module on a `κ`-scheme, as a `κ`-module.
See more: lurie-ec1, Notation 6.7.4.
Catalogue: ht-not-euler-characteristic-of-a-coherent-sheaf. -/
noncomputable def Scheme.Modules.cohomology (X : Over (Spec (.of κ)))
    [EnoughInjectives (SheafOfModules.{u} X.left.ringCatSheaf)] (n : ℕ)
    (L : SheafOfModules.{u} X.left.ringCatSheaf) : ModuleCat.{u} κ :=
  (ModuleCat.restrictScalars (Scheme.structureRingHom X)).obj
    (((SheafOfModules.evaluation X.left.ringCatSheaf (op ⊤)).rightDerived n).obj L)

/-- The Euler characteristic `χ(L) = Σ_{n ≥ 0} (-1)ⁿ dim_κ Hⁿ(X; L)` of an `𝒪_X`-module `L` on a
`κ`-scheme `X` (a line bundle, or a coherent sheaf, on a proper variety in the source): Mathlib's
`GradedObject.eulerChar` of the graded `κ`-module `n ↦ Hⁿ(X; L)`, with signs `(-1)ⁿ` (`up ℕ`).
See more: lurie-ec1, Notation 6.7.4.
Catalogue: ht-not-euler-characteristic-of-a-coherent-sheaf. -/
noncomputable def Scheme.Modules.eulerChar (X : Over (Spec (.of κ)))
    [EnoughInjectives (SheafOfModules.{u} X.left.ringCatSheaf)]
    (L : SheafOfModules.{u} X.left.ringCatSheaf) : ℤ :=
  GradedObject.eulerChar (ComplexShape.up ℕ) (fun n => Scheme.Modules.cohomology X n L)

end AlgebraicGeometry
