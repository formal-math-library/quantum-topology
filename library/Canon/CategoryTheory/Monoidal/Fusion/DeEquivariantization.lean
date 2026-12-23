import Canon.CategoryTheory.Monoidal.Fusion.Equivariantization
import Canon.CategoryTheory.Monoidal.Fusion.Symmetric
import Canon.CategoryTheory.Monoidal.Fusion.PivotalDimension
import Canon.RepresentationTheory.FiniteDimensional.RepSubcategory
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.RepresentationTheory.FDRep

noncomputable section

universe v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory
attribute [local instance] Rep.regularAlgebraMonObj

namespace Rep

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- The right translation `r_g f = f(- · g)` of `Fun(G)`; it commutes with the left
translations, so it is an endomorphism of `Fun(G)` in `Repr(G)`.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
def funAlgebraRightTranslation (g : G) : (Rep.regularAlgebra k G).X ⟶ (Rep.regularAlgebra k G).X :=
  Rep.ofHom ⟨LinearMap.funLeft k k (· * g), fun h => by
    ext f x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply,
      TannakaDuality.FiniteGroup.leftRegular_apply, mul_assoc]⟩

/-- `r_g` is an algebra automorphism of `Fun(G)`: it preserves the pointwise product and `1`.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
instance (g : G) : IsMonHom (funAlgebraRightTranslation k G g) where
  one_hom := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun c => ?_))
    funext x
    rfl
  mul_hom := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_))
    funext t
    rfl

variable [Finite G]

/-- The regular algebra `A = Fun(G)` as an object of `Rep(G)` (`G` finite).
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
abbrev FinDim.funAlgebra : FinDim k G :=
  ⟨(Rep.regularAlgebra k G).X, inferInstanceAs (Module.Finite k (G → k))⟩

/-- `Fun(G)` is an algebra of `Rep(G)`: the algebra structure of `Rep.regularAlgebra`.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
instance FinDim.funAlgebraMonObj : MonObj (FinDim.funAlgebra k G) :=
  letI : MonObj ((finiteDimensional k G).ι.obj (FinDim.funAlgebra k G)) := (Rep.regularAlgebra k G).mon
  (finiteDimensional k G).fullyFaithfulι.monObj _

/-- The right translation `r_g` of `Fun(G)`, as an endomorphism in `Rep(G)`.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
def FinDim.rightTranslation (g : G) : FinDim.funAlgebra k G ⟶ FinDim.funAlgebra k G :=
  (finiteDimensional k G).fullyFaithfulι.preimage (funAlgebraRightTranslation k G g)

/-- `r_g` is an algebra automorphism of `Fun(G)` in `Rep(G)`.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
instance (g : G) : IsMonHom (FinDim.rightTranslation k G g) where
  one_hom := (finiteDimensional k G).fullyFaithfulι.map_injective (by
    simp only [ObjectProperty.ι_obj, ObjectProperty.tensorUnit_obj,
      Functor.FullyFaithful.monObj_one, FinDim.rightTranslation, ObjectProperty.ι_map,
      ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, Category.assoc,
      IsMonHom.one_hom])
  mul_hom := (finiteDimensional k G).fullyFaithfulι.map_injective (by
    simp only [ObjectProperty.ι_obj, ObjectProperty.tensorObj_obj,
      Functor.FullyFaithful.monObj_mul, ObjectProperty.ι_δ, Category.id_comp,
      FinDim.rightTranslation, ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.homMk_hom, IsMonHom.mul_hom, ObjectProperty.tensorHom_def])

/-- `g ↦ r_g` is a homomorphism `G →* End(Fun(G))` (`r_h ∘ r_g = r_{hg}`, `r_1 = 𝟙`): the right
translations form an action of `G` on `Fun(G)` by algebra automorphisms in `Rep(G)`.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
def FinDim.rightTranslationHom : G →* End (FinDim.funAlgebra k G) where
  toFun := FinDim.rightTranslation k G
  map_one' := by
    refine (finiteDimensional k G).fullyFaithfulι.map_injective ?_
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_))
    funext x
    exact congrArg f (_root_.mul_one x)
  map_mul' g h := by
    refine (finiteDimensional k G).fullyFaithfulι.map_injective ?_
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_))
    funext x
    simp only [End.mul_def, FinDim.rightTranslation, funAlgebraRightTranslation,
      Functor.map_comp, Rep.hom_comp]
    simp only [ObjectProperty.ι_obj, ObjectProperty.ι_map, ObjectProperty.homMk_hom,
      ConcreteCategory.hom_ofHom, Representation.IntertwiningMap.comp_toLinearMap,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply]
    exact congrArg f (mul_assoc x g h).symm

/-- `Rep(G)` realised as Mathlib's `FDRep k G`: the forgetful functor `FDRep k G ⥤ Rep k G`
lands in the finite-dimensional objects.
See more: DGNO, On braided fusion categories I, §4.1.7, unnumbered.
Catalogue: qt-con-repr-g-enrichment-of-a-category-with-rep-g-action. -/
def FinDim.ofFDRep : FDRep k G ⥤ FinDim k G :=
  (finiteDimensional k G).lift (forget₂ (FDRep k G) (Rep k G)) fun V =>
    inferInstanceAs (Module.Finite k V.V)

/-- `FDRep k G ⥤ Rep(G)` is full.
See more: DGNO, On braided fusion categories I, §4.1.7, unnumbered.
Catalogue: qt-con-repr-g-enrichment-of-a-category-with-rep-g-action. -/
instance : (FinDim.ofFDRep k G).Full :=
  have : (FinDim.ofFDRep k G ⋙ (finiteDimensional k G).ι).Full :=
    inferInstanceAs (forget₂ (FDRep k G) (Rep k G)).Full
  Functor.Full.of_comp_faithful _ (finiteDimensional k G).ι

/-- `FDRep k G ⥤ Rep(G)` is faithful.
See more: DGNO, On braided fusion categories I, §4.1.7, unnumbered.
Catalogue: qt-con-repr-g-enrichment-of-a-category-with-rep-g-action. -/
instance : (FinDim.ofFDRep k G).Faithful :=
  have : (FinDim.ofFDRep k G ⋙ (finiteDimensional k G).ι).Faithful :=
    inferInstanceAs (forget₂ (FDRep k G) (Rep k G)).Faithful
  Functor.Faithful.of_comp _ (finiteDimensional k G).ι

/-- Every object of `Rep(G)` comes from `FDRep k G`.
See more: DGNO, On braided fusion categories I, §4.1.7, unnumbered.
Catalogue: qt-con-repr-g-enrichment-of-a-category-with-rep-g-action. -/
instance : (FinDim.ofFDRep k G).EssSurj where
  mem_essImage V :=
    haveI : Module.Finite k V.obj.V := V.property
    ⟨FDRep.of V.obj.ρ, ⟨ObjectProperty.isoMk _ (Iso.refl _)⟩⟩

/-- `FDRep k G ≌ Rep(G)`: Mathlib's finite-dimensional representations are the full subcategory
`Rep.FinDim k G`.
See more: DGNO, On braided fusion categories I, §4.1.7, unnumbered.
Catalogue: qt-con-repr-g-enrichment-of-a-category-with-rep-g-action. -/
def FinDim.fdRepEquivalence : FDRep k G ≌ FinDim k G :=
  have : (FinDim.ofFDRep k G).IsEquivalence := { }
  (FinDim.ofFDRep k G).asEquivalence

end Rep

namespace Rep

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- The forgetful functor `Repr(G) = Rep k G ⥤ ModuleCat k` is lax monoidal, with identity
structure maps: it forgets the `G`-action of a representation.
See more: DGNO, On braided fusion categories I, §4.1.8, unnumbered.
Catalogue: qt-con-karoubi-envelope-idempotent-completion. -/
instance : (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom (ε := 𝟙 _) (μ := fun _ _ => 𝟙 _)

end Rep

namespace CategoryTheory

open Limits _root_.CategoryTheory.MonObj
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction

variable (k : Type u) [Field k] (G : Type u) [Group G]

namespace EnrichedOrdinaryCategory

/-- A `Repr(G)`-enriched category `D̄`, with ordinary category `D` (`Hom_D(X, Y) = Hom(X, Y)^G`),
is *G-Karoubian* if `D` is Karoubian (idempotent complete).
See more: DGNO, On braided fusion categories I, Definition 4.8.
Catalogue: qt-def-completeness-and-g-karoubian-property-of-a-repr-g-enriched-c. -/
def IsGKaroubian (D : Type u₁) [Category.{v₁} D] [EnrichedOrdinaryCategory (Rep.{u} k G) D] :
    Prop :=
  IsIdempotentComplete D

variable (D : Type u₁) [Category.{v₁} D] [EnrichedOrdinaryCategory (Rep.{u} k G) D]

/-- `D̄` is *complete* if for all `X ∈ D̄`, `V ∈ Rep(G)` there is `V ⊗ X ∈ D̄` with
`Hom(V ⊗ X, Y) ≅ Hom(V, Hom(X, Y))` in `Repr(G)` naturally in `Y ∈ D̄` (`G` finite): the
isomorphisms commute with the enriched composition `Hom(V ⊗ X, Y) ⊗ Hom(Y, Y') → Hom(V ⊗ X, Y')`
restricted along every `φ : W ⟶ Hom(Y, Y')`, `W ∈ Repr(G)` (stated after uncurrying `V`).
See more: DGNO, On braided fusion categories I, Definition 4.8.
Catalogue: qt-def-completeness-and-g-karoubian-property-of-a-repr-g-enriched-c. -/
def IsComplete [Finite G] : Prop :=
  ∀ (X : D) (V : Rep.FinDim k G), ∃ (VX : D) (e : ∀ Y : D, EnrichedCategory.Hom (V := Rep.{u} k G)
      VX Y ≅ (ihom V.obj).obj (EnrichedCategory.Hom (V := Rep.{u} k G) X Y)),
    ∀ {Y Y' : D} (W : Rep.{u} k G) (φ : W ⟶ EnrichedCategory.Hom (V := Rep.{u} k G) Y Y'),
      V.obj ◁ (_ ◁ φ ≫ eComp (Rep.{u} k G) VX Y Y' ≫ (e Y').hom) ≫ (ihom.ev V.obj).app _ =
        (α_ V.obj _ W).inv ≫ (V.obj ◁ (e Y).hom ≫ (ihom.ev V.obj).app _) ▷ W ≫ _ ◁ φ ≫
          eComp (Rep.{u} k G) X Y Y'

/-- `D_plain`: the category with the objects of a `Repr(G)`-enriched `D̄` and morphisms the
elements of the `k`-vector spaces `Hom(X, Y)`, forgetting their `G`-action (enrichment transported
along `Rep k G ⥤ ModuleCat k`, then the underlying ordinary category).
See more: DGNO, On braided fusion categories I, §4.1.8, unnumbered.
Catalogue: qt-con-karoubi-envelope-idempotent-completion. -/
abbrev ForgetGAction : Type u₁ :=
  ForgetEnrichment (ModuleCat.{u} k)
    (TransportEnrichment (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)) D)

end EnrichedOrdinaryCategory














namespace MonoidalCategory

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (E : Type u₂) [Category.{v₂} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- `FPdim_E(C) = FPdim(C) / FPdim(E)`, for `C` a fusion category over `E`.
See more: 4.29.
Catalogue: qt-not-relative-dimension-of-a-fusion-category-over-a-symmetric-fus. -/
def relFrobeniusPerronDimCat : ℝ := frobeniusPerronDimCat k C / frobeniusPerronDimCat k E







end MonoidalCategory

variable [Finite G]

/-- The de-equivariantization (fiber category) `D_G = D ⊠_E Vec` of a category `D` with an action
of `E = Rep(G)`: the category of modules in `D` over the regular algebra `A = Fun(G)`.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
See more: DGNO, On braided fusion categories I, §4.1.10, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
abbrev DeEquivariantization (D : Type u₁) [Category.{v₁} D]
    [MonoidalLeftAction (Rep.FinDim k G) D] : Type _ :=
  Mod D (Rep.FinDim.funAlgebra k G)

namespace DeEquivariantization

/-- Helper notation: the action `Fun(G) ⊙ X ⟶ X` of a `Fun(G)`-module. -/
local notation:max "γA " Y:max => ModObj.smul (M := Rep.FinDim.funAlgebra _ _) (X := Y)

variable {k G} (D : Type u₁) [Category.{v₁} D] [MonoidalLeftAction (Rep.FinDim k G) D]

/-- Restriction of scalars along equal algebra maps, with identity underlying morphisms.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
def comapIsoOfEq {f f' : Rep.FinDim.funAlgebra k G ⟶ Rep.FinDim.funAlgebra k G} [IsMonHom f]
    [IsMonHom f'] (h : f = f') : Mod.comap (D := D) f ≅ Mod.comap (D := D) f' :=
  NatIso.ofComponents
    (fun M => { hom := Mod.Hom.mk' (𝟙 _) (by
                  change (f ⊵ₗ M.X ≫ γA M.X) ≫ 𝟙 _ =
                    _ ⊴ₗ 𝟙 _ ≫ f' ⊵ₗ M.X ≫ γA M.X
                  simp only [h, Category.comp_id, actionHomRight_id, Category.id_comp])
                inv := Mod.Hom.mk' (𝟙 _) (by
                  change (f' ⊵ₗ M.X ≫ γA M.X) ≫ 𝟙 _ =
                    _ ⊴ₗ 𝟙 _ ≫ f ⊵ₗ M.X ≫ γA M.X
                  simp only [Category.comp_id, actionHomRight_id, h, Category.id_comp])
                hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
                inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    (fun g => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- Restriction of scalars along `f ≫ f'` is restriction along `f'` then along `f`.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
def comapComp (f f' : Rep.FinDim.funAlgebra k G ⟶ Rep.FinDim.funAlgebra k G) [IsMonHom f]
    [IsMonHom f'] : Mod.comap (D := D) f' ⋙ Mod.comap (D := D) f ≅ Mod.comap (D := D) (f ≫ f') :=
  NatIso.ofComponents
    (fun M => { hom := Mod.Hom.mk' (𝟙 _) (by
                  change (f ⊵ₗ M.X ≫ f' ⊵ₗ M.X ≫ γA M.X) ≫ 𝟙 _ =
                    _ ⊴ₗ 𝟙 _ ≫ (f ≫ f') ⊵ₗ M.X ≫ γA M.X
                  simp only [Category.comp_id, actionHomRight_id, comp_actionHomLeft,
                    Category.assoc, Category.id_comp])
                inv := Mod.Hom.mk' (𝟙 _) (by
                  change ((f ≫ f') ⊵ₗ M.X ≫ γA M.X) ≫ 𝟙 _ =
                    _ ⊴ₗ 𝟙 _ ≫ f ⊵ₗ M.X ≫ f' ⊵ₗ M.X ≫ γA M.X
                  simp only [comp_actionHomLeft, Category.assoc, Category.comp_id,
                    actionHomRight_id, Category.id_comp])
                hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
                inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    (fun g => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- Restriction of scalars along the identity is the identity functor.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
def comapId : Mod.comap (D := D) (𝟙 (Rep.FinDim.funAlgebra k G)) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun M => { hom := Mod.Hom.mk' (𝟙 _) (by
                  change (𝟙 _ ⊵ₗ M.X ≫ γA M.X) ≫ 𝟙 _ =
                    _ ⊴ₗ 𝟙 _ ≫ γA M.X
                  simp only [id_actionHomLeft, Category.id_comp, Category.comp_id,
                    actionHomRight_id])
                inv := Mod.Hom.mk' (𝟙 _) (by
                  change γA M.X ≫ 𝟙 _ =
                    _ ⊴ₗ 𝟙 _ ≫ 𝟙 _ ⊵ₗ M.X ≫ γA M.X
                  simp only [Category.comp_id, actionHomRight_id, id_actionHomLeft,
                    Category.id_comp])
                hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
                inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    (fun g => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- `T_g := Res_{r_g⁻¹}`: the module `M` with `Fun(G)` acting through `r_g⁻¹`, an
autoequivalence of `D_G` with inverse `T_{g⁻¹}`.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
def translateEquivalence (g : G) : Mod D (Rep.FinDim.funAlgebra k G) ≌
    Mod D (Rep.FinDim.funAlgebra k G) :=
  Equivalence.mk (Mod.comap (Rep.FinDim.rightTranslation k G g⁻¹))
    (Mod.comap (Rep.FinDim.rightTranslation k G g))
    ((comapId D).symm ≪≫ comapIsoOfEq D (by
      have h := (Rep.FinDim.rightTranslationHom k G).map_mul g⁻¹ g
      rw [inv_mul_cancel, map_one] at h
      exact h) ≪≫ (comapComp D _ _).symm)
    (comapComp D _ _ ≪≫ comapIsoOfEq D (by
      have h := (Rep.FinDim.rightTranslationHom k G).map_mul g g⁻¹
      rw [mul_inv_cancel, map_one] at h
      exact h.symm) ≪≫ comapId D)

/-- `T_g` as an object of `Aut(D_G)`.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
def translate (g : G) : Autoequivalences (Mod D (Rep.FinDim.funAlgebra k G)) :=
  ⟨⟨MonoidalOpposite.mop (translateEquivalence D g).functor,
    inferInstanceAs (translateEquivalence D g).functor.IsEquivalence⟩⟩

/-- `T_1 ≅ 𝟭`: restriction along `r_1 = 𝟙` (identity on underlying objects).
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
def translateOneIso : Mod.comap (D := D) (Rep.FinDim.rightTranslation k G 1⁻¹) ≅ 𝟭 _ :=
  have h : Rep.FinDim.rightTranslation k G 1⁻¹ = 𝟙 _ := by
    rw [inv_one]; exact (Rep.FinDim.rightTranslationHom k G).map_one
  NatIso.ofComponents
    (fun M => { hom := Mod.Hom.mk' (𝟙 _) (by
                  change (Rep.FinDim.rightTranslation k G 1⁻¹ ⊵ₗ M.X ≫ γA M.X) ≫ 𝟙 _ =
                    _ ⊴ₗ 𝟙 _ ≫ γA M.X
                  simp only [h, id_actionHomLeft, Category.id_comp, Category.comp_id,
                    actionHomRight_id])
                inv := Mod.Hom.mk' (𝟙 _) (by
                  change γA M.X ≫ 𝟙 _ =
                    _ ⊴ₗ 𝟙 _ ≫ Rep.FinDim.rightTranslation k G 1⁻¹ ⊵ₗ M.X ≫ γA M.X
                  simp only [h, Category.comp_id, actionHomRight_id, id_actionHomLeft,
                    Category.id_comp])
                hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
                inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    (fun g => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- `γ_{g,h} : T_g ∘ T_h ≅ T_{gh}`, from `r_{g⁻¹} ≫ r_{h⁻¹} = r_{(gh)⁻¹}` (identity on
underlying objects).
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
def translateMulIso (g h : G) :
    Mod.comap (D := D) (Rep.FinDim.rightTranslation k G h⁻¹) ⋙
        Mod.comap (Rep.FinDim.rightTranslation k G g⁻¹) ≅
      Mod.comap (Rep.FinDim.rightTranslation k G (g * h)⁻¹) :=
  have e : Rep.FinDim.rightTranslation k G g⁻¹ ≫ Rep.FinDim.rightTranslation k G h⁻¹ =
      Rep.FinDim.rightTranslation k G (g * h)⁻¹ := by
    rw [mul_inv_rev]; exact ((Rep.FinDim.rightTranslationHom k G).map_mul h⁻¹ g⁻¹).symm
  NatIso.ofComponents
    (fun M => { hom := Mod.Hom.mk' (𝟙 _) (by
                  change (Rep.FinDim.rightTranslation k G g⁻¹ ⊵ₗ M.X ≫
                      Rep.FinDim.rightTranslation k G h⁻¹ ⊵ₗ M.X ≫ γA M.X) ≫ 𝟙 _ =
                    _ ⊴ₗ 𝟙 _ ≫ Rep.FinDim.rightTranslation k G (g * h)⁻¹ ⊵ₗ M.X ≫ γA M.X
                  simp only [← e, Category.comp_id, actionHomRight_id, comp_actionHomLeft,
                    Category.assoc, Category.id_comp])
                inv := Mod.Hom.mk' (𝟙 _) (by
                  change (Rep.FinDim.rightTranslation k G (g * h)⁻¹ ⊵ₗ M.X ≫ γA M.X) ≫ 𝟙 _ =
                    _ ⊴ₗ 𝟙 _ ≫ Rep.FinDim.rightTranslation k G g⁻¹ ⊵ₗ M.X ≫
                      Rep.FinDim.rightTranslation k G h⁻¹ ⊵ₗ M.X ≫ γA M.X
                  simp only [← e, comp_actionHomLeft, Category.assoc, Category.comp_id,
                    actionHomRight_id, Category.id_comp])
                hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
                inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    (fun g => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- `G` acts on `D_G`: `g ↦ T_g = translate D g` as a monoidal functor `Discrete G ⥤ Aut(D_G)`,
with the `MonoidalOpposite` convention of `Autoequivalences` (`T_g ⊗ T_h = T_g ∘ T_h`). Its unit
`𝟭 ≅ T_1` is `translateOneIso` inverted, its multiplication `T_g ∘ T_h ≅ T_{gh}` is
`translateMulIso`, and a morphism `g = g'` of `Discrete G` goes to `comapIsoOfEq`. Every component
is the identity on underlying objects, so each coherence law holds componentwise.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-de-equivariantization-of-a-category-with-rep-g-action. -/
def action : CategoryAction G (DeEquivariantization k G D) :=
  let autIso : ∀ {X Y : Autoequivalences (Mod D (Rep.FinDim.funAlgebra k G))},
      (MonoidalOpposite.unmop X.of.obj ≅ MonoidalOpposite.unmop Y.of.obj) → (X ≅ Y) :=
    fun e => Core.isoMk (ObjectProperty.isoMk _ ((mopFunctor _).mapIso e))
  have ext' : ∀ {X Y : Autoequivalences (Mod D (Rep.FinDim.funAlgebra k G))} (f g : X ⟶ Y),
      (∀ M, (f.iso.hom.hom.unmop.app M).hom = (g.iso.hom.hom.unmop.app M).hom) → f = g :=
    fun f g h => Core.hom_ext (ObjectProperty.hom_ext _ (MonoidalOpposite.hom_ext
      (NatTrans.ext (funext fun M => Mod.hom_ext _ _ (h M)))))
  let F : Discrete G ⥤ Autoequivalences (Mod D (Rep.FinDim.funAlgebra k G)) :=
    { obj := fun g => translate D g.as
      map := fun {g g'} f => (autIso (comapIsoOfEq D
        (congrArg (fun x : G => Rep.FinDim.rightTranslation k G x⁻¹) (Discrete.eq_of_hom f) :
          Rep.FinDim.rightTranslation k G g.as⁻¹ = Rep.FinDim.rightTranslation k G g'.as⁻¹))).hom
      map_id := fun _ => ext' _ _ fun _ => rfl
      map_comp := fun _ _ => ext' _ _ fun M => by
        change 𝟙 M.X = 𝟙 M.X ≫ 𝟙 M.X
        rw [Category.comp_id] }
  { functor := F
    monoidal := Functor.CoreMonoidal.toMonoidal
      { εIso := autIso (translateOneIso D).symm
        μIso := fun g h => autIso (translateMulIso D g.as h.as)
        μIso_hom_natural_left := fun _ _ => ext' _ _ fun _ => rfl
        μIso_hom_natural_right := fun _ _ => ext' _ _ fun _ => rfl
        associativity := fun _ _ _ => ext' _ _ fun _ => rfl
        left_unitality := fun _ => ext' _ _ fun M => by
          change 𝟙 M.X = 𝟙 M.X ≫ 𝟙 M.X ≫ 𝟙 M.X
          rw [Category.comp_id, Category.comp_id]
        right_unitality := fun _ => ext' _ _ fun M => by
          change 𝟙 M.X = 𝟙 M.X ≫ 𝟙 M.X ≫ 𝟙 M.X
          rw [Category.comp_id, Category.comp_id] } }

end DeEquivariantization

namespace CentralFunctor

variable {k G} {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The tensor structure of `Rep(G) → Z(D)`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered.
Catalogue: qt-con-de-equivariantization-of-a-tensor-category-over-a-tannakian. -/
instance : T.toFunctor.Monoidal := T.braided.toMonoidal

/-- For `D` a tensor category over `Rep(G)`, the algebra `A ∈ D`, image of `Fun(G)` in `D`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered.
Catalogue: qt-con-de-equivariantization-of-a-tensor-category-over-a-tannakian. -/
abbrev algebra : D := (T.toFunctor ⋙ Center.forget D).obj (Rep.FinDim.funAlgebra k G)

/-- `A ∈ D` is an algebra, the image of `Fun(G)` under the tensor functor `Rep(G) → D`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered.
Catalogue: qt-con-de-equivariantization-of-a-tensor-category-over-a-tannakian. -/
instance : MonObj T.algebra :=
  Functor.monObjObj (F := T.toFunctor ⋙ Center.forget D) (Rep.FinDim.funAlgebra k G)

/-- The de-equivariantization (fiber category) `D_G = D ⊠_E Vec` of a tensor category `D` over
`E = Rep(G)`: the `A`-modules in `D`.
This is only the category of `A`-modules in `D`, namely `Mod D T.algebra`; the tensor product
`M₁ ⊗_A M₂` of (68) and the action of `G` on it as a tensor category are given by
`CentralFunctor.FiberCategory` and `CentralFunctor.fiberAction`.
See more: DGNO, On braided fusion categories I, Definition 4.20.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
abbrev DeEquivariantization : Type _ := Mod D T.algebra

/-- The right action `M ⊗ A → A ⊗ M → M` of `A` on `M`, by the half-braiding of `A ∈ Z(D)`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered.
Catalogue: qt-con-de-equivariantization-of-a-tensor-category-over-a-tannakian. -/
def rightAction (M : T.DeEquivariantization) : M.X ⊗ T.algebra ⟶ M.X :=
  ((T.toFunctor.obj (Rep.FinDim.funAlgebra k G)).2.β M.X).inv ≫
    ModObj.smul (M := T.algebra) (X := M.X)

/-- The relative tensor product `M₁ ⊗_A M₂`: the coequalizer of the right action of `A` on `M₁`
and the left action on `M₂`, two maps `(M₁ ⊗ A) ⊗ M₂ ⇉ M₁ ⊗ M₂`. Only this one coequalizer is
assumed, not all coequalizers in `D` (`D` need not be abelian). Not claimed: that it exists in
every Karoubian `D` (the source's splitting of `A ⊗ A → A`), nor an `A`-module structure on it.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered.
Catalogue: qt-con-de-equivariantization-of-a-tensor-category-over-a-tannakian. -/
def relativeTensor (M₁ M₂ : T.DeEquivariantization)
    [HasCoequalizer (T.rightAction M₁ ▷ M₂.X)
      ((α_ M₁.X T.algebra M₂.X).hom ≫ M₁.X ◁ ModObj.smul (M := T.algebra) (X := M₂.X))] : D :=
  coequalizer (T.rightAction M₁ ▷ M₂.X)
    ((α_ M₁.X T.algebra M₂.X).hom ≫ M₁.X ◁ ModObj.smul (M := T.algebra) (X := M₂.X))







/-- The free `A`-module `A ⊗ X`, acting by `A ⊗ (A ⊗ X) ≅ (A ⊗ A) ⊗ X → A ⊗ X`.
See more: DGNO, On braided fusion categories I, §4.2.6, formula (70).
Catalogue: qt-con-free-a-module-tensor-functor-free-d-d-g. -/
def freeModule (X : D) : T.DeEquivariantization where
  X := T.algebra ⊗ X
  mod :=
    { smul := (α_ _ _ _).inv ≫ μ[T.algebra] ▷ X
      one_smul := by
        change η[T.algebra] ▷ (T.algebra ⊗ X) ≫ (α_ _ _ _).inv ≫ μ[T.algebra] ▷ X = (λ_ _).hom
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
        monoidal
      mul_smul := by
        change μ[T.algebra] ▷ (T.algebra ⊗ X) ≫ (α_ _ _ _).inv ≫ μ[T.algebra] ▷ X =
          (α_ _ _ _).hom ≫ T.algebra ◁ ((α_ _ _ _).inv ≫ μ[T.algebra] ▷ X) ≫ (α_ _ _ _).inv ≫
            μ[T.algebra] ▷ X
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
        monoidal }

/-- The free `A`-module functor `Free : D ⥤ D_G`, `X ↦ A ⊗ X`.
See more: DGNO, On braided fusion categories I, §4.2.6, formula (70).
Catalogue: qt-con-free-a-module-tensor-functor-free-d-d-g. -/
def free : D ⥤ T.DeEquivariantization where
  obj := T.freeModule
  map {X Y} f := Mod.Hom.mk' (M := T.freeModule X) (N := T.freeModule Y) (T.algebra ◁ f) (by
    change ((α_ _ _ _).inv ≫ μ[T.algebra] ▷ X) ≫ T.algebra ◁ f =
      T.algebra ◁ T.algebra ◁ f ≫ (α_ _ _ _).inv ≫ μ[T.algebra] ▷ Y
    rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc])
  map_id X := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_id _ _)
  map_comp f g := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_comp _ _ _)

end CentralFunctor

/-- The functor `Ψ : D ⊠_F Vec → D ⊠_E Vec` induced by an algebra map `f : A_F → A` (for
`F ⊂ E = Rep(G)`, `A_F = Fun(G)^N`): extension of scalars, the left adjoint of restriction
`Mod D A ⥤ Mod D A_F`, i.e. `M ↦ A ⊗_{A_F} M`.
See more: DGNO, On braided fusion categories I, Remark 4.33, formula (76).
Catalogue: qt-con-canonical-g-equivariant-tensor-functor-d-f-vec-d-e-vec. -/
structure ScalarExtension {C : Type u} [Category.{v} C] [MonoidalCategory C] (D : Type u₁)
    [Category.{v₁} D] [MonoidalLeftAction C D] {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B)
    [IsMonHom f] where
  /-- The functor `Ψ`. -/
  functor : Mod D A ⥤ Mod D B
  /-- `Ψ` is left adjoint to restriction of scalars along `f`. -/
  adj : functor ⊣ Mod.comap (D := D) f

end CategoryTheory
