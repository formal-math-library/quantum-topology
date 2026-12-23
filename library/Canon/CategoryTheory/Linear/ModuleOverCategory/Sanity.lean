import Canon.CategoryTheory.Linear.ModuleOverCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Canon.Models.VectYonedaPoints

namespace CategoryTheory.ModuleOverCategorySanity

open MonoidalCategory Limits

universe v u u₁ u₂ u₃

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {A : Type u₁} [EnrichedCategory V A]
  {B : Type u₂} [EnrichedCategory V B]

variable (V) in
/-- The representable left module `A(a, −)`, acting by composition. -/
abbrev repLeft (a : A) : EnrichedLeftModule V A where
  obj X := a ⟶[V] X
  act X Y := eComp V a X Y
  act_id X := e_comp_id V a X
  act_comp X Y Z := e_assoc V a X Y Z

/-- The cowedge `A(a, X) ⊗ P X ⟶ P a` given by the right action. -/
noncomputable def repLeftCofork (P : EnrichedRightModule V A) (a : A) :
    Multicofork (P.coendIndex (repLeft V a)) :=
  Multicofork.ofπ _ (P.obj a) (fun X => P.act a X) (fun p =>
    (P.act_comp a p.1 p.2).symm.trans (Category.assoc _ _ _).symm)

/-- Co-Yoneda: the action cowedge `A(a, X) ⊗ P X ⟶ P a` exhibits `P a` as the coend
`P ⊗_A A(a, −)`. -/
theorem repLeftCofork_isColimit (P : EnrichedRightModule V A) (a : A) :
    Nonempty (IsColimit (repLeftCofork P a)) :=
  ⟨Multicofork.IsColimit.mk _ (fun E => (λ_ (P.obj a)).inv ≫ eId V a ▷ P.obj a ≫ E.π a)
    (fun E X => by
      have h : (a ⟶[V] a) ◁ P.act a X ≫ E.π a =
          ((α_ _ _ _).inv ≫ eComp V a a X ▷ P.obj X) ≫ E.π X := E.condition (a, X)
      show P.act a X ≫ (λ_ (P.obj a)).inv ≫ eId V a ▷ P.obj a ≫ E.π a = E.π X
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, h]
      have e : (λ_ ((a ⟶[V] X) ⊗ P.obj X)).inv ≫ eId V a ▷ ((a ⟶[V] X) ⊗ P.obj X) ≫
          (α_ _ _ _).inv ≫ eComp V a a X ▷ P.obj X = 𝟙 _ := by
        calc _ = ((λ_ (a ⟶[V] X)).inv ≫ eId V a ▷ (a ⟶[V] X) ≫ eComp V a a X) ▷ P.obj X := by
              monoidal
          _ = 𝟙 _ := by rw [e_id_comp, id_whiskerRight]
      calc _ = ((λ_ ((a ⟶[V] X) ⊗ P.obj X)).inv ≫ eId V a ▷ ((a ⟶[V] X) ⊗ P.obj X) ≫
            (α_ _ _ _).inv ≫ eComp V a a X ▷ P.obj X) ≫ E.π X := by simp only [Category.assoc]
        _ = E.π X := by rw [e, Category.id_comp])
    (fun E (m : P.obj a ⟶ E.pt) (hm : ∀ X : A, P.act a X ≫ m = E.π X) => by
      show m = (λ_ (P.obj a)).inv ≫ eId V a ▷ P.obj a ≫ E.π a
      rw [← hm a, reassoc_of% (P.act_id a)])⟩

/-- The co-Yoneda isomorphism `P ⊗_A A(a, −) ≅ P a`. -/
noncomputable def coYonedaIso (P : EnrichedRightModule V A) (a : A)
    [HasMulticoequalizer (P.coendIndex (repLeft V a))] : P.coendTensor (repLeft V a) ≅ P.obj a :=
  (colimit.isColimit _).coconePointUniqueUpToIso (repLeftCofork_isColimit P a).some

/-- Co-Yoneda: for every right module `P`, `P ⊗_A A(a, −) ≅ P(a)`. -/
theorem coendTensor_repLeft (P : EnrichedRightModule V A) (a : A)
    [HasMulticoequalizer (P.coendIndex (repLeft V a))] :
    Nonempty (P.coendTensor (repLeft V a) ≅ P.obj a) :=
  ⟨coYonedaIso P a⟩

/-- The co-Yoneda isomorphism restricts on `A(a, X) ⊗ P X` to the action of `P`. -/
theorem π_coYonedaIso_hom (P : EnrichedRightModule V A) (a : A)
    [HasMulticoequalizer (P.coendIndex (repLeft V a))] (X : A) :
    Multicoequalizer.π (P.coendIndex (repLeft V a)) X ≫ (coYonedaIso P a).hom = P.act a X :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (repLeftCofork_isColimit P a).some
    (WalkingMultispan.right X)

/-- Over the empty category the tensor product is initial (the zero complex in `Comp_K`). -/
theorem coendTensor_isInitial_of_isEmpty [IsEmpty A] (P : EnrichedRightModule V A)
    (N : EnrichedLeftModule V A) [HasMulticoequalizer (P.coendIndex N)] :
    Nonempty (IsInitial (P.coendTensor N)) :=
  ⟨IsInitial.ofUniqueHom
    (fun T => Multicoequalizer.desc _ T (fun X => isEmptyElim X) (fun p => isEmptyElim p.1))
    (fun _ _ => Multicoequalizer.hom_ext _ _ _ fun X => isEmptyElim X)⟩

/-- Representable (free) left modules `A(a, −)` are flat, for any class `W` closed under
isomorphisms: `- ⊗_A A(a, −)` is evaluation at `a`. -/
theorem repLeft_isFlat (W : MorphismProperty V) [W.RespectsIso] (a : A)
    [∀ P : EnrichedRightModule V A, HasMulticoequalizer (P.coendIndex (repLeft V a))] :
    (repLeft V a).IsFlat W := by
  intro P Q g hg
  have hga : W (g.app a) := hg a
  show W (EnrichedRightModule.coendTensorMap g (repLeft V a))
  refine (W.arrow_mk_iso_iff (Arrow.isoMk' (EnrichedRightModule.coendTensorMap g (repLeft V a))
    (g.app a) (coYonedaIso P a) (coYonedaIso Q a) ?_)).2 hga
  refine Multicoequalizer.hom_ext _ _ _ fun X => ?_
  rw [reassoc_of% (π_coYonedaIso_hom P a X), g.comm, EnrichedRightModule.coendTensorMap,
    Multicoequalizer.π_desc_assoc, Category.assoc, π_coYonedaIso_hom]

/-- With `W` the isomorphisms, every left module is flat. -/
theorem isFlat_isomorphisms (N : EnrichedLeftModule V A)
    [∀ P : EnrichedRightModule V A, HasMulticoequalizer (P.coendIndex N)] :
    N.IsFlat (MorphismProperty.isomorphisms V) := by
  intro P Q g hg
  have : ∀ X, IsIso (g.app X) := hg
  let ginv : Q ⟶ P := EnrichedRightModule.Hom.mk (fun X => inv (g.app X)) (fun X Y => by
    rw [IsIso.comp_inv_eq, Category.assoc, g.comm, ← whiskerLeft_comp_assoc, IsIso.inv_hom_id,
      whiskerLeft_id, Category.id_comp])
  have : IsIso g :=
    ⟨⟨ginv, EnrichedRightModule.Hom.ext (funext fun X => IsIso.hom_inv_id (g.app X)),
      EnrichedRightModule.Hom.ext (funext fun X => IsIso.inv_hom_id (g.app X))⟩⟩
  exact Functor.map_isIso N.coendTensorFunctor g

/-- The canonical `A − A` bimodule `(a, b) ↦ A(b, a)` is `A`-flat. -/
theorem homBimodule_id_isLeftFlat (W : MorphismProperty V) [W.RespectsIso]
    [inst : ∀ (b : A) (P : EnrichedRightModule V A),
      HasMulticoequalizer (P.coendIndex ((EnrichedFunctor.id V A).homBimodule.left b))] :
    (EnrichedFunctor.id V A).homBimodule.IsLeftFlat W := fun b => by
  have : ∀ P : EnrichedRightModule V A, HasMulticoequalizer (P.coendIndex (repLeft V b)) :=
    inst b
  exact repLeft_isFlat W b

/-- Over the empty category `B`, every `A − B` bimodule is `A`-flat (`mod − B` is trivial). -/
theorem isLeftFlat_of_isEmpty [IsEmpty B] (W : MorphismProperty V) (M : EnrichedBimodule V A B)
    [∀ (b : B) (P : EnrichedRightModule V A), HasMulticoequalizer (P.coendIndex (M.left b))] :
    M.IsLeftFlat W :=
  fun b => isEmptyElim b

/-- Extension of scalars sends the representable `A(a, −)` to the representable `B(f a, −)`:
`(f_* A(a, −))(b) ≅ B(f a, b)`. -/
theorem extendScalarsObj_repLeft (f : EnrichedFunctor V A B) (a : A) (b : B)
    [HasMulticoequalizer ((f.homBimodule.rightAt b).coendIndex (repLeft V a))] :
    Nonempty (EnrichedLeftModule.extendScalarsObj f (repLeft V a) b ≅ (f.obj a ⟶[V] b)) :=
  ⟨coYonedaIso _ a⟩

/-- Restriction of scalars along the identity functor acts by the original action. -/
theorem restrictScalars_id_act (N : EnrichedLeftModule V A) (X Y : A) :
    ((EnrichedLeftModule.restrictScalars (EnrichedFunctor.id V A)).obj N).act X Y = N.act X Y := by
  show N.obj X ◁ 𝟙 (X ⟶[V] Y) ≫ N.act X Y = N.act X Y
  rw [whiskerLeft_id, Category.id_comp]

/-- Restriction along a composite `g ∘ f` has the objects of restricting along `g`, then `f`. -/
theorem restrictScalars_comp_obj (f : EnrichedFunctor V A B) {C : Type u₃}
    [EnrichedCategory V C] (g : EnrichedFunctor V B C) (N : EnrichedLeftModule V C) (X : A) :
    ((EnrichedLeftModule.restrictScalars (EnrichedFunctor.comp V f g)).obj N).obj X =
      ((EnrichedLeftModule.restrictScalars g ⋙ EnrichedLeftModule.restrictScalars f).obj N).obj X :=
  rfl

/-- Restriction along a composite `g ∘ f` acts as restricting along `g`, then `f`: the action
through `(g ∘ f).map = f.map ≫ g.map` is the action through `g.map`, then through `f.map`. -/
theorem restrictScalars_comp_act (f : EnrichedFunctor V A B) {C : Type u₃}
    [EnrichedCategory V C] (g : EnrichedFunctor V B C) (N : EnrichedLeftModule V C) (X Y : A) :
    ((EnrichedLeftModule.restrictScalars (EnrichedFunctor.comp V f g)).obj N).act X Y =
      ((EnrichedLeftModule.restrictScalars g ⋙ EnrichedLeftModule.restrictScalars f).obj N).act
        X Y := by
  show N.obj (g.obj (f.obj X)) ◁ (f.map X Y ≫ g.map _ _) ≫ N.act _ _ =
    N.obj (g.obj (f.obj X)) ◁ f.map X Y ≫ N.obj (g.obj (f.obj X)) ◁ g.map _ _ ≫ N.act _ _
  rw [whiskerLeft_comp_assoc]

/-- The composition law `restrictScalars (g ∘ f) = restrictScalars g ⋙ restrictScalars f` on
objects (modules). -/
theorem restrictScalars_comp_obj_eq (f : EnrichedFunctor V A B) {C : Type u₃}
    [EnrichedCategory V C] (g : EnrichedFunctor V B C) (N : EnrichedLeftModule V C) :
    (EnrichedLeftModule.restrictScalars (EnrichedFunctor.comp V f g)).obj N =
      (EnrichedLeftModule.restrictScalars g ⋙ EnrichedLeftModule.restrictScalars f).obj N := by
  show EnrichedLeftModule.mk _ _ _ _ = EnrichedLeftModule.mk _ _ _ _
  congr 1
  funext X Y
  exact restrictScalars_comp_act f g N X Y

section

variable (M : EnrichedBimodule V B A) (N : EnrichedLeftModule V A)
  [∀ b, HasMulticoequalizer ((M.rightAt b).coendIndex N)]
  [∀ (Z : V) (b : B), PreservesColimit ((M.rightAt b).coendIndex N).multispan (tensorRight Z)]

/-- Morphisms out of `(M ⊗_A N)(b) ⊗ Z` agreeing on every leg `▷ Z` are equal. -/
lemma coendTensor_hom_ext_whiskerRight {b : B} {Z T : V} {f g : M.coendTensor N b ⊗ Z ⟶ T}
    (h : ∀ a, M.coendTensorπ N b a ▷ Z ≫ f = M.coendTensorπ N b a ▷ Z ≫ g) : f = g :=
  Multicofork.IsColimit.hom_ext (M.isColimitCoendTensorWhiskerRight N b Z) h

/-- The action on `(M ⊗_A N)(X)` restricts on each leg to the action of `M`. -/
@[reassoc]
lemma coendTensorπ_act (X Y : B) (a : A) :
    M.coendTensorπ N X a ▷ (X ⟶[V] Y) ≫ M.coendTensorAct N X Y =
      (α_ _ _ _).hom ≫ N.obj a ◁ (M.left a).act X Y ≫ M.coendTensorπ N Y a :=
  Multicofork.IsColimit.fac (M.isColimitCoendTensorWhiskerRight N X (X ⟶[V] Y)) _ _ a

end

/-- The `B`-action on `f_* A(a, −)` is composition in `B`: the co-Yoneda isomorphism
`(f_* A(a, −))(b) ≅ B(f a, b)` carries it to `eComp : B(f a, X) ⊗ B(X, Y) ⟶ B(f a, Y)`, so
`f_* A(a, −) ≅ B(f a, −)` as left `B`-modules. -/
theorem extendScalars_repLeft_act (f : EnrichedFunctor V A B) (a : A)
    [∀ (M : EnrichedLeftModule V A) (b : B),
      HasMulticoequalizer ((f.homBimodule.rightAt b).coendIndex M)]
    [∀ (M : EnrichedLeftModule V A) (Z : V) (b : B),
      PreservesColimit ((f.homBimodule.rightAt b).coendIndex M).multispan (tensorRight Z)]
    (X Y : B) :
    ((EnrichedLeftModule.extendScalars f).obj (repLeft V a)).act X Y ≫
        (coYonedaIso (f.homBimodule.rightAt Y) a).hom =
      (coYonedaIso (f.homBimodule.rightAt X) a).hom ▷ (X ⟶[V] Y) ≫ eComp V (f.obj a) X Y := by
  refine coendTensor_hom_ext_whiskerRight f.homBimodule (repLeft V a) fun c => ?_
  have hX : f.homBimodule.coendTensorπ (repLeft V a) X c ≫
      (coYonedaIso (f.homBimodule.rightAt X) a).hom =
        f.map a c ▷ _ ≫ eComp V (f.obj a) (f.obj c) X :=
    π_coYonedaIso_hom _ a c
  have hY : f.homBimodule.coendTensorπ (repLeft V a) Y c ≫
      (coYonedaIso (f.homBimodule.rightAt Y) a).hom =
        f.map a c ▷ _ ≫ eComp V (f.obj a) (f.obj c) Y :=
    π_coYonedaIso_hom _ a c
  show f.homBimodule.coendTensorπ (repLeft V a) X c ▷ (X ⟶[V] Y) ≫
      f.homBimodule.coendTensorAct (repLeft V a) X Y ≫
        (coYonedaIso (f.homBimodule.rightAt Y) a).hom =
    f.homBimodule.coendTensorπ (repLeft V a) X c ▷ (X ⟶[V] Y) ≫
      (coYonedaIso (f.homBimodule.rightAt X) a).hom ▷ (X ⟶[V] Y) ≫ eComp V (f.obj a) X Y
  have L : f.homBimodule.coendTensorπ (repLeft V a) X c ▷ (X ⟶[V] Y) ≫
      f.homBimodule.coendTensorAct (repLeft V a) X Y ≫
        (coYonedaIso (f.homBimodule.rightAt Y) a).hom =
      (α_ (a ⟶[V] c) (f.obj c ⟶[V] X) (X ⟶[V] Y)).hom ≫ (a ⟶[V] c) ◁ eComp V (f.obj c) X Y ≫
        f.map a c ▷ _ ≫ eComp V (f.obj a) (f.obj c) Y := by
    rw [coendTensorπ_act_assoc, hY]
    rfl
  have R : f.homBimodule.coendTensorπ (repLeft V a) X c ▷ (X ⟶[V] Y) ≫
      (coYonedaIso (f.homBimodule.rightAt X) a).hom ▷ (X ⟶[V] Y) ≫ eComp V (f.obj a) X Y =
      (f.map a c ▷ _ ≫ eComp V (f.obj a) (f.obj c) X) ▷ (X ⟶[V] Y) ≫ eComp V (f.obj a) X Y := by
    rw [← hX]
    exact (comp_whiskerRight_assoc _ _ _ _).symm
  rw [L, R, whisker_exchange_assoc, ← e_assoc]
  monoidal

variable (V) in
/-- The representable right module `A(−, b)`, acting by composition. -/
abbrev repRight (b : A) : EnrichedRightModule V A where
  obj X := X ⟶[V] b
  act X Y := eComp V X Y b
  act_id X := e_id_comp V X b
  act_comp X Y Z := e_assoc V X Y Z b

section Scalars

variable {R : Type u₃} [Semiring R] [Preadditive V] [Linear R V] [MonoidalPreadditive V]
  [MonoidalLinear R V]

/-- Scalar multiplication by `c` is an endomorphism of every left module when `V` is
monoidal `R`-linear. -/
def smulHomLeft (c : R) (N : EnrichedLeftModule V A) : EnrichedLeftModule.Hom N N where
  app X := c • 𝟙 (N.obj X)
  comm X Y := by
    rw [Linear.comp_smul, Category.comp_id, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Category.id_comp]

/-- Scalar multiplication by `c` is an endomorphism of every right module when `V` is
monoidal `R`-linear. -/
def smulHomRight (c : R) (P : EnrichedRightModule V A) : EnrichedRightModule.Hom P P where
  app X := c • 𝟙 (P.obj X)
  comm X Y := by
    rw [Linear.comp_smul, Category.comp_id, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
      Linear.smul_comp, Category.id_comp]

end Scalars

/-- The Yoneda morphism `A(a, −) ⟶ A(a', −)` of left modules induced by a `V`-point
`g : 𝟙_ V ⟶ A(a', a)`: precomposition with `g`. -/
def repLeftMap {a a' : A} (g : 𝟙_ V ⟶ (a' ⟶[V] a)) :
    EnrichedLeftModule.Hom (repLeft V a) (repLeft V a') where
  app X := (λ_ (a ⟶[V] X)).inv ≫ g ▷ (a ⟶[V] X) ≫ eComp V a' a X
  comm X Y := by
    show eComp V a X Y ≫ (λ_ (a ⟶[V] Y)).inv ≫ g ▷ (a ⟶[V] Y) ≫ eComp V a' a Y =
      ((λ_ (a ⟶[V] X)).inv ≫ g ▷ (a ⟶[V] X) ≫ eComp V a' a X) ▷ (X ⟶[V] Y) ≫ eComp V a' X Y
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, ← e_assoc',
      associator_naturality_left_assoc, ← whisker_exchange_assoc, leftUnitor_inv_whiskerRight,
      Category.assoc, Iso.inv_hom_id_assoc, leftUnitor_inv_naturality_assoc]

/-- The Yoneda morphism `A(−, b) ⟶ A(−, b')` of right modules induced by a `V`-point
`g : 𝟙_ V ⟶ A(b, b')`: postcomposition with `g`. -/
def repRightMap {b b' : A} (g : 𝟙_ V ⟶ (b ⟶[V] b')) :
    EnrichedRightModule.Hom (repRight V b) (repRight V b') where
  app X := (ρ_ (X ⟶[V] b)).inv ≫ (X ⟶[V] b) ◁ g ≫ eComp V X b b'
  comm X Y := by
    show eComp V X Y b ≫ (ρ_ (X ⟶[V] b)).inv ≫ (X ⟶[V] b) ◁ g ≫ eComp V X b b' =
      (X ⟶[V] Y) ◁ ((ρ_ (Y ⟶[V] b)).inv ≫ (Y ⟶[V] b) ◁ g ≫ eComp V Y b b') ≫ eComp V X Y b'
    rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, ← e_assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, whiskerLeft_rightUnitor_inv,
      Category.assoc, Iso.hom_inv_id_assoc, rightUnitor_inv_naturality_assoc]

section VectModels

open scoped MonoidalClosed

/-- The line `ℚ`, the unit object of `Vect_ℚ`. -/
abbrev lineQ : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The plane `ℚ²`. -/
abbrev planeQ : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ)

/-- `Vect_ℚ` acting on itself: the left `Vect_ℚ`-module `Hom(ℚ, −) ≅ id` (the representable at
the unit object; as a functor it is the identity, which is monoidal, as Costello asks).
Costello defines right modules in §4.1, p. 21; left modules are the analogous notion. -/
def vectRepLeft : EnrichedLeftModule (ModuleCat ℚ) (ModuleCat ℚ) := repLeft (ModuleCat ℚ) lineQ

/-- The left `Vect_ℚ`-module `Hom(ℚ², −)`, the representable at `ℚ²`.
Costello discusses the representable modules `Hom(a, −)` in §4.1, p. 22.
This is a module for the structure as formalised, which drops monoidality. -/
def vectRepLeftSq : EnrichedLeftModule (ModuleCat ℚ) (ModuleCat ℚ) :=
  repLeft (ModuleCat ℚ) planeQ

/-- The duality `Hom(−, ℚ) : Vect_ℚᵒᵖ → Vect_ℚ` as a right `Vect_ℚ`-module. -/
def vectRepRight : EnrichedRightModule (ModuleCat ℚ) (ModuleCat ℚ) :=
  repRight (ModuleCat ℚ) lineQ

/-- The right `Vect_ℚ`-module `Hom(−, ℚ²)`: the representable right module at `ℚ²`.
For right modules over a category, see Costello, §4.1, p. 21.
This is a module for the structure as typed, which drops Costello's monoidality. -/
def vectRepRightSq : EnrichedRightModule (ModuleCat ℚ) (ModuleCat ℚ) :=
  repRight (ModuleCat ℚ) planeQ

/-- The projection `ℚ² → ℚ` as a `Vect_ℚ`-point of the internal Hom `Hom(ℚ², ℚ)`. -/
def fstPoint : 𝟙_ (ModuleCat ℚ) ⟶ (EnrichedCategory.Hom planeQ lineQ : ModuleCat ℚ) :=
  eHomEquiv (ModuleCat ℚ) (ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ))

/-- The inclusion `ℚ → ℚ²` as a `Vect_ℚ`-point of the internal Hom `Hom(ℚ, ℚ²)`. -/
def inlPoint : 𝟙_ (ModuleCat ℚ) ⟶ (EnrichedCategory.Hom lineQ planeQ : ModuleCat ℚ) :=
  eHomEquiv (ModuleCat ℚ) (ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ))

/-- `fstPoint` is the point of the projection `ℚ² → ℚ`. -/
theorem fstPoint_symm :
    (eHomEquiv (ModuleCat ℚ)).symm fstPoint = ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ) :=
  Equiv.symm_apply_apply _ _

/-- The Yoneda morphism `Hom(ℚ, −) ⟶ Hom(ℚ², −)` of left `Vect_ℚ`-modules induced by the
projection `ℚ² → ℚ`. -/
def vectRepLeftFst : EnrichedLeftModule.Hom vectRepLeft vectRepLeftSq := repLeftMap fstPoint

/-- Multiplication by `2` on `Hom(ℚ, −)`: a scalar endomorphism, the degenerate case: natural
by linearity alone; not a morphism in Costello's sense (his condition 3 would need 4 = 2;
not proved here). -/
def vectRepLeftTwo : EnrichedLeftModule.Hom vectRepLeft vectRepLeft :=
  smulHomLeft (2 : ℚ) vectRepLeft

/-- The Yoneda morphism `Hom(−, ℚ) ⟶ Hom(−, ℚ²)` of right `Vect_ℚ`-modules induced by the
inclusion `ℚ → ℚ²`. -/
def vectRepRightInl : EnrichedRightModule.Hom vectRepRight vectRepRightSq :=
  repRightMap inlPoint

/-- Multiplication by `2` on `Hom(−, ℚ)`: a scalar endomorphism, the degenerate case: natural
by linearity alone; not a morphism in Costello's sense (his condition 3 would need 4 = 2;
not proved here). -/
def vectRepRightTwo : EnrichedRightModule.Hom vectRepRight vectRepRight :=
  smulHomRight (2 : ℚ) vectRepRight

/-- Costello's bimodule `A` over itself, `(a₁, a₂) ↦ A(a₂, a₁)`, for `A = Vect_ℚ`: the
`Vect_ℚ − Vect_ℚ` bimodule of the identity functor, built here as the hom bimodule of the
identity enriched functor. Costello, §4.1, p. 22, introduces this bimodule. -/
def vectHomBimodule : EnrichedBimodule (ModuleCat ℚ) (ModuleCat ℚ) (ModuleCat ℚ) :=
  (EnrichedFunctor.id (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).homBimodule

/-- Carrier check only (says nothing of the action): the carrier of `vectRepLeft` at `X` is the
internal Hom `Hom(ℚ, X)`. -/
theorem vectRepLeft_obj (X : ModuleCat ℚ) : vectRepLeft.obj X = (ihom lineQ).obj X := rfl

/-- Carrier check only (says nothing of the action): the carrier of `vectRepRight` at `X` is the
dual `Hom(X, ℚ)`. -/
theorem vectRepRight_obj (X : ModuleCat ℚ) : vectRepRight.obj X = (ihom X).obj lineQ := rfl

/-- Carrier check only (says nothing of the actions): `vectHomBimodule` has carriers
`(a, b) ↦ Hom(a, b)`, Costello's `A(a₂, a₁)`. -/
theorem vectHomBimodule_left_obj (a b : ModuleCat ℚ) :
    (vectHomBimodule.left a).obj b = (ihom a).obj b := rfl

end VectModels

section VectHomModels

open scoped MonoidalClosed

/-- Identification of `vectRepLeftFst` on points: its component at `X` sends the point of a
linear map `g : ℚ → X` in `Hom(ℚ, X)` to the point of `g ∘ fst : ℚ² → X` in `Hom(ℚ², X)`.
No source statement: identification of the term (of the field `app` on points). -/
theorem vectRepLeftFst_app_point {X : ModuleCat ℚ} (g : lineQ ⟶ X) :
    eHomEquiv (ModuleCat ℚ) g ≫ vectRepLeftFst.app X =
      eHomEquiv (ModuleCat ℚ) (ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ) ≫ g) :=
  Canon.Models.VectYonedaPoints.precomp_point _ _

/-- Costello's first condition on a morphism of modules, read off the field `comm` evaluated
on points: for a linear map `f : X → Y`, with `M(f)` the action of the point of `f`, the square
`φ(Y) ∘ M(f) = N(f) ∘ φ(X)` commutes.
This holds for every term of `EnrichedLeftModule.Hom vectRepLeft vectRepLeftSq`, so it says
nothing specific about `vectRepLeftFst`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1,
unnumbered, p. 21, where this naturality square is the first condition on a morphism. -/
theorem vectRepLeftFst_natural {X Y : ModuleCat ℚ} (f : X ⟶ Y) :
    (ρ_ _).inv ≫ _ ◁ eHomEquiv (ModuleCat ℚ) f ≫ vectRepLeft.act X Y ≫ vectRepLeftFst.app Y =
      vectRepLeftFst.app X ≫ (ρ_ _).inv ≫ _ ◁ eHomEquiv (ModuleCat ℚ) f ≫
        vectRepLeftSq.act X Y := by
  rw [vectRepLeftFst.comm X Y, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- Separation from `2 • 𝟙` only (every morphism `vectRepLeft ⟶ vectRepLeftSq`, the zero map
included, passes it; zero is excluded by `vectRepLeftFst_app_point` and by
`vectRepLeftFst_app_ne_zero`): `vectRepLeftFst` is not an isomorphism of left modules, since
the second projection `ℚ² → ℚ` is not `g ∘ fst` for any `g : ℚ → ℚ`. -/
theorem vectRepLeftFst_not_isIso :
    ¬ IsIso (X := vectRepLeft) (Y := vectRepLeftSq) vectRepLeftFst := by
  intro h
  apply Canon.Models.VectYonedaPoints.fst_comp_ne_snd ((eHomEquiv (ModuleCat ℚ)).symm
    (eHomEquiv (ModuleCat ℚ) (ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ)) ≫
      (inv (X := vectRepLeft) (Y := vectRepLeftSq) vectRepLeftFst).app lineQ))
  apply (eHomEquiv (ModuleCat ℚ)).injective
  rw [← vectRepLeftFst_app_point, Equiv.apply_symm_apply]
  have hc : (inv (X := vectRepLeft) (Y := vectRepLeftSq) vectRepLeftFst).app lineQ ≫
      vectRepLeftFst.app lineQ = 𝟙 _ :=
    congrArg (fun k => EnrichedLeftModule.Hom.app k lineQ)
      (IsIso.inv_hom_id (X := vectRepLeft) (Y := vectRepLeftSq) vectRepLeftFst)
  exact (Category.assoc _ _ _).trans ((congrArg (fun k =>
    eHomEquiv (ModuleCat ℚ) (ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ)) ≫ k) hc).trans
      (Category.comp_id _))

/-- The degenerate term `vectRepLeftTwo` (multiplication by `2`) is an isomorphism of left
modules, with inverse multiplication by `1/2`. -/
theorem vectRepLeftTwo_isIso : IsIso (X := vectRepLeft) (Y := vectRepLeft) vectRepLeftTwo :=
  ⟨⟨smulHomLeft (1 / 2 : ℚ) vectRepLeft,
    EnrichedLeftModule.Hom.ext (funext fun X => by
      change ((2 : ℚ) • 𝟙 _) ≫ ((1 / 2 : ℚ) • 𝟙 _) = 𝟙 (vectRepLeft.obj X)
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      norm_num),
    EnrichedLeftModule.Hom.ext (funext fun X => by
      change ((1 / 2 : ℚ) • 𝟙 _) ≫ ((2 : ℚ) • 𝟙 _) = 𝟙 (vectRepLeft.obj X)
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      norm_num)⟩⟩

/-- Identification of `vectRepRightInl` on points: its component at `X` sends the point of a
linear map `g : X → ℚ` in `Hom(X, ℚ)` to the point of `inl ∘ g : X → ℚ²` in `Hom(X, ℚ²)`.
No source statement: identification of the term (of the field `app` on points). -/
theorem vectRepRightInl_app_point {X : ModuleCat ℚ} (g : X ⟶ lineQ) :
    eHomEquiv (ModuleCat ℚ) g ≫ vectRepRightInl.app X =
      eHomEquiv (ModuleCat ℚ) (g ≫ ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)) :=
  Canon.Models.VectYonedaPoints.postcomp_point _ _

/-- Costello's first condition on a morphism of modules, read off the field `comm` evaluated
on points: for a linear map `f : X → Y`, with `P(f)` the action of the point of `f`, the square
`φ(X) ∘ P(f) = Q(f) ∘ φ(Y)` commutes.
This holds for every term of `EnrichedRightModule.Hom vectRepRight vectRepRightSq`, so it says
nothing specific about `vectRepRightInl`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1,
unnumbered, p. 21, where this naturality square is the first condition on a morphism. -/
theorem vectRepRightInl_natural {X Y : ModuleCat ℚ} (f : X ⟶ Y) :
    (λ_ _).inv ≫ eHomEquiv (ModuleCat ℚ) f ▷ _ ≫ vectRepRight.act X Y ≫ vectRepRightInl.app X =
      vectRepRightInl.app Y ≫ (λ_ _).inv ≫ eHomEquiv (ModuleCat ℚ) f ▷ _ ≫
        vectRepRightSq.act X Y := by
  rw [vectRepRightInl.comm X Y, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- Separation from `2 • 𝟙` only (every morphism `vectRepRight ⟶ vectRepRightSq`, the zero map
included, passes it; zero is excluded by `vectRepRightInl_app_point` and by
`vectRepRightInl_app_ne_zero`): `vectRepRightInl` is not an isomorphism of right modules,
since the second inclusion `ℚ → ℚ²` is not `inl ∘ g` for any `g : ℚ → ℚ`. -/
theorem vectRepRightInl_not_isIso :
    ¬ IsIso (X := vectRepRight) (Y := vectRepRightSq) vectRepRightInl := by
  intro h
  apply Canon.Models.VectYonedaPoints.comp_inl_ne_inr ((eHomEquiv (ModuleCat ℚ)).symm
    (eHomEquiv (ModuleCat ℚ) (ModuleCat.ofHom (LinearMap.inr ℚ ℚ ℚ)) ≫
      (inv (X := vectRepRight) (Y := vectRepRightSq) vectRepRightInl).app lineQ))
  apply (eHomEquiv (ModuleCat ℚ)).injective
  rw [← vectRepRightInl_app_point, Equiv.apply_symm_apply]
  have hc : (inv (X := vectRepRight) (Y := vectRepRightSq) vectRepRightInl).app lineQ ≫
      vectRepRightInl.app lineQ = 𝟙 _ :=
    congrArg (fun k => EnrichedRightModule.Hom.app k lineQ)
      (IsIso.inv_hom_id (X := vectRepRight) (Y := vectRepRightSq) vectRepRightInl)
  exact (Category.assoc _ _ _).trans ((congrArg (fun k =>
    eHomEquiv (ModuleCat ℚ) (ModuleCat.ofHom (LinearMap.inr ℚ ℚ ℚ)) ≫ k) hc).trans
      (Category.comp_id _))

/-- The degenerate term `vectRepRightTwo` (multiplication by `2`) is an isomorphism of right
modules, with inverse multiplication by `1/2`. -/
theorem vectRepRightTwo_isIso : IsIso (X := vectRepRight) (Y := vectRepRight) vectRepRightTwo :=
  ⟨⟨smulHomRight (1 / 2 : ℚ) vectRepRight,
    EnrichedRightModule.Hom.ext (funext fun X => by
      change ((2 : ℚ) • 𝟙 _) ≫ ((1 / 2 : ℚ) • 𝟙 _) = 𝟙 (vectRepRight.obj X)
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      norm_num),
    EnrichedRightModule.Hom.ext (funext fun X => by
      change ((1 / 2 : ℚ) • 𝟙 _) ≫ ((2 : ℚ) • 𝟙 _) = 𝟙 (vectRepRight.obj X)
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      norm_num)⟩⟩

end VectHomModels

section VectModuleChecks

open scoped MonoidalClosed

/-- The action of `vectRepLeftSq` on points is composition: the points of `g : ℚ² → X` and
`f : X → Y` act to the point of `g ≫ f`. -/
theorem vectRepLeftSq_act_point {X Y : ModuleCat ℚ} (g : planeQ ⟶ X) (f : X ⟶ Y) :
    (λ_ _).inv ≫ (eHomEquiv (ModuleCat ℚ) g ⊗ₘ eHomEquiv (ModuleCat ℚ) f) ≫
      vectRepLeftSq.act X Y = eHomEquiv (ModuleCat ℚ) (g ≫ f) :=
  (eHomEquiv_comp (ModuleCat ℚ) g f).symm

/-- The action of `vectRepRightSq` on points is composition: the points of `f : X → Y` and
`g : Y → ℚ²` act to the point of `f ≫ g`. -/
theorem vectRepRightSq_act_point {X Y : ModuleCat ℚ} (f : X ⟶ Y) (g : Y ⟶ planeQ) :
    (λ_ _).inv ≫ (eHomEquiv (ModuleCat ℚ) f ⊗ₘ eHomEquiv (ModuleCat ℚ) g) ≫
      vectRepRightSq.act X Y = eHomEquiv (ModuleCat ℚ) (f ≫ g) :=
  (eHomEquiv_comp (ModuleCat ℚ) f g).symm

/-- Separation of the left modules: `Hom(ℚ, −)` and `Hom(ℚ², −)` are not isomorphic, since at
`ℚ` their carriers have dimensions `1` and `2`. -/
theorem vectRepLeft_not_iso_vectRepLeftSq : ¬ Nonempty (vectRepLeft ≅ vectRepLeftSq) := by
  rintro ⟨e⟩
  exact Canon.Models.VectYonedaPoints.not_iso_ihom_line_plane_left
    ⟨{ hom := e.hom.app lineQ
       inv := e.inv.app lineQ
       hom_inv_id := congrArg (fun k => EnrichedLeftModule.Hom.app k lineQ) e.hom_inv_id
       inv_hom_id := congrArg (fun k => EnrichedLeftModule.Hom.app k lineQ) e.inv_hom_id }⟩

/-- Separation of the right modules: `Hom(−, ℚ)` and `Hom(−, ℚ²)` are not isomorphic, since at
`ℚ` their carriers have dimensions `1` and `2`. -/
theorem vectRepRight_not_iso_vectRepRightSq : ¬ Nonempty (vectRepRight ≅ vectRepRightSq) := by
  rintro ⟨e⟩
  exact Canon.Models.VectYonedaPoints.not_iso_ihom_line_plane_right
    ⟨{ hom := e.hom.app lineQ
       inv := e.inv.app lineQ
       hom_inv_id := congrArg (fun k => EnrichedRightModule.Hom.app k lineQ) e.hom_inv_id
       inv_hom_id := congrArg (fun k => EnrichedRightModule.Hom.app k lineQ) e.inv_hom_id }⟩

/-- The left module of `vectHomBimodule` at `ℚ²` is `vectRepLeftSq`, action included. -/
theorem vectHomBimodule_left_planeQ : vectHomBimodule.left planeQ = vectRepLeftSq := rfl

/-- The left module of `vectHomBimodule` at `ℚ` is `vectRepLeft`, action included. -/
theorem vectHomBimodule_left_lineQ : vectHomBimodule.left lineQ = vectRepLeft := rfl

/-- The right module of `vectHomBimodule` at `ℚ²` is `vectRepRightSq`, action included: the
right action of the bimodule is composition. -/
theorem vectHomBimodule_rightAt_planeQ : vectHomBimodule.rightAt planeQ = vectRepRightSq := by
  show EnrichedRightModule.mk _ _ _ _ = EnrichedRightModule.mk _ _ _ _
  congr 1
  funext X Y
  exact (id_whiskerRight _ _ =≫ _).trans (Category.id_comp _)

/-- Separation of the bimodule: `vectHomBimodule` is not constant in its second variable, since
its left modules at `ℚ` and at `ℚ²` are not isomorphic. -/
theorem vectHomBimodule_left_not_iso :
    ¬ Nonempty (vectHomBimodule.left lineQ ≅ vectHomBimodule.left planeQ) :=
  vectRepLeft_not_iso_vectRepLeftSq

/-- Non-vanishing: the component of `vectRepRightInl` at `ℚ` is not zero (it sends the point of
`𝟙 ℚ` to the point of `inl`), so the zero morphism is not this term. -/
theorem vectRepRightInl_app_ne_zero : vectRepRightInl.app lineQ ≠ 0 := by
  intro h
  have h3 : (eHomEquiv (ModuleCat ℚ) (𝟙 lineQ) : 𝟙_ _ ⟶ vectRepRight.obj lineQ) ≫
      vectRepRightInl.app lineQ = 0 :=
    (congrArg (fun k => (eHomEquiv (ModuleCat ℚ) (𝟙 lineQ) : 𝟙_ _ ⟶ vectRepRight.obj lineQ) ≫ k)
      h).trans Limits.comp_zero
  have h1 := h3.symm.trans (vectRepRightInl_app_point (𝟙 lineQ))
  have h2 := congrArg (fun k => ((k.hom (1 : ℚ)).hom (1 : ℚ)).1) h1
  have hr : (((eHomEquiv (ModuleCat ℚ) (𝟙 lineQ ≫ ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ))).hom
      (1 : ℚ)).hom (1 : ℚ)).1 = 1 := by
    rw [Category.id_comp, MonoidalClosed.enrichedOrdinaryCategorySelf_homEquiv,
      MonoidalClosed.curry', ModuleCat.monoidalClosed_curry]
    simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
      LinearMap.coe_inl, Function.comp_apply]
    exact (ModuleCat.MonoidalCategory.rightUnitor_hom_apply (M := lineQ) (1 : ℚ) (1 : ℚ)).trans
      (one_smul ℚ _)
  have hl : (((0 : 𝟙_ (ModuleCat ℚ) ⟶ vectRepRightSq.obj lineQ).hom (1 : ℚ)).hom (1 : ℚ)).1 =
      0 := rfl
  exact zero_ne_one (hl.symm.trans (h2.trans hr))

/-- Non-vanishing: the component of `vectRepLeftFst` at `ℚ` is not zero (it sends the point of
`𝟙 ℚ` to the point of `fst`), so the zero morphism is not this term. -/
theorem vectRepLeftFst_app_ne_zero : vectRepLeftFst.app lineQ ≠ 0 := by
  intro h
  have h3 : (eHomEquiv (ModuleCat ℚ) (𝟙 lineQ) : 𝟙_ _ ⟶ vectRepLeft.obj lineQ) ≫
      vectRepLeftFst.app lineQ = 0 :=
    (congrArg (fun k => (eHomEquiv (ModuleCat ℚ) (𝟙 lineQ) : 𝟙_ _ ⟶ vectRepLeft.obj lineQ) ≫ k)
      h).trans Limits.comp_zero
  have h1 := h3.symm.trans (vectRepLeftFst_app_point (𝟙 lineQ))
  have h2 := congrArg (fun k => (k.hom (1 : ℚ)).hom ((1, 0) : ℚ × ℚ)) h1
  have hr : ((eHomEquiv (ModuleCat ℚ) (ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ) ≫ 𝟙 lineQ)).hom
      (1 : ℚ)).hom ((1, 0) : ℚ × ℚ) = 1 := by
    rw [Category.comp_id, MonoidalClosed.enrichedOrdinaryCategorySelf_homEquiv,
      MonoidalClosed.curry', ModuleCat.monoidalClosed_curry]
    simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
      LinearMap.coe_fst, Function.comp_apply]
    exact congrArg (fun p : ℚ × ℚ => p.1) ((ModuleCat.MonoidalCategory.rightUnitor_hom_apply
      (M := planeQ) ((1, 0) : ℚ × ℚ) (1 : ℚ)).trans (one_smul ℚ _))
  have hl : ((0 : 𝟙_ (ModuleCat ℚ) ⟶ vectRepLeftSq.obj lineQ).hom (1 : ℚ)).hom
      ((1, 0) : ℚ × ℚ) = 0 := rfl
  exact zero_ne_one (hl.symm.trans (h2.trans hr))

end VectModuleChecks

end CategoryTheory.ModuleOverCategorySanity
