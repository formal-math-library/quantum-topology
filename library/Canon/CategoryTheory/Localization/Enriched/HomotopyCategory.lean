import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.CategoryTheory.Localization.Enriched.Basic
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.CategoryTheory.Monoidal.Functor

universe w u₁ v₁ u₂ v₂ u₃ v₃ u

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite Limits HomotopicalAlgebra

namespace CategoryTheory.MonoidalCategory.ClosedModule

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction V M] (C : ClosedModule V M)

/-- The hom-object `M(x, y) = hom(x, y) : V` of a tensored and cotensored `V`-category.
Original citation: Riehl, Categorical Homotopy Theory, §10.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §14,
prose after Definition 14.3; §17, opening; Loregian, Coend calculus, arXiv:1501.02503, Definition
2.2.3.
Catalogue: ht-con-the-hov-category-hm-and-its-underlying-ordinary-category. -/
abbrev homObj (x y : M) : V := (C.enrichedHom.obj (op x)).obj y

/-- Evaluation `hom(x, y) ⊙ x ⟶ y`, the counit of `- ⊙ x ⊣ hom(x, -)`.
Original citation: Riehl, Categorical Homotopy Theory, §10.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §14,
prose after Definition 14.3; §17, opening; Loregian, Coend calculus, arXiv:1501.02503, Definition
2.2.3.
Catalogue: ht-con-the-hov-category-hm-and-its-underlying-ordinary-category. -/
def ev (x y : M) : C.homObj x y ⊙ₗ x ⟶ y :=
  (C.twoVariableAdjunction.adj₂.homEquiv (X₁ := x) (X₂ := C.homObj x y) (X₃ := y)).symm (𝟙 _)

/-- Composition `hom(y, z) ⊗ hom(x, y) ⟶ hom(x, z)`, transpose of `ev ∘ (1 ⊙ ev) ∘ α`.
Original citation: Riehl, Categorical Homotopy Theory, §10.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §14,
prose after Definition 14.3; §17, opening; Loregian, Coend calculus, arXiv:1501.02503, Definition
2.2.3.
Catalogue: ht-con-the-hov-category-hm-and-its-underlying-ordinary-category. -/
def homComp (x y z : M) : C.homObj y z ⊗ C.homObj x y ⟶ C.homObj x z :=
  C.twoVariableAdjunction.adj₂.homEquiv (X₁ := x)
    ((αₗ _ _ x).hom ≫ (C.homObj y z ⊴ₗ C.ev x y) ≫ C.ev y z)

/-- The identity `𝟙_ V ⟶ hom(x, x)`, transpose of the unit isomorphism `𝟙_ V ⊙ x ≅ x`.
Original citation: Riehl, Categorical Homotopy Theory, §10.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §14,
prose after Definition 14.3; §17, opening; Loregian, Coend calculus, arXiv:1501.02503, Definition
2.2.3.
Catalogue: ht-con-the-hov-category-hm-and-its-underlying-ordinary-category. -/
def homId (x : M) : 𝟙_ V ⟶ C.homObj x x :=
  C.twoVariableAdjunction.adj₂.homEquiv (X₁ := x) (λₗ x).hom

/-- `f : x ⟶ y` is a `V`-equivalence if every `γ hom(m, f) : γhom(m, x) ⟶ γhom(m, y)` is an
isomorphism, `γ = L'` a localization of `V` at its weak equivalences. Riehl asks that `f` become an
isomorphism in `hM`; the representable form is a deliberate transcription (enriched Yoneda).
Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
@[nolint unusedArguments]
def IsEnrichedEquivalence [CategoryWithWeakEquivalences V] {Ho' : Type*} [Category Ho']
    (L' : V ⥤ Ho') [L'.IsLocalization (weakEquivalences V)] {x y : M} (f : x ⟶ y) : Prop :=
  ∀ m : M, IsIso (L'.map ((C.enrichedHom.obj (op m)).map f))

variable [SymmetricCategory V] [MonoidalClosed V] [HomotopicalCategory V]
  [ClosedSymmetricMonoidalHomotopicalCategory V] {Ho : Type u₃} [Category.{v₃} Ho] (L : V ⥤ Ho)
  [L.IsLocalization (weakEquivalences V)]

/-- Composition of `hM`: `γhom(y,z) ⊗ᴸ γhom(x,y) → γ(hom(y,z) ⊗ hom(x,y)) → γhom(x,z)`.
Original citation: Riehl, Categorical Homotopy Theory, §10.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §14,
prose after Definition 14.3; §17, opening; Loregian, Coend calculus, arXiv:1501.02503, Definition
2.2.3.
Catalogue: ht-con-the-hov-category-hm-and-its-underlying-ordinary-category. -/
noncomputable def localizedComp (x y z : M) :
    ((derivedTensor L).obj (L.obj (C.homObj y z))).obj (L.obj (C.homObj x y)) ⟶
      L.obj (C.homObj x z) :=
  ((localizationLaxμ L).app (C.homObj y z)).app (C.homObj x y) ≫ L.map (C.homComp x y z)

open ClosedSymmetricMonoidalHomotopicalCategory in
/-- `γ* ⊗ᴸ γ* ≅ γ*`: `γ(Q* ⊗ Q*)` followed by `γ` of the weak equivalence `Q* ⊗ Q* → Q* → *`.
Original citation: Riehl, Categorical Homotopy Theory, §10.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §14,
prose after Definition 14.3; §17, opening; Loregian, Coend calculus, arXiv:1501.02503, Definition
2.2.3.
Catalogue: ht-con-the-hov-category-hm-and-its-underlying-ordinary-category. -/
noncomputable def derivedUnitIso :
    ((derivedTensor L).obj (L.obj (𝟙_ V))).obj (L.obj (𝟙_ V)) ≅ L.obj (𝟙_ V) :=
  ((@Localization.Lifting₂.iso _ _ _ _ _ _ _ _ _ _ L L (weakEquivalences V) (weakEquivalences V)
    _ (derivedTensor L) (Localization.instLifting₂Lift₂ _ _ L L)).app _).app _ ≪≫
    Localization.isoOfHom (L := L) (W := weakEquivalences V)
      (((leftDeformation (V := V)).ι.app (𝟙_ V) ▷ _ ≫ (λ_ _).hom) ≫ leftDeformation.ι.app (𝟙_ V))
      (MorphismProperty.comp_mem _ _ _ (weakEquivalence_unit_tensor (isCofibrantObjects _))
        (leftDeformation.weakEquivalence_ι_app _))

/-- Composition in the underlying category `hM(x,y) = HoV(γ*, γhom(x,y))`: `f`, then `g`, is
`γ* ≅ γ* ⊗ᴸ γ* → γhom(y,z) ⊗ᴸ γhom(x,y) → γhom(x,z)`.
Original citation: Riehl, Categorical Homotopy Theory, §10.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §14,
prose after Definition 14.3; §17, opening; Loregian, Coend calculus, arXiv:1501.02503, Definition
2.2.3.
Catalogue: ht-con-the-hov-category-hm-and-its-underlying-ordinary-category. -/
noncomputable def underlyingComp {x y z : M} (f : L.obj (𝟙_ V) ⟶ L.obj (C.homObj x y))
    (g : L.obj (𝟙_ V) ⟶ L.obj (C.homObj y z)) : L.obj (𝟙_ V) ⟶ L.obj (C.homObj x z) :=
  (derivedUnitIso L).inv ≫ ((derivedTensor L).map g).app _ ≫ ((derivedTensor L).obj _).map f ≫
    C.localizedComp L x y z

/-- The localization `M → hM` on morphisms: `f : x ⟶ y` goes to `γ` of its name
`𝟙_ V ⟶ hom(x, y)`, the transpose of `𝟙_ V ⊙ x ≅ x → y`. Only the arrow map of Riehl's
canonical functor; the functor, the identity on objects, is `localizationFunctor`, which exists
only under `HasHomotopyLaws` (Riehl's functor always exists). For every localization `γ` this map
sends `𝟙 x` to `γ(homId x)` and `f ≫ g` to `underlyingComp` of the images (proved, not assumed).
Original citation: Riehl, Categorical Homotopy Theory, §10.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §17,
before Example 17.1.
Catalogue: ht-con-localization-functor-m-hm. -/
noncomputable def localizationMap {x y : M} (f : x ⟶ y) : L.obj (𝟙_ V) ⟶ L.obj (C.homObj x y) :=
  L.map (C.twoVariableAdjunction.adj₂.homEquiv (X₁ := x) ((λₗ x).hom ≫ f))

/-- The coherence of `hM` (Riehl, Lemma 3.4.3): underlying composition is unital and
associative, and `M → hM` preserves composition.
Original citation: Riehl, Categorical Homotopy Theory, §10.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Proposition 16.2.
Catalogue: ht-con-the-hov-category-hm-and-its-underlying-ordinary-category. -/
class HasHomotopyLaws : Prop where
  id_comp {x y : M} (f : L.obj (𝟙_ V) ⟶ L.obj (C.homObj x y)) :
    C.underlyingComp L (L.map (C.homId x)) f = f
  comp_id {x y : M} (f : L.obj (𝟙_ V) ⟶ L.obj (C.homObj x y)) :
    C.underlyingComp L f (L.map (C.homId y)) = f
  assoc {x y z t : M} (f : L.obj (𝟙_ V) ⟶ L.obj (C.homObj x y))
    (g : L.obj (𝟙_ V) ⟶ L.obj (C.homObj y z)) (h : L.obj (𝟙_ V) ⟶ L.obj (C.homObj z t)) :
    C.underlyingComp L (C.underlyingComp L f g) h = C.underlyingComp L f (C.underlyingComp L g h)
  map_comp {x y z : M} (f : x ⟶ y) (g : y ⟶ z) :
    C.localizationMap L (f ≫ g) = C.underlyingComp L (C.localizationMap L f) (C.localizationMap L g)

/-- The underlying category of the `HoV`-category `hM`: the objects of `M`. Only the carrier: the
hom-sets `hM(x, y) = HoV(γ*, γhom(x, y))`, identities and composition are the `Category` instance
`instCategoryHomotopyCategoryOfHasHomotopyLaws`, under `[C.HasHomotopyLaws L]` with `L` a
localization at the weak equivalences; this def binds no hypothesis on `_L`. `C : ClosedModule V M`
presents `M` as a tensored and cotensored `V`-category (Riehl, Proposition 10.1.4); a `V`-category
without tensors and cotensors is not covered. The `HoV`-enriched `hM` itself is not rendered: `Ho`
carries no monoidal structure here.
Original citation: Riehl, Categorical Homotopy Theory, §10.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Proposition 16.2.
Catalogue: ht-con-the-hov-category-hm-and-its-underlying-ordinary-category. -/
@[nolint unusedArguments]
def HomotopyCategory (_C : ClosedModule V M) (_L : V ⥤ Ho) : Type u₂ := M

/-- `hM(x, y) = HoV(γ*, γhom(x, y))`, identities `γ(id)`, composition `underlyingComp`.
Conditional on the assumed class `HasHomotopyLaws` (Riehl derives the laws from Lemma 3.4.3):
unitality holds for every localization, associativity is not proved here; the field `map_comp`
is not used by this instance.
Original citation: Riehl, Categorical Homotopy Theory, §10.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Proposition 16.2.
Catalogue: ht-con-the-hov-category-hm-and-its-underlying-ordinary-category. -/
noncomputable instance [C.HasHomotopyLaws L] : Category.{v₃} (C.HomotopyCategory L) where
  Hom x y := L.obj (𝟙_ V) ⟶ L.obj (C.homObj (M := M) x y)
  id x := L.map (C.homId (M := M) x)
  comp f g := C.underlyingComp L f g
  id_comp f := HasHomotopyLaws.id_comp f
  comp_id f := HasHomotopyLaws.comp_id f
  assoc f g h := HasHomotopyLaws.assoc f g h

/-- The canonical functor `M → hM`, called localization: the identity on objects. It exists here
only under the assumed class `HasHomotopyLaws`.
Original citation: Riehl, Categorical Homotopy Theory, §10.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §17,
prose before Example 17.1.
Catalogue: ht-con-localization-functor-m-hm. -/
noncomputable def localizationFunctor [C.HasHomotopyLaws L] : M ⥤ C.HomotopyCategory L where
  obj x := x
  map f := C.localizationMap L f
  map_id x := congrArg L.map (congrArg (C.twoVariableAdjunction.adj₂.homEquiv (X₁ := x)
    (X₂ := 𝟙_ V) (X₃ := x)) (Category.comp_id ((λₗ x).hom : 𝟙_ V ⊙ₗ x ⟶ x)))
  map_comp f g := HasHomotopyLaws.map_comp f g

open ClosedSymmetricMonoidalHomotopicalCategory in
/-- `M` is locally fibrant if every hom-object `hom(m, m')` lies in the fibrant objects `V_R`.
Original citation: Riehl, Categorical Homotopy Theory, §10.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Proposition 17.5 (hypothesis) and remark after its proof; Lurie, Higher Topos Theory,
arXiv:math/0608040, Definition A.3.2.9.
Catalogue: ht-def-locally-fibrant-v-category. -/
def IsLocallyFibrant : Prop := ∀ m m' : M, fibrantObjects (V := V) (C.homObj m m')

end CategoryTheory.MonoidalCategory.ClosedModule

namespace HomotopicalAlgebra

/-- Pushout-product condition: for cofibrations `f₁`, `f₂` the Leibniz map of `F` is a cofibration,
trivial if `f₁` or `f₂` is.
Original citation: Riehl, Categorical Homotopy Theory, 9.2.5.
See more: Lenz, G-global homotopy theory and algebraic K-theory, arXiv:2012.12676; Rognes, Spectral
Sequences; Schwede, Shipley, Algebras and modules in monoidal model categories, arXiv:math/9801082.
Catalogue: ht-def-standing-hypotheses-for-weighted-homotopy-limits-and-colimit. -/
def IsLeftQuillenBifunctor {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
    [ModelCategory C₁] [ModelCategory C₂] [ModelCategory C₃] (F : C₁ ⥤ C₂ ⥤ C₃) : Prop :=
  ∀ ⦃X₁ Y₁ : C₁⦄ ⦃X₂ Y₂ : C₂⦄ (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂), Cofibration f₁ → Cofibration f₂ →
    Cofibration (Functor.PushoutObjObj.ofHasPushout F f₁ f₂).ι ∧ (WeakEquivalence f₁ ∨
      WeakEquivalence f₂ → WeakEquivalence (Functor.PushoutObjObj.ofHasPushout F f₁ f₂).ι)

/-- Standing hypotheses for weighted homotopy (co)limits, `D` unenriched: (i) `V` a closed symmetric
monoidal category, as Riehl's bases of enrichment are, and a monoidal model category (unit
conditions on both sides), `|-| ⊣ Sing : sSet ⇄ V` strong monoidal left Quillen; (ii) `M` a
`V`-model category;
(iii) deformations of `D ⥤ M` to pointwise (co)fibrant diagrams, of `Dᵒᵖ ⥤ V` to pointwise
cofibrant weights; (iv) the hom-objects `∐ *` of the free `V`-category on `D` cofibrant, units
cofibrations: `*` is cofibrant. The model categories `V` and `M` are complete and cocomplete, as
Riehl's are (Definition 11.3.1) and Mathlib's need not be: small means of the size of `D`. Only the
unenriched setting is rendered (Riehl, setting (ii)
before 9.2.5; not hypothesis (ii) above): `D` an ordinary category, read as
the free `V`-category on `D`; a `V`-enriched `D` with `V`-functor categories is not. For empty `D`
the field `isCofibrant_unit` is stronger than the vacuous (iv).
Original citation: Riehl, Categorical Homotopy Theory, 9.2.5.
See more: Lenz, G-global homotopy theory and algebraic K-theory, arXiv:2012.12676; Rognes, Spectral
Sequences; Schwede, Shipley, Algebras and modules in monoidal model categories, arXiv:math/9801082.
Catalogue: ht-def-standing-hypotheses-for-weighted-homotopy-limits-and-colimit. -/
structure WeightedHomotopyLimitHypotheses (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V]
    [SymmetricCategory V] [MonoidalClosed V] [ModelCategory V] (M : Type u₂) [Category.{v₂} M]
    [ModelCategory M] [MonoidalLeftAction V M] (D : Type w) [SmallCategory D] where
  hasLimits_base : HasLimitsOfSize.{w, w} V
  hasColimits_base : HasColimitsOfSize.{w, w} V
  hasLimits : HasLimitsOfSize.{w, w} M
  hasColimits : HasColimitsOfSize.{w, w} M
  realization : SSet.{u} ⥤ V
  sing : V ⥤ SSet.{u}
  adj : realization ⊣ sing
  monoidal : realization.Monoidal
  cofibration_map {X Y : SSet.{u}} (f : X ⟶ Y) : Mono f → Cofibration (realization.map f)
  weakEquivalence_map {X Y : SSet.{u}} (f : X ⟶ Y) :
    Mono f → SSet.IsWeakEquivalence f → WeakEquivalence (realization.map f)
  tensor_isLeftQuillen : IsLeftQuillenBifunctor (curriedTensor V)
  unit_tensor {Q X : V} (q : Q ⟶ 𝟙_ V) : IsCofibrant Q → WeakEquivalence q → IsCofibrant X →
    WeakEquivalence (q ▷ X ≫ (λ_ X).hom)
  unit_tensor_right {Q X : V} (q : Q ⟶ 𝟙_ V) : IsCofibrant Q → WeakEquivalence q → IsCofibrant X →
    WeakEquivalence (X ◁ q ≫ (ρ_ X).hom)
  closedModule : ClosedModule V M
  action_isLeftQuillen : IsLeftQuillenBifunctor (curriedAction V M)
  unit_action {Q : V} {m : M} (q : Q ⟶ 𝟙_ V) : IsCofibrant Q → WeakEquivalence q →
    IsCofibrant m → WeakEquivalence (q ⊵ₗ m ≫ (λₗ m).hom)
  cofibrantDiagram : (D ⥤ M) ⥤ D ⥤ M
  cofibrantDiagramπ : cofibrantDiagram ⟶ 𝟭 _
  cofibrantDiagram_spec (F : D ⥤ M) (d : D) :
    IsCofibrant ((cofibrantDiagram.obj F).obj d) ∧ WeakEquivalence ((cofibrantDiagramπ.app F).app d)
  fibrantDiagram : (D ⥤ M) ⥤ D ⥤ M
  fibrantDiagramι : 𝟭 _ ⟶ fibrantDiagram
  fibrantDiagram_spec (F : D ⥤ M) (d : D) :
    IsFibrant ((fibrantDiagram.obj F).obj d) ∧ WeakEquivalence ((fibrantDiagramι.app F).app d)
  cofibrantWeight : (Dᵒᵖ ⥤ V) ⥤ Dᵒᵖ ⥤ V
  cofibrantWeightπ : cofibrantWeight ⟶ 𝟭 _
  cofibrantWeight_spec (G : Dᵒᵖ ⥤ V) (d : Dᵒᵖ) :
    IsCofibrant ((cofibrantWeight.obj G).obj d) ∧ WeakEquivalence ((cofibrantWeightπ.app G).app d)
  isCofibrant_unit : IsCofibrant (𝟙_ V)

end HomotopicalAlgebra

namespace SSet

/-- The weak equivalences of simplicial sets (`SSet.IsWeakEquivalence`) as a class of maps.
Original citation: Riehl, Categorical Homotopy Theory, p. 117.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.1.4, prose after Remark 1.1.4.3; Lurie,
Kerodon, Corollary 3.4.5.5.
Catalogue: ht-def-homotopy-category-of-spaces. -/
def weakHomotopyEquivalences : MorphismProperty SSet.{u} := fun _ _ f ↦ IsWeakEquivalence f

/-- The homotopy category of spaces `H = Ho(sSet) ≃ Ho(Top)`: weak equivalences inverted.
Original citation: Riehl, Categorical Homotopy Theory, p. 117.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.1.4, prose after Remark 1.1.4.3; Lurie,
Kerodon, Corollary 3.4.5.5.
Catalogue: ht-def-homotopy-category-of-spaces. -/
def ClassicalHomotopyCategory : Type (u + 1) := weakHomotopyEquivalences.{u}.Localization

/-- The category structure of `H`, that of the localization.
Original citation: Riehl, Categorical Homotopy Theory, p. 117.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.1.4, prose after Remark 1.1.4.3; Lurie,
Kerodon, Corollary 3.4.5.5.
Catalogue: ht-def-homotopy-category-of-spaces. -/
instance : Category.{u + 1} ClassicalHomotopyCategory.{u} :=
  inferInstanceAs (Category weakHomotopyEquivalences.Localization)

/-- The localization functor `sSet → H`.
Original citation: Riehl, Categorical Homotopy Theory, p. 117.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.1.4, prose after Remark 1.1.4.3; Lurie,
Kerodon, Corollary 3.4.5.5.
Catalogue: ht-def-homotopy-category-of-spaces. -/
def toClassicalHomotopyCategory : SSet.{u} ⥤ ClassicalHomotopyCategory.{u} :=
  weakHomotopyEquivalences.Q

end SSet

/-- The localization `[-] : Top → H`, `X ↦ γ(Sing X)`; under `H ≃ Ho(Top)` this is the CW
replacement `[X] = |Sing X| → X`.
Original citation: Riehl, Categorical Homotopy Theory, p. 222.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.1.3, prose after Definition 1.1.3.4;
§1.1.4 (|Sing X| → X).
Catalogue: ht-def-localization-functor-top-h-via-cw-replacement. -/
noncomputable def TopCat.toClassicalHomotopyCategory :
    TopCat.{u} ⥤ SSet.ClassicalHomotopyCategory.{u} :=
  TopCat.toSSet ⋙ SSet.toClassicalHomotopyCategory
