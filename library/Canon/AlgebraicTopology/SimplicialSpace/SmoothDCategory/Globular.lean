import Canon.AlgebraicTopology.SimplicialSpace.RezkTheta
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Multiple
import Canon.AlgebraicTopology.SimplicialCategory.FreeAdjunction
import Canon.Geometry.Manifold.StructuredManifold.StructuredSite
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.GeneratingSets

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory

namespace Multisimplex

variable {d : ℕ}

/-- `m̂`: the `j`th simplex of `m` is replaced by `[0]` when some `m_i`, `i < j`, is `[0]`.
Slots are indexed by `Fin d`, numbered `0..d-1`, for the printed indices `1..d` in the same
order. Only `m̂` is rendered here; the printed map `ψ_m` is `globularMap`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
Catalogue: qt-def-globular-maps. -/
def globularize (m : Multisimplex d) : Multisimplex d :=
  fun j => if ∃ i < j, (m i).len = 0 then ⦋0⦌ else m j

/-- The canonical map `m → m̂`: the unique map to `[0]` in the collapsed slots, else the identity.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
Catalogue: qt-def-globular-maps. -/
def toGlobularize (m : Multisimplex d) : m ⟶ globularize m := fun j =>
  if h : ∃ i < j, (m i).len = 0 then
    SimplexCategory.const _ _ 0 ≫ eqToHom (if_pos h).symm
  else eqToHom (if_neg h).symm

/-- The globular map `ψ_m : Y_m → Y_m̂` of discrete representables in `PSh_Δ(Δ^{×d})`.
`Y_m` is encoded as `coyoneda` on the opposite site followed by the constant simplicial set,
that is, the representable presheaf of sets regarded as a discrete simplicial presheaf.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
Catalogue: qt-def-globular-maps. -/
def globularMap (m : Multisimplex d) :
    discreteCorepr (op m) ⟶ discreteCorepr (op (globularize m)) :=
  Functor.whiskerRight (coyoneda.map (toGlobularize m).op.op) (Functor.const SimplexCategoryᵒᵖ)

/-- The maps `Y_c ⊠ ψ_m` over a small category `A` of parameters, `c` in `A` and `m` in `Δ^{×d}`,
`A` standing for the opposite of the parameter site. With `A = Γᵒᵖ` this is the globular part of
the non-smooth localisation. -/
def globularGenerators (A : Type) [SmallCategory A] (d : ℕ) :
    MorphismProperty (A × (Multisimplex d)ᵒᵖ ⥤ SSet.{0}) :=
  MorphismProperty.externalProducts (Prod.fst _ _) (Prod.snd _ _) discreteCorepr
    (MorphismProperty.ofHoms fun m : Multisimplex d => globularMap m)

/-- `S_glob`: the external products of the globular maps `ψ_m`, `m` in `Δ^{×d}`, with the
representables of `StCart × Γ`, the structured cartesian spaces of a site of structured manifolds
times Segal's `Γ`.

See more: grady-pavlov-extended-field-theories-local p.11
See more: grady-pavlov-extended-field-theories-local p.11
Convention: presheaves are covariant functors on the opposite categories, `FinPointed` is `Γᵒᵖ`, and the copies of `Δ` are numbered from `0`. -/
def globularLocalizers (S : Manifold.StructuredSite) (d : ℕ) :
    MorphismProperty ((S.StCartᵒᵖ × FinPointed) × (Multisimplex d)ᵒᵖ ⥤ SSet.{0}) :=
  globularGenerators (S.StCartᵒᵖ × FinPointed) d

end Multisimplex

namespace MultisimplicialPresheaf

variable {S : Type} [SmallCategory S]

/-- The maps at which the globular structure localizes, on simplicial presheaves on
`S × Γ × Δ^{×d}`, for a small category `S` with a notion of cover `K`: the union of `S_Δ`, `S_Γ`,
the Čech maps of the covers in `K` and the globular maps `Y_c ⊠ ψ_m`, with `c` in `S × Γ`. For the
structured cartesian spaces of a site of structured manifolds with their good open covers this is
`S_StCart ∪ S_Γ ∪ S_Δ ∪ S_glob`, and for `S = Cart` it is
`SmoothMultisimplicialPresheaf.globularLocalizingSet`. -/
def globularLocalizingSet (K : Precoverage S) (d : ℕ) :
    MorphismProperty ((Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :=
  deltaGenerators S (Fin d) ⊔ gammaGenerators S (Fin d) ⊔ coverGenerators (Fin d) K ⊔
    Multisimplex.globularGenerators (Sᵒᵖ × FinPointed) d

end MultisimplicialPresheaf

namespace SmoothMultisimplicialPresheaf

variable (d : ℕ)

/-- `S_Cart ∪ S_Γ ∪ S_Δ ∪ S_glob` on `Cart × Γ × Δ^{×d}`, over the site `Cart` of Cartesian spaces.
This is only the set of localizing morphisms, not the globular model structure itself. It is
narrower than the generality of the site `StCart` of Cartesian spaces with good open covers.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.7, p. 12.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.1.4, p. 8.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
def globularLocalizingSet : MorphismProperty (SmoothMultisimplicialPresheaf (Fin d)) :=
  localizingSet (Fin d) ⊔ Multisimplex.globularGenerators (CartesianSpaceᵒᵖ × FinPointed) d

/-- Weak equivalences of `C∞Cat⊗_{∞,d}`: the left Bousfield localisation of the injective
structure at `globularLocalizingSet`; cofibrations are the monomorphisms.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.7, p. 12.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.1.4, p. 8.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
def globularWeakEquivalences : MorphismProperty (SmoothMultisimplicialPresheaf (Fin d)) :=
  SimplicialPresheaf.localWeakEquivalences (globularLocalizingSet d)

/-- Fibrations of `C∞Cat⊗_{∞,d}`: lifting against monomorphisms that are globular weak
equivalences.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.7, p. 12.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.1.4, p. 8.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
def globularFibrations : MorphismProperty (SmoothMultisimplicialPresheaf (Fin d)) :=
  SimplicialPresheaf.localFibrations (globularLocalizingSet d)

variable {d}
variable {S : Type} [SmallCategory S]

/-- A fibrant replacement functor `R` of the globular model structure on simplicial presheaves on
`S × Γ × Δ^{×d}`, the category `S` covered by `K`: a natural map `Y → RY` which is a trivial
cofibration, with `RY` fibrant. The cofibrations are the monomorphisms, the weak equivalences are
those of the left Bousfield localization at `MultisimplicialPresheaf.globularLocalizingSet K d`,
and an object is fibrant when its map to the terminal object lifts against trivial cofibrations.

See more: grady-pavlov-extended-field-theories-local p.13
See more: grady-pavlov-extended-field-theories-local p.12
Convention: stated for every small category `S` with a precoverage `K`; the source's case is `StCart` of a site of structured manifolds with its good open covers. -/
structure GlobularFibrantReplacement (K : Precoverage S) (d : ℕ) where
  /-- The functor `R`. -/
  obj : ((Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⥤
    ((Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
  /-- The natural map `Y → RY`. -/
  unit : 𝟭 _ ⟶ obj
  /-- `Y → RY` is a monomorphism and a globular weak equivalence. -/
  trivialCofibration (Y : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    SimplicialPresheaf.injectiveCofibrations _ (unit.app Y) ∧
      SimplicialPresheaf.localWeakEquivalences
        (MultisimplicialPresheaf.globularLocalizingSet K d) (unit.app Y)
  /-- `RY` is globularly fibrant. -/
  fibrant (Y : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    SimplicialPresheaf.localFibrations (MultisimplicialPresheaf.globularLocalizingSet K d)
      (terminal.from (obj.obj Y))

/-- `g̃ = id × id × g : S × Γ × Δ^{×d} → S × Γ × Θ_d` on opposite sites, for the comparison
functor `g = Theta.fromMultisimplex d` to Joyal's category `Θ_d`.

See more: grady-pavlov-extended-field-theories-local p.13
See more: grady-pavlov-extended-field-theories-local p.12
Convention: stated for every small category `S`, the source's case being `StCart` of a site of structured manifolds; presheaves are covariant functors on the opposite categories, and `FinPointed` is `Γᵒᵖ`. -/
def thetaComparison :
    (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ (Sᵒᵖ × FinPointed) × (Theta d)ᵒᵖ :=
  (𝟭 _).prod (Theta.fromMultisimplex d).op

/-- `g̃_*`, right adjoint of the restriction `g̃^*`: the right Kan extension along `g̃`.

See more: grady-pavlov-extended-field-theories-local p.13
See more: grady-pavlov-extended-field-theories-local p.12
Convention: stated for every small category `S`, the source's case being `StCart` of a site of structured manifolds. -/
def thetaPushforward : ((Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⥤
    ((Sᵒᵖ × FinPointed) × (Theta d)ᵒᵖ ⥤ SSet.{0}) :=
  (thetaComparison (d := d) (S := S)).ran

end SmoothMultisimplicialPresheaf

/-! ### Day convolution on `A × Γ × Q`

On simplicial presheaves on `A × Γ × Q`, `Q` a category of shapes such as `Δ^{×d}` or `Θ_d`, the
Day convolution of the cartesian structures on the parameters and on `Q` and the smash product on `Γ`: the
product is pointwise in the parameters and in `Q` and convolves along the smash product in `Γ`. At
`Q = (Δ^ι)ᵒᵖ` and `A = Cartᵒᵖ` these are `SmoothMultisimplicialPresheaf.dayTensor` and
`internalHom`. The category `A` of parameters is the opposite of the site, such as `StCartᵒᵖ`. -/

namespace SmoothGammaPresheaf

variable {A : Type} [SmallCategory A] (Q : Type) [SmallCategory Q]

/-- The action `(x, y) ↦` (the parameter and shape of `y`, with the smash product of the
finite pointed sets of `y` and `x`) through which the internal hom is computed. -/
def smashAction :
    ((A × FinPointed) × Q) × ((A × FinPointed) × Q) ⥤
      (A × FinPointed) × Q :=
  Functor.prod' (Functor.prod' (Prod.snd _ _ ⋙ Prod.fst _ _ ⋙ Prod.fst _ _)
    (Functor.prod' (Prod.snd _ _ ⋙ Prod.fst _ _ ⋙ Prod.snd _ _)
      (Prod.fst _ _ ⋙ Prod.fst _ _ ⋙ Prod.snd _ _) ⋙ FinPointed.smash))
    (Prod.snd _ _ ⋙ Prod.snd _ _)

/-- `(c, (i, j), q) ↦ (c, i ∧ j, q)`. -/
def smashPairs :
    (A × (FinPointed × FinPointed)) × Q ⥤ (A × FinPointed) × Q :=
  ((𝟭 _).prod FinPointed.smash).prod (𝟭 _)

/-- `(c, (i, j), q) ↦ ((c, i, q), (c, j, q))`. -/
def diagonalPairs :
    (A × (FinPointed × FinPointed)) × Q ⥤
      ((A × FinPointed) × Q) × ((A × FinPointed) × Q) :=
  Functor.prod'
    (Functor.prod' (Functor.prod' (Prod.fst _ _ ⋙ Prod.fst _ _)
      (Prod.fst _ _ ⋙ Prod.snd _ _ ⋙ Prod.fst _ _)) (Prod.snd _ _))
    (Functor.prod' (Functor.prod' (Prod.fst _ _ ⋙ Prod.fst _ _)
      (Prod.fst _ _ ⋙ Prod.snd _ _ ⋙ Prod.snd _ _)) (Prod.snd _ _))

/-- The Day convolution product `A ⊗ B`: the left Kan extension of
`(c, (i, j), q) ↦ A(c, i, q) × B(c, j, q)` along the smash product.

See more: standard textbooks
Convention: stated for every small category `A` of parameters and `Q` of shapes, the source's case being the opposites of `Cart` and `Δ^{×d}`; presheaves are covariant functors on the opposite categories, and `FinPointed` is `Γᵒᵖ`. -/
def dayTensor : ((A × FinPointed) × Q ⥤ SSet.{0}) ⥤
    ((A × FinPointed) × Q ⥤ SSet.{0}) ⥤
      ((A × FinPointed) × Q ⥤ SSet.{0}) :=
  externalProductBifunctorCurried _ _ SSet.{0} ⋙ (Functor.whiskeringRight _ _ _).obj
    (Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (diagonalPairs Q) ⋙
      (smashPairs Q).lan)

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory

/-- The internal hom adjoint to the Day convolution: at `(c, j, q)` the space of maps from `B`,
restricted to `(c, q)`, to `C` shifted by smashing with `j`.

See more: standard textbooks
Convention: stated for every small category `A` of parameters and `Q` of shapes, the source's case being the opposites of `Cart` and `Δ^{×d}`; presheaves are covariant functors on the opposite categories, and `FinPointed` is `Γᵒᵖ`. -/
def internalHom : ((A × FinPointed) × Q ⥤ SSet.{0})ᵒᵖ ⥤
    ((A × FinPointed) × Q ⥤ SSet.{0}) ⥤
      ((A × FinPointed) × Q ⥤ SSet.{0}) :=
  Functor.curry.obj (Functor.curry.obj (Functor.prod'
      (Functor.prod' (Prod.fst _ _ ⋙ Prod.fst _ _) (Prod.snd _ _ ⋙
          ((((𝟭 _).prod ((Functor.const FinPointed).obj (FinPointed.of 0))).prod (𝟭 _)).op ⋙
            coyoneda ⋙ (Functor.whiskeringRight _ _ _).obj
              (Functor.const SimplexCategoryᵒᵖ)).rightOp) ⋙
        (prodOpEquiv (C := (A × FinPointed) × Q ⥤ SSet.{0})
          (D := (A × FinPointed) × Q ⥤ SSet.{0})).inverse ⋙ (tensor _).op)
      (Functor.prod' (Prod.fst _ _ ⋙ Prod.snd _ _) (Prod.snd _ _) ⋙
        Functor.uncurry.obj ((Functor.whiskeringLeft _ _ _).obj (smashAction Q) ⋙
          Functor.curry)) ⋙
    Functor.uncurry.obj
      (eHomFunctor SSet.{0} ((A × FinPointed) × Q ⥤ SSet.{0}))))

end SmoothGammaPresheaf

namespace SmoothMultisimplicialPresheaf

variable {d : ℕ} {S : Type} [SmallCategory S] {K : Precoverage S}

/-- `Y ⊗_glob Z = g̃^*(g̃_* RY ⊗ g̃_* RZ)`, with `⊗` the Day convolution on `S × Γ × Θ_d`.

See more: grady-pavlov-extended-field-theories-local p.13
See more: grady-pavlov-extended-field-theories-local p.12
Convention: stated for every small category `S` with a precoverage, the source's case being `StCart` with its good open covers; the convolution is pointwise in `S`, which is the Day convolution of the cartesian structure where `S` has finite products, as `StCart` has. -/
def globularProduct (R : GlobularFibrantReplacement K d)
    (Y Z : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  thetaComparison ⋙
    ((SmoothGammaPresheaf.dayTensor (Theta d)ᵒᵖ).obj (thetaPushforward.obj (R.obj.obj Y))).obj
      (thetaPushforward.obj (R.obj.obj Z))

/-- `Fun⊗(Y, Z) = g̃^* Hom_Θ(g̃_* RY, g̃_* RZ)`, with `Hom_Θ` the internal hom of the Day
convolution on `S × Γ × Θ_d`.

See more: grady-pavlov-extended-field-theories-local p.13
See more: grady-pavlov-extended-field-theories-local p.12
Convention: stated for every small category `S` with a precoverage, the source's case being `StCart` with its good open covers; the convolution is pointwise in `S`. -/
def globularFunctorObject (R : GlobularFibrantReplacement K d)
    (Y Z : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  thetaComparison ⋙
    ((SmoothGammaPresheaf.internalHom (Theta d)ᵒᵖ).obj
      (op (thetaPushforward.obj (R.obj.obj Y)))).obj (thetaPushforward.obj (R.obj.obj Z))

/-- The core `C× = ev_{1,…,d}(RC)` (right derived `ev_S`, `S = {1, …, d}`): the fibrant
replacement at `([0], …, [0])`, a presheaf on `Cart × Γ`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.2.9, p. 10.
Catalogue: qt-def-core-of-a-category. -/
def core (R : GlobularFibrantReplacement CartesianSpace.goodOpenCover d) (C : SmoothMultisimplicialPresheaf (Fin d)) :
    CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0} :=
  Prod.sectL _ (op fun i : ↥(Set.univ : Set (Fin d))ᶜ => (i.2 (Set.mem_univ i.1)).elim) ⋙
    (Multisimplex.evalZero (A := CartesianSpaceᵒᵖ × FinPointed) Set.univ).obj (R.obj.obj C)

/-- `C(U, ⟨1⟩, m)`, an (∞, d−k)-category: `C` at `U`, `⟨1⟩`, `m ∈ Δ^{×k}` in the first `k`
directions.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.2, p. 11.
Catalogue: qt-def-d-category-with-adjoints-for-k-morphisms. -/
def kMorphisms (C : SmoothMultisimplicialPresheaf (Fin d)) (U : CartesianSpace) (k : ℕ)
    (m : {i | (i : Fin d).val < k} → SimplexCategory) :
    (↥{i | (i : Fin d).val < k}ᶜ → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  Prod.sectR ((op U, FinPointed.of 1) : CartesianSpaceᵒᵖ × FinPointed) _ ⋙
    (Multisimplex.partialEval {i | (i : Fin d).val < k} m).obj C

end SmoothMultisimplicialPresheaf

/-- `PSh_Δ(Γ × Δ^ι)`, simplicial presheaves on `Γ × Δ^ι` (no `Cart` factor).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.8, p. 12.
Catalogue: qt-def-non-smooth-d-categories-uple-and-globular-model-structures. -/
abbrev GammaMultisimplicialPresheaf (ι : Type) : Type 1 :=
  FinPointed × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}

namespace GammaMultisimplicialPresheaf

variable (ι : Type) (d : ℕ)

/-- `S_Δ ∪ S_Γ` with `Cart` dropped: `Y_c ⊠` Rezk's maps in each direction, `Y_c ⊠` Segal's
Γ-maps.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.8, p. 12.
Catalogue: qt-def-non-smooth-d-categories-uple-and-globular-model-structures. -/
def upleLocalizingSet : MorphismProperty (GammaMultisimplicialPresheaf ι) :=
  (⨆ k : ι, MorphismProperty.externalProducts
    ((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op)
    (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op) discreteCorepr
    SimplicialPresheaf.rezkLocalizingMaps) ⊔
  MorphismProperty.externalProducts (Prod.snd _ _) (Prod.fst _ _) discreteCorepr
    GammaObject.localizingMaps

/-- Weak equivalences of `Cat⊗,uple_{∞,d}`: the localisation at `upleLocalizingSet`
(cofibrations: the monomorphisms; these determine the fibrations).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.8, p. 12.
Catalogue: qt-def-non-smooth-d-categories-uple-and-globular-model-structures. -/
def upleWeakEquivalences : MorphismProperty (GammaMultisimplicialPresheaf ι) :=
  SimplicialPresheaf.localWeakEquivalences (upleLocalizingSet ι)

/-- Weak equivalences of `Cat⊗_{∞,d}`: the localisation at `S_Δ ∪ S_Γ ∪ S_glob`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.8, p. 12.
Catalogue: qt-def-non-smooth-d-categories-uple-and-globular-model-structures. -/
def globularWeakEquivalences : MorphismProperty (GammaMultisimplicialPresheaf (Fin d)) :=
  SimplicialPresheaf.localWeakEquivalences
    (upleLocalizingSet (Fin d) ⊔ Multisimplex.globularGenerators FinPointed d)

end GammaMultisimplicialPresheaf

namespace SimplicialCategory

variable (C : Type) [SmallCategory C] [SimplicialCategory C]

/-- The simplicial operator `α^* : C_n → C_m` on level categories, `f ↦ f · α`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Remark 2.3.5, p. 11.
Catalogue: qt-con-nerve-of-a-simplicial-category-levelwise. -/
def levelSimplicialMap {x y : SimplexCategory} (α : x ⟶ y) : Level C y.len ⥤ Level C x.len where
  obj a := a
  map {a b} f := (sHom (C := C) a b).map α.op f
  map_id a :=
    (ConcreteCategory.congr_hom ((eId SSet (C := C) a).naturality α.op) PUnit.unit).symm
  map_comp {a b c} f g :=
    (ConcreteCategory.congr_hom ((sHomComp (C := C) a b c).naturality α.op) ⟨f, g⟩).symm

/-- A simplicial category as a simplicial object `[n] ↦ C_n` in categories.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Remark 2.3.5, p. 11.
Catalogue: qt-con-nerve-of-a-simplicial-category-levelwise. -/
def levelCat : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} where
  obj x := Cat.of (Level C x.unop.len)
  map α := (levelSimplicialMap C α.unop).toCatHom
  map_id x := Cat.ext (Functor.hext (fun _ => rfl) fun a b f =>
    heq_of_eq (ConcreteCategory.congr_hom ((sHom (C := C) a b).map_id x) f))
  map_comp α β := Cat.ext (Functor.hext (fun _ => rfl) fun a b f =>
    heq_of_eq (ConcreteCategory.congr_hom ((sHom (C := C) a b).map_comp α β) f))

/-- The levelwise nerve `N C ∈ PSh_Δ(Δ^{×2})`, `(N C)_{(p, n)} = N(C_n)_p`, levelwise discrete:
the first direction is the nerve direction, the second the simplicial one.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Remark 2.3.5, p. 11.
Catalogue: qt-con-nerve-of-a-simplicial-category-levelwise. -/
def levelwiseNerve : (Multisimplex 2)ᵒᵖ ⥤ SSet.{0} :=
  (Pi.eval (fun _ => SimplexCategory) 1).op.prod' (Pi.eval (fun _ => SimplexCategory) 0).op ⋙
    Functor.uncurry.obj
      (levelCat C ⋙ nerveFunctor : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Type) ⋙
    Functor.const SimplexCategoryᵒᵖ

variable {C} {D : Type} [SmallCategory D] [SimplicialCategory D]

/-- The functor `F_n : C_n ⥤ D_n` of a simplicial functor `F`, `f ↦ F(f)` on `n`-simplices.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Remark 2.3.5, p. 11.
Catalogue: qt-con-nerve-of-a-simplicial-category-levelwise. -/
def levelFunctor (F : EnrichedFunctor SSet.{0} C D) (n : ℕ) : Level C n ⥤ Level D n where
  obj a := F.obj a
  map {a b} f := (F.map a b).app (op ⦋n⦌) f
  map_id a := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id a) (op ⦋n⦌)) PUnit.unit
  map_comp {a b c} f g :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp a b c) (op ⦋n⦌)) ⟨f, g⟩

/-- A simplicial functor as a map `C_• ⟶ D_•` of simplicial objects in categories.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Remark 2.3.5, p. 11.
Catalogue: qt-con-nerve-of-a-simplicial-category-levelwise. -/
def levelCatMap (F : EnrichedFunctor SSet.{0} C D) : levelCat C ⟶ levelCat D where
  app x := (levelFunctor F x.unop.len).toCatHom
  naturality _ _ α := Cat.ext (Functor.hext (fun _ => rfl) fun a b f =>
    heq_of_eq (ConcreteCategory.congr_hom ((F.map a b).naturality α) f))

/-- The action `N F : N C ⟶ N D` of the levelwise nerve on a simplicial functor `F`: the nerve
of `F_n : C_n ⥤ D_n` in the simplicial direction `n`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Remark 2.3.5, p. 11.
Catalogue: qt-con-nerve-of-a-simplicial-category-levelwise. -/
def levelwiseNerveMap (F : EnrichedFunctor SSet.{0} C D) : levelwiseNerve C ⟶ levelwiseNerve D :=
  Functor.whiskerLeft _ (Functor.whiskerRight
    (Functor.uncurry.map (Functor.whiskerRight (levelCatMap F) nerveFunctor))
    (Functor.const SimplexCategoryᵒᵖ))

end SimplicialCategory

end CategoryTheory
