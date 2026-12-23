import Canon.CategoryTheory.Enriched.FunctorCategory
import Canon.CategoryTheory.Enriched.Tensoring
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe w u u₁

open CategoryTheory MonoidalCategory Limits
open scoped MonoidalClosed

namespace CategoryTheory

/-- The underlying set `u A = V(𝟙, A)` of an object of a monoidal category: the functor
corepresented by the unit.
See more: Schwede, Global homotopy theory, p. 796, unnumbered, prose.
Catalogue: ht-not-underlying-set-functor. -/
def MonoidalCategory.underlyingSet (V : Type u) [Category.{w} V] [MonoidalCategory V] :
    V ⥤ Type w :=
  coyoneda.obj (Opposite.op (𝟙_ V))

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  (D : Type u₁) [EnrichedCategory V D]

/-- Schwede's functor category `D*`: objects the `V`-functors `D → V` (`V` enriched in itself by
its internal hom); morphisms the `V`-natural transformations (`EnrichedCopresheaf.Hom`).
See more: Schwede, Global homotopy theory, §Appendix C, introduction, unnumbered, prose.
Catalogue: ht-def-enriched-functor-category. -/
def EnrichedCopresheaf := EnrichedFunctor V D V

/-- A dimension function on `D`: `dim : ob D → ℕ` with `D(d, e)` initial when `dim e < dim d` and
objects of equal dimension isomorphic, with a chosen object `rep m` of each dimension `m`.
See more: Schwede, Global homotopy theory, Construction C.13.
Catalogue: ht-con-skeletal-filtration-skeleton-filtration-of-a-diagram-functor. -/
structure DimensionFunction where
  /-- The dimension of an object. -/
  dim : D → ℕ
  /-- Maps lowering the dimension are trivial: `D(d, e)` is initial. -/
  isInitial_hom (d e : D) : dim e < dim d → Nonempty (IsInitial (d ⟶[V] e))
  /-- Objects of equal dimension are isomorphic in the underlying category. -/
  iso_of_dim_eq (d e : D) :
    dim d = dim e → Nonempty (ForgetEnrichment.of V d ≅ ForgetEnrichment.of V e)
  /-- The chosen representative object of dimension `m`. -/
  rep : ℕ → D
  dim_rep (m : ℕ) : dim (rep m) = m

variable {D} in
/-- The objects of the full `V`-subcategory of `D` on the objects satisfying `P` (`D_{≤m}`, `D(m)`):
a dedicated type, so that the enrichment below is not an instance on every subtype of `D`.
See more: Schwede, Global homotopy theory, Construction C.13.
Catalogue: ht-con-skeletal-filtration-skeleton-filtration-of-a-diagram-functor. -/
@[ext]
structure EnrichedCategory.FullSubcategory (P : D → Prop) where
  /-- The underlying object of `D`. -/
  obj : D
  /-- The object satisfies `P`. -/
  property : P obj

variable {D} in
/-- The full `V`-subcategory of `D` on the objects satisfying `P`: hom-objects, identities and
composition those of `D`.
See more: Schwede, Global homotopy theory, Construction C.13.
Catalogue: ht-con-skeletal-filtration-skeleton-filtration-of-a-diagram-functor. -/
instance EnrichedCategory.FullSubcategory.enrichedCategory (P : D → Prop) :
    EnrichedCategory V (EnrichedCategory.FullSubcategory P) where
  Hom x y := (x.obj ⟶[V] y.obj)
  id x := eId V x.obj
  comp x y z := eComp V x.obj y.obj z.obj
  id_comp x y := e_id_comp V x.obj y.obj
  comp_id x y := e_comp_id V x.obj y.obj
  assoc x y z t := e_assoc V x.obj y.obj z.obj t.obj

namespace EnrichedCopresheaf

variable {V D}

/-- A morphism `f : X ⟶ Y` of `D*`: `V`-morphisms `f(d) : X(d) ⟶ Y(d)` with `f(d) ⊗ D(d, e)`
followed by the action of `Y` equal to the action of `X` followed by `f(e)`.
See more: Schwede, Global homotopy theory, §Appendix C, introduction, unnumbered, prose.
Catalogue: ht-def-enriched-functor-category. -/
@[ext]
structure Hom (X Y : EnrichedCopresheaf V D) where
  /-- The component at `d`. -/
  app (d : D) : X.obj d ⟶ Y.obj d
  naturality (d e : D) : app d ▷ (d ⟶[V] e) ≫ MonoidalClosed.uncurry (Y.map d e) =
    MonoidalClosed.uncurry (X.map d e) ≫ app e

/-- `D*` as a category: composition and identities componentwise.
See more: Schwede, Global homotopy theory, §Appendix C, introduction, unnumbered, prose.
Catalogue: ht-def-enriched-functor-category. -/
instance : Category (EnrichedCopresheaf V D) where
  Hom := Hom
  id X := Hom.mk (fun _ => 𝟙 _) (fun _ _ => by
    simp only [id_whiskerRight, Category.id_comp, Category.comp_id])
  comp f g := Hom.mk (fun d => f.app d ≫ g.app d) (fun d e => by
    rw [comp_whiskerRight, Category.assoc, g.naturality, reassoc_of% f.naturality])
  id_comp f := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- Components of the identity. -/
@[simp] lemma id_app (X : EnrichedCopresheaf V D) (d : D) : (𝟙 X : X ⟶ X).app d = 𝟙 _ := rfl

/-- Components of a composite. -/
@[simp] lemma comp_app {X Y Z : EnrichedCopresheaf V D} (f : X ⟶ Y) (g : Y ⟶ Z) (d : D) :
    (f ≫ g).app d = f.app d ≫ g.app d := rfl

/-- An isomorphism of `D*` from componentwise isomorphisms whose forward components are
`V`-natural (the inverse components are then `V`-natural too).
See more: Schwede, Global homotopy theory, §Appendix C, introduction, unnumbered, prose.
Catalogue: ht-def-enriched-functor-category. -/
@[simps]
def isoMk {X Y : EnrichedCopresheaf V D} (e : ∀ d, X.obj d ≅ Y.obj d)
    (h : ∀ d d' : D, (e d).hom ▷ (d ⟶[V] d') ≫ MonoidalClosed.uncurry (Y.map d d') =
      MonoidalClosed.uncurry (X.map d d') ≫ (e d').hom) : X ≅ Y where
  hom := Hom.mk (fun d => (e d).hom) h
  inv := Hom.mk (fun d => (e d).inv) (fun d d' => by
    rw [← cancel_mono (e d').hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← h, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp])
  hom_inv_id := Hom.ext (funext fun d => (e d).hom_inv_id)
  inv_hom_id := Hom.ext (funext fun d => (e d).inv_hom_id)

/-- The representable `V`-functor `D(c, -)`: values `D(c, e)`, acting by the composition
`D(c, e) ⊗ D(e, e') → D(c, e')` of `D` (needs only `V` closed).
See more: Schwede, Global homotopy theory, Construction C.9 (the unit `0* = D(0, -)`).
Catalogue: ht-con-coherence-isomorphisms-for-the-box-product-unit-associativit. -/
noncomputable def representable (c : D) : EnrichedCopresheaf V D where
  obj e := (c ⟶[V] e)
  map e e' := MonoidalClosed.curry (eComp V c e e')
  map_id e := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry,
      ← cancel_epi (ρ_ _).inv, e_comp_id, Iso.inv_hom_id]
  map_comp e e' e'' := by
    have key : ∀ {x y z P Q : V} (a : P ⟶ (ihom x).obj y) (b : Q ⟶ (ihom y).obj z),
        MonoidalClosed.uncurry ((a ⊗ₘ b) ≫ MonoidalClosed.comp x y z) =
          (α_ x P Q).inv ≫ MonoidalClosed.uncurry a ▷ Q ≫ MonoidalClosed.uncurry b := by
      intro x y z P Q a b
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq,
        MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose_eq,
        MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, tensorHom_def]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_inv_naturality_middle_assoc]
      rfl
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    change _ = MonoidalClosed.uncurry ((_ ⊗ₘ _) ≫ MonoidalClosed.comp _ _ _)
    rw [key, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, e_assoc]

/-- Restriction `Y ↦ Y|_P` to the full `V`-subcategory on `P`.
See more: Schwede, Global homotopy theory, Construction C.13.
Catalogue: ht-con-skeletal-filtration-skeleton-filtration-of-a-diagram-functor. -/
def restrict (P : D → Prop) :
    EnrichedCopresheaf V D ⥤ EnrichedCopresheaf V (EnrichedCategory.FullSubcategory P) where
  obj X := (⟨fun x => X.obj x.obj, fun x y => X.map x.obj y.obj,
    fun x => X.map_id x.obj, fun x y z => X.map_comp x.obj y.obj z.obj⟩ :
      EnrichedFunctor V (EnrichedCategory.FullSubcategory P) V)
  map f := Hom.mk (fun x => f.app x.obj) (fun x y => f.naturality x.obj y.obj)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction `Z ↦ Z|_P` from the full `V`-subcategory on `Q` to the one on `P ⊆ Q`
(`D*_{≤m} → D*_{≤m-1}`).
See more: Schwede, Global homotopy theory, Construction C.13.
Catalogue: ht-con-skeletal-filtration-skeleton-filtration-of-a-diagram-functor. -/
def restrictOfLE {P Q : D → Prop} (h : ∀ d, P d → Q d) :
    EnrichedCopresheaf V (EnrichedCategory.FullSubcategory Q) ⥤
      EnrichedCopresheaf V (EnrichedCategory.FullSubcategory P) where
  obj X := (⟨fun x => X.obj ⟨x.obj, h _ x.property⟩,
    fun x y => X.map ⟨x.obj, h _ x.property⟩ ⟨y.obj, h _ y.property⟩,
    fun x => X.map_id ⟨x.obj, h _ x.property⟩,
    fun x y z =>
      X.map_comp ⟨x.obj, h _ x.property⟩ ⟨y.obj, h _ y.property⟩ ⟨z.obj, h _ z.property⟩⟩ :
      EnrichedFunctor V (EnrichedCategory.FullSubcategory P) V)
  map f := Hom.mk (fun x => f.app ⟨x.obj, h _ x.property⟩)
    (fun x y => f.naturality ⟨x.obj, h _ x.property⟩ ⟨y.obj, h _ y.property⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

variable [∀ P : D → Prop, (restrict (V := V) P).IsRightAdjoint]
  [∀ P : D → Prop, IsIso (Adjunction.ofIsRightAdjoint (restrict (V := V) P)).unit]

/-- The free functor `G_d : D(d)V → D*`, `A ↦ D(d, -) ⊗_{D(d)} A`: the left adjoint of
evaluation (restriction) at `d`.
See more: Schwede, Global homotopy theory, p. 804, prose (unnumbered, before Proposition C.17).
Catalogue: ht-con-the-free-functor-g-m-left-adjoint-to-evaluation-at-m. -/
noncomputable def free (d : D) :
    EnrichedCopresheaf V (EnrichedCategory.FullSubcategory (· = d)) ⥤ EnrichedCopresheaf V D :=
  (restrict (· = d)).leftAdjoint

end EnrichedCopresheaf

namespace DimensionFunction

open EnrichedCopresheaf

variable {V D} (δ : DimensionFunction V D) [∀ P : D → Prop, (restrict (V := V) P).IsRightAdjoint]
  [∀ P : D → Prop, IsIso (Adjunction.ofIsRightAdjoint (restrict (V := V) P)).unit]

/-- The objects of dimension at most `m`, spanning `D_{≤m}` (empty for `m < 0`).
See more: Schwede, Global homotopy theory, Construction C.13.
Catalogue: ht-con-skeletal-filtration-skeleton-filtration-of-a-diagram-functor. -/
abbrev atMost (m : ℤ) : D → Prop := fun d => (δ.dim d : ℤ) ≤ m

/-- The `m`-skeleton `sk_m Y = l_m (Y_{≤m})`, `l_m` the left adjoint of restriction to `D_{≤m}`.
See more: Schwede, Global homotopy theory, Definition C.15.
Catalogue: ht-def-m-skeleton-skeletal-filtration-piece-of-a-diagram. -/
noncomputable def skeleton (m : ℤ) : EnrichedCopresheaf V D ⥤ EnrichedCopresheaf V D :=
  restrict (δ.atMost m) ⋙ (restrict (δ.atMost m)).leftAdjoint

/-- The morphism `i_m : sk_m Y → Y`, the counit of `(l_m, (-)_{≤m})`.
See more: Schwede, Global homotopy theory, Definition C.15.
Catalogue: ht-def-m-skeleton-skeletal-filtration-piece-of-a-diagram. -/
noncomputable def skeletonι (m : ℤ) : δ.skeleton m ⟶ 𝟭 _ :=
  (Adjunction.ofIsRightAdjoint (restrict (δ.atMost m))).counit

/-- The morphism `j_m : sk_{m-1} Y → sk_m Y`: the adjoint transpose, for `(l_{m-1}, (-)_{≤m-1})`,
of the unit `Y_{≤m} → (sk_m Y)_{≤m}` of `(l_m, (-)_{≤m})` restricted to `D_{≤m-1}`.
See more: Schwede, Global homotopy theory, Definition C.15.
Catalogue: ht-def-m-skeleton-skeletal-filtration-piece-of-a-diagram. -/
noncomputable def skeletonStep (m : ℤ) : δ.skeleton (m - 1) ⟶ δ.skeleton m :=
  Functor.whiskerRight (Functor.whiskerLeft (restrict (V := V) (δ.atMost m))
      (Functor.whiskerRight (Adjunction.ofIsRightAdjoint (restrict (V := V) (δ.atMost m))).unit
        (restrictOfLE (V := V) (P := δ.atMost (m - 1)) fun _ (h : (_ : ℤ) ≤ _) => by omega)))
      (restrict (V := V) (δ.atMost (m - 1))).leftAdjoint ≫
    Functor.whiskerLeft (δ.skeleton m)
      (Adjunction.ofIsRightAdjoint (restrict (δ.atMost (m - 1)))).counit

/-- The latching object `L_d Y = (sk_{dim d - 1} Y)(d)`, a `D(d)`-object.
See more: Schwede, Global homotopy theory, Definition C.15.
Catalogue: ht-def-latching-object-5. -/
noncomputable def latchingObject (d : D) :
    EnrichedCopresheaf V D ⥤ EnrichedCopresheaf V (EnrichedCategory.FullSubcategory (· = d)) :=
  δ.skeleton ((δ.dim d : ℤ) - 1) ⋙ restrict (· = d)

/-- The latching morphism `ν_d : L_d Y → Y(d)`, the value at `d` of `i_{dim d - 1}`.
See more: Schwede, Global homotopy theory, Definition C.15.
Catalogue: ht-def-latching-map. -/
noncomputable def latchingMap (d : D) : δ.latchingObject d ⟶ restrict (· = d) :=
  Functor.whiskerRight (δ.skeletonι _) (restrict (· = d))

variable [HasPushouts (EnrichedCopresheaf V D)]

/-- The relative skeleton `sk_m[f] = A ∪_{sk_m A} sk_m B` of `f : A ⟶ B`.
See more: Schwede, Global homotopy theory, p. 805, prose around equation (C.19).
Catalogue: ht-con-relative-skeleton-of-a-morphism-of-enriched-functors. -/
noncomputable def relativeSkeleton (m : ℤ) {A B : EnrichedCopresheaf V D} (f : A ⟶ B) :
    EnrichedCopresheaf V D :=
  pushout ((δ.skeletonι m).app A) ((δ.skeleton m).map f)

/-- The morphism `i_m : sk_m[f] → B` restricting to `f` and to `i_m : sk_m B → B`.
See more: Schwede, Global homotopy theory, p. 805, prose around equation (C.19).
Catalogue: ht-con-relative-skeleton-of-a-morphism-of-enriched-functors. -/
noncomputable def relativeSkeletonι (m : ℤ) {A B : EnrichedCopresheaf V D} (f : A ⟶ B) :
    δ.relativeSkeleton m f ⟶ B :=
  pushout.desc f ((δ.skeletonι _).app B) ((δ.skeletonι _).naturality f).symm

/-- The morphism `j_m[f] : sk_{m-1}[f] → sk_m[f]`, induced on pushouts by `𝟙_A`, `j_m(A)` and
`j_m(B)`.
See more: Schwede, Global homotopy theory, p. 805, prose around equation (C.19).
Catalogue: ht-con-relative-skeleton-of-a-morphism-of-enriched-functors. -/
noncomputable def relativeSkeletonStep (m : ℤ) {A B : EnrichedCopresheaf V D} (f : A ⟶ B) :
    δ.relativeSkeleton (m - 1) f ⟶ δ.relativeSkeleton m f :=
  pushout.map _ _ _ _ (𝟙 A) ((δ.skeletonStep m).app B) ((δ.skeletonStep m).app A)
    (by
      have h : ∀ d, δ.atMost (m - 1) d → δ.atMost m d := fun _ (h : (_ : ℤ) ≤ _) => by omega
      let adj := fun k => Adjunction.ofIsRightAdjoint (restrict (V := V) (δ.atMost k))
      change _ ≫ 𝟙 _ = ((restrict (δ.atMost (m - 1))).leftAdjoint.map ((restrictOfLE h).map
        ((adj m).unit.app ((restrict (δ.atMost m)).obj A))) ≫
          (adj (m - 1)).counit.app ((δ.skeleton m).obj A)) ≫ (adj m).counit.app A
      have e : (restrictOfLE h).map ((adj m).unit.app ((restrict (δ.atMost m)).obj A)) ≫
          (restrict (δ.atMost (m - 1))).map ((adj m).counit.app A) = 𝟙 _ := by
        change (restrictOfLE h).map _ ≫ (restrictOfLE h).map ((restrict (δ.atMost m)).map _) = _
        rw [← Functor.map_comp, (adj m).right_triangle_components]
        rfl
      symm
      erw [Category.assoc, ← (adj (m - 1)).counit_naturality ((adj m).counit.app A),
        ← Functor.map_comp_assoc, e, Functor.map_id, Category.id_comp, Category.comp_id]
      rfl)
    ((δ.skeletonStep m).naturality f)

variable [∀ d : D, HasPushouts (EnrichedCopresheaf V (EnrichedCategory.FullSubcategory (· = d)))]

/-- The relative latching morphism `ν_d f : X(d) ∪_{L_d X} L_d Y → Y(d)`.
See more: Schwede, Global homotopy theory, p. 807, prose (before Definition C.22).
Catalogue: ht-def-level-model-structure. -/
noncomputable def relativeLatchingMap (d : D) {X Y : EnrichedCopresheaf V D} (f : X ⟶ Y) :
    pushout ((δ.latchingMap d).app X) ((δ.latchingObject d).map f) ⟶ (restrict (· = d)).obj Y :=
  pushout.desc ((restrict _).map f) ((δ.latchingMap d).app Y) ((δ.latchingMap d).naturality f).symm

open HomotopicalAlgebra

variable (C : ∀ m : ℕ,
  ModelCategory (EnrichedCopresheaf V (EnrichedCategory.FullSubcategory (· = δ.rep m))))

/-- Level equivalences: `f(m)` is a weak equivalence of `C(m)` for every `m ≥ 0`.
See more: Schwede, Global homotopy theory, p. 807, prose (before Definition C.22).
Catalogue: ht-def-level-model-structure. -/
def levelEquivalences : MorphismProperty (EnrichedCopresheaf V D) := fun _ _ f =>
  ∀ m, @weakEquivalences _ _ (C m).categoryWithWeakEquivalences _ _ ((restrict _).map f)

/-- Level fibrations: `f(m)` is a fibration of `C(m)` for every `m ≥ 0`.
See more: Schwede, Global homotopy theory, p. 807, prose (before Definition C.22).
Catalogue: ht-def-level-model-structure. -/
def levelFibrations : MorphismProperty (EnrichedCopresheaf V D) := fun _ _ f =>
  ∀ m, @fibrations _ _ (C m).categoryWithFibrations _ _ ((restrict _).map f)

/-- Cofibrations: every relative latching morphism `ν_m f` is a cofibration of `C(m)`.
See more: Schwede, Global homotopy theory, p. 807, prose (before Definition C.22).
Catalogue: ht-def-level-model-structure. -/
def levelCofibrations : MorphismProperty (EnrichedCopresheaf V D) := fun _ _ f =>
  ∀ m, @cofibrations _ _ (C m).categoryWithCofibrations _ _ (δ.relativeLatchingMap (δ.rep m) f)

/-- The consistency condition: every cobase change in `D(m+n)V` of
`D(m, m+n) ⊗_{D(m)} i = (G_m i)(m+n)`, `i` an acyclic cofibration of `C(m)`, is a weak
equivalence of `C(m+n)`.
See more: Schwede, Global homotopy theory, Definition C.22.
Catalogue: ht-def-consistency-condition-for-a-family-of-model-structures-c-m. -/
def IsConsistent : Prop :=
  ∀ (m n : ℕ) {A B : EnrichedCopresheaf V (EnrichedCategory.FullSubcategory (· = δ.rep m))}
    (i : A ⟶ B),
    @trivialCofibrations _ _ (C m).categoryWithCofibrations (C m).categoryWithWeakEquivalences
      _ _ i →
    ∀ {P Q : EnrichedCopresheaf V (EnrichedCategory.FullSubcategory (· = δ.rep (m + n)))}
      (t : (restrict _).obj ((free (δ.rep m)).obj A) ⟶ P) (j : P ⟶ Q) (b : _ ⟶ Q),
      IsPushout t ((restrict _).map ((free (δ.rep m)).map i)) j b →
      @weakEquivalences _ _ (C (m + n)).categoryWithWeakEquivalences _ _ j

end DimensionFunction

namespace EnrichedCopresheaf

variable {V D} [SymmetricCategory V]

/-- The tensoring `Y ⊗ A` of `Y ∈ D*` by `A ∈ V`: a `V`-functor with `(Y ⊗ A)(d) ≅ Y(d) ⊗ A`,
acting through the action of `Y` (and the symmetry of `V`).
See more: Schwede, Global homotopy theory, Construction C.1 (tensoring over V, end of construction).
Catalogue: ht-con-tensoring-copower-of-an-enriched-category-over-its-base. -/
structure Tensoring (Y : EnrichedCopresheaf V D) (A : V) where
  /-- The functor `Y ⊗ A`. -/
  obj : EnrichedCopresheaf V D
  /-- `(Y ⊗ A)(d) ≅ Y(d) ⊗ A`. -/
  iso (d : D) : obj.obj d ≅ Y.obj d ⊗ A
  action (d e : D) : MonoidalClosed.uncurry (obj.map d e) ≫ (iso e).hom =
    (iso d).hom ▷ (d ⟶[V] e) ≫ (α_ _ _ _).hom ≫ Y.obj d ◁ (β_ A (d ⟶[V] e)).hom ≫
      (α_ _ _ _).inv ≫ MonoidalClosed.uncurry (Y.map d e) ▷ A

/-- The tensoring `Y ⊗ A`: the composite `V`-functor `D → V → V` of `Y` and `- ⊗ A`, with values
`Y(d) ⊗ A` and action `α ≫ Y(d) ◁ β ≫ α⁻¹ ≫ (action of Y) ▷ A`.
See more: Schwede, Global homotopy theory, Construction C.1 (tensoring over V, end of construction).
Catalogue: ht-con-tensoring-copower-of-an-enriched-category-over-its-base. -/
noncomputable def tensoring (Y : EnrichedCopresheaf V D) (A : V) : Tensoring Y A where
  obj :=
    { obj := fun d => Y.obj d ⊗ A
      map := fun d e => MonoidalClosed.curry ((α_ _ _ _).hom ≫ Y.obj d ◁ (β_ A (d ⟶[V] e)).hom ≫
        (α_ _ _ _).inv ≫ MonoidalClosed.uncurry (Y.map d e) ▷ A)
      map_id := fun d => by
        have hY : Y.obj d ◁ eId V d ≫ MonoidalClosed.uncurry (Y.map d d) = (ρ_ _).hom := by
          rw [← MonoidalClosed.uncurry_natural_left, Y.map_id,
            MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.id_eq,
            MonoidalClosed.uncurry_curry]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
        change _ = MonoidalClosed.uncurry (MonoidalClosed.curry _)
        rw [MonoidalClosed.uncurry_curry, associator_naturality_right_assoc,
          ← whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right,
          whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
          hY, braiding_tensorUnit_right]
        monoidal
      map_comp := fun d e f => by
        have key : ∀ {x y z P Q : V} (a : P ⟶ (ihom x).obj y) (b : Q ⟶ (ihom y).obj z),
            MonoidalClosed.uncurry ((a ⊗ₘ b) ≫ MonoidalClosed.comp x y z) =
              (α_ x P Q).inv ≫ MonoidalClosed.uncurry a ▷ Q ≫ MonoidalClosed.uncurry b := by
          intro x y z P Q a b
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq,
            MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose_eq,
            MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, tensorHom_def]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
          rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
            associator_inv_naturality_middle_assoc]
          rfl
        have hY : Y.obj d ◁ eComp V d e f ≫ MonoidalClosed.uncurry (Y.map d f) =
            (α_ _ _ _).inv ≫ MonoidalClosed.uncurry (Y.map d e) ▷ _ ≫
              MonoidalClosed.uncurry (Y.map e f) := by
          rw [← MonoidalClosed.uncurry_natural_left, Y.map_comp]
          exact key _ _
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
        change _ = MonoidalClosed.uncurry ((_ ⊗ₘ _) ≫ MonoidalClosed.comp _ _ _)
        rw [key, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
          associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
          BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc,
          associator_inv_naturality_middle_assoc, ← comp_whiskerRight, hY,
          BraidedCategory.braiding_tensor_right_hom]
        simp only [comp_whiskerRight, Category.assoc]
        rw [associator_naturality_left_assoc (MonoidalClosed.uncurry (Y.map d e)),
          ← whisker_exchange_assoc (MonoidalClosed.uncurry (Y.map d e)) (β_ A (e ⟶[V] f)).hom]
        monoidal }
  iso _ := Iso.refl _
  action _ _ := by
    simp only [Iso.refl_hom, Category.comp_id, id_whiskerRight, Category.id_comp]
    exact MonoidalClosed.uncurry_curry _

/-- The uncurried action of `Y ⊗ A`. -/
lemma uncurry_tensoring_map (Y : EnrichedCopresheaf V D) (A : V) (d e : D) :
    MonoidalClosed.uncurry ((tensoring Y A).obj.map d e) =
      (α_ _ _ _).hom ≫ Y.obj d ◁ (β_ A (d ⟶[V] e)).hom ≫
        (α_ _ _ _).inv ≫ MonoidalClosed.uncurry (Y.map d e) ▷ A :=
  MonoidalClosed.uncurry_curry _

/-- The tensoring on morphisms of `D*`: `f ⊗ A : Y ⊗ A → Y' ⊗ A`, with components `f(d) ▷ A`.
See more: Schwede, Global homotopy theory, Construction C.1 (tensoring over V, end of construction).
Catalogue: ht-con-tensoring-copower-of-an-enriched-category-over-its-base. -/
noncomputable def tensoringWhiskerRight {Y Y' : EnrichedCopresheaf V D} (f : Y ⟶ Y') (A : V) :
    (tensoring Y A).obj ⟶ (tensoring Y' A).obj :=
  Hom.mk (fun d => f.app d ▷ A) (fun d e => by
    have key : ∀ {P P' Q Q' E : V} (φ : P ⟶ P') (g : P ⊗ E ⟶ Q) (g' : P' ⊗ E ⟶ Q')
        (ψ : Q ⟶ Q'), φ ▷ E ≫ g' = g ≫ ψ →
        (φ ▷ A) ▷ E ≫ (α_ _ _ _).hom ≫ P' ◁ (β_ A E).hom ≫ (α_ _ _ _).inv ≫ g' ▷ A =
          ((α_ _ _ _).hom ≫ P ◁ (β_ A E).hom ≫ (α_ _ _ _).inv ≫ g ▷ A) ≫ ψ ▷ A := by
      intro P P' Q Q' E φ g g' ψ h
      rw [Category.assoc, Category.assoc, Category.assoc, ← comp_whiskerRight, ← h,
        comp_whiskerRight, associator_naturality_left_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc]
    rw [uncurry_tensoring_map, uncurry_tensoring_map]
    exact key _ _ _ _ (f.naturality d e))

/-- The tensoring on morphisms of `V`: `Y ⊗ a : Y ⊗ A → Y ⊗ A'`, with components `Y(d) ◁ a`.
See more: Schwede, Global homotopy theory, Construction C.1 (tensoring over V, end of construction).
Catalogue: ht-con-tensoring-copower-of-an-enriched-category-over-its-base. -/
noncomputable def tensoringWhiskerLeft (Y : EnrichedCopresheaf V D) {A A' : V} (a : A ⟶ A') :
    (tensoring Y A).obj ⟶ (tensoring Y A').obj :=
  Hom.mk (fun d => Y.obj d ◁ a) (fun d e => by
    have key : ∀ {P Q E : V} (g : P ⊗ E ⟶ Q),
        (P ◁ a) ▷ E ≫ (α_ _ _ _).hom ≫ P ◁ (β_ A' E).hom ≫ (α_ _ _ _).inv ≫ g ▷ A' =
          ((α_ _ _ _).hom ≫ P ◁ (β_ A E).hom ≫ (α_ _ _ _).inv ≫ g ▷ A) ≫ Q ◁ a := by
      intro P Q E g
      rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
        BraidedCategory.braiding_naturality_left, whiskerLeft_comp_assoc, Category.assoc,
        Category.assoc, Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc]
    rw [uncurry_tensoring_map, uncurry_tensoring_map]
    exact key _)

/-- The associativity isomorphism `Y ⊗ (A ⊗ B) ≅ (Y ⊗ A) ⊗ B` of the action of `V` on `D*`, with
components the associators `α⁻¹ : Y(d) ⊗ (A ⊗ B) → (Y(d) ⊗ A) ⊗ B`.
See more: Schwede, Global homotopy theory, Construction C.1 (tensoring over V, end of construction).
Catalogue: ht-con-tensoring-copower-of-an-enriched-category-over-its-base. -/
noncomputable def tensoringAssocIso (Y : EnrichedCopresheaf V D) (A B : V) :
    (tensoring Y (A ⊗ B)).obj ≅ (tensoring (tensoring Y A).obj B).obj :=
  isoMk (fun d => (α_ (Y.obj d) A B).symm) (fun d e => by
    have key : ∀ {P Q E : V} (g : P ⊗ E ⟶ Q),
        (α_ P A B).inv ▷ E ≫ (α_ _ _ _).hom ≫ (P ⊗ A) ◁ (β_ B E).hom ≫ (α_ _ _ _).inv ≫
          ((α_ _ _ _).hom ≫ P ◁ (β_ A E).hom ≫ (α_ _ _ _).inv ≫ g ▷ A) ▷ B =
        ((α_ _ _ _).hom ≫ P ◁ (β_ (A ⊗ B) E).hom ≫ (α_ _ _ _).inv ≫ g ▷ (A ⊗ B)) ≫
          (α_ Q A B).inv := by
      intro P Q E g
      rw [BraidedCategory.braiding_tensor_left_hom]
      monoidal
    rw [uncurry_tensoring_map, uncurry_tensoring_map, uncurry_tensoring_map]
    exact key _)

/-- The unit isomorphism `Y ⊗ 𝟙 ≅ Y` of the action of `V` on `D*`, with components the right
unitors `ρ : Y(d) ⊗ 𝟙 → Y(d)`.
See more: Schwede, Global homotopy theory, Construction C.1 (tensoring over V, end of construction).
Catalogue: ht-con-tensoring-copower-of-an-enriched-category-over-its-base. -/
noncomputable def tensoringUnitIso (Y : EnrichedCopresheaf V D) : (tensoring Y (𝟙_ V)).obj ≅ Y :=
  isoMk (fun d => ρ_ (Y.obj d)) (fun d e => by
    have key : ∀ {P Q E : V} (g : P ⊗ E ⟶ Q),
        (ρ_ P).hom ▷ E ≫ g =
          ((α_ _ _ _).hom ≫ P ◁ (β_ (𝟙_ V) E).hom ≫ (α_ _ _ _).inv ≫ g ▷ 𝟙_ V) ≫ (ρ_ Q).hom := by
      intro P Q E g
      rw [Category.assoc, Category.assoc, Category.assoc, rightUnitor_naturality,
        braiding_tensorUnit_left]
      monoidal
    rw [uncurry_tensoring_map]
    exact key _)

/-- The action of `(V, ⊗)` on `D*` by tensoring (Mathlib's `MonoidalRightAction`): `Y ⊙ᵣ A` is
`Y ⊗ A`, on morphisms `(f ⊙ᵣₘ a)(d) = f(d) ⊗ a`, with the natural associativity and unit
isomorphisms `tensoringAssocIso` (components `α⁻¹`) and `tensoringUnitIso` (components `ρ`).
The bifunctor is `MonoidalRightAction.curriedAction V (EnrichedCopresheaf V D)`.
See more: Schwede, Global homotopy theory, Construction C.1 (tensoring over V, end of construction).
Catalogue: ht-con-tensoring-copower-of-an-enriched-category-over-its-base. -/
noncomputable instance monoidalRightAction : MonoidalRightAction V (EnrichedCopresheaf V D) where
  actionObj Y A := (tensoring Y A).obj
  actionHomLeft f A := tensoringWhiskerRight f A
  actionHomRight Y _ _ a := tensoringWhiskerLeft Y a
  actionAssocIso Y A B := tensoringAssocIso Y A B
  actionUnitIso Y := tensoringUnitIso Y
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := Hom.ext (funext fun _ => MonoidalCategory.whiskerLeft_id _ _)
  id_actionHomLeft _ _ := Hom.ext (funext fun _ => MonoidalCategory.id_whiskerRight _ _)
  actionHom_comp f₁ f₂ g₁ g₂ := Hom.ext (funext fun d => by
    have key : ∀ {P P' P'' c c' c'' : V} (u : P ⟶ P') (u' : P' ⟶ P'') (v : c ⟶ c')
        (v' : c' ⟶ c''), (u ≫ u') ▷ c ≫ P'' ◁ (v ≫ v') = (u ▷ c ≫ P' ◁ v) ≫ u' ▷ c' ≫ P'' ◁ v' :=
      fun u u' v v' => by
        rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
          whisker_exchange_assoc]
    exact key (f₁.app d) (f₂.app d) g₁ g₂)
  actionAssocIso_hom_naturality _ _ _ := Hom.ext (funext fun _ => by
    change (_ ▷ _ ≫ _ ◁ (_ ⊗ₘ _)) ≫ (α_ _ _ _).inv =
      (α_ _ _ _).inv ≫ (_ ▷ _ ≫ _ ◁ _) ▷ _ ≫ _ ◁ _
    rw [tensorHom_def]
    monoidal)
  actionUnitIso_hom_naturality _ := Hom.ext (funext fun _ => (rightUnitor_naturality _).symm)
  actionHomRight_whiskerRight _ _ _ := Hom.ext (funext fun _ => by
    change _ ◁ (_ ▷ _) = (α_ _ _ _).inv ≫ (_ ◁ _) ▷ _ ≫ (α_ _ _ _).hom
    monoidal)
  whiskerRight_actionHomLeft _ _ _ _ _ := Hom.ext (funext fun _ => by
    change _ ◁ (_ ◁ _) = (α_ _ _ _).inv ≫ _ ◁ _ ≫ (α_ _ _ _).hom
    monoidal)
  actionHom_associator _ _ _ _ := Hom.ext (funext fun _ => by
    change _ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv =
      (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ _
    monoidal)
  actionHom_leftUnitor _ _ := Hom.ext (funext fun _ => by
    change _ ◁ (λ_ _).hom = (α_ _ _ _).inv ≫ (ρ_ _).hom ▷ _
    monoidal)
  actionHom_rightUnitor _ _ := Hom.ext (funext fun _ => by
    change _ ◁ (ρ_ _).hom = (α_ _ _ _).inv ≫ (ρ_ _).hom
    monoidal)

variable (plus : EnrichedFunctor V (EnrichedTensorProduct V D D) D)

/-- A bimorphism `b : (X, Y) → Z`: `V`-morphisms `X(d) ⊗ Y(e) → Z(d ⊕ e)`, `V`-natural in `(d, e)`.
See more: Schwede, Global homotopy theory, Definition C.3.
Catalogue: ht-def-bimorphism-2. -/
@[ext]
structure Bimorphism (X Y Z : EnrichedCopresheaf V D) where
  /-- The component `b(d, e)`. -/
  app (d e : D) : X.obj d ⊗ Y.obj e ⟶ Z.obj (plus.obj (d, e))
  naturality (d d' e e' : D) :
    tensorμ (X.obj d) (Y.obj e) (d ⟶[V] d') (e ⟶[V] e') ≫
        (MonoidalClosed.uncurry (X.map d d') ⊗ₘ MonoidalClosed.uncurry (Y.map e e')) ≫
          app d' e' =
      (app d e ⊗ₘ plus.map (d, e) (d', e')) ≫
        MonoidalClosed.uncurry (Z.map (plus.obj (d, e)) (plus.obj (d', e')))

variable {plus}

/-- The bimorphism `f ∘ b : (X, Y) → Z'`.
See more: Schwede, Global homotopy theory, Definition C.4.
Catalogue: ht-def-day-convolution-product. -/
def Bimorphism.postcomp {X Y Z Z' : EnrichedCopresheaf V D} (b : Bimorphism plus X Y Z)
    (f : Z ⟶ Z') : Bimorphism plus X Y Z' where
  app d e := b.app d e ≫ f.app _
  naturality d d' e e' := by
    rw [reassoc_of% (b.naturality d d' e e'), ← f.naturality, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- A bimorphism `i : (X, Y) → P` is universal when `f ↦ f ∘ i` is a bijection
`D*(P, Z) → Bimor((X, Y), Z)` for every `Z`.
See more: Schwede, Global homotopy theory, Definition C.4.
Catalogue: ht-def-day-convolution-product. -/
def Bimorphism.IsUniversal {X Y P : EnrichedCopresheaf V D} (i : Bimorphism plus X Y P) : Prop :=
  ∀ Z : EnrichedCopresheaf V D, Function.Bijective fun f : P ⟶ Z => i.postcomp f

variable (plus) in
/-- A box product (Day convolution) `X □ Y`: an object with a universal bimorphism.
See more: Schwede, Global homotopy theory, Definition C.4.
Catalogue: ht-def-day-convolution-product. -/
structure BoxProduct (X Y : EnrichedCopresheaf V D) where
  /-- The object `X □ Y`. -/
  obj : EnrichedCopresheaf V D
  /-- The universal bimorphism `i : (X, Y) → X □ Y`. -/
  bimorphism : Bimorphism plus X Y obj
  isUniversal : bimorphism.IsUniversal

/-- The bimorphism `b ∘ (f ⊗ g) : (X, Y) → Z` with components `b(d, e) ∘ (f(d) ⊗ g(e))`.
See more: Schwede, Global homotopy theory, Construction C.8.
Catalogue: ht-con-functoriality-of-the-box-product. -/
def Bimorphism.precomp {X X' Y Y' Z : EnrichedCopresheaf V D} (b : Bimorphism plus X' Y' Z)
    (f : X ⟶ X') (g : Y ⟶ Y') : Bimorphism plus X Y Z where
  app d e := (f.app d ⊗ₘ g.app e) ≫ b.app d e
  naturality d d' e e' := by
    rw [tensorHom_comp_tensorHom_assoc, ← f.naturality, ← g.naturality,
      ← tensorHom_comp_tensorHom_assoc, ← tensorHom_id, ← tensorHom_id, ← tensorμ_natural_assoc,
      b.naturality, tensorHom_comp_tensorHom_assoc, id_tensorHom_id, Category.id_comp]

/-- `f □ g : X □ Y → X' □ Y'`, the unique morphism with `(f □ g)(d ⊕ e) ∘ i = i' ∘ (f(d) ⊗ g(e))`.
See more: Schwede, Global homotopy theory, Construction C.8.
Catalogue: ht-con-functoriality-of-the-box-product. -/
noncomputable def BoxProduct.map {X X' Y Y' : EnrichedCopresheaf V D} (P : BoxProduct plus X Y)
    (P' : BoxProduct plus X' Y') (f : X ⟶ X') (g : Y ⟶ Y') : P.obj ⟶ P'.obj :=
  ((P.isUniversal P'.obj).2 (P'.bimorphism.precomp f g)).choose

/-- Coherence data for chosen box products `B`: a unit object `0` of `D` with unit constraints
`l(d) ∈ D(0 ⊕ d, d)`, `r(d) ∈ D(d ⊕ 0, d)` (invertible, `V`-natural, with the triangle), the
unit `0* = D(0, -)` (`representable`) with universal bimorphisms `(X, 0*) → X`,
`(0*, Y) → Y` having Schwede's components and agreeing on `(0*, 0*)`, and the symmetry `τ` and
associativity `α` isomorphisms, characterised on components through the symmetry `s` and
associativity `a` points of `D`. The points are invertible (`s` involutive), `V`-natural in their
arguments, and satisfy the hexagon, pentagon and triangle (in the underlying category
`ForgetEnrichment V D`): the symmetric monoidal `V`-category structure of `D`, carried as points.
DIFFERS FROM C.9/C.10: Schwede chooses `X □ 0* = X` and `0* □ Y = Y`, so that `0*` is a strict
unit object (C.10). Here the unit bimorphisms are separate from the chosen box products `B`: no
field identifies `(B X 0*).obj` with `X` or `(B 0* Y).obj` with `Y`, so `0*` is a unit only up to
the canonical isomorphisms `rightUnitor`, `leftUnitor` derived from universality. Not claimed:
C.10's strict-unit clause.
See more: Schwede, Global homotopy theory, Construction C.9.
Catalogue: ht-con-coherence-isomorphisms-for-the-box-product-unit-associativit. -/
structure BoxProduct.Coherence (B : ∀ X Y : EnrichedCopresheaf V D, BoxProduct plus X Y) where
  /-- The unit object `0` of `D`. -/
  zero : D
  /-- The left unit constraint of `D` at `d`, a point of `D(0 ⊕ d, d)`. -/
  leftUnitorD (d : D) : 𝟙_ V ⟶ (plus.obj (zero, d) ⟶[V] d)
  /-- The inverse of the left unit constraint, a point of `D(d, 0 ⊕ d)`. -/
  leftUnitorDInv (d : D) : 𝟙_ V ⟶ (d ⟶[V] plus.obj (zero, d))
  /-- The right unit constraint of `D` at `d`, a point of `D(d ⊕ 0, d)`. -/
  rightUnitorD (d : D) : 𝟙_ V ⟶ (plus.obj (d, zero) ⟶[V] d)
  /-- The inverse of the right unit constraint, a point of `D(d, d ⊕ 0)`. -/
  rightUnitorDInv (d : D) : 𝟙_ V ⟶ (d ⟶[V] plus.obj (d, zero))
  /-- `l⁻¹ ∘ l` is the identity point. -/
  leftUnitorD_leftUnitorDInv (d : D) :
    (λ_ (𝟙_ V)).inv ≫ (leftUnitorD d ⊗ₘ leftUnitorDInv d) ≫ eComp V _ _ _ = eId V _
  /-- `l ∘ l⁻¹` is the identity point. -/
  leftUnitorDInv_leftUnitorD (d : D) :
    (λ_ (𝟙_ V)).inv ≫ (leftUnitorDInv d ⊗ₘ leftUnitorD d) ≫ eComp V _ _ _ = eId V _
  /-- `r⁻¹ ∘ r` is the identity point. -/
  rightUnitorD_rightUnitorDInv (d : D) :
    (λ_ (𝟙_ V)).inv ≫ (rightUnitorD d ⊗ₘ rightUnitorDInv d) ≫ eComp V _ _ _ = eId V _
  /-- `r ∘ r⁻¹` is the identity point. -/
  rightUnitorDInv_rightUnitorD (d : D) :
    (λ_ (𝟙_ V)).inv ≫ (rightUnitorDInv d ⊗ₘ rightUnitorD d) ≫ eComp V _ _ _ = eId V _
  /-- The right unit bimorphism `(X, 0*) → X`, exhibiting `X` as `X □ 0*`. -/
  rightUnit (X : EnrichedCopresheaf V D) : Bimorphism plus X (representable zero) X
  /-- The right unit bimorphism has Schwede's components
  `X(d) ⊗ D(0, e) → X(d) ⊗ D(d ⊕ 0, d ⊕ e) ≅ X(d) ⊗ D(d, d ⊕ e) → X(d ⊕ e)`. -/
  rightUnit_app (X : EnrichedCopresheaf V D) (d e : D) :
    (rightUnit X).app d e = X.obj d ◁ ((λ_ (zero ⟶[V] e)).inv ≫ eId V d ▷ _ ≫
        plus.map (d, zero) (d, e) ≫ (λ_ _).inv ≫ rightUnitorDInv d ▷ _ ≫ eComp V _ _ _) ≫
      MonoidalClosed.uncurry (X.map d (plus.obj (d, e)))
  /-- The right unit bimorphism is universal. -/
  rightUnit_isUniversal (X : EnrichedCopresheaf V D) : (rightUnit X).IsUniversal
  /-- The left unit bimorphism `(0*, Y) → Y`, exhibiting `Y` as `0* □ Y`. -/
  leftUnit (Y : EnrichedCopresheaf V D) : Bimorphism plus (representable zero) Y Y
  /-- The left unit bimorphism has Schwede's components
  `D(0, d) ⊗ Y(e) → D(0 ⊕ e, d ⊕ e) ⊗ Y(e) ≅ D(e, d ⊕ e) ⊗ Y(e) → Y(d ⊕ e)`. -/
  leftUnit_app (Y : EnrichedCopresheaf V D) (d e : D) :
    (leftUnit Y).app d e = ((ρ_ (zero ⟶[V] d)).inv ≫ _ ◁ eId V e ≫
        plus.map (zero, e) (d, e) ≫ (λ_ _).inv ≫ leftUnitorDInv e ▷ _ ≫ eComp V _ _ _) ▷
          Y.obj e ≫ (β_ _ _).hom ≫ MonoidalClosed.uncurry (Y.map e (plus.obj (d, e)))
  /-- The left unit bimorphism is universal. -/
  leftUnit_isUniversal (Y : EnrichedCopresheaf V D) : (leftUnit Y).IsUniversal
  /-- The two unit bimorphisms `(0*, 0*) → 0*` agree. -/
  leftUnit_unit : leftUnit (representable zero) = rightUnit (representable zero)
  /-- The symmetry of `D` at `(d, e)`, a point of `D(d ⊕ e, e ⊕ d)`. -/
  symm (d e : D) : 𝟙_ V ⟶ (plus.obj (d, e) ⟶[V] plus.obj (e, d))
  /-- The symmetry is involutive: `s(e, d) ∘ s(d, e)` is the identity point of `d ⊕ e`. -/
  symm_symm (d e : D) :
    (λ_ (𝟙_ V)).inv ≫ (symm d e ⊗ₘ symm e d) ≫ eComp V _ _ _ = eId V (plus.obj (d, e))
  /-- The associativity of `D`, a point of `D((d ⊕ e) ⊕ f, d ⊕ (e ⊕ f))`. -/
  assocD (d e f : D) : 𝟙_ V ⟶ (plus.obj (plus.obj (d, e), f) ⟶[V] plus.obj (d, plus.obj (e, f)))
  /-- The inverse of the associativity point, a point of `D(d ⊕ (e ⊕ f), (d ⊕ e) ⊕ f)`. -/
  assocDInv (d e f : D) :
    𝟙_ V ⟶ (plus.obj (d, plus.obj (e, f)) ⟶[V] plus.obj (plus.obj (d, e), f))
  /-- `a⁻¹ ∘ a` is the identity point. -/
  assocD_assocDInv (d e f : D) :
    (λ_ (𝟙_ V)).inv ≫ (assocD d e f ⊗ₘ assocDInv d e f) ≫ eComp V _ _ _ = eId V _
  /-- `a ∘ a⁻¹` is the identity point. -/
  assocDInv_assocD (d e f : D) :
    (λ_ (𝟙_ V)).inv ≫ (assocDInv d e f ⊗ₘ assocD d e f) ≫ eComp V _ _ _ = eId V _
  /-- `s` is `V`-natural: `s(d', e') ∘ (φ ⊕ ψ) = (ψ ⊕ φ) ∘ s(d, e)` as `V`-morphisms
  `D(d, d') ⊗ D(e, e') → D(d ⊕ e, e' ⊕ d')`. -/
  symm_naturality (d d' e e' : D) :
    plus.map (d, e) (d', e') ≫ (ρ_ _).inv ≫ _ ◁ symm d' e' ≫ eComp V _ _ _ =
      (β_ (d ⟶[V] d') (e ⟶[V] e')).hom ≫ plus.map (e, d) (e', d') ≫ (λ_ _).inv ≫
        symm d e ▷ _ ≫ eComp V _ _ _
  /-- `a` is `V`-natural: `a(d', e', f') ∘ ((φ ⊕ ψ) ⊕ χ) = (φ ⊕ (ψ ⊕ χ)) ∘ a(d, e, f)` as
  `V`-morphisms `D(d, d') ⊗ D(e, e') ⊗ D(f, f') → D((d ⊕ e) ⊕ f, d' ⊕ (e' ⊕ f'))`. -/
  assocD_naturality (d d' e e' f f' : D) :
    plus.map (d, e) (d', e') ▷ (f ⟶[V] f') ≫
        plus.map (plus.obj (d, e), f) (plus.obj (d', e'), f') ≫ (ρ_ _).inv ≫
          _ ◁ assocD d' e' f' ≫ eComp V _ _ _ =
      (α_ (d ⟶[V] d') (e ⟶[V] e') (f ⟶[V] f')).hom ≫ (d ⟶[V] d') ◁ plus.map (e, f) (e', f') ≫
        plus.map (d, plus.obj (e, f)) (d', plus.obj (e', f')) ≫ (λ_ _).inv ≫
          assocD d e f ▷ _ ≫ eComp V _ _ _
  /-- The hexagon: `a(e, f, d) ∘ s(d, e ⊕ f) ∘ a(d, e, f) =
  (1 ⊕ s(d, f)) ∘ a(e, d, f) ∘ (s(d, e) ⊕ 1)` in the underlying category. -/
  hexagon (d e f : D) :
    ForgetEnrichment.homOf V (assocD d e f) ≫ ForgetEnrichment.homOf V (symm d (plus.obj (e, f))) ≫
        ForgetEnrichment.homOf V (assocD e f d) =
      ForgetEnrichment.homOf V ((λ_ _).inv ≫ (symm d e ⊗ₘ eId V f) ≫
          plus.map (plus.obj (d, e), f) (plus.obj (e, d), f)) ≫
        ForgetEnrichment.homOf V (assocD e d f) ≫
          ForgetEnrichment.homOf V ((λ_ _).inv ≫ (eId V e ⊗ₘ symm d f) ≫
            plus.map (e, plus.obj (d, f)) (e, plus.obj (f, d)))
  /-- The pentagon: `a(w, x, y ⊕ z) ∘ a(w ⊕ x, y, z) =
  (1 ⊕ a(x, y, z)) ∘ a(w, x ⊕ y, z) ∘ (a(w, x, y) ⊕ 1)` in the underlying category. -/
  pentagon (w x y z : D) :
    ForgetEnrichment.homOf V (assocD (plus.obj (w, x)) y z) ≫
        ForgetEnrichment.homOf V (assocD w x (plus.obj (y, z))) =
      ForgetEnrichment.homOf V ((λ_ _).inv ≫ (assocD w x y ⊗ₘ eId V z) ≫
          plus.map (plus.obj (plus.obj (w, x), y), z) (plus.obj (w, plus.obj (x, y)), z)) ≫
        ForgetEnrichment.homOf V (assocD w (plus.obj (x, y)) z) ≫
          ForgetEnrichment.homOf V ((λ_ _).inv ≫ (eId V w ⊗ₘ assocD x y z) ≫
            plus.map (w, plus.obj (plus.obj (x, y), z)) (w, plus.obj (x, plus.obj (y, z))))
  /-- `l` is `V`-natural: `l(d') ∘ (1_0 ⊕ φ) = φ ∘ l(d)` as `V`-morphisms
  `D(d, d') → D(0 ⊕ d, d')`. -/
  leftUnitorD_naturality (d d' : D) :
    (λ_ (d ⟶[V] d')).inv ≫ eId V zero ▷ _ ≫ plus.map (zero, d) (zero, d') ≫ (ρ_ _).inv ≫
        _ ◁ leftUnitorD d' ≫ eComp V _ _ _ =
      (λ_ _).inv ≫ leftUnitorD d ▷ _ ≫ eComp V _ _ _
  /-- `r` is `V`-natural: `r(d') ∘ (φ ⊕ 1_0) = φ ∘ r(d)` as `V`-morphisms
  `D(d, d') → D(d ⊕ 0, d')`. -/
  rightUnitorD_naturality (d d' : D) :
    (ρ_ (d ⟶[V] d')).inv ≫ _ ◁ eId V zero ≫ plus.map (d, zero) (d', zero) ≫ (ρ_ _).inv ≫
        _ ◁ rightUnitorD d' ≫ eComp V _ _ _ =
      (λ_ _).inv ≫ rightUnitorD d ▷ _ ≫ eComp V _ _ _
  /-- The triangle: `(1 ⊕ l(e)) ∘ a(d, 0, e) = r(d) ⊕ 1` in the underlying category. -/
  triangle (d e : D) :
    ForgetEnrichment.homOf V (assocD d zero e) ≫
        ForgetEnrichment.homOf V ((λ_ _).inv ≫ (eId V d ⊗ₘ leftUnitorD e) ≫
          plus.map (d, plus.obj (zero, e)) (d, e)) =
      ForgetEnrichment.homOf V ((λ_ _).inv ≫ (rightUnitorD d ⊗ₘ eId V e) ≫
        plus.map (plus.obj (d, zero), e) (d, e))
  /-- The symmetry isomorphism `τ : X □ Y ≅ Y □ X`. -/
  braiding (X Y : EnrichedCopresheaf V D) : (B X Y).obj ≅ (B Y X).obj
  /-- `τ` matches `i(d, e)` with the symmetry of `V`, `i(e, d)` and the action of `s(e, d)`. -/
  braiding_spec (X Y : EnrichedCopresheaf V D) (d e : D) :
    (B X Y).bimorphism.app d e ≫ (braiding X Y).hom.app _ = (β_ _ _).hom ≫
      (B Y X).bimorphism.app e d ≫ (ρ_ _).inv ≫ _ ◁ symm e d ≫
        MonoidalClosed.uncurry ((B Y X).obj.map _ _)
  /-- The associativity isomorphism `α : X □ (Y □ Z) ≅ (X □ Y) □ Z`. -/
  associator (X Y Z : EnrichedCopresheaf V D) : (B X (B Y Z).obj).obj ≅ (B (B X Y).obj Z).obj
  /-- `α` matches the two tri-morphisms out of `X(d) ⊗ Y(e) ⊗ Z(f)`, through the action of
  `a(d, e, f)`. -/
  associator_spec (X Y Z : EnrichedCopresheaf V D) (d e f : D) :
    X.obj d ◁ (B Y Z).bimorphism.app e f ≫ (B X (B Y Z).obj).bimorphism.app d _ ≫
        (associator X Y Z).hom.app _ =
      (α_ _ _ _).inv ≫ (B X Y).bimorphism.app d e ▷ Z.obj f ≫
        (B (B X Y).obj Z).bimorphism.app _ f ≫ (ρ_ _).inv ≫ _ ◁ assocD d e f ≫
          MonoidalClosed.uncurry ((B (B X Y).obj Z).obj.map _ _)

/-- The unit object `0* = D(0, -)` for `□`.
See more: Schwede, Global homotopy theory, Construction C.9.
Catalogue: ht-con-coherence-isomorphisms-for-the-box-product-unit-associativit. -/
noncomputable abbrev BoxProduct.Coherence.unit
    {B : ∀ X Y : EnrichedCopresheaf V D, BoxProduct plus X Y} (c : BoxProduct.Coherence B) :
    EnrichedCopresheaf V D :=
  representable c.zero

/-- The right unit isomorphism `X □ 0* ≅ X`: the unique morphism of the chosen box product
`B X 0*` to `X` carrying its universal bimorphism to `rightUnit X`, inverted through the
universality of `rightUnit X`. Schwede (C.9) chooses `X □ 0* = X`; here the unit is a unit only
up to this isomorphism.
See more: Schwede, Global homotopy theory, Construction C.9 (right unit).
Catalogue: ht-con-coherence-isomorphisms-for-the-box-product-unit-associativit. -/
noncomputable def BoxProduct.Coherence.rightUnitor
    {B : ∀ X Y : EnrichedCopresheaf V D, BoxProduct plus X Y} (c : BoxProduct.Coherence B)
    (X : EnrichedCopresheaf V D) : (B X c.unit).obj ≅ X where
  hom := (((B X c.unit).isUniversal X).2 (c.rightUnit X)).choose
  inv := ((c.rightUnit_isUniversal X (B X c.unit).obj).2 (B X c.unit).bimorphism).choose
  hom_inv_id := by
    have h1 := (((B X c.unit).isUniversal X).2 (c.rightUnit X)).choose_spec
    have h2 := ((c.rightUnit_isUniversal X (B X c.unit).obj).2 (B X c.unit).bimorphism).choose_spec
    apply ((B X c.unit).isUniversal _).1
    apply Bimorphism.ext
    funext d e
    have k1 := congrArg (fun b => Bimorphism.app b d e) h1
    have k2 := congrArg (fun b => Bimorphism.app b d e) h2
    dsimp only [Bimorphism.postcomp] at k1 k2 ⊢
    rw [comp_app, id_app, Category.comp_id, ← Category.assoc, k1, k2]
  inv_hom_id := by
    have h1 := (((B X c.unit).isUniversal X).2 (c.rightUnit X)).choose_spec
    have h2 := ((c.rightUnit_isUniversal X (B X c.unit).obj).2 (B X c.unit).bimorphism).choose_spec
    apply (c.rightUnit_isUniversal X X).1
    apply Bimorphism.ext
    funext d e
    have k1 := congrArg (fun b => Bimorphism.app b d e) h1
    have k2 := congrArg (fun b => Bimorphism.app b d e) h2
    dsimp only [Bimorphism.postcomp] at k1 k2 ⊢
    rw [comp_app, id_app, Category.comp_id, ← Category.assoc, k2, k1]

/-- The left unit isomorphism `0* □ Y ≅ Y`: the unique morphism of the chosen box product
`B 0* Y` to `Y` carrying its universal bimorphism to `leftUnit Y`, inverted through the
universality of `leftUnit Y`. Schwede (C.9) chooses `0* □ Y = Y`; here the unit is a unit only
up to this isomorphism.
See more: Schwede, Global homotopy theory, Construction C.9 (left unit).
Catalogue: ht-con-coherence-isomorphisms-for-the-box-product-unit-associativit. -/
noncomputable def BoxProduct.Coherence.leftUnitor
    {B : ∀ X Y : EnrichedCopresheaf V D, BoxProduct plus X Y} (c : BoxProduct.Coherence B)
    (Y : EnrichedCopresheaf V D) : (B c.unit Y).obj ≅ Y where
  hom := (((B c.unit Y).isUniversal Y).2 (c.leftUnit Y)).choose
  inv := ((c.leftUnit_isUniversal Y (B c.unit Y).obj).2 (B c.unit Y).bimorphism).choose
  hom_inv_id := by
    have h1 := (((B c.unit Y).isUniversal Y).2 (c.leftUnit Y)).choose_spec
    have h2 := ((c.leftUnit_isUniversal Y (B c.unit Y).obj).2 (B c.unit Y).bimorphism).choose_spec
    apply ((B c.unit Y).isUniversal _).1
    apply Bimorphism.ext
    funext d e
    have k1 := congrArg (fun b => Bimorphism.app b d e) h1
    have k2 := congrArg (fun b => Bimorphism.app b d e) h2
    dsimp only [Bimorphism.postcomp] at k1 k2 ⊢
    rw [comp_app, id_app, Category.comp_id, ← Category.assoc, k1, k2]
  inv_hom_id := by
    have h1 := (((B c.unit Y).isUniversal Y).2 (c.leftUnit Y)).choose_spec
    have h2 := ((c.leftUnit_isUniversal Y (B c.unit Y).obj).2 (B c.unit Y).bimorphism).choose_spec
    apply (c.leftUnit_isUniversal Y Y).1
    apply Bimorphism.ext
    funext d e
    have k1 := congrArg (fun b => Bimorphism.app b d e) h1
    have k2 := congrArg (fun b => Bimorphism.app b d e) h2
    dsimp only [Bimorphism.postcomp] at k1 k2 ⊢
    rw [comp_app, id_app, Category.comp_id, ← Category.assoc, k2, k1]

end EnrichedCopresheaf

end CategoryTheory
