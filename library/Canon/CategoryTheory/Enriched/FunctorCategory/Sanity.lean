import Canon.CategoryTheory.Enriched.FunctorCategory
import Canon.CategoryTheory.Enriched.FunctorCategory.Widening.BridgeCoendCofork
import Canon.CategoryTheory.Enriched.FunctorCategory.Widening.CheckUnderlyingUniversalIso
import Canon.Models.BraidLine
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

universe w u u₁ u₂ u₃ v

section Tests

open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory

section Coend

open scoped MonoidalClosed
variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] {D : Type u₂} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]

/-- Over `V = Set`, where the unit detects maps, a `V`-cowedge universal in the underlying
category of `M` is universal: an `A`-parametrized `V`-cowedge is an `A`-indexed family of
`V`-cowedges.
Original citation: Riehl, Categorical Homotopy Theory, Definition 7.4.1.
See more: Kelly, Schmitt, Notes on enriched categories with colimits of some class,
arXiv:math/0501383, §2, (2.2); Dugger, A primer on homotopy colimits, 8.10; Loregian, Coend
calculus, arXiv:1501.02503.
Catalogue: ht-def-functor-tensor-product-coend. -/
theorem EnrichedCowedge.isUniversal_of_type [MonoidalClosed (Type w)] {D : Type u₂}
    [EnrichedCategory (Type w) D] {M : Type u₁} [EnrichedCategory (Type w) M]
    {G : EnrichedFunctor (Type w) Dᵒᵖ (Type w)} {F : EnrichedFunctor (Type w) D M}
    (c : EnrichedCowedge G F)
    (h : ∀ c' : EnrichedCowedge G F, ∃! g : 𝟙_ (Type w) ⟶ (c.pt ⟶[Type w] c'.pt),
      ∀ d : D, c.ι d ≫ (ρ_ _).inv ≫ _ ◁ g ≫ eComp (Type w) (F.obj d) c.pt c'.pt = c'.ι d) :
    c.IsUniversal := by
  intro m A ι' hι'
  try intro
  let c' : A → EnrichedCowedge G F := fun a =>
    { pt := m
      ι := fun d => ↾fun x => ι' d (x, a)
      condition := fun d d' => by
        ext ⟨f, x⟩
        exact congrArg (fun k => k (f, (x, a))) (hι' d d') }
  refine ⟨↾fun a => (h (c' a)).exists.choose PUnit.unit, fun d => ?_, fun g' hg' => ?_⟩
  · ext ⟨x, a⟩
    exact ConcreteCategory.congr_hom ((h (c' a)).exists.choose_spec d) x
  · ext a
    have hu := (h (c' a)).unique (y₁ := ↾fun _ => g' a) (fun d => by
      ext x
      exact congrArg (fun k => k (x, a)) (hg' d)) (h (c' a)).exists.choose_spec
    exact ConcreteCategory.congr_hom hu PUnit.unit

end Coend

end CategoryTheory

namespace CategoryTheory.EnrichedSanity

section End

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  {D : Type w} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]

/-- The projections of the enriched end are jointly monic. -/
theorem enrichedEnd_hom_ext {F G : EnrichedFunctor V D M} [HasEnrichedEnd F G] {X : V}
    {f g : X ⟶ enrichedEnd F G}
    (h : ∀ d, f ≫ enrichedEnd.π F G d = g ≫ enrichedEnd.π F G d) : f = g := by
  apply (Functor.representableBy (enrichedNatTransYoneda F G)).homEquiv.injective
  have hf := (Functor.representableBy (enrichedNatTransYoneda F G)).homEquiv_comp f (𝟙 _)
  have hg := (Functor.representableBy (enrichedNatTransYoneda F G)).homEquiv_comp g (𝟙 _)
  rw [Category.comp_id] at hf hg
  rw [hf, hg]
  apply GradedNatTrans.ext
  funext d
  exact h d

/-- The projections of the enriched end form a `V`-wedge: the two composites
`∫ ⊗ D(x, y) → M(Fx, Gy)` agree. -/
theorem enrichedEnd_π_wedge (F G : EnrichedFunctor V D M) [HasEnrichedEnd F G] (x y : D) :
    (β_ (enrichedEnd F G) (x ⟶[V] y)).hom ≫ (F.map x y ⊗ₘ enrichedEnd.π F G y) ≫
        eComp V (F.obj x) (F.obj y) (G.obj y) =
      (enrichedEnd.π F G x ⊗ₘ G.map x y) ≫ eComp V (F.obj x) (G.obj x) (G.obj y) :=
  GradedNatTrans.naturality (enrichedNatTransYoneda F G).reprx x y

/-- The wedge classified by a map `f : X → ∫_d M(Fd, Gd)` has components `f ≫ π d`. -/
theorem enrichedEnd_homEquiv_app {F G : EnrichedFunctor V D M} [HasEnrichedEnd F G] {X : V}
    (f : X ⟶ enrichedEnd F G) (d : D) :
    ((Functor.representableBy (enrichedNatTransYoneda F G)).homEquiv f).app d =
      f ≫ enrichedEnd.π F G d := by
  rw [Functor.RepresentableBy.homEquiv_eq]
  rfl

end End

section TypeTest

attribute [local instance] categoryOfEnrichedCategoryType

variable {D : Type v} [EnrichedCategory (Type v) D] {M : Type v} [EnrichedCategory (Type v) M]

/-- Over `V = Type`, every enriched end of `V`-functors exists. -/
instance hasEnrichedEnd_type (F G : EnrichedFunctor (Type v) D M) : HasEnrichedEnd F G :=
  Functor.IsRepresentable.mk' (enrichedNatTransYonedaTypeIsoYonedaNatTrans F G).symm

/-- Over `V = Set`, the enriched end `∫_d M(Fd, Gd)` is the set of natural
transformations between the corresponding ordinary functors. -/
theorem enrichedEnd_type (F G : EnrichedFunctor (Type v) D M) :
    Nonempty (enrichedEnd F G ≅
      (enrichedFunctorTypeEquivFunctor F ⟶ enrichedFunctorTypeEquivFunctor G)) :=
  ⟨(Functor.representableBy _).uniqueUpToIso
    (Functor.representableByEquiv.symm (enrichedNatTransYonedaTypeIsoYonedaNatTrans F G).symm)⟩

/-- Over `V = Set`, the hom-object `M^D(F, G)` is the set of natural transformations
between the corresponding ordinary functors. -/
theorem enrichedFunctorCategory_type_hom_iso (S : EnrichedFunctorCategory (Type v) D M)
    (F G : S.Obj) :
    Nonempty ((F ⟶[Type v] G) ≅
      (enrichedFunctorTypeEquivFunctor (F : EnrichedFunctor (Type v) D M) ⟶
        enrichedFunctorTypeEquivFunctor (G : EnrichedFunctor (Type v) D M))) :=
  enrichedEnd_type _ _

private theorem enrichedEnd_type_naturality {F G : EnrichedFunctor (Type v) D M}
    (x : enrichedEnd F G) {d d' : D} (f : d ⟶[Type v] d') :
    eComp (Type v) (F.obj d) (F.obj d') (G.obj d') (F.map d d' f, enrichedEnd.π F G d' x) =
      eComp (Type v) (F.obj d) (G.obj d) (G.obj d') (enrichedEnd.π F G d x, G.map d d' f) :=
  ConcreteCategory.congr_hom ((enrichedNatTransYoneda F G).reprx.naturality d d') ⟨x, f⟩

private theorem eComp_assoc_type {a b c d : M} (f : a ⟶[Type v] b) (g : b ⟶[Type v] c)
    (h : c ⟶[Type v] d) :
    eComp (Type v) a b d (f, eComp (Type v) b c d (g, h)) =
      eComp (Type v) a c d (eComp (Type v) a b c (f, g), h) :=
  (@Category.assoc M (categoryOfEnrichedCategoryType M) a b c d f g h).symm

/-- The wedge `∫(F, G) ⊗ ∫(G, H) → M(Fd, Hd)` composing the projections. -/
private noncomputable def compGradedNatTransType (F G H : EnrichedFunctor (Type v) D M) :
    GradedNatTrans ((Center.ofBraided (Type v)).obj (enrichedEnd F G ⊗ enrichedEnd G H)) F H where
  app d := (enrichedEnd.π F G d ⊗ₘ enrichedEnd.π G H d) ≫ eComp (Type v) _ _ _
  naturality d d' := by
    ext ⟨⟨x, y⟩, f⟩
    change eComp (Type v) _ _ _ (F.map d d' f, eComp (Type v) _ _ _
        (enrichedEnd.π F G d' x, enrichedEnd.π G H d' y)) =
      eComp (Type v) _ _ _ (eComp (Type v) _ _ _
        (enrichedEnd.π F G d x, enrichedEnd.π G H d y), H.map d d' f)
    rw [eComp_assoc_type, enrichedEnd_type_naturality, ← eComp_assoc_type,
      enrichedEnd_type_naturality, eComp_assoc_type]

/-- The wedge `𝟙 → M(Fd, Fd)` of identities. -/
private noncomputable def idGradedNatTransType (F : EnrichedFunctor (Type v) D M) :
    GradedNatTrans ((Center.ofBraided (Type v)).obj (𝟙_ (Type v))) F F where
  app d := eId (Type v) (F.obj d)
  naturality d d' := by
    ext ⟨⟨⟩, f⟩
    change eComp (Type v) _ _ _ (F.map d d' f, eId (Type v) (F.obj d') PUnit.unit) =
      eComp (Type v) _ _ _ (eId (Type v) (F.obj d) PUnit.unit, F.map d d' f)
    exact (@Category.comp_id M (categoryOfEnrichedCategoryType M) _ _ (F.map d d' f)).trans
      (@Category.id_comp M (categoryOfEnrichedCategoryType M) _ _ (F.map d d' f)).symm

private noncomputable def compType (F G H : EnrichedFunctor (Type v) D M) :
    enrichedEnd F G ⊗ enrichedEnd G H ⟶ enrichedEnd F H :=
  (Functor.representableBy (enrichedNatTransYoneda F H)).homEquiv.symm
    (compGradedNatTransType F G H)

private theorem compType_π (F G H : EnrichedFunctor (Type v) D M) (d : D) :
    compType F G H ≫ enrichedEnd.π F H d =
      (enrichedEnd.π F G d ⊗ₘ enrichedEnd.π G H d) ≫
        eComp (Type v) (F.obj d) (G.obj d) (H.obj d) := by
  rw [← enrichedEnd_homEquiv_app, compType]
  exact congrArg (GradedNatTrans.app · d) (Equiv.apply_symm_apply _ _)

private noncomputable def idType (F : EnrichedFunctor (Type v) D M) :
    𝟙_ (Type v) ⟶ enrichedEnd F F :=
  (Functor.representableBy (enrichedNatTransYoneda F F)).homEquiv.symm (idGradedNatTransType F)

private theorem idType_π (F : EnrichedFunctor (Type v) D M) (d : D) :
    idType F ≫ enrichedEnd.π F F d = eId (Type v) (F.obj d) := by
  rw [← enrichedEnd_homEquiv_app, idType]
  exact congrArg (GradedNatTrans.app · d) (Equiv.apply_symm_apply _ _)

private theorem compType_apply {F G H : EnrichedFunctor (Type v) D M} (x : enrichedEnd F G)
    (y : enrichedEnd G H) (d : D) :
    enrichedEnd.π F H d (compType F G H (x, y)) =
      eComp (Type v) (F.obj d) (G.obj d) (H.obj d)
        (enrichedEnd.π F G d x, enrichedEnd.π G H d y) :=
  ConcreteCategory.congr_hom (compType_π F G H d) _

private theorem idType_apply (F : EnrichedFunctor (Type v) D M) (d : D) :
    enrichedEnd.π F F d (idType F PUnit.unit) = eId (Type v) (F.obj d) PUnit.unit :=
  ConcreteCategory.congr_hom (idType_π F d) PUnit.unit

/-- Non-vacuity: over `V = Set`, the `V`-category `M^D` exists, with composition and identities
induced on the ends by those of `M`. -/
theorem nonempty_enrichedFunctorCategory_type :
    Nonempty (EnrichedFunctorCategory (Type v) D M) :=
  ⟨{ comp := compType
     comp_π := compType_π
     id := idType
     id_π := idType_π
     id_comp F G := enrichedEnd_hom_ext fun d => by
       ext x
       change enrichedEnd.π F G d (compType F F G (idType F PUnit.unit, x)) =
         enrichedEnd.π F G d x
       rw [compType_apply, idType_apply]
       exact @Category.id_comp M (categoryOfEnrichedCategoryType M) _ _ _
     comp_id F G := enrichedEnd_hom_ext fun d => by
       ext x
       change enrichedEnd.π F G d (compType F G G (x, idType G PUnit.unit)) =
         enrichedEnd.π F G d x
       rw [compType_apply, idType_apply]
       exact @Category.comp_id M (categoryOfEnrichedCategoryType M) _ _ _
     assoc F G H K := enrichedEnd_hom_ext fun d => by
       ext ⟨x, y, z⟩
       change enrichedEnd.π F K d (compType F H K (compType F G H (x, y), z)) =
         enrichedEnd.π F K d (compType F G K (x, compType G H K (y, z)))
       rw [compType_apply, compType_apply, compType_apply, compType_apply,
         eComp_assoc_type] }⟩

end TypeTest

section FunctorCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  {D : Type w} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]
  [∀ F G : EnrichedFunctor V D M, HasEnrichedEnd F G]

/-- The composition of `M^D` is determined by the ends: any two structures agree. -/
theorem enrichedFunctorCategory_comp_unique (S S' : EnrichedFunctorCategory V D M)
    (F G H : EnrichedFunctor V D M) : S.comp F G H = S'.comp F G H :=
  enrichedEnd_hom_ext fun d => by rw [S.comp_π, S'.comp_π]

/-- The identities of `M^D` are determined by the ends: any two structures agree. -/
theorem enrichedFunctorCategory_id_unique (S S' : EnrichedFunctorCategory V D M)
    (F : EnrichedFunctor V D M) : S.id F = S'.id F :=
  enrichedEnd_hom_ext fun d => by rw [S.id_π, S'.id_π]

/-- The morphisms `F → G` of `(M^D)₀` are the `V`-natural transformations `F ⇒ G`
(unit-graded natural transformations). -/
theorem underlying_hom_equiv (S : EnrichedFunctorCategory V D M) (F G : EnrichedFunctor V D M) :
    Nonempty ((ForgetEnrichment.of (C := S.Obj) V F ⟶ ForgetEnrichment.of (C := S.Obj) V G) ≃
      GradedNatTrans ((Center.ofBraided V).obj (𝟙_ V)) F G) :=
  ⟨(Functor.representableBy (enrichedNatTransYoneda F G)).homEquiv⟩

/-- Composition in `(M^D)₀` is vertical composition of `V`-natural transformations: the
`d`-component of `f ≫ g` is the `M`-composite of the components of `f` and `g`. -/
theorem underlying_comp_π (S : EnrichedFunctorCategory V D M) {F G H : EnrichedFunctor V D M}
    (f : ForgetEnrichment.of (C := S.Obj) V F ⟶ ForgetEnrichment.of (C := S.Obj) V G)
    (g : ForgetEnrichment.of (C := S.Obj) V G ⟶ ForgetEnrichment.of (C := S.Obj) V H) (d : D) :
    ForgetEnrichment.homTo V (f ≫ g) ≫ enrichedEnd.π F H d =
      (λ_ _).inv ≫ ((ForgetEnrichment.homTo V f ≫ enrichedEnd.π F G d) ⊗ₘ
        (ForgetEnrichment.homTo V g ≫ enrichedEnd.π G H d)) ≫
          eComp V (F.obj d) (G.obj d) (H.obj d) := by
  rw [ForgetEnrichment.homTo_comp, Category.assoc]
  change ((λ_ _).inv ≫ _) ≫ S.comp F G H ≫ _ = _
  rw [S.comp_π, Category.assoc, tensorHom_comp_tensorHom_assoc]

end FunctorCategory

section Tensor

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  {C : Type u₁} [EnrichedCategory V C] {E : Type u₃} [EnrichedCategory V E]

/-- Agreement: composition in `C ⊗ E` is the interchange `tensorμ` followed by the
compositions of `C` and `E` (Riehl's composite through the symmetry of `V`). -/
theorem enrichedTensorProduct_eComp (c c' c'' : C) (e e' e'' : E) :
    eComp V (C := EnrichedTensorProduct V C E) (c, e) (c', e') (c'', e'') =
      tensorμ _ _ _ _ ≫ (eComp V c c' c'' ⊗ₘ eComp V e e' e'') :=
  rfl

/-- Agreement: the hom-object of `C ⊗ E` from `(c, e)` to `(c', e')` is `C(c, c') ⊗ E(e, e')`,
an object of `V` (Riehl's `C ⊗ D((c, d), (c', d')) := C(c, c') ⊗ D(d, d')`). -/
theorem enrichedTensorProduct_hom (c c' : C) (e e' : E) :
    EnrichedCategory.Hom (V := V) (C := EnrichedTensorProduct V C E) (c, e) (c', e') =
      ((c ⟶[V] c') ⊗ (e ⟶[V] e')) :=
  rfl

/-- Agreement: the identity of `(c, e)` in `C ⊗ E` is the unit `𝟙 ≅ 𝟙 ⊗ 𝟙` followed by the
identities of `C` and `E`. -/
theorem enrichedTensorProduct_eId (c : C) (e : E) :
    eId V (C := EnrichedTensorProduct V C E) (c, e) = (λ_ (𝟙_ V)).inv ≫ (eId V c ⊗ₘ eId V e) :=
  rfl

end Tensor

section TensorType

variable {C : Type u₁} [EnrichedCategory (Type v) C] {E : Type u₃} [EnrichedCategory (Type v) E]

/-- Over `V = Set`: composition in `C ⊗ E` pairs the first components with each other
and the second components with each other, `(f, g) ∘ (f', g') = (f ∘ f', g ∘ g')`. -/
theorem enrichedTensorProduct_eComp_type (c c' c'' : C) (e e' e'' : E)
    (f : c ⟶[Type v] c') (f' : c' ⟶[Type v] c'') (g : e ⟶[Type v] e') (g' : e' ⟶[Type v] e'') :
    eComp (Type v) (C := EnrichedTensorProduct (Type v) C E) (c, e) (c', e') (c'', e'')
        ((f, g), (f', g')) =
      (eComp (Type v) c c' c'' (f, f'), eComp (Type v) e e' e'' (g, g')) :=
  rfl

end TensorType

section Coend

open scoped MonoidalClosed

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] {D : Type u₂} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]
  {G : EnrichedFunctor V Dᵒᵖ V} {F : EnrichedFunctor V D M}

/-- Over the empty `V`-category, a universal `V`-cowedge is exactly a `V`-initial object of `M`:
every `M(pt, m)` is terminal in `V`, i.e. has exactly one map from each object `A` of `V`.
Defect caught: universality only against points `𝟙 → M(pt, m)` (the underlying category of `M`),
which accepts any `pt` whose hom-objects have a single point but are not terminal.
Catalogue: ht-def-functor-tensor-product-coend. -/
theorem isUniversal_iff_of_isEmpty [IsEmpty D] (c : EnrichedCowedge G F) :
    c.IsUniversal ↔ ∀ (m : M) (A : V), ∃! _g : A ⟶ (c.pt ⟶[V] m), True := by
  constructor
  · intro h m A
    obtain ⟨g, -, hg⟩ := h m A (fun d => isEmptyElim d) fun d => isEmptyElim d
    exact ⟨g, trivial, fun g' _ => hg g' fun d => isEmptyElim d⟩
  · intro h m A _ _
    obtain ⟨g, -, hg⟩ := h m A
    exact ⟨g, fun d => isEmptyElim d, fun g' _ => hg g' trivial⟩

/-- The only endomorphism of a universal cowedge compatible with its legs is the identity. -/
theorem isUniversal_endo_eq_eId {c : EnrichedCowedge G F} (hc : c.IsUniversal)
    (g : 𝟙_ V ⟶ (c.pt ⟶[V] c.pt))
    (hg : ∀ d, c.ι d ≫ (ρ_ _).inv ≫ _ ◁ g ≫ eComp V (F.obj d) c.pt c.pt = c.ι d) :
    g = eId V c.pt := by
  obtain ⟨g₀, -, h₀⟩ := hc.underlying c
  rw [h₀ g hg, h₀ (eId V c.pt) fun d => by
    simp only [e_comp_id, Category.comp_id]]

/-- A universal `V`-cowedge is universal in the underlying category of `M`: take `A = 𝟙_ V`.
Catalogue: ht-def-functor-tensor-product-coend. -/
theorem isUniversal_underlying {c : EnrichedCowedge G F} (hc : c.IsUniversal)
    (c' : EnrichedCowedge G F) : ∃! t : 𝟙_ V ⟶ (c.pt ⟶[V] c'.pt),
      ∀ d : D, c.ι d ≫ (ρ_ _).inv ≫ _ ◁ t ≫ eComp V (F.obj d) c.pt c'.pt = c'.ι d :=
  hc.underlying c'

end Coend

section Counterexample

open scoped MonoidalClosed

/-- The integers ordered by `≤`, as a thin category with monoidal product `+`. -/
def ZAdd : Type := ℤ

instance : Preorder ZAdd := inferInstanceAs (Preorder ℤ)

instance (a b : ZAdd) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => by rcases f with ⟨⟨⟩⟩; rcases g with ⟨⟨⟩⟩; rfl⟩

/-- The integer `n` as an object of `ZAdd`. -/
def ZAdd.of (n : ℤ) : ZAdd := n

/-- The integer underlying an object of `ZAdd`. -/
def ZAdd.val (a : ZAdd) : ℤ := a

theorem ZAdd.le {a b : ZAdd} (f : a ⟶ b) : a.val ≤ b.val := leOfHom f

/-- A morphism of `ZAdd` from an inequality. -/
def ZAdd.hom {a b : ZAdd} (h : a.val ≤ b.val) : a ⟶ b := homOfLE h

instance : MonoidalCategory ZAdd where
  tensorObj a b := ZAdd.of (a.val + b.val)
  whiskerLeft a _ _ f := ZAdd.hom (show a.val + _ ≤ a.val + _ by have := ZAdd.le f; omega)
  whiskerRight f b := ZAdd.hom (show _ + b.val ≤ _ + b.val by have := ZAdd.le f; omega)
  tensorUnit := ZAdd.of 0
  associator a b c := eqToIso (congrArg ZAdd.of (Int.add_assoc a.val b.val c.val))
  leftUnitor a := eqToIso (Int.zero_add a.val)
  rightUnitor a := eqToIso (Int.add_zero a.val)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

instance : BraidedCategory ZAdd where
  braiding a b := eqToIso (congrArg ZAdd.of (Int.add_comm a.val b.val))

instance : MonoidalClosed ZAdd where
  closed a :=
    { rightAdj :=
        { obj := fun b => ZAdd.of (b.val - a.val)
          map := fun {b c} f =>
            ZAdd.hom (show b.val - a.val ≤ c.val - a.val by have := ZAdd.le f; omega) }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun x b =>
            { toFun := fun f => ZAdd.hom (show x.val ≤ b.val - a.val by
                have : a.val + x.val ≤ b.val := ZAdd.le f; omega)
              invFun := fun f => ZAdd.hom (show a.val + x.val ≤ b.val by
                have : x.val ≤ b.val - a.val := ZAdd.le f; omega)
              left_inv := fun _ => Subsingleton.elim _ _
              right_inv := fun _ => Subsingleton.elim _ _ } } }

/-- One object `⋆` with `M(⋆, ⋆) = 0`. -/
instance : EnrichedCategory ZAdd Unit where
  Hom _ _ := ZAdd.of 0
  id _ := 𝟙 (𝟙_ ZAdd)
  comp _ _ _ := ZAdd.hom (show (0 : ℤ) + 0 ≤ 0 by omega)
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

instance : EnrichedCategory ZAdd Empty where
  Hom d := isEmptyElim d
  id d := isEmptyElim d
  comp d := isEmptyElim d
  id_comp d := isEmptyElim d
  comp_id d := isEmptyElim d
  assoc d := isEmptyElim d

/-- The weight `∅ᵒᵖ ⇒ V`. -/
def emptyWeight : EnrichedFunctor ZAdd Emptyᵒᵖ ZAdd where
  obj d := isEmptyElim (unop d)
  map d := isEmptyElim (unop d)
  map_id d := isEmptyElim (unop d)
  map_comp d := isEmptyElim (unop d)

/-- The diagram `∅ ⇒ M`. -/
def emptyDiagram : EnrichedFunctor ZAdd Empty Unit where
  obj d := isEmptyElim d
  map d := isEmptyElim d
  map_id d := isEmptyElim d
  map_comp d := isEmptyElim d

/-- The empty cowedge with vertex `⋆`. -/
def starCowedge : EnrichedCowedge emptyWeight emptyDiagram where
  pt := ()
  ι d := isEmptyElim d
  condition d := isEmptyElim d

/-- The empty cowedge at `⋆` is universal in the underlying category of `M`: the only point
`𝟙 → M(⋆, ⋆) = 0` is `0 ≤ 0`.
Catalogue: ht-def-functor-tensor-product-coend. -/
theorem starCowedge_underlying (c' : EnrichedCowedge emptyWeight emptyDiagram) :
    ∃! g : 𝟙_ ZAdd ⟶ (starCowedge.pt ⟶[ZAdd] c'.pt), ∀ d : Empty,
      starCowedge.ι d ≫ (ρ_ _).inv ≫ _ ◁ g ≫
        eComp ZAdd (emptyDiagram.obj d) starCowedge.pt c'.pt = c'.ι d :=
  ⟨𝟙 (𝟙_ ZAdd), fun d => isEmptyElim d, fun _ _ => Subsingleton.elim _ _⟩

/-- The empty cowedge at `⋆` is not a `V`-coend: the coend over `∅` must have every `M(pt, m)`
terminal in `V`, and there is no map `1 → M(⋆, ⋆) = 0` since `1 ≤ 0` fails. Defect caught:
universality only against points `𝟙 → M(pt, m)`, which accepts `⋆` (`starCowedge_underlying`).
Catalogue: ht-def-functor-tensor-product-coend. -/
theorem not_isUniversal_starCowedge : ¬ starCowedge.IsUniversal := by
  intro h
  obtain ⟨g, -, -⟩ := h () (ZAdd.of 1) (fun d => isEmptyElim d) fun d => isEmptyElim d
  have : (1 : ℤ) ≤ 0 := ZAdd.le g
  omega

end Counterexample

section FunctorCategoryFields

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  {D : Type w} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]
  [∀ F G : EnrichedFunctor V D M, HasEnrichedEnd F G]

/-- A `V`-category structure on `M^D` built from a composition computed componentwise by the
composition of `M` has that composition: `M^D(F, G) ⊗ M^D(G, H) → M^D(F, H)` followed by the
`d`-projection is the `M`-composite of the projections. Defect caught: a definition of `M^D`
whose composition is not tied to that of `M` (no `comp_π` field).
Catalogue: ht-con-enriched-functor-category. -/
theorem enrichedFunctorCategory_mk_comp_π {comp comp_π id id_π id_comp comp_id assoc}
    (F G H : EnrichedFunctor V D M) (d : D) :
    (EnrichedFunctorCategory.mk (V := V) (D := D) (M := M) comp comp_π id id_π id_comp comp_id
        assoc).comp F G H ≫ enrichedEnd.π F H d =
      (enrichedEnd.π F G d ⊗ₘ enrichedEnd.π G H d) ≫ eComp V (F.obj d) (G.obj d) (H.obj d) :=
  comp_π F G H d

/-- The morphisms `F → G` of `(M^D)₀` are the points `𝟙 → ∫_d M(Fd, Gd)` of the enriched end,
i.e. the `V`-natural transformations. Defect caught: `(M^D)₀` taken to be Mathlib's category of
`V`-functors and underlying natural transformations.
Catalogue: ht-not-m-d-0-notation-for-the-category-of-v-functors-and-v-natural. -/
theorem underlying_hom_eq_end (S : EnrichedFunctorCategory V D M)
    {F G : EnrichedFunctor V D M}
    (f : (ForgetEnrichment.of (C := S.Obj) V F : S.Underlying) ⟶
      (ForgetEnrichment.of (C := S.Obj) V G : S.Underlying)) :
    (ForgetEnrichment.homTo (C := S.Obj) V f : 𝟙_ V ⟶ enrichedEnd F G) = f :=
  rfl

end FunctorCategoryFields

section TypeWitness

attribute [local instance] categoryOfEnrichedCategoryType

variable {D : Type v} [EnrichedCategory (Type v) D] {M : Type v} [EnrichedCategory (Type v) M]

/-- Over `V = Set`, the `V`-category `M^D` with hom-sets the ends (natural transformations),
composition and identities induced on the ends by those of `M`.
Catalogue: ht-con-enriched-functor-category. -/
noncomputable def enrichedFunctorCategoryType : EnrichedFunctorCategory (Type v) D M :=
  { comp := compType
    comp_π := compType_π
    id := idType
    id_π := idType_π
    id_comp F G := enrichedEnd_hom_ext fun d => by
      ext x
      change enrichedEnd.π F G d (compType F F G (idType F PUnit.unit, x)) =
        enrichedEnd.π F G d x
      rw [compType_apply, idType_apply]
      exact @Category.id_comp M (categoryOfEnrichedCategoryType M) _ _ _
    comp_id F G := enrichedEnd_hom_ext fun d => by
      ext x
      change enrichedEnd.π F G d (compType F G G (x, idType G PUnit.unit)) =
        enrichedEnd.π F G d x
      rw [compType_apply, idType_apply]
      exact @Category.comp_id M (categoryOfEnrichedCategoryType M) _ _ _
    assoc F G H K := enrichedEnd_hom_ext fun d => by
      ext ⟨x, y, z⟩
      change enrichedEnd.π F K d (compType F H K (compType F G H (x, y), z)) =
        enrichedEnd.π F K d (compType F G K (x, compType G H K (y, z)))
      rw [compType_apply, compType_apply, compType_apply, compType_apply,
        eComp_assoc_type] }

end TypeWitness

namespace PrepWitness

section Plumbing

/-- Associativity of composition in a `Set`-category, in `eComp` form. -/
theorem eComp_assoc_type_prep {N : Type v} [EnrichedCategory (Type v) N] {a b c d : N}
    (f : a ⟶[Type v] b) (g : b ⟶[Type v] c) (h : c ⟶[Type v] d) :
    eComp (Type v) a b d (f, eComp (Type v) b c d (g, h)) =
      eComp (Type v) a c d (eComp (Type v) a b c (f, g), h) :=
  (@Category.assoc N (categoryOfEnrichedCategoryType N) a b c d f g h).symm

/-- Left unit law in a `Set`-category, in `eComp` form. -/
theorem eComp_eId_left_type_prep {N : Type v} [EnrichedCategory (Type v) N] {a b : N}
    (f : a ⟶[Type v] b) : eComp (Type v) a a b (eId (Type v) a PUnit.unit, f) = f :=
  @Category.id_comp N (categoryOfEnrichedCategoryType N) a b f

/-- Right unit law in a `Set`-category, in `eComp` form. -/
theorem eComp_eId_right_type_prep {N : Type v} [EnrichedCategory (Type v) N] {a b : N}
    (f : a ⟶[Type v] b) : eComp (Type v) a b b (f, eId (Type v) b PUnit.unit) = f :=
  @Category.comp_id N (categoryOfEnrichedCategoryType N) a b f

end Plumbing

section CoYoneda

open scoped MonoidalClosed

variable {D : Type v} [EnrichedCategory (Type v) D] {M : Type v} [EnrichedCategory (Type v) M]

/-- The representable `Set`-presheaf `D(-, d₀) : Dᵒᵖ ⇒ Set`, acting by precomposition. -/
def representable (d₀ : D) : EnrichedFunctor (Type v) Dᵒᵖ (Type v) where
  obj d := d.unop ⟶[Type v] d₀
  map x y := ↾fun f => (↾fun g => eComp (Type v) y.unop x.unop d₀ (f, g) :
    (x.unop ⟶[Type v] d₀) ⟶ (y.unop ⟶[Type v] d₀))
  map_id x := by
    ext ⟨⟩
    refine ConcreteCategory.hom_ext (C := Type v) _ _ fun g => ?_
    exact eComp_eId_left_type_prep g
  map_comp x y z := by
    ext ⟨f, f'⟩
    refine ConcreteCategory.hom_ext (C := Type v) _ _ fun g => ?_
    exact (eComp_assoc_type_prep (N := D) (a := z.unop) (b := y.unop) (c := x.unop) f' f g).symm

/-- The co-Yoneda `V`-cowedge from `D(-, d₀)` and `F` to `F d₀`: legs `D(d, d₀) → M(Fd, Fd₀)`
the action of `F` on morphisms. -/
def coYonedaCowedge (d₀ : D) (F : EnrichedFunctor (Type v) D M) :
    EnrichedCowedge (representable d₀) F where
  pt := F.obj d₀
  ι d := F.map d d₀
  condition d d' := by
    ext ⟨f, x⟩
    exact ConcreteCategory.congr_hom (F.map_comp d d' d₀) ⟨f, x⟩

/-- Co-Yoneda: the cowedge `D(d, d₀) → M(Fd, Fd₀)` is universal, `D(-, d₀) ⊗_D F ≅ F d₀`. -/
theorem coYonedaCowedge_isUniversal (d₀ : D) (F : EnrichedFunctor (Type v) D M) :
    (coYonedaCowedge d₀ F).IsUniversal := by
  refine EnrichedCowedge.isUniversal_of_type _ fun c' => ?_
  refine ⟨↾fun _ => c'.ι d₀ (eId (Type v) d₀ PUnit.unit), fun d => ?_, fun g hg => ?_⟩
  · ext x
    have h := ConcreteCategory.congr_hom (c'.condition d d₀) ⟨x, eId (Type v) d₀ PUnit.unit⟩
    exact ((congrArg (fun y => c'.ι d y)
      (eComp_eId_right_type_prep (N := D) (a := d) (b := d₀) x)).symm.trans h).symm
  · ext ⟨⟩
    have h := ConcreteCategory.congr_hom (hg d₀) (eId (Type v) d₀ PUnit.unit)
    have hid := ConcreteCategory.congr_hom (F.map_id d₀) PUnit.unit
    change eComp (Type v) _ _ _ (F.map d₀ d₀ (eId (Type v) d₀ PUnit.unit), g PUnit.unit) = _ at h
    change F.map d₀ d₀ (eId (Type v) d₀ PUnit.unit) = eId (Type v) (F.obj d₀) PUnit.unit at hid
    rw [hid] at h
    exact (eComp_eId_left_type_prep (N := M) (a := F.obj d₀) (b := c'.pt) (g PUnit.unit)).symm.trans
      h

/-- Co-Yoneda: the enriched coend `D(-, d₀) ⊗_D F` exists. -/
theorem hasEnrichedCoend_coYoneda (d₀ : D) (F : EnrichedFunctor (Type v) D M) :
    HasEnrichedCoend (representable d₀) F :=
  ⟨⟨coYonedaCowedge d₀ F, coYonedaCowedge_isUniversal d₀ F⟩⟩

/-- The co-Yoneda legs `F.map · d₀ : D(d, d₀) → M(Fd, Fd₀)` satisfy the cowedge condition for
every hom-object `D(d, d')`: precomposing in `D` then applying `F` equals applying `F` twice and
composing in `M` (functoriality of `F`). -/
theorem coYoneda_condition (d₀ : D) (F : EnrichedFunctor (Type v) D M) (d d' : D) :
    (representable d₀).map (op d') (op d) ▷ (representable d₀).obj (op d') ≫ (β_ _ _).hom ≫
        (ihom.ev ((representable d₀).obj (op d'))).app ((representable d₀).obj (op d)) ≫
          F.map d d₀ =
      (F.map d d' ⊗ₘ F.map d' d₀) ≫ eComp (Type v) (F.obj d) (F.obj d') (F.obj d₀) :=
  (coYonedaCowedge d₀ F).condition d d'

/-- Co-Yoneda, with the cowedge given by its data: vertex `F d₀`, legs the action of `F`, and
the full cowedge condition over every `D(d, d')`; this cowedge is universal. Defect caught: a
cowedge condition weakened (e.g. imposed only on the endomorphism objects `D(d, d)`) or dropped.
Catalogue: ht-def-functor-tensor-product-coend. -/
theorem coYoneda_mk_isUniversal (d₀ : D) (F : EnrichedFunctor (Type v) D M) :
    (EnrichedCowedge.mk (G := representable d₀) (F := F) (F.obj d₀) (fun d => F.map d d₀)
      (coYoneda_condition d₀ F)).IsUniversal :=
  coYonedaCowedge_isUniversal d₀ F

end CoYoneda

/-- The ordinal `[1] = {0 < 1}` (the walking arrow) as a `Set`-category. -/
instance enrichedCategoryFinTwo_prep : EnrichedCategory (Type) (Fin 2) :=
  enrichedCategoryTypeOfCategory (Fin 2)

/-- The ordinal `[2] = {0 < 1 < 2}` as a `Set`-category. -/
instance enrichedCategoryFinThree_prep : EnrichedCategory (Type) (Fin 3) :=
  enrichedCategoryTypeOfCategory (Fin 3)

end PrepWitness

open PrepWitness in
/-- Witness: `M^D` over `V = Set` for the walking arrow `D = [1]` and `M = [2]`: the
`Set`-category of functors `[1] ⥤ [2]` (arrows of `[2]`), hom-sets the natural transformations.
Catalogue: ht-con-enriched-functor-category. -/
noncomputable def fnCat_prepWitness : EnrichedFunctorCategory (Type) (Fin 2) (Fin 3) :=
  enrichedFunctorCategoryType

open PrepWitness in
/-- Witness: the co-Yoneda cowedge `[2](-, 1) → [2](-, 1)` over `V = Set`, for `F` the identity
of `[2]`. Catalogue: ht-def-functor-tensor-product-coend. -/
def coYoneda_prepWitness :
    EnrichedCowedge (representable (1 : Fin 3)) (EnrichedFunctor.id (Type) (Fin 3)) :=
  coYonedaCowedge 1 (EnrichedFunctor.id (Type) (Fin 3))

open PrepWitness in
/-- Witness: the coend `[2](-, 1) ⊗_{[2]} id ≅ 1` over `V = Set` exists (co-Yoneda).
Catalogue: ht-def-functor-tensor-product-coend. -/
theorem hasCoend_prepWitness :
    HasEnrichedCoend (representable (1 : Fin 3)) (EnrichedFunctor.id (Type) (Fin 3)) :=
  hasEnrichedCoend_coYoneda 1 _

end CategoryTheory.EnrichedSanity

open CategoryTheory MonoidalCategory Opposite
open scoped MonoidalClosed

namespace EnrichedFunctorCategoryModels

universe vE uE

open CategoryTheory.EnrichedSanity.PrepWitness

section CoYonedaGeneral

variable {D : Type vE} [EnrichedCategory (Type vE) D] {M : Type uE} [EnrichedCategory (Type vE) M]

/-- Left unit law in a `Set`-category (any universe of objects), in `eComp` form. -/
theorem eComp_eId_left {N : Type uE} [EnrichedCategory (Type vE) N] {a b : N}
    (f : a ⟶[Type vE] b) : eComp (Type vE) a a b (eId (Type vE) a PUnit.unit, f) = f :=
  @Category.id_comp N (categoryOfEnrichedCategoryType N) a b f

/-- Right unit law in a `Set`-category (any universe of objects), in `eComp` form. -/
theorem eComp_eId_right {N : Type uE} [EnrichedCategory (Type vE) N] {a b : N}
    (f : a ⟶[Type vE] b) : eComp (Type vE) a b b (f, eId (Type vE) b PUnit.unit) = f :=
  @Category.comp_id N (categoryOfEnrichedCategoryType N) a b f

/-- The co-Yoneda `V`-cowedge from `D(-, d₀)` and `F : D ⇒ M` to `F d₀`, legs the action of
`F` on morphisms; `M` is any `Set`-category, possibly large (e.g. `Set` itself). -/
def coYonedaCowedge (d₀ : D) (F : EnrichedFunctor (Type vE) D M) :
    EnrichedCowedge (representable d₀) F where
  pt := F.obj d₀
  ι d := F.map d d₀
  condition d d' := by
    ext ⟨f, x⟩
    exact ConcreteCategory.congr_hom (F.map_comp d d' d₀) ⟨f, x⟩

/-- Co-Yoneda (`D(-, d₀) ⊗_D F ≅ F d₀`): the cowedge `D(d, d₀) → M(Fd, Fd₀)` is universal. -/
theorem coYonedaCowedge_isUniversal (d₀ : D) (F : EnrichedFunctor (Type vE) D M) :
    (coYonedaCowedge d₀ F).IsUniversal := by
  refine EnrichedCowedge.isUniversal_of_type _ fun c' => ?_
  refine ⟨↾fun _ => c'.ι d₀ (eId (Type vE) d₀ PUnit.unit), fun d => ?_, fun g hg => ?_⟩
  · ext x
    have h :=
      ConcreteCategory.congr_hom (c'.condition d d₀) ⟨x, eId (Type vE) d₀ PUnit.unit⟩
    exact ((congrArg (fun y => c'.ι d y)
      (eComp_eId_right (N := D) (a := d) (b := d₀) x)).symm.trans h).symm
  · ext ⟨⟩
    have h := ConcreteCategory.congr_hom (hg d₀) (eId (Type vE) d₀ PUnit.unit)
    have hid := ConcreteCategory.congr_hom (F.map_id d₀) PUnit.unit
    change eComp (Type vE) _ _ _
      (F.map d₀ d₀ (eId (Type vE) d₀ PUnit.unit), g PUnit.unit) = _ at h
    change F.map d₀ d₀ (eId (Type vE) d₀ PUnit.unit) =
      eId (Type vE) (F.obj d₀) PUnit.unit at hid
    rw [hid] at h
    exact (eComp_eId_left (N := M) (a := F.obj d₀) (b := c'.pt) (g PUnit.unit)).symm.trans h

/-- Associativity of composition in a `Set`-category (any universe of objects), `eComp` form. -/
theorem eComp_assoc {N : Type uE} [EnrichedCategory (Type vE) N] {a b c d : N}
    (f : a ⟶[Type vE] b) (g : b ⟶[Type vE] c) (h : c ⟶[Type vE] d) :
    eComp (Type vE) a b d (f, eComp (Type vE) b c d (g, h)) =
      eComp (Type vE) a c d (eComp (Type vE) a b c (f, g), h) :=
  (@Category.assoc N (categoryOfEnrichedCategoryType N) a b c d f g h).symm

/-- The factorisation condition of a universal cowedge, read on elements. -/
theorem factor_apply {G : EnrichedFunctor (Type vE) Dᵒᵖ (Type vE)}
    {F : EnrichedFunctor (Type vE) D M}
    {c c' : EnrichedCowedge G F} {g : 𝟙_ (Type vE) ⟶ (c.pt ⟶[Type vE] c'.pt)} {d : D}
    (h : c.ι d ≫ (ρ_ _).inv ≫ _ ◁ g ≫ eComp (Type vE) (F.obj d) c.pt c'.pt = c'.ι d)
    (x : G.obj (op d)) :
    eComp (Type vE) (F.obj d) c.pt c'.pt (c.ι d x, g PUnit.unit) = c'.ι d x :=
  ConcreteCategory.congr_hom h x

/-- Two universal `Set`-cowedges have vertices isomorphic in the underlying category of `M`:
points `c.pt → c'.pt` and back composing to the identities. -/
theorem isUniversal_pt_iso {G : EnrichedFunctor (Type vE) Dᵒᵖ (Type vE)}
    {F : EnrichedFunctor (Type vE) D M} {c c' : EnrichedCowedge G F} (hc : c.IsUniversal)
    (hc' : c'.IsUniversal) : ∃ (f : c.pt ⟶[Type vE] c'.pt) (f' : c'.pt ⟶[Type vE] c.pt),
      eComp (Type vE) c.pt c'.pt c.pt (f, f') = eId (Type vE) c.pt PUnit.unit ∧
      eComp (Type vE) c'.pt c.pt c'.pt (f', f) = eId (Type vE) c'.pt PUnit.unit := by
  obtain ⟨g, hg, -⟩ := hc.underlying c'
  obtain ⟨g', hg', -⟩ := hc'.underlying c
  refine ⟨g PUnit.unit, g' PUnit.unit, ?_, ?_⟩
  · have := CategoryTheory.EnrichedSanity.isUniversal_endo_eq_eId hc
      (↾fun _ => eComp (Type vE) c.pt c'.pt c.pt (g PUnit.unit, g' PUnit.unit)) fun d => by
        ext x
        change eComp (Type vE) _ _ _ (c.ι d x, eComp (Type vE) _ _ _ _) = c.ι d x
        rw [eComp_assoc, factor_apply (hg d), factor_apply (hg' d)]
    exact congrArg (fun k => k PUnit.unit) (congrArg ConcreteCategory.hom this)
  · have := CategoryTheory.EnrichedSanity.isUniversal_endo_eq_eId hc'
      (↾fun _ => eComp (Type vE) c'.pt c.pt c'.pt (g' PUnit.unit, g PUnit.unit)) fun d => by
        ext x
        change eComp (Type vE) _ _ _ (c'.ι d x, eComp (Type vE) _ _ _ _) = c'.ι d x
        rw [eComp_assoc, factor_apply (hg' d), factor_apply (hg d)]
    exact congrArg (fun k => k PUnit.unit) (congrArg ConcreteCategory.hom this)

/-- Two universal `Set`-cowedges have isomorphic vertices, by an isomorphism carrying the legs of
the first to the legs of the second. -/
theorem isUniversal_pt_iso_legs {G : EnrichedFunctor (Type vE) Dᵒᵖ (Type vE)}
    {F : EnrichedFunctor (Type vE) D M} {c c' : EnrichedCowedge G F} (hc : c.IsUniversal)
    (hc' : c'.IsUniversal) : ∃ (f : c.pt ⟶[Type vE] c'.pt) (f' : c'.pt ⟶[Type vE] c.pt),
      eComp (Type vE) c.pt c'.pt c.pt (f, f') = eId (Type vE) c.pt PUnit.unit ∧
      eComp (Type vE) c'.pt c.pt c'.pt (f', f) = eId (Type vE) c'.pt PUnit.unit ∧
      ∀ (d : D) (x : G.obj (op d)),
        eComp (Type vE) (F.obj d) c.pt c'.pt (c.ι d x, f) = c'.ι d x := by
  obtain ⟨g, hg, -⟩ := hc.underlying c'
  obtain ⟨g', hg', -⟩ := hc'.underlying c
  refine ⟨g PUnit.unit, g' PUnit.unit, ?_, ?_, fun d x => factor_apply (hg d) x⟩
  · have := CategoryTheory.EnrichedSanity.isUniversal_endo_eq_eId hc
      (↾fun _ => eComp (Type vE) c.pt c'.pt c.pt (g PUnit.unit, g' PUnit.unit)) fun d => by
        ext x
        change eComp (Type vE) _ _ _ (c.ι d x, eComp (Type vE) _ _ _ _) = c.ι d x
        rw [eComp_assoc, factor_apply (hg d), factor_apply (hg' d)]
    exact congrArg (fun k => k PUnit.unit) (congrArg ConcreteCategory.hom this)
  · have := CategoryTheory.EnrichedSanity.isUniversal_endo_eq_eId hc'
      (↾fun _ => eComp (Type vE) c'.pt c.pt c'.pt (g' PUnit.unit, g PUnit.unit)) fun d => by
        ext x
        change eComp (Type vE) _ _ _ (c'.ι d x, eComp (Type vE) _ _ _ _) = c'.ι d x
        rw [eComp_assoc, factor_apply (hg' d), factor_apply (hg d)]
    exact congrArg (fun k => k PUnit.unit) (congrArg ConcreteCategory.hom this)

end CoYonedaGeneral

section Arrow

/-- The arrow of sets `Fin 2 ↪ Fin 3` (the inclusion `castLE`) as a `Set`-functor from the
walking arrow `[1] = {0 < 1}` to `Set`: `i ↦ Fin (i + 2)`. -/
def arrowFunctor : EnrichedFunctor (Type) (Fin 2) (Type) where
  obj i := Fin (i.val + 2)
  map x y := ↾fun f => (↾fun a => Fin.castLE (by have := f.le; omega) a :
    Fin (x.val + 2) ⟶ Fin (y.val + 2))
  map_id x := by
    ext ⟨⟩
    rfl
  map_comp x y z := by
    ext ⟨f, g⟩
    rfl

/-- The co-Yoneda coend over the walking arrow with values in sets: the coend
`[1](-, 0) ⊗_{[1]} F` of the representable at `0` against the arrow of sets
`F = (Fin 2 ↪ Fin 3)` exists, with vertex the value `F 0 = Fin 2` and legs the action of `F`.
The example (the walking arrow, `Fin 2 ↪ Fin 3`, `V = Set`) is a case of the coend
`D(−, d) ⊗_D F` of Riehl, Categorical homotopy theory, Example 7.6.2 (p. 90, pdf p. 106), the
first of the isomorphisms stated there being `D(−, d) ⊗_D F ≅ Fd`. -/
theorem coYonedaArrow : HasEnrichedCoend (representable (0 : Fin 2)) arrowFunctor :=
  ⟨⟨coYonedaCowedge 0 arrowFunctor, coYonedaCowedge_isUniversal 0 arrowFunctor⟩⟩

attribute [local instance] coYonedaArrow

/-- The first statement about `G ⊗_D F` (co-Yoneda, `D(-, d) ⊗_D F ≅ Fd`), at the witness: the
coend `[1](-, 0) ⊗_{[1]} F` is the value `F 0`, as sets. -/
theorem coYonedaArrow_first :
    Nonempty (enrichedCoend (representable (0 : Fin 2)) arrowFunctor ≃ arrowFunctor.obj 0) := by
  have hc : (enrichedCoendCowedge (representable (0 : Fin 2)) arrowFunctor).IsUniversal :=
    coYonedaArrow.exists_isUniversal.choose_spec
  obtain ⟨f, f', h, h'⟩ := isUniversal_pt_iso hc (coYonedaCowedge_isUniversal 0 arrowFunctor)
  let u : enrichedCoend (representable (0 : Fin 2)) arrowFunctor ⟶ arrowFunctor.obj 0 := f
  let u' : arrowFunctor.obj 0 ⟶ enrichedCoend (representable (0 : Fin 2)) arrowFunctor := f'
  have hu : u ≫ u' = 𝟙 _ := h
  have hu' : u' ≫ u = 𝟙 _ := h'
  exact ⟨⟨u, u', fun x => ConcreteCategory.congr_hom hu x,
    fun y => ConcreteCategory.congr_hom hu' y⟩⟩

/-- The first statement (co-Yoneda) at the witness, with the cowedge written out: the
cowedge with vertex `F 0` and legs `F.map d 0 : [1](d, 0) → Set(Fd, F0)` is universal. -/
theorem coYonedaArrow_first_isUniversal :
    (coYonedaCowedge (0 : Fin 2) arrowFunctor).IsUniversal ∧
      (coYonedaCowedge (0 : Fin 2) arrowFunctor).pt = Fin 2 :=
  ⟨coYonedaCowedge_isUniversal 0 arrowFunctor, rfl⟩

/-- Separation: the weight `[1](-, 0)` is not constant: `[1](0, 0)` is inhabited, `[1](1, 0)`
is empty. -/
theorem coYonedaArrow_sep_weight :
    Nonempty ((representable (0 : Fin 2)).obj (op 0)) ∧
      IsEmpty ((representable (0 : Fin 2)).obj (op 1)) :=
  ⟨⟨eId (Type) (0 : Fin 2) PUnit.unit⟩, ⟨fun f => absurd f.le (by decide)⟩⟩

/-- Separation: the coend has exactly two elements (in particular it is not the initial object,
the coend over the empty category). -/
theorem coYonedaArrow_sep_card :
    Nat.card (enrichedCoend (representable (0 : Fin 2)) arrowFunctor) = 2 := by
  obtain ⟨e⟩ := coYonedaArrow_first
  rw [Nat.card_congr e]
  change Nat.card (Fin 2) = 2
  simp

/-- Separation: the coend is not the value `F 1 = Fin 3` at the terminal object (which is the
coend `[1](-, 1) ⊗_{[1]} F`, see `coYonedaArrowOne_first`), so the weight cuts the diagram down. -/
theorem coYonedaArrow_sep_not_colim :
    ¬ Nonempty
      (enrichedCoend (representable (0 : Fin 2)) arrowFunctor ≃ arrowFunctor.obj 1) := by
  rintro ⟨e⟩
  have h := Nat.card_congr e
  rw [coYonedaArrow_sep_card] at h
  change 2 = Nat.card (Fin 3) at h
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega

/-- Separation: the arrow of sets `F(0 → 1) : Fin 2 → Fin 3` is not surjective, so `F` is not
a constant or invertible diagram. -/
theorem coYonedaArrow_sep_arrow :
    ¬ Function.Surjective (ConcreteCategory.hom (C := Type)
      (arrowFunctor.map 0 1 (homOfLE (by decide) : (0 : Fin 2) ⟶ 1) :
        arrowFunctor.obj 0 ⟶ arrowFunctor.obj 1)) := by
  intro h
  obtain ⟨a, ha⟩ := h (Fin.last 2 : Fin (2 + 1))
  have : a.val = 2 := congrArg Fin.val ha
  exact absurd a.isLt (by change ¬ a.val < 2; omega)

end Arrow

section ArrowOne

/-- The co-Yoneda coend over the walking arrow with values in sets, at the target: the coend
`[1](-, 1) ⊗_{[1]} F` of the representable at `1` against the arrow of sets
`F = (Fin 2 ↪ Fin 3)` exists, with vertex the value `F 1 = Fin 3` and legs the action of `F`;
both objects and the arrow `0 → 1` enter, the leg at `0` being `F(0 → 1)`.
The example (the walking arrow, `Fin 2 ↪ Fin 3`, `V = Set`) is a case of the coend
`D(−, d) ⊗_D F` of Riehl, Categorical homotopy theory, Example 7.6.2 (p. 90, pdf p. 106), the
first of the isomorphisms stated there being `D(−, d) ⊗_D F ≅ Fd`. -/
theorem coYonedaArrowOne : HasEnrichedCoend (representable (1 : Fin 2)) arrowFunctor :=
  ⟨⟨coYonedaCowedge 1 arrowFunctor, coYonedaCowedge_isUniversal 1 arrowFunctor⟩⟩

attribute [local instance] coYonedaArrowOne

/-- A point of the internal hom `Set(X, Y)` of the self-enrichment, read as a function. -/
def homFun {X Y : Type} (f : EnrichedCategory.Hom (V := Type) X Y) : X → Y :=
  ConcreteCategory.hom (show X ⟶ Y from f)

/-- The arrow `0 → 1` of the walking arrow `[1]`, an element of `[1](0, 1)`. -/
def arrowZeroOne : (representable (1 : Fin 2)).obj (op 0) :=
  (homOfLE (by decide) : (0 : Fin 2) ⟶ 1)

/-- The first statement about `G ⊗_D F` (co-Yoneda, `D(-, d) ⊗_D F ≅ Fd`), at the witness: the
coend `[1](-, 1) ⊗_{[1]} F` is the value `F 1`, by a bijection carrying the leg of the coend at
`f : d → 1` to the action `F f : F d → F 1`. -/
theorem coYonedaArrowOne_first :
    ∃ e : enrichedCoend (representable (1 : Fin 2)) arrowFunctor ≃ arrowFunctor.obj 1,
      ∀ (d : Fin 2) (f : (representable (1 : Fin 2)).obj (op d)) (x : arrowFunctor.obj d),
        e (homFun ((enrichedCoendCowedge (representable (1 : Fin 2)) arrowFunctor).ι d f) x) =
          homFun (arrowFunctor.map d 1 f) x := by
  have hc : (enrichedCoendCowedge (representable (1 : Fin 2)) arrowFunctor).IsUniversal :=
    coYonedaArrowOne.exists_isUniversal.choose_spec
  obtain ⟨f, f', h, h', hl⟩ :=
    isUniversal_pt_iso_legs hc (coYonedaCowedge_isUniversal 1 arrowFunctor)
  let u : enrichedCoend (representable (1 : Fin 2)) arrowFunctor ⟶ arrowFunctor.obj 1 := f
  let u' : arrowFunctor.obj 1 ⟶ enrichedCoend (representable (1 : Fin 2)) arrowFunctor := f'
  have hu : u ≫ u' = 𝟙 _ := h
  have hu' : u' ≫ u = 𝟙 _ := h'
  refine ⟨⟨u, u', fun x => ConcreteCategory.congr_hom hu x,
    fun y => ConcreteCategory.congr_hom hu' y⟩, fun d g x => ?_⟩
  exact congrArg (fun k => homFun k x) (hl d g)

/-- The first statement at the witness, with the cowedge written out: the cowedge with vertex
`F 1` and legs `F.map d 1 : [1](d, 1) → Set(Fd, F1)` is universal. -/
theorem coYonedaArrowOne_first_isUniversal :
    (coYonedaCowedge (1 : Fin 2) arrowFunctor).IsUniversal ∧
      (coYonedaCowedge (1 : Fin 2) arrowFunctor).pt = Fin 3 :=
  ⟨coYonedaCowedge_isUniversal 1 arrowFunctor, rfl⟩

/-- Separation: the weight `[1](-, 1)` is inhabited at both objects, at `0` by the arrow `0 → 1`,
so every object and the arrow of `[1]` enter the coend. -/
theorem coYonedaArrowOne_sep_weight :
    Nonempty ((representable (1 : Fin 2)).obj (op 0)) ∧
      Nonempty ((representable (1 : Fin 2)).obj (op 1)) :=
  ⟨⟨arrowZeroOne⟩, ⟨eId (Type) (1 : Fin 2) PUnit.unit⟩⟩

/-- Separation: the coend `[1](-, 1) ⊗_{[1]} F` has exactly three elements. -/
theorem coYonedaArrowOne_sep_card :
    Nat.card (enrichedCoend (representable (1 : Fin 2)) arrowFunctor) = 3 := by
  obtain ⟨e, -⟩ := coYonedaArrowOne_first
  rw [Nat.card_congr e]
  change Nat.card (Fin 3) = 3
  simp

/-- Separation: the arrow `0 → 1` glues in the coend: for `x ∈ F 0`, the class of `(0 → 1, x)`
is the class of `(id₁, F(0 → 1) x)`. -/
theorem coYonedaArrowOne_sep_glue (x : arrowFunctor.obj 0) :
    homFun ((enrichedCoendCowedge (representable (1 : Fin 2)) arrowFunctor).ι 0 arrowZeroOne) x =
      homFun ((enrichedCoendCowedge (representable (1 : Fin 2)) arrowFunctor).ι 1
          (eId (Type) (1 : Fin 2) PUnit.unit)) (homFun (arrowFunctor.map 0 1 arrowZeroOne) x) := by
  obtain ⟨e, he⟩ := coYonedaArrowOne_first
  apply e.injective
  refine (he 0 _ x).trans ?_
  refine Eq.trans ?_ (he 1 _ _).symm
  rfl

/-- Separation: the coend is not the value `F 0 = Fin 2` (the coend over the full subcategory
`{0}`), so the object `1` contributes. -/
theorem coYonedaArrowOne_sep_not_value_zero :
    ¬ Nonempty
      (enrichedCoend (representable (1 : Fin 2)) arrowFunctor ≃ arrowFunctor.obj 0) := by
  rintro ⟨e⟩
  have h := Nat.card_congr e
  rw [coYonedaArrowOne_sep_card] at h
  change 3 = Nat.card (Fin 2) at h
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega

/-- Separation: the coend is not the sum `F 0 ⊔ F 1` (the coend over the discrete category on
`{0, 1}`), so the arrow `0 → 1` genuinely identifies elements. -/
theorem coYonedaArrowOne_sep_not_sum :
    ¬ Nonempty (enrichedCoend (representable (1 : Fin 2)) arrowFunctor ≃
      (arrowFunctor.obj 0 ⊕ arrowFunctor.obj 1)) := by
  rintro ⟨e⟩
  have h := Nat.card_congr e
  rw [coYonedaArrowOne_sep_card] at h
  change 3 = Nat.card (Fin 2 ⊕ Fin 3) at h
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- Separation: the leg of the coend at the arrow `0 → 1` is not surjective, so the value
`F 1` is not reached from `F 0` alone. -/
theorem coYonedaArrowOne_sep_leg_not_surj :
    ¬ Function.Surjective
      (homFun ((enrichedCoendCowedge (representable (1 : Fin 2)) arrowFunctor).ι 0 arrowZeroOne)) :=
      by
  intro hs
  obtain ⟨e, he⟩ := coYonedaArrowOne_first
  obtain ⟨a, ha⟩ := hs (e.symm (Fin.last 2 : Fin (2 + 1)))
  have h2 := (he 0 arrowZeroOne a).symm.trans ((congrArg e ha).trans (e.apply_symm_apply _))
  have : a.val = 2 := congrArg Fin.val h2
  exact absurd a.isLt (by change ¬ a.val < 2; omega)

end ArrowOne

end EnrichedFunctorCategoryModels

namespace CategoryTheory.EnrichedSanity

section UnitNotGenerating

open scoped MonoidalClosed

/-- Two maps of `Discrete Bool ⥤ Type` into an object whose values have at most one element are
equal. -/
theorem pairType_hom_ext {P Q : Discrete Bool ⥤ Type}
    (hQ : ∀ i (x y : Q.obj i), x = y) (f g : P ⟶ Q) : f = g := by
  ext i x
  exact hQ i _ _

/-- Maps of `Discrete Bool ⥤ Type` into the unit `𝟙 = (1, 1)` are equal. Ours. -/
theorem pairType_hom_ext_unit {P : Discrete Bool ⥤ Type} (f g : P ⟶ 𝟙_ _) : f = g :=
  pairType_hom_ext (Q := 𝟙_ _) (fun _ _ _ => rfl) f g

/-- Maps of `Discrete Bool ⥤ Type` into a constant proposition `(p, p)` are equal. -/
theorem pairType_hom_ext_const {P : Discrete Bool ⥤ Type} {p : Prop}
    (f g : P ⟶ (Functor.const _).obj (PLift p)) : f = g :=
  pairType_hom_ext (Q := (Functor.const _).obj (PLift p))
    (fun _ x y => congrArg PLift.up (Subsingleton.elim x.down y.down)) f g

/-- The weight value `(1, ∅)` of `Type × Type`: it has no point `𝟙 → (1, ∅)`. Ours. -/
abbrev pairWeightObj : Discrete Bool ⥤ Type := Discrete.functor fun i => cond i PUnit PEmpty

/-- The unit `V`-category over `Type × Type`: one object `⋆` with `D(⋆, ⋆) = 𝟙`. Ours. -/
instance pairUnitCat : EnrichedCategory (Discrete Bool ⥤ Type) Unit where
  Hom _ _ := 𝟙_ _
  id _ := 𝟙 _
  comp _ _ _ := (λ_ _).hom
  id_comp _ _ := pairType_hom_ext_unit _ _
  comp_id _ _ := pairType_hom_ext_unit _ _
  assoc _ _ _ _ := pairType_hom_ext_unit _ _

/-- The discrete `V`-category on `Bool` over `Type × Type`: `M(a, b) = (a = b, a = b)`, so
`M(a, a) = 𝟙` and `M(false, true) = (∅, ∅)`. Ours. -/
instance pairDiscreteCat : EnrichedCategory (Discrete Bool ⥤ Type) Bool where
  Hom a b := (Functor.const _).obj (PLift (a = b))
  id _ := { app := fun _ => ↾fun _ => ⟨rfl⟩ }
  comp _ _ _ := { app := fun _ => ↾fun p => ⟨p.1.down.trans p.2.down⟩ }
  id_comp _ _ := pairType_hom_ext_const _ _
  comp_id _ _ := pairType_hom_ext_const _ _
  assoc _ _ _ _ := pairType_hom_ext_const _ _

/-- The weight `⋆ ↦ (1, ∅)` on the unit `V`-category, acting by the identity of the internal hom.
Ours. -/
noncomputable def pairWeight :
    EnrichedFunctor (Discrete Bool ⥤ Type) Unitᵒᵖ (Discrete Bool ⥤ Type) where
  obj _ := pairWeightObj
  map _ _ := eId _ pairWeightObj
  map_id _ := Category.id_comp _
  map_comp _ _ _ := by
    have h := e_comp_id (Discrete Bool ⥤ Type) pairWeightObj pairWeightObj
    rw [Iso.inv_comp_eq, Category.comp_id] at h
    rw [tensorHom_def, Category.assoc, h]
    change ((β_ _ _).hom ≫ (λ_ _).hom) ≫ _ = eId _ pairWeightObj ▷ 𝟙_ _ ≫ (ρ_ _).hom
    rw [braiding_leftUnitor, rightUnitor_naturality]

/-- The diagram `⋆ ↦ false` into the discrete `V`-category on `Bool`. Ours. -/
def pairDiagram : EnrichedFunctor (Discrete Bool ⥤ Type) Unit Bool where
  obj _ := false
  map _ _ := { app := fun _ => ↾fun _ => ⟨rfl⟩ }
  map_id _ := pairType_hom_ext_const _ _
  map_comp _ _ _ := pairType_hom_ext_const _ _

/-- The cowedge with vertex `false` and its only leg `(1, ∅) → M(false, false) = 𝟙`. Ours. -/
def pairCowedge : EnrichedCowedge pairWeight pairDiagram where
  pt := false
  ι _ := { app := fun _ => ↾fun _ => ⟨rfl⟩ }
  condition _ _ := pairType_hom_ext_const _ _

/-- Over `V = Type × Type`, whose unit does not generate, a `V`-cowedge over a nonempty `D` can
be universal in the underlying category of `M` (every `V`-cowedge factors through it by a unique
point `𝟙 → M(pt, pt')`, the form of `EnrichedCowedge.IsUniversal.underlying`) without being
universal. In the model, `D` has one object, the weight is `(1, ∅)`, `M` is the discrete
`V`-category on `Bool` and the vertex is `false`. Every `V`-cowedge has vertex `false`, because
its leg gives `false = pt'`. At `m = true` and `A = (∅, 1)`, the only `A`-parametrized cowedge
`(1, ∅) ⊗ A = (∅, ∅) → M(false, true)` has no factorisation `A → M(false, true) = (∅, ∅)`.
Defect caught: universality tested at `A = 𝟙_ V` alone. The model is ours.
Original citation: Riehl, Categorical Homotopy Theory, Definition 7.4.1.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Kelly, Schmitt, Notes on enriched categories with colimits of some class, arXiv:math/0501383, §2,
(2.2); Riehl, Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.11.
Catalogue: ht-def-functor-tensor-product-coend. -/
theorem exists_underlying_not_isUniversal_pairType :
    ∃ (D : Type) (_ : EnrichedCategory (Discrete Bool ⥤ Type) D) (M : Type)
      (_ : EnrichedCategory (Discrete Bool ⥤ Type) M)
      (G : EnrichedFunctor (Discrete Bool ⥤ Type) Dᵒᵖ (Discrete Bool ⥤ Type))
      (F : EnrichedFunctor (Discrete Bool ⥤ Type) D M) (c : EnrichedCowedge G F),
      Nonempty D ∧
      (∀ c' : EnrichedCowedge G F,
        ∃! g : 𝟙_ (Discrete Bool ⥤ Type) ⟶ (c.pt ⟶[Discrete Bool ⥤ Type] c'.pt), ∀ d : D,
          c.ι d ≫ (ρ_ _).inv ≫ _ ◁ g ≫ eComp (Discrete Bool ⥤ Type) (F.obj d) c.pt c'.pt =
            c'.ι d) ∧
      ¬ c.IsUniversal := by
  refine ⟨Unit, pairUnitCat, Bool, pairDiscreteCat, pairWeight, pairDiagram, pairCowedge, ⟨()⟩,
    fun c' => ?_, fun h => ?_⟩
  · have hpt : false = c'.pt := ((c'.ι ()).app ⟨true⟩ PUnit.unit).down
    exact ⟨Discrete.natTrans fun _ => ↾fun _ => ⟨hpt⟩, fun _ => pairType_hom_ext_const _ _,
      fun _ _ => pairType_hom_ext_const _ _⟩
  · obtain ⟨g, -, -⟩ := h true (Discrete.functor fun i => cond i PEmpty PUnit)
      (fun _ => Discrete.natTrans fun ⟨b⟩ => ↾fun p => by
        cases b
        · exact PEmpty.elim p.1
        · exact PEmpty.elim p.2)
      fun _ _ => pairType_hom_ext_const _ _
    exact Bool.false_ne_true (g.app ⟨false⟩ PUnit.unit).down

end UnitNotGenerating

section BraidingSide

open scoped MonoidalClosed
open BraidLine

/-- The integers of the hom-objects of a two-object `BraidLine`-category on `Bool`:
`D(false, true) = 1`, `D(true, false) = -2`, `D(b, b) = 0`. Ours. -/
def braidTwoVal : Bool → Bool → ℤ
  | false, true => 1
  | true, false => -2
  | _, _ => 0

/-- The two-object `BraidLine`-category on `Bool` with hom-objects `braidTwoVal`; identities
and composition carry the label `0`. Ours. -/
abbrev braidTwoCat : EnrichedCategory BraidLine Bool where
  Hom a b := ⟨braidTwoVal a b⟩
  id a := ofLE (by show (0 : ℤ) ≤ braidTwoVal a a; cases a <;> decide)
  comp a b c := ofLE (by
    show braidTwoVal a b + braidTwoVal b c ≤ braidTwoVal a c
    cases a <;> cases b <;> cases c <;> decide)
  id_comp a b := hom_ext (by simp only [lab_comp]; split_ifs <;> rfl)
  comp_id a b := hom_ext (by simp only [lab_comp]; split_ifs <;> rfl)
  assoc a b c d := hom_ext (by simp only [lab_comp]; split_ifs <;> rfl)

attribute [local instance] braidTwoCat

/-- The values of the weight: `G false = 2`, `G true = 1`. Ours. -/
def braidWeightVal : Bool → ℤ
  | false => 2
  | true => 1

/-- The weight `Boolᵒᵖ ⇒ BraidLine`, `b ↦ braidWeightVal b`, all actions with label `0`. Ours. -/
def braidWeight : EnrichedFunctor BraidLine Boolᵒᵖ BraidLine where
  obj x := ⟨braidWeightVal x.unop⟩
  map x y := ofLE (by
    show braidTwoVal y.unop x.unop ≤ braidWeightVal y.unop - braidWeightVal x.unop
    cases x with | op x => cases y with | op y => cases x <;> cases y <;> decide)
  map_id x := hom_ext (by
    cases x with | op x => cases x <;> rfl)
  map_comp x y z := hom_ext (by
    cases x with | op x => cases y with | op y => cases z with | op z =>
      cases x <;> cases y <;> cases z <;> rfl)

/-- The values of the diagram: `F false = 0`, `F true = 1`. Ours. -/
def braidDiagramVal : Bool → ℤ
  | false => 0
  | true => 1

/-- The labels of the diagram's actions: `-1` on `D(false, true)`, `0` otherwise. Ours. -/
def braidDiagramLab : Bool → Bool → ℤ
  | false, true => -1
  | _, _ => 0

/-- The diagram `Bool ⇒ BraidLine`, `b ↦ braidDiagramVal b`, acting on `D(false, true)` with
label `-1`. Ours. -/
def braidDiagram : EnrichedFunctor BraidLine Bool BraidLine where
  obj x := ⟨braidDiagramVal x⟩
  map x y := (⟨by
      show braidTwoVal x y ≤ braidDiagramVal y - braidDiagramVal x
      cases x <;> cases y <;> decide,
    braidDiagramLab x y, by
      intro h
      change braidTwoVal x y < braidDiagramVal y - braidDiagramVal x at h
      revert h
      cases x <;> cases y <;> decide⟩ : Hom _ _)
  map_id x := hom_ext (by cases x <;> rfl)
  map_comp x y z := hom_ext (by cases x <;> cases y <;> cases z <;> rfl)

/-- A `V`-cowedge from `braidWeight` and `braidDiagram` to the object `2`, legs with label `0`.
At `d = false`, `d' = true` its condition reads `-1 = -1`: the inverse braiding of `G true = 1`
with `[G true, G false] = 1` has label `-1`, and so has the action of the diagram. Ours. -/
def braidCowedge : EnrichedCowedge braidWeight braidDiagram where
  pt := ⟨2⟩
  ι d := ofLE (by show braidWeightVal d ≤ 2 - braidDiagramVal d; cases d <;> decide)
  condition d d' := hom_ext (by cases d <;> cases d' <;> rfl)

/-- Over a braided closed base that is not symmetric, there is a `V`-cowedge whose legs do not
satisfy the cowedge condition written with the braiding `(β_ _ _).hom` in place of the inverse.
In the model (`BraidLine`, objects integers, braiding label `a * b`), `D` has two objects with
`D(false, true) = 1`, the weight is `(2, 1)`, the diagram `(0, 1)` into `V` itself, and the
vertex is `2`; at `x = false`, `y = true` the composite through the braiding has label `1` and
the other side label `-1`. -/
theorem exists_cowedge_not_forwardBraiding :
    ∃ (V : Type) (_ : Category.{0} V) (_ : MonoidalCategory V) (_ : BraidedCategory V)
      (_ : MonoidalClosed V) (D : Type) (_ : EnrichedCategory V D) (M : Type)
      (_ : EnrichedCategory V M) (W : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M)
      (c : EnrichedCowedge W F) (x y : D),
      W.map (op y) (op x) ▷ W.obj (op y) ≫ (β_ _ _).hom ≫
          (ihom.ev (W.obj (op y))).app (W.obj (op x)) ≫ c.ι x ≠
        (F.map x y ⊗ₘ c.ι y) ≫ eComp V (F.obj x) (F.obj y) c.pt := by
  refine ⟨BraidLine, inferInstance, inferInstance, inferInstance, inferInstance, Bool,
    braidTwoCat, BraidLine, inferInstance, braidWeight, braidDiagram, braidCowedge, false, true,
    fun h => absurd (congrArg lab h) (by decide)⟩

/-- For every braided closed base the action of `D` on a weight is associative: acting by
`D(d', d'')` and then by `D(d, d')` is acting by their composite in `D`. -/
theorem contraAction_assoc {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    [MonoidalClosed V] {D : Type u₂} [EnrichedCategory V D] (G : EnrichedFunctor V Dᵒᵖ V)
    (d d' d'' : D) :
    (d ⟶[V] d') ◁ G.contraAction d' d'' ≫ G.contraAction d d' =
      (α_ _ _ _).inv ≫ eComp V d d' d'' ▷ G.obj (op d'') ≫ G.contraAction d d'' := by
  let R (x y : D) : G.obj (op y) ⊗ (x ⟶[V] y) ⟶ G.obj (op x) :=
    MonoidalClosed.uncurry (G.map (op y) (op x))
  have hL : ∀ x y : D, G.contraAction x y = (β_ (G.obj (op y)) (x ⟶[V] y)).inv ≫ R x y := by
    intro x y
    rw [EnrichedFunctor.contraAction]
    simp only [R, MonoidalClosed.uncurry_eq]
    exact BraidedCategory.braiding_inv_naturality_left_assoc _ _ _
  have hR : G.obj (op d'') ◁ ((β_ (d' ⟶[V] d'') (d ⟶[V] d')).hom ≫ eComp V d d' d'') ≫ R d d'' =
      (α_ _ _ _).inv ≫ R d' d'' ▷ (d ⟶[V] d') ≫ R d d' := by
    have key : ∀ {A B E X Y : V} (a : X ⟶ (ihom A).obj B) (b : Y ⟶ (ihom B).obj E),
        A ◁ (a ⊗ₘ b) ≫ MonoidalClosed.compTranspose A B E =
          (α_ A X Y).inv ≫ MonoidalClosed.uncurry a ▷ Y ≫ MonoidalClosed.uncurry b := by
      intro A B E X Y a b
      rw [MonoidalClosed.compTranspose_eq, tensorHom_def, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, associator_inv_naturality_right_assoc,
        associator_inv_naturality_middle_assoc, whisker_exchange_assoc,
        ← comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_eq]
      exact congrArg (fun t => (α_ A X Y).inv ≫ MonoidalClosed.uncurry a ▷ Y ≫ t)
        (MonoidalClosed.uncurry_eq b).symm
    have h := congrArg MonoidalClosed.uncurry (G.map_comp (op d'') (op d') (op d))
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.enrichedCategorySelf_comp, MonoidalClosed.comp_eq,
      MonoidalClosed.uncurry_curry, eComp_op_eq] at h
    exact h.trans (key _ _)
  rw [hL, hL, hL, BraidedCategory.braiding_inv_naturality_left_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    BraidedCategory.braiding_inv_naturality_right_assoc]
  rw [Iso.eq_inv_comp] at hR
  rw [← hR]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    BraidedCategory.braiding_tensor_left_inv, BraidedCategory.braiding_tensor_right_inv,
    Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]

end BraidingSide

end CategoryTheory.EnrichedSanity

namespace EnrichedFunctorCategoryTests

open CategoryTheory MonoidalCategory Opposite
open CategoryTheory.EnrichedSanity CategoryTheory.EnrichedSanity.PrepWitness
open EnrichedFunctorCategoryModels
open scoped MonoidalClosed

section EndOverZAdd

/-- The integers, as the objects of a `ZAdd`-category with the distance `-|a - b|`. Ours. -/
def IntDist : Type := ℤ

/-- The integer `n` as an object of `IntDist`. -/
def IntDist.of (n : ℤ) : IntDist := n

/-- The integer underlying an object of `IntDist`. -/
def IntDist.val (a : IntDist) : ℤ := a

/-- The integers as a `ZAdd`-category (a Lawvere metric space): `D(a, b) = -|a - b|`, the
identity is `0 ≤ 0`, and composition is the triangle inequality. Ours. -/
instance intDistCat : EnrichedCategory ZAdd IntDist where
  Hom a b := ZAdd.of (-|a.val - b.val|)
  id a := ZAdd.hom (show (0 : ℤ) ≤ -|a.val - a.val| by simp)
  comp a b c := ZAdd.hom (show -|a.val - b.val| + -|b.val - c.val| ≤ -|a.val - c.val| by
    have := abs_sub_le a.val b.val c.val
    linarith)
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

/-- The constant `ZAdd`-functor `IntDist ⇒ ZAdd` at `0`. Ours. -/
def distZero : EnrichedFunctor ZAdd IntDist ZAdd where
  obj _ := ZAdd.of 0
  map a b := ZAdd.hom (show -|a.val - b.val| ≤ (0 : ℤ) - 0 by
    have := abs_nonneg (a.val - b.val)
    linarith)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ _ := Subsingleton.elim _ _

/-- The `ZAdd`-functor `IntDist ⇒ ZAdd`, `n ↦ |n| + 3`. Ours. -/
def distAbsThree : EnrichedFunctor ZAdd IntDist ZAdd where
  obj a := ZAdd.of (|a.val| + 3)
  map a b := ZAdd.hom (show -|a.val - b.val| ≤ (|b.val| + 3) - (|a.val| + 3) by
    have := abs_sub_abs_le_abs_sub a.val b.val
    linarith)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ _ := Subsingleton.elim _ _

/-- The `ZAdd`-functor `IntDist ⇒ ZAdd`, `n ↦ -|n|`. Ours. -/
def distNegAbs : EnrichedFunctor ZAdd IntDist ZAdd where
  obj a := ZAdd.of (-|a.val|)
  map a b := ZAdd.hom (show -|a.val - b.val| ≤ -|b.val| - -|a.val| by
    have := abs_sub_abs_le_abs_sub b.val a.val
    have := abs_sub_comm a.val b.val
    linarith)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ _ := Subsingleton.elim _ _

/-- Test for `HasEnrichedEnd`, where it holds: over `V = ZAdd`, on the integers with the
distance `-|a - b|`, the end of the constant functor `0` and `n ↦ |n| + 3` exists: the wedges
out of `A` are the inequalities `A ≤ |n| + 3` for all `n`, i.e. `A ≤ 3`, represented by `3`.
A definition that asked for more than the representability of the wedges (or for nothing
satisfiable) would fail it; `not_hasEnrichedEnd_intDist_negAbs` is the like object where the end
does not exist.
Catalogue: ht-def-enriched-end. -/
theorem hasEnrichedEnd_intDist_absThree : HasEnrichedEnd distZero distAbsThree :=
  Functor.RepresentableBy.isRepresentable (Y := ZAdd.of 3)
    { homEquiv := fun {X} =>
        { toFun := fun f => (⟨fun d => ZAdd.hom (show X.val ≤ (|d.val| + 3) - 0 by
              have h := ZAdd.le f
              have := abs_nonneg d.val
              change X.val ≤ 3 at h
              linarith), fun _ _ => Subsingleton.elim _ _⟩ :
            GradedNatTrans ((Center.ofBraided ZAdd).obj X) distZero distAbsThree)
          invFun := fun τ => ZAdd.hom (show X.val ≤ 3 by
            have h := ZAdd.le (GradedNatTrans.app
              (τ : GradedNatTrans ((Center.ofBraided ZAdd).obj X) distZero distAbsThree)
              (IntDist.of 0))
            change X.val ≤ |(0 : ℤ)| + 3 - 0 at h
            simpa using h)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => GradedNatTrans.ext (funext fun _ => Subsingleton.elim _ _) }
      homEquiv_comp := fun _ _ => GradedNatTrans.ext (funext fun _ => Subsingleton.elim _ _) }

/-- Test for `HasEnrichedEnd`, where it fails: over `V = ZAdd`, on the integers with the
distance `-|a - b|`, the end of the constant functor `0` and `n ↦ -|n|` does not exist: it would
be an integer below every `-|n|`, and there is none. A definition true of every pair of
`V`-functors would fail it.
Catalogue: ht-def-enriched-end. -/
theorem not_hasEnrichedEnd_intDist_negAbs : ¬ HasEnrichedEnd distZero distNegAbs := by
  intro h
  have key : ∀ n : ℤ, (enrichedEnd distZero distNegAbs).val ≤ -|n| - 0 := fun n =>
    ZAdd.le (enrichedEnd.π distZero distNegAbs (IntDist.of n))
  have h1 := key (|(enrichedEnd distZero distNegAbs).val| + 1)
  have h2 := neg_abs_le (enrichedEnd distZero distNegAbs).val
  have h3 : |(|(enrichedEnd distZero distNegAbs).val| + 1)| =
      |(enrichedEnd distZero distNegAbs).val| + 1 :=
    abs_of_nonneg (by have := abs_nonneg (enrichedEnd distZero distNegAbs).val; linarith)
  rw [h3] at h1
  linarith

attribute [local instance] hasEnrichedEnd_intDist_absThree

/-- Test for `enrichedEnd`: over `V = ZAdd`, the end of the constant functor `0` and
`n ↦ |n| + 3` on the integers with the distance `-|a - b|` is the integer `3`, the infimum of
`|n| + 3 - 0` (attained at `n = 0`). The unit `0` of `V`, or any other default object,
would fail it.
Catalogue: ht-def-enriched-end. -/
theorem enrichedEnd_intDist_absThree_val :
    (enrichedEnd distZero distAbsThree).val = 3 := by
  apply le_antisymm
  · have h := ZAdd.le (enrichedEnd.π distZero distAbsThree (IntDist.of 0))
    change _ ≤ |(0 : ℤ)| + 3 - 0 at h
    simpa using h
  · exact ZAdd.le (((Functor.representableBy
      (enrichedNatTransYoneda distZero distAbsThree)).homEquiv (X := ZAdd.of 3)).symm
      (⟨fun d => ZAdd.hom (show (3 : ℤ) ≤ (|d.val| + 3) - 0 by
          have := abs_nonneg d.val
          linarith), fun _ _ => Subsingleton.elim _ _⟩ :
        GradedNatTrans ((Center.ofBraided ZAdd).obj (ZAdd.of 3)) distZero distAbsThree))

end EndOverZAdd

section EndOverSet

/-- One object, whose endomorphisms will be the natural numbers under addition. Ours. -/
def AddLoop : Type := Unit

/-- The one object of `AddLoop`. -/
def AddLoop.pt : AddLoop := ()

/-- `AddLoop` as a `Set`-category: `M(⋆, ⋆) = ℕ`, identity `0`, composition `+`. Ours. -/
instance addLoopCat : EnrichedCategory (Type) AddLoop where
  Hom _ _ := ℕ
  id _ := ↾fun _ => (0 : ℕ)
  comp _ _ _ := ↾fun p => (p.1 + p.2 : ℕ)
  id_comp _ _ := by
    ext n
    exact Nat.zero_add n
  comp_id _ _ := by
    ext n
    exact Nat.add_zero n
  assoc _ _ _ _ := by
    ext ⟨a, b, c⟩
    exact Nat.add_assoc a b c

/-- The `Set`-functor from the walking arrow `[1]` to `AddLoop` sending the arrow `0 → 1` to the
number `c` and identities to `0`. Ours. -/
def loopArrow (c : ℕ) : EnrichedFunctor (Type) (Fin 2) AddLoop where
  obj _ := AddLoop.pt
  map x y := ↾fun _ => (if x.val < y.val then c else 0 : ℕ)
  map_id x := by
    ext ⟨⟩
    change (if x.val < x.val then c else 0) = 0
    simp
  map_comp x y z := by
    ext ⟨f, g⟩
    have := f.le
    have := g.le
    change (if x.val < z.val then c else 0) =
      (if x.val < y.val then c else 0) + (if y.val < z.val then c else 0)
    split_ifs <;> omega

/-- The `V`-natural transformation from `loopArrow 3` to `loopArrow 1` with components `7` at `0`
and `5` at `1` (naturality on the arrow: `3 + 5 = 7 + 1`), as a wedge out of the unit. Ours. -/
def loopWedge :
    GradedNatTrans ((Center.ofBraided (Type)).obj (𝟙_ (Type))) (loopArrow 3) (loopArrow 1) where
  app d := ↾fun _ => (if d.val = 0 then 7 else 5 : ℕ)
  naturality x y := by
    ext ⟨⟨⟩, f⟩
    have hle : x.val ≤ y.val := f.le
    have := y.isLt
    change ((if x.val < y.val then 3 else 0) + (if y.val = 0 then 7 else 5) : ℕ) =
      ((if x.val = 0 then 7 else 5) + (if x.val < y.val then 1 else 0) : ℕ)
    split_ifs <;> omega

/-- Test for `enrichedEnd.π`: over `V = Set`, the point of the end `∫_d M(Fd, Gd)` classified
by the `V`-natural transformation with components `7` at `0` and `5` at `1` (from the functor
sending the arrow of `[1]` to `3` to the one sending it to `1`, in the one-object category of the
natural numbers under addition) has projections `7` at `0` and `5` at `1`. A projection that did
not read the component at `d` (a constant, the component at another object) would fail it.
Catalogue: ht-def-enriched-end. -/
theorem enrichedEnd_π_addLoop_wedge :
    enrichedEnd.π (loopArrow 3) (loopArrow 1) 0
        (((Functor.representableBy (enrichedNatTransYoneda (loopArrow 3) (loopArrow 1))).homEquiv
          (X := 𝟙_ (Type))).symm loopWedge PUnit.unit) = (7 : ℕ) ∧
      enrichedEnd.π (loopArrow 3) (loopArrow 1) 1
        (((Functor.representableBy (enrichedNatTransYoneda (loopArrow 3) (loopArrow 1))).homEquiv
          (X := 𝟙_ (Type))).symm loopWedge PUnit.unit) = (5 : ℕ) := by
  have h := fun d : Fin 2 => (congrArg (fun τ : GradedNatTrans
      ((Center.ofBraided (Type)).obj (𝟙_ (Type))) (loopArrow 3) (loopArrow 1) => τ.app d)
      (Equiv.apply_symm_apply _ loopWedge)).symm.trans
    (enrichedEnd_homEquiv_app (F := loopArrow 3) (G := loopArrow 1)
      (((Functor.representableBy (enrichedNatTransYoneda (loopArrow 3) (loopArrow 1))).homEquiv
        (X := 𝟙_ (Type))).symm loopWedge) d)
  exact ⟨(ConcreteCategory.congr_hom (h 0) PUnit.unit).symm,
    (ConcreteCategory.congr_hom (h 1) PUnit.unit).symm⟩

/-- `M^D` over `V = Set` for the walking arrow `D = [1]` and the one-object category `M` of the
natural numbers under addition, hom-sets the natural transformations. Ours. -/
noncomputable def loopFunctorCategory : EnrichedFunctorCategory (Type) (Fin 2) AddLoop :=
  enrichedFunctorCategoryType

/-- Test for `EnrichedFunctorCategory.Obj`: the objects of `M^D` over `V = Set`, for the walking
arrow `D = [1]` and the one-object category of the natural numbers under addition, include the
functor sending the arrow to `3` and the functor sending it to `1`, and these are distinct (they
differ on the arrow). A carrier with one point, or one that forgets the action on morphisms,
would fail it.
Catalogue: ht-con-enriched-functor-category. -/
theorem enrichedFunctorCategory_obj_addLoop_ne :
    (loopArrow 3 : loopFunctorCategory.Obj) ≠ loopArrow 1 := by
  intro h
  have := congrArg (fun F : EnrichedFunctor (Type) (Fin 2) AddLoop =>
    (F.map 0 1 (homOfLE (by decide) : (0 : Fin 2) ⟶ 1) : ℕ)) h
  exact absurd (show (3 : ℕ) = 1 from this) (by decide)

/-- Test for `EnrichedFunctorCategory.Underlying`: in `(M^D)₀` over `V = Set`, for the walking
arrow and the one-object category of the natural numbers under addition, there is a morphism from
the functor at `3` to the functor at `1` with components `7` and `5`, and none with components
`7` and `7`: a morphism is a `V`-natural transformation, `3 + τ₁ = τ₀ + 1`. A category with
morphisms unconstrained by naturality (or with one morphism between any two objects) would fail
it.
Catalogue: ht-not-m-d-0-notation-for-the-category-of-v-functors-and-v-natural. -/
theorem underlying_addLoop_hom :
    (∃ f : (ForgetEnrichment.of (C := loopFunctorCategory.Obj) (Type) (loopArrow 3) :
          loopFunctorCategory.Underlying) ⟶
        ForgetEnrichment.of (C := loopFunctorCategory.Obj) (Type) (loopArrow 1),
      enrichedEnd.π (loopArrow 3) (loopArrow 1) 0
          ((ForgetEnrichment.homTo (Type) f :
            𝟙_ (Type) ⟶ enrichedEnd (loopArrow 3) (loopArrow 1)) PUnit.unit) = (7 : ℕ) ∧
        enrichedEnd.π (loopArrow 3) (loopArrow 1) 1
          ((ForgetEnrichment.homTo (Type) f :
            𝟙_ (Type) ⟶ enrichedEnd (loopArrow 3) (loopArrow 1)) PUnit.unit) = (5 : ℕ)) ∧
    ¬ ∃ f : (ForgetEnrichment.of (C := loopFunctorCategory.Obj) (Type) (loopArrow 3) :
          loopFunctorCategory.Underlying) ⟶
        ForgetEnrichment.of (C := loopFunctorCategory.Obj) (Type) (loopArrow 1),
      enrichedEnd.π (loopArrow 3) (loopArrow 1) 0
          ((ForgetEnrichment.homTo (Type) f :
            𝟙_ (Type) ⟶ enrichedEnd (loopArrow 3) (loopArrow 1)) PUnit.unit) = (7 : ℕ) ∧
        enrichedEnd.π (loopArrow 3) (loopArrow 1) 1
          ((ForgetEnrichment.homTo (Type) f :
            𝟙_ (Type) ⟶ enrichedEnd (loopArrow 3) (loopArrow 1)) PUnit.unit) = (7 : ℕ) := by
  refine ⟨⟨((Functor.representableBy
    (enrichedNatTransYoneda (loopArrow 3) (loopArrow 1))).homEquiv (X := 𝟙_ (Type))).symm
      loopWedge, enrichedEnd_π_addLoop_wedge⟩, ?_⟩
  rintro ⟨f, h0, h1⟩
  generalize (ForgetEnrichment.homTo (Type) f :
    𝟙_ (Type) ⟶ enrichedEnd (loopArrow 3) (loopArrow 1)) PUnit.unit = e at h0 h1
  have h := ConcreteCategory.congr_hom (enrichedEnd_π_wedge (loopArrow 3) (loopArrow 1) 0 1)
    ((e, (homOfLE (by decide) : (0 : Fin 2) ⟶ 1)) :
      enrichedEnd (loopArrow 3) (loopArrow 1) × ((0 : Fin 2) ⟶ 1))
  have h' : (3 : ℕ) + @id ℕ (enrichedEnd.π (loopArrow 3) (loopArrow 1) 1 e) =
      @id ℕ (enrichedEnd.π (loopArrow 3) (loopArrow 1) 0 e) + 1 := h
  rw [h0, h1] at h'
  exact absurd h' (by decide)

end EndOverSet

section CoendTests

/-- A cowedge from the weight `[1](-, 0)` and the arrow of sets `Fin 2 ↪ Fin 3` to `Fin 2` whose
legs are constant at `0`. Ours. -/
def collapseCowedge : EnrichedCowedge (representable (0 : Fin 2)) arrowFunctor where
  pt := Fin 2
  ι d := ↾fun _ => (↾fun _ => (0 : Fin 2) : arrowFunctor.obj d ⟶ Fin 2)
  condition _ _ := by
    ext ⟨f, x⟩
    rfl

/-- Test for `EnrichedCowedge.IsUniversal`: over `V = Set`, for the weight `[1](-, 0)` and the
arrow of sets `Fin 2 ↪ Fin 3` on the walking arrow, the co-Yoneda cowedge (vertex `Fin 2`, legs the
action of the diagram) is universal, and the cowedge with the same vertex and constant legs is
not: the identity leg of the co-Yoneda cowedge would factor through a constant map. A property
true of every cowedge would fail it.
Catalogue: ht-def-functor-tensor-product-coend. -/
theorem isUniversal_coYoneda_not_collapse :
    (coYonedaCowedge (0 : Fin 2) arrowFunctor).IsUniversal ∧ ¬ collapseCowedge.IsUniversal := by
  refine ⟨coYonedaCowedge_isUniversal 0 arrowFunctor, fun h => ?_⟩
  obtain ⟨g, hg, -⟩ := h.underlying (coYonedaCowedge 0 arrowFunctor)
  have e := factor_apply (hg 0) (eId (Type) (0 : Fin 2) PUnit.unit)
  have e0 := congrArg (fun k => (homFun k (0 : Fin 2)).val) e
  have e1 := congrArg (fun k => (homFun k (1 : Fin 2)).val) e
  change (homFun (g PUnit.unit) (0 : Fin 2)).val = 0 at e0
  change (homFun (g PUnit.unit) (0 : Fin 2)).val = 1 at e1
  omega

attribute [local instance] coYonedaArrow coYonedaArrowOne

/-- Test for `enrichedCoendCowedge`: over `V = Set`, for the weight `[1](-, 0)` and the arrow of
sets `Fin 2 ↪ Fin 3`, the leg of the chosen universal cowedge at `0`, taken at the identity of
`0`, is a bijection `Fin 2 → pt` (not proved here: co-Yoneda, the leg is the identity of `F 0` up to the
isomorphism of vertices). A cowedge with constant legs, or with the wrong vertex, would fail it.
Catalogue: ht-def-functor-tensor-product-coend. -/
theorem enrichedCoendCowedge_leg_bijective :
    Function.Bijective (homFun ((enrichedCoendCowedge (representable (0 : Fin 2))
      arrowFunctor).ι 0 (eId (Type) (0 : Fin 2) PUnit.unit))) := by
  have hc : (enrichedCoendCowedge (representable (0 : Fin 2)) arrowFunctor).IsUniversal :=
    coYonedaArrow.exists_isUniversal.choose_spec
  obtain ⟨f, f', h, -, hl⟩ :=
    isUniversal_pt_iso_legs hc (coYonedaCowedge_isUniversal 0 arrowFunctor)
  let u : enrichedCoend (representable (0 : Fin 2)) arrowFunctor ⟶ arrowFunctor.obj 0 := f
  let u' : arrowFunctor.obj 0 ⟶ enrichedCoend (representable (0 : Fin 2)) arrowFunctor := f'
  have hu : u ≫ u' = 𝟙 _ := h
  have hl0 : ∀ x : Fin 2, u (homFun ((enrichedCoendCowedge (representable (0 : Fin 2))
      arrowFunctor).ι 0 (eId (Type) (0 : Fin 2) PUnit.unit)) x) = x := fun x =>
    Fin.ext (congrArg (fun k => (homFun k x).val) (hl 0 (eId (Type) (0 : Fin 2) PUnit.unit)))
  refine ⟨fun x y hxy => (hl0 x).symm.trans ((congrArg u hxy).trans (hl0 y)), fun z => ⟨u z, ?_⟩⟩
  have hu2 : ∀ w, u' (u w) = w := fun w => ConcreteCategory.congr_hom hu w
  exact (hu2 _).symm.trans ((congrArg u' (hl0 (u z))).trans (hu2 z))

/-- Test for `enrichedCoend`: over `V = Set`, on the walking arrow with the arrow of sets
`F = (Fin 2 ↪ Fin 3)`, the coend weighted by `[1](-, 0)` has two elements and the coend weighted
by `[1](-, 1)` has three (co-Yoneda: `F 0 = Fin 2`, `F 1 = Fin 3`). A coend that ignored
the weight, or a fixed default object, would fail it.
Catalogue: ht-def-functor-tensor-product-coend. -/
theorem enrichedCoend_card_two_weights :
    Nat.card (enrichedCoend (representable (0 : Fin 2)) arrowFunctor) = 2 ∧
      Nat.card (enrichedCoend (representable (1 : Fin 2)) arrowFunctor) = 3 :=
  ⟨coYonedaArrow_sep_card, coYonedaArrowOne_sep_card⟩

end CoendTests

/-- Guard for `enrichedCoendCowedge`: the definition has no value outside `HasEnrichedCoend`
(it cannot be applied there), and where it applies it carries no junk: the chosen cowedge is
always universal, over any base and any weight. It is not a default or collapsed cowedge.
Catalogue: ht-def-functor-tensor-product-coend. -/
theorem enrichedCoendCowedge_isUniversal_guard {V : Type u} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] [MonoidalClosed V] {D : Type u₂} [EnrichedCategory V D] {M : Type u₁}
    [EnrichedCategory V M] (G : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M)
    [h : HasEnrichedCoend G F] : (enrichedCoendCowedge G F).IsUniversal :=
  h.exists_isUniversal.choose_spec

end EnrichedFunctorCategoryTests

open EnrichedFunctorCategoryTests CategoryTheory.EnrichedSanity in
/-- In `(M^D)₀` over `V = Set`, for the walking arrow `D = [1]` and the one-object category `M` of
the natural numbers under addition: the components of a composite `f ≫ g` are the sums of the
components of `f` and of `g` (vertical composition of `V`-natural transformations), the identity of
a `V`-functor has components `0`, and the functor sending the arrow to `1` has an endomorphism other
than its identity (the one with components `1` and `1`). A reading of `(M^D)₀` with at most one
morphism between two objects (a preorder, a discrete category) fails the last clause. The
first two clauses are stated at `loopArrow 3` and `loopArrow 1` alone.
Catalogue: ht-not-m-d-0-notation-for-the-category-of-v-functors-and-v-natural. -/
theorem EnrichedFunctorCategoryTests.underlying_addLoop_comp :
    (∀ (f : (ForgetEnrichment.of (C := loopFunctorCategory.Obj) (Type) (loopArrow 3) :
          loopFunctorCategory.Underlying) ⟶
        ForgetEnrichment.of (C := loopFunctorCategory.Obj) (Type) (loopArrow 1))
      (g : (ForgetEnrichment.of (C := loopFunctorCategory.Obj) (Type) (loopArrow 1) :
          loopFunctorCategory.Underlying) ⟶
        ForgetEnrichment.of (C := loopFunctorCategory.Obj) (Type) (loopArrow 1)) (d : Fin 2),
      @id ℕ (enrichedEnd.π (loopArrow 3) (loopArrow 1) d
          ((ForgetEnrichment.homTo (Type) (f ≫ g) :
            𝟙_ (Type) ⟶ enrichedEnd (loopArrow 3) (loopArrow 1)) PUnit.unit)) =
        @id ℕ (enrichedEnd.π (loopArrow 3) (loopArrow 1) d
          ((ForgetEnrichment.homTo (Type) f :
            𝟙_ (Type) ⟶ enrichedEnd (loopArrow 3) (loopArrow 1)) PUnit.unit)) +
        @id ℕ (enrichedEnd.π (loopArrow 1) (loopArrow 1) d
          ((ForgetEnrichment.homTo (Type) g :
            𝟙_ (Type) ⟶ enrichedEnd (loopArrow 1) (loopArrow 1)) PUnit.unit))) ∧
    (∀ d : Fin 2,
      @id ℕ (enrichedEnd.π (loopArrow 1) (loopArrow 1) d
          ((ForgetEnrichment.homTo (Type)
            (𝟙 (ForgetEnrichment.of (C := loopFunctorCategory.Obj) (Type) (loopArrow 1) :
              loopFunctorCategory.Underlying)) :
            𝟙_ (Type) ⟶ enrichedEnd (loopArrow 1) (loopArrow 1)) PUnit.unit)) = 0) ∧
    ∃ g : (ForgetEnrichment.of (C := loopFunctorCategory.Obj) (Type) (loopArrow 1) :
          loopFunctorCategory.Underlying) ⟶
        ForgetEnrichment.of (C := loopFunctorCategory.Obj) (Type) (loopArrow 1),
      g ≠ 𝟙 _ := by
  have hid : ∀ d : Fin 2,
      @id ℕ (enrichedEnd.π (loopArrow 1) (loopArrow 1) d
          ((ForgetEnrichment.homTo (Type)
            (𝟙 (ForgetEnrichment.of (C := loopFunctorCategory.Obj) (Type) (loopArrow 1) :
              loopFunctorCategory.Underlying)) :
            𝟙_ (Type) ⟶ enrichedEnd (loopArrow 1) (loopArrow 1)) PUnit.unit)) = 0 :=
    fun d => ConcreteCategory.congr_hom (loopFunctorCategory.id_π (loopArrow 1) d) PUnit.unit
  refine ⟨fun f g d => ?_, hid, ?_⟩
  · exact ConcreteCategory.congr_hom (underlying_comp_π loopFunctorCategory f g d) PUnit.unit
  let w : GradedNatTrans ((Center.ofBraided (Type)).obj (𝟙_ (Type))) (loopArrow 1)
      (loopArrow 1) :=
    { app := fun _ => ↾fun _ => (1 : ℕ)
      naturality := fun x y => by
        ext ⟨⟨⟩, f⟩
        change ((if x.val < y.val then 1 else 0) + 1 : ℕ) =
          (1 + (if x.val < y.val then 1 else 0) : ℕ)
        exact Nat.add_comm _ _ }
  refine ⟨((Functor.representableBy (enrichedNatTransYoneda (loopArrow 1) (loopArrow 1))).homEquiv
    (X := 𝟙_ (Type))).symm w, fun h => ?_⟩
  have e := (congrArg (fun τ : GradedNatTrans ((Center.ofBraided (Type)).obj (𝟙_ (Type)))
      (loopArrow 1) (loopArrow 1) => τ.app 0) (Equiv.apply_symm_apply _ w)).symm.trans
    (enrichedEnd_homEquiv_app (F := loopArrow 1) (G := loopArrow 1)
      (((Functor.representableBy (enrichedNatTransYoneda (loopArrow 1) (loopArrow 1))).homEquiv
        (X := 𝟙_ (Type))).symm w) 0)
  have e1 : (1 : ℕ) = @id ℕ (enrichedEnd.π (loopArrow 1) (loopArrow 1) 0
      ((ForgetEnrichment.homTo (Type)
        (𝟙 (ForgetEnrichment.of (C := loopFunctorCategory.Obj) (Type) (loopArrow 1) :
          loopFunctorCategory.Underlying)) :
        𝟙_ (Type) ⟶ enrichedEnd (loopArrow 1) (loopArrow 1)) PUnit.unit)) := by
    rw [← h]
    exact ConcreteCategory.congr_hom e PUnit.unit
  exact absurd (e1.trans (hid 0)) (by decide)

open CategoryTheory.EnrichedSanity.PrepWitness in
/-- The tensor product `[1] ⊗ [1]` of the walking arrow with itself over `V = Set`: its hom-set from
`(0, 0)` to `(1, 1)` is inhabited, and its hom-set from `(0, 1)` to `(1, 0)` is empty, since
`[1](1, 0)` is. Hom-objects read as the sum `C(c, c') ⊔ E(e, e')`, or as the first factor alone,
fail the second clause, where `[1](0, 1)` is inhabited.
Catalogue: ht-con-tensor-product-of-enriched-categories. -/
theorem EnrichedFunctorCategoryTests.enrichedTensorProduct_hom_walkingArrow :
    Nonempty (EnrichedCategory.Hom (V := Type)
        (C := EnrichedTensorProduct (Type) (Fin 2) (Fin 2))
        ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2))) ∧
      IsEmpty (EnrichedCategory.Hom (V := Type)
        (C := EnrichedTensorProduct (Type) (Fin 2) (Fin 2))
        ((0 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (0 : Fin 2))) := by
  refine ⟨⟨?_⟩, ⟨fun p => ?_⟩⟩
  · exact ((homOfLE (by decide) : (0 : Fin 2) ⟶ 1), (homOfLE (by decide) : (0 : Fin 2) ⟶ 1))
  · exact absurd (leOfHom (p.2 : (1 : Fin 2) ⟶ 0)) (by decide)

open CategoryTheory.EnrichedSanity CategoryTheory.EnrichedSanity.BraidLine in
/-- Over some braided monoidal base (necessarily not symmetric), composition in the tensor product
`C ⊗ C` of some `V`-category with itself is not the interchange written with the reverse braiding
`(β_ _ _).inv` in place of `(β_ _ _).hom`, followed by the compositions of `C`. In the example
(`BraidLine`: objects integers, braiding label `a * b`), `C` has the integers as objects with
`C(a, b) = b - a`, identities and composition labelled `0`. At `0 → 1 → 2` in both factors, the
composite has label `1` and the reverse-braided one label `-1`. The side of the braiding is an
unprinted choice, since the source works over a symmetric base.
The statement speaks of the composition of `EnrichedTensorProduct` alone.
Catalogue: ht-con-tensor-product-of-enriched-categories. -/
theorem EnrichedFunctorCategoryTests.exists_enrichedTensorProduct_eComp_ne_reverseBraiding :
    ∃ (V : Type) (_ : Category.{0} V) (_ : MonoidalCategory V) (_ : BraidedCategory V)
      (C : Type) (_ : EnrichedCategory V C) (c c' c'' e e' e'' : C),
      eComp V (C := EnrichedTensorProduct V C C) (c, e) (c', e') (c'', e'') ≠
        (α_ (c ⟶[V] c') (e ⟶[V] e') ((c' ⟶[V] c'') ⊗ (e' ⟶[V] e''))).hom ≫
          (c ⟶[V] c') ◁ (α_ (e ⟶[V] e') (c' ⟶[V] c'') (e' ⟶[V] e'')).inv ≫
          (c ⟶[V] c') ◁ (β_ (c' ⟶[V] c'') (e ⟶[V] e')).inv ▷ (e' ⟶[V] e'') ≫
          (c ⟶[V] c') ◁ (α_ (c' ⟶[V] c'') (e ⟶[V] e') (e' ⟶[V] e'')).hom ≫
          (α_ (c ⟶[V] c') (c' ⟶[V] c'') ((e ⟶[V] e') ⊗ (e' ⟶[V] e''))).inv ≫
          (eComp V c c' c'' ⊗ₘ eComp V e e' e'') := by
  refine ⟨BraidLine, inferInstance, inferInstance, inferInstance, ℤ,
    { Hom := fun a b => ⟨b - a⟩
      id := fun a => ofLE (by show (0 : ℤ) ≤ a - a; omega)
      comp := fun a b c => ofLE (by show (b - a) + (c - b) ≤ c - a; omega)
      id_comp := fun _ _ => hom_ext (by simp only [lab_comp]; split_ifs <;> rfl)
      comp_id := fun _ _ => hom_ext (by simp only [lab_comp]; split_ifs <;> rfl)
      assoc := fun _ _ _ _ => hom_ext (by simp only [lab_comp]; split_ifs <;> rfl) },
    0, 1, 2, 0, 1, 2, fun h => absurd (congrArg lab h) (by decide)⟩

namespace CategoryTheory.EnrichedSanity

section CoendUniqueness

open scoped MonoidalClosed

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] {D : Type u₂} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]
  {G : EnrichedFunctor V Dᵒᵖ V} {F : EnrichedFunctor V D M}

/-- For every braided closed base, two universal cowedges differ by exactly one isomorphism of
the underlying category of `M` that carries the legs of the first to those of the second. -/
theorem isUniversal_existsUnique_iso {c c' : EnrichedCowedge G F} (hc : c.IsUniversal)
    (hc' : c'.IsUniversal) :
    ∃! e : ForgetEnrichment.of V c.pt ≅ ForgetEnrichment.of V c'.pt, ∀ d : D,
      c.ι d ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V e.hom ≫
        eComp V (F.obj d) c.pt c'.pt = c'.ι d :=
  EnrichedCowedge.IsUnderlyingUniversal.existsUnique_iso hc.underlying hc'.underlying

/-- For every braided closed base the chosen coend is harmless: the object under any universal
cowedge is isomorphic to `enrichedCoend G F` by exactly one isomorphism respecting the legs. -/
theorem enrichedCoend_existsUnique_iso [h : HasEnrichedCoend G F] {c : EnrichedCowedge G F}
    (hc : c.IsUniversal) :
    ∃! e : ForgetEnrichment.of V (enrichedCoend G F) ≅ ForgetEnrichment.of V c.pt, ∀ d : D,
      (enrichedCoendCowedge G F).ι d ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V e.hom ≫
        eComp V (F.obj d) (enrichedCoend G F) c.pt = c.ι d :=
  isUniversal_existsUnique_iso (Classical.choose_spec h.exists_isUniversal) hc

end CoendUniqueness

section CoendCoequalizer

open Limits
open scoped MonoidalClosed

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] {D : Type u₂} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]

/-- The tensor `t` of `v` and `x` represents in the underlying category the maps `v ⟶ M(x, -)`,
compatibly with composition: what `tens` below asks for. -/
theorem exists_tensEquiv (ht : ∀ (v : V) (x : M), ∃ (t : M) (e : v ⟶ (x ⟶[V] t)),
    Enriched.IsTensor v x t e) :
    ∃ (T : V → M → M) (tens : ∀ (A : V) (x m : M),
      (ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m) ≃ (A ⟶ (x ⟶[V] m))),
      ∀ (A : V) (x m m' : M) (f : ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m)
        (h : ForgetEnrichment.of V m ⟶ ForgetEnrichment.of V m'),
        tens A x m' (f ≫ h) =
          tens A x m f ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V h ≫ eComp V x m m' := by
  choose T e he using ht
  have hbij : ∀ (A : V) (x m : M), Function.Bijective
      fun f : ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m =>
        e A x ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V f ≫ eComp V x (T A x) m := by
    intro A x m
    have key : ∀ g : 𝟙_ V ⟶ (T A x ⟶[V] m),
        (ρ_ A).hom ≫ e A x ≫ (ρ_ _).inv ≫ _ ◁ g ≫ eComp V x (T A x) m =
          (e A x ⊗ₘ g) ≫ eComp V x (T A x) m := by
      intro g
      rw [rightUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc, tensorHom_def, Category.assoc]
    refine Function.bijective_iff_existsUnique _ |>.2 fun ψ => ?_
    obtain ⟨g, hg, hu⟩ := he A x (𝟙_ V) m ((ρ_ A).hom ≫ ψ)
    refine ⟨ForgetEnrichment.homOf V g, ?_, fun f hf => ?_⟩
    · exact (cancel_epi (ρ_ A).hom).1 ((key g).trans hg)
    · rw [← hu (ForgetEnrichment.homTo V f)
        ((key (ForgetEnrichment.homTo V f)).symm.trans (congrArg ((ρ_ A).hom ≫ ·) hf))]
      rfl
  refine ⟨T, fun A x m => Equiv.ofBijective _ (hbij A x m), fun A x m m' f h => ?_⟩
  have hcomp := eHomWhiskerLeft_comp V (ForgetEnrichment.of V x) f h
  simp only [eHomWhiskerLeft] at hcomp
  refine (congrArg (e A x ≫ ·) hcomp).trans ?_
  simp only [Equiv.ofBijective_apply, Category.assoc]
  rfl

/-- When `M` is tensored, cowedges from `G` and `F` are the same as coforks in the underlying
category of the parallel pair `∐_{d,d'} (D(d, d') ⊗ G d') ⊗ F d ⇉ ∐_d G d ⊗ F d`, whose two maps
act on `G` and on `F`; the cofork of a cowedge has the same object and the transposed legs. -/
theorem cowedge_equiv_coequalizer_cofork (T : V → M → M)
    (tens : ∀ (A : V) (x m : M),
      (ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m) ≃ (A ⟶ (x ⟶[V] m)))
    (tens_comp : ∀ (A : V) (x m m' : M)
      (f : ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m)
      (h : ForgetEnrichment.of V m ⟶ ForgetEnrichment.of V m'),
      tens A x m' (f ≫ h) =
        tens A x m f ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V h ≫ eComp V x m m')
    (G : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M)
    [HasCoproduct fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))]
    [HasCoproduct fun p : D × D =>
      ForgetEnrichment.of V (T ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1))] :
    ∃ e : EnrichedCowedge G F ≃ Σ m : M,
      { h : ∐ (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) ⟶
          ForgetEnrichment.of V m //
        Sigma.desc (fun p : D × D =>
            (tens ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1) _).symm
              (G.contraAction p.1 p.2 ≫ tens (G.obj (op p.1)) (F.obj p.1) _ (𝟙 _)) ≫
            Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) p.1) ≫ h =
          Sigma.desc (fun p : D × D =>
            (tens ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1) _).symm
              ((F.map p.1 p.2 ⊗ₘ tens (G.obj (op p.2)) (F.obj p.2) _ (𝟙 _)) ≫ eComp V _ _ _) ≫
            Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) p.2) ≫ h },
      ∀ c : EnrichedCowedge G F, ∃ hc, e c = ⟨c.pt,
        Sigma.desc fun d => (tens (G.obj (op d)) (F.obj d) c.pt).symm (c.ι d), hc⟩ :=
  EnrichedCowedge.exists_coforkEquiv T tens tens_comp G F

/-- When `M` is tensored and cotensored, the enriched coend is the coequalizer
`coeq (∐_{d,d'} (D(d, d') ⊗ G d') ⊗ F d ⇉ ∐_d G d ⊗ F d)` formed in the underlying category:
any such coequalizer carries a universal cowedge, and is isomorphic to `enrichedCoend G F`. -/
theorem enrichedCoend_iso_coequalizer (T : V → M → M)
    (tens : ∀ (A : V) (x m : M),
      (ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m) ≃ (A ⟶ (x ⟶[V] m)))
    (tens_comp : ∀ (A : V) (x m m' : M)
      (f : ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m)
      (h : ForgetEnrichment.of V m ⟶ ForgetEnrichment.of V m'),
      tens A x m' (f ≫ h) =
        tens A x m f ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V h ≫ eComp V x m m')
    (cot : V → M → M) (e : ∀ (A : V) (m : M), A ⟶ (cot A m ⟶[V] m))
    (he : ∀ (A : V) (m : M), Enriched.IsCotensor A m (cot A m) (e A m))
    (G : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M)
    [HasCoproduct fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))]
    [HasCoproduct fun p : D × D =>
      ForgetEnrichment.of V (T ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1))]
    (s : Cofork
      (Sigma.desc fun p : D × D =>
        (tens ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1) _).symm
          (G.contraAction p.1 p.2 ≫ tens (G.obj (op p.1)) (F.obj p.1) _ (𝟙 _)) ≫
        Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) p.1)
      (Sigma.desc fun p : D × D =>
        (tens ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1) _).symm
          ((F.map p.1 p.2 ⊗ₘ tens (G.obj (op p.2)) (F.obj p.2) _ (𝟙 _)) ≫ eComp V _ _ _) ≫
        Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) p.2))
    (hs : IsColimit s) :
    ∃ _ : HasEnrichedCoend G F,
      Nonempty (ForgetEnrichment.of V (enrichedCoend G F) ≅ s.pt) := by
  obtain ⟨c, hpt, hc⟩ := EnrichedCowedge.exists_isUniversal_of_isColimit_cofork T tens tens_comp
    cot e he G F s hs
  have : HasEnrichedCoend G F := ⟨⟨c, hc⟩⟩
  obtain ⟨i, -, -⟩ := enrichedCoend_existsUnique_iso hc
  exact ⟨inferInstance, ⟨i ≪≫ eqToIso (congrArg (ForgetEnrichment.of V) hpt)⟩⟩

/-- The source's existence: in a tensored and cotensored `M` whose underlying category has the
coproducts indexed by objects and by pairs of objects of `D`, and coequalizers, every enriched
functor tensor product `∫^d G d ⊗ F d` exists. -/
theorem hasEnrichedCoend_of_tensored_cocomplete
    (ht : ∀ (v : V) (x : M), ∃ (t : M) (e : v ⟶ (x ⟶[V] t)), Enriched.IsTensor v x t e)
    (hcot : ∀ (v : V) (m : M), ∃ (p : M) (e : v ⟶ (p ⟶[V] m)), Enriched.IsCotensor v m p e)
    [HasCoproductsOfShape D (ForgetEnrichment V M)]
    [HasCoproductsOfShape (D × D) (ForgetEnrichment V M)]
    [HasCoequalizers (ForgetEnrichment V M)]
    (G : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M) : HasEnrichedCoend G F := by
  obtain ⟨T, tens, htens⟩ := exists_tensEquiv ht
  choose cot e he using hcot
  exact (enrichedCoend_iso_coequalizer T tens htens cot e he G F _
    (colimit.isColimit (parallelPair _ _))).choose

end CoendCoequalizer

section WeightedLink

attribute [local instance] MonoidalClosed.enrichedCategorySelf

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] {D : Type u₂} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]
  {G : EnrichedFunctor V Dᵒᵖ V} {F : EnrichedFunctor V D M}

/-- The action on the weight in a cowedge is the one in a weighted cocone. -/
theorem contraAction_eq_uncurry (d d' : D) :
    G.contraAction d d' = (β_ (G.obj (op d')) (d ⟶[V] d')).inv ≫
      MonoidalClosed.uncurry (G.map (op d') (op d)) := by
  rw [EnrichedFunctor.contraAction, MonoidalClosed.uncurry_eq]
  exact BraidedCategory.braiding_inv_naturality_left_assoc _ _ _

/-- The weighted colimit `G ⋆ F` and the coend `∫^d G d ⊗ F d` are one
notion: a family of legs is a universal cowedge exactly when it is a colimiting weighted
cocone. -/
theorem isUniversal_iff_weightedCocone_isColimit (c : EnrichedCowedge G F) :
    ∃ h : ∀ d d' : D, (β_ (G.obj (op d')) (d ⟶[V] d')).inv ≫
        MonoidalClosed.uncurry (G.map (op d') (op d)) ≫ c.ι d =
          (F.map d d' ⊗ₘ c.ι d') ≫ eComp V (F.obj d) (F.obj d') c.pt,
      c.IsUniversal ↔
        (Enriched.WeightedCocone.mk (W := G) (F := F) c.pt c.ι h).IsColimit := by
  refine ⟨fun d d' => by
    rw [← Category.assoc, ← contraAction_eq_uncurry]; exact c.condition d d', ?_⟩
  simp only [EnrichedCowedge.IsUniversal, Enriched.WeightedCocone.IsColimit,
    contraAction_eq_uncurry]
  exact ⟨fun H A m => H m A, fun H m A => H A m⟩

end WeightedLink

end CategoryTheory.EnrichedSanity

namespace CategoryTheory.EnrichedSanity

section CoendOfSets

open EnrichedFunctorCategoryModels CategoryTheory.EnrichedSanity.PrepWitness
open scoped MonoidalClosed

variable {D : Type} [EnrichedCategory (Type) D]
  (G : EnrichedFunctor (Type) Dᵒᵖ (Type)) (F : EnrichedFunctor (Type) D (Type))

/-- The relation on `∐_d G d × F d` imposed by the coequalizer over sets: for `f : d → d'`,
`(G f y, x)` over `d` and `(y, F f x)` over `d'` are related. -/
inductive TensorRel :
    (Σ d : D, G.obj (op d) × F.obj d) → (Σ d : D, G.obj (op d) × F.obj d) → Prop
  | mk (d d' : D) (f : d ⟶[Type] d') (y : G.obj (op d')) (x : F.obj d) :
      TensorRel ⟨d, homFun (G.map (op d') (op d) f) y, x⟩ ⟨d', y, homFun (F.map d d' f) x⟩

/-- The cowedge to the quotient of `∐_d G d × F d` by `TensorRel`, whose legs take classes. -/
def quotCowedge : EnrichedCowedge G F where
  pt := Quot (TensorRel G F)
  ι d := ↾fun y => (↾fun x => Quot.mk _ ⟨d, y, x⟩ : F.obj d ⟶ Quot (TensorRel G F))
  condition d d' := by
    ext ⟨f, y⟩
    refine ConcreteCategory.hom_ext (C := Type) _ _ fun x => ?_
    exact Quot.sound (TensorRel.mk d d' f y x)

/-- Over sets the quotient of `∐_d G d × F d` is a universal cowedge. -/
theorem quotCowedge_isUniversal : (quotCowedge G F).IsUniversal := by
  refine EnrichedCowedge.isUniversal_of_type _ fun c' => ?_
  have hrel : ∀ a b : (Σ d : D, G.obj (op d) × F.obj d), TensorRel G F a b →
      homFun (c'.ι a.1 a.2.1) a.2.2 = homFun (c'.ι b.1 b.2.1) b.2.2 := by
    rintro _ _ ⟨d, d', f, y, x⟩
    exact congrArg (fun k => homFun k x) (ConcreteCategory.congr_hom (c'.condition d d') ⟨f, y⟩)
  refine ⟨↾fun _ => (↾Quot.lift (fun a => homFun (c'.ι a.1 a.2.1) a.2.2) hrel :
    Quot (TensorRel G F) ⟶ c'.pt), fun d => ?_, fun g hg => ?_⟩
  · ext y
    rfl
  · ext ⟨⟩
    refine ConcreteCategory.hom_ext (C := Type) _ _ fun q => ?_
    induction q using Quot.ind with
    | mk a =>
      obtain ⟨d, y, x⟩ := a
      exact congrArg (fun k => homFun k x) (ConcreteCategory.congr_hom (hg d) y)

/-- Over sets every small enriched coend exists and is the coequalizer of the source, the
quotient of `∐_d G d × F d` by `(G f y, x) ~ (y, F f x)`, by a bijection that takes the leg at
`d` to the class over `d`. -/
theorem enrichedCoend_equiv_quot :
    ∃ (_ : HasEnrichedCoend G F) (e : enrichedCoend G F ≃ Quot (TensorRel G F)),
      ∀ (d : D) (y : G.obj (op d)) (x : F.obj d),
        e (homFun ((enrichedCoendCowedge G F).ι d y) x) = Quot.mk _ ⟨d, y, x⟩ := by
  have h : HasEnrichedCoend G F := ⟨⟨quotCowedge G F, quotCowedge_isUniversal G F⟩⟩
  obtain ⟨f, f', hf, hf', hl⟩ := isUniversal_pt_iso_legs
    (Classical.choose_spec h.exists_isUniversal) (quotCowedge_isUniversal G F)
  let u : enrichedCoend G F ⟶ Quot (TensorRel G F) := f
  let u' : Quot (TensorRel G F) ⟶ enrichedCoend G F := f'
  have hu : u ≫ u' = 𝟙 _ := hf
  have hu' : u' ≫ u = 𝟙 _ := hf'
  exact ⟨h, ⟨u, u', fun x => ConcreteCategory.congr_hom hu x,
    fun y => ConcreteCategory.congr_hom hu' y⟩,
    fun d y x => congrArg (fun k => homFun k x) (hl d y)⟩

/-- Every cowedge from `[1](-, 1)` and the arrow `Fin 2 → Fin 3` glues along `0 → 1`: its leg at
`0` on `(0 → 1, x)` is its leg at `1` on the identity and the image of `x`. -/
theorem cowedge_glue (c : EnrichedCowedge (representable (1 : Fin 2)) arrowFunctor)
    (x : arrowFunctor.obj 0) :
    homFun (c.ι 0 arrowZeroOne) x = homFun (c.ι 1 (eId (Type) (1 : Fin 2) PUnit.unit))
      (homFun (arrowFunctor.map 0 1 arrowZeroOne) x) :=
  congrArg (fun k => homFun k x) (ConcreteCategory.congr_hom (c.condition 0 1)
    ⟨arrowZeroOne, eId (Type) (1 : Fin 2) PUnit.unit⟩)

/-- Co-Yoneda fixes the size of every universal cowedge from `[1](-, 0)` and the arrow
`Fin 2 → Fin 3`: its object has exactly two elements, those of `F 0`. -/
theorem isUniversal_card_pt (c : EnrichedCowedge (representable (0 : Fin 2)) arrowFunctor)
    (hc : c.IsUniversal) : Nat.card (show Type from c.pt) = 2 := by
  obtain ⟨f, f', hf, hf', -⟩ := isUniversal_pt_iso_legs hc
    (EnrichedFunctorCategoryModels.coYonedaCowedge_isUniversal 0 arrowFunctor)
  let u : c.pt ⟶ arrowFunctor.obj 0 := f
  let u' : arrowFunctor.obj 0 ⟶ c.pt := f'
  have hu : u ≫ u' = 𝟙 _ := hf
  have hu' : u' ≫ u = 𝟙 _ := hf'
  rw [Nat.card_congr (β := arrowFunctor.obj 0) ⟨u, u', fun x => ConcreteCategory.congr_hom hu x,
    fun y => ConcreteCategory.congr_hom hu' y⟩]
  change Nat.card (Fin 2) = 2
  simp

end CoendOfSets

section NoCoend

/-- A coend need not exist: over the empty category the weight and diagram above have a cowedge,
`starCowedge`, but none whose hom-object to `⋆` is terminal in `ZAdd`. -/
theorem not_hasEnrichedCoend_emptyDiagram :
    ¬ HasEnrichedCoend emptyWeight emptyDiagram := by
  rintro ⟨c, hc⟩
  obtain ⟨g, -, -⟩ := hc () (ZAdd.of 1) (fun d => isEmptyElim d) fun d => isEmptyElim d
  have : (1 : ℤ) ≤ 0 := ZAdd.le g
  omega

end NoCoend

end CategoryTheory.EnrichedSanity

end Tests
