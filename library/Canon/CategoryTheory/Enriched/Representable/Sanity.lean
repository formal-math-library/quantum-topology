import Canon.CategoryTheory.Enriched.Representable
import Canon.CategoryTheory.Enriched.CartesianClosed
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.SingleObj

universe w v u u₁

open CategoryTheory MonoidalCategory Limits Opposite

attribute [local instance] MonoidalClosed.enrichedCategorySelf

namespace CategoryTheory.RepresentableSanity

/-- A function into `Y`, as a map into `Y` with the indiscrete topology. -/
def toIndiscrete {X : TopCat.{v}} {Y : Type v} (f : X → Y) : X ⟶ TopCat.trivial.obj Y :=
  @TopCat.ofHom X Y _ ⊤ (@ContinuousMap.mk X Y _ ⊤ f continuous_top)

/-- The indiscrete topologies on the hom-sets of a category, as a topological
enrichment. -/
abbrev indiscreteEnrichment (C : Type u) [Category.{v} C] :
    EnrichedOrdinaryCategory TopCat.{v} C where
  Hom X Y := TopCat.trivial.obj (X ⟶ Y)
  id X := toIndiscrete fun _ => 𝟙 X
  comp X Y Z := toIndiscrete fun p => (p.1 : X ⟶ Y) ≫ (p.2 : Y ⟶ Z)
  id_comp X Y := TopCat.ext fun p => by exact Category.id_comp (p : X ⟶ Y)
  comp_id X Y := TopCat.ext fun p => by exact Category.comp_id (p : X ⟶ Y)
  assoc W X Y Z := TopCat.ext fun p => by
    exact Category.assoc (p.1 : W ⟶ X) (p.2.1 : X ⟶ Y) (p.2.2 : Y ⟶ Z)
  homEquiv :=
    { toFun := fun f => toIndiscrete fun _ => f
      invFun := fun g => g PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => TopCat.ext fun _ => rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := TopCat.ext fun _ => rfl

/-- The indiscrete topology on the hom-set of the multiplicative monoid `ℕ`, viewed as
a one-object category. -/
instance natEnriched : EnrichedOrdinaryCategory TopCat.{0} (SingleObj ℕ) :=
  indiscreteEnrichment (SingleObj ℕ)

/-- The multiplicative monoid `ℕ` as a one-object based topological category, with
indiscrete hom-space (`natEnriched`) and basepoint `0`. -/
instance natBased : HasZeroMorphisms (SingleObj ℕ) where
  zero _ _ := ⟨(0 : ℕ)⟩
  comp_zero f _ := Nat.zero_mul f
  zero_comp _ _ _ f := Nat.mul_zero f

/-- A type synonym of `SingleObj ℕ`, to carry the discrete topology on its hom-set. -/
def NatDiscrete : Type := SingleObj ℕ

instance : Category NatDiscrete := inferInstanceAs (Category (SingleObj ℕ))

/-- The discrete topology on the hom-set `ℕ` of `NatDiscrete`. -/
instance natDiscreteEnriched : EnrichedOrdinaryCategory TopCat.{0} NatDiscrete where
  Hom _ _ := TopCat.of ℕ
  id _ := TopCat.ofHom ⟨fun _ => (1 : ℕ), continuous_const⟩
  comp _ _ _ := TopCat.ofHom ⟨fun p => (p.2 : ℕ) * p.1, continuous_of_discreteTopology⟩
  id_comp _ _ := TopCat.ext fun p => by exact Nat.mul_one (p : ℕ)
  comp_id _ _ := TopCat.ext fun p => by exact Nat.one_mul (p : ℕ)
  assoc _ _ _ _ := TopCat.ext fun p => by
    exact (Nat.mul_assoc (p.2.2 : ℕ) (p.2.1 : ℕ) (p.1 : ℕ)).symm
  homEquiv :=
    { toFun := fun f => TopCat.ofHom ⟨fun _ => (f : ℕ), continuous_const⟩
      invFun := fun g => (g PUnit.unit : ℕ)
      left_inv := fun _ => rfl
      right_inv := fun _ => TopCat.ext fun _ => rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := TopCat.ext fun _ => rfl

/-- `NatDiscrete` is based, with basepoint `0`. -/
instance natDiscreteBased : HasZeroMorphisms NatDiscrete where
  zero _ _ := ⟨(0 : ℕ)⟩
  comp_zero f _ := Nat.zero_mul (f : ℕ)
  zero_comp _ _ _ f := Nat.mul_zero (f : ℕ)

/-- The identity-on-morphisms functor from `ℕ` with indiscrete hom-space to `ℕ` with
discrete hom-space. -/
def natToDiscrete : SingleObj ℕ ⥤ NatDiscrete where
  obj X := X
  map f := f

/-- The Euclidean topology on the hom-set `ℝ` of the multiplicative monoid `ℝ`, viewed as
a one-object category; composition is multiplication, continuous on `ℝ × ℝ`. -/
instance realEnriched : EnrichedOrdinaryCategory TopCat.{0} (SingleObj ℝ) where
  Hom _ _ := TopCat.of ℝ
  id _ := TopCat.ofHom ⟨fun _ => (1 : ℝ), continuous_const⟩
  comp _ _ _ := TopCat.ofHom ⟨fun p => (p.2 : ℝ) * p.1, continuous_snd.mul continuous_fst⟩
  id_comp _ _ := TopCat.ext fun p => by exact mul_one (p : ℝ)
  comp_id _ _ := TopCat.ext fun p => by exact one_mul (p : ℝ)
  assoc _ _ _ _ := TopCat.ext fun p => by
    exact (mul_assoc (p.2.2 : ℝ) (p.2.1 : ℝ) (p.1 : ℝ)).symm
  homEquiv :=
    { toFun := fun f => TopCat.ofHom ⟨fun _ => (f : ℝ), continuous_const⟩
      invFun := fun g => (g PUnit.unit : ℝ)
      left_inv := fun _ => rfl
      right_inv := fun _ => TopCat.ext fun _ => rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := TopCat.ext fun _ => rfl

/-- The multiplicative monoid `ℝ` as a one-object based topological category, with
Euclidean hom-space (`realEnriched`) and basepoint `0`. -/
instance realBased : HasZeroMorphisms (SingleObj ℝ) where
  zero _ _ := ⟨(0 : ℝ)⟩
  comp_zero f _ := zero_mul (M₀ := ℝ) f
  zero_comp _ _ _ f := mul_zero (M₀ := ℝ) f

/-- In a based category, if the identity of `X` is the basepoint then every hom-set out of `X` is
a point: `X` is a zero object.
Catalogue: ht-def-based-category. -/
theorem subsingleton_hom_of_id_eq_zero {C : Type u} [Category.{v} C]
    [EnrichedOrdinaryCategory TopCat.{v} C] [HasZeroMorphisms C] (X Y : C) (h : 𝟙 X = 0) :
    Subsingleton (X ⟶ Y) :=
  ⟨fun f g => by rw [← Category.id_comp f, ← Category.id_comp g, h, zero_comp, zero_comp]⟩

/-- A one-object category whose endomorphisms form a nontrivial group admits no based structure:
no group element absorbs composition.
Catalogue: ht-def-based-category. -/
theorem singleObj_group_not_based (G : Type) [Group G] [Nontrivial G]
    [EnrichedOrdinaryCategory TopCat.{0} (SingleObj G)] [HasZeroMorphisms (SingleObj G)] :
    False := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨z, hz⟩ : ∃ z : G, z = (0 : SingleObj.star G ⟶ SingleObj.star G) := ⟨_, rfl⟩
  have h : g * z = 1 * z := by
    subst hz
    rw [one_mul]
    exact (zero_comp : (0 : SingleObj.star G ⟶ SingleObj.star G) ≫
      (g : SingleObj.star G ⟶ SingleObj.star G) = 0)
  exact hg (mul_right_cancel h)

/-- The basepoint of a based category need not be the identity: in `ℕ` (multiplicative,
basepoint `0`) the identity `1` is not the basepoint.
Catalogue: ht-def-based-category. -/
theorem natBased_id_ne_zero :
    (𝟙 (SingleObj.star ℕ) : SingleObj.star ℕ ⟶ SingleObj.star ℕ) ≠ 0 :=
  fun h => one_ne_zero (α := ℕ) h

/-- The identity functor of a based category is continuous.
Catalogue: ht-def-based-category. -/
theorem isBasedContinuous_id (C : Type u) [Category.{v} C] [EnrichedOrdinaryCategory TopCat.{v} C]
    [HasZeroMorphisms C] :
    (𝟭 C).IsBasedContinuous :=
  { map_zero := fun _ _ => rfl
    exists_continuous := fun _ _ => ⟨𝟙 _, fun _ => (Category.comp_id _).symm⟩ }

/-- The functor `SingleObj ℕ ⥤ SingleObj ℕ` of the trivial monoid map `n ↦ 1` is not continuous
in the based sense: it sends the basepoint `0` to `1`, although every map of its indiscrete
hom-spaces is continuous.
Catalogue: ht-def-based-category. -/
theorem not_isBasedContinuous_one : ¬ (SingleObj.mapHom ℕ ℕ 1).IsBasedContinuous := by
  intro h
  have h0 := h.map_zero (SingleObj.star ℕ) (SingleObj.star ℕ)
  exact one_ne_zero (α := ℕ) h0

/-- The squaring functor `SingleObj ℕ ⥤ SingleObj ℕ` of the monoid map `n ↦ n ^ 2` is
continuous in the based sense: it sends the basepoint `0` to `0`, and every map of the indiscrete
hom-spaces is continuous.
Catalogue: ht-def-based-category. -/
theorem isBasedContinuous_sq :
    (SingleObj.mapHom ℕ ℕ (powMonoidHom 2)).IsBasedContinuous where
  map_zero _ _ := zero_pow two_ne_zero (M₀ := ℕ)
  exists_continuous X Y := ⟨toIndiscrete fun g =>
      (SingleObj.mapHom ℕ ℕ (powMonoidHom 2)).map (g : X ⟶ Y),
    fun _ => TopCat.ext fun _ => rfl⟩

/-- A based functor need not be continuous: the identity-on-morphisms functor from `ℕ` with
indiscrete hom-space to `ℕ` with discrete hom-space sends the basepoint `0` to `0`, but a
continuous map from an indiscrete space to a discrete one is constant, so it does not restrict to
the identity of `ℕ`.
Catalogue: ht-def-based-category. -/
theorem natToDiscrete_map_zero_and_not_isBasedContinuous :
    natToDiscrete.map (0 : SingleObj.star ℕ ⟶ SingleObj.star ℕ) = 0 ∧
      ¬ natToDiscrete.IsBasedContinuous := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨φ, hφ⟩ := h.exists_continuous (SingleObj.star ℕ) (SingleObj.star ℕ)
  have hv : ∀ n : ℕ, φ n = n := fun n => (ConcreteCategory.congr_hom (hφ n) PUnit.unit).symm
  have ho := φ.hom.continuous.isOpen_preimage ({0} : Set ℕ) (isOpen_discrete ({0} : Set ℕ))
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h0 | h1
  · exact Set.eq_empty_iff_forall_notMem.1 h0 (0 : ℕ) (hv 0)
  · exact Nat.one_ne_zero ((hv 1).symm.trans (Set.eq_univ_iff_forall.1 h1 (1 : ℕ)))

/-- The squaring functor `SingleObj ℝ ⥤ SingleObj ℝ` of the monoid map `x ↦ x ^ 2`, on the
multiplicative monoid `ℝ` with the Euclidean topology on its hom-space and basepoint `0`, is
continuous in the based sense: `0 ^ 2 = 0`, and `x ↦ x ^ 2` is a continuous map `ℝ → ℝ` of
hom-spaces (the continuity clause is checked, not automatic).
Catalogue: ht-def-based-category. -/
theorem isBasedContinuous_realSq :
    (SingleObj.mapHom ℝ ℝ (powMonoidHom 2)).IsBasedContinuous where
  map_zero _ _ := zero_pow two_ne_zero (M₀ := ℝ)
  exists_continuous _ _ := ⟨TopCat.ofHom ⟨fun x : ℝ => x ^ 2, continuous_pow 2⟩,
    fun _ => TopCat.ext fun _ => rfl⟩

/-- For an ordinary category, viewed as enriched in `Type`, the represented functor `F_j` acts on
`f : k ⟶ l` by postcomposition: it is Mathlib's `coyoneda.obj (op j)`.
Catalogue: ht-con-representable-enriched-functor. -/
theorem closedEnrichedCoyoneda_map_type {C : Type u} [Category.{v} C] (j k l : C) (f : k ⟶ l) :
    letI := enrichedCategoryTypeOfCategory C
    (closedEnrichedCoyoneda (Type v) j).map k l f = (coyoneda.obj (op j)).map f :=
  rfl

section General

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {J : Type u₁} [EnrichedCategory V J]

/-- The special element `Id_j ∈ F_j(j)` acts as the identity: the action of `F_j`,
`F_j(j) ⊗ J(j, k) → F_j(k)`, restricted along `Id_j`, is the identity of `J(j, k)`.
Catalogue: ht-con-representable-enriched-functor. -/
theorem closedEnrichedCoyoneda_unit (j k : J) :
    (λ_ (j ⟶[V] k)).inv ≫ eId V j ▷ (j ⟶[V] k) ≫
      MonoidalClosed.uncurry ((closedEnrichedCoyoneda V j).map j k) = 𝟙 (j ⟶[V] k) := by
  change (λ_ (j ⟶[V] k)).inv ≫ eId V j ▷ (j ⟶[V] k) ≫
    MonoidalClosed.uncurry (MonoidalClosed.curry (eComp V j j k)) = 𝟙 _
  rw [MonoidalClosed.uncurry_curry]
  exact e_id_comp V j k

/-- For a cartesian closed `V`, the represented `V`-functor `F_j` is the frozen
`enrichedCoyoneda V j` of `Canon.CategoryTheory.Enriched.CartesianClosed` (Riehl–Verity A.2.7):
the two declarations agree where both are defined.
Catalogue: ht-con-representable-enriched-functor. -/
theorem closedEnrichedCoyoneda_eq_enrichedCoyoneda (V : Type u) [Category.{w} V]
    [CartesianMonoidalCategory V] [MonoidalClosed V] {C : Type u₁} [EnrichedCategory V C]
    (c : C) :
    closedEnrichedCoyoneda V c = enrichedCoyoneda V c :=
  rfl

variable {V}

/-- `κ_i` at `i`, restricted along `Id_i ∈ J(i, i)`, is the identity of `Y(i)`.
Catalogue: ht-con-natural-map-i-f-i-y-i-y. -/
theorem fromCoyonedaTensor_unit (Y : EnrichedFunctor V J V) (i : J) :
    (ρ_ (Y.obj i)).inv ≫ Y.obj i ◁ eId V i ≫ Y.fromCoyonedaTensor V i i = 𝟙 (Y.obj i) := by
  change (ρ_ (Y.obj i)).inv ≫ Y.obj i ◁ eId V i ≫ MonoidalClosed.uncurry (Y.map i i) = _
  rw [← MonoidalClosed.uncurry_natural_left, Y.map_id, MonoidalClosed.enrichedCategorySelf_id,
    MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry, Iso.inv_hom_id]

/-- `κ_i` is `V`-natural in `j`. Acting by a composite `J(i, j) ⊗ J(j, k) → J(i, k)` is acting
by `J(i, j)` and then by `J(j, k)`. So `κ_i` is a map of `V`-functors `Y(i) ⊗ F_i → Y`.
Catalogue: ht-con-natural-map-i-f-i-y-i-y. -/
theorem fromCoyonedaTensor_naturality (Y : EnrichedFunctor V J V) (i j k : J) :
    Y.obj i ◁ eComp V i j k ≫ Y.fromCoyonedaTensor V i k =
      (α_ _ _ _).inv ≫ Y.fromCoyonedaTensor V i j ▷ (j ⟶[V] k) ≫
        Y.fromCoyonedaTensor V j k := by
  have key : ∀ {A B E X Z : V} (g : X ⟶ (ihom A).obj B) (h : Z ⟶ (ihom B).obj E),
      A ◁ (g ⊗ₘ h) ≫ MonoidalClosed.compTranspose A B E =
        (α_ A X Z).inv ≫ MonoidalClosed.uncurry g ▷ Z ≫ MonoidalClosed.uncurry h := by
    intro A B E X Z g h
    rw [MonoidalClosed.compTranspose_eq, tensorHom_def, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, associator_inv_naturality_right_assoc,
      associator_inv_naturality_middle_assoc, whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_eq]
    exact congrArg (fun t => (α_ A X Z).inv ≫ MonoidalClosed.uncurry g ▷ Z ≫ t)
      (MonoidalClosed.uncurry_eq h).symm
  change Y.obj i ◁ eComp V i j k ≫ MonoidalClosed.uncurry (Y.map i k) =
    (α_ _ _ _).inv ≫ MonoidalClosed.uncurry (Y.map i j) ▷ (j ⟶[V] k) ≫
      MonoidalClosed.uncurry (Y.map j k)
  rw [← MonoidalClosed.uncurry_natural_left, Y.map_comp, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.enrichedCategorySelf_comp, MonoidalClosed.comp_eq,
    MonoidalClosed.uncurry_curry]
  exact key _ _

end General

section Coend

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] {J : Type u₁} [EnrichedCategory V J]

/-- The leg at `j` of the cowedge of the maps `κ_i` at `j`, restricted along `Id_j ∈ J(j, j)`, is
the identity element `Id_{Y(j)} ∈ V(Y(j), Y(j))`: the cowedge has vertex `Y(j)` and its legs are
the structure maps of `Y`, which preserve identities.
Catalogue: ht-con-natural-map-i-f-i-y-i-y. -/
theorem eId_comp_coyonedaCowedge_ι (Y : EnrichedFunctor V J V) (j : J) :
    eId V j ≫ (Y.coyonedaCowedge V j).ι j = eId V (Y.obj j) :=
  Y.map_id j

/-- The induced map out of the coend factors the structure maps of `Y` through the coend legs:
the leg at `i` followed by the map `∫^i J(i, j) ⊗ Y(i) → Y(j)` is `Y : J(i, j) → V(Y(i), Y(j))`.
Catalogue: ht-con-natural-map-i-f-i-y-i-y. -/
theorem fromCoyonedaCoend_fac (Y : EnrichedFunctor V J V) (j : J)
    [HasEnrichedCoend (closedEnrichedCoyoneda V (op j)) Y] (i : J) :
    (enrichedCoendCowedge (closedEnrichedCoyoneda V (op j)) Y).ι i ≫ (ρ_ _).inv ≫
        _ ◁ MonoidalClosed.curry' (Y.fromCoyonedaCoend V j) ≫
          eComp V (Y.obj i) (enrichedCoend (closedEnrichedCoyoneda V (op j)) Y) (Y.obj j) =
      Y.map i j := by
  have key := (HasEnrichedCoend.exists_isUniversal.choose_spec.underlying
    (Y.coyonedaCowedge V j)).exists.choose_spec i
  rw [← MonoidalClosed.curry'_uncurry' (HasEnrichedCoend.exists_isUniversal.choose_spec.underlying
    (Y.coyonedaCowedge V j)).exists.choose] at key
  exact key

/-- The induced map out of the coend is the unique one factoring the structure maps of `Y`
through the coend legs: any point `g : 𝟙 → V(∫^i J(i, j) ⊗ Y(i), Y(j))` whose composites with the
legs are `Y : J(i, j) → V(Y(i), Y(j))` is the transpose of `fromCoyonedaCoend V Y j`.
Catalogue: ht-con-natural-map-i-f-i-y-i-y. -/
theorem fromCoyonedaCoend_unique (Y : EnrichedFunctor V J V) (j : J)
    [HasEnrichedCoend (closedEnrichedCoyoneda V (op j)) Y]
    (g : 𝟙_ V ⟶ (ihom (enrichedCoend (closedEnrichedCoyoneda V (op j)) Y)).obj (Y.obj j))
    (hg : ∀ i : J, (enrichedCoendCowedge (closedEnrichedCoyoneda V (op j)) Y).ι i ≫ (ρ_ _).inv ≫
        _ ◁ g ≫ eComp V (Y.obj i) (enrichedCoend (closedEnrichedCoyoneda V (op j)) Y) (Y.obj j) =
      Y.map i j) :
    g = MonoidalClosed.curry' (Y.fromCoyonedaCoend V j) :=
  (HasEnrichedCoend.exists_isUniversal.choose_spec.underlying (Y.coyonedaCowedge V j)).unique hg
    (fromCoyonedaCoend_fac Y j)

end Coend

end CategoryTheory.RepresentableSanity
