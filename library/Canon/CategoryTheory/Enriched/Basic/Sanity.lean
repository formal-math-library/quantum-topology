import Canon.CategoryTheory.Enriched.Basic
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Filter.Cocardinal

universe u u₁ u₂ v w

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.EnrichedBasicSanity

/-- `Set` (`Type u`) is closed symmetric monoidal under the cartesian product, with
internal hom the functions `X → Y` and counit the evaluation `(x, f) ↦ f x`. -/
theorem type_closedSymmetric (X Y : Type u) (x : X) (f : X ⟶ Y) :
    Nonempty (SymmetricCategory (Type u)) ∧ (ihom X).obj Y = (X ⟶ Y) ∧
      (ihom.ev X).app Y ((x, f) : X × (X ⟶ Y)) = f x :=
  ⟨⟨inferInstance⟩, rfl, rfl⟩

/-- The adjunction `X ⊗ - ⊣ ihom X` on `Set` is function currying, `curry f y x =
f (x, y)`. -/
theorem curry_type (X Y Z : Type u) (f : X ⊗ Y ⟶ Z) (x : X) (y : Y) :
    (show X ⟶ Z from MonoidalClosed.curry f y) x = f (x, y) :=
  rfl

/-- Characterisation: for `adj : F ⊣ G` with `F` strong monoidal, the induced lax structure
`adj.rightAdjointLaxMonoidal` on `G` makes `adj` a monoidal adjunction, and the unit of `G` is the
mate `𝟙 ⟶ G(F 𝟙) ⟶ G 𝟙` of the inverse unit of `F`. -/
theorem isMonoidal_rightAdjointLaxMonoidal {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{w} D] [MonoidalCategory D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [F.Monoidal] :
    letI := adj.rightAdjointLaxMonoidal
    adj.IsMonoidal ∧
      Functor.LaxMonoidal.ε G = adj.unit.app _ ≫ G.map (Functor.OplaxMonoidal.η F) :=
  letI := adj.rightAdjointLaxMonoidal
  ⟨inferInstance, Adjunction.IsMonoidal.leftAdjoint_ε⟩

/-- Example: the free-module/forgetful adjunction `Set ⇄ R-Mod` is a strong monoidal adjunction
(the free functor is strong monoidal, the forgetful functor gets the induced lax structure). -/
theorem moduleCat_adj_isMonoidal (R : Type u) [CommRing R] :
    letI := (ModuleCat.adj R).rightAdjointLaxMonoidal
    (ModuleCat.adj R).IsMonoidal :=
  inferInstance

local instance (a b : Discrete PUnit.{u + 1}) : Unique (a ⟶ b) :=
  ⟨⟨eqToHom (Subsingleton.elim _ _)⟩, fun _ => Subsingleton.elim _ _⟩

/-- The hom-object of the free `V`-category on the one-object category `*` is the unit
`𝟙_ V`. -/
theorem freeEnrichedHom_punit (V : Type u₁) [Category.{w} V] [MonoidalCategory V]
    [∀ a b : Discrete PUnit.{u + 1}, HasCoproduct fun _ : a ⟶ b => 𝟙_ V] (a : Discrete PUnit) :
    Nonempty (freeEnrichedHom V a a ≅ 𝟙_ V) :=
  ⟨coproductUniqueIso _⟩

section FreeType

variable {C : Type u₁} [Category.{v} C]

/-- The summand of `∐_{C(a,b)} 𝟙` indexed by `f`, in `Type v`. -/
noncomputable def ιu {a b : C} (f : a ⟶ b) : freeEnrichedHom (Type v) a b :=
  Sigma.ι (fun _ : a ⟶ b => 𝟙_ (Type v)) f PUnit.unit

/-- The index of an element of `∐_{C(a,b)} 𝟙` in `Type v`. -/
noncomputable def decode {a b : C} (x : freeEnrichedHom (Type v) a b) : a ⟶ b :=
  ((Types.coproductIso.{v, 0} (fun _ : a ⟶ b => 𝟙_ (Type v))).hom x).1

lemma decode_ιu {a b : C} (f : a ⟶ b) : decode (ιu.{u₁, v} f) = f := by
  simp [decode, ιu]

lemma ιu_decode {a b : C} (x : freeEnrichedHom (Type v) a b) : ιu (decode x) = x := by
  obtain ⟨⟨f, ⟨⟩⟩, rfl⟩ : ∃ y, (Types.coproductIso.{v, 0}
      (fun _ : a ⟶ b => 𝟙_ (Type v))).inv y = x :=
    ⟨(Types.coproductIso.{v, 0} _).hom x, by simp⟩
  change ιu (decode (ιu f)) = ιu f
  rw [decode_ιu]

/-- The free `Type`-category on `C`, composing by reindexing summands. -/
noncomputable def freeType (C : Type u₁) [Category.{v} C] : FreeEnrichedCategory (Type v) C where
  comp a b c := ↾fun (p : freeEnrichedHom (Type v) a b × freeEnrichedHom (Type v) b c) =>
    ιu (decode p.1 ≫ decode p.2)
  ι_comp {a b c} f g := ConcreteCategory.hom_ext _ _ fun _ => by
    change ιu (decode (ιu f) ≫ decode (ιu g)) = ιu (f ≫ g)
    rw [decode_ιu, decode_ιu]
  id_comp a b := ConcreteCategory.hom_ext _ _ fun x => by
    change ιu (decode (ιu (𝟙 a)) ≫ decode x) = x
    rw [decode_ιu, Category.id_comp, ιu_decode]
  comp_id a b := ConcreteCategory.hom_ext _ _ fun x => by
    change ιu (decode x ≫ decode (ιu (𝟙 b))) = x
    rw [decode_ιu, Category.comp_id, ιu_decode]
  assoc a b c d := ConcreteCategory.hom_ext _ _ fun p => by
    change ιu (decode (ιu (decode p.1 ≫ decode p.2.1)) ≫ decode p.2.2) =
      ιu (decode p.1 ≫ decode (ιu (decode p.2.1 ≫ decode p.2.2)))
    rw [decode_ιu, decode_ιu, Category.assoc]

/-- Existence: over `V = Set` the free `V`-category structure exists on every category (the laws
of the structure are satisfiable as stated). -/
theorem freeEnrichedCategory_type_nonempty (C : Type u₁) [Category.{v} C] :
    Nonempty (FreeEnrichedCategory (Type v) C) :=
  ⟨freeType C⟩

end FreeType

section LeftLinear

open MonoidalLeftAction Functor.LaxLeftLinear

/-- A lax linear functor whose lineators are isomorphisms is linear. -/
@[instance_reducible]
noncomputable def leftLinearOfIsIso {C : Type u} [Category.{w} C] [MonoidalCategory C]
    {D : Type u₁} [Category.{v} D] {D' : Type u₂} [Category.{v} D'] [MonoidalLeftAction C D]
    [MonoidalLeftAction C D'] {F : D ⥤ D'} (L : F.LaxLeftLinear C)
    (h : ∀ (c : C) (d : D), IsIso (μₗ F c d)) : F.LeftLinear C where
  toLaxLeftLinear := L
  δₗ c d := inv (μₗ F c d)
  δₗ_naturality_left f d := by
    rw [IsIso.eq_inv_comp, ← μₗ_naturality_left_assoc, IsIso.hom_inv_id, Category.comp_id]
  δₗ_naturality_right c _ _ f := by
    rw [IsIso.eq_inv_comp, ← μₗ_naturality_right_assoc, IsIso.hom_inv_id, Category.comp_id]
  δₗ_associativity c c' d := by
    rw [IsIso.inv_comp_eq, μₗ_associativity_assoc, IsIso.hom_inv_id_assoc, ← actionHomRight_comp,
      IsIso.hom_inv_id, actionHomRight_id, Category.comp_id]
  δₗ_unitality_inv d := by
    rw [IsIso.eq_comp_inv, μₗ_unitality_inv]
  μₗ_comp_δₗ c d := IsIso.hom_inv_id _
  δₗ_comp_μₗ c d := IsIso.inv_hom_id _

end LeftLinear

/-- The cartesian product, with lineators the associator and the shuffle. -/
noncomputable def tensorBilinear : (curriedTensor (Type u)).Bilinear (Type u) where
  linearLeft n :=
    { μₗ v m := (α_ v m n).inv
      δₗ v m := (α_ v m n).hom
      μₗ_naturality_left := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      μₗ_naturality_right := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      μₗ_associativity := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      μₗ_unitality := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      δₗ_naturality_left := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      δₗ_naturality_right := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      δₗ_associativity := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      δₗ_unitality_inv := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      μₗ_comp_δₗ _ _ := Iso.inv_hom_id _
      δₗ_comp_μₗ _ _ := Iso.hom_inv_id _ }
  linearRight m :=
    { μₗ v n := ↾fun (p : v × (m × n)) => (p.2.1, (p.1, p.2.2))
      δₗ v n := ↾fun (p : m × (v × n)) => (p.2.1, (p.1, p.2.2))
      μₗ_naturality_left := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      μₗ_naturality_right := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      μₗ_associativity := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      μₗ_unitality := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      δₗ_naturality_left := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      δₗ_naturality_right := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      δₗ_associativity := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      δₗ_unitality_inv := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      μₗ_comp_δₗ := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      δₗ_comp_μₗ := by intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl }
  linearLeft_naturality _ _ _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  linearRight_naturality _ _ _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  compatibility _ _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Characterisation (main example): the cartesian product `Set × Set → Set` is `Set`-bilinear
for the action of `Set` on itself, with the associator and the shuffle as lineators. -/
theorem curriedTensor_type_bilinear : Nonempty ((curriedTensor (Type u)).Bilinear (Type u)) :=
  ⟨tensorBilinear⟩

section SymmetricBilinear

open MonoidalLeftAction

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]

/-- The tensor product of a symmetric monoidal `V`, with lineators the associator and
`v ⊗ (m ⊗ n) ≅ (v ⊗ m) ⊗ n ≅ (m ⊗ v) ⊗ n ≅ m ⊗ (v ⊗ n)` (through the symmetry). -/
noncomputable def symmetricTensorBilinear : (curriedTensor V).Bilinear V where
  linearLeft n := leftLinearOfIsIso { μₗ v m := (α_ v m n).inv } fun v m =>
    (inferInstance : IsIso (α_ v m n).inv)
  linearRight m := leftLinearOfIsIso
    { μₗ v n := (α_ v m n).inv ≫ (β_ v m).hom ▷ n ≫ (α_ m v n).hom
      μₗ_naturality_left := by
        intros
        simp only [curriedTensor_obj_obj, selfLeftAction_actionObj,
          selfLeftAction_actionHomLeft, whiskerRight_tensor, Category.assoc,
          Iso.hom_inv_id_assoc, curriedTensor_obj_map, Iso.cancel_iso_inv_left]
        rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left]
        monoidal
      μₗ_naturality_right := by
        intros
        simp only [curriedTensor_obj_obj, selfLeftAction_actionObj, curriedTensor_obj_map,
          selfLeftAction_actionHomRight, Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          associator_naturality_right]
      μₗ_associativity := by
        intros
        simp only [curriedTensor_obj_obj, selfLeftAction_actionObj,
          BraidedCategory.braiding_tensor_left_hom, comp_whiskerRight, whisker_assoc,
          Category.assoc, pentagon_inv_hom_hom_hom_inv_assoc, selfLeftAction_actionAssocIso,
          curriedTensor_obj_map, pentagon, selfLeftAction_actionHomRight, whiskerLeft_comp,
          whiskerRight_tensor, pentagon_hom_inv_inv_inv_inv_assoc]
      μₗ_unitality := by
        intros
        simp only [curriedTensor_obj_obj, selfLeftAction_actionObj,
          selfLeftAction_actionUnitIso, braiding_tensorUnit_left, comp_whiskerRight,
          leftUnitor_whiskerRight, Category.assoc, triangle_assoc_comp_right_inv,
          Iso.inv_hom_id_assoc, curriedTensor_obj_map, whiskerLeft_inv_hom, Category.comp_id] }
    fun v n => (inferInstance : IsIso ((α_ v m n).inv ≫ (β_ v m).hom ▷ n ≫ (α_ m v n).hom))
  linearLeft_naturality v m n n' g := by
    change v ◁ m ◁ g ≫ (α_ v m n').inv = (α_ v m n).inv ≫ (v ⊗ m) ◁ g
    rw [associator_inv_naturality_right]
  linearRight_naturality v m m' f n := by
    change v ◁ f ▷ n ≫ (α_ v m' n).inv ≫ (β_ v m').hom ▷ n ≫ (α_ m' v n).hom =
      ((α_ v m n).inv ≫ (β_ v m).hom ▷ n ≫ (α_ m v n).hom) ≫ f ▷ (v ⊗ n)
    simp only [whiskerRight_tensor, Category.assoc, Iso.hom_inv_id_assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc]
  compatibility v w m n := by
    have h : (β_ v w).hom ▷ m ▷ n ≫ (β_ w v).hom ▷ m ▷ n = 𝟙 _ := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, SymmetricCategory.symmetry]
      simp only [id_whiskerRight]
    change (α_ v w (m ⊗ n)).hom ≫ v ◁ ((α_ w m n).inv ≫ (β_ w m).hom ▷ n ≫ (α_ m w n).hom) ≫
        (α_ v m (w ⊗ n)).inv =
      (β_ v w).hom ▷ (m ⊗ n) ≫ (α_ w v (m ⊗ n)).hom ≫ w ◁ (α_ v m n).inv ≫
        (α_ w (v ⊗ m) n).inv ≫ (β_ w (v ⊗ m)).hom ▷ n ≫ (α_ (v ⊗ m) w n).hom
    simp only [whiskerLeft_comp, Category.assoc, whiskerRight_tensor,
      BraidedCategory.braiding_tensor_right_hom, comp_whiskerRight, whisker_assoc,
      pentagon_inv_inv_hom_hom_inv, pentagon_inv_assoc, Iso.hom_inv_id_assoc, reassoc_of% h,
      pentagon_inv_hom_hom_hom_inv_assoc]

/-- Characterisation: the tensor product `V × V → V` of any symmetric monoidal `V` is
`V`-bilinear for the action of `V` on itself. The compatibility law holds by the hexagon and
the symmetry `β_{w,v} ∘ β_{v,w} = 1`, so it is tested against coherence, not only in `Set`. -/
theorem curriedTensor_bilinear : Nonempty ((curriedTensor V).Bilinear V) :=
  ⟨symmetricTensorBilinear V⟩

end SymmetricBilinear

/-- The identity `V`-functor is a `V`-equivalence. -/
theorem id_isEquivalence (V : Type u) [Category.{w} V] [MonoidalCategory V] (C : Type u₁)
    [EnrichedCategory V C] : (EnrichedFunctor.id V C).IsEquivalence where
  essSurj d := ⟨d, ⟨Iso.refl _⟩⟩
  fullyFaithful c c' := by
    change IsIso (𝟙 (c ⟶[V] c'))
    infer_instance

/-- Agreement: over `V = Set`, a `V`-equivalence is bijective on hom-sets. -/
theorem isEquivalence_type_bijective {C : Type u₁} [EnrichedCategory (Type v) C] {D : Type u₂}
    [EnrichedCategory (Type v) D] {F : EnrichedFunctor (Type v) C D} (h : F.IsEquivalence)
    (c c' : C) : Function.Bijective (F.map c c') :=
  (isIso_iff_bijective _).1 (h.fullyFaithful c c')

section NonInstance

attribute [local instance] enrichedCategoryTypeOfCategory

/-- The unique `Set`-functor from the empty category to the one-object discrete category. -/
def emptyToPoint : EnrichedFunctor (Type) (Discrete PEmpty.{1}) (Discrete PUnit.{1}) where
  obj _ := ⟨PUnit.unit⟩
  map X _ := X.as.elim
  map_id X := X.as.elim
  map_comp X := X.as.elim

/-- Non-instance: the `Set`-functor from the empty category to the point is `Set`-fully faithful
but not a `V`-equivalence (it is not essentially surjective). -/
theorem emptyToPoint_not_isEquivalence : ¬ emptyToPoint.IsEquivalence := fun h => by
  obtain ⟨c, -⟩ := h.essSurj ⟨PUnit.unit⟩
  exact c.as.elim

end NonInstance

section TopG

variable {G : Type u} [Group G] (X Y : Action TopCat.{v} G)

/-- The points of `Top^G(X, Y)` are exactly the `G`-equivariant continuous maps
`X → Y` (the morphisms of `Top^G`), compatibly with the underlying continuous maps. -/
theorem equivariantMapSpace_equiv : ∃ e : Action.equivariantMapSpace X Y ≃ (X ⟶ Y),
    ∀ f, (e f).hom.hom = f.1 :=
  ⟨{ toFun f := Action.Hom.mk (TopCat.ofHom f.1) fun g =>
        ConcreteCategory.hom_ext _ _ fun x => DFunLike.congr_fun (f.2 g) x
     invFun φ := (⟨φ.hom.hom, fun g => ContinuousMap.ext fun x =>
        ConcreteCategory.congr_hom (φ.comm g) x⟩ :
          {f : C(X.V, Y.V) // ∀ g : G, f.comp (X.ρ g).hom = (Y.ρ g).hom.comp f})
     left_inv _ := rfl
     right_inv _ := rfl }, fun _ => rfl⟩

end TopG

/-- Degenerate case: for the trivial group, every continuous map is equivariant, and
`Top^G(X, Y)` is homeomorphic to the k-ification `k(C(X, Y))` of the whole mapping space. -/
theorem equivariantMapSpace_punit (X Y : Action TopCat.{v} PUnit.{u + 1}) :
    Nonempty (Action.equivariantMapSpace X Y ≃ₜ
      (TopCat.toCompactlyGenerated.{v, v}.obj (TopCat.of C(X.V, Y.V))).toTop) := by
  have h : ∀ f : C(X.V, Y.V), ∀ g : PUnit.{u + 1},
      f.comp (X.ρ g).hom = (Y.ρ g).hom.comp f := fun f g => by
    obtain rfl : g = 1 := rfl
    rw [X.ρ.map_one, Y.ρ.map_one]
    rfl
  let e : {f : C(X.V, Y.V) // ∀ g : PUnit.{u + 1}, f.comp (X.ρ g).hom = (Y.ρ g).hom.comp f} ≃ₜ
      C(X.V, Y.V) :=
    { toFun := Subtype.val
      invFun f := ⟨f, h f⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  exact ⟨TopCat.homeoOfIso
    (CompactlyGenerated.compactlyGeneratedToTop.mapIso
      (TopCat.toCompactlyGenerated.{v, v}.mapIso (TopCat.isoOfHomeo e)))⟩

/-- For `G = ℤˣ` acting trivially, `X` a point and `Y` the reals with the topology whose
open sets are those missing `0` or with countable complement, `Top^G(X, Y)` is a k-space. The
subspace topology of `C(X, Y)` is not: it is that of `Y`, in which `{0}` is not open although
every compact subset of `Y` is finite. -/
theorem equivariantMapSpace_isK_cocountable :
    UCompactlyGeneratedSpace.{0} (Action.equivariantMapSpace
      (Action.trivial ℤˣ (TopCat.of PUnit.{1}))
      (Action.trivial ℤˣ (@TopCat.of ℝ (nhdsAdjoint 0 Filter.cocountable)))) :=
  (TopCat.toCompactlyGenerated.{0, 0}.obj _).is_compactly_generated

section Conj

variable {G : Type u} [Group G] {X : Type u₁} {Y : Type u₂} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X]
  [ContinuousConstSMul G Y]

/-- The `G`-fixed points of the conjugation action on `map(X, Y)` are exactly the
`G`-equivariant maps. -/
theorem mem_fixedPoints_conjAction_iff (f : C(X, Y)) :
    f ∈ @MulAction.fixedPoints G C(X, Y) _ (ContinuousMap.conjAction G X Y) ↔
      ∀ (g : G) (x : X), f (g • x) = g • f x := by
  change (∀ g : G, (ContinuousMap.conjAction G X Y).smul g f = f) ↔ _
  constructor
  · intro h g x
    have := DFunLike.congr_fun (h g) (g • x)
    change g • f (g⁻¹ • g • x) = f (g • x) at this
    rw [inv_smul_smul] at this
    exact this.symm
  · intro h g
    refine ContinuousMap.ext fun x => ?_
    change g • f (g⁻¹ • x) = f x
    rw [← h, smul_inv_smul]

/-- Characterisation: at a point fixed by `g`, `g • f` takes the value `g • f(x₀)` (the action
moves values, not only arguments). -/
theorem conjAction_apply_of_smul_eq (g : G) (f : C(X, Y)) {x₀ : X} (hx : g • x₀ = x₀) :
    (ContinuousMap.conjAction G X Y).smul g f x₀ = g • f x₀ := by
  change g • f (g⁻¹ • x₀) = g • f x₀
  rw [inv_smul_eq_iff.mpr hx.symm]

/-- The `G`-fixed points of the conjugation action on the based mapping space `F(X, Y)`
are exactly the based `G`-maps. -/
theorem mem_fixedPoints_basedConjAction_iff {x₀ : X} {y₀ : Y} (hx : ∀ g : G, g • x₀ = x₀)
    (hy : ∀ g : G, g • y₀ = y₀) (f : ContinuousMap.BasedMap x₀ y₀) :
    f ∈ @MulAction.fixedPoints G (ContinuousMap.BasedMap x₀ y₀) _
        (ContinuousMap.basedConjAction hx hy) ↔
      ∀ (g : G) (x : X), f.1 (g • x) = g • f.1 x := by
  change (∀ g : G, (ContinuousMap.basedConjAction hx hy).smul g f = f) ↔ _
  constructor
  · intro h g x
    have := DFunLike.congr_fun (congrArg Subtype.val (h g)) (g • x)
    change g • f.1 (g⁻¹ • g • x) = f.1 (g • x) at this
    rw [inv_smul_smul] at this
    exact this.symm
  · intro h g
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    change g • f.1 (g⁻¹ • x) = f.1 x
    rw [← h, smul_inv_smul]

/-- Degenerate case: when `G` acts trivially on `X`, the conjugation action on `map(X, Y)` is
Mathlib's pointwise action on values. -/
theorem conjAction_smul_of_trivial (hX : ∀ (g : G) (x : X), g • x = x) (g : G) (f : C(X, Y)) :
    (ContinuousMap.conjAction G X Y).smul g f = g • f := by
  refine ContinuousMap.ext fun x => ?_
  change g • f (g⁻¹ • x) = g • f x
  rw [hX]

end Conj

/-- Model: the free `Set`-category on the walking composable pair `0 → 1 → 2` (the poset
`Fin 3`): hom-sets `∐_{C(a,b)} *`, composition reindexing summands (Riehl, Example 3.3.4).
Catalogue: ht-con-free-enriched-category. -/
noncomputable def fin_prepWitness : FreeEnrichedCategory (Type) (Fin 3) :=
  freeType (Fin 3)

/-- Model: the tensor product of abelian groups `A ⊗ B` is `Ab`-bilinear for the action of `Ab`
on itself, with lineators the associator and the symmetry-twisted associator (Riehl, p. 120).
Catalogue: ht-def-v-bilinear-functor-encoding-of-a-two-variable-v-adjunction. -/
noncomputable def tensorAb_prepWitness :
    (curriedTensor (ModuleCat.{0} ℤ)).Bilinear (ModuleCat.{0} ℤ) :=
  symmetricTensorBilinear (ModuleCat.{0} ℤ)

section Equivalence

attribute [local instance] enrichedCategoryTypeOfCategory

/-- The `Set`-functor from the point to the codiscrete category on `Bool`, picking `true`. -/
def pointToCodiscreteBool_prep :
    EnrichedFunctor (Type) (Discrete PUnit.{1}) (Codiscrete Bool) where
  obj _ := ⟨true⟩
  map _ _ := ↾fun _ => ()
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Model: the point is `Set`-equivalent to the codiscrete category on two objects (both objects
are uniquely isomorphic, all hom-sets are singletons), although the functor is not surjective
on objects (Riehl, Definition 3.5.13).
Catalogue: ht-def-equivalence-of-enriched-categories. -/
theorem codiscrete_prepWitness :
    pointToCodiscreteBool_prep.IsEquivalence where
  essSurj _ := ⟨⟨PUnit.unit⟩, ⟨
    { hom := ↾fun _ => ()
      inv := ↾fun _ => ()
      hom_inv_id := rfl
      inv_hom_id := rfl }⟩⟩
  fullyFaithful a b := by
    rw [isIso_iff_bijective]
    refine ⟨fun f g _ => ?_, fun _ => ⟨eqToHom (Subsingleton.elim a b), rfl⟩⟩
    change (a ⟶ b) at f g
    exact Subsingleton.elim f g

end Equivalence

/-- Characterisation: the hom-maps `F_{c,c'}` of a `V`-equivalence are invertible in `V`, so
`F_{c,c'}⁻¹ ≫ F_{c,c'} = 1`. Catches a `V`-equivalence whose hom-maps are only monomorphisms
(`V`-faithful instead of `V`-fully faithful): `inv` then has no `IsIso` to read.
Catalogue: ht-def-equivalence-of-enriched-categories. -/
theorem isEquivalence_inv_map_comp {V : Type u} [Category.{w} V] [MonoidalCategory V]
    {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    {F : EnrichedFunctor V C D} (h : F.IsEquivalence) (c c' : C) :
    haveI := h.fullyFaithful c c'
    inv (F.map c c') ≫ F.map c c' = 𝟙 _ := by
  have := h.fullyFaithful c c'
  exact IsIso.inv_hom_id _

/-- Characterisation (Riehl, Example 3.3.4): over `Set` the composition of a free `V`-category
is unique — it is forced by the reindexing law `ι_comp` to be that of `freeType`. Catches a
free `V`-category whose composition is not tied to the composition of `C`.
Catalogue: ht-con-free-enriched-category. -/
theorem freeEnrichedCategory_type_comp_eq {C : Type u₁} [Category.{v} C]
    (S : FreeEnrichedCategory (Type v) C) (a b c : C) :
    S.comp a b c = (freeType C).comp a b c := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  obtain ⟨x, y⟩ := p
  rw [← ιu_decode x, ← ιu_decode y]
  have h₁ := ConcreteCategory.congr_hom (S.ι_comp (decode x) (decode y))
    ((PUnit.unit, PUnit.unit) : 𝟙_ (Type v) ⊗ 𝟙_ (Type v))
  have h₂ := ConcreteCategory.congr_hom ((freeType C).ι_comp (decode x) (decode y))
    ((PUnit.unit, PUnit.unit) : 𝟙_ (Type v) ⊗ 𝟙_ (Type v))
  exact h₁.trans h₂.symm

/-- Agreement (Riehl, Definition 3.3.6): Mathlib's `MonoidalCategory`,
`SymmetricCategory` and `MonoidalClosed` structures on `Type u` are the cartesian product, the
swap as the symmetry (an involution), and the internal hom `V(v, w)` the set of functions with
counit evaluation, the adjunction `V(u × v, w) ≅ V(u, V(v, w))` being currying. -/
theorem type_closedSymmetricMonoidal_agreement (X Y Z : Type u) (x : X) (y : Y) (f : X ⟶ Y)
    (g : X ⊗ Y ⟶ Z) :
    MonoidalCategory.tensorObj X Y = (X × Y) ∧
      (β_ X Y).hom ((x, y) : X ⊗ Y) = ((y, x) : Y ⊗ X) ∧
      (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) ∧
      (ihom X).obj Y = (X ⟶ Y) ∧
      (ihom.ev X).app Y ((x, f) : X × (X ⟶ Y)) = f x ∧
      (show X ⟶ Z from MonoidalClosed.curry g y) x = g (x, y) :=
  ⟨rfl, rfl, SymmetricCategory.symmetry X Y, rfl, rfl, rfl⟩

/-- Agreement (Riehl, Definition 3.7.12 / Theorem 3.7.11): a strong monoidal adjunction is an
`Adjunction` `F ⊣ G` whose left adjoint is strong monoidal; the right adjoint is then lax
monoidal by `Adjunction.rightAdjointLaxMonoidal` — unit and tensorator the mates of `η_F` and
`δ_F ≫ (ε ⊗ ε)` — and the adjunction is monoidal. -/
theorem strongMonoidalAdjunction_agreement {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{w} D] [MonoidalCategory D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : Adjunction F G) [F.Monoidal] :
    letI := Adjunction.rightAdjointLaxMonoidal adj
    adj.IsMonoidal ∧
      Functor.LaxMonoidal.ε G = adj.homEquiv _ _ (Functor.OplaxMonoidal.η F) ∧
      ∀ X Y : D, Functor.LaxMonoidal.μ G X Y =
        adj.homEquiv _ _
          (Functor.OplaxMonoidal.δ F _ _ ≫ (adj.counit.app X ⊗ₘ adj.counit.app Y)) :=
  letI := adj.rightAdjointLaxMonoidal
  ⟨inferInstance, rfl, fun _ _ => rfl⟩

/-- In the free `Set`-category on the poset `Fin 2` (one arrow `0 → 1`), the hom-object
from `0` to `1` is inhabited (by the summand of the arrow `0 → 1`) and the hom-object from `1` to
`0` is empty (there is no arrow `1 → 0`): the copower runs over `C(a,b)`, not over `C(b,a)`.
Catalogue: ht-con-free-enriched-category. -/
theorem freeEnrichedHom_fin_two_direction :
    Nonempty (freeEnrichedHom (Type) (0 : Fin 2) 1) ∧
      IsEmpty (freeEnrichedHom (Type) (1 : Fin 2) 0) := by
  refine ⟨⟨Sigma.ι (fun _ : (0 : Fin 2) ⟶ 1 => 𝟙_ (Type)) (homOfLE (by decide)) PUnit.unit⟩,
    ⟨fun x => ?_⟩⟩
  have f := ((Types.coproductIso.{0, 0} (fun _ : (1 : Fin 2) ⟶ 0 => 𝟙_ (Type))).hom x).1
  exact absurd (leOfHom f) (by decide)

/-- The constant functor `Set × Set → Set` at the point is not `Set`-bilinear. It has
comparison maps `v × * → *`, but for empty `v` these are not invertible.
Catalogue: ht-def-v-bilinear-functor-encoding-of-a-two-variable-v-adjunction. -/
theorem isEmpty_constPoint_bilinear :
    IsEmpty (Functor.Bilinear (Type)
      ((Functor.const (Type)).obj ((Functor.const (Type)).obj PUnit.{1}))) :=
  ⟨fun B =>
    let F : Type ⥤ Type ⥤ Type := (Functor.const (Type)).obj ((Functor.const (Type)).obj PUnit.{1})
    let _ := B.linearRight PUnit.{1}
    let x : PEmpty.{1} × PUnit.{1} :=
      (Functor.LeftLinear.μₗIso (F.obj PUnit.{1}) PEmpty.{1} PUnit.{1}).inv PUnit.unit
    x.1.elim⟩

section Adjunction

open MonoidalLeftAction Functor.LeftLinear Functor.OplaxLeftLinear

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  {M : Type u₁} {N : Type u₂} {P : Type*} [Category* M] [Category* N] [Category* P]
  [MonoidalLeftAction V M] [MonoidalLeftAction V N] [MonoidalLeftAction V P]

/-- **What a bilinear functor encodes**: an ordinary right adjoint `R` of `F(m, -)` is `V`-enriched.
The maps `v ⊙ F(m, n) ⟶ p` are the maps `v ⊙ n ⟶ R p`, naturally in `v`, `n` and `p`; so the
hom-objects `P(F(m, n), p)` and `N(n, R p)` of `V` represent the same functor.
Catalogue: ht-def-v-bilinear-functor-encoding-of-a-two-variable-v-adjunction. -/
theorem exists_equiv_of_adjunction {F : M ⥤ N ⥤ P} (B : F.Bilinear V) (m : M) {R : P ⥤ N}
    (adj : F.obj m ⊣ R) :
    ∃ e : ∀ (v : V) (n : N) (p : P), (v ⊙ₗ (F.obj m).obj n ⟶ p) ≃ (v ⊙ₗ n ⟶ R.obj p),
      (∀ {v v' : V} (a : v' ⟶ v) (n : N) (p : P) (f : v ⊙ₗ (F.obj m).obj n ⟶ p),
        e v' n p (a ⊵ₗ (F.obj m).obj n ≫ f) = a ⊵ₗ n ≫ e v n p f) ∧
      (∀ (v : V) {n n' : N} (b : n' ⟶ n) (p : P) (f : v ⊙ₗ (F.obj m).obj n ⟶ p),
        e v n' p (v ⊴ₗ (F.obj m).map b ≫ f) = v ⊴ₗ b ≫ e v n p f) ∧
      ∀ (v : V) (n : N) {p p' : P} (c : p ⟶ p') (f : v ⊙ₗ (F.obj m).obj n ⟶ p),
        e v n p' (f ≫ c) = e v n p f ≫ R.map c := by
  let _ := B.linearRight m
  refine ⟨fun v n p => (μₗIso (F.obj m) v n).homFromEquiv.trans (adj.homEquiv _ _),
    fun {v v'} a n p f => ?_, fun v {n n'} b p f => ?_, fun v n {p p'} c f => ?_⟩
  · change adj.homEquiv _ _ (δₗ (F.obj m) v' n ≫ a ⊵ₗ (F.obj m).obj n ≫ f) =
      a ⊵ₗ n ≫ adj.homEquiv _ _ (δₗ (F.obj m) v n ≫ f)
    rw [← δₗ_naturality_left_assoc, adj.homEquiv_naturality_left]
  · change adj.homEquiv _ _ (δₗ (F.obj m) v n' ≫ v ⊴ₗ (F.obj m).map b ≫ f) =
      v ⊴ₗ b ≫ adj.homEquiv _ _ (δₗ (F.obj m) v n ≫ f)
    rw [← δₗ_naturality_right_assoc, adj.homEquiv_naturality_left]
  · change adj.homEquiv _ _ (δₗ (F.obj m) v n ≫ f ≫ c) =
      adj.homEquiv _ _ (δₗ (F.obj m) v n ≫ f) ≫ R.map c
    rw [← Category.assoc, adj.homEquiv_naturality_right]

end Adjunction

section Chain

/-- The chain `0 < 1 < 2` is monoidal under the minimum. -/
noncomputable local instance : CartesianMonoidalCategory (Fin 3) :=
  SemilatticeInf.cartesianMonoidalCategory _

noncomputable local instance : BraidedCategory (Fin 3) := SemilatticeInf.braidedCategory _

noncomputable local instance : SymmetricCategory (Fin 3) where
  symmetry _ _ := Subsingleton.elim _ _

/-- On the chain `0 < 1 < 2`, the functor of two variables that is `0` where a variable is `0` and
`2` elsewhere. -/
def collapse : Fin 3 ⥤ Fin 3 ⥤ Fin 3 where
  obj m := Monotone.functor (f := fun n : Fin 3 => if m = 0 ∨ n = 0 then (0 : Fin 3) else 2)
    (by revert m; decide)
  map {m m'} f := { app := fun n => homOfLE (by
    have h : ∀ m m' n : Fin 3, m ≤ m' →
        (if m = 0 ∨ n = 0 then (0 : Fin 3) else 2) ≤ if m' = 0 ∨ n = 0 then 0 else 2 := by decide
    exact h m m' n (leOfHom f)) }

/-- An ordinary left adjoint in two variables need not be bilinear. On the chain
`0 < 1 < 2` under the minimum, `collapse` has a right adjoint in each variable and comparison maps
`min v F(m, n) ≤ F(m, min v n)`, but it is not bilinear: for `v = 1` and `m = n = 2` this is
`1 ≤ 2`.
Catalogue: ht-def-v-bilinear-functor-encoding-of-a-two-variable-v-adjunction. -/
theorem isEmpty_collapse_bilinear :
    (∀ m, (collapse.obj m).IsLeftAdjoint) ∧ (∀ n, (collapse.flip.obj n).IsLeftAdjoint) ∧
      (∀ v m n, Nonempty (v ⊗ (collapse.obj m).obj n ⟶ (collapse.obj m).obj (v ⊗ n))) ∧
        IsEmpty (collapse.Bilinear (Fin 3)) := by
  have h : ∀ m : Fin 3, GaloisConnection
      (fun n : Fin 3 => if m = 0 ∨ n = 0 then (0 : Fin 3) else 2)
      fun p => if m = 0 ∨ p = 2 then 2 else 0 := by
    intro m n p; revert m n p; decide
  have h₁ (m) : (collapse.obj m).IsLeftAdjoint := ⟨_, ⟨(h m).adjunction⟩⟩
  have h₂ : ∀ m n : Fin 3, (collapse.obj n).obj m = (collapse.obj m).obj n := by decide
  refine ⟨h₁, fun n => ?_, fun v m n => ⟨homOfLE ?_⟩, ⟨fun B => ?_⟩⟩
  · have := h₁ n
    exact Functor.isLeftAdjoint_of_iso (F := collapse.obj n) (G := collapse.flip.obj n)
      (NatIso.ofComponents (fun m => eqToIso (h₂ m n)) fun _ => Subsingleton.elim _ _)
  · revert v m n; decide
  · let _ := B.linearRight 2
    exact absurd (leOfHom (Functor.LeftLinear.μₗIso (collapse.obj 2) (1 : Fin 3) 2).inv) (by decide)

end Chain

/-- A `Set`-equivalence need not be surjective on objects: the `Set`-functor from the
point to the codiscrete category on `Bool` (all hom-sets singletons) that picks `true` is a
`Set`-equivalence and misses `false`.
Catalogue: ht-def-equivalence-of-enriched-categories. -/
theorem exists_isEquivalence_not_surjective :
    letI := enrichedCategoryTypeOfCategory (Discrete PUnit.{1})
    letI := enrichedCategoryTypeOfCategory (Codiscrete Bool)
    ∃ F : EnrichedFunctor (Type) (Discrete PUnit.{1}) (Codiscrete Bool),
      F.IsEquivalence ∧ ¬ Function.Surjective F.obj := by
  let _ := enrichedCategoryTypeOfCategory (Discrete PUnit.{1})
  let _ := enrichedCategoryTypeOfCategory (Codiscrete Bool)
  refine ⟨{ obj _ := ⟨true⟩
            map _ _ := ↾fun _ => ()
            map_id _ := rfl
            map_comp _ _ _ := rfl }, ⟨fun _ => ⟨⟨PUnit.unit⟩, ⟨
    { hom := ↾fun _ => ()
      inv := ↾fun _ => ()
      hom_inv_id := rfl
      inv_hom_id := rfl }⟩⟩, fun a b => ?_⟩, fun h => ?_⟩
  · rw [isIso_iff_bijective]
    refine ⟨fun f g _ => ?_, fun _ => ⟨eqToHom (Subsingleton.elim a b), rfl⟩⟩
    change (a ⟶ b) at f g
    exact Subsingleton.elim f g
  · obtain ⟨c, hc⟩ := h ⟨false⟩
    exact Bool.noConfusion (congrArg Codiscrete.as hc)

end CategoryTheory.EnrichedBasicSanity

