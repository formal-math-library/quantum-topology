import Canon.HigherCat.PicardSubgroupoid
import Canon.HigherCat.DualizableCore.Sanity
import Canon.HigherCat.Duals.Witnesses.PicardDuals
import Canon.HigherCat.InvertibleTheory.Sanity

/-!
# Tests of the maximal Picard subgroupoid

The maximal Picard subgroupoid of a functor `A` from Segal's category to n-uple simplicial
spaces is a sub-object of `A`: its inclusion is injective on the simplices of every level and
is a monomorphism, and at each level the kept simplices are those all of whose vertices are
kept.

* Its objects are the invertible objects of `A`; the `j`-morphisms that are kept are
  invertible.  With one direction the 1-morphisms that are kept are exactly the invertible
  1-morphisms between invertible objects.
* The universal property: a natural transformation into `A`, a strict symmetric monoidal
  functor, factors through the inclusion exactly when it is an invertible theory, and then in
  a unique way; the inclusion itself is an invertible theory, and every homotopy coherent
  symmetric monoidal functor that passes through the inclusion is invertible.  So the sub-object
  is the largest one all of whose objects and morphisms are invertible in `A`.  It is
  functorial in `A`.
* It is all of `A` exactly when every object of `A` and every `j`-morphism of `A⟨1⟩` is
  invertible.
* Commutative monoids, with only identity morphisms, in any number of directions: the objects
  kept are the elements with an inverse, the tuples kept at `⟨m⟩` are the tuples of such
  elements, a group is its own maximal Picard subgroupoid, and of the natural numbers only `0`
  is kept.  The theory of a homomorphism factors exactly when its values have inverses.
* Preordered commutative monoids, with one direction: a morphism `x ≤ y` that is kept can be
  reversed; for the integers with their order every object is kept and the morphism `0 ≤ 1`
  is discarded; the natural numbers up to parity are kept entirely, with an object that is not
  a unit object and a morphism that is not an identity.  With two directions and only identity
  2-morphisms the morphism `0 ≤ 1` is still discarded.
* The double delooping of a commutative monoid, with one object, one 1-morphism and the elements
  of the monoid as 2-morphisms: everything is kept exactly when the monoid is a group, and from
  that of the natural numbers the 2-morphism `1` is discarded.
* With no direction, the case of symmetric monoidal `∞`-groupoids: the maximal Picard
  subgroupoid is a Picard `∞`-groupoid, every object of it being invertible in it, and it is
  its own maximal Picard subgroupoid; it is everything exactly when every object is invertible,
  which for a simplicial commutative monoid that is a Kan complex means that it has duals; the
  fully dualizable objects are among its objects.
-/

namespace HigherCat

namespace PicardSubgroupoidSanity

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace TensorCat InvertibleTheorySanity

universe u

variable {n : ℕ}

/-! ### The inclusion, and what is kept -/

section General

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The point cut out of a vertex by a morphism `φ` of `Γ` and the identities is the
image of the vertex under `φ`. -/
theorem part_id_id {k : SegalGamma} (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ))
    (i : Fin n → SimplexCategory) (s : ((A.obj k).obj (op i)) _⦋0⦌) :
    picardSubgroupoid.part A φ (𝟙 i) (𝟙 ⦋0⦌) s = ((A.map φ).app (op i)).app (op ⦋0⦌) s := by
  unfold picardSubgroupoid.part
  rw [op_id, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- The point cut out of a vertex by the identities is the vertex itself. -/
theorem part_id (i : Fin n → SimplexCategory) (s : ((A.obj (1 : ℕ)).obj (op i)) _⦋0⦌) :
    picardSubgroupoid.part A (𝟙 _) (𝟙 i) (𝟙 ⦋0⦌) s = s := by
  rw [part_id_id, CategoryTheory.Functor.map_id]
  rfl

/-- A natural transformation `F` commutes with cutting points out of simplices. -/
theorem part_app {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : B ⟶ A) {k : SegalGamma}
    {m : (Fin n → SimplexCategory)ᵒᵖ} {Δ : SimplexCategoryᵒᵖ}
    (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ)) {i : Fin n → SimplexCategory} (g : i ⟶ m.unop)
    (v : ⦋0⦌ ⟶ Δ.unop) (s : ((B.obj k).obj m).obj Δ) :
    picardSubgroupoid.part A φ g v (((F.app k).app m).app Δ s) =
      ((F.app (1 : ℕ)).app (op i)).app (op ⦋0⦌) (picardSubgroupoid.part B φ g v s) := by
  unfold picardSubgroupoid.part
  have h1 : ((A.obj k).obj m).map v.op (((F.app k).app m).app Δ s) =
      ((F.app k).app m).app (op ⦋0⦌) (((B.obj k).obj m).map v.op s) :=
    (NatTrans.naturality_apply ((F.app k).app m) v.op s).symm
  have h2 : ∀ t : ((B.obj k).obj m) _⦋0⦌,
      ((A.map φ).app m).app (op ⦋0⦌) (((F.app k).app m).app (op ⦋0⦌) t) =
        ((F.app (1 : ℕ)).app m).app (op ⦋0⦌) (((B.map φ).app m).app (op ⦋0⦌) t) := fun t =>
    (congrArg (fun α => (α.app m).app (op ⦋0⦌) t) (F.naturality φ)).symm
  have h3 : ∀ t : ((B.obj (1 : ℕ)).obj m) _⦋0⦌,
      ((A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) (((F.app (1 : ℕ)).app m).app (op ⦋0⦌) t) =
        ((F.app (1 : ℕ)).app (op i)).app (op ⦋0⦌) (((B.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) t) :=
    fun t => (congrArg (fun α => α.app (op ⦋0⦌) t) ((F.app (1 : ℕ)).naturality g.op)).symm
  rw [h1, h2, h3]

/-- The inclusion is injective on the simplices of every level. -/
theorem inclusion_app_app_app_injective (k : SegalGamma) (m : (Fin n → SimplexCategory)ᵒᵖ)
    (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective ((((picardSubgroupoid.inclusion A).app k).app m).app Δ) :=
  fun _ _ h => Subtype.ext h

/-- The inclusion of the maximal Picard subgroupoid is a monomorphism. -/
theorem mono_inclusion : Mono (picardSubgroupoid.inclusion A) := by
  refine ⟨fun {Z} G G' h => ?_⟩
  ext k m Δ s
  exact inclusion_app_app_app_injective A k m Δ
    (congrArg (fun α => ((α.app k).app m).app Δ s) h)

/-- A simplex is in the image of the inclusion exactly when it is a kept simplex. -/
theorem mem_range_inclusion_iff (k : SegalGamma) (m : (Fin n → SimplexCategory)ᵒᵖ)
    (Δ : SimplexCategoryᵒᵖ) (s : ((A.obj k).obj m).obj Δ) :
    s ∈ Set.range ((((picardSubgroupoid.inclusion A).app k).app m).app Δ) ↔
      s ∈ (picardSubgroupoid.level A k m).obj Δ :=
  ⟨fun ⟨t, ht⟩ => ht ▸ t.2, fun h => ⟨⟨s, h⟩, rfl⟩⟩

/-- At each level the maximal Picard subgroupoid is a full simplicial subset: a simplex of a
level of `A⟨k⟩` is kept exactly when each of its vertices is kept. -/
theorem mem_range_inclusion_iff_forall_vertex (k : SegalGamma) (m : (Fin n → SimplexCategory)ᵒᵖ)
    {Δ : SimplexCategory} (s : ((A.obj k).obj m).obj (op Δ)) :
    s ∈ Set.range ((((picardSubgroupoid.inclusion A).app k).app m).app (op Δ)) ↔
      ∀ v : ⦋0⦌ ⟶ Δ, ((A.obj k).obj m).map v.op s ∈
        Set.range ((((picardSubgroupoid.inclusion A).app k).app m).app (op ⦋0⦌)) := by
  simp only [mem_range_inclusion_iff]
  constructor
  · intro h v
    exact (picardSubgroupoid.level A k m).map v.op h
  · intro h φ v
    have hv := h v φ (𝟙 ⦋0⦌)
    refine ⟨fun g => ?_, fun j hj hjn g => ?_⟩
    · have := hv.1 g
      rwa [picardSubgroupoid.part_map, Category.id_comp] at this
    · have := hv.2 j hj hjn g
      rwa [picardSubgroupoid.part_map, Category.id_comp] at this

/-- The inclusion sends the objects of the maximal Picard subgroupoid to invertible objects. -/
theorem isInvertibleObj_objMap_inclusion (y : ((picardSubgroupoid A).obj (1 : ℕ)).Obj) :
    IsInvertibleObj A (objMap ((picardSubgroupoid.inclusion A).app (1 : ℕ)) y) :=
  (congrArg (IsInvertibleObj A) (part_id A (zeroIndex n) y.1)).mp
    ((y.2 (𝟙 _) (𝟙 ⦋0⦌)).1 (𝟙 (zeroIndex n)))

/-- The inclusion sends the `j`-morphisms of the maximal Picard subgroupoid to invertible
`j`-morphisms. -/
theorem isInvertible_cellLineMap_inclusion (j : ℕ) (hj : 0 < j) (hjn : j ≤ n)
    (f : ((((picardSubgroupoid A).obj (1 : ℕ)).cellLine j) _⦋1⦌) _⦋0⦌) :
    IsInvertible ((A.obj (1 : ℕ)).cellLine j)
      (((cellLineMap j ((picardSubgroupoid.inclusion A).app (1 : ℕ))).app (op ⦋1⦌)).app (op ⦋0⦌) f) :=
  (congrArg (IsInvertible ((A.obj (1 : ℕ)).cellLine j))
    (part_id A ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)) f.1)).mp
      ((f.2 (𝟙 _) (𝟙 ⦋0⦌)).2 j hj hjn (𝟙 _))

/-- A natural transformation that sends the objects to invertible objects and the
`j`-morphisms to invertible `j`-morphisms takes its values among the kept simplices. -/
theorem range_app_app_le_level {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : B ⟶ A)
    (h : symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans F)) (k : SegalGamma)
    (m : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.Subcomplex.range ((F.app k).app m) ≤ picardSubgroupoid.level A k m := by
  obtain ⟨hobj, hmor⟩ := (isInvertibleTheory_ofNatTrans_iff F).1 h
  rintro Δ _ ⟨s, rfl⟩ φ v
  refine ⟨fun g => ?_, fun j hj hjn g => ?_⟩
  · rw [part_app]
    exact hobj _
  · rw [part_app]
    exact hmor j hj hjn _

/-- The factorization through the maximal Picard subgroupoid of a natural
transformation with invertible values. -/
def factor {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : B ⟶ A)
    (h : symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans F)) :
    B ⟶ picardSubgroupoid A where
  app k :=
    { app := fun m => SSet.Subcomplex.lift ((F.app k).app m) (range_app_app_le_level A F h k m)
      naturality := fun m m' f => by
        ext Δ s
        apply Subtype.ext
        exact congrArg (fun α => α.app Δ s) ((F.app k).naturality f) }
  naturality k k' ψ := by
    ext m Δ s
    apply Subtype.ext
    exact congrArg (fun α => (α.app m).app Δ s) (F.naturality ψ)

/-- The factorization composed with the inclusion is the natural transformation. -/
theorem factor_inclusion {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : B ⟶ A)
    (h : symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans F)) :
    factor A F h ≫ picardSubgroupoid.inclusion A = F :=
  rfl

/-- **The universal property.**  A natural transformation `F` from `B` to `A`, a strict
symmetric monoidal functor, factors through the inclusion of the maximal Picard subgroupoid
exactly when it is an invertible theory: when its values at the objects are invertible objects
and its values at the `j`-morphisms are invertible `j`-morphisms.  The factorization is then
unique. -/
theorem existsUnique_comp_inclusion_eq_iff {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : B ⟶ A) :
    (∃! G : B ⟶ picardSubgroupoid A, G ≫ picardSubgroupoid.inclusion A = F) ↔
      symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans F) := by
  constructor
  · rintro ⟨G, rfl, -⟩
    refine (isInvertibleTheory_ofNatTrans_iff _).2 ⟨fun x => ?_, fun j hj hjn f => ?_⟩
    · exact isInvertibleObj_objMap_inclusion A (objMap (G.app (1 : ℕ)) x)
    · exact isInvertible_cellLineMap_inclusion A j hj hjn
        (((cellLineMap j (G.app (1 : ℕ))).app (op ⦋1⦌)).app (op ⦋0⦌) f)
  · intro h
    have := mono_inclusion A
    exact ⟨factor A F h, factor_inclusion A F h, fun G' hG' =>
      (cancel_mono (picardSubgroupoid.inclusion A)).1 (hG'.trans (factor_inclusion A F h).symm)⟩

/-- The inclusion of the maximal Picard subgroupoid is an invertible theory. -/
theorem isInvertibleTheory_inclusion :
    symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans (picardSubgroupoid.inclusion A)) :=
  (existsUnique_comp_inclusion_eq_iff A _).1
    ⟨𝟙 _, Category.id_comp _, fun G hG => by
      have := mono_inclusion A
      exact (cancel_mono (picardSubgroupoid.inclusion A)).1 (hG.trans (Category.id_comp _).symm)⟩

/-- The maximal Picard subgroupoid is all of `A` exactly when every object of `A` is invertible
and every `j`-morphism of `A⟨1⟩` is invertible. -/
theorem isIso_inclusion_iff :
    IsIso (picardSubgroupoid.inclusion A) ↔
      (∀ y : (A.obj (1 : ℕ)).Obj, IsInvertibleObj A y) ∧
        ∀ j : ℕ, 0 < j → j ≤ n → ∀ e : (((A.obj (1 : ℕ)).cellLine j) _⦋1⦌) _⦋0⦌,
          IsInvertible ((A.obj (1 : ℕ)).cellLine j) e := by
  rw [← isInvertibleTheory_id_iff, ← existsUnique_comp_inclusion_eq_iff]
  constructor
  · intro h
    have := mono_inclusion A
    exact ⟨inv (picardSubgroupoid.inclusion A), IsIso.inv_hom_id _, fun G hG =>
      (cancel_mono (picardSubgroupoid.inclusion A)).1 (hG.trans (IsIso.inv_hom_id _).symm)⟩
  · rintro ⟨G, hG, -⟩
    have := mono_inclusion A
    have : IsSplitEpi (picardSubgroupoid.inclusion A) := ⟨⟨⟨G, hG⟩⟩⟩
    exact isIso_of_mono_of_isSplitEpi _

/-- The image of an object of `A⟨k⟩` under a morphism `⟨k⟩ ⟶ ⟨1⟩` of `Γ` that sends
everything to the base point is a unit object, and is invertible. -/
theorem isInvertibleObj_objMap_map_of_forall_eq_zero {k : ℕ}
    (φ : @Quiver.Hom SegalGamma _ (k : ℕ) (1 : ℕ))
    (hφ : ∀ i, (SegalGamma.homEquiv k 1 φ).1 i = 0) (p : (A.obj (k : ℕ)).Obj) :
    IsInvertibleObj A (objMap (A.map φ) p) := by
  let z : @Quiver.Hom SegalGamma _ (k : ℕ) (0 : ℕ) := isZero_segalGamma_zero.from_ _
  have hu : ∀ t : Fin 1, (SegalGamma.homEquiv 0 1 unitMorphism).1 t = 0 := fun t => by
    obtain rfl : t = 0 := Subsingleton.elim _ _
    exact (SegalGamma.homEquiv 0 1 unitMorphism).2
  have h : φ = z ≫ unitMorphism :=
    (SegalGamma.homEquiv k 1).injective (Subtype.ext (funext fun i =>
      (hφ i).trans (hu ((SegalGamma.homEquiv k 0 z).1 i)).symm))
  rw [h, ← InvertibleObjSanity.objMap_map_comp]
  exact InvertibleObjSanity.isInvertibleObj_of_isUnitObj A ⟨_, IsEquivalentObj.refl _ _⟩

/-- The images of an invertible object under the morphisms `⟨1⟩ ⟶ ⟨1⟩` of `Γ`, the
identity and the morphism through `⟨0⟩`, are invertible: the second one is a unit object. -/
theorem isInvertibleObj_objMap_map_self (φ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ))
    {x : (A.obj (1 : ℕ)).Obj} (hx : IsInvertibleObj A x) :
    IsInvertibleObj A (objMap (A.map φ) x) := by
  rcases Fin.eq_zero_or_eq_succ ((SegalGamma.homEquiv 1 1 φ).1 1) with h | ⟨c, h⟩
  · let z : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := isZero_segalGamma_zero.from_ _
    have hφ : φ = z ≫ unitMorphism := by
      refine (SegalGamma.homEquiv 1 1).injective (Subtype.ext (funext fun i => ?_))
      have hu : ∀ t : Fin 1, (SegalGamma.homEquiv 0 1 unitMorphism).1 t = 0 := fun t => by
        obtain rfl : t = 0 := Subsingleton.elim _ _
        exact (SegalGamma.homEquiv 0 1 unitMorphism).2
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨c, rfl⟩
      · exact ((SegalGamma.homEquiv 1 1 φ).2).trans
          ((SegalGamma.homEquiv 1 1 (z ≫ unitMorphism)).2).symm
      · obtain rfl : c = 0 := Subsingleton.elim _ _
        exact h.trans (hu ((SegalGamma.homEquiv 1 0 z).1 1)).symm
    rw [hφ, ← InvertibleObjSanity.objMap_map_comp]
    exact InvertibleObjSanity.isInvertibleObj_of_isUnitObj A ⟨_, IsEquivalentObj.refl _ _⟩
  · have hφ : φ = 𝟙 _ := by
      refine (SegalGamma.homEquiv 1 1).injective (Subtype.ext (funext fun i => ?_))
      obtain rfl : c = 0 := Subsingleton.elim _ _
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨c', rfl⟩
      · exact (SegalGamma.homEquiv 1 1 φ).2
      · obtain rfl : c' = 0 := Subsingleton.elim _ _
        exact h
    rw [hφ, CategoryTheory.Functor.map_id]
    exact hx

/-- The `j`-morphism obtained from an object by restriction along a morphism of
multi-indices is an identity `j`-morphism, and is invertible. -/
theorem isInvertible_map_of_zeroIndex (X : NUpleSimplicialSpace.{u} n) (j : ℕ)
    (g : (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌) ⟶ zeroIndex n) (x : X.Obj) :
    IsInvertible (X.cellLine j) ((X.map g.op).app (op ⦋0⦌) x) := by
  have hg : g = (cellIndexFunctor j n).map
      ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) : ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶
        (⦋0⦌, ⦋0⦌)) ≫ toZero _ :=
    funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _
  rw [hg, op_comp, Functor.map_comp]
  exact isInvertible_degenerate (X.cellLine j) ((X.map (toZero _).op).app (op ⦋0⦌) x)

/-- The point cut out of a vertex by a morphism `φ` of `Γ` and a morphism `g` of
multi-indices is the image under `φ` of the restriction of the vertex along `g`. -/
theorem part_eq_app_map {k : SegalGamma} {m : (Fin n → SimplexCategory)ᵒᵖ}
    (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ)) {i : Fin n → SimplexCategory} (g : i ⟶ m.unop)
    (s : ((A.obj k).obj m) _⦋0⦌) :
    picardSubgroupoid.part A φ g (𝟙 ⦋0⦌) s =
      ((A.map φ).app (op i)).app (op ⦋0⦌) (((A.obj k).map g.op).app (op ⦋0⦌) s) := by
  unfold picardSubgroupoid.part
  rw [op_id, CategoryTheory.Functor.map_id]
  exact (congrArg (fun α => α.app (op ⦋0⦌) s) ((A.map φ).naturality g.op)).symm

/-- The objects of the maximal Picard subgroupoid are the invertible objects: an object of
`A⟨1⟩` is the image of an object of the maximal Picard subgroupoid exactly when it is
invertible. -/
theorem mem_range_objMap_inclusion_iff (x : (A.obj (1 : ℕ)).Obj) :
    x ∈ Set.range (objMap ((picardSubgroupoid.inclusion A).app (1 : ℕ))) ↔ IsInvertibleObj A x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact isInvertibleObj_objMap_inclusion A y
  · intro hx
    refine ⟨⟨x, fun φ v => ?_⟩, rfl⟩
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    refine ⟨fun g => ?_, fun j _ _ g => ?_⟩
    · obtain rfl : g = 𝟙 _ := funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _
      rw [part_id_id]
      exact isInvertibleObj_objMap_map_self A φ hx
    · have h : picardSubgroupoid.part A φ g (𝟙 ⦋0⦌) x =
          ((A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) (objMap (A.map φ) x) := by
        unfold picardSubgroupoid.part
        rw [op_id, CategoryTheory.Functor.map_id]
        rfl
      rw [h]
      exact isInvertible_map_of_zeroIndex (A.obj (1 : ℕ)) j g _

/-- **The 1-morphisms that are kept.**  With one direction, a 1-morphism of `A⟨1⟩` is kept in
the maximal Picard subgroupoid exactly when it is invertible and its source and its target are
invertible objects. -/
theorem mem_range_inclusion_one_iff (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (f : ((A.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌) :
    f ∈ Set.range ((((picardSubgroupoid.inclusion A).app (1 : ℕ)).app
      (op ((cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌)) ↔
      IsInvertible ((A.obj (1 : ℕ)).cellLine 1) f ∧
        ∀ g : zeroIndex 1 ⟶ (cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌),
          IsInvertibleObj A (((A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) f) := by
  rw [mem_range_inclusion_iff]
  constructor
  · intro h
    refine ⟨?_, fun g => ?_⟩
    · exact (congrArg (IsInvertible ((A.obj (1 : ℕ)).cellLine 1))
        (part_id A ((cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌)) f)).mp
          ((h (𝟙 _) (𝟙 ⦋0⦌)).2 1 Nat.one_pos le_rfl (𝟙 _))
    · have h2 := (h (𝟙 _) (𝟙 ⦋0⦌)).1 g
      rw [part_eq_app_map, CategoryTheory.Functor.map_id] at h2
      exact h2
  · rintro ⟨hf, hobj⟩ φ v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    refine ⟨fun g => ?_, fun j hj hj1 g => ?_⟩
    · rw [part_eq_app_map]
      exact isInvertibleObj_objMap_map_self A φ (hobj g)
    · obtain rfl : j = 1 := le_antisymm hj1 hj
      have hf' : IsInvertible ((A.obj (1 : ℕ)).cellLine 1)
          (((A.map φ).app (op ((cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) f) :=
        hf.map (cellLineMap 1 (A.map φ))
      have hpart : picardSubgroupoid.part A φ g (𝟙 ⦋0⦌) f =
          ((A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
            (((A.map φ).app (op ((cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) f) := by
        unfold picardSubgroupoid.part
        rw [op_id, CategoryTheory.Functor.map_id]
        rfl
      rw [hpart]
      let g0 : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ := g 0
      let a : Fin 2 := g0.toOrderHom 0
      let b : Fin 2 := g0.toOrderHom 1
      by_cases hc : b = a
      · -- constant in the direction of composition: an identity 1-morphism
        have hg0 : g0 = (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ g0 :=
          SimplexCategory.Hom.ext_one_left _ _ rfl hc
        have hg : g = (cellIndexFunctor 1 1).map
            ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
              ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)) ≫
            ((cellIndexFunctor 1 1).map
              ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 ⦋0⦌) :
                ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)) ≫ g) := by
          funext i
          obtain rfl : i = 0 := Subsingleton.elim _ _
          exact hg0
        rw [hg, op_comp, Functor.map_comp]
        exact isInvertible_degenerate ((A.obj (1 : ℕ)).cellLine 1) _
      · -- otherwise the morphism of multi-indices is the identity
        have hab : a.val ≤ b.val := g0.toOrderHom.monotone (Fin.zero_le 1)
        have hne : b.val ≠ a.val := fun h => hc (Fin.ext h)
        have ha := a.isLt
        have hb := b.isLt
        have h0 : a = 0 := Fin.ext (by omega)
        have h1 : b = 1 := Fin.ext (by omega)
        have hg0 : g0 = 𝟙 _ := SimplexCategory.Hom.ext_one_left _ _ h0 h1
        have hg : g = 𝟙 _ := by
          funext i
          obtain rfl : i = 0 := Subsingleton.elim _ _
          exact hg0
        have hid : (A.obj (1 : ℕ)).map
            (𝟙 ((cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌))).op = 𝟙 _ := (A.obj (1 : ℕ)).map_id _
        rw [hg, hid]
        exact hf'

/-- Every homotopy coherent symmetric monoidal functor that passes through the maximal Picard
subgroupoid, the composite with the inclusion of a symmetric monoidal functor into it, is an
invertible theory. -/
theorem isInvertibleTheory_postcomp_inclusion {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Z : (symmMonoidalFun B (picardSubgroupoid A)).Obj) :
    symmMonoidalFun.IsInvertibleTheory
      (((coherentNat.postcomp _ (Functor.uncurry.map (picardSubgroupoid.inclusion A)) :
        (symmMonoidalFun B (picardSubgroupoid A)).core ⟶ (symmMonoidalFun B A).core).app
          (op ⦋0⦌) Z : (symmMonoidalFun B A).Obj)) := by
  have key : ∀ (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((B.obj (1 : ℕ)).obj k) _⦋0⦌),
      (symmMonoidalFun.evalAt A k p).app (op ⦋0⦌)
        ((coherentNat.postcomp _ (Functor.uncurry.map (picardSubgroupoid.inclusion A)) :
          (symmMonoidalFun B (picardSubgroupoid A)).core ⟶ (symmMonoidalFun B A).core).app
            (op ⦋0⦌) Z) =
        (((picardSubgroupoid.inclusion A).app (1 : ℕ)).app k).app (op ⦋0⦌)
          ((symmMonoidalFun.evalAt (picardSubgroupoid A) k p).app (op ⦋0⦌) Z) :=
    fun k p => congrArg (fun t => t.app (op ⦋0⦌) Z)
      (MonoidalFunSanity.postcomp_evalAt (picardSubgroupoid.inclusion A) k p)
  refine ⟨fun x => ?_, fun j hj hjn f => ?_⟩
  change IsInvertibleObj A ((symmMonoidalFun.evalAt A (op (zeroIndex n)) x).app (op ⦋0⦌) _)
  · rw [key]
    exact isInvertibleObj_objMap_inclusion A _
  · exact (congrArg (IsInvertible _) (key _ f)).mpr (isInvertible_cellLineMap_inclusion A j hj hjn _)

/-- The maximal Picard subgroupoid is functorial: a natural transformation `F` from `A` to `B`
restricts, in a unique way, to a natural transformation between the maximal Picard
subgroupoids, because it sends invertible objects and invertible `j`-morphisms to invertible
ones. -/
theorem existsUnique_comp_inclusion_eq_inclusion_comp {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B) :
    ∃! G : picardSubgroupoid A ⟶ picardSubgroupoid B,
      G ≫ picardSubgroupoid.inclusion B = picardSubgroupoid.inclusion A ≫ F := by
  refine (existsUnique_comp_inclusion_eq_iff B _).2 ((isInvertibleTheory_ofNatTrans_iff _).2
    ⟨fun x => ?_, fun j hj hjn f => ?_⟩)
  · exact InvertibleObjSanity.isInvertibleObj_objMap_app F (isInvertibleObj_objMap_inclusion A x)
  · exact (isInvertible_cellLineMap_inclusion A j hj hjn f).map (cellLineMap j (F.app (1 : ℕ)))

end General

/-! ### Commutative monoids, with only identity morphisms -/

section Monoid

variable (M : Type u) [AddCommMonoid M]

/-- For a commutative monoid `M`, a symmetric monoidal category with only identity morphisms,
the objects of the maximal Picard subgroupoid are the elements with an additive inverse: the
group of units of `M`. -/
theorem mem_range_objMap_inclusion_gammaConst_iff
    (x : (((gammaConst n).obj (AddCommMonCat.of M)).obj (1 : ℕ)).Obj) :
    x ∈ Set.range (objMap ((picardSubgroupoid.inclusion ((gammaConst n).obj (AddCommMonCat.of M))).app
      (1 : ℕ))) ↔ IsAddUnit (gammaConst.toElement x) :=
  (mem_range_objMap_inclusion_iff _ x).trans (isInvertibleObj_gammaConst_iff M x)

/-- For a commutative monoid `M`, the objects of the value at `⟨m⟩` of the maximal Picard
subgroupoid are the `m`-tuples of elements with an additive inverse: an `m`-tuple is kept
exactly when each of its entries is invertible, which is then the case of all the sums of its
entries. -/
theorem mem_range_objMap_inclusion_gammaConst_iff_forall (m : ℕ)
    (x : (((gammaConst n).obj (AddCommMonCat.of M)).obj (m : ℕ)).Obj) :
    x ∈ Set.range (objMap ((picardSubgroupoid.inclusion ((gammaConst n).obj (AddCommMonCat.of M))).app
      (m : ℕ))) ↔ ∀ β : Fin m, IsAddUnit ((show Fin m → M from x) β) := by
  constructor
  · rintro ⟨y, rfl⟩ β
    have h := (y.2 (SegalGamma.segalMorphism m β) (𝟙 ⦋0⦌)).1 (𝟙 _)
    rw [part_id_id] at h
    have h' := (isInvertibleObj_gammaConst_iff M _).1 h
    exact (congrArg IsAddUnit (congrFun (gammaConst_map_segalMorphism m β
      (show Fin m → M from y.1) (op (zeroIndex n)) (op ⦋0⦌)) 0)).mp h'
  · intro h
    refine ⟨⟨x, fun φ v => ⟨fun g => ?_, fun j _ _ g => isInvertible_cellLine_gammaConst M j _⟩⟩,
      rfl⟩
    refine (isInvertibleObj_gammaConst_iff M _).2 ?_
    change IsAddUnit (gammaPush φ.hom.toFun (show Fin m → M from x) 0)
    exact Finset.sum_induction _ IsAddUnit (fun _ _ => IsAddUnit.add) isAddUnit_zero
      fun i _ => by
        split_ifs
        · exact h i
        · exact isAddUnit_zero

/-- For a commutative monoid, the maximal Picard subgroupoid is everything exactly when every
element has an additive inverse: when the monoid is a group. -/
theorem isIso_inclusion_gammaConst_iff :
    IsIso (picardSubgroupoid.inclusion ((gammaConst n).obj (AddCommMonCat.of M))) ↔
      ∀ a : M, IsAddUnit a := by
  rw [isIso_inclusion_iff]
  constructor
  · intro h a
    exact (isInvertibleObj_gammaConst_iff M _).1 (h.1 (gammaConst.ofElement n _ a))
  · intro h
    exact ⟨fun y => (isInvertibleObj_gammaConst_iff M y).2 (h _),
      fun j _ _ e => isInvertible_cellLine_gammaConst M j e⟩

/-- The theory of a homomorphism `f` of commutative monoids factors through the maximal Picard
subgroupoid of its target exactly when `f` takes its values in the group of units. -/
theorem existsUnique_comp_inclusion_eq_gammaConst_map_iff {N : Type u} [AddCommMonoid N] (f : M →+ N) :
    (∃! G : (gammaConst n).obj (AddCommMonCat.of M) ⟶
        picardSubgroupoid ((gammaConst n).obj (AddCommMonCat.of N)),
      G ≫ picardSubgroupoid.inclusion _ = (gammaConst n).map (AddCommMonCat.ofHom f)) ↔
      ∀ a : M, IsAddUnit (f a) :=
  (existsUnique_comp_inclusion_eq_iff _ _).trans (isInvertibleTheory_gammaConst_map_iff M f)

end Monoid

/-- An abelian group, a Picard groupoid with only identity morphisms, is its own maximal Picard
subgroupoid, in any number of directions. -/
theorem isIso_inclusion_gammaConst_of_addCommGroup (n : ℕ) (G : Type u) [AddCommGroup G] :
    IsIso (picardSubgroupoid.inclusion ((gammaConst n).obj (AddCommMonCat.of G))) :=
  (isIso_inclusion_gammaConst_iff G).2 fun a => AddGroup.isAddUnit a

/-- The maximal Picard subgroupoid of the integers under addition is everything. -/
theorem isIso_inclusion_gammaConst_int (n : ℕ) :
    IsIso (picardSubgroupoid.inclusion ((gammaConst n).obj (AddCommMonCat.of ℤ))) :=
  isIso_inclusion_gammaConst_of_addCommGroup n ℤ

/-- The maximal Picard subgroupoid of the natural numbers under addition has the single object
`0`: an object is kept exactly when it is `0`. -/
theorem mem_range_objMap_inclusion_gammaConst_nat_iff (n : ℕ)
    (x : (((gammaConst n).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)).Obj) :
    x ∈ Set.range (objMap ((picardSubgroupoid.inclusion ((gammaConst n).obj (AddCommMonCat.of ℕ))).app
      (1 : ℕ))) ↔ gammaConst.toElement x = 0 := by
  rw [mem_range_objMap_inclusion_gammaConst_iff]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_neg
    have hb' : gammaConst.toElement x + b = 0 := hb
    omega
  · intro h
    rw [h]
    exact isAddUnit_zero

/-- The maximal Picard subgroupoid of the natural numbers under addition is not everything:
the object `1` is discarded. -/
theorem not_isIso_inclusion_gammaConst_nat (n : ℕ) :
    ¬ IsIso (picardSubgroupoid.inclusion ((gammaConst n).obj (AddCommMonCat.of ℕ))) := by
  intro h
  obtain ⟨b, hb⟩ := ((isIso_inclusion_gammaConst_iff ℕ).1 h 1).exists_neg
  have hb' : 1 + b = 0 := hb
  omega

/-- The theory of the inclusion of the natural numbers in the integers factors through the
maximal Picard subgroupoid of the integers, and the identity theory of the natural numbers
does not factor through that of the natural numbers. -/
theorem existsUnique_comp_inclusion_eq_natCast_and_not_id (n : ℕ) :
    (∃! G : (gammaConst n).obj (AddCommMonCat.of ℕ) ⟶
        picardSubgroupoid ((gammaConst n).obj (AddCommMonCat.of ℤ)),
      G ≫ picardSubgroupoid.inclusion _ =
        (gammaConst n).map (AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ))) ∧
      ¬ ∃! G : (gammaConst n).obj (AddCommMonCat.of ℕ) ⟶
          picardSubgroupoid ((gammaConst n).obj (AddCommMonCat.of ℕ)),
        G ≫ picardSubgroupoid.inclusion _ = 𝟙 _ := by
  refine ⟨(existsUnique_comp_inclusion_eq_gammaConst_map_iff ℕ _).2 fun a => AddGroup.isAddUnit _,
    fun h => ?_⟩
  exact not_isInvertibleTheory_id_gammaConst_nat n ((existsUnique_comp_inclusion_eq_iff _ _).1 h)

/-! ### Preordered commutative monoids: morphisms that are not invertible -/

section Ordered

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- A preordered commutative monoid `M` is a symmetric monoidal category with a morphism from
`x` to `y` exactly when `x ≤ y`.  Its maximal Picard subgroupoid is everything exactly when
every element has an inverse up to isomorphism and every inequality can be reversed. -/
theorem isIso_inclusion_orderedGamma_iff :
    IsIso (picardSubgroupoid.inclusion (orderedGamma M)) ↔
      (∀ x : M, ∃ y : M, x * y ≤ 1 ∧ 1 ≤ x * y) ∧ ∀ x y : M, x ≤ y → y ≤ x := by
  rw [isIso_inclusion_iff, ← isInvertibleTheory_id_iff]
  exact isInvertibleTheory_id_orderedGamma_iff M

/-- In a preordered commutative monoid, a morphism `x ≤ y` that is kept in the maximal Picard
subgroupoid can be reversed: `y ≤ x`. -/
theorem le_of_mem_range_cellLineMap_inclusion_orderedGamma
    (f : ((((orderedGamma M).obj (1 : ℕ)).cellLine 1) _⦋1⦌) _⦋0⦌)
    (hf : f ∈ Set.range (((cellLineMap 1 ((picardSubgroupoid.inclusion (orderedGamma M)).app
      (1 : ℕ))).app (op ⦋1⦌)).app (op ⦋0⦌))) :
    (show Fin 2 →o MonoidChain M 1 from f) 1 ≤ (show Fin 2 →o MonoidChain M 1 from f) 0 := by
  obtain ⟨f', rfl⟩ := hf
  exact (isInvertible_orderSpace_iff (P := MonoidChain M 1) _).1
    (isInvertible_cellLineMap_inclusion (orderedGamma M) 1 Nat.one_pos le_rfl f')

end Ordered

/-- The natural numbers up to parity are their own maximal Picard subgroupoid, although the
object `1` is not a unit object and the morphism from `0` to `2` is not an identity: what is
kept is what is invertible up to isomorphism. -/
theorem isIso_inclusion_orderedGamma_parityNat :
    IsIso (picardSubgroupoid.inclusion (orderedGamma ParityNat)) ∧
      ¬ IsUnitObj (orderedGamma ParityNat) (orderedGamma.object ⟨1⟩) ∧
        (⟨0⟩ : ParityNat) ≤ ⟨2⟩ ∧ (⟨0⟩ : ParityNat) ≠ ⟨2⟩ := by
  obtain ⟨h, h'⟩ := isInvertibleTheory_id_orderedGamma_parityNat
  exact ⟨(isIso_inclusion_iff _).2 ((isInvertibleTheory_id_iff _).1 h), h'⟩

/-- For the integers under addition, with their order, every object is kept in the maximal
Picard subgroupoid, and the maximal Picard subgroupoid is not everything: the morphism `0 ≤ 1`,
which is not invertible, is discarded. -/
theorem forall_mem_range_objMap_inclusion_and_not_isIso_inclusion_orderedGamma_int :
    (∀ x : ((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)).Obj,
        x ∈ Set.range (objMap ((picardSubgroupoid.inclusion (orderedGamma (Multiplicative ℤ))).app
          (1 : ℕ)))) ∧
      ¬ IsIso (picardSubgroupoid.inclusion (orderedGamma (Multiplicative ℤ))) := by
  refine ⟨fun x => (mem_range_objMap_inclusion_iff _ x).2 ?_, fun h => ?_⟩
  · rw [← orderedGamma.object_element x]
    exact isInvertibleObj_orderedGamma_of_mul_eq_one (mul_inv_cancel _)
  · exact not_isInvertibleTheory_id_orderedGamma_int
      ((isInvertibleTheory_id_iff _).2 ((isIso_inclusion_iff _).1 h))

/-- With two directions: for the integers under addition, with their order and only identity
2-morphisms, every object and every 2-morphism is invertible, and still the maximal Picard
subgroupoid is not everything, because of the 1-morphism `0 ≤ 1`.  The morphisms of every
dimension are discarded when they are not invertible, not only those of the top dimension. -/
theorem not_isIso_inclusion_orderedGammaExt_int :
    ¬ IsIso (picardSubgroupoid.inclusion (orderedGammaExt (Multiplicative ℤ))) := fun h =>
  not_isInvertibleTheory_id_orderedGammaExt_int
    ((isInvertibleTheory_id_iff _).2 ((isIso_inclusion_iff _).1 h))

/-! ### The double delooping of a commutative monoid -/

/-- The double delooping of a commutative monoid `A` is the symmetric monoidal 2-category with one
object, one 1-morphism and the elements of `A` as 2-morphisms. It is its own maximal Picard
subgroupoid exactly when every element of `A` has an additive inverse. -/
theorem isIso_inclusion_barGamma_two_iff (A : Type u) [AddCommMonoid A] :
    IsIso (picardSubgroupoid.inclusion ((barGamma 2).obj (AddCommMonCat.of A))) ↔
      ∀ a : A, IsAddUnit a := by
  rw [isIso_inclusion_iff, ← isInvertibleTheory_id_iff]
  exact isInvertibleTheory_id_barGamma_two_iff A

/-- In the double delooping of the natural numbers the object and the 1-morphism are invertible,
and still the maximal Picard subgroupoid is not everything: the 2-morphism `1` is discarded. -/
theorem not_isIso_inclusion_barGamma_two_nat :
    ¬ IsIso (picardSubgroupoid.inclusion ((barGamma 2).obj (AddCommMonCat.of ℕ))) := by
  rw [isIso_inclusion_barGamma_two_iff]
  intro h
  obtain ⟨b, hb⟩ := (h 1).exists_neg
  omega

/-! ### Symmetric monoidal `∞`-groupoids -/

section Groupoid

/-- With no direction, an object of `A⟨k⟩` is kept exactly when its images under the
morphisms `⟨k⟩ ⟶ ⟨1⟩` of `Γ` are invertible objects. -/
theorem mem_level_zero_iff (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0) {k : SegalGamma}
    (p : (A.obj k).Obj) :
    p ∈ (picardSubgroupoid.level A k (op (zeroIndex 0))).obj (op ⦋0⦌) ↔
      ∀ φ : @Quiver.Hom SegalGamma _ k (1 : ℕ), IsInvertibleObj A (objMap (A.map φ) p) := by
  constructor
  · intro h φ
    have := (h φ (𝟙 ⦋0⦌)).1 (𝟙 _)
    rwa [part_id_id] at this
  · intro h φ v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    refine ⟨fun g => ?_, fun j hj hj0 => absurd hj (Nat.not_lt.2 hj0)⟩
    obtain rfl : g = 𝟙 _ := funext fun i => i.elim0
    rw [part_id_id]
    exact h φ

/-- With no direction, an object of `A⟨1⟩` is kept exactly when it is invertible. -/
theorem mem_level_zero_one_iff (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0)
    (p : (A.obj (1 : ℕ)).Obj) :
    p ∈ (picardSubgroupoid.level A (1 : ℕ) (op (zeroIndex 0))).obj (op ⦋0⦌) ↔
      IsInvertibleObj A p :=
  (mem_range_inclusion_iff A _ _ _ p).symm.trans (mem_range_objMap_inclusion_iff A p)

/-- With no direction, the inclusion of the maximal Picard subgroupoid reflects equivalence of
objects: two of its objects that lie in one path component of the space of objects of `A⟨1⟩` lie
in one path component of its own space of objects, because an object in the path component of
an invertible object is invertible. -/
theorem isEquivalentObj_of_isEquivalentObj_objMap_inclusion (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0)
    {x y : ((picardSubgroupoid A).obj (1 : ℕ)).Obj}
    (h : IsEquivalentObj (A.obj (1 : ℕ)) (objMap ((picardSubgroupoid.inclusion A).app (1 : ℕ)) x)
      (objMap ((picardSubgroupoid.inclusion A).app (1 : ℕ)) y)) :
    IsEquivalentObj ((picardSubgroupoid A).obj (1 : ℕ)) x y := by
  have htrans : ∀ a b c : (A.obj (1 : ℕ)).Obj, IsEquivalentObj (A.obj (1 : ℕ)) a b →
      IsEquivalentObj (A.obj (1 : ℕ)) b c → IsEquivalentObj (A.obj (1 : ℕ)) a c :=
    fun a b c hab hbc => Eq.trans hab hbc
  have key : ∀ u w : (A.obj (1 : ℕ)).Obj, Relation.EqvGen SSet.π₀Rel u w →
      ∀ (hu : u ∈ (picardSubgroupoid.level A (1 : ℕ) (op (zeroIndex 0))).obj (op ⦋0⦌))
        (hw : w ∈ (picardSubgroupoid.level A (1 : ℕ) (op (zeroIndex 0))).obj (op ⦋0⦌)),
        SSet.π₀.mk (X := (picardSubgroupoid.level A (1 : ℕ) (op (zeroIndex 0))).toSSet)
          ⟨u, hu⟩ = SSet.π₀.mk (X := (picardSubgroupoid.level A (1 : ℕ)
            (op (zeroIndex 0))).toSSet) ⟨w, hw⟩ := by
    intro u w huw
    induction huw with
    | rel u w e =>
      obtain ⟨e⟩ := e
      intro hu hw
      have he : e.edge ∈ (picardSubgroupoid.level A (1 : ℕ) (op (zeroIndex 0))).obj (op ⦋1⦌) := by
        refine (mem_range_inclusion_iff A (1 : ℕ) (op (zeroIndex 0)) (op ⦋1⦌) e.edge).1
          ((mem_range_inclusion_iff_forall_vertex A (1 : ℕ) (op (zeroIndex 0)) e.edge).2 fun v => ?_)
        refine (mem_range_inclusion_iff A (1 : ℕ) (op (zeroIndex 0)) (op ⦋0⦌) _).2 ?_
        rcases Fin.eq_zero_or_eq_succ (v.toOrderHom 0) with h0 | ⟨c, h1⟩
        · have hv : v = SimplexCategory.δ 1 := SimplexCategory.Hom.ext_zero_left _ _ h0
          have hsrc : ((A.obj (1 : ℕ)).obj (op (zeroIndex 0))).map (SimplexCategory.δ 1).op
              e.edge = u := e.src_eq
          rw [hv, hsrc]
          exact hu
        · obtain rfl : c = 0 := Subsingleton.elim _ _
          have hv : v = SimplexCategory.δ 0 := SimplexCategory.Hom.ext_zero_left _ _ h1
          have htgt : ((A.obj (1 : ℕ)).obj (op (zeroIndex 0))).map (SimplexCategory.δ 0).op
              e.edge = w := e.tgt_eq
          rw [hv, htgt]
          exact hw
      exact SSet.π₀.sound
        { edge := ⟨e.edge, he⟩
          src_eq := Subtype.ext e.src_eq
          tgt_eq := Subtype.ext e.tgt_eq }
    | refl u => intro hu hw; rfl
    | symm u w _ ih => intro hu hw; exact (ih hw hu).symm
    | trans u t w hut _ ih1 ih2 =>
      intro hu hw
      have ht : t ∈ (picardSubgroupoid.level A (1 : ℕ) (op (zeroIndex 0))).obj (op ⦋0⦌) :=
        (mem_level_zero_one_iff A t).2 (InvertibleObjSanity.isInvertibleObj_of_isEquivalentObj A
          htrans ((SSet.π₀.mk_eq_mk_iff _ _).2 hut) ((mem_level_zero_one_iff A u).1 hu))
      exact (ih1 hu ht).trans (ih2 ht hw)
  exact key _ _ ((SSet.π₀.mk_eq_mk_iff _ _).1 h) x.2 y.2

/-- **The maximal Picard subgroupoid of a symmetric monoidal `∞`-groupoid is a Picard
`∞`-groupoid.**  With no direction, every object of the maximal Picard subgroupoid is invertible
in it: the inverse of an invertible object, the pair of the two and the unit are kept. -/
theorem isInvertibleObj_picardSubgroupoid (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0)
    (x : ((picardSubgroupoid A).obj (1 : ℕ)).Obj) : IsInvertibleObj (picardSubgroupoid A) x := by
  obtain ⟨y, p, e, h0, h1, hf⟩ := isInvertibleObj_objMap_inclusion A x
  have hz : ∀ (f g : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)), f = g :=
    fun f g => isZero_segalGamma_zero.eq_of_src f g
  have he : e ∈ (picardSubgroupoid.level A (0 : ℕ) (op (zeroIndex 0))).obj (op ⦋0⦌) :=
    (mem_level_zero_iff A e).2 fun φ => InvertibleObjSanity.isInvertibleObj_of_isUnitObj A
      ⟨e, by rw [hz φ unitMorphism]; exact IsEquivalentObj.refl _ _⟩
  have hp : p ∈ (picardSubgroupoid.level A (2 : ℕ) (op (zeroIndex 0))).obj (op ⦋0⦌) := by
    refine (mem_level_zero_iff A p).2 fun φ => ?_
    have h3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases Fin.eq_zero_or_eq_succ ((SegalGamma.homEquiv 2 1 φ).1 1) with ha | ⟨a, ha⟩ <;>
      rcases Fin.eq_zero_or_eq_succ ((SegalGamma.homEquiv 2 1 φ).1 2) with hb | ⟨b, hb⟩
    · refine isInvertibleObj_objMap_map_of_forall_eq_zero A φ (fun i => ?_) p
      rcases h3 i with rfl | rfl | rfl
      · exact (SegalGamma.homEquiv 2 1 φ).2
      · exact ha
      · exact hb
    · have hφ : φ = SegalGamma.segalMorphism 2 1 := by
        refine (SegalGamma.homEquiv 2 1).injective (Subtype.ext (funext fun i => ?_))
        obtain rfl : b = 0 := Subsingleton.elim _ _
        rcases h3 i with rfl | rfl | rfl
        · exact (SegalGamma.homEquiv 2 1 φ).2
        · exact ha
        · exact hb
      rw [hφ]
      exact (InvertibleObjSanity.isInvertibleObj_of_isEquivalentObj_fold A p e hf).2
    · have hφ : φ = SegalGamma.segalMorphism 2 0 := by
        refine (SegalGamma.homEquiv 2 1).injective (Subtype.ext (funext fun i => ?_))
        obtain rfl : a = 0 := Subsingleton.elim _ _
        rcases h3 i with rfl | rfl | rfl
        · exact (SegalGamma.homEquiv 2 1 φ).2
        · exact ha
        · exact hb
      rw [hφ]
      exact (InvertibleObjSanity.isInvertibleObj_of_isEquivalentObj_fold A p e hf).1
    · have hφ : φ = foldMorphism := by
        refine (SegalGamma.homEquiv 2 1).injective (Subtype.ext (funext fun i => ?_))
        obtain rfl : a = 0 := Subsingleton.elim _ _
        obtain rfl : b = 0 := Subsingleton.elim _ _
        rcases h3 i with rfl | rfl | rfl
        · exact (SegalGamma.homEquiv 2 1 φ).2
        · exact ha
        · exact hb
      rw [hφ]
      exact InvertibleObjSanity.isInvertibleObj_of_isUnitObj A ⟨e, IsEquivalentObj.symm hf⟩
  refine ⟨objMap ((picardSubgroupoid A).map (SegalGamma.segalMorphism 2 1)) ⟨p, hp⟩, ⟨p, hp⟩,
    ⟨e, he⟩, ?_, IsEquivalentObj.refl _ _, ?_⟩
  · exact isEquivalentObj_of_isEquivalentObj_objMap_inclusion A h0
  · exact isEquivalentObj_of_isEquivalentObj_objMap_inclusion A hf

/-- With no direction the maximal Picard subgroupoid is its own maximal Picard subgroupoid:
nothing more is discarded from it. -/
theorem isIso_inclusion_picardSubgroupoid (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0) :
    IsIso (picardSubgroupoid.inclusion (picardSubgroupoid A)) :=
  (isIso_inclusion_iff _).2 ⟨isInvertibleObj_picardSubgroupoid A,
    fun _ hj hj0 => absurd hj (Nat.not_lt.2 hj0)⟩

/-- With no direction there are no morphisms to discard: the maximal Picard subgroupoid of a
functor from `Γ` to spaces is everything exactly when every object is invertible. -/
theorem isIso_inclusion_zero_iff (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0) :
    IsIso (picardSubgroupoid.inclusion A) ↔ ∀ x : (A.obj (1 : ℕ)).Obj, IsInvertibleObj A x := by
  rw [isIso_inclusion_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun j hj hj0 => absurd hj (Nat.not_lt.2 hj0)⟩⟩

/-- The Picard `∞`-groupoid of the even and the odd line, whose paths are not all constant, is
its own maximal Picard subgroupoid. -/
theorem isIso_inclusion_gammaSpace_lineChains : IsIso (picardSubgroupoid.inclusion (gammaSpace lineChains)) :=
  (isIso_inclusion_zero_iff _).2 isInvertibleObj_gammaSpace_lineChains

/-- A simplicial commutative monoid whose underlying simplicial set is a Kan complex, a
symmetric monoidal `∞`-groupoid, is its own maximal Picard subgroupoid exactly when it has
duals. -/
theorem isIso_inclusion_gammaSpace_iff_hasDuals (N : SimplexCategoryᵒᵖ ⥤ AddCommMonCat.{u})
    [SSet.KanComplex (N ⋙ forget AddCommMonCat.{u})] :
    IsIso (picardSubgroupoid.inclusion (gammaSpace N)) ↔ HasDuals (gammaSpace N) :=
  (isIso_inclusion_zero_iff _).trans (hasDuals_gammaSpace_iff_forall_isInvertibleObj N).symm

/-- In a functor from `Γ` to spaces, the fully dualizable objects are objects of the maximal
Picard subgroupoid: the space of fully dualizable objects lies in its space of objects. -/
theorem mem_range_objMap_inclusion_of_mem_fullyDualizableCore
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0) (hA : IsSymmetricMonoidalComplete A)
    {x : (A.obj (1 : ℕ)).Obj} (hx : x ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌)) :
    x ∈ Set.range (objMap ((picardSubgroupoid.inclusion A).app (1 : ℕ))) :=
  (mem_range_objMap_inclusion_iff A x).2
    (isInvertibleObj_of_isFullyDualizable ((mem_fullyDualizableCore_vertex_iff A hA x).1 hx))

end Groupoid

end PicardSubgroupoidSanity

end HigherCat
