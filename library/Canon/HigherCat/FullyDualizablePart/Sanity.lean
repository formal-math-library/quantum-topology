import Canon.HigherCat.FullyDualizablePart
import Canon.HigherCat.DualizableObject
import Canon.HigherCat.DualizableThreeCategory.Sanity
import Canon.HigherCat.Duals.Witnesses.PicardConverse
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.InvertibleObj.Sanity
import Canon.HigherCat.KDualizableObject.Sanity
import Canon.Lemmas.FurtherTheory.FdPartExamples
import Canon.Lemmas.HigherCat.CodiscreteMonoid
import Canon.Lemmas.HigherCat.FullyDualizablePart

/-!
# Tests of the fully dualizable part of a symmetric monoidal 3-category

* Having duals is what the source asks of a fully dualizable 3-category: duals for the
  objects and adjoints for the 1-morphisms and the 2-morphisms. A symmetric monoidal
  3-category has duals exactly when its identity is its fully dualizable part, and then every
  fully dualizable part of it is an isomorphism.
* The fully dualizable part is unique up to an isomorphism over the ambient 3-category. Its
  objects are the objects that lie in some fully dualizable sub-3-category, and these are
  3-dualizable objects.
* A fully dualizable sub-3-category is injective on the cells of every level. Cells of it that are
  equivalent in the ambient 3-category are equivalent in it, equivalences of it that agree up to
  homotopy in the ambient 3-category do so in it, and it is closed under equivalences of objects.
  The integers without equivalences, mapped to the integers any two of which are equivalent, have
  duals and are a monomorphism, but not a sub-3-category.
* A commutative monoid, as a symmetric monoidal 3-category with only identity morphisms, is
  its own fully dualizable part exactly when it is a group: the integers are, the natural
  numbers are not.
* The fully dualizable part of a commutative monoid is its group of the elements with an
  inverse, and the fully dualizable part of the natural numbers is the zero object alone: a
  proper part. For this, every cell of a fully dualizable sub-3-category of a commutative
  monoid is shown to be a tuple of elements with an inverse.
* The zero object alone is a fully dualizable sub-3-category of the integers that is not the
  fully dualizable part: the part is the largest one. The natural numbers are a symmetric
  monoidal sub-3-category of the integers that is not fully dualizable, although every object
  of it has a dual among the integers: duals are taken in the sub-3-category.
* The functor `⟨m⟩ ↦ ⟨m⟩` has a largest fully dualizable sub-3-category, the point, but is not
  a symmetric monoidal 3-category: only symmetric monoidal 3-categories have a fully dualizable
  part.
* Take the natural numbers as the morphisms of one dimension `j`, with one cell in each dimension
  below and only identities above. In dimensions 1 and 2 none of them but zero has an adjoint,
  and the fully dualizable part is the point. In dimension 3 it is the whole 3-category: nothing
  is asked of 3-morphisms.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

/-! ### Having duals -/

section HasDuals

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3)

/-- Having duals is being a fully dualizable symmetric monoidal `(∞, 3)`-category. -/
theorem IsFullyDualizablePart.hasDuals_iff_isFullyDualizableCategory :
    IsFullyDualizablePart.HasDuals A ↔ IsFullyDualizableCategory A :=
  Iff.rfl

/-- A symmetric monoidal 3-category has duals exactly when its objects have duals, its
1-morphisms have adjoints and its 2-morphisms have adjoints: the conditions on the morphisms
of the degrees `0`, `1` and `2`. -/
theorem IsFullyDualizablePart.hasDuals_iff_hasAdjointsFor :
    IsFullyDualizablePart.HasDuals A ↔
      IsSymmetricMonoidalComplete A ∧
        HasAdjointsFor 0 A ∧ HasAdjointsFor 1 A ∧ HasAdjointsFor 2 A := by
  rw [IsFullyDualizablePart.HasDuals, isFullyDualizableCategory_iff_isThreeDualizableCategory]
  exact and_congr_right fun hA => isThreeDualizableCategory_iff_hasAdjointsFor A hA

/-- A symmetric monoidal 3-category with duals is 3-dualizable. -/
theorem IsFullyDualizablePart.HasDuals.isThreeDualizableCategory
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} (h : IsFullyDualizablePart.HasDuals A) :
    IsThreeDualizableCategory A :=
  ((isFullyDualizableCategory_iff_isThreeDualizableCategory A).1 h).2

end HasDuals

/-! ### The part and the ambient 3-category -/

section General

variable {A D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}

/-- The identity of a symmetric monoidal 3-category with duals is a fully dualizable
sub-3-category. -/
theorem IsFullyDualizablePart.isSubcategory_id_iff (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3) :
    IsFullyDualizablePart.IsSubcategory (𝟙 A) ↔ IsFullyDualizablePart.HasDuals A :=
  ⟨fun h => h.2, IsFullyDualizablePart.isSubcategory_id⟩

/-- A symmetric monoidal 3-category has duals exactly when its fully dualizable part is all of
it: when its identity is its fully dualizable part. -/
theorem isFullyDualizablePart_id_iff (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3) :
    IsFullyDualizablePart (𝟙 A) ↔ IsFullyDualizablePart.HasDuals A := by
  constructor
  · intro h
    exact h.2.1.2
  · intro h
    exact ⟨h.1, IsFullyDualizablePart.isSubcategory_id h,
      fun D' ι' _ => ⟨ι', Category.comp_id ι'⟩⟩

/-- Two fully dualizable parts of the same symmetric monoidal 3-category are isomorphic over
it. -/
theorem IsFullyDualizablePart.exists_iso {D₁ D₂ : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}
    {ι₁ : D₁ ⟶ A} {ι₂ : D₂ ⟶ A} (h₁ : IsFullyDualizablePart ι₁)
    (h₂ : IsFullyDualizablePart ι₂) : ∃ e : D₁ ≅ D₂, e.hom ≫ ι₂ = ι₁ := by
  obtain ⟨κ, hκ⟩ := h₂.2.2 D₁ ι₁ h₁.2.1
  obtain ⟨κ', hκ'⟩ := h₁.2.2 D₂ ι₂ h₂.2.1
  have := h₁.2.1.mono
  have := h₂.2.1.mono
  refine ⟨⟨κ, κ', ?_, ?_⟩, hκ⟩
  · rw [← cancel_mono ι₁, Category.assoc, hκ', hκ, Category.id_comp]
  · rw [← cancel_mono ι₂, Category.assoc, hκ, hκ', Category.id_comp]

/-- If a symmetric monoidal 3-category has duals, its fully dualizable part is all of it:
every fully dualizable part is an isomorphism. -/
theorem IsFullyDualizablePart.isIso_of_hasDuals {ι : D ⟶ A} (h : IsFullyDualizablePart ι)
    (hA : IsFullyDualizablePart.HasDuals A) : IsIso ι := by
  obtain ⟨e, he⟩ := h.exists_iso ((isFullyDualizablePart_id_iff A).2 hA)
  rw [Category.comp_id] at he
  rw [← he]
  infer_instance

/-- A fully dualizable sub-3-category is injective on the simplices of every level. -/
theorem injective_of_isSubcategory {ι : D ⟶ A} (h : IsFullyDualizablePart.IsSubcategory ι)
    (k : SegalGamma) (m : (Fin 3 → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective (((ι.app k).app m).app Δ) :=
  (h.1 k m).1 Δ

/-- Cells of a fully dualizable sub-3-category that lie in one path component of the ambient
3-category lie in one path component of the sub-3-category: the inclusion identifies no cells that
differ. -/
theorem mapπ₀_injective_of_isSubcategory {ι : D ⟶ A} (h : IsFullyDualizablePart.IsSubcategory ι)
    (hA : IsSymmetricMonoidalComplete A) (k : SegalGamma) (m : (Fin 3 → SimplexCategory)ᵒᵖ) :
    Function.Injective (SSet.mapπ₀ ((ι.app k).app m)) := by
  intro a b e
  obtain ⟨x, rfl⟩ := a.mk_surjective
  obtain ⟨y, rfl⟩ := b.mk_surjective
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact h.π₀_mk_eq hA e

/-- Equivalences between cells of a fully dualizable sub-3-category that are homotopic in the
ambient 3-category are homotopic in the sub-3-category: the inclusion identifies no symmetries that
differ. -/
theorem nonempty_compStruct_of_isSubcategory {ι : D ⟶ A}
    (h : IsFullyDualizablePart.IsSubcategory ι) (k : SegalGamma)
    (m : (Fin 3 → SimplexCategory)ᵒᵖ) {x y : ((D.obj k).obj m) _⦋0⦌} (e e' : SSet.Edge x y)
    (t : (e.map ((ι.app k).app m)).CompStruct (SSet.Edge.id _) (e'.map ((ι.app k).app m))) :
    Nonempty (e.CompStruct (SSet.Edge.id y) e') := by
  obtain ⟨s, hs⟩ := (h.1 k m).2 t.simplex (SimplexCategory.δ 1 ≫ SimplexCategory.δ 2) ⟨x, by
    rw [op_comp, Functor.map_comp_apply]
    refine Eq.trans ?_ (congrArg _ t.d₂.symm)
    exact (e.map ((ι.app k).app m)).src_eq.symm⟩
  have key : ∀ (i : Fin 3) (a : ((D.obj k).obj m) _⦋1⦌),
      ((A.obj k).obj m).δ i t.simplex = ((ι.app k).app m).app (op ⦋1⦌) a →
        ((D.obj k).obj m).δ i s = a := fun i a ha =>
    (h.1 k m).1 (op ⦋1⦌) ((NatTrans.naturality_apply ((ι.app k).app m) _ s).trans
      ((congrArg _ hs).trans ha))
  exact ⟨.mk s (key 2 _ t.d₂) (key 0 _ (t.d₀.trans
    (NatTrans.naturality_apply ((ι.app k).app m) (SimplexCategory.σ 0).op y).symm)) (key 1 _ t.d₁)⟩

/-- A fully dualizable sub-3-category of a symmetric monoidal 3-category holds, with an object, all
objects equivalent to it. -/
theorem mem_range_of_isEquivalentObj {ι : D ⟶ A} (h : IsFullyDualizablePart.IsSubcategory ι)
    (hA : IsSymmetricMonoidalComplete A) (d : (D.obj (1 : ℕ)).Obj) {x : (A.obj (1 : ℕ)).Obj}
    (e : IsEquivalentObj (A.obj (1 : ℕ))
      (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d) x) :
    x ∈ Set.range (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)) :=
  ((h.isComponentInclusion (1 : ℕ) _).mem_range_of_π₀_eq
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 e)).1 ⟨d, rfl⟩

/-- The objects of a fully dualizable sub-3-category of `A` are 3-dualizable objects of `A`,
which with three indices are its fully dualizable objects. -/
theorem IsFullyDualizablePart.IsSubcategory.isKDualizableObject {ι : D ⟶ A}
    (h : IsFullyDualizablePart.IsSubcategory ι) (d : (D.obj (1 : ℕ)).Obj) :
    IsKDualizableObject 3 A (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d) :=
  ⟨D, ι, d, h.mono, h.2.1.1,
    (isThreeDualizableCategory_iff_isKDualizable D).1 h.2.isThreeDualizableCategory,
    IsEquivalentObj.refl _ _⟩

/-- The objects of the fully dualizable part are the objects that lie in some fully
dualizable sub-3-category. -/
theorem IsFullyDualizablePart.exists_obj_iff {ι : D ⟶ A} (h : IsFullyDualizablePart ι)
    (x : (A.obj (1 : ℕ)).Obj) :
    (∃ d : (D.obj (1 : ℕ)).Obj,
        ((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d = x) ↔
      ∃ (D' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3) (ι' : D' ⟶ A)
        (d' : (D'.obj (1 : ℕ)).Obj), IsFullyDualizablePart.IsSubcategory ι' ∧
          ((ι'.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d' = x := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨D, ι, d, h.2.1, rfl⟩
  · rintro ⟨D', ι', d', h', rfl⟩
    obtain ⟨κ, rfl⟩ := h.2.2 D' ι' h'
    exact ⟨((κ.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d', rfl⟩

end General

/-! ### Commutative monoids -/

section Monoid

variable (M : Type u) [AddCommMonoid M]

/-- A commutative monoid `M`, as a symmetric monoidal 3-category with the elements of `M` as
objects and only identity morphisms, has duals exactly when every element of `M` has an
inverse: the dual of an object is its inverse. -/
theorem IsFullyDualizablePart.hasDuals_gammaConst_iff :
    IsFullyDualizablePart.HasDuals ((gammaConst 3).obj (AddCommMonCat.of M)) ↔
      ∀ x : M, IsAddUnit x := by
  rw [IsFullyDualizablePart.HasDuals, isFullyDualizableCategory_iff_isThreeDualizableCategory,
    isThreeDualizableCategory_gammaConst_iff]
  exact and_iff_right (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 3 M)

/-- A commutative monoid, as a symmetric monoidal 3-category with only identity morphisms, is
its own fully dualizable part exactly when it is a group. -/
theorem isFullyDualizablePart_id_gammaConst_iff :
    IsFullyDualizablePart (𝟙 ((gammaConst 3).obj (AddCommMonCat.of M))) ↔
      ∀ x : M, IsAddUnit x :=
  (isFullyDualizablePart_id_iff _).trans (IsFullyDualizablePart.hasDuals_gammaConst_iff M)

/-- A homomorphism of commutative monoids that is injective gives a monomorphism of the
symmetric monoidal 3-categories with only identity morphisms: a sub-3-category. -/
theorem mono_gammaConst_map {M N : Type u} [AddCommMonoid M] [AddCommMonoid N] (φ : M →+ N)
    (hφ : Function.Injective φ) : Mono ((gammaConst 3).map (AddCommMonCat.ofHom φ)) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ => (NatTrans.mono_iff_mono_app _).2 fun _ =>
    (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 fun _ _ hab =>
      funext fun j => hφ (congrFun hab j)

end Monoid

/-! ### The fully dualizable part of a commutative monoid -/

/-- An object of a fully dualizable sub-3-category of a commutative monoid is an element with
an inverse: it has a dual in the sub-3-category, and a dual is an inverse. -/
theorem IsFullyDualizablePart.IsSubcategory.isAddUnit_toElement {M : Type u} [AddCommMonoid M]
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}
    {ι : D ⟶ (gammaConst 3).obj (AddCommMonCat.of M)}
    (h : IsFullyDualizablePart.IsSubcategory ι) (d : (D.obj (1 : ℕ)).Obj) :
    IsAddUnit (gammaConst.toElement
      (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d)) := by
  have hD : AdmitsAdjoints 1 (deloopingSpace D) :=
    ((isTwoDualizableCategory_iff_admitsAdjoints D).1
      h.2.isThreeDualizableCategory.isTwoDualizableCategory).1
  obtain ⟨r, hr⟩ := (hD (deloopingArrow D d)).2
  have key := isInvertibleObj_of_isAdjointPair (monoidGamma 0 M)
    (hr.map (cellsMap 1 (deloopingSpaceMap ι)))
  have h1 := (InvertibleObjSanity.isInvertibleObj_monoidGamma_iff 0 M _).1 key
  have hnat := congrArg (fun t => t.app (op ⦋0⦌) d) ((ι.app (1 : ℕ)).naturality
    (toZero fun i : Fin 3 => (cellIndexFunctor 1 (3 + 1)).obj (⦋1⦌, ⦋0⦌) i.succ).op)
  exact hnat ▸ h1

/-- Every simplex of every level of a fully dualizable sub-3-category of a commutative monoid
is a tuple of elements with an inverse: its entry number `β` is the object that the Segal
morphism `γ_β` and a vertex of the simplex give. -/
theorem IsFullyDualizablePart.IsSubcategory.isAddUnit_app {M : Type u} [AddCommMonoid M]
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}
    {ι : D ⟶ (gammaConst 3).obj (AddCommMonCat.of M)}
    (h : IsFullyDualizablePart.IsSubcategory ι) (k : ℕ) (m : (Fin 3 → SimplexCategory)ᵒᵖ)
    (Δ : SimplexCategoryᵒᵖ) (s : ((D.obj k).obj m).obj Δ) (β : Fin k) :
    IsAddUnit ((show Fin k → M from ((ι.app k).app m).app Δ s) β) := by
  let z : zeroIndex 3 ⟶ m.unop := fun i => SimplexCategory.const ⦋0⦌ (m.unop i) 0
  have h1 := h.isAddUnit_toElement
    (((D.obj (1 : ℕ)).obj (op (zeroIndex 3))).map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op
      (((D.obj (1 : ℕ)).map z.op).app Δ
        (((D.map (SegalGamma.segalMorphism k β)).app m).app Δ s)))
  have n1 := congrArg (fun t => (t.app m).app Δ s)
    (ι.naturality (SegalGamma.segalMorphism k β))
  have n2 := congrArg
    (fun t => t.app Δ (((D.map (SegalGamma.segalMorphism k β)).app m).app Δ s))
    ((ι.app (1 : ℕ)).naturality z.op)
  have n3 := congrArg (fun t => t (((D.obj (1 : ℕ)).map z.op).app Δ
      (((D.map (SegalGamma.segalMorphism k β)).app m).app Δ s)))
    (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).naturality
      (SimplexCategory.const ⦋0⦌ Δ.unop 0).op)
  have e : ((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
      (((D.obj (1 : ℕ)).obj (op (zeroIndex 3))).map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op
        (((D.obj (1 : ℕ)).map z.op).app Δ
          (((D.map (SegalGamma.segalMorphism k β)).app m).app Δ s))) =
      fun _ => (show Fin k → M from ((ι.app k).app m).app Δ s) β :=
    n3.trans (n2.trans (n1.trans (gammaConst_map_segalMorphism k β _ m Δ)))
  rw [e] at h1
  exact h1

/-- A map of functors factors through a map that is a monomorphism at every object as soon as
it does so at every object. -/
theorem exists_comp_eq_of_forall_app {C : Type*} [Category C] {E : Type*} [Category E]
    {F G H : C ⥤ E} (v : G ⟶ H) [∀ c, Mono (v.app c)] (f : F ⟶ H)
    (h : ∀ c, ∃ g : F.obj c ⟶ G.obj c, g ≫ v.app c = f.app c) :
    ∃ κ : F ⟶ G, κ ≫ v = f := by
  choose g hg using h
  refine ⟨⟨g, fun c c' t => ?_⟩, ?_⟩
  · rw [← cancel_mono (v.app c'), Category.assoc, hg, f.naturality, Category.assoc,
      v.naturality, ← Category.assoc, hg]
  · ext c
    exact hg c

/-- An injective homomorphism `φ : N →+ M` of commutative monoids whose image is the set of
the elements of `M` with an inverse is the fully dualizable part of `M`: `N` is then a group,
so it has duals, and every fully dualizable sub-3-category of `M` consists of tuples of
elements with an inverse, so it factors through `N`. -/
theorem isFullyDualizablePart_gammaConst_map {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]
    (φ : N →+ M) (hφ : Function.Injective φ) (hr : ∀ x : M, IsAddUnit x ↔ ∃ y, φ y = x) :
    IsFullyDualizablePart ((gammaConst 3).map (AddCommMonCat.ofHom φ)) := by
  have hN : ∀ y : N, IsAddUnit y := fun y => by
    obtain ⟨x', hx'⟩ := ((hr (φ y)).2 ⟨y, rfl⟩).exists_neg
    obtain ⟨y', rfl⟩ := (hr x').1 (IsAddUnit.of_add_eq_zero (φ y) (by rw [add_comm, hx']))
    exact IsAddUnit.of_add_eq_zero y' (hφ (by rw [map_add, hx', map_zero]))
  have hm := mono_gammaConst_map φ hφ
  refine ⟨GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 3 M,
    IsFullyDualizablePart.isSubcategory_of_mono _ (fun _ _ _ _ _ _ e => e)
      ((IsFullyDualizablePart.hasDuals_gammaConst_iff N).2 hN), fun D' ι' h' => ?_⟩
  have : ∀ k, Mono (((gammaConst 3).map (AddCommMonCat.ofHom φ)).app k) := fun k =>
    (NatTrans.mono_iff_mono_app _).1 hm k
  refine exists_comp_eq_of_forall_app _ ι' fun k => ?_
  have : ∀ m, Mono ((((gammaConst 3).map (AddCommMonCat.ofHom φ)).app k).app m) := fun m =>
    (NatTrans.mono_iff_mono_app _).1 inferInstance m
  refine exists_comp_eq_of_forall_app _ (ι'.app k) fun m => ?_
  have : ∀ Δ, Mono (((((gammaConst 3).map (AddCommMonCat.ofHom φ)).app k).app m).app Δ) :=
    fun Δ => (NatTrans.mono_iff_mono_app _).1 inferInstance Δ
  refine exists_comp_eq_of_forall_app _ ((ι'.app k).app m) fun Δ => ?_
  have hs : ∀ (s : ((D'.obj k).obj m).obj Δ) (β : Fin k),
      ∃ y : N, φ y = (show Fin k → M from ((ι'.app k).app m).app Δ s) β := fun s β =>
    (hr _).1 (h'.isAddUnit_app k m Δ s β)
  choose g hg using hs
  exact ⟨↾fun s => (g s : Fin k → N), by
    ext s
    exact funext fun β => hg s β⟩

/-- The fully dualizable part of a commutative monoid, as a symmetric monoidal 3-category with
only identity morphisms, is its group of the elements with an inverse. -/
theorem isFullyDualizablePart_gammaConst_map_coeHom (M : Type u) [AddCommMonoid M] :
    IsFullyDualizablePart ((gammaConst 3).map (AddCommMonCat.ofHom (AddUnits.coeHom M))) :=
  isFullyDualizablePart_gammaConst_map _ (fun _ _ hab => AddUnits.ext hab) fun x =>
    ⟨fun hx => ⟨hx.addUnit, rfl⟩, by
      rintro ⟨y, rfl⟩
      exact y.isAddUnit⟩

/-- The fully dualizable part of the natural numbers under addition is the zero object alone:
a proper part, the object `1` of the natural numbers not being in it. -/
theorem isFullyDualizablePart_gammaConst_zero_nat :
    IsFullyDualizablePart ((gammaConst 3).map (AddCommMonCat.ofHom (0 : PUnit.{1} →+ ℕ))) :=
  isFullyDualizablePart_gammaConst_map _ (fun _ _ _ => rfl) fun x =>
    ⟨fun hx => ⟨PUnit.unit, (isAddUnit_iff_eq_zero.1 hx).symm⟩, by
      rintro ⟨y, rfl⟩
      exact isAddUnit_zero⟩

/-! ### The integers and the natural numbers -/

/-- The integers under addition with only identity morphisms have duals, the dual of `x`
being `-x`: they are their own fully dualizable part. -/
theorem isFullyDualizablePart_id_gammaConst_int :
    IsFullyDualizablePart (𝟙 ((gammaConst 3).obj (AddCommMonCat.of ℤ))) :=
  (isFullyDualizablePart_id_gammaConst_iff ℤ).2 fun x => AddGroup.isAddUnit x

/-- The natural numbers under addition with only identity morphisms do not have duals, the
object `1` having no dual: they are not their own fully dualizable part. -/
theorem not_isFullyDualizablePart_id_gammaConst_nat :
    ¬ IsFullyDualizablePart (𝟙 ((gammaConst 3).obj (AddCommMonCat.of ℕ))) := fun h => by
  obtain ⟨y, hy⟩ := ((isFullyDualizablePart_id_gammaConst_iff ℕ).1 h 1).exists_neg
  omega

/-- The zero object alone is a fully dualizable sub-3-category of the integers. -/
theorem isSubcategory_gammaConst_zero_int :
    IsFullyDualizablePart.IsSubcategory
      ((gammaConst 3).map (AddCommMonCat.ofHom (0 : PUnit.{1} →+ ℤ))) :=
  have := mono_gammaConst_map (0 : PUnit.{1} →+ ℤ) fun _ _ _ => rfl
  IsFullyDualizablePart.isSubcategory_of_mono _ (fun _ _ _ _ _ _ e => e)
    ((IsFullyDualizablePart.hasDuals_gammaConst_iff PUnit.{1}).2 fun x => AddGroup.isAddUnit x)

/-- The integers, a fully dualizable sub-3-category of themselves, do not factor through the
zero object: a map to the zero object followed by its inclusion sends the object `1` to `0`. -/
theorem not_exists_comp_gammaConst_zero_int :
    ¬ ∃ κ : (gammaConst 3).obj (AddCommMonCat.of ℤ) ⟶
        (gammaConst 3).obj (AddCommMonCat.of PUnit.{1}),
      κ ≫ (gammaConst 3).map (AddCommMonCat.ofHom (0 : PUnit.{1} →+ ℤ)) = 𝟙 _ := by
  rintro ⟨κ, hκ⟩
  have h1 := congrArg (fun F : (gammaConst 3).obj (AddCommMonCat.of ℤ) ⟶
      (gammaConst 3).obj (AddCommMonCat.of ℤ) =>
    gammaConst.toElement (((F.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
      (gammaConst.ofElement 3 (op (zeroIndex 3)) (1 : ℤ)))) hκ
  exact absurd (show (0 : ℤ) = 1 from h1) (by decide)

/-- The integers are a symmetric monoidal 3-category, and the zero object alone is a fully
dualizable sub-3-category of them that is not their fully dualizable part: the part is the
largest fully dualizable sub-3-category, and the integers themselves do not factor through the
zero object. -/
theorem isSymmetricMonoidalComplete_and_isSubcategory_and_not_isFullyDualizablePart_zero_int :
    IsSymmetricMonoidalComplete ((gammaConst 3).obj (AddCommMonCat.of ℤ)) ∧
      IsFullyDualizablePart.IsSubcategory
        ((gammaConst 3).map (AddCommMonCat.ofHom (0 : PUnit.{1} →+ ℤ))) ∧
      ¬ IsFullyDualizablePart ((gammaConst 3).map (AddCommMonCat.ofHom (0 : PUnit.{1} →+ ℤ))) :=
  ⟨GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 3 ℤ,
    isSubcategory_gammaConst_zero_int, fun h =>
    not_exists_comp_gammaConst_zero_int (h.2.2 _ (𝟙 _)
      ((IsFullyDualizablePart.isSubcategory_id_iff _).2
        ((IsFullyDualizablePart.hasDuals_gammaConst_iff ℤ).2 fun x => AddGroup.isAddUnit x)))⟩

/-- The integers are their own fully dualizable part and the zero object alone is a fully
dualizable sub-3-category of them, through which the part does not factor: the fully
dualizable part is the largest fully dualizable sub-3-category, not the smallest. -/
theorem isFullyDualizablePart_id_and_isSubcategory_and_not_exists_comp_zero_int :
    IsFullyDualizablePart (𝟙 ((gammaConst 3).obj (AddCommMonCat.of ℤ))) ∧
      IsFullyDualizablePart.IsSubcategory
        ((gammaConst 3).map (AddCommMonCat.ofHom (0 : PUnit.{1} →+ ℤ))) ∧
      ¬ ∃ κ : (gammaConst 3).obj (AddCommMonCat.of ℤ) ⟶
          (gammaConst 3).obj (AddCommMonCat.of PUnit.{1}),
        κ ≫ (gammaConst 3).map (AddCommMonCat.ofHom (0 : PUnit.{1} →+ ℤ)) = 𝟙 _ :=
  ⟨isFullyDualizablePart_id_gammaConst_int, isSubcategory_gammaConst_zero_int,
    not_exists_comp_gammaConst_zero_int⟩

/-- The empty sub-3-category is not a fully dualizable sub-3-category. All its objects have
duals and all its morphisms have adjoints, there being none, but it has no unit object and so
is not a symmetric monoidal 3-category. -/
theorem hasDuals_and_not_isSubcategory_of_empty (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3)
    (ι : (Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const 3 (discrete.obj PEmpty.{u + 1})) ⟶ A) :
    HasDuals ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const 3 (discrete.obj PEmpty.{u + 1}))) ∧
      ¬ IsFullyDualizablePart.IsSubcategory ι := by
  refine ⟨⟨fun f => PEmpty.elim f, fun j _ _ f => PEmpty.elim f⟩, fun h => ?_⟩
  obtain ⟨x⟩ := GammaCompleteSanity.nonempty_obj_obj_one h.2.1
  exact PEmpty.elim x

/-- The natural numbers are a symmetric monoidal sub-3-category of the integers, and the
integers have duals, but the natural numbers are not a fully dualizable sub-3-category: the
dual of an object is asked in the sub-3-category, and `-1` is not a natural number. -/
theorem hasDuals_and_not_isSubcategory_gammaConst_natCast :
    (∀ m K, CobordismLurie.IsPathComponentInclusion
        ((((gammaConst 3).map (AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ))).app m).app K)) ∧
      IsFullyDualizablePart.HasDuals ((gammaConst 3).obj (AddCommMonCat.of ℤ)) ∧
        ¬ IsFullyDualizablePart.IsSubcategory
          ((gammaConst 3).map (AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ))) := by
  refine ⟨fun _ _ => ⟨fun _ _ _ e => funext fun j => Nat.cast_injective (R := ℤ) (congrFun e j),
      fun _ _ e => e⟩,
    (IsFullyDualizablePart.hasDuals_gammaConst_iff ℤ).2 fun x => AddGroup.isAddUnit x,
    fun h => ?_⟩
  obtain ⟨y, hy⟩ := ((IsFullyDualizablePart.hasDuals_gammaConst_iff ℕ).1 h.2 1).exists_neg
  omega

/-- The integers with identities only have duals, and their map to the integers any two of which are
equivalent is a monomorphism of symmetric monoidal 3-categories. It is not a sub-3-category, as it
identifies objects that differ: a monomorphism of models need not be an inclusion up to
equivalence. -/
theorem mono_and_hasDuals_and_not_isSubcategory_toCodiscreteMonoid :
    IsSymmetricMonoidalComplete (codiscreteMonoid ℤ) ∧ Mono (toCodiscreteMonoid ℤ) ∧
      IsFullyDualizablePart.HasDuals ((gammaConst 3).obj (AddCommMonCat.of ℤ)) ∧
        ¬ IsFullyDualizablePart.IsSubcategory (toCodiscreteMonoid ℤ) := by
  have hV : ∀ m k, Nonempty (((gammaSet.obj (AddCommMonCat.of ℤ) ⋙
      Functor.const (Fin 3 → SimplexCategory)ᵒᵖ).obj m).obj k) := fun _ _ => ⟨fun _ => (0 : ℤ)⟩
  have hA := Published3.isSymmetricMonoidalComplete_codiscreteGamma
    (gammaSet.obj (AddCommMonCat.of ℤ) ⋙ Functor.const (Fin 3 → SimplexCategory)ᵒᵖ)
  refine ⟨hA, inferInstance,
    (IsFullyDualizablePart.hasDuals_gammaConst_iff ℤ).2 fun x => AddGroup.isAddUnit x, fun h => ?_⟩
  have e := h.π₀_mk_eq hA (x := gammaConst.ofElement 3 (op (zeroIndex 3)) (0 : ℤ))
    (y := gammaConst.ofElement 3 (op (zeroIndex 3)) (1 : ℤ)) (π₀_mk_eq_nerve_codiscrete _ _ _)
  exact absurd (congrFun (congrArg (π₀DiscreteEquiv (Fin 1 → ℤ)) e) 0) (by decide)

/-! ### A functor that is not a symmetric monoidal 3-category -/

/-- The functor `⟨m⟩ ↦ Hom(⟨1⟩, ⟨m⟩)`, whose value at `⟨m⟩` is the set `⟨m⟩` itself, taken as
discrete spaces, mapped to the natural numbers under addition: an element of `⟨m⟩` goes to the
tuple with the entry `1` at this element and `0` elsewhere, and the base point to the tuple of
zeros. -/
def unitTuples : (coyoneda (C := SegalGamma)).obj (op (1 : ℕ)) ⋙ SimplicialObject.const Type ⋙
    Functor.const (Fin 3 → SimplexCategory)ᵒᵖ ⟶ (gammaConst 3).obj (AddCommMonCat.of ℕ) where
  app m :=
    { app := fun k =>
        { app := fun Δ => ↾fun f => gammaPush f.hom.toFun fun _ : Fin 1 => (1 : ℕ) } }
  naturality m m' g := by
    ext k Δ f
    exact (gammaPush_comp (M := ℕ) f.hom.toFun g.hom.toFun g.hom.map_point fun _ => 1).symm

/-- An element of `⟨m⟩` is determined by its tuple. -/
theorem unitTuples_injective (m : ℕ) (k : (Fin 3 → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective (((unitTuples.app m).app k).app Δ) := by
  intro f g h
  have h1 : ∀ i : Fin m, f.hom.toFun (1 : Fin 2) = i.succ ↔ g.hom.toFun (1 : Fin 2) = i.succ := by
    intro i
    have h2 : (∑ a : Fin 1, if f.hom.toFun a.succ = i.succ then 1 else 0) =
      ∑ a : Fin 1, if g.hom.toFun a.succ = i.succ then 1 else 0 := congrFun h i
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.succ_zero_eq_one] at h2
    constructor
    · intro hf
      by_contra hg
      rw [if_pos hf, if_neg hg] at h2
      exact one_ne_zero h2
    · intro hg
      by_contra hf
      rw [if_neg hf, if_pos hg] at h2
      exact one_ne_zero h2.symm
  refine (SegalGamma.homEquiv 1 m).injective (Subtype.ext (funext fun a => ?_))
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
  · exact f.hom.map_point.trans g.hom.map_point.symm
  · obtain rfl : a = 0 := Subsingleton.elim _ _
    rcases Fin.eq_zero_or_eq_succ (f.hom.toFun (1 : Fin 2)) with hf | ⟨i, hf⟩
    · rcases Fin.eq_zero_or_eq_succ (g.hom.toFun (1 : Fin 2)) with hg | ⟨i, hg⟩
      · exact hf.trans hg.symm
      · exact ((h1 i).2 hg).trans hg.symm
    · exact hf.trans ((h1 i).1 hf).symm

/-- The functor `⟨m⟩ ↦ Hom(⟨1⟩, ⟨m⟩)`, taken as discrete spaces, has a largest fully dualizable
sub-3-category, the point.  It is not a symmetric monoidal 3-category, since `⟨2⟩` has three
elements and `⟨1⟩ × ⟨1⟩` has four, and so the point is not its fully dualizable part. -/
theorem exists_largest_isSubcategory_and_not_isFullyDualizablePart_coyoneda :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
      (ι : D ⟶ (coyoneda (C := SegalGamma)).obj (op (1 : ℕ)) ⋙ SimplicialObject.const Type ⋙
        Functor.const (Fin 3 → SimplexCategory)ᵒᵖ),
      IsFullyDualizablePart.IsSubcategory ι ∧
        (∀ (D' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (ι' : D' ⟶ _),
          IsFullyDualizablePart.IsSubcategory ι' → ∃ κ : D' ⟶ D, κ ≫ ι = ι') ∧
        ¬ IsFullyDualizablePart ι := by
  have hj : Mono unitTuples := (NatTrans.mono_iff_mono_app _).2 fun m =>
    (NatTrans.mono_iff_mono_app _).2 fun k => (NatTrans.mono_iff_mono_app _).2 fun Δ =>
      (mono_iff_injective _).2 (unitTuples_injective m k Δ)
  obtain ⟨ι, hι⟩ : ∃ ι : (gammaConst 3).obj (AddCommMonCat.of PUnit.{1}) ⟶ _,
      ι ≫ unitTuples = (gammaConst 3).map (AddCommMonCat.ofHom (0 : PUnit.{1} →+ ℕ)) := by
    have : ∀ m, Mono (unitTuples.app m) := (NatTrans.mono_iff_mono_app _).1 hj
    refine exists_comp_eq_of_forall_app _ _ fun (m : ℕ) => ?_
    have : ∀ k, Mono ((unitTuples.app m).app k) := (NatTrans.mono_iff_mono_app _).1 inferInstance
    refine exists_comp_eq_of_forall_app _ _ fun k => ?_
    have : ∀ Δ, Mono (((unitTuples.app m).app k).app Δ) :=
      (NatTrans.mono_iff_mono_app _).1 inferInstance
    refine exists_comp_eq_of_forall_app _ _ fun Δ => ?_
    refine ⟨↾fun _ => (SegalGamma.homEquiv 1 m).symm ⟨fun _ => 0, rfl⟩, ?_⟩
    ext a
    funext i
    have h0 : gammaPush (fun _ : Fin 2 => (0 : Fin (m + 1))) (fun _ : Fin 1 => (1 : ℕ)) i = 0 :=
      Finset.sum_eq_zero fun _ _ => if_neg (Fin.succ_ne_zero i).symm
    exact h0
  have hι' : Mono (ι ≫ unitTuples) := hι ▸ mono_gammaConst_map _ fun _ _ _ => rfl
  have := mono_of_mono ι unitTuples
  refine ⟨_, ι, IsFullyDualizablePart.isSubcategory_of_mono ι (fun _ _ _ _ _ _ e => e)
    ((IsFullyDualizablePart.hasDuals_gammaConst_iff PUnit.{1}).2 fun x => AddGroup.isAddUnit x),
    fun D' ι' h' => ?_,
    fun h => GammaCompleteSanity.not_isSymmetricMonoidalComplete_coyoneda_comp_const 3 h.1⟩
  have := h'.mono
  obtain ⟨κ, hκ⟩ := isFullyDualizablePart_gammaConst_zero_nat.2.2 D' (ι' ≫ unitTuples)
    (IsFullyDualizablePart.isSubcategory_of_mono _ (fun _ _ _ _ _ _ e => e) h'.2)
  exact ⟨κ, by rw [← cancel_mono unitTuples, Category.assoc, hι, hκ]⟩

/-! ### Morphisms without adjoints -/

/-- The natural numbers as the endomorphisms of one object (`j = 1`), or as the endomorphisms of
the identity of one object (`j = 2`): the fully dualizable part is the point and not the whole
3-category, as no such morphism other than zero has an adjoint. -/
theorem exists_isFullyDualizablePart_barInitGamma {j : ℕ} (hj : 0 < j) (hj' : j < 3) :
    (∃ ι : (gammaConst 3).obj (AddCommMonCat.of PUnit.{1}) ⟶
        (barInitGamma j 3 hj'.le).obj (AddCommMonCat.of ℕ), IsFullyDualizablePart ι) ∧
      ¬ IsFullyDualizablePart (𝟙 ((barInitGamma j 3 hj'.le).obj (AddCommMonCat.of ℕ))) := by
  refine ⟨⟨_, FurtherTheory.FdPartExamples.isFullyDualizablePart_zero hj hj' hj'.le⟩, fun h => ?_⟩
  obtain ⟨c, hc⟩ := FurtherTheory.FdPartExamples.exists_ne_zeroCell hj hj'.le
  have h0 := FurtherTheory.FdPartExamples.eq_zeroTrans_of_admitsAdjoints hj hj'.le
    (((isFullyDualizablePart_id_iff _).1 h).2.2 j hj hj') (𝟙 _)
  exact hc (congrArg (fun T => ((T.app (1 : ℕ)).app _).app _ c) h0)

/-- The natural numbers as the 3-morphisms of a 3-category with one cell in each lower dimension:
it has duals, so it is its own fully dualizable part. -/
theorem isFullyDualizablePart_id_barInitGamma_three :
    IsFullyDualizablePart (𝟙 ((barInitGamma 3 3 le_rfl).obj (AddCommMonCat.of ℕ))) :=
  (isFullyDualizablePart_id_iff _).2
    FurtherTheory.FdPartExamples.isFullyDualizableCategory_cells_three

end HigherCat

namespace Supplements

open CategoryTheory Opposite HigherCat

/-- The functor `⟨m⟩ ↦ Hom(⟨1⟩, ⟨m⟩)`, taken as discrete spaces, has no fully dualizable part: only
a symmetric monoidal 3-category has one, and this functor is none, since `⟨2⟩` has three elements
and `⟨1⟩ × ⟨1⟩` has four. -/
theorem not_isFullyDualizablePart_coyoneda (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
    (ι : D ⟶ coyoneda.obj (op (SegalGamma.ofNat 1)) ⋙ SimplicialObject.const Type ⋙
      Functor.const (Fin 3 → SimplexCategory)ᵒᵖ) : ¬ IsFullyDualizablePart ι :=
  fun h => GammaCompleteSanity.not_isSymmetricMonoidalComplete_coyoneda_comp_const 3 h.1

end Supplements
