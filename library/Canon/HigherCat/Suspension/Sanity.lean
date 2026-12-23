import Canon.HigherCat.Suspension
import Canon.HigherCat.KTuplyMonoidal.Sanity
import Canon.HigherCat.KTuplyMonoidalNCategory.Sanity
import Mathlib.GroupTheory.Perm.Fin
import Canon.HigherCat.NCategory.Sanity
import Canon.Lemmas.HigherCat.DiscreteSegalMonoid
import Canon.Lemmas.HigherCat.MonoidOfSegalSet
import Mathlib.Algebra.Category.MonCat.Adjunctions
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Tests of the suspension functor

* The categories: the category of 0-tuply monoidal weak 0-categories is the category of sets,
  empty set included, and that of 1-tuply monoidal ones is the category of monoids, conjugate
  homomorphisms being different maps; the forgetful functor becomes the forgetful functor from
  monoids to sets.
* The example of the source: a suspension functor from sets exists, and it sends a set to the
  free monoid on it.
* Properties: suspension functors are unique up to isomorphism, and a suspension functor keeps
  colimits, so that the empty set goes to the trivial monoid.
* Non-examples: the functor sending every set to the trivial monoid is no suspension functor.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

/-! ### The simplicial space of a 1-tuply monoidal 0-category -/

/-- There is one place in a multi-index of length one. -/
theorem eq_zero_of_fin_one_add_zero (i : Fin (1 + 0)) : i = 0 :=
  Fin.ext (by omega)

/-- The multi-index of length one with the given entry. -/
def singleIndex : SimplexCategory ⥤ (Fin (1 + 0) → SimplexCategory) :=
  Functor.pi' fun _ => 𝟭 _

/-- A multi-index of length one is the one with its only entry. -/
def singleIndexIso : Pi.eval (fun _ : Fin (1 + 0) => SimplexCategory) 0 ⋙ singleIndex ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun k => Pi.isoMk fun i => eqToIso (congrArg k (eq_zero_of_fin_one_add_zero i).symm))
    (fun {k l} f => funext fun i => by
      obtain rfl : i = 0 := eq_zero_of_fin_one_add_zero i
      exact (Category.comp_id (f 0)).trans (Category.id_comp (f 0)).symm)

/-- The delooping of a 1-tuply monoidal 0-category, as a simplicial space. -/
def deloopingSimplicial : KTuplyMonoidalNCat.{u} 1 0 ⥤ SimplicialObject SSet.{u} where
  obj C := singleIndex.op ⋙ C.monoidal.delooping
  map f := Functor.whiskerLeft singleIndex.op f.hom

/-- The delooping is a Segal space. -/
theorem isSegalSpace_deloopingSimplicial (C : KTuplyMonoidalNCat.{u} 1 0) :
    IsSegalSpace (deloopingSimplicial.obj C) := by
  have e : sliceFunctor (0 : Fin (1 + 0)) (zeroIndex (1 + 0)) = singleIndex :=
    Functor.pi_ext _ _ fun i => by
      obtain rfl : i = 0 := eq_zero_of_fin_one_add_zero i
      rfl
  have h := C.monoidal.isKMonoidal.1.1.1 0 (zeroIndex (1 + 0))
  show IsSegalSpace (singleIndex.op ⋙ C.monoidal.delooping)
  rw [← e]
  exact h

/-- Its space of objects is weakly contractible. -/
theorem isWeakEquivalence_toUnit_deloopingSimplicial (C : KTuplyMonoidalNCat.{u} 1 0) :
    IsWeakEquivalence (toUnit ((deloopingSimplicial.obj C) _⦋0⦌)) := by
  have e : (freezeFunctor (0 : Fin (1 + 0)) fun _ => ⦋1⦌).obj (zeroIndex (1 + 0)) =
      singleIndex.obj ⦋0⦌ := by
    funext i
    obtain rfl : i = 0 := eq_zero_of_fin_one_add_zero i
    rfl
  have h := C.monoidal.isKMonoidal.2 0 rfl 0 rfl (zeroIndex (1 + 0))
  rw [e] at h
  exact h

/-- A simplicial set isomorphic to a homotopically discrete one is homotopically discrete. -/
theorem isWeakEquivalence_toComponentsSSet_app_of_iso {K L : SSet.{u}} (e : K ≅ L)
    (hL : IsHomotopicallyDiscrete L) : IsWeakEquivalence (toComponentsSSet.app K) :=
  isWeakEquivalence_toComponentsSSet_app_of_discrete (φ := e.hom ≫ toComponentsSSet.app L)
    ((@isWeakEquivalence_of_isIso _ _ _ e.isIso_hom).comp hL)

/-- Its space of arrows is homotopically discrete. -/
theorem isWeakEquivalence_toComponents_deloopingSimplicial_one (C : KTuplyMonoidalNCat.{u} 1 0) :
    IsWeakEquivalence (toComponentsSSet.app ((deloopingSimplicial.obj C) _⦋1⦌)) := by
  have e : singleIndex.obj ⦋1⦌ = (shiftIndexFunctor 1 0).obj (zeroIndex 0) := by
    rw [shiftIndexFunctor_obj_zero]
    rfl
  exact isWeakEquivalence_toComponentsSSet_app_of_iso
    (eqToIso (congrArg (fun L => C.monoidal.delooping.obj (op L)) e) ≪≫
      C.monoidal.shiftIso.app (op (zeroIndex 0))) C.1.2.2

/-- The simplicial sets of path components of the deloopings. -/
noncomputable abbrev deloopingComponents : KTuplyMonoidalNCat.{u} 1 0 ⥤ SSet.{u} :=
  deloopingSimplicial ⋙ (Functor.whiskeringRight _ _ _).obj SSet.π₀Functor

noncomputable instance deloopingComponents.instIsStrictSegal (C : KTuplyMonoidalNCat.{u} 1 0) :
    (deloopingComponents.obj C).IsStrictSegal :=
  isStrictSegal_components_of_isSegalSpace (isSegalSpace_deloopingSimplicial C)
    (isWeakEquivalence_toUnit_deloopingSimplicial C)
    (isWeakEquivalence_toComponents_deloopingSimplicial_one C)

noncomputable instance deloopingComponents.instUnique (C : KTuplyMonoidalNCat.{u} 1 0) :
    Unique ((deloopingComponents.obj C) _⦋0⦌) where
  default :=
    (existsUnique_components_zero (isWeakEquivalence_toUnit_deloopingSimplicial C)).exists.choose
  uniq x :=
    have h := existsUnique_components_zero (isWeakEquivalence_toUnit_deloopingSimplicial C)
    h.unique (y₁ := x) trivial trivial

/-- The monoid of a 1-tuply monoidal 0-category: the components of the arrows of its delooping,
with composition. -/
noncomputable def toMonoid : KTuplyMonoidalNCat.{u} 1 0 ⥤ MonCat.{u} :=
  monoidOfSegalSet deloopingComponents

/-! ### Monoids as 1-tuply monoidal 0-categories -/

/-- The 1-tuply monoidal 0-category of a monoid: its nerve as delooping. -/
noncomputable def ofMonoidObj (M : MonCat.{u}) : KTuplyMonoidalNCat.{u} 1 0 :=
  .mk (NUpleSimplicialSpace.const 0 (discrete.obj M)) (isNCategory_const_zero_discrete M)
    (KTuplyMonoidalStructure.ofMonoid M)

/-- The space of objects of the delooping of a monoid is one point. -/
theorem subsingleton_obj_ofMonoidObj (M : MonCat.{u}) :
    Subsingleton (ofMonoidObj M).monoidal.delooping.Obj :=
  (nerveEquiv (C := SingleObj M)).unique.instSubsingleton

/-- Monoids as 1-tuply monoidal 0-categories, functorially. -/
noncomputable def ofMonoid : MonCat.{u} ⥤ KTuplyMonoidalNCat.{u} 1 0 where
  obj := ofMonoidObj
  map f := InducedCategory.homMk (NUpleSimplicialSpace.ofSimplicial.map
    (Functor.whiskerRight (monoidNerveFunctor.map f) discrete))
  map_id _ := InducedCategory.hom_ext rfl
  map_comp _ _ := InducedCategory.hom_ext rfl

/-- The delooping is naturally isomorphic to the simplicial space it gives. -/
noncomputable def deloopingIso (C : KTuplyMonoidalNCat.{u} 1 0) :
    C.monoidal.delooping ≅ NUpleSimplicialSpace.ofSimplicial.obj (deloopingSimplicial.obj C) :=
  Functor.isoWhiskerRight (NatIso.op singleIndexIso) C.monoidal.delooping

/-- Three commuting squares side by side commute. -/
theorem comp_eq_of_squares {V : Type*} [Category V] {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : V} {f₀ : a₀ ⟶ b₀}
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {f₃ : a₃ ⟶ b₃} {p : b₀ ⟶ b₁} {p' : a₀ ⟶ a₁} {q : b₁ ⟶ b₂}
    {q' : a₁ ⟶ a₂} {r : b₂ ⟶ b₃} {r' : a₂ ⟶ a₃} (h₁ : p' ≫ f₁ = f₀ ≫ p)
    (h₂ : f₁ ≫ q = q' ≫ f₂) (h₃ : f₂ ≫ r = r' ≫ f₃) :
    f₀ ≫ p ≫ q ≫ r = (p' ≫ q' ≫ r') ≫ f₃ := by
  rw [← Category.assoc f₀, ← h₁, Category.assoc, ← Category.assoc f₁, h₂, Category.assoc, h₃]
  simp only [Category.assoc]

/-- The map from a 1-tuply monoidal 0-category to the one of its monoid. -/
noncomputable def toOfMonoid :
    𝟭 (KTuplyMonoidalNCat.{u} 1 0) ⟶ toMonoid ⋙ ofMonoid where
  app C :=
    InducedCategory.homMk ((deloopingIso C).hom ≫ NUpleSimplicialSpace.ofSimplicial.map
        (Functor.whiskerLeft (deloopingSimplicial.obj C) toComponentsSSet ≫
          Functor.whiskerRight ((monoidOfSegalSetNerveIso deloopingComponents).hom.app C) discrete))
  naturality C D f := by
    refine InducedCategory.hom_ext ?_
    ext L : 2
    exact comp_eq_of_squares (f₁ := (deloopingSimplicial.map f).app (op (L.unop 0)))
      (f₂ := discrete.map ((deloopingComponents.map f).app (op (L.unop 0))))
      (f.hom.naturality ((NatIso.op singleIndexIso).hom.app L))
      (toComponentsSSet.naturality ((deloopingSimplicial.map f).app (op (L.unop 0))))
      ((discrete.map_comp _ _).symm.trans ((congrArg (fun g => discrete.map
        (g.app (op (L.unop 0))))
          ((monoidOfSegalSetNerveIso deloopingComponents).hom.naturality f)).trans
            (discrete.map_comp _ _)))

/-- This map is a weak equivalence. -/
theorem weakEquivalences_toOfMonoid (C : KTuplyMonoidalNCat.{u} 1 0) :
    KTuplyMonoidalNCat.weakEquivalences 1 0 (toOfMonoid.app C) := by
  intro L
  refine IsWeakEquivalence.comp (@isWeakEquivalence_of_isIso _ _ _
    ((deloopingIso C).app L).isIso_hom) (IsWeakEquivalence.comp ?_
      (@isWeakEquivalence_of_isIso _ _ _ ?_))
  · exact isWeakEquivalence_toComponentsSSet_app_of_isSegalSpace
      (isSegalSpace_deloopingSimplicial C) (isWeakEquivalence_toUnit_deloopingSimplicial C)
      (isWeakEquivalence_toComponents_deloopingSimplicial_one C) (L.unop 0).len
  · exact Functor.map_isIso discrete _

/-- Weak equivalences give isomorphisms of monoids. -/
theorem isInvertedBy_toMonoid :
    (KTuplyMonoidalNCat.weakEquivalences.{u} 1 0).IsInvertedBy toMonoid := fun C D f hf => by
  have : IsIso ((forget MonCat.{u}).map (toMonoid.map f)) :=
    (isIso_iff_bijective _).2 (hf (op (singleIndex.obj ⦋1⦌))).bijective_mapπ₀
  exact isIso_of_reflects_iso _ (forget MonCat.{u})

/-- The components of the delooping of the nerve of a monoid are the nerve. -/
noncomputable def componentsOfMonoid (M : MonCat.{u}) :
    deloopingComponents.obj (ofMonoid.obj M) ⟶ nerve (SingleObj M) where
  app Δ := ↾(π₀DiscreteEquiv ((nerve (SingleObj M)).obj Δ))
  naturality _ _ g := by
    ext c
    exact π₀DiscreteEquiv_mapπ₀ _ c

/-- The monoid of the 1-tuply monoidal 0-category of a monoid is the monoid. -/
noncomputable def toMonoidOfMonoidEquiv (M : MonCat.{u}) :
    toMonoid.obj (ofMonoid.obj M) ≃* M :=
  have : Subsingleton ((nerve (SingleObj M)) _⦋0⦌) := subsingleton_obj_ofMonoidObj M
  let v : (nerve (SingleObj M)) _⦋0⦌ := (nerveEquiv (C := SingleObj M)).symm (SingleObj.star M)
  letI := edgeMonoid (nerve (SingleObj M)) v
  MulEquiv.trans
    { toEquiv := π₀DiscreteEquiv ((nerve (SingleObj M)) _⦋1⦌)
      map_mul' := fun x y => app_edgeMul (deloopingComponents.obj (ofMonoid.obj M)) default v
        (componentsOfMonoid M) x y }
    (nerveEdgeMulEquiv M v)

/-- Taking a monoid to its 1-tuply monoidal 0-category and back is the identity. -/
noncomputable def toMonoidOfMonoidIso : ofMonoid.{u} ⋙ toMonoid ≅ 𝟭 MonCat.{u} :=
  NatIso.ofComponents (fun M => (toMonoidOfMonoidEquiv M).toMonCatIso) fun {M N} f => by
    refine MonCat.hom_ext (MonoidHom.ext fun x => ?_)
    exact congrArg ComposableArrows.hom (π₀DiscreteEquiv_mapπ₀
      ((nerveMap (SingleObj.mapHom _ _ f.hom)).app (op ⦋1⦌)) x)

/-- The functor from 1-tuply monoidal weak 0-categories to monoids. -/
noncomputable def hoToMonoid : HoKTuplyMonoidalNCat.{u} 1 0 ⥤ MonCat.{u} :=
  Localization.Construction.lift toMonoid isInvertedBy_toMonoid

noncomputable instance hoToMonoid.instLifting : Localization.Lifting
    (KTuplyMonoidalNCat.weakEquivalences.{u} 1 0).Q (KTuplyMonoidalNCat.weakEquivalences 1 0)
    toMonoid hoToMonoid :=
  Localization.liftingConstructionLift toMonoid isInvertedBy_toMonoid

/-- Every 1-tuply monoidal weak 0-category is that of its monoid. -/
noncomputable def hoOneUnitIso : (KTuplyMonoidalNCat.weakEquivalences.{u} 1 0).Q ≅
    toMonoid ⋙ ofMonoid ⋙ (KTuplyMonoidalNCat.weakEquivalences 1 0).Q :=
  NatIso.ofComponents
    (fun C => Localization.isoOfHom (KTuplyMonoidalNCat.weakEquivalences 1 0).Q
      (KTuplyMonoidalNCat.weakEquivalences 1 0) (toOfMonoid.app C) (weakEquivalences_toOfMonoid C))
    fun f => ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
      (congrArg _ (toOfMonoid.naturality f))).trans (CategoryTheory.Functor.map_comp _ _ _)

/-- **The category of 1-tuply monoidal weak 0-categories is the category of monoids.** -/
noncomputable def hoOneEquivMonoid : HoKTuplyMonoidalNCat.{u} 1 0 ≌ MonCat.{u} :=
  CategoryTheory.Equivalence.mk hoToMonoid
    (ofMonoid ⋙ (KTuplyMonoidalNCat.weakEquivalences 1 0).Q)
    (Localization.liftNatIso (KTuplyMonoidalNCat.weakEquivalences 1 0).Q
      (KTuplyMonoidalNCat.weakEquivalences 1 0) (KTuplyMonoidalNCat.weakEquivalences 1 0).Q
      (toMonoid ⋙ ofMonoid ⋙ (KTuplyMonoidalNCat.weakEquivalences 1 0).Q)
      (𝟭 _) (hoToMonoid ⋙ ofMonoid ⋙ (KTuplyMonoidalNCat.weakEquivalences 1 0).Q) hoOneUnitIso)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft ofMonoid
      (Localization.Lifting.iso (KTuplyMonoidalNCat.weakEquivalences 1 0).Q
        (KTuplyMonoidalNCat.weakEquivalences 1 0) toMonoid hoToMonoid) ≪≫ toMonoidOfMonoidIso)

/-! ### Sets as 0-tuply monoidal 0-categories -/

/-- The set of a 0-tuply monoidal 0-category: the components of its space of objects. -/
noncomputable abbrev toSet : KTuplyMonoidalNCat.{u} 0 0 ⥤ Type u where
  obj C := SSet.π₀ (C.monoidal.delooping.obj (op (zeroIndex (0 + 0))))
  map f := SSet.π₀Functor.map (f.hom.app (op (zeroIndex (0 + 0))))
  map_id _ := SSet.π₀Functor.map_id _
  map_comp f g := SSet.π₀Functor.map_comp (f.hom.app _) (g.hom.app _)

/-- A set as a 0-tuply monoidal 0-category: nothing is chosen in it. -/
noncomputable def ofSetObj (T : Type u) : KTuplyMonoidalNCat.{u} 0 0 :=
  .mk (NUpleSimplicialSpace.const 0 (discrete.obj T)) (isNCategory_const_zero_discrete T)
    (Classical.choice ((nonempty_kTuplyMonoidalStructure_zero_iff _).2
      (isNCategory_const_zero_discrete T).1))

/-- The only multi-index of length zero, seen from any other. -/
def fromZeroHom (L : (Fin (0 + 0) → SimplexCategory)ᵒᵖ) :
    L ⟶ op (zeroIndex (0 + 0)) :=
  Quiver.Hom.op fun i => i.elim0

/-- The space of objects of a 0-tuply monoidal 0-category is the carrier. -/
noncomputable def objSpaceIso (C : KTuplyMonoidalNCat.{u} 0 0) :
    C.monoidal.delooping.obj (op (zeroIndex (0 + 0))) ≅ C.carrier.obj (op (zeroIndex 0)) :=
  eqToIso (congrArg (fun L => C.monoidal.delooping.obj (op L))
    (funext fun i => i.elim0)) ≪≫ C.monoidal.shiftIso.app (op (zeroIndex 0))

/-- The set of the 0-tuply monoidal 0-category of a set is the set. -/
noncomputable def toSetOfSetEquiv (T : Type u) : toSet.obj (ofSetObj T) ≃ T :=
  (SSet.π₀Functor.mapIso (objSpaceIso (ofSetObj T))).toEquiv.trans (π₀DiscreteEquiv T)

/-- A map on the spaces of objects is natural between diagrams on multi-indices of length
zero. -/
theorem comp_eq_of_zero_length (F G : NUpleSimplicialSpace.{u} (0 + 0))
    {L L' : (Fin (0 + 0) → SimplexCategory)ᵒᵖ} (φ : L ⟶ L') {Z : SSet.{u}}
    {a : F.obj (op (zeroIndex (0 + 0))) ⟶ Z} (b : Z ⟶ G.obj (op (zeroIndex (0 + 0)))) :
    F.map φ ≫ F.map (fromZeroHom L') ≫ a ≫ b ≫ G.map (Quiver.Hom.op fun i => i.elim0) =
      (F.map (fromZeroHom L) ≫ a ≫ b ≫ G.map (Quiver.Hom.op fun i => i.elim0)) ≫ G.map φ := by
  simp only [Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc]
  have e : ∀ {P Q : (Fin (0 + 0) → SimplexCategory)ᵒᵖ} (f g : P ⟶ Q), f = g := fun f g =>
    Quiver.Hom.unop_inj (funext fun i => i.elim0)
  rw [e (φ ≫ fromZeroHom L') (fromZeroHom L)]
  exact congrArg (_ ≫ a ≫ b ≫ ·) (congrArg G.map (e _ _))

/-- The map of 0-tuply monoidal 0-categories given by a map to the set of one. -/
noncomputable def mapToOfSet (C : KTuplyMonoidalNCat.{u} 0 0) {T : Type u}
    (g : toSet.obj C → T) : C ⟶ ofSetObj T :=
  InducedCategory.homMk
    { app := fun L => C.monoidal.delooping.map (fromZeroHom L) ≫ discreteHomEquiv.symm g ≫
        (objSpaceIso (ofSetObj T)).inv ≫
          (ofSetObj T).monoidal.delooping.map (Quiver.Hom.op fun i => i.elim0)
      naturality := fun _ _ φ =>
        comp_eq_of_zero_length C.monoidal.delooping (ofSetObj T).monoidal.delooping φ _ }

/-- Two maps out of a 0-tuply monoidal 0-category are equal when they agree on the space of
objects. -/
theorem hom_ext_of_app_zeroIndex {C D : KTuplyMonoidalNCat.{u} 0 0} {f g : C ⟶ D}
    (h : f.hom.app (op (zeroIndex (0 + 0))) = g.hom.app (op (zeroIndex (0 + 0)))) : f = g := by
  refine InducedCategory.hom_ext ?_
  ext L : 2
  obtain rfl : L = op (zeroIndex (0 + 0)) := Opposite.unop_injective (funext fun i => i.elim0)
  exact h

/-- On the space of objects the map given by a map to a set is that map on components. -/
theorem mapToOfSet_app (C : KTuplyMonoidalNCat.{u} 0 0) {T : Type u} (g : toSet.obj C → T) :
    (mapToOfSet C g).hom.app (op (zeroIndex (0 + 0))) =
      discreteHomEquiv.symm g ≫ (objSpaceIso (ofSetObj T)).inv := by
  have h₁ : fromZeroHom (op (zeroIndex (0 + 0))) = 𝟙 _ :=
    Quiver.Hom.unop_inj (funext fun i => i.elim0)
  have h₂ : (Quiver.Hom.op fun i => i.elim0 :
      op (zeroIndex (0 + 0)) ⟶ op (zeroIndex (0 + 0))) = 𝟙 _ :=
    Quiver.Hom.unop_inj (funext fun i => i.elim0)
  show C.monoidal.delooping.map _ ≫ _ ≫ _ ≫ (ofSetObj T).monoidal.delooping.map _ = _
  rw [h₁, h₂, C.monoidal.delooping.map_id, (ofSetObj T).monoidal.delooping.map_id,
    Category.id_comp]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- The map on sets of the map given by a map to a set is that map. -/
theorem toSetOfSetEquiv_map_mapToOfSet (C : KTuplyMonoidalNCat.{u} 0 0) {T : Type u}
    (g : toSet.obj C → T) (c : toSet.obj C) :
    toSetOfSetEquiv T (toSet.map (mapToOfSet C g) c) = g c := by
  refine congrArg (π₀DiscreteEquiv T) ((SSet.mapπ₀_comp_apply _ _ c).symm.trans
    (congrArg (fun φ => SSet.mapπ₀ φ c) ((congrArg (· ≫ (objSpaceIso (ofSetObj T)).hom)
      (mapToOfSet_app C g)).trans ((Category.assoc _ _ _).trans ((congrArg
        (discreteHomEquiv.symm g ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))))) |>.trans ?_
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  exact congrFun (discreteHomEquiv.apply_symm_apply g) (SSet.π₀.mk x)

/-- The functor between discrete spaces of a map to a set is that map, read on the set. -/
theorem comp_mapToOfSet_app (C : KTuplyMonoidalNCat.{u} 0 0) {T T' : Type u} (g : toSet.obj C → T)
    (g' : toSet.obj (ofSetObj T) → T') :
    mapToOfSet C g ≫ mapToOfSet (ofSetObj T) g' =
      mapToOfSet C fun c => g' ((toSetOfSetEquiv T).symm (g c)) := by
  refine hom_ext_of_app_zeroIndex ?_
  refine ((congrArg ((mapToOfSet C g).hom.app _ ≫ ·) (mapToOfSet_app _ g')).trans
    (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ _) ?_).trans (mapToOfSet_app C _).symm)
  apply discreteHomEquiv.injective
  refine (discreteHomEquiv_comp _ _).trans (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  funext c
  refine (congrFun (Equiv.apply_symm_apply discreteHomEquiv g') _).trans (congrArg g' ?_)
  exact ((toSetOfSetEquiv T).eq_symm_apply).2 (toSetOfSetEquiv_map_mapToOfSet C g c)

/-- A map into a set composed with a map of 0-tuply monoidal 0-categories. -/
theorem comp_mapToOfSet {C D : KTuplyMonoidalNCat.{u} 0 0} (f : C ⟶ D) {T : Type u}
    (g : toSet.obj D → T) : f ≫ mapToOfSet D g = mapToOfSet C fun c => g (toSet.map f c) := by
  refine hom_ext_of_app_zeroIndex ?_
  refine ((congrArg (f.hom.app _ ≫ ·) (mapToOfSet_app _ g)).trans
    (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ _) ?_).trans (mapToOfSet_app C _).symm)
  apply discreteHomEquiv.injective
  refine (discreteHomEquiv_comp _ _).trans (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  funext c
  exact congrFun (Equiv.apply_symm_apply discreteHomEquiv g) _

/-- Sets as 0-tuply monoidal 0-categories, functorially. -/
noncomputable def ofSet : Type u ⥤ KTuplyMonoidalNCat.{u} 0 0 where
  obj := ofSetObj
  map {T T'} g := mapToOfSet (ofSetObj T) fun c => g (toSetOfSetEquiv T c)
  map_id T := hom_ext_of_app_zeroIndex ((mapToOfSet_app _ _).trans
    ((Iso.comp_inv_eq (objSpaceIso (ofSetObj T))).2 (discreteHomEquiv.injective
      ((Equiv.apply_symm_apply _ _).trans (funext fun c => by
        obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
        rfl)))))
  map_comp {T T' T''} g g' := by
    refine Eq.trans ?_ (comp_mapToOfSet_app _ _ _).symm
    refine congrArg (mapToOfSet (ofSetObj T)) (funext fun c => ?_)
    exact congrArg g' ((toSetOfSetEquiv T').apply_symm_apply _).symm

/-- The map from a 0-tuply monoidal 0-category to the one of its set. -/
noncomputable def toOfSet : 𝟭 (KTuplyMonoidalNCat.{u} 0 0) ⟶ toSet ⋙ ofSet where
  app C := mapToOfSet C id
  naturality C D f := by
    refine (comp_mapToOfSet f id).trans (Eq.trans ?_ (comp_mapToOfSet_app _ _ _).symm)
    refine congrArg (mapToOfSet C) (funext fun c => ?_)
    exact congrArg (toSet.map f) ((toSetOfSetEquiv _).apply_symm_apply c).symm

/-- This map is a weak equivalence, the space of objects being homotopically discrete. -/
theorem weakEquivalences_toOfSet (C : KTuplyMonoidalNCat.{u} 0 0) :
    KTuplyMonoidalNCat.weakEquivalences 0 0 (toOfSet.app C) := by
  intro L
  obtain rfl : L = op (zeroIndex (0 + 0)) := Opposite.unop_injective (funext fun i => i.elim0)
  show IsWeakEquivalence ((mapToOfSet C id).hom.app _)
  rw [mapToOfSet_app]
  exact (isWeakEquivalence_toComponentsSSet_app_of_iso (objSpaceIso C) C.1.2.2).comp
    (@isWeakEquivalence_of_isIso _ _ _ (objSpaceIso _).isIso_inv)

/-- Weak equivalences give bijections of sets. -/
theorem isInvertedBy_toSet :
    (KTuplyMonoidalNCat.weakEquivalences.{u} 0 0).IsInvertedBy toSet :=
  fun _ _ _ hf => (isIso_iff_bijective _).2 (hf _).bijective_mapπ₀

/-- Taking a set to its 0-tuply monoidal 0-category and back is the identity. -/
noncomputable def toSetOfSetIso : ofSet.{u} ⋙ toSet ≅ 𝟭 (Type u) :=
  NatIso.ofComponents (fun T => (toSetOfSetEquiv T).toIso) fun {T T'} g => by
    ext c
    exact toSetOfSetEquiv_map_mapToOfSet (ofSetObj T) (fun c => g (toSetOfSetEquiv T c)) c

/-- The functor from 0-tuply monoidal weak 0-categories to sets. -/
noncomputable def hoToSet : HoKTuplyMonoidalNCat.{u} 0 0 ⥤ Type u :=
  Localization.Construction.lift toSet isInvertedBy_toSet

noncomputable instance hoToSet.instLifting : Localization.Lifting
    (KTuplyMonoidalNCat.weakEquivalences.{u} 0 0).Q (KTuplyMonoidalNCat.weakEquivalences 0 0)
    toSet hoToSet :=
  Localization.liftingConstructionLift toSet isInvertedBy_toSet

/-- Every 0-tuply monoidal weak 0-category is that of its set. -/
noncomputable def hoZeroUnitIso : (KTuplyMonoidalNCat.weakEquivalences.{u} 0 0).Q ≅
    toSet ⋙ ofSet ⋙ (KTuplyMonoidalNCat.weakEquivalences 0 0).Q :=
  NatIso.ofComponents
    (fun C => Localization.isoOfHom (KTuplyMonoidalNCat.weakEquivalences 0 0).Q
      (KTuplyMonoidalNCat.weakEquivalences 0 0) (toOfSet.app C) (weakEquivalences_toOfSet C))
    fun f => ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
      (congrArg _ (toOfSet.naturality f))).trans (CategoryTheory.Functor.map_comp _ _ _)

/-- **The category of 0-tuply monoidal weak 0-categories is the category of sets.** -/
noncomputable def hoZeroEquivSet : HoKTuplyMonoidalNCat.{u} 0 0 ≌ Type u :=
  CategoryTheory.Equivalence.mk hoToSet
    (ofSet ⋙ (KTuplyMonoidalNCat.weakEquivalences 0 0).Q)
    (Localization.liftNatIso (KTuplyMonoidalNCat.weakEquivalences 0 0).Q
      (KTuplyMonoidalNCat.weakEquivalences 0 0) (KTuplyMonoidalNCat.weakEquivalences 0 0).Q
      (toSet ⋙ ofSet ⋙ (KTuplyMonoidalNCat.weakEquivalences 0 0).Q)
      (𝟭 _) (hoToSet ⋙ ofSet ⋙ (KTuplyMonoidalNCat.weakEquivalences 0 0).Q) hoZeroUnitIso)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft ofSet
      (Localization.Lifting.iso (KTuplyMonoidalNCat.weakEquivalences 0 0).Q
        (KTuplyMonoidalNCat.weakEquivalences 0 0) toSet hoToSet) ≪≫ toSetOfSetIso)

/-! ### The forgetful functor and its left adjoint -/

/-- The one place of a multi-index of length one, forgotten, is the edge. -/
theorem forgetIndexFunctor_obj_zeroIndex :
    (KTuplyMonoidalNCat.forgetIndexFunctor 0 0).obj (zeroIndex (0 + 0)) = singleIndex.obj ⦋1⦌ :=
  funext fun i => by
    obtain rfl : i = 0 := eq_zero_of_fin_one_add_zero i
    rfl

/-- The set under a 1-tuply monoidal 0-category is that under its monoid. -/
noncomputable def forgetToSetIso :
    KTuplyMonoidalNCat.forget.{u} 0 0 ⋙ toSet ≅ toMonoid ⋙ forget MonCat.{u} :=
  NatIso.ofComponents
    (fun C => SSet.π₀Functor.mapIso
      (C.monoidal.delooping.mapIso (eqToIso (congrArg op forgetIndexFunctor_obj_zeroIndex))))
    fun {C D} f => by
      refine ((SSet.π₀Functor.map_comp _ _).symm.trans ?_).trans (SSet.π₀Functor.map_comp _ _)
      exact congrArg _ (f.hom.naturality _).symm

/-- **Forgetting one monoidal product of a monoid is forgetting its product.** -/
noncomputable def hoForgetIso : HoKTuplyMonoidalNCat.forget.{u} 0 0 ⋙ hoToSet ≅
    hoToMonoid ⋙ forget MonCat.{u} :=
  have : Localization.Lifting (KTuplyMonoidalNCat.weakEquivalences.{u} 1 0).Q
      (KTuplyMonoidalNCat.weakEquivalences 1 0) (KTuplyMonoidalNCat.forget 0 0 ⋙ toSet)
      (HoKTuplyMonoidalNCat.forget 0 0 ⋙ hoToSet) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso (Localization.Construction.fac _
        (KTuplyMonoidalNCat.isInvertedBy_forget 0 0))) hoToSet ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (KTuplyMonoidalNCat.forget 0 0)
        (Localization.Lifting.iso (KTuplyMonoidalNCat.weakEquivalences 0 0).Q
          (KTuplyMonoidalNCat.weakEquivalences 0 0) toSet hoToSet)⟩
  Localization.liftNatIso (KTuplyMonoidalNCat.weakEquivalences 1 0).Q
    (KTuplyMonoidalNCat.weakEquivalences 1 0) (KTuplyMonoidalNCat.forget 0 0 ⋙ toSet)
    (toMonoid ⋙ forget MonCat.{u}) _ _ forgetToSetIso

/-- The free monoid, read in 1-tuply monoidal weak 0-categories. -/
noncomputable def freeMonoidFunctor :
    HoKTuplyMonoidalNCat.{u} 0 0 ⥤ HoKTuplyMonoidalNCat.{u} 1 0 :=
  hoToSet ⋙ MonCat.free ⋙ hoOneEquivMonoid.inverse

/-- **The source's example: the free monoid is a suspension functor from sets.** -/
theorem isSuspension_freeMonoidFunctor : IsSuspension freeMonoidFunctor.{u} := by
  refine ⟨((hoZeroEquivSet.toAdjunction.comp MonCat.adj).comp
    hoOneEquivMonoid.symm.toAdjunction).ofNatIsoLeft (Functor.associator _ _ _)
      |>.ofNatIsoRight ?_⟩
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight hoForgetIso.symm hoZeroEquivSet.inverse ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (HoKTuplyMonoidalNCat.forget 0 0) hoZeroEquivSet.unitIso.symm ≪≫
    Functor.rightUnitor _

/-- A suspension functor from sets to monoids exists. -/
theorem exists_isSuspension_zero_zero :
    ∃ S : HoKTuplyMonoidalNCat.{u} 0 0 ⥤ HoKTuplyMonoidalNCat.{u} 1 0, IsSuspension S :=
  ⟨_, isSuspension_freeMonoidFunctor⟩

/-! ### Properties and non-examples -/

/-- A suspension functor is unique up to isomorphism. -/
theorem IsSuspension.nonempty_iso {k n : ℕ}
    {S S' : HoKTuplyMonoidalNCat.{u} k n ⥤ HoKTuplyMonoidalNCat.{u} (k + 1) n}
    (h : IsSuspension S) (h' : IsSuspension S') : Nonempty (S ≅ S') :=
  h.elim fun a => h'.elim fun a' => ⟨a.leftAdjointUniq a'⟩

/-- A functor isomorphic to a suspension functor is one. -/
theorem IsSuspension.of_iso {k n : ℕ}
    {S S' : HoKTuplyMonoidalNCat.{u} k n ⥤ HoKTuplyMonoidalNCat.{u} (k + 1) n}
    (h : IsSuspension S) (e : S ≅ S') : IsSuspension S' :=
  h.elim fun a => ⟨a.ofNatIsoLeft e⟩

/-- Maps out of a suspension are the maps into what underlies their target. -/
theorem IsSuspension.nonempty_homEquiv {k n : ℕ}
    {S : HoKTuplyMonoidalNCat.{u} k n ⥤ HoKTuplyMonoidalNCat.{u} (k + 1) n}
    (h : IsSuspension S) (X : HoKTuplyMonoidalNCat.{u} k n)
    (Y : HoKTuplyMonoidalNCat.{u} (k + 1) n) :
    Nonempty ((S.obj X ⟶ Y) ≃ (X ⟶ (HoKTuplyMonoidalNCat.forget k n).obj Y)) :=
  h.elim fun a => ⟨a.homEquiv X Y⟩

/-- A suspension functor keeps colimits. -/
theorem IsSuspension.isLeftAdjoint {k n : ℕ}
    {S : HoKTuplyMonoidalNCat.{u} k n ⥤ HoKTuplyMonoidalNCat.{u} (k + 1) n}
    (h : IsSuspension S) : S.IsLeftAdjoint :=
  h.elim fun a => a.isLeftAdjoint

/-- Forgetting one monoidal product keeps the n-category. -/
theorem forget_obj_carrier {k n : ℕ} (C : KTuplyMonoidalNCat.{u} (k + 1) n) :
    ((KTuplyMonoidalNCat.forget k n).obj C).carrier = C.carrier :=
  rfl

/-- Every suspension functor sends a set to the free monoid on it. -/
theorem IsSuspension.nonempty_mulEquiv_freeMonoid
    {S : HoKTuplyMonoidalNCat.{u} 0 0 ⥤ HoKTuplyMonoidalNCat.{u} 1 0} (h : IsSuspension S)
    (T : Type u) :
    Nonempty ((hoOneEquivMonoid.functor.obj (S.obj (hoZeroEquivSet.inverse.obj T)) : MonCat.{u}) ≃*
      FreeMonoid T) := by
  obtain ⟨e⟩ := h.nonempty_iso isSuspension_freeMonoidFunctor
  exact ⟨(hoOneEquivMonoid.functor.mapIso (e.app (hoZeroEquivSet.inverse.obj T)) ≪≫
    hoOneEquivMonoid.counitIso.app _ ≪≫
      MonCat.free.mapIso (hoZeroEquivSet.counitIso.app T)).monCatIsoToMulEquiv⟩

/-- The suspension of a point is the monoid of natural numbers, so not trivial. -/
theorem IsSuspension.nontrivial_punit
    {S : HoKTuplyMonoidalNCat.{u} 0 0 ⥤ HoKTuplyMonoidalNCat.{u} 1 0} (h : IsSuspension S) :
    Nontrivial (hoOneEquivMonoid.functor.obj (S.obj (hoZeroEquivSet.inverse.obj PUnit)) :
      MonCat.{u}) := by
  obtain ⟨e⟩ := h.nonempty_mulEquiv_freeMonoid PUnit
  exact ⟨e.symm (FreeMonoid.of PUnit.unit), 1, fun he => by
    have := congrArg (fun x => FreeMonoid.length (e x)) he
    simp at this⟩

/-- **Non-example:** sending every set to the trivial monoid is no suspension. -/
theorem not_isSuspension_const_trivial :
    ¬ IsSuspension ((Functor.const (HoKTuplyMonoidalNCat.{u} 0 0)).obj
      (hoOneEquivMonoid.inverse.obj (MonCat.of PUnit.{u + 1}))) := by
  intro h
  obtain ⟨a, b, hab⟩ := h.nontrivial_punit
  let e := (hoOneEquivMonoid.counitIso.app (MonCat.of PUnit.{u + 1})).monCatIsoToMulEquiv
  exact hab (e.injective (@Subsingleton.elim PUnit.{u + 1} inferInstance _ _))

/-- The category of 0-tuply monoidal weak 0-categories has an empty object. -/
theorem isEmpty_toSet_hoZeroEquivSet_inverse_pempty :
    IsEmpty (hoZeroEquivSet.functor.obj (hoZeroEquivSet.inverse.obj PEmpty.{u + 1})) :=
  ⟨fun x => (show PEmpty.{u + 1} from (hoZeroEquivSet.counitIso.app PEmpty.{u + 1}).toEquiv x).elim⟩

/-- Nothing else is chosen in a k-tuply monoidal n-category: for `0 < k` it is an `E_k`-monoidal
n-category, its base object being a contractible choice, and conversely. -/
theorem nonempty_kTuplyMonoidalNCat_iff {k n : ℕ} (D : NUpleSimplicialSpace.{u} n) :
    (∃ C : KTuplyMonoidalNCat.{u} (k + 1) n, C.carrier = D) ↔
      ∃ C : KTuplyMonoidalNCategory.{u} (k + 1) n, C.carrier = D := by
  constructor
  · rintro ⟨C, rfl⟩
    exact (exists_kTuplyMonoidalNCategory_of_structure C.1.2 C.monoidal).imp fun _ h => h.1
  · rintro ⟨C, rfl⟩
    exact ⟨.mk C.carrier C.isNCategory C.monoidal, rfl⟩

/-- A map of a monoid to itself that is not the identity stays different from the identity
among 1-tuply monoidal weak 0-categories. -/
theorem map_ofMonoid_ne_id {M : MonCat.{u}} {f : M ⟶ M} (hf : f ≠ 𝟙 M) :
    (KTuplyMonoidalNCat.weakEquivalences 1 0).Q.map (ofMonoid.map f) ≠ 𝟙 _ := fun h =>
  hf (hoOneEquivMonoid.inverse.map_injective
    (h.trans (hoOneEquivMonoid.inverse.map_id M).symm))

/-- The permutations of three letters, as a monoid. -/
def permThree : MonCat :=
  MonCat.of (Equiv.Perm (Fin 3))

/-- Conjugation of the permutations of three letters by a transposition. -/
def conjugateSwap : permThree ⟶ permThree :=
  MonCat.ofHom (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom

/-- **Functors are not identified along conjugation:** conjugation by a transposition is not
the identity of the permutations of three letters as a 1-tuply monoidal weak 0-category. -/
theorem map_conjugateSwap_ne_id :
    (KTuplyMonoidalNCat.weakEquivalences 1 0).Q.map (ofMonoid.map conjugateSwap) ≠ 𝟙 _ :=
  map_ofMonoid_ne_id fun h => by
    have h' := congrArg (fun g : permThree ⟶ permThree => g.hom (Equiv.swap (1 : Fin 3) 2)) h
    have h'' : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap (0 : Fin 3) 1)⁻¹ =
        Equiv.swap (1 : Fin 3) 2 := h'
    exact absurd (congrArg (fun e : Equiv.Perm (Fin 3) => e 0) h'') (by decide)

/-- A map that is a weak homotopy equivalence in every level is invertible among weak
n-categories. -/
theorem isIso_map_of_forall_isWeakEquivalence {k n : ℕ} {C D : KTuplyMonoidalNCat.{u} k n}
    (f : C ⟶ D) (hf : ∀ L, IsWeakEquivalence (f.hom.app L)) :
    IsIso ((KTuplyMonoidalNCat.weakEquivalences k n).Q.map f) :=
  Localization.inverts (KTuplyMonoidalNCat.weakEquivalences k n).Q
    (KTuplyMonoidalNCat.weakEquivalences k n) f hf

/-- Some map among 1-tuply monoidal weak 0-categories is not the identity. -/
theorem exists_map_ne_id : ∃ (C : KTuplyMonoidalNCat.{0} 1 0) (f : C ⟶ C),
    (KTuplyMonoidalNCat.weakEquivalences 1 0).Q.map f ≠ 𝟙 _ :=
  ⟨_, _, map_conjugateSwap_ne_id⟩

end HigherCat
