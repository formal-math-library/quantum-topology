import Canon.HigherCat.HoCat.Sanity
import Canon.HigherCat.ZeroTruncated
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.SuspensionSegal
import Canon.Lemmas.HigherCat.ToComponents

/-!
# Tests for 0-truncated objects

The tests first treat homotopically discrete simplicial sets: the condition says that some map
to a discrete simplicial set is a weak homotopy equivalence, it is invariant under weak
homotopy equivalences, a simplicial set with one path component satisfies it exactly when it is
weakly contractible, discrete and empty simplicial sets and the nerve of a category with a
terminal object satisfy it, and the nerve of a non-trivial group does not.

Then the spaces of arrows into an object of any simplicial space: in a simplicial space with
discrete levels they are homotopically discrete. In the suspension of a simplicial set `Z`, the
simplicial space with two objects `0` and `1` whose arrows from `0` to `1` form `Z`, those into
the object `0` are homotopically discrete, and those into the object `1` are so exactly when
`Z` is homotopically discrete: they are for the nerve of a category with a terminal object and
they are not for the nerve of a non-trivial group.

Then 0-truncated objects, `IsZeroTruncated`. A simplicial set, regarded as a simplicial
space with discrete levels, has 0-truncated objects exactly when it is strict Segal, and then
all its objects are 0-truncated: so it is for the nerve of an ordinary category, whose category
of 0-truncated objects is the category itself, and no object of the inner horn is 0-truncated.
The suspension of a Kan complex `Z` is a Segal space; its object `0` is 0-truncated, and its
object `1` is 0-truncated exactly when `Z` is homotopically discrete. So the object `1` is
0-truncated in the suspension of the nerve of a codiscrete category, where the mapping space
from `0` to `1` is weakly contractible and not discrete, and it is not 0-truncated in the
suspension of the nerve of a non-trivial group, a Segal space whose category of 0-truncated
objects has the object `0` only. 0-truncation depends only on the weak homotopy types of the
mapping spaces. The morphisms of the category of 0-truncated objects are the path components
of the mapping spaces.
-/

namespace HigherCat.ZeroTruncatedSanity

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  NUpleSimplicialSpace

/-! ### Homotopically discrete simplicial sets -/

/-- A simplicial set is homotopically discrete exactly when some map from it to a discrete
simplicial set is a weak homotopy equivalence. -/
theorem isHomotopicallyDiscrete_iff_exists (K : SSet.{u}) :
    IsHomotopicallyDiscrete K ↔
      ∃ (S : Type u) (f : K ⟶ discrete.obj S), IsWeakEquivalence f :=
  isWeakEquivalence_toComponents_iff_exists K

/-- Homotopical discreteness passes along weak homotopy equivalences, in both directions. -/
theorem isHomotopicallyDiscrete_iff_of_isWeakEquivalence {K L : SSet.{u}} {f : K ⟶ L}
    (hf : IsWeakEquivalence f) : IsHomotopicallyDiscrete K ↔ IsHomotopicallyDiscrete L :=
  isWeakEquivalence_toComponents_iff_of_isWeakEquivalence hf

/-- Isomorphic simplicial sets are homotopically discrete together. -/
theorem isHomotopicallyDiscrete_iff_of_iso {K L : SSet.{u}} (e : K ≅ L) :
    IsHomotopicallyDiscrete K ↔ IsHomotopicallyDiscrete L :=
  isWeakEquivalence_toComponents_iff_of_iso e

/-- A discrete simplicial set is homotopically discrete, whatever the number of its points. -/
theorem isHomotopicallyDiscrete_discrete (S : Type u) :
    IsHomotopicallyDiscrete (discrete.obj S) :=
  isWeakEquivalence_toComponents_discrete S

/-- A simplicial set without vertices is homotopically discrete: it has no path component. -/
theorem isHomotopicallyDiscrete_of_isEmpty (K : SSet.{u}) [IsEmpty (K _⦋0⦌)] :
    IsHomotopicallyDiscrete K :=
  isWeakEquivalence_toComponents_of_isEmpty K

/-- A weakly contractible simplicial set is homotopically discrete. -/
theorem isHomotopicallyDiscrete_of_isWeakEquivalence_toUnit {K : SSet.{u}}
    (h : IsWeakEquivalence (toUnit K)) : IsHomotopicallyDiscrete K :=
  isWeakEquivalence_toComponents_of_toUnit h

/-- A simplicial set with exactly one path component is homotopically discrete exactly when it
is weakly contractible: its only path component, the whole of it, is weakly contractible. -/
theorem isHomotopicallyDiscrete_iff_isWeakEquivalence_toUnit {K : SSet.{u}}
    [Unique (SSet.π₀ K)] : IsHomotopicallyDiscrete K ↔ IsWeakEquivalence (toUnit K) :=
  isWeakEquivalence_toComponents_iff_toUnit

/-- The point is homotopically discrete. -/
theorem isHomotopicallyDiscrete_point : IsHomotopicallyDiscrete (Δ[0] : SSet.{u}) :=
  isWeakEquivalence_toComponents_point

/-- The nerve of a category with a terminal object is homotopically discrete, being weakly
contractible, although it is not a discrete simplicial set unless the category is trivial. -/
theorem isHomotopicallyDiscrete_nerve_of_isTerminal {C : Type u} [SmallCategory C] {X : C}
    (hX : IsTerminal X) : IsHomotopicallyDiscrete (nerve C) :=
  isWeakEquivalence_toComponents_of_toUnit (isWeakEquivalence_toUnit_nerve hX)

/-- The nerve of a non-trivial group is not homotopically discrete: it has one path component,
which is not weakly contractible. -/
theorem not_isHomotopicallyDiscrete_nerve_singleObj (G : Type u) [Group G] [Nontrivial G] :
    ¬ IsHomotopicallyDiscrete (nerve (SingleObj G)) :=
  not_isWeakEquivalence_toComponents_nerve_singleObj G

/-! ### Spaces of arrows into an object -/

/-- The spaces of arrows between the objects of a simplicial space with discrete levels are
homotopically discrete: they are discrete. Such are the simplicial spaces of ordinary
categories, the nerves with discrete levels. -/
theorem isHomotopicallyDiscrete_homSpace_discreteSpace (N : SSet.{u})
    (a x : (discreteSpace.obj N).Obj) :
    IsHomotopicallyDiscrete (((discreteSpace.obj N).homSpace a x).obj (op (zeroIndex 0))) :=
  (isHomotopicallyDiscrete_iff_of_iso (discreteFibreIso (discreteSpace.hasConstantPaths₂ _ _)
    (discreteSpace.endsMap N) (discreteSpace.endsPoint N a x))).2
      (isHomotopicallyDiscrete_discrete _)

/-- Along a map of simplicial spaces that induces a weak homotopy equivalence of the spaces of
arrows from `A` to `X`, this space is homotopically discrete exactly when the space of arrows
between the images is. -/
theorem isHomotopicallyDiscrete_homSpace_objMap_iff {D D' : NUpleSimplicialSpace.{u} 1}
    (f : D ⟶ D') (A X : D.Obj)
    (hf : IsWeakEquivalence ((homSpaceMap f A X).app (op (zeroIndex 0)))) :
    IsHomotopicallyDiscrete ((D'.homSpace (objMap f A) (objMap f X)).obj (op (zeroIndex 0))) ↔
      IsHomotopicallyDiscrete ((D.homSpace A X).obj (op (zeroIndex 0))) :=
  (isHomotopicallyDiscrete_iff_of_isWeakEquivalence hf).symm

/-- In the suspension of `Z`, the simplicial space with two objects `0` and `1` whose arrows
from `0` to `1` form `Z`, the spaces of arrows into the object `0` are homotopically discrete:
the space of arrows from `0` to itself is a point and there is no arrow from `1` to `0`. -/
theorem isHomotopicallyDiscrete_homSpace_suspensionPt_zero (Z : NUpleSimplicialSpace.{u} 0)
    (A : (suspension.obj Z).Obj) :
    IsHomotopicallyDiscrete
      (((suspension.obj Z).homSpace A (suspensionPt Z 0)).obj (op (zeroIndex 0))) := by
  obtain ⟨i, rfl⟩ := exists_eq_suspensionPt Z A
  fin_cases i
  · have := isIso_idHomMap_suspension Z 0
    exact (isHomotopicallyDiscrete_iff_of_iso
      ((asIso (idHomMap (suspension.obj Z) (suspensionPt Z 0))).app (op (zeroIndex 0)))).1
        isHomotopicallyDiscrete_point
  · exact @isHomotopicallyDiscrete_of_isEmpty _
      (isEmpty_homSpace_suspension_one_zero Z (op (zeroIndex 0)))

/-- In the suspension of `Z` the spaces of arrows into the object `1` are homotopically
discrete exactly when `Z`, the space of arrows from `0` to `1`, is homotopically discrete. -/
theorem isHomotopicallyDiscrete_homSpace_suspensionPt_one_iff (Z : NUpleSimplicialSpace.{u} 0) :
    (∀ A : (suspension.obj Z).Obj, IsHomotopicallyDiscrete
      (((suspension.obj Z).homSpace A (suspensionPt Z 1)).obj (op (zeroIndex 0)))) ↔
      IsHomotopicallyDiscrete (Z.obj (op (zeroIndex 0))) := by
  have := isIso_suspensionToHom Z
  have e := (asIso (suspensionToHom Z)).app (op (zeroIndex 0))
  refine ⟨fun h => (isHomotopicallyDiscrete_iff_of_iso e).2 (h (suspensionPt Z 0)), fun h A => ?_⟩
  obtain ⟨i, rfl⟩ := exists_eq_suspensionPt Z A
  fin_cases i
  · exact (isHomotopicallyDiscrete_iff_of_iso e).1 h
  · have := isIso_idHomMap_suspension Z 1
    exact (isHomotopicallyDiscrete_iff_of_iso
      ((asIso (idHomMap (suspension.obj Z) (suspensionPt Z 1))).app (op (zeroIndex 0)))).1
        isHomotopicallyDiscrete_point

/-- A space of arrows that is not homotopically discrete: in the suspension of the nerve of a
non-trivial group `G`, the space of arrows from the object `0` to the object `1` is the nerve
of `G`, which is connected and not weakly contractible. -/
theorem not_isHomotopicallyDiscrete_homSpace_suspension_nerve_singleObj (G : Type u) [Group G]
    [Nontrivial G] :
    ¬ IsHomotopicallyDiscrete (((suspension.obj (const 0 (nerve (SingleObj G)))).homSpace
      (suspensionPt _ 0) (suspensionPt _ 1)).obj (op (zeroIndex 0))) := by
  have := isIso_suspensionToHom (const 0 (nerve (SingleObj G)))
  exact fun h => not_isHomotopicallyDiscrete_nerve_singleObj G
    ((isHomotopicallyDiscrete_iff_of_iso
      ((asIso (suspensionToHom (const 0 (nerve (SingleObj G))))).app (op (zeroIndex 0)))).2 h)

/-- Homotopically discrete spaces of arrows that are not discrete: in the suspension of the
nerve of a category with a terminal object, the spaces of arrows into the object `1` are
homotopically discrete, the space of arrows from `0` to `1` being weakly contractible. -/
theorem isHomotopicallyDiscrete_homSpace_suspension_nerve_of_isTerminal {C : Type u}
    [SmallCategory C] {X : C} (hX : IsTerminal X) (A : (suspension.obj (const 0 (nerve C))).Obj) :
    IsHomotopicallyDiscrete (((suspension.obj (const 0 (nerve C))).homSpace A
      (suspensionPt (const 0 (nerve C)) 1)).obj (op (zeroIndex 0))) :=
  (isHomotopicallyDiscrete_homSpace_suspensionPt_one_iff _).2
    (isHomotopicallyDiscrete_nerve_of_isTerminal hX) A

/-! ### 0-truncated objects -/

/-- A 0-truncated object lives in a Segal space: the simplicial space of the levels is a Segal
space, with Kan complexes as levels. -/
theorem isSegalSpace_zeroSlice_of_isZeroTruncated {D : NUpleSimplicialSpace.{u} 1}
    {X : D.Obj} (h : IsZeroTruncated D X) : IsSegalSpace D.zeroSlice :=
  h.1.1.isSegalSpace_curry_comp_evaluation (zeroIndex 0)

/-- In a simplicial space that is not a Segal space no object is 0-truncated. -/
theorem not_isZeroTruncated_of_not_isNFoldSegal {D : NUpleSimplicialSpace.{u} 1}
    (h : ¬ IsNFoldSegal D) (X : D.Obj) : ¬ IsZeroTruncated D X :=
  fun hX => h hX.1

/-- An object of a simplicial set `N`, regarded as a simplicial space with discrete levels, is
0-truncated exactly when `N` is strict Segal, as the nerve of a category is: then the simplicial
space is a Segal space, and its mapping spaces are discrete. -/
theorem isZeroTruncated_discreteSpace_iff (N : SSet.{u}) (x : (discreteSpace.obj N).Obj) :
    IsZeroTruncated (discreteSpace.obj N) x ↔ N.IsStrictSegal :=
  (and_iff_left fun a => isHomotopicallyDiscrete_homSpace_discreteSpace N a x).trans
    ((isNFoldSegal_ofSimplicial_iff (N ⋙ discrete)).trans
      (isSegalSpace_comp_discrete_iff_isStrictSegal N))

/-- Every object of an ordinary category, regarded as a simplicial space with discrete levels,
is 0-truncated. -/
theorem isZeroTruncated_discreteSpace_nerve (C : Type u) [Category.{v} C]
    (x : (discreteSpace.obj (nerve C)).Obj) :
    IsZeroTruncated (discreteSpace.obj (nerve C)) x :=
  (isZeroTruncated_discreteSpace_iff _ x).2 inferInstance

/-- No object of the inner horn `Λ[2, 1]`, two composable arrows without a composite, regarded
as a simplicial space with discrete levels, is 0-truncated: it is not a Segal space, although
its spaces of arrows are discrete. -/
theorem not_isZeroTruncated_discreteSpace_horn
    (x : (discreteSpace.obj (Λ[2, 1] : SSet.{u})).Obj) :
    ¬ IsZeroTruncated (discreteSpace.obj (Λ[2, 1] : SSet.{u})) x :=
  fun h => not_isStrictSegal_horn_two_one ((isZeroTruncated_discreteSpace_iff _ x).1 h)

/-- 0-truncation depends only on the weak homotopy types of the mapping spaces: along a map of
Segal spaces that is surjective on objects and induces weak homotopy equivalences of the
mapping spaces into `X`, the object `X` is 0-truncated exactly when its image is. -/
theorem isZeroTruncated_objMap_iff {D D' : NUpleSimplicialSpace.{u} 1} (f : D ⟶ D')
    (X : D.Obj) (hD : IsNFoldSegal D) (hD' : IsNFoldSegal D')
    (hs : Function.Surjective (objMap f))
    (hf : ∀ A : D.Obj, IsWeakEquivalence ((homSpaceMap f A X).app (op (zeroIndex 0)))) :
    IsZeroTruncated D' (objMap f X) ↔ IsZeroTruncated D X :=
  and_congr (iff_of_true hD' hD)
    ⟨fun h A => (isHomotopicallyDiscrete_homSpace_objMap_iff f A X (hf A)).1 (h (objMap f A)),
      fun h A' => by
        obtain ⟨A, rfl⟩ := hs A'
        exact (isHomotopicallyDiscrete_homSpace_objMap_iff f A X (hf A)).2 (h A)⟩

/-- In the suspension of `Z` the object `0` is 0-truncated exactly when the suspension is a
Segal space: the mapping spaces into `0` are a point and the empty space. -/
theorem isZeroTruncated_suspensionPt_zero_iff (Z : NUpleSimplicialSpace.{u} 0) :
    IsZeroTruncated (suspension.obj Z) (suspensionPt Z 0) ↔
      IsNFoldSegal (suspension.obj Z) :=
  and_iff_left (isHomotopicallyDiscrete_homSpace_suspensionPt_zero Z)

/-- In the suspension of `Z` the object `1` is 0-truncated exactly when the suspension is a
Segal space and `Z`, the mapping space from `0` to `1`, is homotopically discrete. -/
theorem isZeroTruncated_suspensionPt_one_iff (Z : NUpleSimplicialSpace.{u} 0) :
    IsZeroTruncated (suspension.obj Z) (suspensionPt Z 1) ↔
      IsNFoldSegal (suspension.obj Z) ∧ IsHomotopicallyDiscrete (Z.obj (op (zeroIndex 0))) :=
  and_congr_right fun _ => isHomotopicallyDiscrete_homSpace_suspensionPt_one_iff Z

/-- In the suspension of a Kan complex `Z`, a Segal space, the object `0` is 0-truncated. -/
theorem isZeroTruncated_suspensionPt_zero (Z : NUpleSimplicialSpace.{u} 0)
    [SSet.KanComplex (Z.obj (op (zeroIndex 0)))] :
    IsZeroTruncated (suspension.obj Z) (suspensionPt Z 0) :=
  (isZeroTruncated_suspensionPt_zero_iff Z).2 (isNFoldSegal_suspension Z)

/-- In the suspension of a Kan complex `Z`, a Segal space, the object `1` is 0-truncated exactly
when `Z`, the mapping space from `0` to `1`, is homotopically discrete. -/
theorem isZeroTruncated_suspensionPt_one_iff_of_kanComplex (Z : NUpleSimplicialSpace.{u} 0)
    [SSet.KanComplex (Z.obj (op (zeroIndex 0)))] :
    IsZeroTruncated (suspension.obj Z) (suspensionPt Z 1) ↔
      IsHomotopicallyDiscrete (Z.obj (op (zeroIndex 0))) :=
  (isZeroTruncated_suspensionPt_one_iff Z).trans
    (and_iff_right (isNFoldSegal_suspension Z))

/-- A 0-truncated object whose mapping spaces are not all discrete: in the suspension of the
nerve of the codiscrete category on a nonempty type, a Segal space, the object `1` is
0-truncated, the mapping space from `0` to `1` being weakly contractible. -/
theorem isZeroTruncated_suspensionPt_one_nerve_codiscrete (T : Type u) [Nonempty T] :
    IsZeroTruncated (suspension.obj (const 0 (nerve (Codiscrete T))))
      (suspensionPt (const 0 (nerve (Codiscrete T))) 1) :=
  have : SSet.KanComplex ((const 0 (nerve (Codiscrete T))).obj (op (zeroIndex 0))) :=
    kanComplex_nerve_codiscrete T
  (isZeroTruncated_suspensionPt_one_iff_of_kanComplex _).2
    (isHomotopicallyDiscrete_of_isWeakEquivalence_toUnit
      (isWeakEquivalence_toUnit_nerve_codiscrete T))

/-- The suspension of the nerve of a group is a Segal space. -/
theorem isNFoldSegal_suspension_nerve_singleObj (G : Type u) [Group G] :
    IsNFoldSegal (suspension.obj (const 0 (nerve (SingleObj G)))) :=
  have : SSet.KanComplex ((const 0 (nerve (SingleObj G))).obj (op (zeroIndex 0))) :=
    kanComplex_nerve_singleObj G
  isNFoldSegal_suspension _

/-- An object of a Segal space that is not 0-truncated: in the suspension of the nerve of a
non-trivial group `G`, the object `1` is not 0-truncated, the mapping space from `0` to `1`
being the nerve of `G`, which is connected and not weakly contractible. -/
theorem not_isZeroTruncated_suspensionPt_one_nerve_singleObj (G : Type u) [Group G]
    [Nontrivial G] :
    ¬ IsZeroTruncated (suspension.obj (const 0 (nerve (SingleObj G))))
      (suspensionPt (const 0 (nerve (SingleObj G))) 1) :=
  fun h => not_isHomotopicallyDiscrete_homSpace_suspension_nerve_singleObj G
    (h.2 (suspensionPt _ 0))

/-! ### The category of 0-truncated objects -/

/-- The objects of the category of 0-truncated objects are the classes of the 0-truncated
objects: the class of `X` is an object of it exactly when `X` is 0-truncated. -/
theorem exists_zeroTruncation_obj_eq_mk_iff (D : NUpleSimplicialSpace.{u} 1) (X : D.Obj) :
    (∃ x : zeroTruncation D, x.obj = hoCat.mk X) ↔ IsZeroTruncated D X := by
  constructor
  · rintro ⟨⟨_, X', h, hX'⟩, hx⟩
    obtain rfl := hoCat.mk_bijective.1 (h.trans hx)
    exact hX'
  · exact fun h => ⟨⟨hoCat.mk X, X, rfl, h⟩, rfl⟩

/-- The category of 0-truncated objects is a full subcategory of the homotopy category: the
morphisms between two of its objects are the morphisms of the homotopy category between them,
and its objects are objects of the homotopy category, without repetition. -/
theorem zeroTruncation_hom_bijective_and_obj_injective (D : NUpleSimplicialSpace.{u} 1) :
    (∀ x y : zeroTruncation D, Function.Bijective
      ((ObjectProperty.ι _).map : (x ⟶ y) → (x.obj ⟶ y.obj))) ∧
      Function.Injective fun x : zeroTruncation D => x.obj :=
  ⟨fun _ _ => ⟨(ObjectProperty.ι _).map_injective, (ObjectProperty.ι _).map_surjective⟩,
    fun _ _ h => ObjectProperty.FullSubcategory.ext h⟩

/-- The category of 0-truncated objects of a simplicial space that is not a Segal space is
empty. -/
theorem isEmpty_zeroTruncation_of_not_isNFoldSegal {D : NUpleSimplicialSpace.{u} 1}
    (h : ¬ IsNFoldSegal D) : IsEmpty (zeroTruncation D) :=
  ⟨fun ⟨_, _, _, hX⟩ => h hX.1⟩

/-- The category of 0-truncated objects of an ordinary category `C`, regarded as a simplicial
space with discrete levels, is `C` itself: every object is 0-truncated and the homotopy
category is `C`. -/
theorem nonempty_zeroTruncation_nerve_equivalence (C : Type u) [Category.{v} C] :
    Nonempty (zeroTruncation (discreteSpace.obj (nerve C)) ≌ C) := by
  have hP : ∀ x : hoCat (discreteSpace.obj (nerve C)), ∃ X : (discreteSpace.obj (nerve C)).Obj,
      hoCat.mk X = x ∧ IsZeroTruncated (discreteSpace.obj (nerve C)) X := fun x => by
    obtain ⟨X, rfl⟩ := hoCat.mk_bijective.2 x
    exact ⟨X, rfl, isZeroTruncated_discreteSpace_nerve C X⟩
  have : (ObjectProperty.ι _ : zeroTruncation (discreteSpace.obj (nerve C)) ⥤ _).EssSurj :=
    ⟨fun x => ⟨⟨x, hP x⟩, ⟨Iso.refl _⟩⟩⟩
  have : (ObjectProperty.ι _ : zeroTruncation (discreteSpace.obj (nerve C)) ⥤ _).IsEquivalence :=
    {}
  have := (hoCat.ofNerve_isEquivalence C).1
  exact ⟨(ObjectProperty.ι _ ⋙ hoCat.ofNerve C).asEquivalence⟩

/-- The morphisms of the category of 0-truncated objects are the path components of the mapping
spaces, which are homotopically discrete: between 0-truncated objects `X` and `Y` the mapping
space is homotopically discrete, every morphism from the class of `X` to the class of `Y` is
the class of an arrow, and two arrows give the same morphism exactly when they lie in one path
component of the mapping space. -/
theorem zeroTruncation_hom_of_isZeroTruncated (D : NUpleSimplicialSpace.{u} 1)
    {X Y : D.Obj} (hX : IsZeroTruncated D X) (hY : IsZeroTruncated D Y) :
    IsHomotopicallyDiscrete ((D.homSpace X Y).obj (op (zeroIndex 0))) ∧
      (∀ f : (⟨hoCat.mk X, X, rfl, hX⟩ : zeroTruncation D) ⟶ ⟨hoCat.mk Y, Y, rfl, hY⟩,
        ∃ a : (D.homSpace X Y).Obj, (ObjectProperty.ι _).map f = hoCat.homMk a) ∧
      ∀ a b : (D.homSpace X Y).Obj, hoCat.homMk a = hoCat.homMk b ↔
        (SSet.π₀.mk a : SSet.π₀ ((D.homSpace X Y).obj (op (zeroIndex 0)))) = SSet.π₀.mk b :=
  have h := isSegalSpace_zeroSlice_of_isZeroTruncated hX
  ⟨hY.2 X, fun _ => HoCatSanity.hoCat.exists_eq_homMk_of_isSegalSpace D h _,
    HoCatSanity.hoCat.homMk_eq_iff_of_isSegalSpace D h⟩

/-- The object `0` of a suspension gives an object of the category of 0-truncated objects
exactly when the suspension is a Segal space. -/
theorem exists_zeroTruncation_suspension_obj_eq_iff (Z : NUpleSimplicialSpace.{u} 0) :
    (∃ x : zeroTruncation (suspension.obj Z), x.obj = hoCat.mk (suspensionPt Z 0)) ↔
      IsNFoldSegal (suspension.obj Z) :=
  (exists_zeroTruncation_obj_eq_mk_iff _ _).trans (isZeroTruncated_suspensionPt_zero_iff Z)

/-- The object `0` of the suspension of a Kan complex gives an object of the category of
0-truncated objects. -/
theorem exists_zeroTruncation_suspension_obj_eq (Z : NUpleSimplicialSpace.{u} 0)
    [SSet.KanComplex (Z.obj (op (zeroIndex 0)))] :
    ∃ x : zeroTruncation (suspension.obj Z), x.obj = hoCat.mk (suspensionPt Z 0) :=
  (exists_zeroTruncation_suspension_obj_eq_iff Z).2 (isNFoldSegal_suspension Z)

/-- The category of 0-truncated objects of the suspension of the nerve of a non-trivial group
has the object `0` only: the object `1` of the homotopy category is left out. -/
theorem zeroTruncation_suspension_nerve_singleObj_obj (G : Type u) [Group G] [Nontrivial G]
    (x : zeroTruncation (suspension.obj (const 0 (nerve (SingleObj G))))) :
    x.obj = hoCat.mk (suspensionPt (const 0 (nerve (SingleObj G))) 0) := by
  obtain ⟨_, X, rfl, hX⟩ := x
  obtain ⟨i, rfl⟩ := exists_eq_suspensionPt _ X
  fin_cases i
  · rfl
  · exact absurd hX (not_isZeroTruncated_suspensionPt_one_nerve_singleObj G)

end HigherCat.ZeroTruncatedSanity
