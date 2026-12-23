import Canon.HigherCat.MonoidalLooping.Witnesses.Invariance
import Canon.HigherCat.MonoidalLooping.Witnesses.Unique
import Canon.Lemmas.HigherCat.BarComplete
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.ExtensionHom
import Canon.Lemmas.HigherCat.IdentityCompletion

/-!
# Tests for loopings and deloopings of monoidal higher categories

The delooping relation of `Canon.HigherCat.MonoidalLooping` and its two parts, the looping
relation and the condition on morphisms of low degree, are tested on monoids, on commutative
monoids, on a monoidal category and on categories with several objects.

* The deloopings of an `E_k`-monoidal `(∞, n)`-category are the completions of its bar
  construction, up to equivalence. So they are determined up to equivalence.
* The relation depends on the higher category and on the monoidal category only up to equivalence.
  A group has as its delooping the groupoid with one object whose arrows are its elements, in each
  of two models: the classification diagram and the constant simplicial space on the nerve.
* Every `(∞, n + 1)`-category with an object to which all its objects are equivalent is the
  delooping of a monoidal `(∞, n)`-category, and this one is determined up to equivalence.
* Without any delooping the relation is a Dwyer–Kan equivalence of pointed `(∞, n)`-categories:
  the ordered set `Fin 2` with its least element is related to itself and not to `Fin 2` with
  its greatest element.
* For monoids the relations are computed: the monoid `M` is the looping of the nerve of the
  monoid `N` exactly when `M` and `N` are isomorphic monoids, and the nerve of `N` is the
  delooping of `M` exactly when, moreover, it is complete. The addition and the multiplication
  modulo 2 have the same elements and are told apart.
* Every monoid has a delooping, the classification diagram of the monoid, which for a group is
  not its nerve.
* The looping of a category at an object is the monoid of its endomorphisms, but a category with
  two objects that are not isomorphic is no delooping.
* The degree matters: the nerve of a non-trivial monoid, extended by a constant direction, has
  one object, but below degree `2` it has more than the identity of that object, so it is not
  a 2-fold delooping.
* The double bar construction of the natural numbers is a 2-fold delooping of the natural
  numbers and not of the trivial monoid, and the ordered natural numbers, a monoidal category,
  are the looping of their ordered bar construction.
-/

namespace HigherCat

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite NUpleSimplicialSpace ComplementaryLemmas

variable {n k : ℕ}

/-! ### Morphisms of low degree -/

/-- Below degree `0` nothing is asked. -/
theorem hasOnlyIdentitiesBelow_zero (C : NUpleSimplicialSpace.{u} n) (x : C.Obj) :
    HasOnlyIdentitiesBelow 0 C x :=
  trivial

/-- Below degree `1` the condition is on objects: every object is equivalent to the
distinguished one. -/
theorem hasOnlyIdentitiesBelow_one_iff (C : NUpleSimplicialSpace.{u} (n + 1)) (x : C.Obj) :
    HasOnlyIdentitiesBelow 1 C x ↔ ∀ y : C.Obj, IsEquivalentObj C y x :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- Below degree `2` the condition is on objects and on 1-morphisms: every object is equivalent
to the distinguished one, and every arrow from it to itself is equivalent to its identity. -/
theorem hasOnlyIdentitiesBelow_two_iff (C : NUpleSimplicialSpace.{u} (n + 2)) (x : C.Obj) :
    HasOnlyIdentitiesBelow 2 C x ↔ (∀ y : C.Obj, IsEquivalentObj C y x) ∧
      ∀ a : (C.homSpace x x).Obj, IsEquivalentObj (C.homSpace x x) a (C.idHom x) :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, trivial⟩⟩

/-- The ordered set `Fin 2`, a category with two objects that are not isomorphic, has more than
one object up to equivalence, whichever object is distinguished. -/
theorem not_hasOnlyIdentitiesBelow_nerve_fin_two (x : (discreteSpace.obj (nerve (Fin 2))).Obj) :
    ¬ HasOnlyIdentitiesBelow (n := 0) 1 (discreteSpace.obj (nerve (Fin 2))) x := fun h => by
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective x
  have h0 := (isEquivalentObj_nerve_partialOrder_iff (0 : Fin 2) c).1 (h.1 (nerveEquiv.symm 0))
  have h1 := (isEquivalentObj_nerve_partialOrder_iff (1 : Fin 2) c).1 (h.1 (nerveEquiv.symm 1))
  exact absurd (h0.trans h1.symm) (by decide)

/-- A single space with two path components, extended by a constant direction, has no object to
which all its objects are equivalent. -/
theorem not_exists_forall_isEquivalentObj_extension (W : NUpleSimplicialSpace.{u} 0)
    {p q : W.Obj} (hpq : SSet.π₀.mk p ≠ SSet.π₀.mk q) :
    ¬ ∃ i : W.extension.Obj, ∀ a : W.extension.Obj, IsEquivalentObj W.extension a i := by
  rintro ⟨i, hi⟩
  let e : W.extension ≅ const 1 (W.obj (op (zeroIndex 0))) :=
    (extensionFunctor 0).mapIso (isoOfDimZero (X := W) (Y := const 0 (W.obj (op (zeroIndex 0))))
      (zeroIndex 0) (Iso.refl _))
  have hinv : ∀ r : W.Obj, objMap e.hom (objMap e.inv r) = r := fun r =>
    congrArg (fun t => (t.app (op (zeroIndex 1))).app (op ⦋0⦌) r) e.inv_hom_id
  have h := fun r : W.Obj =>
    IsEquivalentObj.π₀_mk_eq_of_const 1 _ (IsEquivalentObj.map e.hom (hi (objMap e.inv r)))
  have hp := h p
  have hq := h q
  rw [hinv] at hp hq
  exact hpq (hp.trans hq.symm)

/-- The nerve of a monoid `M`, extended by a constant direction, is an `(∞, 2)`-category with
one object, whose 1-morphisms are the elements of `M`, with identities only above them. Below
degree `1` it has only its object. -/
theorem hasOnlyIdentitiesBelow_one_extension_nerve_singleObj (M : Type u) [Monoid M] :
    HasOnlyIdentitiesBelow (n := 1) 1 (discreteSpace.obj (nerve (SingleObj M))).extension
      (nerveEquiv.symm (SingleObj.star M)) := by
  have sM : Subsingleton ((nerve (SingleObj M)) _⦋0⦌) :=
    (nerveEquiv (C := SingleObj M)).subsingleton
  refine ⟨fun y => ?_, trivial⟩
  rw [sM.elim y (nerveEquiv.symm (SingleObj.star M))]
  exact IsEquivalentObj.refl _ _

/-- The degree matters: below degree `2` the nerve of a non-trivial monoid `M`, extended by a
constant direction, has more than the identity of its object, namely the elements of `M`. -/
theorem not_hasOnlyIdentitiesBelow_two_extension_nerve_singleObj (M : Type u) [Monoid M]
    [Nontrivial M] :
    ¬ HasOnlyIdentitiesBelow (n := 0) 2 (discreteSpace.obj (nerve (SingleObj M))).extension
      (nerveEquiv.symm (SingleObj.star M)) := fun h => by
  obtain ⟨g, hg⟩ := exists_ne (1 : M)
  let x : (nerve (SingleObj M)) _⦋0⦌ := nerveEquiv.symm (SingleObj.star M)
  let p := (discreteSpace.homObjEquiv (nerve (SingleObj M)) x x).symm
    (nerve.edgeMk (C := SingleObj M) (x := SingleObj.star M) (y := SingleObj.star M) (1 : M))
  let q := (discreteSpace.homObjEquiv (nerve (SingleObj M)) x x).symm
    (nerve.edgeMk (C := SingleObj M) (x := SingleObj.star M) (y := SingleObj.star M) g)
  have hpq : SSet.π₀.mk p ≠ SSet.π₀.mk q := fun hh => by
    have h1 := (discreteSpace.π₀_mk_eq_iff (nerve (SingleObj M)) x x p q).1 hh
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    have h2 := congrArg nerve.homEquiv h1
    rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at h2
    exact hg h2.symm
  have key := not_exists_forall_isEquivalentObj_extension
    ((discreteSpace.obj (nerve (SingleObj M))).homSpace x x) hpq
  have key' : ∀ V : NUpleSimplicialSpace.{u} 1,
      V = ((discreteSpace.obj (nerve (SingleObj M))).homSpace x x).extension →
        ¬ ∃ i : V.Obj, ∀ a : V.Obj, IsEquivalentObj V a i := by
    rintro V rfl
    exact key
  exact key' _ (homSpace_extension (n := 0) (discreteSpace.obj (nerve (SingleObj M))) x x)
    ⟨_, h.2.1⟩

/-- The degree matters for deloopings: the nerve of a non-trivial monoid, extended by a constant
direction, is not a 2-fold delooping of anything, as its 1-morphisms are not all equivalent to
the identity of its object. -/
theorem not_isDeloopingOf_two_extension_nerve_singleObj (M : Type u) [Monoid M] [Nontrivial M]
    (D : EnMonoidalCategory.{u} 2 0) :
    ¬ IsDeloopingOf D (discreteSpace.obj (nerve (SingleObj M))).extension
      (nerveEquiv.symm (SingleObj.star M)) := fun h =>
  not_hasOnlyIdentitiesBelow_two_extension_nerve_singleObj M h.2.1

/-! ### The delooping is the completed bar construction -/

/-- The pair of `C` and `x` is the k-fold delooping of `D` exactly when `C` is a completion of some
`W` equivalent to the bar construction of `D`, and `x` is the image of an object, for `k = 0` of one
over the unit. -/
theorem isDeloopingOf_iff_exists_isCompletion (D : EnMonoidalCategory.{u} k n)
    (C : NUpleSimplicialSpace.{u} (n + k)) (x : C.Obj) :
    IsDeloopingOf D C x ↔ ∃ (W : NUpleSimplicialSpace.{u} (n + k)) (p : W ⟶ D.bar) (f : W ⟶ C)
      (w : W.Obj), (∀ K, SSet.KanComplex (W.obj K)) ∧ (∀ K, IsWeakEquivalence (p.app K)) ∧
        IsCompletion f ∧ objMap f w = x ∧ ∀ hk : k = 0, D.unit hk = objMap p w := by
  constructor
  · rintro ⟨hC, hx, W, p, f, w, h, kW, hp, hu, hf⟩
    have hW := isNFoldSegal_of_isWeakEquivalence_bar p kW hp
    exact ⟨W, p, f, w, kW, hp, ⟨hW, hC, isDwyerKanEquivalence_of_iteratedLoopingMap k f hW hC.1
      (isJConnected_of_isWeakEquivalence_bar p hp) h hx hf⟩, h, hu⟩
  · rintro ⟨W, p, f, w, kW, hp, hf, h, hu⟩
    exact ⟨hf.2.1, .map k hf.2.2 hf.2.1.1 h (hasOnlyIdentitiesBelow_of_isJConnected k hf.1
      (isJConnected_of_isWeakEquivalence_bar p hp) w), W, p, f, w, h, kW, hp, hu,
      hf.2.2.iteratedLoopingMap k h⟩

/-- A completion of the bar construction of a monoidal `(∞, n)`-category is its delooping, with the
image of any object as the distinguished object. -/
theorem IsCompletion.isDeloopingOf {D : EnMonoidalCategory.{u} (k + 1) n}
    {C : NUpleSimplicialSpace.{u} (n + (k + 1))} {f : D.bar ⟶ C} (hf : IsCompletion f)
    (d : D.bar.Obj) : IsDeloopingOf D C (objMap f d) :=
  (isDeloopingOf_iff_exists_isCompletion D C _).2 ⟨D.bar, 𝟙 _, f, d, (kanComplex_bar D),
    fun _ => isWeakEquivalence_id _, hf, rfl, fun h => absurd h k.succ_ne_zero⟩

/-- A map out of `X` that is an equivalence on the k-fold loopings makes the `E_k`-monoidal
`(∞, n)`-category with bar construction `X` the looping of its target. -/
theorem isLoopingOf_ofBar {X C : NUpleSimplicialSpace.{u} (n + k)}
    (hX : IsIteratedMonoid k X.swapIndices) {x₀ : X.Obj} {x : C.Obj} (f : X ⟶ C)
    (h : objMap f x₀ = x) (hf : IsDwyerKanEquivalence (iteratedLoopingMap k f h)) :
    IsLoopingOf (.ofBar X hX x₀) C x :=
  isLoopingOf_of_hom (D := .ofBar X hX x₀) f x₀ h (fun _ => rfl) hf

/-- **Every pointed connected category is a delooping.** An `(∞, n + 1)`-category with an object `x`
to which every object is equivalent is the delooping of a monoidal `(∞, n)`-category, the
endomorphisms of `x`. -/
theorem exists_isDeloopingOf_one {C : NUpleSimplicialSpace.{u} (n + 1)} (hC : IsInftyNCategory C)
    {x : C.Obj} (hx : ∀ y : C.Obj, IsEquivalentObj C y x) :
    ∃ D : EnMonoidalCategory.{u} 1 n, IsDeloopingOf D C x := by
  have kC : ∀ K, SSet.KanComplex (C.obj K) := hC.1.kanComplex_level
  have kB := kanComplex_basedPart_obj kC x
  have key : IsDwyerKanEquivalence (homSpaceMapOfEq (basedPartι C x)
      (objMap_basedPartι_basedPartPt C x) (objMap_basedPartι_basedPartPt C x)) :=
    isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (kanComplex_homSpace_obj kB _ _)
      (kanComplex_homSpace_obj kC _ _) fun K =>
        isWeakEquivalence_homSpaceMapOfEq_basedPartι C x K kC
  exact ⟨_, hC, ⟨hx, trivial⟩, isLoopingOf_ofBar (k := 1) (isIteratedMonoid_basedPart hC x)
    (basedPartι C x) (objMap_basedPartι_basedPartPt C x) key⟩

/-- **The looping is determined.** Two monoidal `(∞, n)`-categories that are loopings of the same
`(∞, n + 1)`-category at the same object have bar constructions that are joined by maps that are
weak homotopy equivalences at every level. -/
theorem IsLoopingOf.eqvGen_bar {D D' : EnMonoidalCategory.{u} 1 n}
    {C : NUpleSimplicialSpace.{u} (n + 1)} {x : C.Obj} (hC : IsInftyNCategory C)
    (h : IsLoopingOf D C x) (h' : IsLoopingOf D' C x) :
    Relation.EqvGen (fun X Y : NUpleSimplicialSpace.{u} (n + 1) =>
      ∃ f : X ⟶ Y, ∀ K, IsWeakEquivalence (f.app K)) D.bar D'.bar := by
  obtain ⟨W, p, q, hp, hq⟩ := h.exists_isWeakEquivalence_basedPart hC
  obtain ⟨W', p', q', hp', hq'⟩ := h'.exists_isWeakEquivalence_basedPart hC
  exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨p, hp⟩)) (.trans _ _ _ (.rel _ _ ⟨q, hq⟩)
    (.trans _ _ _ (.symm _ _ (.rel _ _ ⟨q', hq'⟩)) (.rel _ _ ⟨p', hp'⟩)))

/-- **The delooping is determined.** Two deloopings of the same `E_k`-monoidal `(∞, n)`-category are
joined by Dwyer–Kan equivalences. -/
theorem IsDeloopingOf.eqvGen {D : EnMonoidalCategory.{u} k n}
    {C C' : NUpleSimplicialSpace.{u} (n + k)} {x : C.Obj} {x' : C'.Obj} (h : IsDeloopingOf D C x)
    (h' : IsDeloopingOf D C' x') :
    Relation.EqvGen (fun X Y : NUpleSimplicialSpace.{u} (n + k) =>
      ∃ f : X ⟶ Y, IsDwyerKanEquivalence f) C C' := by
  obtain ⟨W, p, f, -, kW, hp, hf, -⟩ := (isDeloopingOf_iff_exists_isCompletion D C x).1 h
  obtain ⟨W', p', f', -, kW', hp', hf', -⟩ := (isDeloopingOf_iff_exists_isCompletion D C' x').1 h'
  have hp := isDwyerKanEquivalence_of_forall_isWeakEquivalence p kW (kanComplex_bar D) hp
  have hp' := isDwyerKanEquivalence_of_forall_isWeakEquivalence p' kW' (kanComplex_bar D) hp'
  exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨f, hf.2.2⟩)) (.trans _ _ _ (.rel _ _ ⟨p, hp⟩)
    (.trans _ _ _ (.symm _ _ (.rel _ _ ⟨p', hp'⟩)) (.rel _ _ ⟨f', hf'.2.2⟩)))

/-! ### Without any delooping -/

/-- Without any delooping, the relation says that `C` is an `(∞, n)`-category equivalent to `D`, by
maps from some `W` to both that are weak homotopy equivalences at every level, and that one object
of `W` lies over the base object `d` of `D` and over the object `x` of `C`. -/
theorem isDeloopingOf_zero_iff {D : NUpleSimplicialSpace.{u} n} (hD : IsInftyNCategory D)
    (d : D.Obj) (C : NUpleSimplicialSpace.{u} n) (x : C.Obj) :
    IsDeloopingOf (k := 0) (.ofBar D (isIteratedMonoid_zero_swapIndices hD) d) C x ↔
      IsInftyNCategory C ∧ ∃ (W : NUpleSimplicialSpace.{u} n) (p : W ⟶ D) (f : W ⟶ C) (w : W.Obj),
        (∀ K, SSet.KanComplex (W.obj K)) ∧ (∀ K, IsWeakEquivalence (p.app K)) ∧
          (∀ K, IsWeakEquivalence (f.app K)) ∧ objMap p w = d ∧ objMap f w = x := by
  constructor
  · rintro ⟨hC, -, W, p, f, w, h, kW, hp, hu, hf⟩
    have hW : IsInftyNCategory W :=
      (isCompleteNFoldSegal_iff_of_levelwise p kW (fun K => hD.2.1 K.unop) hp).2 hD
    exact ⟨hC, W, p, f, w, kW, hp, hf.isWeakEquivalence_app_of_isCompleteNFoldSegal hW hC,
      (hu rfl).symm, h⟩
  · rintro ⟨hC, W, p, f, w, kW, hp, hf, hu, h⟩
    exact ⟨hC, trivial, W, p, f, w, h, kW, hp, fun _ => hu.symm,
      isDwyerKanEquivalence_of_forall_isWeakEquivalence f kW (fun K => hC.2.1 K.unop) hf⟩

/-- Without any delooping the base object matters: the ordered set `Fin 2` with an element is
related to itself with the same element. -/
theorem isDeloopingOf_zero_nerve_fin_two (c : Fin 2) :
    IsDeloopingOf (.finTwo c) (discreteSpace.obj (nerve (Fin 2))) (nerveEquiv.symm c) :=
  (isDeloopingOf_zero_iff isInftyNCategory_nerve_fin_two _ _ _).2
    ⟨isInftyNCategory_nerve_fin_two, _, 𝟙 _, 𝟙 _, _, fun _ => discrete_kanComplex _,
      fun _ => isWeakEquivalence_id _, fun _ => isWeakEquivalence_id _, rfl, rfl⟩

/-- Without any delooping the base object matters: the ordered set `Fin 2` with its least
element is not related to `Fin 2` with its greatest element, as an equivalence of categories
carries the least element to an object that has a morphism to every object. -/
theorem not_isDeloopingOf_zero_nerve_fin_two :
    ¬ IsDeloopingOf (.finTwo 0) (discreteSpace.obj (nerve (Fin 2))) (nerveEquiv.symm 1) := by
  intro h
  obtain ⟨f, d, hx, hu, hf⟩ := (isLoopingOf_iff_exists_hom_of_discrete (k := 0)
    (T := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve (Fin 2))
    isInftyNCategory_nerve_fin_two.1 _).1 h.2.2
  change discreteSpace.obj (nerve (Fin 2)) ⟶ discreteSpace.obj (nerve (Fin 2)) at f
  have hf' : IsDwyerKanEquivalence f := hf
  have hd : (nerveEquiv.symm (0 : Fin 2) : (nerve (Fin 2)) _⦋0⦌) = d := hu rfl
  replace hx : objMap f (nerveEquiv.symm (0 : Fin 2)) = nerveEquiv.symm (1 : Fin 2) :=
    (congrArg (objMap f) hd).trans hx
  have key : ∀ a b : (nerve (Fin 2)) _⦋0⦌,
      Nonempty ((discreteSpace.obj (nerve (Fin 2))).homSpace a b).Obj ↔
        Nonempty ((discreteSpace.obj (nerve (Fin 2))).homSpace (objMap f a) (objMap f b)).Obj := by
    intro a b
    have hw : IsWeakEquivalence ((homSpaceMap f a b).app (op (zeroIndex 0))) := hf'.2 a b
    refine ⟨fun ⟨u⟩ => ⟨objMap (homSpaceMap f a b) u⟩, fun ⟨v⟩ => ?_⟩
    obtain ⟨c, -⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk v)
    obtain ⟨u, -⟩ := SSet.π₀.mk_surjective c
    exact ⟨u⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin 2, objMap f (nerveEquiv.symm (1 : Fin 2)) = nerveEquiv.symm c :=
    ⟨nerveEquiv (objMap f (nerveEquiv.symm (1 : Fin 2))), (Equiv.symm_apply_apply _ _).symm⟩
  have h1 := (key (nerveEquiv.symm 0) (nerveEquiv.symm 1)).1
    ⟨(discreteSpace.nerveHomEquiv (0 : Fin 2) 1).symm (homOfLE (by decide))⟩
  rw [hx, hc] at h1
  obtain ⟨u⟩ := h1
  obtain rfl : c = 1 := le_antisymm (Fin.le_last c) (leOfHom (discreteSpace.nerveHomEquiv 1 c u))
  have h2 := (key (nerveEquiv.symm 1) (nerveEquiv.symm 0)).2
    (by rw [hx, hc]; exact ⟨(discreteSpace.nerveHomEquiv (1 : Fin 2) 1).symm (𝟙 _)⟩)
  obtain ⟨w⟩ := h2
  exact absurd (leOfHom (discreteSpace.nerveHomEquiv 1 0 w)) (by decide)

/-! ### Monoids -/

/-- With one looping and no further direction, the condition on the loopings is that the map
of spaces of arrows from the base object to itself is a weak homotopy equivalence. -/
theorem isDwyerKanEquivalence_iteratedLoopingMap_one_iff {X Y : NUpleSimplicialSpace.{u} (0 + 1)}
    (f : X ⟶ Y) {x : X.Obj} {y : Y.Obj} (h : objMap f x = y) :
    IsDwyerKanEquivalence (iteratedLoopingMap 1 f h) ↔
      IsWeakEquivalence ((homSpaceMap f x x).app (op (zeroIndex 0))) := by
  subst h
  exact Iff.rfl

section Edges

variable {A B : SSet.{u}}

/-- The map on edges underlying a map between two simplicial sets regarded as 1-uple simplicial
spaces with discrete levels. -/
def discreteSpace.edgeMap (f : discreteSpace.obj A ⟶ discreteSpace.obj B) : A _⦋1⦌ → B _⦋1⦌ :=
  (f.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌)

/-- The map induced on spaces of arrows acts on underlying edges as the map on edges. -/
theorem discreteSpace.homEdge_homSpaceMap (f : discreteSpace.obj A ⟶ discreteSpace.obj B)
    (x y : A _⦋0⦌) (u : ((discreteSpace.obj A).homSpace x y).Obj) :
    discreteSpace.homEdge B _ _ (objMap (homSpaceMap f x y) u) =
      discreteSpace.edgeMap f (discreteSpace.homEdge A x y u) := by
  unfold discreteSpace.homEdge objMap
  dsimp only [homSpaceMap, hoPullbackFunctor.map]
  exact congrArg (fun ψ : hoPullback (discreteSpace.endsMap A) (discreteSpace.endsPoint A x y) ⟶
    discrete.obj (B _⦋1⦌) => ψ.app (op ⦋0⦌) u) (hoPullback.map_fst _ _ _ _ _)

/-- If a map between two simplicial sets with one vertex each, regarded as 1-uple simplicial
spaces with discrete levels, induces a weak homotopy equivalence on the spaces of arrows from
the vertex to itself, then it is bijective on edges. -/
theorem discreteSpace.bijective_edgeMap [Subsingleton (A _⦋0⦌)] [Subsingleton (B _⦋0⦌)]
    (f : discreteSpace.obj A ⟶ discreteSpace.obj B) (x : A _⦋0⦌)
    (hw : IsWeakEquivalence ((homSpaceMap f x x).app (op (zeroIndex 0)))) :
    Function.Bijective (discreteSpace.edgeMap f) := by
  have hb := hw.bijective_mapπ₀
  have hF : ∀ u : ((discreteSpace.obj A).homSpace x x).Obj,
      SSet.mapπ₀ ((homSpaceMap f x x).app (op (zeroIndex 0))) (SSet.π₀.mk u) =
        SSet.π₀.mk (objMap (homSpaceMap f x x) u) := fun _ => rfl
  have hu : ∀ s : A _⦋1⦌, ∃ u : ((discreteSpace.obj A).homSpace x x).Obj,
      discreteSpace.homEdge A x x u = s := fun s =>
    ⟨(discreteSpace.homObjEquiv A x x).symm
        (SSet.Edge.mk s (Subsingleton.elim _ _) (Subsingleton.elim _ _)),
      congrArg SSet.Edge.edge ((discreteSpace.homObjEquiv A x x).apply_symm_apply _)⟩
  have hv : ∀ s : B _⦋1⦌, ∃ v : ((discreteSpace.obj B).homSpace (objMap f x) (objMap f x)).Obj,
      discreteSpace.homEdge B _ _ v = s := fun s =>
    ⟨(discreteSpace.homObjEquiv B _ _).symm
        (SSet.Edge.mk s (Subsingleton.elim _ _) (Subsingleton.elim _ _)),
      congrArg SSet.Edge.edge ((discreteSpace.homObjEquiv B _ _).apply_symm_apply _)⟩
  constructor
  · intro s₁ s₂ h
    obtain ⟨u₁, rfl⟩ := hu s₁
    obtain ⟨u₂, rfl⟩ := hu s₂
    rw [← discreteSpace.homEdge_homSpaceMap, ← discreteSpace.homEdge_homSpaceMap] at h
    have h' : SSet.π₀.mk u₁ = SSet.π₀.mk u₂ := hb.1 <| by
      rw [hF, hF]
      exact (discreteSpace.π₀_mk_eq_iff B _ _ _ _).2 (SSet.Edge.ext h)
    exact congrArg SSet.Edge.edge ((discreteSpace.π₀_mk_eq_iff A x x u₁ u₂).1 h')
  · intro s
    obtain ⟨v, rfl⟩ := hv s
    obtain ⟨c, hc⟩ := hb.2 (SSet.π₀.mk v)
    obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective c
    rw [hF] at hc
    refine ⟨discreteSpace.homEdge A x x u, ?_⟩
    rw [← discreteSpace.homEdge_homSpaceMap]
    exact congrArg SSet.Edge.edge ((discreteSpace.π₀_mk_eq_iff B _ _ _ _).1 hc)

/-- The components of a map of 1-uple simplicial spaces at equal multi-indices agree. -/
theorem app_app_cast {X Y : NUpleSimplicialSpace.{u} 1} (f : X ⟶ Y)
    {I J : Fin 1 → SimplexCategory} (h : I = J) (e : (X.obj (op I)) _⦋0⦌) :
    (f.app (op J)).app (op ⦋0⦌) (cast (by rw [h]) e) =
      cast (by rw [h]) ((f.app (op I)).app (op ⦋0⦌) e) := by
  subst h
  rfl

/-- The map on edges is the component at the multi-index `(1)`. -/
theorem discreteSpace.edgeMap_apply (f : discreteSpace.obj A ⟶ discreteSpace.obj B)
    (e : A _⦋1⦌) :
    discreteSpace.edgeMap f e = (f.app (op fun _ => ⦋1⦌)).app (op ⦋0⦌) e := by
  have hI : (consFunctor 0).obj (⦋1⦌, zeroIndex 0) = fun _ : Fin 1 => ⦋1⦌ := by
    funext i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have key := app_app_cast f hI e
  exact (cast_eq _ _).symm.trans (key.symm.trans (congrArg _ (cast_eq _ e)))

end Edges

section Monoid

variable {M N : Type u} [Monoid M] [Monoid N]

/-- The looping remembers the monoidal product. The monoid `M`, a monoidal `(∞, 0)`-category,
is the looping of the nerve of the monoid `N` exactly when `M` and `N` are isomorphic monoids:
a map of the nerves is multiplicative on arrows, and it is bijective on arrows when it induces
a weak homotopy equivalence on the spaces of arrows. -/
theorem isLoopingOf_nerve_singleObj_iff (x : (discreteSpace.obj (nerve (SingleObj N))).Obj) :
    IsLoopingOf (n := 0) (k := 1) (.ofMonoid M) (discreteSpace.obj (nerve (SingleObj N))) x ↔
      Nonempty (M ≃* N) := by
  have sM : Subsingleton ((nerve (SingleObj M)) _⦋0⦌) :=
    (nerveEquiv (C := SingleObj M)).subsingleton
  have sN : Subsingleton ((nerve (SingleObj N)) _⦋0⦌) :=
    (nerveEquiv (C := SingleObj N)).subsingleton
  constructor
  · intro hx
    obtain ⟨f, x₀, h, -, hf⟩ := (isLoopingOf_iff_exists_hom_of_discrete (n := 0) (k := 1)
      (T := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve (SingleObj N))
      (EnMonoidalCategory.ofMonoid N).isNFoldSegal_bar _).1 hx
    change discreteSpace.obj (nerve (SingleObj M)) ⟶ discreteSpace.obj (nerve (SingleObj N)) at f
    have hw := (isDwyerKanEquivalence_iteratedLoopingMap_one_iff f h).1 hf
    have hb := discreteSpace.bijective_edgeMap f x₀ hw
    have he : discreteSpace.edgeMap f = nerveSimplexMap f 1 :=
      funext fun e => discreteSpace.edgeMap_apply f e
    rw [he] at hb
    have hb' : Function.Bijective (nerveElementMap f) :=
      (nerveSingleObjEdgeEquiv N).bijective.comp
        (hb.comp (nerveSingleObjEdgeEquiv M).symm.bijective)
    exact ⟨MulEquiv.ofBijective
      (MulHom.mk (nerveElementMap f) fun a b => nerveElementMap_mul f b a) hb'⟩
  · rintro ⟨e⟩
    refine isLoopingOf_ofBar (n := 0) (k := 1) _
      (discreteSpace.map (nerveMap (SingleObj.mapHom M N e.toMonoidHom))) (sN.elim _ _) ?_
    refine (isDwyerKanEquivalence_iteratedLoopingMap_one_iff _ _).2
      ((discreteSpace.isWeakEquivalence_homSpaceMap_nerveMap_iff _ _ _).2 ?_)
    exact e.bijective

/-- The addition modulo 2 is not the looping of the nerve of the multiplication modulo 2,
although both monoids have two elements. -/
theorem not_isLoopingOf_nerve_singleObj_zmod_two
    (x : (discreteSpace.obj (nerve (SingleObj (ZMod 2)))).Obj) :
    ¬ IsLoopingOf (n := 0) (k := 1) (.ofMonoid (Multiplicative (ZMod 2)))
      (discreteSpace.obj (nerve (SingleObj (ZMod 2)))) x := fun h =>
  isEmpty_mulEquiv_zmod_two.false ((isLoopingOf_nerve_singleObj_iff x).1 h).some

/-- The nerve of the monoid `N`, with its object, is the delooping of the monoid `M` exactly
when `M` and `N` are isomorphic monoids and the nerve is complete. -/
theorem isDeloopingOf_nerve_singleObj_iff (x : (discreteSpace.obj (nerve (SingleObj N))).Obj) :
    IsDeloopingOf (n := 0) (k := 1) (.ofMonoid M) (discreteSpace.obj (nerve (SingleObj N))) x ↔
      Nonempty (M ≃* N) ∧ IsInftyNCategory (discreteSpace.obj (nerve (SingleObj N))) := by
  have sN : Subsingleton ((nerve (SingleObj N)) _⦋0⦌) :=
    (nerveEquiv (C := SingleObj N)).subsingleton
  refine ⟨fun h => ⟨(isLoopingOf_nerve_singleObj_iff x).1 h.2.2, h.1⟩, fun h =>
    ⟨h.2, ⟨fun y => ?_, trivial⟩, (isLoopingOf_nerve_singleObj_iff x).2 h.1⟩⟩
  rw [sN.elim y x]
  exact IsEquivalentObj.refl _ _

/-- The nerve of the monoid of natural numbers under multiplication is the delooping of that
monoid: it is complete, as the only invertible natural number is the unit. -/
theorem isDeloopingOf_nerve_singleObj_nat
    (x : (discreteSpace.obj (nerve (SingleObj ℕ))).Obj) :
    IsDeloopingOf (n := 0) (k := 1) (.ofMonoid ℕ) (discreteSpace.obj (nerve (SingleObj ℕ))) x :=
  (isDeloopingOf_nerve_singleObj_iff x).2
    ⟨⟨MulEquiv.refl ℕ⟩, discreteSpace.isCompleteNFoldSegal_nerve_singleObj_nat⟩

/-- The walking endomorphism: the nerve of the free monoid on one generator, the natural
numbers under addition, is the delooping of that monoid. -/
theorem isDeloopingOf_nerve_singleObj_multiplicative_nat
    (x : (discreteSpace.obj (nerve (SingleObj (Multiplicative ℕ)))).Obj) :
    IsDeloopingOf (n := 0) (k := 1) (.ofMonoid (Multiplicative ℕ))
      (discreteSpace.obj (nerve (SingleObj (Multiplicative ℕ)))) x :=
  (isDeloopingOf_nerve_singleObj_iff x).2 ⟨⟨MulEquiv.refl _⟩,
    (discreteSpace.isCompleteNFoldSegal_nerve_iff (SingleObj (Multiplicative ℕ))).2
      fun a b f hf => by
        obtain rfl : a = b := Subsingleton.elim _ _
        have h : @HMul.hMul (Multiplicative ℕ) (Multiplicative ℕ) (Multiplicative ℕ) _ (inv f) f
            = 1 := IsIso.hom_inv_id f
        exact ⟨rfl, Multiplicative.toAdd.injective
          (Nat.add_eq_zero_iff.1 (congrArg Multiplicative.toAdd h)).2⟩⟩

/-- The natural numbers under addition and under multiplication are not isomorphic monoids:
only the second has an absorbing element. -/
theorem isEmpty_mulEquiv_multiplicative_nat : IsEmpty (Multiplicative ℕ ≃* ℕ) :=
  ⟨fun e => by
    have h : e.symm 0 * Multiplicative.ofAdd 1 = e.symm 0 := e.injective (by simp)
    have h' := congrArg Multiplicative.toAdd h
    simp at h'⟩

/-- A delooping remembers the monoid. The nerve of the natural numbers under multiplication is
complete and has one object, and it is the delooping of that monoid; but it is not the
delooping of the natural numbers under addition. -/
theorem not_isDeloopingOf_nerve_singleObj_nat_of_multiplicative
    (x : (discreteSpace.obj (nerve (SingleObj ℕ))).Obj) :
    ¬ IsDeloopingOf (n := 0) (k := 1) (.ofMonoid (Multiplicative ℕ))
      (discreteSpace.obj (nerve (SingleObj ℕ))) x := fun h =>
  isEmpty_mulEquiv_multiplicative_nat.false ((isDeloopingOf_nerve_singleObj_iff x).1 h).1.some

/-- The nerve of a non-trivial group is not the delooping of the group, although the group is
its looping: the nerve is not complete, and a delooping is an `(∞, 1)`-category. -/
theorem not_isDeloopingOf_nerve_singleObj_group (G : Type u) [Group G] [Nontrivial G]
    (x : (discreteSpace.obj (nerve (SingleObj G))).Obj) :
    ¬ IsDeloopingOf (n := 0) (k := 1) (.ofMonoid G)
      (discreteSpace.obj (nerve (SingleObj G))) x := fun h =>
  not_isCompleteSegalSpace_nerve_singleObj G
    ((isCompleteNFoldSegal_ofSimplicial_iff (X := nerve (SingleObj G) ⋙ discrete)).1 h.1)

/-- Every monoid has a delooping, whatever its invertible elements: the classification diagram
of the monoid, a completion of its nerve, with the image of the object of the nerve as the
distinguished object. For a group this is the delooping that the nerve itself fails to be. -/
theorem isDeloopingOf_isoNerve_singleObj (M : Type u) [Monoid M] :
    IsDeloopingOf (n := 0) (k := 1) (.ofMonoid M) (ofSimplicial.obj (isoNerve (SingleObj M)))
      (objMap (ofSimplicial.map (isoNerveIncl (SingleObj M)))
        (nerveEquiv.symm (SingleObj.star M))) :=
  IsCompletion.isDeloopingOf (n := 0) (k := 0) (D := .ofMonoid M)
    (isCompletion_isoNerveIncl (SingleObj M)) _

end Monoid

/-! ### Categories with several objects -/

/-- The looping of a category at an object `c` is the monoid of endomorphisms of `c`, with
composition as its product, whatever the other objects of the category are. -/
theorem isLoopingOf_nerve_end {C : Type} [Category.{v} C] (c : C) :
    IsLoopingOf (n := 0) (k := 1) (.ofMonoid (End c)) (discreteSpace.obj (nerve C))
      (nerveEquiv.symm c) := by
  refine isLoopingOf_ofBar (n := 0) (k := 1) _
    (discreteSpace.map (nerveMap (SingleObj.functor (MonoidHom.id (End c)))))
    (nerveMap_app_nerveEquiv_symm _ _) ?_
  refine (isDwyerKanEquivalence_iteratedLoopingMap_one_iff _ _).2
    ((discreteSpace.isWeakEquivalence_homSpaceMap_nerveMap_iff _ _ _).2 ?_)
  exact Function.bijective_id

/-- The ordered set `Fin 2`, a category with two objects that are not isomorphic, is not the
delooping of any monoidal `(∞, 0)`-category, whatever the distinguished object, although the
trivial monoid of endomorphisms of each object is its looping there. -/
theorem not_isDeloopingOf_nerve_fin_two (D : EnMonoidalCategory.{0} 1 0)
    (x : (discreteSpace.obj (nerve (Fin 2))).Obj) :
    ¬ IsDeloopingOf D (discreteSpace.obj (nerve (Fin 2))) x := fun h =>
  not_hasOnlyIdentitiesBelow_nerve_fin_two x h.2.1

/-! ### More products and more directions -/

/-- The double bar construction of the additive monoid of natural numbers is the 2-fold
delooping of that commutative monoid, an `E_2`-monoidal `(∞, 0)`-category. -/
theorem isDeloopingOf_bar_two_nat (x : (bar 2 ℕ).Obj) :
    IsDeloopingOf (n := 0) (k := 2) (.ofAddCommMonoid 2 ℕ) (bar 2 ℕ) x :=
  IsCompletion.isDeloopingOf (n := 0) (k := 1) (D := .ofAddCommMonoid 2 ℕ) (C := bar 2 ℕ) (f := 𝟙 _)
    ⟨bar_isNFoldSegal ℕ, bar_isCompleteNFoldSegal fun _ _ h => (Nat.add_eq_zero_iff.1 h).1,
      isDwyerKanEquivalence_id_hom _⟩ x

/-- Between two (0+k)-fold Segal spaces that are connected below degree `k`, a map induces an
equivalence of the k-fold loopings exactly when it is a weak homotopy equivalence on the spaces of
k-cells, the levels `(1, …, 1)`. -/
theorem isDwyerKanEquivalence_iteratedLoopingMap_iff {X C : NUpleSimplicialSpace.{u} (0 + k)}
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kC : ∀ K, SSet.KanComplex (C.obj K))
    (hX : ∀ j < k, IsJConnected j X) (hC : ∀ j < k, IsJConnected j C) (f : X ⟶ C) {x₀ : X.Obj}
    {x : C.Obj} (h : objMap f x₀ = x) : IsDwyerKanEquivalence (iteratedLoopingMap k f h) ↔
      IsWeakEquivalence (f.app (op (loopIndex k (zeroIndex 0)))) := by
  have sq := LoopGammaSanity.iteratedLoopingMap_toCell k f h (zeroIndex 0)
  have hX' := isWeakEquivalence_toCell k X x₀ kX
    (fun L i hi h0 h1 => (isJConnected_iff i X).1 (hX i hi) i rfl L h0 h1) (zeroIndex 0)
  have hC' := isWeakEquivalence_toCell k C x kC
    (fun L i hi h0 h1 => (isJConnected_iff i C).1 (hC i hi) i rfl L h0 h1) (zeroIndex 0)
  constructor
  · intro hf
    have hf' : IsWeakEquivalence ((iteratedLoopingMap k f h).app (op (zeroIndex 0))) := hf
    exact IsWeakEquivalence.of_comp_left hX' (sq ▸ hf'.comp hC')
  · intro hf
    have hf' : IsWeakEquivalence ((iteratedLoopingMap k f h).app (op (zeroIndex 0))) :=
      IsWeakEquivalence.of_comp_right hC' (sq.symm ▸ hX'.comp hf)
    exact hf'

/-- The 2-fold looping remembers the elements. The double bar construction of the natural
numbers is not the 2-fold delooping of the trivial commutative monoid: a map that induces an
equivalence of the 2-fold loopings is a weak homotopy equivalence on the 2-cells, and the
2-cells of a double bar construction are the elements of the monoid. -/
theorem not_isDeloopingOf_bar_two_nat_of_punit (x : (bar 2 ℕ).Obj) :
    ¬ IsDeloopingOf (n := 0) (k := 2) (.ofAddCommMonoid 2 PUnit.{1}) (bar 2 ℕ) x := by
  rintro ⟨-, -, W, p, f, w, h, kW, hp, -, hf⟩
  have hw := (isDwyerKanEquivalence_iteratedLoopingMap_iff (k := 2) kW
    (fun K => bar_kanComplex ℕ K.unop) (isJConnected_of_isWeakEquivalence_bar p hp)
    (EnMonoidalCategory.isJConnected_bar (.ofAddCommMonoid 2 ℕ)) f h).1 hf
  rw [loopIndex_zeroIndex] at hw
  have h1 : IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit ((bar 2 PUnit.{1}).obj (op fun _ => ⦋1⦌))) :=
    (isWeakEquivalence_toUnit_bar_cube_iff PUnit.{1}).2 inferInstance
  have h3 := (isWeakEquivalence_toUnit_bar_cube_iff ℕ).1 ((isWeakEquivalence_toUnit_iff hw).1
    ((isWeakEquivalence_toUnit_iff (hp (op fun _ => ⦋1⦌))).2 h1))
  exact absurd (h3.elim 0 1) (by decide)

/-- The ordered natural numbers with addition, a monoidal category, are the looping of their
ordered bar construction, an `(∞, 2)`-category with one object. -/
theorem isLoopingOf_orderedBar_nat (x : (orderedBar 1 ℕ).Obj) :
    IsLoopingOf (n := 1) (k := 1) (.ofOrdered 1 ℕ) (orderedBar 1 ℕ) x := by
  have h : objMap (𝟙 (orderedBar 1 ℕ)) x = x := rfl
  exact isLoopingOf_of_hom (n := 1) (k := 1) (D := .ofOrdered 1 ℕ) (𝟙 _) x h
    (fun h => absurd h one_ne_zero)
    ((iteratedLoopingMap_id (n := 1) 1 (orderedBar 1 ℕ) x h).symm ▸ isDwyerKanEquivalence_id_hom _)

end HigherCat

namespace ComplementaryLemmas

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

universe u

variable {n k : ℕ}

/-! ### The model does not matter -/

/-- **The delooping relation depends on the higher category only up to equivalence.** Let `g` be a
Dwyer–Kan equivalence between the `(∞, n + k)`-categories `C` and `C'`. Then `C` is the delooping of
`D` exactly when `C'` is, with the image of the distinguished object as its distinguished object. -/
theorem isDeloopingOf_iff_of_isDwyerKanEquivalence {D : EnMonoidalCategory.{u} k n}
    {C C' : NUpleSimplicialSpace.{u} (n + k)} (hC : IsInftyNCategory C) (hC' : IsInftyNCategory C')
    {g : C ⟶ C'} (hg : IsDwyerKanEquivalence g) (x : C.Obj) :
    IsDeloopingOf D C x ↔ IsDeloopingOf D C' (objMap g x) := by
  have key := isLoopingOf_iff_of_isWeakEquivalence (D := D) hC.1 hC'.1 (fun K => hC.2.1 K.unop)
    (fun K => hC'.2.1 K.unop) (hg.isWeakEquivalence_app_of_isCompleteNFoldSegal hC hC')
    (rfl : SSet.π₀.mk (objMap g x) = _)
  exact ⟨fun h => ⟨hC', h.2.1.map k hg hC'.1 rfl, key.1 h.2.2⟩,
    fun h => ⟨hC, hasOnlyIdentitiesBelow_of_map k hg hC.1 hC'.1 rfl h.2.1, key.2 h.2.2⟩⟩

/-- **The delooping relation depends on the monoidal category only up to equivalence.** Let `φ` be a
levelwise weak homotopy equivalence from the bar construction of `D` to that of `D'`, for `k = 0`
one that carries the unit to the unit. Then `D` and `D'` have the same deloopings. -/
theorem isDeloopingOf_iff_of_bar {D D' : EnMonoidalCategory.{u} k n} (φ : D.bar ⟶ D'.bar)
    (hφ : ∀ K, IsWeakEquivalence (φ.app K))
    (hu : ∀ hk : k = 0, objMap φ (D.unit hk) = D'.unit hk) (C : NUpleSimplicialSpace.{u} (n + k))
    (x : C.Obj) : IsDeloopingOf D C x ↔ IsDeloopingOf D' C x :=
  and_congr_right fun hC => and_congr_right fun _ =>
    isLoopingOf_iff_of_bar hC.1 (fun K => hC.2.1 K.unop) φ hφ hu

/-- The groupoid with one object whose arrows are the elements of the group `G` is the delooping of
`G`, also when it is given by the simplicial space all of whose levels are the nerve of that
groupoid. There a map of simplicial spaces out of the bar construction of `G` itself would be
constant. -/
theorem isDeloopingOf_const_nerve_singleObj (G : Type u) [Group G]
    (x : (const 1 (nerve (SingleObj G))).Obj) :
    IsDeloopingOf (n := 0) (k := 1) (.ofMonoid G) (const 1 (nerve (SingleObj G))) x := by
  have : SSet.KanComplex (nerve (SingleObj G)) := kanComplex_nerve_of_groupoid _
  have hC := isCompleteNFoldSegal_const_of_kanComplex 1 (nerve (SingleObj G))
  have hI := (isCompletion_isoNerveIncl (SingleObj G)).2.1
  let g : const 1 (nerve (SingleObj G)) ⟶ ofSimplicial.obj (isoNerve (SingleObj G)) :=
    ofSimplicial.map (isoNerveConst (SingleObj G))
  have hg : IsDwyerKanEquivalence g := isDwyerKanEquivalence_of_forall_isWeakEquivalence g
    (fun K => hC.2.1 K.unop) (fun K => hI.2.1 K.unop) fun K =>
      isWeakEquivalence_isoNerveConst_app (SingleObj G) _
  refine (isDeloopingOf_iff_of_isDwyerKanEquivalence (n := 0) (k := 1) hC hI hg x).2 ?_
  have s₁ : Subsingleton (Core (Fin 1 ⥤ SingleObj G)) := ⟨fun F F' => congrArg Core.mk
    (ComposableArrows.ext₀ (F := F.of) (G := F'.of) (Subsingleton.elim _ _))⟩
  have s₂ : Subsingleton (ofSimplicial.obj (isoNerve (SingleObj G))).Obj :=
    (nerveEquiv (C := Core (Fin 1 ⥤ SingleObj G))).subsingleton
  rw [s₂.elim (objMap g x) _]
  exact isDeloopingOf_isoNerve_singleObj G

end ComplementaryLemmas
