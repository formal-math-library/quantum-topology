import Canon.Lemmas.ComplementaryLemmas.RigidFamilies.StrictFamilies
import Canon.Lemmas.InfinityCat.BarConeCategories
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp
import Canon.Models.FoundationalLemmas.LeftModule.MonoidFamilies
import Canon.Models.FurtherNotions.InfinityCat.PowerSets.OperadMap

/-!
# The power set of a monoid as an algebra

A monoid `M` is an algebra in the category of sets with the cartesian product.  Taking subsets, its
tensor powers become infinity-categories: the products of the power sets of the sets `M × ⋯ × M`,
ordered by inclusion.  The multiplication sends a subset of `M × M` to the set of the products, with
the preimage as its right adjoint.  The right adjoint is linear from the left exactly when `M` is a
group, and the one of the unit is always linear.

## Main results

* `ComplementaryLemmas.PowerSetFamily.exists_rightAdjoint_powerMap`: right adjoints that preserve unions.
* `ComplementaryLemmas.PowerSetFamily.isRightAdjointableAlong_unit`: the unit is linear.
* `ComplementaryLemmas.PowerSetFamily.isRightAdjointableAlong_mul_left_iff`,
  `ComplementaryLemmas.PowerSetFamily.isRightAdjointableAlong_mul_right`: the multiplication.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace ComplementaryLemmas.PowerSetFamily

section Tuples

variable {X Y Z : TypeProd} (f : X ⟶ Y)

/-- The map of tuples of a morphism of families of types. -/
def tuple (x : ∀ i, X.mem i) (j : Fin Y.card) : Y.mem j :=
  f.map j fun i _ => x i

/-- The map of tuples of a composite. -/
theorem tuple_comp (g : Y ⟶ Z) (x : ∀ i, X.mem i) : tuple (f ≫ g) x = tuple g (tuple f x) :=
  rfl

/-- Every member of the source is used. -/
def IsActive : Prop := ∀ i, ∃ j, f.index i = some j

/-- Each member of the target comes from exactly one member of the source, and all are used. -/
structure IsUnary : Prop where
  /-- Every member of the source is used. -/
  isActive : IsActive f
  /-- Each member of the target comes from exactly one member of the source. -/
  exists_unique (j : Fin Y.card) : ∃ i, f.index i = some j ∧ ∀ i', f.index i' = some j → i' = i

variable {f}

/-- The tuples in the images of subsets are the images of tuples. -/
theorem forall_mem_image_iff (hf : IsActive f) (S : ∀ i, Set (X.mem i)) (w : ∀ j, Y.mem j) :
    (∀ j, w j ∈ PowerSets.image f j fun i => S i.1) ↔ ∃ z, (∀ i, z i ∈ S i) ∧ tuple f z = w := by
  constructor
  · intro h
    choose x hx hxw using h
    choose c hc using hf
    refine ⟨fun i => x (c i) i (hc i), fun i => hx _ _ _, funext fun j => Eq.trans ?_ (hxw j)⟩
    refine congrArg (f.map j) (funext fun i => funext fun hi => ?_)
    have key : ∀ j' (_ : j' = j) (h : f.index i = some j'), x j' i h = x j i hi := by
      rintro _ rfl _
      rfl
    exact key _ (Option.some.inj ((hc i).symm.trans hi)) _
  · rintro ⟨z, hz, rfl⟩ j
    exact ⟨fun i _ => z i, fun i _ => hz i, rfl⟩

variable (f) in
/-- The elements whose images lie in given subsets. -/
def preimage (T : ∀ j, Set (Y.mem j)) (i : Fin X.card) : Set (X.mem i) :=
  {m | ∃ j, f.index i = some j ∧ ∀ x : (∀ i', f.index i' = some j → X.mem i'),
    (∀ hi, x i hi = m) → f.map j x ∈ T j}

/-- The tuples in the preimages are those whose images lie in the subsets. -/
theorem forall_mem_preimage_iff (hf : IsUnary f) (T : ∀ j, Set (Y.mem j)) (z : ∀ i, X.mem i) :
    (∀ i, z i ∈ preimage f T i) ↔ ∀ j, tuple f z j ∈ T j := by
  constructor
  · intro h j
    obtain ⟨i, hi, -⟩ := hf.exists_unique j
    obtain ⟨j', hj', hT⟩ := h i
    obtain rfl := Option.some.inj (hi.symm.trans hj')
    exact hT _ fun _ => rfl
  · intro h i
    obtain ⟨j, hj⟩ := hf.isActive i
    obtain ⟨i₀, -, hu⟩ := hf.exists_unique j
    refine ⟨j, hj, fun x hx => ?_⟩
    have e : x = fun i' _ => z i' := funext fun i' => funext fun hi' => by
      obtain rfl : i' = i := (hu i' hi').trans (hu i hj).symm
      exact hx hi'
    exact e ▸ h j

/-- The power sets of the members of a family of types, ordered by inclusion. -/
def powerSets : TypeProd ⥤ PartOrd.{0} where
  obj X := PartOrd.of (∀ i, Set (X.mem i))
  map f := PartOrd.ofHom ⟨fun S j => PowerSets.image f j fun i => S i.1,
    fun _ _ h j => PowerSets.image_mono f j fun i => h i.1⟩
  map_id X := PartOrd.ext fun S => funext fun j => PowerSets.image_id X j fun i => S i.1
  map_comp f g := PartOrd.ext fun S => funext fun k => PowerSets.image_comp f g k fun i => S i.1

/-- Images are left adjoint to preimages. -/
theorem galoisConnection (hf : IsUnary f) :
    GaloisConnection (powerSets.map f) (preimage f : _ → ∀ i, Set (X.mem i)) := by
  intro S T
  constructor
  · intro h i m hm
    obtain ⟨j, hj⟩ := hf.isActive i
    obtain ⟨i₀, -, hu⟩ := hf.exists_unique j
    refine ⟨j, hj, fun x hx => h j ⟨x, fun i' hi' => ?_, rfl⟩⟩
    obtain rfl : i' = i := (hu i' hi').trans (hu i hj).symm
    exact (hx hi').symm ▸ hm
  · rintro h j _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, -⟩ := hf.exists_unique j
    obtain ⟨j', hj', hT⟩ := h i (hx i hi)
    obtain rfl := Option.some.inj (hi.symm.trans hj')
    exact hT x fun _ => rfl

/-- Preimages preserve unions. -/
theorem isLUB_preimage (hf : IsUnary f) (S : Set (∀ j, Set (Y.mem j))) (b : ∀ j, Set (Y.mem j))
    (h : IsLUB S b) : IsLUB (preimage f '' S) (preimage f b) := by
  have hm : Monotone (preimage f : (∀ j, Set (Y.mem j)) → ∀ i, Set (X.mem i)) :=
    (galoisConnection hf).monotone_u
  obtain rfl := h.unique (isLUB_sSup S)
  refine ⟨?_, fun c hc i m hi => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hm (le_sSup hs)
  · obtain ⟨j, hj, hT⟩ := hi
    obtain ⟨i₀, -, hu⟩ := hf.exists_unique j
    have key (i') (hi' : f.index i' = some j) : i' = i := (hu i' hi').trans (hu i hj).symm
    let x (i') (hi' : f.index i' = some j) : X.mem i' := key i' hi' ▸ m
    have hx := hT x fun _ => rfl
    rw [sSup_apply] at hx
    obtain ⟨_, ⟨⟨s, hs⟩, rfl⟩, hs'⟩ := hx
    refine hc ⟨s, hs, rfl⟩ i ⟨j, hj, fun x' hx' => ?_⟩
    have e : x' = x := funext fun i' => funext fun hi' => by
      obtain rfl := key i' hi'
      exact hx' hi'
    exact e ▸ hs'

end Tuples

section Squares

/-- Subsets of a family with one member agree when they contain the same tuples. -/
theorem ext_of_unique {X : TypeProd} [Unique (Fin X.card)] {S T : ∀ j, Set (X.mem j)}
    (h : ∀ w : ∀ j, X.mem j, (∀ j, w j ∈ S j) ↔ ∀ j, w j ∈ T j) : S = T := by
  funext j
  obtain rfl := Unique.eq_default j
  refine Set.ext fun m => ?_
  let w (j : Fin X.card) : X.mem j := Unique.default_eq j ▸ m
  exact (Unique.forall_iff (p := fun j => w j ∈ S j)).symm.trans ((h w).trans Unique.forall_iff)

variable {X₁ X₂ X₃ X₄ : TypeProd} {top : X₁ ⟶ X₂} {left : X₁ ⟶ X₃} {right : X₂ ⟶ X₄}
  {bottom : X₃ ⟶ X₄}

variable (top left right bottom) in
/-- Tuples of the second and the third family with one image come from a tuple of the first. -/
def IsWeaklyCartesian : Prop :=
  ∀ y w, tuple right y = tuple bottom w → ∃ z, tuple top z = y ∧ tuple left z = w

/-- **The Beck–Chevalley equality** for power sets says that the square of tuples is weakly
cartesian. -/
theorem forall_image_preimage_eq_iff (h : top ≫ right = left ≫ bottom) (ht : IsUnary top)
    (hb : IsUnary bottom) (hl : IsActive left) (hr : IsActive right) [Unique (Fin X₃.card)] :
    (∀ S : ∀ j, Set (X₂.mem j), powerSets.map left (preimage top S) =
      preimage bottom (powerSets.map right S)) ↔ IsWeaklyCartesian top left right bottom := by
  have key (S : ∀ j, Set (X₂.mem j)) (w : ∀ j, X₃.mem j) :
      ((∀ j, w j ∈ powerSets.map left (preimage top S) j) ↔
        ∃ z, (∀ j, tuple top z j ∈ S j) ∧ tuple left z = w) ∧
      ((∀ j, w j ∈ preimage bottom (powerSets.map right S) j) ↔
        ∃ y, (∀ j, y j ∈ S j) ∧ tuple right y = tuple bottom w) :=
    ⟨(forall_mem_image_iff hl _ w).trans (exists_congr fun z =>
        and_congr_left' (forall_mem_preimage_iff ht S z)),
      (forall_mem_preimage_iff hb _ w).trans (forall_mem_image_iff hr S _)⟩
  constructor
  · intro e y w hyw
    obtain ⟨z, hz, hzw⟩ := (key (fun j => {y j}) w).1.1 fun j =>
      (congrFun (e fun j => {y j}) j).symm ▸ (key (fun j => {y j}) w).2.2 ⟨y, fun _ => rfl, hyw⟩ j
    exact ⟨z, funext hz, hzw⟩
  · refine fun hc S => ext_of_unique fun w => (key S w).1.trans (Iff.trans ?_ (key S w).2.symm)
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz, congrArg (fun g => tuple g z) h⟩
    · rintro ⟨y, hy, hyw⟩
      obtain ⟨z, rfl, hz⟩ := hc y w hyw
      exact ⟨z, hy, hz⟩

/-- A morphism that uses all members and whose maps are bijections is a bijection on tuples. -/
theorem bijective_tuple {X Y : TypeProd} {f : X ⟶ Y} (hf : IsActive f)
    (h : ∀ j, Function.Bijective (f.map j)) : Function.Bijective (tuple f) := by
  refine ⟨fun x y hxy => funext fun i => ?_, fun w => ?_⟩
  · obtain ⟨j, hj⟩ := hf i
    exact congrFun (congrFun ((h j).1 (congrFun hxy j)) i) hj
  · choose x hx using fun j => (h j).2 (w j)
    obtain ⟨z, -, hz⟩ := (forall_mem_image_iff hf (fun _ => Set.univ) w).1
      fun j => ⟨x j, fun _ _ => trivial, hx j⟩
    exact ⟨z, hz⟩

/-- Weakly cartesian squares along bijections of tuples. -/
theorem isWeaklyCartesian_iff_of_bijective {Y₁ Y₂ Y₃ Y₄ : TypeProd} {top' : Y₁ ⟶ Y₂}
    {left' : Y₁ ⟶ Y₃} {right' : Y₂ ⟶ Y₄} {bottom' : Y₃ ⟶ Y₄} {k₁ : Y₁ ⟶ X₁} {k₂ : Y₂ ⟶ X₂}
    {k₃ : Y₃ ⟶ X₃} {k₄ : Y₄ ⟶ X₄} (h₁ : Function.Bijective (tuple k₁))
    (h₂ : Function.Bijective (tuple k₂)) (h₃ : Function.Bijective (tuple k₃))
    (h₄ : Function.Bijective (tuple k₄)) (ht : top' ≫ k₂ = k₁ ≫ top)
    (hl : left' ≫ k₃ = k₁ ≫ left) (hr : right' ≫ k₄ = k₂ ≫ right)
    (hb : bottom' ≫ k₄ = k₃ ≫ bottom) :
    IsWeaklyCartesian top left right bottom ↔ IsWeaklyCartesian top' left' right' bottom' := by
  have ht (z) : tuple k₂ (tuple top' z) = tuple top (tuple k₁ z) := congrArg (fun g => tuple g z) ht
  have hl (z) : tuple k₃ (tuple left' z) = tuple left (tuple k₁ z) :=
    congrArg (fun g => tuple g z) hl
  have hr (z) : tuple k₄ (tuple right' z) = tuple right (tuple k₂ z) :=
    congrArg (fun g => tuple g z) hr
  have hb (z) : tuple k₄ (tuple bottom' z) = tuple bottom (tuple k₃ z) :=
    congrArg (fun g => tuple g z) hb
  constructor
  · intro h y w hyw
    obtain ⟨z, hz, hz'⟩ := h (tuple k₂ y) (tuple k₃ w) (by rw [← hr, ← hb, hyw])
    obtain ⟨z, rfl⟩ := h₁.2 z
    exact ⟨z, h₂.1 ((ht z).trans hz), h₃.1 ((hl z).trans hz')⟩
  · intro h y w hyw
    obtain ⟨y, rfl⟩ := h₂.2 y
    obtain ⟨w, rfl⟩ := h₃.2 w
    obtain ⟨z, rfl, rfl⟩ := h y w (h₄.1 (by rw [hr, hb, hyw]))
    exact ⟨tuple k₁ z, (ht z).symm, (hl z).symm⟩

end Squares

section Diagram

variable {I : Type} [Category.{0} I]

/-- The products of the power sets of families of types, as infinity-categories. -/
noncomputable abbrev strictPowerSets (T : I ⥤ TypeProd) : I ⥤ CatObj.{0} :=
  T ⋙ PowerSets.functor ⋙
    CoherentNerve.underlying PresentableFamily.subcategory.{0, 0}.inclusion ⋙
      CoherentNerve.underlying CatFamily.product

/-- The diagram of the power sets of families of types is strict. -/
theorem diagram_eq_strictDiagram {J : Type 1} [Category.{0} J] (K : I ⥤ J) (T : J ⥤ TypeProd) :
    liftedNerveMap K ≫ nerveMap T ≫ PowerSets.map ≫ PrLTensor.inclusion ≫ CatInftyTimes.product =
      strictDiagram (strictPowerSets (K ⋙ T)) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (congrArg (CatInftyTimes.product.app d)
    (CoherentNerve.ofOrderFunctor_comp_enriched _ _)).trans ?_
  refine (CoherentNerve.ofOrderFunctor_comp_enriched _ _).trans ?_
  rfl

/-- The values are the nerves of the products of power sets. -/
def valueIso (T : I ⥤ TypeProd) (i : I) : ((strictPowerSets T).obj i).carrier ≅
    nerve (OrderedElements.Fibre (T ⋙ powerSets) i) :=
  piNerveIso (Q := fun c => Set ((T.obj i).mem c))
    { toFun := fun s => ⟨s⟩
      invFun := fun y => y.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun h => ⟨h⟩) fun h => h.down

/-- The family of the power sets of families of types. -/
theorem exists_isEquivalenceOver (T : I ⥤ TypeProd) :
    ∃ e, IsEquivalenceOver (catElements.proj (strictDiagram (strictPowerSets T)))
      (nerveMap (OrderedElements.π (T ⋙ powerSets))) e :=
  ⟨_, isEquivalenceOver_strictAction (valueIso T) fun _ _ => rfl⟩

attribute [local instance] TwoCells.homCategoryQCat

variable {T : I ⥤ TypeProd} [InnerFibration (catElements.proj (strictDiagram (strictPowerSets T)))]

/-- When each member comes from one member, the images have a right adjoint that preserves
unions. -/
theorem exists_rightAdjoint {i j : I} {f : i ⟶ j} (hf : IsUnary (T.map f)) :
    ∃ (t : Transport (catElements.proj (strictDiagram (strictPowerSets T))) f)
      (R : fibreQCat (catElements.proj (strictDiagram (strictPowerSets T))) j ⟶ fibreQCat _ i),
      Nonempty (Bicategory.Adjunction t.functor R) ∧ PreservesSmallColimits.{0} R.hom := by
  have hp := isCoCartesianFibration_catElementsProj (strictDiagram (strictPowerSets T))
  obtain ⟨e, he⟩ := exists_isEquivalenceOver T
  obtain ⟨t, R, ⟨adj⟩, hR⟩ := exists_continuous_rightAdjoint.{0} (F := T ⋙ powerSets) (f := f)
    (galoisConnection hf) (isLUB_preimage hf)
  obtain ⟨s⟩ := Transport.exists_transport hp f
  obtain ⟨R', hR', h⟩ := exists_rightAdjoint_of_isEquivalenceOver.{0} hp he adj s
  exact ⟨s, R', hR', h hR⟩

/-- **Right adjointable squares of power sets** are the weakly cartesian ones. -/
theorem isRightAdjointableAlong_iff_isWeaklyCartesian {i j k l : I} {top : i ⟶ j} {left : i ⟶ k}
    {right : j ⟶ l} {bottom : k ⟶ l} (w : top ≫ right = left ≫ bottom)
    (ht : IsUnary (T.map top)) (hb : IsUnary (T.map bottom)) (hl : IsActive (T.map left))
    (hr : IsActive (T.map right)) (hk : (T.obj k).card = 1) :
    IsRightAdjointableAlong (catElements.proj (strictDiagram (strictPowerSets T)))
      top left right bottom ↔
      IsWeaklyCartesian (T.map top) (T.map left) (T.map right) (T.map bottom) := by
  have hp := isCoCartesianFibration_catElementsProj (strictDiagram (strictPowerSets T))
  obtain ⟨e, he⟩ := exists_isEquivalenceOver T
  have hq := he.isCoCartesianFibration hp
  obtain ⟨e', he', -⟩ := he.exists_inverse hp
  have : Unique (Fin (T.obj k).card) := hk ▸ inferInstance
  refine Iff.trans ⟨isRightAdjointableAlong_of_isEquivalenceOver hq he' w,
    isRightAdjointableAlong_of_isEquivalenceOver hp he w⟩ ((isRightAdjointableAlong_iff w).trans
      (Iff.trans ?_ (forall_image_preimage_eq_iff ((T.map_comp _ _).symm.trans
        ((congrArg T.map w).trans (T.map_comp _ _))) ht hb hl hr)))
  constructor
  · rintro ⟨R, R', h, h', hR⟩ S
    have e₁ : preimage (T.map top) S = R S := (galoisConnection ht).u_unique h fun _ => rfl
    have e₂ (S') : R' S' = preimage (T.map bottom) S' :=
      h'.u_unique (galoisConnection hb) fun _ => rfl
    exact (congrArg (powerSets.map (T.map left)) e₁).trans ((hR S).trans (e₂ _))
  · exact fun h => ⟨_, _, galoisConnection ht, galoisConnection hb, h⟩

end Diagram

section Arrows

variable {P : Type 1} [Category.{0} P] {T : Arrow P ⥤ TypeProd}

/-- The morphism to an arrow from the identity of its source. -/
abbrev fromIdentity (x : Arrow P) : Arrow.mk (𝟙 x.left) ⟶ x :=
  Arrow.homMk (𝟙 x.left) x.hom

/-- In the family of tensor products of an algebra, a square is weakly cartesian when it is so
before the multiplication of the groups. -/
theorem isWeaklyCartesian_iff_left
    (hT : ∀ {x y : Arrow P} (e : x ⟶ y), IsIso e.left → ∀ j, Function.Bijective ((T.map e).map j))
    {x₁ x₂ x₃ x₄ : Arrow P} (h₁ : IsActive (T.map (fromIdentity x₁)))
    (h₂ : IsActive (T.map (fromIdentity x₂))) (h₃ : IsActive (T.map (fromIdentity x₃)))
    (h₄ : IsActive (T.map (fromIdentity x₄))) (top : x₁ ⟶ x₂) (left : x₁ ⟶ x₃) (right : x₂ ⟶ x₄)
    (bottom : x₃ ⟶ x₄) :
    IsWeaklyCartesian (T.map top) (T.map left) (T.map right) (T.map bottom) ↔
      IsWeaklyCartesian (T.map (Arrow.homMk top.left top.left : Arrow.mk (𝟙 _) ⟶ Arrow.mk (𝟙 _)))
        (T.map (Arrow.homMk left.left left.left : Arrow.mk (𝟙 _) ⟶ Arrow.mk (𝟙 _)))
        (T.map (Arrow.homMk right.left right.left : Arrow.mk (𝟙 _) ⟶ Arrow.mk (𝟙 _)))
        (T.map (Arrow.homMk bottom.left bottom.left : Arrow.mk (𝟙 _) ⟶ Arrow.mk (𝟙 _))) := by
  have hb {x : Arrow P} (h : IsActive (T.map (fromIdentity x))) :
      Function.Bijective (tuple (T.map (fromIdentity x))) :=
    bijective_tuple h (hT _ (inferInstanceAs (IsIso (𝟙 x.left))))
  have hn {x y : Arrow P} (e : x ⟶ y) : T.map (Arrow.homMk e.left e.left :
      Arrow.mk (𝟙 x.left) ⟶ Arrow.mk (𝟙 y.left)) ≫ T.map (fromIdentity y) =
        T.map (fromIdentity x) ≫ T.map e := by
    rw [← T.map_comp, ← T.map_comp]
    exact congrArg T.map (Arrow.hom_ext _ _
      ((Category.comp_id e.left).trans (Category.id_comp e.left).symm) (Arrow.w e))
  exact isWeaklyCartesian_iff_of_bijective (hb h₁) (hb h₂) (hb h₃) (hb h₄) (hn top) (hn left)
    (hn right) (hn bottom)

end Arrows

section Monoid

open FoundationalLemmas.MonoidAction

section Cells

variable {T : Arrow (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd}
  (h : T ⋙ TypeProd.index = Arrow.rightFunc ⋙ DeltaN.cut 1) {x y : Arrow (DeltaN.{1} 1)ᵒᵖ}
  {e : x ⟶ y}

include h

/-- All members are used when the map of vertices preserves the ends. -/
theorem isActive_map (h₀ : vert e.right 0 = 0) (h₁ : vert e.right (len y.right) = len x.right) :
    IsActive (T.map e) := by
  have key : ∀ F : Arrow (DeltaN.{1} 1)ᵒᵖ ⥤ FinPtd.{1}, F = Arrow.rightFunc ⋙ DeltaN.cut 1 →
      ∀ i, ∃ j, F.map e i = some j := by
    rintro F rfl i
    have hi : ∃ k, (i : ℕ) < vert e.right k := ⟨_, (cell_lt i).trans_eq h₁.symm⟩
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hi = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h =>
      Nat.not_lt_zero _ ((Nat.find_spec hi).trans_eq ((congrArg (vert e.right) h).trans h₀))
    have hk₁ : vert e.right k ≤ i := not_lt.1 (Nat.find_min hi (hk ▸ Nat.lt_succ_self k))
    have hk₂ : k < len y.right := Nat.lt_of_succ_le
      (hk.symm.le.trans (Nat.find_min' hi ((cell_lt i).trans_eq h₁.symm)))
    exact ⟨cell _ k hk₂, (cut_map_eq_some_iff' e.right i _).2 ⟨hk₁, hk ▸ Nat.find_spec hi⟩⟩
  exact key _ h

/-- Each member comes from one member when the vertices do not move. -/
theorem isUnary_map (hl : len x.right = len y.right)
    (hv : ∀ j ≤ len y.right, vert e.right j = j) : IsUnary (T.map e) := by
  refine ⟨isActive_map h (hv 0 (Nat.zero_le _)) ((hv _ le_rfl).trans hl.symm), ?_⟩
  have key : ∀ F : Arrow (DeltaN.{1} 1)ᵒᵖ ⥤ FinPtd.{1}, F = Arrow.rightFunc ⋙ DeltaN.cut 1 →
      ∀ j, ∃ i, F.map e i = some j ∧ ∀ i', F.map e i' = some j → i' = i := by
    rintro F rfl (j : Fin ((DeltaN.cut 1).obj y.right).card)
    have hj := cell_lt j
    have hij (i : Fin ((DeltaN.cut 1).obj x.right).card) :
        (DeltaN.cut 1).map e.right i = some j ↔ (i : ℕ) = j := by
      refine (cut_map_eq_some_iff' e.right i j).trans ?_
      rw [hv j hj.le, hv (j + 1) hj]
      exact ⟨fun h => le_antisymm (Nat.le_of_lt_succ h.2) h.1, fun h => ⟨h.ge, h.trans_lt
        (Nat.lt_succ_self _)⟩⟩
    exact ⟨cell _ j (hj.trans_eq hl.symm), (hij _).2 rfl, fun i' hi' => Fin.ext ((hij _).1 hi')⟩
  exact key _ h

/-- The number of members. -/
theorem card_obj (x : Arrow (DeltaN.{1} 1)ᵒᵖ) : (T.obj x).card = len x.right :=
  (congrArg FinPtd.card (Functor.congr_obj h x)).trans (numCells_eq x.right)

end Cells

variable {M : Type} [Monoid M]

/-- The tuple of the first members of a sequence. -/
def seq (x : (DeltaN.{1} 1)ᵒᵖ) (g : ℕ → M) (i : Fin ((monoidFam M).obj x).card) :
    ((monoidFam M).obj x).mem i :=
  g i

/-- Every tuple comes from a sequence. -/
theorem exists_seq_eq {x : (DeltaN.{1} 1)ᵒᵖ} (y : ∀ i, ((monoidFam M).obj x).mem i) :
    ∃ g, seq x g = y :=
  ⟨fun i => if h : i < ((monoidFam M).obj x).card then y ⟨i, h⟩ else (1 : M),
    funext fun i => dif_pos i.2⟩

/-- Sequences give the same tuple when they have the same first members. -/
theorem seq_eq_seq_iff {x : (DeltaN.{1} 1)ᵒᵖ} {g g' : ℕ → M} :
    seq x g = seq x g' ↔ ∀ i < len x, g i = g' i :=
  ⟨fun h i hi => congrFun h (cell x i hi), fun h => funext fun i => h i (cell_lt i)⟩

/-- The products of a tuple over the cells. -/
theorem tuple_seq {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y) (g : ℕ → M) :
    tuple ((monoidFam M).map f) (seq x g) =
      seq y fun j => intervalProd g (vert f j) (vert f (j + 1)) := by
  refine funext fun j => intervalProd_congr (M := M) fun i h₁ h₂ => ?_
  exact factor_eq f j (fun i _ => g i) (cell x i (h₂.trans_le (vert_le f _)))
    ((cut_map_eq_some_iff' f _ j).2 ⟨h₁, h₂⟩)

/-- Weakly cartesian squares of a monoid, in sequences. -/
theorem isWeaklyCartesian_monoidFam_iff {x₁ x₂ x₃ x₄ : (DeltaN.{1} 1)ᵒᵖ} {top : x₁ ⟶ x₂}
    {left : x₁ ⟶ x₃} {right : x₂ ⟶ x₄} {bottom : x₃ ⟶ x₄} :
    IsWeaklyCartesian ((monoidFam M).map top) ((monoidFam M).map left) ((monoidFam M).map right)
      ((monoidFam M).map bottom) ↔ ∀ g g' : ℕ → M,
        (∀ j < len x₄, intervalProd g (vert right j) (vert right (j + 1)) =
          intervalProd g' (vert bottom j) (vert bottom (j + 1))) →
        ∃ z, (∀ j < len x₂, intervalProd z (vert top j) (vert top (j + 1)) = g j) ∧
          ∀ j < len x₃, intervalProd z (vert left j) (vert left (j + 1)) = g' j := by
  constructor
  · intro h g g' hg
    obtain ⟨z, hz, hz'⟩ := h (seq _ g) (seq _ g') (by
      rw [tuple_seq, tuple_seq]
      exact seq_eq_seq_iff.2 hg)
    obtain ⟨z, rfl⟩ := exists_seq_eq z
    rw [tuple_seq] at hz hz'
    exact ⟨z, seq_eq_seq_iff.1 hz, seq_eq_seq_iff.1 hz'⟩
  · intro h y w hyw
    obtain ⟨g, rfl⟩ := exists_seq_eq y
    obtain ⟨g', rfl⟩ := exists_seq_eq w
    rw [tuple_seq, tuple_seq] at hyw
    obtain ⟨z, hz, hz'⟩ := h g g' (seq_eq_seq_iff.1 hyw)
    exact ⟨seq _ z, (tuple_seq _ _).trans (seq_eq_seq_iff.2 hz),
      (tuple_seq _ _).trans (seq_eq_seq_iff.2 hz')⟩

/-- The morphism of `Δᵒᵖ` given by a monotone map. -/
abbrev arr {a b : SimplexCategory} (f : b ⟶ a) :
    op (DeltaN.of.{1} (fun _ : Fin 1 => a)) ⟶ op (DeltaN.of fun _ => b) :=
  Quiver.Hom.op (show DeltaN.of.{1} (fun _ : Fin 1 => b) ⟶ DeltaN.of fun _ => a from fun _ => f)

/-- The product of two members of a sequence. -/
theorem intervalProd_two (g : ℕ → M) (k : ℕ) : intervalProd g k (k + 2) = g k * g (k + 1) := by
  rw [← intervalProd_mul g (Nat.le_succ k) (Nat.le_succ (k + 1)), intervalProd_succ_self,
    intervalProd_succ_self]

open SimplexCategory in
/-- The square of the multiplications `(x, y, z) ↦ (x, yz)` and `(x, y, z) ↦ (xy, z)` is weakly
cartesian exactly for groups. -/
theorem isWeaklyCartesian_mul_left_iff : IsWeaklyCartesian
    ((monoidFam M).map (arr (δ 2 : ⦋2⦌ ⟶ ⦋3⦌))) ((monoidFam M).map (arr (δ 1 : ⦋2⦌ ⟶ ⦋3⦌)))
    ((monoidFam M).map (arr (δ 1 : ⦋1⦌ ⟶ ⦋2⦌))) ((monoidFam M).map (arr (δ 1 : ⦋1⦌ ⟶ ⦋2⦌))) ↔
      ∀ a : M, IsUnit a := by
  refine isWeaklyCartesian_monoidFam_iff.trans ⟨fun h a => ?_, fun h g g' hg => ?_⟩
  · obtain ⟨z, hz, hz'⟩ := h (fun i => if i = 0 then a else 1) (fun i => if i = 0 then 1 else a)
      fun j hj => by
        obtain rfl := Nat.lt_one_iff.1 hj
        refine (intervalProd_two _ 0).trans (Eq.trans ?_ (intervalProd_two _ 0).symm)
        simp
    have h₁ : z 0 = a := (intervalProd_succ_self z 0).symm.trans (hz 0 Nat.two_pos)
    have h₂ : z 1 * z 2 = 1 := (intervalProd_two z 1).symm.trans (hz 1 Nat.one_lt_two)
    have h₃ : z 0 * z 1 = 1 := (intervalProd_two z 0).symm.trans (hz' 0 Nat.two_pos)
    have h₄ : z 2 = a := (intervalProd_succ_self z 2).symm.trans (hz' 1 Nat.one_lt_two)
    exact ⟨⟨a, z 1, h₁ ▸ h₃, h₄ ▸ h₂⟩, rfl⟩
  · have hg : g 0 * g 1 = g' 0 * g' 1 := (intervalProd_two g 0).symm.trans
      ((hg 0 Nat.one_pos).trans (intervalProd_two g' 0))
    obtain ⟨u, hu⟩ := h (g 0)
    let z : ℕ → M := fun i => if i = 0 then g 0 else if i = 1 then ↑u⁻¹ * g' 0 else g' 1
    refine ⟨z, fun j (hj : j < 2) => ?_, fun j (hj : j < 2) => ?_⟩
    · interval_cases j
      · exact intervalProd_succ_self z 0
      · refine (intervalProd_two z 1).trans (?_ : ↑u⁻¹ * g' 0 * g' 1 = g 1)
        rw [mul_assoc, ← hg, ← hu, Units.inv_mul_cancel_left]
    · interval_cases j
      · refine (intervalProd_two z 0).trans (?_ : g 0 * (↑u⁻¹ * g' 0) = g' 0)
        rw [← hu, Units.mul_inv_cancel_left]
      · exact intervalProd_succ_self z 2

open SimplexCategory in
/-- For groups the square of the multiplications in the other order is weakly cartesian. -/
theorem isWeaklyCartesian_mul_right (h : ∀ a : M, IsUnit a) : IsWeaklyCartesian
    ((monoidFam M).map (arr (δ 1 : ⦋2⦌ ⟶ ⦋3⦌))) ((monoidFam M).map (arr (δ 2 : ⦋2⦌ ⟶ ⦋3⦌)))
    ((monoidFam M).map (arr (δ 1 : ⦋1⦌ ⟶ ⦋2⦌))) ((monoidFam M).map (arr (δ 1 : ⦋1⦌ ⟶ ⦋2⦌))) := by
  intro y w hyw
  obtain ⟨z, hz, hz'⟩ := isWeaklyCartesian_mul_left_iff.2 h w y hyw.symm
  exact ⟨z, hz', hz⟩

end Monoid

section Rigid

open FoundationalLemmas.MonoidAction SimplexCategory Limits

attribute [local instance] TwoCells.homCategoryQCat

variable {M : Type} [Monoid M]
  {B : nerve (Arrow (DeltaN.{1} 1)ᵒᵖ) ⟶ associativeMonoidalTotal TypeProd.proj}
  (hB : B ≫ associativeMonoidal TypeProd.proj = nerveMap Arrow.rightFunc)
  (hB' : nerveMap { obj a := Arrow.mk (𝟙 a), map f := Arrow.homMk f f } ≫ B = monoidAlg M)
  (hBc : ∀ {f g : Arrow (DeltaN.{1} 1)ᵒᵖ} (e : f ⟶ g), IsIso e.left →
    IsCoCartesianEdge (associativeMonoidal TypeProd.proj) (B.app _ (nerve.edgeMk e).edge))

/-- The functor of a family of tensor powers. -/
noncomputable abbrev families (B : nerve (Arrow (DeltaN.{1} 1)ᵒᵖ) ⟶
    associativeMonoidalTotal TypeProd.proj) : Arrow (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd :=
  functorOfNerveMap (B ≫ pullback.fst _ _)

include hB in
/-- The groups of the tensor powers. -/
theorem families_index : families B ⋙ TypeProd.index = Arrow.rightFunc ⋙ DeltaN.cut 1 :=
  NerveCone.nerveMap_injective ((congrArg (· ≫ TypeProd.proj) (nerveMap_functorOfNerveMap _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (B ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ NDelta.cut 1) hB)))))

include hB' in
/-- Without multiplication the tensor powers are the copies of `M`. -/
theorem families_identity : ({ obj a := Arrow.mk (𝟙 a), map f := Arrow.homMk f f } :
    (DeltaN.{1} 1)ᵒᵖ ⥤ Arrow (DeltaN.{1} 1)ᵒᵖ) ⋙ families B = monoidFam M :=
  NerveCone.nerveMap_injective (((congrArg (_ ≫ ·) (nerveMap_functorOfNerveMap _)).trans
    (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ prodFst) hB').trans (monoidAlg_fst M)))

include hBc in
/-- The morphisms that leave the factors as they are only form products. -/
theorem bijective_families_map {x y : Arrow (DeltaN.{1} 1)ᵒᵖ} (e : x ⟶ y) (he : IsIso e.left)
    (j : Fin ((families B).obj y).card) : Function.Bijective (((families B).map e).map j) := by
  refine (TypeProd.isCoCartesianEdge_mk₁_iff _).1 ?_ j
  have h := (Straightening.isCoCartesianEdge_app_iff_of_isPullback
    TypeProd.isCoCartesianFibration_proj isPullback_prodTypes _).2 (hBc e he)
  refine (congrArg (IsCoCartesianEdge TypeProd.proj) ?_).mp h
  refine Eq.trans ?_ (InfinityCat.nerveMap_app_mk₁ (families B) e)
  rw [nerveMap_functorOfNerveMap]
  rfl

variable {D : SSet.uliftFunctor.{1, 0}.obj (nerve (Arrow (DeltaN.{0} 1)ᵒᵖ)) ⟶ CatInfty.{0}}
  (hD : D = liftedNerveMap (DeltaN.changeUniverse 1).mapArrow ≫ B ≫ pullback.fst _ _ ≫
    PowerSets.map ≫ PrLTensor.inclusion ≫ CatInftyTimes.product)
  [InnerFibration (catElements.proj D)]

include hD in
omit [InnerFibration (catElements.proj D)] in
/-- The diagram of the power sets of the tensor powers is strict. -/
theorem eq_strictDiagram : D =
    strictDiagram (strictPowerSets ((DeltaN.changeUniverse 1).mapArrow ⋙ families B)) := by
  refine hD.trans (Eq.trans ?_ (diagram_eq_strictDiagram _ _))
  rw [nerveMap_functorOfNerveMap, Category.assoc]

/-- The arrow of `Δᵒᵖ` given by a monotone map `f`: the copies of `M` in groups. -/
abbrev power {a b : SimplexCategory} (f : b ⟶ a) : Arrow (DeltaN.{0} 1)ᵒᵖ :=
  Arrow.mk (Quiver.Hom.op (show DeltaN.of.{0} (fun _ : Fin 1 => b) ⟶ DeltaN.of fun _ => a from
    fun _ => f))

/-- The morphism that multiplies the factors by `g` and the groups by `h`. -/
abbrev powerMap {a b a' b' : SimplexCategory} {f : b ⟶ a} {f' : b' ⟶ a'} (g : a' ⟶ a) (h : b' ⟶ b)
    (w : h ≫ f = f' ≫ g) : power f ⟶ power f' :=
  Arrow.homMk (Quiver.Hom.op (show DeltaN.of.{0} (fun _ : Fin 1 => a') ⟶ DeltaN.of fun _ => a from
    fun _ => g)) (Quiver.Hom.op (show DeltaN.of.{0} (fun _ : Fin 1 => b') ⟶ DeltaN.of fun _ => b
    from fun _ => h)) (Quiver.Hom.unop_inj (funext fun _ => w.symm))

include hD hB in
/-- Multiplications of factors have right adjoints that preserve unions. -/
theorem exists_rightAdjoint_powerMap {a b a' : SimplexCategory} {f : b ⟶ a} {f' : b ⟶ a'}
    (g : a' ⟶ a) (w : 𝟙 b ≫ f = f' ≫ g) :
    ∃ (t : Transport (catElements.proj D) (powerMap g (𝟙 b) w))
      (R : fibreQCat (catElements.proj D) (power f') ⟶ fibreQCat _ (power f)),
      Nonempty (Bicategory.Adjunction t.functor R) ∧ PreservesSmallColimits.{0} R.hom := by
  obtain rfl := eq_strictDiagram hD
  refine exists_rightAdjoint ?_
  exact isUnary_map (families_index hB) rfl fun j hj => vert_id _ hj

/-- A monotone map preserves the ends. -/
def PreservesEnds {a b : SimplexCategory} (f : b ⟶ a) : Prop :=
  f.toOrderHom 0 = 0 ∧ f.toOrderHom (Fin.last _) = Fin.last _

include hB in
/-- A morphism whose groups are joined by a map that preserves the ends uses all groups. -/
theorem isActive_families {x y : Arrow (DeltaN.{1} 1)ᵒᵖ} {e : x ⟶ y}
    (h : PreservesEnds (e.right.unop 0)) : IsActive ((families B).map e) :=
  isActive_map (families_index hB) ((vert_eq e.right 0).trans (congrArg Fin.val h.1))
    ((vert_eq e.right (Fin.last _)).trans (congrArg Fin.val h.2))

include hB hB' hBc hD in
/-- **Right adjointable squares of tensor powers** are the weakly cartesian squares of products. -/
theorem isRightAdjointableAlong_powerMap_iff {a₁ a₂ a₃ a₄ b : SimplexCategory} {f₁ : b ⟶ a₁}
    {f₂ : b ⟶ a₂} {f₃ : ⦋1⦌ ⟶ a₃} {f₄ : ⦋1⦌ ⟶ a₄} {t : a₂ ⟶ a₁} {l : a₃ ⟶ a₁} {r : a₄ ⟶ a₂}
    {d : a₄ ⟶ a₃} {h : ⦋1⦌ ⟶ b} (wt : 𝟙 b ≫ f₁ = f₂ ≫ t) (wl : h ≫ f₁ = f₃ ≫ l)
    (wr : h ≫ f₂ = f₄ ≫ r) (wd : 𝟙 _ ≫ f₃ = f₄ ≫ d) (w : r ≫ t = d ≫ l) (h₁ : PreservesEnds f₁)
    (h₂ : PreservesEnds f₂) (h₃ : PreservesEnds f₃) (h₄ : PreservesEnds f₄)
    (hh : PreservesEnds h) :
    IsRightAdjointableAlong (catElements.proj D) (powerMap t (𝟙 b) wt) (powerMap l h wl)
      (powerMap r h wr) (powerMap d (𝟙 _) wd) ↔
      IsWeaklyCartesian ((monoidFam M).map (arr t)) ((monoidFam M).map (arr l))
        ((monoidFam M).map (arr r)) ((monoidFam M).map (arr d)) := by
  obtain rfl := eq_strictDiagram hD
  let K := (DeltaN.changeUniverse.{1, 0} 1).mapArrow
  have hu {a a' b : SimplexCategory} {f : b ⟶ a} {f' : b ⟶ a'} (g : a' ⟶ a)
      (w : 𝟙 b ≫ f = f' ≫ g) : IsUnary ((K ⋙ families B).map (powerMap g (𝟙 b) w)) := by
    exact isUnary_map (families_index hB) rfl fun j hj => vert_id _ hj
  have ha {a a' b' : SimplexCategory} {f : b ⟶ a} {f' : b' ⟶ a'} (g : a' ⟶ a) {h : b' ⟶ b}
      (hh : PreservesEnds h) (w : h ≫ f = f' ≫ g) :
      IsActive ((families B).map (K.map (powerMap g h w))) :=
    isActive_families hB hh
  have hi {a b : SimplexCategory} {f : b ⟶ a} (hf : PreservesEnds f) :
      IsActive ((families B).map (fromIdentity (K.obj (power f)))) :=
    isActive_families hB hf
  refine (isRightAdjointableAlong_iff_isWeaklyCartesian ?_ (hu t wt) (hu d wd) (ha l hh wl)
    (ha r hh wr) (card_obj (families_index hB) (K.obj (power f₃)))).trans ?_
  · exact Arrow.hom_ext _ _ (Quiver.Hom.unop_inj (funext fun _ => w)) (Quiver.Hom.unop_inj
      (funext fun _ => (Category.comp_id h).trans (Category.id_comp h).symm))
  refine (isWeaklyCartesian_iff_left (bijective_families_map hBc) (hi h₁) (hi h₂) (hi h₃) (hi h₄)
    (K.map (powerMap t (𝟙 b) wt)) (K.map (powerMap l h wl)) (K.map (powerMap r h wr))
      (K.map (powerMap d (𝟙 _) wd))).trans ?_
  exact Iff.of_eq (congrArg (fun E : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd => IsWeaklyCartesian
    (E.map (arr t)) (E.map (arr l)) (E.map (arr r)) (E.map (arr d))) (families_identity hB'))

include hB hB' hBc hD in
/-- **The multiplication of the power set of a monoid is linear from the left exactly for
groups.** -/
theorem isRightAdjointableAlong_mul_left_iff : IsRightAdjointableAlong (catElements.proj D)
    (powerMap (δ 2) (𝟙 _) (by simp) : power (δ 2 : ⦋2⦌ ⟶ ⦋3⦌) ⟶ power (𝟙 ⦋2⦌))
    (powerMap (δ 1) (δ 1) (by decide) : _ ⟶ power (δ 1 : ⦋1⦌ ⟶ ⦋2⦌))
    (powerMap (δ 1) (δ 1) (by simp) : _ ⟶ power (𝟙 ⦋1⦌)) (powerMap (δ 1) (𝟙 _) (by simp)) ↔
      ∀ a : M, IsUnit a :=
  (isRightAdjointableAlong_powerMap_iff hB hB' hBc hD _ _ _ _ (by decide) (by constructor <;> rfl)
    (by constructor <;> rfl) (by constructor <;> rfl) (by constructor <;> rfl)
    (by constructor <;> rfl)).trans isWeaklyCartesian_mul_left_iff

include hB hB' hBc hD in
/-- For groups the multiplication of the power set is linear from the right. -/
theorem isRightAdjointableAlong_mul_right (h : ∀ a : M, IsUnit a) :
    IsRightAdjointableAlong (catElements.proj D)
      (powerMap (δ 1) (𝟙 _) (by simp) : power (δ 1 : ⦋2⦌ ⟶ ⦋3⦌) ⟶ power (𝟙 ⦋2⦌))
      (powerMap (δ 2) (δ 1) (by decide) : _ ⟶ power (δ 1 : ⦋1⦌ ⟶ ⦋2⦌))
      (powerMap (δ 1) (δ 1) (by simp) : _ ⟶ power (𝟙 ⦋1⦌)) (powerMap (δ 1) (𝟙 _) (by simp)) :=
  (isRightAdjointableAlong_powerMap_iff hB hB' hBc hD _ _ _ _ (by decide) (by constructor <;> rfl)
    (by constructor <;> rfl) (by constructor <;> rfl) (by constructor <;> rfl)
    (by constructor <;> rfl)).2 (isWeaklyCartesian_mul_right h)

include hB hB' hBc hD in
/-- The unit of the power set of a monoid is linear. -/
theorem isRightAdjointableAlong_unit : IsRightAdjointableAlong (catElements.proj D)
    (powerMap (σ 0) (𝟙 _) (Subsingleton.elim _ _) :
      power (σ 0 ≫ σ 0 : ⦋2⦌ ⟶ ⦋0⦌) ⟶ power (σ 0 : ⦋2⦌ ⟶ ⦋1⦌))
    (powerMap (𝟙 _) (δ 1) (Subsingleton.elim _ _) : _ ⟶ power (σ 0 : ⦋1⦌ ⟶ ⦋0⦌))
    (powerMap (𝟙 _) (δ 1) (by decide) : _ ⟶ power (𝟙 ⦋1⦌)) (powerMap (σ 0) (𝟙 _) (by simp)) := by
  have hid (a : SimplexCategory) (x) : tuple ((monoidFam M).map (arr (𝟙 a))) x = x :=
    congrArg (fun g => tuple g x) ((monoidFam M).map_id _)
  refine (isRightAdjointableAlong_powerMap_iff hB hB' hBc hD _ _ _ _ (by decide)
    (by constructor <;> rfl) (by constructor <;> rfl) (by constructor <;> rfl)
    (by constructor <;> rfl) (by constructor <;> rfl)).2 fun y w hyw => ⟨w, ?_, hid _ w⟩
  exact hyw.symm.trans (hid _ y)

end Rigid

end ComplementaryLemmas.PowerSetFamily
