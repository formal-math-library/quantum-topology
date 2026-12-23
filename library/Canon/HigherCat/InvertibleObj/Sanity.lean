import Canon.HigherCat.InvertibleObj
import Canon.HigherCat.Duals.Sanity
import Canon.Lemmas.HigherCat.ParityNat
import Canon.Models.FurtherNotions.InvertibleLines
import Canon.PrTensor.Presentation
import Canon.TensorCat.Invertible.Sanity

/-!
# Tests for invertible objects
-/

namespace HigherCat

namespace InvertibleObjSanity

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace TensorCat

universe u v

variable {n : ℕ}

/-- The image of an object under a composite of two morphisms of `Γ` is the image of its
image. -/
theorem objMap_map_comp (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) {a b c : SegalGamma}
    (f : a ⟶ b) (g : b ⟶ c) (x : (A.obj a).Obj) :
    objMap (A.map g) (objMap (A.map f) x) = objMap (A.map (f ≫ g)) x := by
  rw [A.map_comp]
  rfl

/-- An object equivalent to the image of an object of `A⟨0⟩`, as a unit object is, is
invertible, for every functor from `Γ`: it is its own inverse. -/
theorem isInvertibleObj_of_isUnitObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {x : (A.obj (1 : ℕ)).Obj} (h : ∃ e : (A.obj (0 : ℕ)).Obj,
      IsEquivalentObj (A.obj (1 : ℕ)) (objMap (A.map unitMorphism) e) x) :
    IsInvertibleObj A x := by
  obtain ⟨e, he⟩ := h
  have hz : ∀ (f g : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)), f = g :=
    fun f g => isZero_segalGamma_zero.eq_of_src f g
  let ι : @Quiver.Hom SegalGamma _ (0 : ℕ) (2 : ℕ) := isZero_segalGamma_zero.to_ _
  refine ⟨objMap (A.map unitMorphism) e, objMap (A.map ι) e, e, ?_, ?_, ?_⟩
  · rw [objMap_map_comp, hz (ι ≫ SegalGamma.segalMorphism 2 0) unitMorphism]
    exact he
  · rw [objMap_map_comp, hz (ι ≫ SegalGamma.segalMorphism 2 1) unitMorphism]
    exact IsEquivalentObj.refl _ _
  · rw [objMap_map_comp, hz (ι ≫ foldMorphism) unitMorphism]
    exact IsEquivalentObj.refl _ _

/-- The morphism `⟨2⟩ ⟶ ⟨2⟩` of `Γ` that exchanges `1` and `2`. -/
def swapMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j : Fin 3 => Equiv.swap (1 : Fin 3) 2 j
      map_point := by decide }

/-- Both factors of a pair whose product is a unit object are invertible, each being an
inverse of the other: the definition asks for a product on one side only, and the exchange of
the two factors is a morphism of `Γ`. In particular an inverse of an invertible object is
invertible. -/
theorem isInvertibleObj_of_isEquivalentObj_fold (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (p : (A.obj (2 : ℕ)).Obj) (e : (A.obj (0 : ℕ)).Obj)
    (h : IsEquivalentObj (A.obj (1 : ℕ)) (objMap (A.map foldMorphism) p)
      (objMap (A.map unitMorphism) e)) :
    IsInvertibleObj A (objMap (A.map (SegalGamma.segalMorphism 2 0)) p) ∧
      IsInvertibleObj A (objMap (A.map (SegalGamma.segalMorphism 2 1)) p) := by
  have e0 : swapMorphism ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 2 1 :=
    (SegalGamma.homEquiv 2 1).injective (Subtype.ext (funext fun j => by fin_cases j <;> rfl))
  have e1 : swapMorphism ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 2 0 :=
    (SegalGamma.homEquiv 2 1).injective (Subtype.ext (funext fun j => by fin_cases j <;> rfl))
  have ef : swapMorphism ≫ foldMorphism = foldMorphism :=
    (SegalGamma.homEquiv 2 1).injective (Subtype.ext (funext fun j => by fin_cases j <;> rfl))
  refine ⟨⟨_, p, e, IsEquivalentObj.refl _ _, IsEquivalentObj.refl _ _, h⟩,
    ⟨objMap (A.map (SegalGamma.segalMorphism 2 0)) p, objMap (A.map swapMorphism) p, e,
      ?_, ?_, ?_⟩⟩
  · rw [objMap_map_comp, e0]
    exact IsEquivalentObj.refl _ _
  · rw [objMap_map_comp, e1]
    exact IsEquivalentObj.refl _ _
  · rw [objMap_map_comp, ef]
    exact h

/-- The inverse may be taken to be the second factor of the pair itself: an object `x` is
invertible exactly when some pair with first factor equivalent to `x` has a product equivalent
to a unit object. The object `y` of the definition names the inverse and constrains nothing
more. -/
theorem isInvertibleObj_iff_exists_fold (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (x : (A.obj (1 : ℕ)).Obj) :
    IsInvertibleObj A x ↔ ∃ (p : (A.obj (2 : ℕ)).Obj) (e : (A.obj (0 : ℕ)).Obj),
      IsEquivalentObj (A.obj (1 : ℕ)) (objMap (A.map (SegalGamma.segalMorphism 2 0)) p) x ∧
        IsEquivalentObj (A.obj (1 : ℕ)) (objMap (A.map foldMorphism) p)
          (objMap (A.map unitMorphism) e) :=
  ⟨fun ⟨_, p, e, h0, _, hf⟩ => ⟨p, e, h0, hf⟩,
    fun ⟨p, e, h0, hf⟩ => ⟨_, p, e, h0, IsEquivalentObj.refl _ _, hf⟩⟩

/-- An invertible object `x` has a monoidal product with some object that is a unit object,
in the terms in which presentations of symmetric monoidal higher categories state products
and units. -/
theorem exists_isTensorObj_of_isInvertibleObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hA : IsSymmetricMonoidal A)
    {x : (A.obj (1 : ℕ)).Obj} (h : IsInvertibleObj A x) :
    ∃ y z : (A.obj (1 : ℕ)).Obj, IsTensorObj A x y z ∧ IsUnitObj A z := by
  obtain ⟨y, p, e, h0, h1, hf⟩ := h
  exact ⟨y, _, ⟨p, h0, h1, hf⟩, ⟨hA, e, IsEquivalentObj.refl _ _⟩⟩

/-- Invertibility does not depend on the choice of an object within its equivalence class:
for a functor from `Γ` in whose value at `⟨1⟩` equivalence of objects is transitive, as it is
in a Segal space, an object equivalent to an invertible object is invertible. -/
theorem isInvertibleObj_of_isEquivalentObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (htrans : ∀ a b c : (A.obj (1 : ℕ)).Obj, IsEquivalentObj (A.obj (1 : ℕ)) a b →
      IsEquivalentObj (A.obj (1 : ℕ)) b c → IsEquivalentObj (A.obj (1 : ℕ)) a c)
    {x x' : (A.obj (1 : ℕ)).Obj} (hx : IsEquivalentObj (A.obj (1 : ℕ)) x x')
    (h : IsInvertibleObj A x) : IsInvertibleObj A x' := by
  obtain ⟨y, p, e, h0, h1, hf⟩ := h
  exact ⟨y, p, e, htrans _ _ _ h0 hx, h1, hf⟩

/-- For a symmetric monoidal functor from `Γ` in whose value at `⟨1⟩` equivalence of objects is
transitive, an object `x` is invertible exactly when some monoidal product of `x` with an object is a unit
object, products and unit objects being those in whose terms presentations of symmetric
monoidal higher categories are stated. -/
theorem isInvertibleObj_iff_exists_isTensorObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hA : IsSymmetricMonoidal A)
    (htrans : ∀ a b c : (A.obj (1 : ℕ)).Obj, IsEquivalentObj (A.obj (1 : ℕ)) a b →
      IsEquivalentObj (A.obj (1 : ℕ)) b c → IsEquivalentObj (A.obj (1 : ℕ)) a c)
    (x : (A.obj (1 : ℕ)).Obj) :
    IsInvertibleObj A x ↔ ∃ y z : (A.obj (1 : ℕ)).Obj, IsTensorObj A x y z ∧ IsUnitObj A z := by
  refine ⟨exists_isTensorObj_of_isInvertibleObj A hA, ?_⟩
  rintro ⟨y, z, ⟨p, h0, h1, hf⟩, ⟨-, e, he⟩⟩
  exact ⟨y, p, e, h0, h1, htrans _ _ _ hf (IsEquivalentObj.symm he)⟩

/-! ### A commutative monoid, as a discrete symmetric monoidal higher category -/

/-- In the `Γ`-object of a commutative monoid `M`, equivalent objects are equal tuples. -/
theorem isEquivalentObj_monoidGamma_iff (n : ℕ) (M : Type u) [AddCommMonoid M] (m : ℕ)
    (a b : Fin m → M) :
    IsEquivalentObj ((monoidGamma n M).obj m) a b ↔ a = b :=
  isEquivalentObj_const_discrete_iff n (Fin m → M) a b

/-- In the `Γ`-object of a commutative monoid `M`, whose objects are the elements of `M` and
whose monoidal product is the addition, an object is invertible exactly when the element has
an additive inverse. -/
theorem isInvertibleObj_monoidGamma_iff (n : ℕ) (M : Type u) [AddCommMonoid M] (x : Fin 1 → M) :
    IsInvertibleObj (monoidGamma n M) x ↔ IsAddUnit (x 0) := by
  constructor
  · rintro ⟨y, p, e, h0, -, hf⟩
    have h0' := (isEquivalentObj_monoidGamma_iff n M 1 _ _).1 h0
    have hf' := (isEquivalentObj_monoidGamma_iff n M 1 _ _).1 hf
    have p0 : (show Fin 2 → M from p) 0 = x 0 :=
      (gammaOfMonoid_map_segalMorphism M 2 0 p 0).symm.trans (congrFun h0' 0)
    have pf : (show Fin 2 → M from p) 0 + (show Fin 2 → M from p) 1 = 0 :=
      (gammaOfMonoid_map_fold M foldMorphism (by decide) p 0).symm.trans (congrFun hf' 0)
    rw [p0] at pf
    exact IsAddUnit.of_add_eq_zero _ pf
  · intro hx
    obtain ⟨b, hb⟩ := hx.exists_neg
    refine ⟨fun _ => b, (![x 0, b] : Fin 2 → M), (fun i => i.elim0 : Fin 0 → M), ?_, ?_, ?_⟩
    · refine (isEquivalentObj_monoidGamma_iff n M 1 _ _).2 (funext fun j => ?_)
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact gammaOfMonoid_map_segalMorphism M 2 0 _ 0
    · refine (isEquivalentObj_monoidGamma_iff n M 1 _ _).2 (funext fun j => ?_)
      exact gammaOfMonoid_map_segalMorphism M 2 1 _ j
    · refine (isEquivalentObj_monoidGamma_iff n M 1 _ _).2 (funext fun j => ?_)
      exact (gammaOfMonoid_map_fold M foldMorphism (by decide) _ j).trans hb

/-- In the `Γ`-object of the integers under addition every object is invertible. -/
theorem isInvertibleObj_monoidGamma_int (n : ℕ) (x : Fin 1 → ℤ) :
    IsInvertibleObj (monoidGamma n ℤ) x :=
  (isInvertibleObj_monoidGamma_iff n ℤ x).2 (AddGroup.isAddUnit _)

/-- In the `Γ`-object of the natural numbers under addition the only invertible object is
the unit object `0`. -/
theorem isInvertibleObj_monoidGamma_nat_iff (n : ℕ) (x : Fin 1 → ℕ) :
    IsInvertibleObj (monoidGamma n ℕ) x ↔ x 0 = 0 := by
  rw [isInvertibleObj_monoidGamma_iff]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_neg
    exact (Nat.add_eq_zero_iff.1 hb).1
  · intro h
    rw [h]
    exact isAddUnit_zero

/-- The object `1` of the `Γ`-object of the natural numbers under addition is not invertible,
although it has a monoidal product with every object. -/
theorem not_isInvertibleObj_monoidGamma_nat_one (n : ℕ) :
    ¬ IsInvertibleObj (monoidGamma n ℕ) (fun _ => 1 : Fin 1 → ℕ) := fun h =>
  absurd ((isInvertibleObj_monoidGamma_nat_iff n _).1 h) one_ne_zero

/-- The integers under addition form a symmetric monoidal complete n-fold Segal space, for
every `n`, in which every object is invertible; the natural numbers form one in which the
object `1` is not. -/
theorem isSymmetricMonoidal_monoidGamma_and_isInvertibleObj (n : ℕ) :
    (IsSymmetricMonoidal (monoidGamma n ℤ) ∧
        (∀ m : SegalGamma, IsCompleteNFoldSegal ((monoidGamma n ℤ).obj m)) ∧
          ∀ x : Fin 1 → ℤ, IsInvertibleObj (monoidGamma n ℤ) x) ∧
      IsSymmetricMonoidal (monoidGamma n ℕ) ∧
        (∀ m : SegalGamma, IsCompleteNFoldSegal ((monoidGamma n ℕ).obj m)) ∧
          ¬ IsInvertibleObj (monoidGamma n ℕ) (fun _ => 1) :=
  ⟨⟨isSymmetricMonoidal_monoidGamma n ℤ, fun _ => isCompleteNFoldSegal_const_discrete n _,
      isInvertibleObj_monoidGamma_int n⟩,
    isSymmetricMonoidal_monoidGamma n ℕ, fun _ => isCompleteNFoldSegal_const_discrete n _,
    not_isInvertibleObj_monoidGamma_nat_one n⟩

/-- In the `Γ`-object of the integers under multiplication, written additively, the invertible
objects are `1` and `-1`: an object other than the unit can be invertible, and `2` is not. -/
theorem isInvertibleObj_monoidGamma_additive_int_iff (n : ℕ) (x : Fin 1 → Additive ℤ) :
    IsInvertibleObj (monoidGamma n (Additive ℤ)) x ↔
      (x 0).toMul = 1 ∨ (x 0).toMul = -1 := by
  rw [isInvertibleObj_monoidGamma_iff, ← Int.isUnit_iff]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_neg
    exact IsUnit.of_mul_eq_one b.toMul (congrArg Additive.toMul hb)
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    exact IsAddUnit.of_add_eq_zero (Additive.ofMul b) (congrArg Additive.ofMul hb)

/-! ### A preordered commutative monoid: inverses up to equivalence -/

/-- In the nerve of a preorder, two vertices whose elements are related in both directions are
equivalent objects. -/
theorem isEquivalentObj_orderNerve_of_le {P : Type u} [Preorder P] (x y : (orderNerve P) _⦋0⦌)
    (h : orderNerve.pt x ≤ orderNerve.pt y) (h' : orderNerve.pt y ≤ orderNerve.pt x) :
    IsEquivalentObj (discreteSpace.obj (orderNerve P)) x y := by
  refine (isEquivalentObj_discreteSpace_iff (orderNerve P) x y).2 ?_
  have e0 : ∀ (a b : P) (hab : a ≤ b),
      (orderNerve P).δ 1 (orderNerve.edge a b hab) = orderNerve.vertex a := by
    intro a b hab
    apply OrderHom.ext
    funext i
    fin_cases i
    rfl
  have e1 : ∀ (a b : P) (hab : a ≤ b),
      (orderNerve P).δ 0 (orderNerve.edge a b hab) = orderNerve.vertex b := by
    intro a b hab
    apply OrderHom.ext
    funext i
    fin_cases i
    rfl
  refine ⟨SSet.Edge.mk (orderNerve.edge _ _ h) ((e0 _ _ h).trans (orderNerve.vertex_pt x))
      ((e1 _ _ h).trans (orderNerve.vertex_pt y)),
    SSet.Edge.mk (orderNerve.edge _ _ h') ((e0 _ _ h').trans (orderNerve.vertex_pt y))
      ((e1 _ _ h').trans (orderNerve.vertex_pt x)),
    ⟨SSet.Edge.CompStruct.mk (orderNerve.triangle _ _ _ h h') ?_ ?_ ?_⟩,
    ⟨SSet.Edge.CompStruct.mk (orderNerve.triangle _ _ _ h' h) ?_ ?_ ?_⟩⟩
  all_goals
    apply OrderHom.ext
    funext i
    fin_cases i <;> rfl

variable {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- Two objects of the functor of a preordered commutative monoid are equivalent exactly when
their elements are related in both directions. -/
theorem isEquivalentObj_orderedGamma_iff (c c' : ((orderedGamma M).obj (1 : ℕ)).Obj) :
    IsEquivalentObj ((orderedGamma M).obj (1 : ℕ)) c c' ↔
      orderedGamma.element c ≤ orderedGamma.element c' ∧
        orderedGamma.element c' ≤ orderedGamma.element c :=
  ⟨fun h => h.element_le_element, fun h =>
    isEquivalentObj_orderNerve_of_le (P := MonoidChain M 1) c c'
      ((MonoidChain.le_iff_one _ _).2 h.1) ((MonoidChain.le_iff_one _ _).2 h.2)⟩

/-- The chain of elements underlying an object of the level `⟨m⟩` of the functor of a
preordered commutative monoid. -/
def chain {m : ℕ} (p : ((orderedGamma M).obj m).Obj) : MonoidChain M m :=
  orderNerve.pt (P := MonoidChain M m) p

/-- The object of the level `⟨m⟩` given by a chain of elements. -/
def ofChain {m : ℕ} (c : MonoidChain M m) : ((orderedGamma M).obj m).Obj :=
  orderNerve.vertex c

/-- The two factors of an object of the level `⟨2⟩` are the two steps of its chain. -/
theorem element_segalMorphism (p : ((orderedGamma M).obj (2 : ℕ)).Obj) (β : Fin 2) :
    orderedGamma.element (objMap ((orderedGamma M).map (SegalGamma.segalMorphism 2 β)) p) =
      (chain p).1 β.castSucc β.succ :=
  MonoidChain.push_segalMorphism β (chain p)

/-- The product of an object of the level `⟨2⟩` is the product of the two steps of its
chain. -/
theorem element_foldMorphism (p : ((orderedGamma M).obj (2 : ℕ)).Obj) :
    orderedGamma.element (objMap ((orderedGamma M).map foldMorphism) p) =
      (chain p).1 0 1 * (chain p).1 1 2 := by
  refine (MonoidChain.push_step _ (chain p) (0 : Fin 1)).trans ?_
  rw [Fin.prod_univ_two]
  rfl

/-- The unit object is the element `1`. -/
theorem element_unitMorphism (e : ((orderedGamma M).obj (0 : ℕ)).Obj) :
    orderedGamma.element (objMap ((orderedGamma M).map unitMorphism) e) = 1 := by
  refine (MonoidChain.push_step _ (chain e) (0 : Fin 1)).trans ?_
  simp

/-- A preordered commutative monoid `M` is a symmetric monoidal category: its objects are the
elements of `M`, there is a morphism from `x` to `y` exactly when `x ≤ y`, and the product is
the multiplication. In its functor from `Γ` the object of `x` is invertible exactly when some
`y` has `x * y ≤ 1` and `1 ≤ x * y`, that is, when `x * y` is isomorphic to the unit `1`:
the notion for symmetric monoidal categories, with an inverse up to isomorphism only. -/
theorem isInvertibleObj_orderedGamma_iff (x : M) :
    IsInvertibleObj (orderedGamma M) (orderedGamma.object x) ↔
      ∃ y : M, x * y ≤ 1 ∧ 1 ≤ x * y := by
  constructor
  · rintro ⟨y, p, e, h0, -, hf⟩
    obtain ⟨h0a, h0b⟩ := h0.element_le_element
    obtain ⟨hfa, hfb⟩ := hf.element_le_element
    rw [element_segalMorphism, orderedGamma.element_object] at h0a h0b
    rw [element_foldMorphism, element_unitMorphism] at hfa hfb
    exact ⟨(chain p).1 1 2, (mul_le_mul_left h0b _).trans hfa,
      hfb.trans (mul_le_mul_left h0a _)⟩
  · rintro ⟨y, h1, h2⟩
    have hc : ∀ j : Fin 2, (MonoidChain.ofList [x, y] 2).1 j.castSucc j.succ = ![x, y] j := by
      intro j
      fin_cases j <;> simp [MonoidChain.ofList_apply]
    have h0 : orderedGamma.element (objMap ((orderedGamma M).map (SegalGamma.segalMorphism 2 0))
        (ofChain (MonoidChain.ofList [x, y] 2))) = x :=
      (element_segalMorphism _ 0).trans (hc 0)
    have h1' : orderedGamma.element (objMap ((orderedGamma M).map (SegalGamma.segalMorphism 2 1))
        (ofChain (MonoidChain.ofList [x, y] 2))) = y :=
      (element_segalMorphism _ 1).trans (hc 1)
    have hf : orderedGamma.element (objMap ((orderedGamma M).map foldMorphism)
        (ofChain (MonoidChain.ofList [x, y] 2))) = x * y :=
      (element_foldMorphism _).trans (congrArg₂ (· * ·) (hc 0) (hc 1))
    have he : orderedGamma.element (objMap ((orderedGamma M).map unitMorphism)
        (ofChain (MonoidChain.ofList [] 0))) = 1 := element_unitMorphism _
    refine ⟨orderedGamma.object y, ofChain (MonoidChain.ofList [x, y] 2),
      ofChain (MonoidChain.ofList [] 0), ?_, ?_, ?_⟩
    · rw [isEquivalentObj_orderedGamma_iff, h0, orderedGamma.element_object]
      exact ⟨le_rfl, le_rfl⟩
    · rw [isEquivalentObj_orderedGamma_iff, h1', orderedGamma.element_object]
      exact ⟨le_rfl, le_rfl⟩
    · rw [isEquivalentObj_orderedGamma_iff, hf, he]
      exact ⟨h1, h2⟩

/-- The invertible objects of a preordered commutative monoid are closed under the product:
with the unit object and the inverses, they form a group up to isomorphism. -/
theorem isInvertibleObj_orderedGamma_mul (x x' : M)
    (h : IsInvertibleObj (orderedGamma M) (orderedGamma.object x))
    (h' : IsInvertibleObj (orderedGamma M) (orderedGamma.object x')) :
    IsInvertibleObj (orderedGamma M) (orderedGamma.object (x * x')) := by
  obtain ⟨y, h1, h2⟩ := (isInvertibleObj_orderedGamma_iff x).1 h
  obtain ⟨y', h1', h2'⟩ := (isInvertibleObj_orderedGamma_iff x').1 h'
  refine (isInvertibleObj_orderedGamma_iff (x * x')).2 ⟨y * y', ?_, ?_⟩
  · rw [mul_mul_mul_comm]
    exact (mul_le_mul' h1 h1').trans (mul_one 1).le
  · rw [mul_mul_mul_comm]
    exact (mul_one 1).ge.trans (mul_le_mul' h2 h2')

/-- For a partial order the inverse is strict: the invertible objects are the units of the
monoid. -/
theorem isInvertibleObj_orderedGamma_iff_isUnit (M : Type u) [CommMonoid M] [PartialOrder M]
    [MulLeftMono M] (x : M) :
    IsInvertibleObj (orderedGamma M) (orderedGamma.object x) ↔ IsUnit x := by
  rw [isInvertibleObj_orderedGamma_iff]
  constructor
  · rintro ⟨y, h1, h2⟩
    exact IsUnit.of_mul_eq_one y (le_antisymm h1 h2)
  · intro h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    exact ⟨y, hy.le, hy.ge⟩

/-- In the integers under addition, with their order, every object is invertible. -/
theorem isInvertibleObj_orderedGamma_int (x : Multiplicative ℤ) :
    IsInvertibleObj (orderedGamma (Multiplicative ℤ)) (orderedGamma.object x) :=
  (isInvertibleObj_orderedGamma_iff_isUnit _ x).2 (Group.isUnit x)

/-- In the natural numbers under addition, with their order, the object `1` is not
invertible. -/
theorem not_isInvertibleObj_orderedGamma_nat_one :
    ¬ IsInvertibleObj (orderedGamma (Multiplicative ℕ))
      (orderedGamma.object (Multiplicative.ofAdd 1)) := by
  rw [isInvertibleObj_orderedGamma_iff_isUnit]
  intro h
  obtain ⟨y, hy⟩ := h.exists_right_inv
  have h1 : 1 + y.toAdd = 0 := congrArg Multiplicative.toAdd hy
  omega

/-- An invertible object of the functor of a preordered commutative monoid is fully
dualizable: its inverse is a dual. -/
theorem isFullyDualizable_of_isInvertibleObj_orderedGamma (x : M)
    (h : IsInvertibleObj (orderedGamma M) (orderedGamma.object x)) :
    IsFullyDualizable (orderedGamma M) (orderedGamma.object x) := by
  obtain ⟨y, h1, h2⟩ := (isInvertibleObj_orderedGamma_iff x).1 h
  exact (isFullyDualizable_orderedGamma_iff M x).2 ⟨y, h2, h1⟩

/-! ### Symmetric monoidal functors -/

/-- A natural transformation of functors from `Γ` commutes with the maps induced on objects
by the morphisms of `Γ`. -/
theorem objMap_app_map {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B)
    {a b : SegalGamma} (f : a ⟶ b) (p : (A.obj a).Obj) :
    objMap (B.map f) (objMap (F.app a) p) = objMap (F.app b) (objMap (A.map f) p) := by
  change objMap (F.app a ≫ B.map f) p = objMap (A.map f ≫ F.app b) p
  rw [F.naturality]

/-- A natural transformation of functors from `Γ`, a symmetric monoidal functor, carries
invertible objects to invertible objects. -/
theorem isInvertibleObj_objMap_app {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B)
    {x : (A.obj (1 : ℕ)).Obj} (h : IsInvertibleObj A x) :
    IsInvertibleObj B (objMap (F.app (1 : ℕ)) x) := by
  obtain ⟨y, p, e, h0, h1, hf⟩ := h
  refine ⟨objMap (F.app (1 : ℕ)) y, objMap (F.app (2 : ℕ)) p, objMap (F.app (0 : ℕ)) e,
    ?_, ?_, ?_⟩
  · rw [objMap_app_map]
    exact h0.map (F.app (1 : ℕ))
  · rw [objMap_app_map]
    exact h1.map (F.app (1 : ℕ))
  · rw [objMap_app_map, objMap_app_map]
    exact hf.map (F.app (1 : ℕ))

/-! ### The link with invertible objects of a monoidal category -/

/-- The notion agrees with `TensorCat.IsInvertible`, the invertible objects of a monoidal
category, on their common example: an element of a commutative monoid `M` is an invertible
object of the `Γ`-object of `M` exactly when it is an invertible object of the discrete
monoidal category of `M`, whose objects are the elements of `M` and whose tensor product is
the operation of `M`. -/
theorem isInvertibleObj_monoidGamma_iff_isInvertible_discrete (n : ℕ) (M : Type u)
    [AddCommMonoid M] (x : Fin 1 → M) :
    IsInvertibleObj (monoidGamma n M) x ↔
      TensorCat.IsInvertible (Discrete.mk (Multiplicative.ofAdd (x 0))) := by
  rw [isInvertibleObj_monoidGamma_iff, TensorCat.isInvertible_discrete_iff]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_neg
    exact IsUnit.of_mul_eq_one (Multiplicative.ofAdd b) (congrArg Multiplicative.ofAdd hb)
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    exact IsAddUnit.of_add_eq_zero b.toAdd (congrArg Multiplicative.toAdd hb)

/-! ### The 3-category of finite tensor categories -/

/-- In every presentation of a functor from `Γ` as the symmetric monoidal 3-category of
finite tensor categories, the category of finite-dimensional vector spaces is an invertible
object. -/
theorem isInvertibleObj_obj_vect {k : Type u} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} (P : TCPresentation k A) :
    IsInvertibleObj A (P.obj (FinTensorCat.vect k)) :=
  isInvertibleObj_of_isUnitObj A P.obj_vect.2

/-! ### The Morita 4-category of braided tensor categories -/

/-- In every presentation of a functor from `Γ` as the Morita 4-category of braided tensor
categories, or as a sub-4-category of it, the category of vector spaces is an invertible
object. -/
theorem isInvertibleObj_obj_vect_brTens {k : Type u} [Field k] {S : PrTensor.SubBrTens k}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : PrTensor.BrTensPresentation S A) :
    IsInvertibleObj A (P.obj ⟨PrTensor.BrTensCat.vect k, S.obj_vect⟩) :=
  isInvertibleObj_of_isUnitObj A P.obj_vect.2

/-! ### Vector spaces: the invertible objects are the lines -/

/-- In the symmetric monoidal category of vector spaces over a field an object is invertible
exactly when its vector space has dimension one. -/
theorem isInvertibleObj_vectGamma_iff (K : Type u) [Field K]
    (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    IsInvertibleObj (vectGamma K) x ↔ Module.finrank K (vectGamma.space K x) = 1 :=
  Checks.InvertibleTheories.isInvertibleObj_vectGamma_iff K x

/-- The plane is not invertible in the category of rational vector spaces, although it has a
dual, being finite-dimensional. -/
theorem not_isInvertibleObj_vectGamma_plane :
    ¬ IsInvertibleObj (vectGamma ℚ) (vectGamma.object ℚ (ModuleCat.of ℚ (Fin 2 → ℚ))) :=
  (Checks.InvertibleTheories.isFullyDualizable_and_not_isInvertibleObj_vectGamma_object ℚ _
    (by simp)).2

/-! ### Numbers up to parity: an inverse that is not strict -/

/-- Among the natural numbers up to parity the object `1` is invertible, with itself as an
inverse up to isomorphism: the sum `1 + 1 = 2` is isomorphic to the unit `0`. The inverse is
not strict, no sum `1 + y` being `0`, and `1` is not a unit object. -/
theorem isInvertibleObj_orderedGamma_parityNat_one :
    IsInvertibleObj (orderedGamma ParityNat) (orderedGamma.object ⟨1⟩) ∧
      (∀ y : ParityNat, (⟨1⟩ : ParityNat) * y ≠ 1) ∧
        ¬ IsUnitObj (orderedGamma ParityNat) (orderedGamma.object ⟨1⟩) := by
  refine ⟨(isInvertibleObj_orderedGamma_iff _).2 ⟨⟨1⟩, rfl, rfl⟩, ?_, ?_⟩
  · intro y hy
    have h : 1 + y.val = 0 := congrArg ParityNat.val hy
    omega
  · rintro ⟨-, e, he⟩
    have h := ((isEquivalentObj_orderedGamma_iff _ _).1 he).1
    rw [show SegalGamma.unitHom (1 : ℕ) = unitMorphism from SegalGamma.hom_zero_ext _ _,
      element_unitMorphism, orderedGamma.element_object] at h
    exact absurd (show (0 : ℕ) % 2 = 1 % 2 from h) (by decide)

end InvertibleObjSanity

end HigherCat
