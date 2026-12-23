import Canon.HigherCat.InvertibleTheory
import Canon.Bordism.Higher.Framed
import Canon.CobordismProgram.InvertibleTheories.Witnesses.PicardFactor
import Canon.HigherCat.InvertibleObj.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.Bordism.Higher.EulerClosedValue
import Canon.Lemmas.Bordism.Higher.PointCountTheory
import Canon.Lemmas.Bordism.Higher.UnitSphereTangent
import Canon.Lemmas.HigherCat.BarGammaInvertible
import Canon.Lemmas.HigherCat.CocycleGamma
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.GammaMonoidZero
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.OrderedGammaInvertible
import Canon.Lemmas.HigherCat.OrderedGammaLast
import Canon.Lemmas.HigherCat.ParityNat
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete
import Canon.Lemmas.ShortProofs.HigherFusion.SignedPointCount

/-!
# Tests for invertible field theories

* The simplicial space of `j`-morphisms: its levels, and its value on a simplicial space with
  one direction and on a constant n-uple simplicial space.
* A strict theory, the object of a natural transformation `F`, is invertible exactly when `F`
  sends the objects to invertible objects and the `j`-morphisms to invertible `j`-morphisms.
  With no direction only the objects count.  The values of an invertible theory at objects are
  invertible objects.
* A target all of whose objects and morphisms are invertible receives only invertible theories,
  and the identity theory of a target is invertible exactly when the target is of this kind.
  Invertible theories stay invertible after a symmetric monoidal functor of the targets and
  after restriction along one of the sources.
* A theory with values in a symmetric monoidal `(∞, n)`-category is invertible exactly when it
  factors through the maximal Picard subgroupoid.
* Commutative monoids, with only identity morphisms, in any number of directions: every theory
  with values in an abelian group is invertible, whatever its source; the theory of a
  homomorphism `f` is invertible exactly when the values of `f` have additive inverses, so the
  inclusion of the natural numbers in the integers is invertible and the identity theory of
  the natural numbers is not.
* Preordered commutative monoids, with one direction: the identity theory is invertible exactly
  when every element has an inverse up to isomorphism and every inequality can be reversed.
  For the integers with their order every object is invertible and the theory is not, because
  of the morphism `0 ≤ 1`; for the natural numbers up to parity it is invertible, with objects
  that are not units and morphisms that are not identities.
* Two directions: for the integers with their order and only identity 2-morphisms, every
  object is invertible and every `j`-morphism with `j ≥ 2` is invertible, but the identity
  theory is not invertible, because of the 1-morphism `0 ≤ 1`: the morphisms below the top
  dimension count.
* Two directions, the 2-morphisms: with the order of the integers placed in the second
  direction, the objects and the 1-morphisms are invertible and the identity theory is not,
  because of the 2-morphism `0 ≤ 1`.  The double delooping of a commutative monoid `A`, the
  symmetric monoidal 2-category with one object, one 1-morphism and the elements of `A` as
  2-morphisms, has an invertible identity theory exactly when `A` is a group: that of the
  natural numbers is not invertible, that of the integers is, and every theory with values in
  the double delooping of a group is invertible.
* Theories on bordism categories: the trivial theory on the framed bordisms of dimension `n`,
  which sends every bordism to the unit, is invertible, with values in the integers and also
  with values in the natural numbers, where not every object is invertible.  On the framed
  bordisms of dimension zero, the theory that sends `k` points to `k • c` has the value `c` at
  the point and is invertible exactly when `c` has an additive inverse: counting points in the
  integers is a non-trivial invertible theory, counting them in the natural numbers is not
  invertible.  The Euler theory of a complex number `z` in this dimension, which sends a
  manifold of Euler characteristic `k` to `z ^ k`, is invertible exactly when `z ≠ 0`.
* Theories on bordisms of positive dimension: the theory of framed 1-dimensional bordisms with a
  line at the positive point and the inverse line at the negative one is invertible.  So is, in
  every dimension, the Euler theory of a non-zero complex number `z`, whose value at a closed
  manifold is `z` to its Euler characteristic, and `z ^ 2` at the sphere.  The theory of framed
  surfaces that records which pieces have points is not invertible: its value at the point is an
  object `Z` with `Z ⊗ Z = Z` that is not the unit.
-/

namespace HigherCat

namespace InvertibleTheorySanity

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace TensorCat MonoidalCategory

universe u

variable {n : ℕ}

/-! ### The simplicial space of `j`-morphisms -/

/-- The level `a` of the simplicial space of `j`-morphisms of `X` is the level of `X` at the
multi-index `(1, …, 1, a, 0, …, 0)`. -/
theorem cellLine_obj (j : ℕ) (X : NUpleSimplicialSpace.{u} n) (a : SimplexCategory) :
    (X.cellLine j).obj (op a) = X.obj (op ((cellIndexFunctor j n).obj (a, ⦋0⦌))) :=
  rfl

/-- The multi-index `(1, …, 1, a, 0, …, 0)` of the `j`-morphisms has the entry `1` at the
places before the `j`-th, the entry `a` at the `j`-th place and `0` afterwards. -/
theorem cellIndexFunctor_obj_apply (j : ℕ) (a : SimplexCategory) (i : Fin n) :
    (cellIndexFunctor j n).obj (a, ⦋0⦌) i =
      if (i : ℕ) + 1 < j then ⦋1⦌ else if (i : ℕ) + 1 = j then a else ⦋0⦌ := by
  change (Functor.pi' _).obj (a, ⦋0⦌) i = _
  rw [Functor.pi'_obj]
  split_ifs <;> rfl

/-- With one direction, the simplicial space of 1-morphisms of a simplicial space is the
simplicial space itself. -/
theorem cellLine_ofSimplicial (X : SimplicialObject SSet.{u}) :
    (ofSimplicial.obj X).cellLine 1 = X :=
  rfl

/-- In a constant n-uple simplicial space the simplicial spaces of `j`-morphisms are
constant. -/
theorem cellLine_const (j : ℕ) (K : SSet.{u}) :
    (NUpleSimplicialSpace.const n K).cellLine j = (Functor.const _).obj K :=
  rfl

/-- A map of n-uple simplicial spaces induces a map of their simplicial spaces of
`j`-morphisms. -/
def cellLineMap (j : ℕ) {X X' : NUpleSimplicialSpace.{u} n} (φ : X ⟶ X') :
    X.cellLine j ⟶ X'.cellLine j where
  app a := φ.app (op ((cellIndexFunctor j n).obj (a.unop, ⦋0⦌)))
  naturality _ _ _ := φ.naturality _

/-! ### Strict theories, objects, and the absence of directions -/

/-- The object of a natural transformation `F` is invertible exactly when `F` sends every
object to an invertible object and every `j`-morphism to an invertible `j`-morphism. -/
theorem isInvertibleTheory_ofNatTrans_iff {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : A ⟶ B) :
    symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans F) ↔
      (∀ x : (A.obj (1 : ℕ)).Obj, IsInvertibleObj B (objMap (F.app (1 : ℕ)) x)) ∧
        ∀ j : ℕ, 0 < j → j ≤ n → ∀ f : ((((A.obj (1 : ℕ)).cellLine j) _⦋1⦌) _⦋0⦌),
          IsInvertible ((B.obj (1 : ℕ)).cellLine j)
            (((cellLineMap j (F.app (1 : ℕ))).app (op ⦋1⦌)).app (op ⦋0⦌) f) := by
  refine and_congr (forall_congr' fun x => ?_) (forall_congr' fun j => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun f => ?_)
  · exact iff_of_eq (congrArg (IsInvertibleObj B) (MonoidalFunSanity.evalAt_ofNatTrans F _ x))
  · exact iff_of_eq (congrArg (IsInvertible _) (MonoidalFunSanity.evalAt_ofNatTrans F _ f))

/-- The value of an invertible theory at every object, taken with the evaluation functor on
objects, is an invertible object of the target. -/
theorem isInvertibleObj_evalObj {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {Z : (symmMonoidalFun A B).Obj} (h : symmMonoidalFun.IsInvertibleTheory Z)
    (x : (A.obj (1 : ℕ)).Obj) :
    IsInvertibleObj B ((symmMonoidalFun.evalObj B x).app (op ⦋0⦌) Z) := by
  rw [MonoidalFunSanity.evalObj_eq_evalAt]
  exact h.1 x

/-- With no direction there are no morphisms to invert: a theory is invertible exactly when
its values at the objects are invertible objects. -/
theorem isInvertibleTheory_zero_iff {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0}
    (Z : (symmMonoidalFun A B).Obj) :
    symmMonoidalFun.IsInvertibleTheory Z ↔ ∀ x : (A.obj (1 : ℕ)).Obj,
      IsInvertibleObj B ((symmMonoidalFun.evalObj B x).app (op ⦋0⦌) Z) := by
  refine ⟨fun h x => isInvertibleObj_evalObj h x, fun h => ⟨fun x => ?_, fun j hj hj0 => ?_⟩⟩
  · have hx := h x
    rwa [MonoidalFunSanity.evalObj_eq_evalAt] at hx
  · exact absurd hj (Nat.not_lt.2 hj0)

/-! ### Targets in which everything is invertible -/

/-- A target all of whose objects are invertible and all of whose `j`-morphisms are invertible
receives only invertible theories. -/
theorem isInvertibleTheory_of_forall {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hobj : ∀ y : (B.obj (1 : ℕ)).Obj, IsInvertibleObj B y)
    (hmor : ∀ j : ℕ, 0 < j → j ≤ n → ∀ e : (((B.obj (1 : ℕ)).cellLine j) _⦋1⦌) _⦋0⦌,
      IsInvertible ((B.obj (1 : ℕ)).cellLine j) e)
    (Z : (symmMonoidalFun A B).Obj) : symmMonoidalFun.IsInvertibleTheory Z :=
  ⟨fun _ => hobj _, fun j hj hjn _ => hmor j hj hjn _⟩

/-- The identity theory of `B` is invertible exactly when every object of `B` is invertible
and every `j`-morphism of `B⟨1⟩` is invertible. -/
theorem isInvertibleTheory_id_iff (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans (𝟙 B)) ↔
      (∀ y : (B.obj (1 : ℕ)).Obj, IsInvertibleObj B y) ∧
        ∀ j : ℕ, 0 < j → j ≤ n → ∀ e : (((B.obj (1 : ℕ)).cellLine j) _⦋1⦌) _⦋0⦌,
          IsInvertible ((B.obj (1 : ℕ)).cellLine j) e :=
  isInvertibleTheory_ofNatTrans_iff (𝟙 B)

/-- An invertible theory followed by a natural transformation of the targets, a symmetric
monoidal functor, is invertible. -/
theorem isInvertibleTheory_postcomp {A B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (G : B ⟶ B') {Z : (symmMonoidalFun A B).Obj} (h : symmMonoidalFun.IsInvertibleTheory Z) :
    symmMonoidalFun.IsInvertibleTheory
      (((coherentNat.postcomp _ (Functor.uncurry.map G) :
        (symmMonoidalFun A B).core ⟶ (symmMonoidalFun A B').core).app (op ⦋0⦌) Z :
          (symmMonoidalFun A B').Obj)) := by
  have key : ∀ (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌),
      (symmMonoidalFun.evalAt B' k p).app (op ⦋0⦌)
        ((coherentNat.postcomp _ (Functor.uncurry.map G) :
          (symmMonoidalFun A B).core ⟶ (symmMonoidalFun A B').core).app (op ⦋0⦌) Z) =
        ((G.app (1 : ℕ)).app k).app (op ⦋0⦌) ((symmMonoidalFun.evalAt B k p).app (op ⦋0⦌) Z) :=
    fun k p => congrArg (fun t => t.app (op ⦋0⦌) Z) (MonoidalFunSanity.postcomp_evalAt G k p)
  refine ⟨fun x => ?_, fun j hj hjn f => ?_⟩
  change IsInvertibleObj B' ((symmMonoidalFun.evalAt B' (op (zeroIndex n)) x).app (op ⦋0⦌) _)
  · rw [key]
    exact InvertibleObjSanity.isInvertibleObj_objMap_app G (h.1 x)
  · exact (congrArg (IsInvertible _) (key _ f)).mpr
      ((h.2 j hj hjn f).map (cellLineMap j (G.app (1 : ℕ))))

/-- An invertible strict theory stays invertible after a natural transformation of the targets. -/
theorem isInvertibleTheory_ofNatTrans_comp {A B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {F : A ⟶ B} (h : symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans F))
    (G : B ⟶ B') : symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans (F ≫ G)) := by
  rw [isInvertibleTheory_ofNatTrans_iff] at h ⊢
  exact ⟨fun x => InvertibleObjSanity.isInvertibleObj_objMap_app G (h.1 x),
    fun j hj hjn f => (h.2 j hj hjn f).map (cellLineMap j (G.app (1 : ℕ)))⟩

/-- The restriction of an invertible theory along a natural transformation of the sources is
invertible. -/
theorem isInvertibleTheory_precomp {A A' B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (α : A' ⟶ A) {Z : (symmMonoidalFun A B).Obj} (h : symmMonoidalFun.IsInvertibleTheory Z) :
    symmMonoidalFun.IsInvertibleTheory
      (((coherentNat.precomp (Functor.uncurry.map α ▷ _) _ :
        (symmMonoidalFun A B).core ⟶ (symmMonoidalFun A' B).core).app (op ⦋0⦌) Z :
          (symmMonoidalFun A' B).Obj)) := by
  have key : ∀ (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A'.obj (1 : ℕ)).obj k) _⦋0⦌),
      (symmMonoidalFun.evalAt B k p).app (op ⦋0⦌)
        ((coherentNat.precomp (Functor.uncurry.map α ▷ _) _ :
          (symmMonoidalFun A B).core ⟶ (symmMonoidalFun A' B).core).app (op ⦋0⦌) Z) =
        (symmMonoidalFun.evalAt B k (((α.app (1 : ℕ)).app k).app (op ⦋0⦌) p)).app (op ⦋0⦌) Z :=
    fun k p => congrArg (fun t => t.app (op ⦋0⦌) Z) (MonoidalFunSanity.precomp_evalAt α k p)
  refine ⟨fun x => ?_, fun j hj hjn f => ?_⟩
  change IsInvertibleObj B ((symmMonoidalFun.evalAt B (op (zeroIndex n)) x).app (op ⦋0⦌) _)
  · rw [key]
    exact h.1 _
  · exact (congrArg (IsInvertible _) (key _ f)).mpr (h.2 j hj hjn _)

/-! ### Theories with values in the maximal Picard subgroupoid -/

/-- For a symmetric monoidal `(∞, n)`-category `C`, a theory with values in `C` is invertible
exactly when it factors through the maximal Picard subgroupoid of `C`, the largest part of `C` in
which all objects and all morphisms are invertible. -/
theorem isInvertibleTheory_iff_exists_postcomp_inclusion
    {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun A C).Obj) :
    symmMonoidalFun.IsInvertibleTheory Z ↔ ∃ W : (symmMonoidalFun A (picardSubgroupoid C)).Obj,
      (coherentNat.postcomp _ (Functor.uncurry.map (picardSubgroupoid.inclusion C)) :
        (symmMonoidalFun A (picardSubgroupoid C)).core ⟶ (symmMonoidalFun A C).core).app
          (op ⦋0⦌) W = Z := by
  refine Iff.trans ?_ (CobordismProgram.mem_range_postcomp_inclusion_iff hC (q := ⦋0⦌) Z).symm
  have h : (symmMonoidalFun A C).core.map (𝟙 (op ⦋0⦌)) Z = Z := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun hZ v => ?_, fun hZ => (congrArg symmMonoidalFun.IsInvertibleTheory h).mp (hZ (𝟙 _))⟩
  obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
  exact (congrArg symmMonoidalFun.IsInvertibleTheory h).mpr hZ

/-! ### Commutative monoids, in any number of directions -/

section Monoid

variable (M : Type u) [AddCommMonoid M]

/-- In the `Γ`-object of a commutative monoid, which has only identity morphisms, every
`j`-morphism is invertible. -/
theorem isInvertible_cellLine_gammaConst (j : ℕ)
    (e : (((((gammaConst n).obj (AddCommMonCat.of M)).obj (1 : ℕ)).cellLine j) _⦋1⦌) _⦋0⦌) :
    IsInvertible ((((gammaConst n).obj (AddCommMonCat.of M)).obj (1 : ℕ)).cellLine j) e :=
  isInvertible_degenerate ((Functor.const _).obj (discrete.obj (Fin 1 → M))) e

/-- An object of the `Γ`-object of a commutative monoid is invertible exactly when its element
has an additive inverse. -/
theorem isInvertibleObj_gammaConst_iff
    (x : (((gammaConst n).obj (AddCommMonCat.of M)).obj (1 : ℕ)).Obj) :
    IsInvertibleObj ((gammaConst n).obj (AddCommMonCat.of M)) x ↔
      IsAddUnit (gammaConst.toElement x) := by
  constructor
  · rintro ⟨y, p, e, h0, -, hf⟩
    have h0' := eq_of_isEquivalentObj_const_discrete (S := Fin 1 → M) h0
    have hf' := eq_of_isEquivalentObj_const_discrete (S := Fin 1 → M) hf
    have p0 : (show Fin 2 → M from p) 0 = gammaConst.toElement x :=
      congrFun ((gammaConst_map_segalMorphism 2 0 p _ _).symm.trans h0') 0
    have pf : (show Fin 2 → M from p) 0 + (show Fin 2 → M from p) 1 = 0 :=
      congrFun ((gammaConst_map_fold p _ _).symm.trans
        (hf'.trans (gammaConst_map_fromZero e _ _))) 0
    rw [p0] at pf
    exact IsAddUnit.of_add_eq_zero _ pf
  · intro hx
    obtain ⟨b, hb⟩ := hx.exists_neg
    have h0 : objMap (((gammaConst n).obj (AddCommMonCat.of M)).map
        (SegalGamma.segalMorphism 2 0)) (![gammaConst.toElement x, b] : Fin 2 → M) = x :=
      (gammaConst_map_segalMorphism 2 0 _ _ _).trans
        (funext fun i => congrArg x (Subsingleton.elim 0 i))
    have hf : objMap (((gammaConst n).obj (AddCommMonCat.of M)).map foldMorphism)
        (![gammaConst.toElement x, b] : Fin 2 → M) =
          objMap (((gammaConst n).obj (AddCommMonCat.of M)).map unitMorphism)
            (Fin.elim0 : Fin 0 → M) :=
      (gammaConst_map_fold _ _ _).trans
        ((funext fun _ => hb).trans (gammaConst_map_fromZero _ _ _).symm)
    refine ⟨_, (![gammaConst.toElement x, b] : Fin 2 → M), (Fin.elim0 : Fin 0 → M), ?_,
      IsEquivalentObj.refl _ _, ?_⟩
    · rw [h0]
      exact IsEquivalentObj.refl _ _
    · rw [hf]
      exact IsEquivalentObj.refl _ _

/-- Every theory with values in the `Γ`-object of an abelian group is invertible, whatever its
source: all the objects of the target are invertible and all its morphisms are identities. -/
theorem isInvertibleTheory_gammaConst_of_addCommGroup (n : ℕ) (G : Type u) [AddCommGroup G]
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (Z : (symmMonoidalFun A ((gammaConst n).obj (AddCommMonCat.of G))).Obj) :
    symmMonoidalFun.IsInvertibleTheory Z :=
  isInvertibleTheory_of_forall
    (fun y => (isInvertibleObj_gammaConst_iff G y).2 (AddGroup.isAddUnit _))
    (fun j _ _ e => isInvertible_cellLine_gammaConst G j e) Z

/-- The theory of a homomorphism `f` of commutative monoids is invertible exactly when every
value of `f` has an additive inverse: when `f` takes its values in the group of units. -/
theorem isInvertibleTheory_gammaConst_map_iff {N : Type u} [AddCommMonoid N] (f : M →+ N) :
    symmMonoidalFun.IsInvertibleTheory
        (symmMonoidalFun.ofNatTrans ((gammaConst n).map (AddCommMonCat.ofHom f))) ↔
      ∀ a : M, IsAddUnit (f a) := by
  rw [isInvertibleTheory_ofNatTrans_iff]
  constructor
  · intro h a
    exact (isInvertibleObj_gammaConst_iff N _).1 (h.1 (gammaConst.ofElement n _ a))
  · intro h
    exact ⟨fun x => (isInvertibleObj_gammaConst_iff N _).2 (h (gammaConst.toElement x)),
      fun j _ _ _ => isInvertible_cellLine_gammaConst N j _⟩

/-- The identity theory of the natural numbers under addition is not invertible: the object
`1` has no inverse, although every morphism is an identity. -/
theorem not_isInvertibleTheory_id_gammaConst_nat (n : ℕ) :
    ¬ symmMonoidalFun.IsInvertibleTheory
      (symmMonoidalFun.ofNatTrans (𝟙 ((gammaConst n).obj (AddCommMonCat.of ℕ)))) := by
  intro h
  have h1 := (isInvertibleObj_gammaConst_iff ℕ _).1
    (((isInvertibleTheory_id_iff _).1 h).1 (gammaConst.ofElement n _ (1 : ℕ)))
  obtain ⟨b, hb⟩ := h1.exists_neg
  have hb' : 1 + b = 0 := hb
  omega

/-- The theory of the inclusion of the natural numbers in the integers is invertible, although
the objects of its source are not invertible: the condition is on the values. -/
theorem isInvertibleTheory_gammaConst_natCast (n : ℕ) :
    symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans
      ((gammaConst n).map (AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ)))) :=
  isInvertibleTheory_gammaConst_of_addCommGroup n ℤ _ _

end Monoid

/-! ### Preordered commutative monoids, with one direction -/

section Ordered

/-- An arrow of the nerve of a preorder, an inequality `a ≤ b`, is invertible exactly when
`b ≤ a`. -/
theorem isInvertible_orderSpace_iff {P : Type u} [Preorder P] (e : (orderNerve P) _⦋1⦌) :
    IsInvertible (orderSpace P) e ↔
      (show Fin 2 →o P from e) 1 ≤ (show Fin 2 →o P from e) 0 := by
  rw [← HoArrow.isIso_ofEdge_iff, HoArrow.isIso_iff_hi_le_lo]
  rfl

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- A preordered commutative monoid `M` is a symmetric monoidal category with a morphism from
`x` to `y` exactly when `x ≤ y`.  Its identity theory is invertible exactly when every element
has an inverse up to isomorphism and every inequality can be reversed: when the category is a
groupoid whose isomorphism classes form a group. -/
theorem isInvertibleTheory_id_orderedGamma_iff :
    symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans (𝟙 (orderedGamma M))) ↔
      (∀ x : M, ∃ y : M, x * y ≤ 1 ∧ 1 ≤ x * y) ∧ ∀ x y : M, x ≤ y → y ≤ x := by
  rw [isInvertibleTheory_id_iff]
  refine and_congr ⟨fun h x => ?_, fun h c => ?_⟩ ⟨fun h x y hxy => ?_, fun h j hj hj1 e => ?_⟩
  · exact (InvertibleObjSanity.isInvertibleObj_orderedGamma_iff x).1 (h _)
  · rw [← orderedGamma.object_element c]
    exact (InvertibleObjSanity.isInvertibleObj_orderedGamma_iff _).2 (h _)
  · have hle : MonoidChain.ofList [x] 1 ≤ MonoidChain.ofList [y] 1 := by
      rw [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry]
      exact hxy
    have h1 : MonoidChain.ofList [y] 1 ≤ MonoidChain.ofList [x] 1 :=
      (isInvertible_orderSpace_iff (P := MonoidChain M 1)
        (orderNerve.edge _ _ hle)).1 (h 1 Nat.one_pos le_rfl _)
    rwa [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry,
      MonoidChain.ofList_one_entry] at h1
  · obtain rfl : j = 1 := le_antisymm hj1 hj
    refine (isInvertible_orderSpace_iff (P := MonoidChain M 1) e).2
      ((MonoidChain.le_iff_one _ _).2 (h _ _ ?_))
    exact (MonoidChain.le_iff_one _ _).1
      ((show Fin 2 →o MonoidChain M 1 from e).monotone (Fin.zero_le 1))

/-- The identity theory of the integers under addition, with their order, is not invertible:
the morphism `0 ≤ 1` is not invertible. -/
theorem not_isInvertibleTheory_id_orderedGamma_int :
    ¬ symmMonoidalFun.IsInvertibleTheory
      (symmMonoidalFun.ofNatTrans (𝟙 (orderedGamma (Multiplicative ℤ)))) := by
  intro h
  have h1 := ((isInvertibleTheory_id_orderedGamma_iff _).1 h).2 (Multiplicative.ofAdd 0)
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd_le.2 zero_le_one)
  exact absurd (Multiplicative.ofAdd_le.1 h1) (by decide)

/-- In the integers under addition, with their order, every object is invertible: the theory
fails to be invertible through its values on morphisms only. -/
theorem isInvertibleObj_evalAt_id_orderedGamma_int
    (x : ((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)).Obj) :
    IsInvertibleObj (orderedGamma (Multiplicative ℤ))
      ((symmMonoidalFun.evalAt (orderedGamma (Multiplicative ℤ)) (op (zeroIndex 1)) x).app
        (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 (orderedGamma (Multiplicative ℤ))))) := by
  rw [MonoidalFunSanity.evalAt_ofNatTrans_id, ← orderedGamma.object_element x]
  exact isInvertibleObj_orderedGamma_of_mul_eq_one (mul_inv_cancel _)

/-- The identity theory of the natural numbers up to parity is invertible, although the object
`1` is not a unit object and the morphism from `0` to `2` is not an identity. -/
theorem isInvertibleTheory_id_orderedGamma_parityNat :
    symmMonoidalFun.IsInvertibleTheory
        (symmMonoidalFun.ofNatTrans (𝟙 (orderedGamma ParityNat))) ∧
      ¬ IsUnitObj (orderedGamma ParityNat) (orderedGamma.object ⟨1⟩) ∧
        (⟨0⟩ : ParityNat) ≤ ⟨2⟩ ∧ (⟨0⟩ : ParityNat) ≠ ⟨2⟩ := by
  refine ⟨(isInvertibleTheory_id_orderedGamma_iff _).2 ⟨fun x => ⟨x, ?_, ?_⟩, fun x y h => ?_⟩,
    InvertibleObjSanity.isInvertibleObj_orderedGamma_parityNat_one.2.2, rfl, fun h => ?_⟩
  · show (x.val + x.val) % 2 = 0 % 2
    omega
  · show 0 % 2 = (x.val + x.val) % 2
    omega
  · exact Eq.symm h
  · exact absurd (congrArg ParityNat.val h) (by decide)

end Ordered

/-! ### Two directions: morphisms below the top dimension -/

section Extension

/-- In two directions, the 1-morphisms of the functor of a preordered commutative monoid with
only identity 2-morphisms are the inequalities of the monoid. -/
theorem cellLine_one_orderedGammaExt (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M] :
    ((orderedGammaExt M).obj (1 : ℕ)).cellLine 1 = orderSpace (MonoidChain M 1) :=
  rfl

/-- The integers under addition, with their order and only identity 2-morphisms: every object
is invertible and every `j`-morphism with `j ≥ 2` is invertible. -/
theorem isInvertibleObj_and_isInvertible_orderedGammaExt_int :
    (∀ x : ((orderedGammaExt (Multiplicative ℤ)).obj (1 : ℕ)).Obj,
        IsInvertibleObj (orderedGammaExt (Multiplicative ℤ)) x) ∧
      ∀ j : ℕ, 2 ≤ j →
        ∀ e : ((((orderedGammaExt (Multiplicative ℤ)).obj (1 : ℕ)).cellLine j) _⦋1⦌) _⦋0⦌,
          IsInvertible (((orderedGammaExt (Multiplicative ℤ)).obj (1 : ℕ)).cellLine j) e := by
  refine ⟨fun x => ?_, fun j hj e => isInvertible_cells_orderedGammaExt _ j hj e⟩
  have hx : orderedGamma.object (orderedGamma.element
      (show ((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)).Obj from x)) = x :=
    orderedGamma.object_element _
  rw [← hx]
  exact isInvertibleObj_orderedGammaExt_of_mul_eq_one (mul_inv_cancel _)

/-- The identity theory of the integers under addition, with their order and only identity
2-morphisms, is not invertible: the 1-morphism `0 ≤ 1` is not invertible, although the
objects and the 2-morphisms are.  The morphisms of every dimension count, not only those of
the top dimension. -/
theorem not_isInvertibleTheory_id_orderedGammaExt_int :
    ¬ symmMonoidalFun.IsInvertibleTheory
      (symmMonoidalFun.ofNatTrans (𝟙 (orderedGammaExt (Multiplicative ℤ)))) := by
  intro h
  have hle : MonoidChain.ofList [Multiplicative.ofAdd (0 : ℤ)] 1 ≤
      MonoidChain.ofList [Multiplicative.ofAdd (1 : ℤ)] 1 := by
    rw [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry]
    exact Multiplicative.ofAdd_le.2 zero_le_one
  have h1 : MonoidChain.ofList [Multiplicative.ofAdd (1 : ℤ)] 1 ≤
      MonoidChain.ofList [Multiplicative.ofAdd (0 : ℤ)] 1 :=
    (isInvertible_orderSpace_iff (P := MonoidChain (Multiplicative ℤ) 1)
      (orderNerve.edge _ _ hle)).1
        (((isInvertibleTheory_id_iff _).1 h).2 1 Nat.one_pos (by decide) _)
  rw [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry] at h1
  exact absurd (Multiplicative.ofAdd_le.1 h1) (by decide)

end Extension

/-! ### Two directions: the 2-morphisms -/

section Last

/-- With the order of a preordered commutative monoid placed in the second of two directions,
the 2-morphisms are the inequalities of the monoid: the simplicial space in which they are
composed, with the multi-indices `(1, •)`, is the nerve of the order. -/
theorem cellLine_two_orderedGammaLast (M : Type u) [CommMonoid M] [Preorder M]
    [MulLeftMono M] :
    ((orderedGammaLast M).obj (1 : ℕ)).cellLine 2 = orderSpace (MonoidChain M 1) :=
  rfl

/-- The integers under addition, with their order in the second direction: every object is
invertible and every 1-morphism is invertible. -/
theorem isInvertibleObj_and_isInvertible_orderedGammaLast_int :
    (∀ x : ((orderedGammaLast (Multiplicative ℤ)).obj (1 : ℕ)).Obj,
        IsInvertibleObj (orderedGammaLast (Multiplicative ℤ)) x) ∧
      ∀ e : ((((orderedGammaLast (Multiplicative ℤ)).obj (1 : ℕ)).cellLine 1) _⦋1⦌) _⦋0⦌,
        IsInvertible (((orderedGammaLast (Multiplicative ℤ)).obj (1 : ℕ)).cellLine 1) e := by
  refine ⟨fun x => ?_, fun e => isInvertible_cells_one_orderedGammaLast _ e⟩
  have hx : orderedGamma.object (orderedGamma.element
      (show ((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)).Obj from x)) = x :=
    orderedGamma.object_element _
  rw [← hx]
  exact isInvertibleObj_orderedGammaLast_of_mul_eq_one (mul_inv_cancel _)

/-- The identity theory of the integers under addition, with their order in the second
direction, is not invertible: the 2-morphism `0 ≤ 1` is not invertible, although the objects
and the 1-morphisms are.  The 2-morphisms count, and they are the arrows at the multi-indices
`(1, •)`. -/
theorem not_isInvertibleTheory_id_orderedGammaLast_int :
    ¬ symmMonoidalFun.IsInvertibleTheory
      (symmMonoidalFun.ofNatTrans (𝟙 (orderedGammaLast (Multiplicative ℤ)))) := by
  intro h
  have hle : MonoidChain.ofList [Multiplicative.ofAdd (0 : ℤ)] 1 ≤
      MonoidChain.ofList [Multiplicative.ofAdd (1 : ℤ)] 1 := by
    rw [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry]
    exact Multiplicative.ofAdd_le.2 zero_le_one
  have h1 : MonoidChain.ofList [Multiplicative.ofAdd (1 : ℤ)] 1 ≤
      MonoidChain.ofList [Multiplicative.ofAdd (0 : ℤ)] 1 :=
    (isInvertible_orderSpace_iff (P := MonoidChain (Multiplicative ℤ) 1)
      (orderNerve.edge _ _ hle)).1
        (((isInvertibleTheory_id_iff _).1 h).2 2 (by decide) le_rfl _)
  rw [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry] at h1
  exact absurd (Multiplicative.ofAdd_le.1 h1) (by decide)

end Last

/-! ### The double delooping of a commutative monoid -/

section Delooping

/-- In the double delooping of a commutative monoid `A`, the symmetric monoidal 2-category
with one object, one 1-morphism and the elements of `A` as 2-morphisms, the object is
invertible and the 1-morphism is invertible, whatever `A`. -/
theorem isInvertibleObj_and_isInvertible_barGamma_two (A : Type u) [AddCommMonoid A] :
    (∀ x : (((barGamma 2).obj (AddCommMonCat.of A)).obj (1 : ℕ)).Obj,
        IsInvertibleObj ((barGamma 2).obj (AddCommMonCat.of A)) x) ∧
      ∀ e : (((((barGamma 2).obj (AddCommMonCat.of A)).obj (1 : ℕ)).cellLine 1) _⦋1⦌) _⦋0⦌,
        IsInvertible ((((barGamma 2).obj (AddCommMonCat.of A)).obj (1 : ℕ)).cellLine 1) e :=
  ⟨fun x => barGamma.isInvertibleObj x, fun e => barGamma.isInvertible_cells_one e⟩

/-- The identity theory of the double delooping of a commutative monoid `A` is invertible
exactly when every element of `A` has an additive inverse, that is, when `A` is a group: the
2-morphisms are the elements of `A`, composed by addition. -/
theorem isInvertibleTheory_id_barGamma_two_iff (A : Type u) [AddCommMonoid A] :
    symmMonoidalFun.IsInvertibleTheory
        (symmMonoidalFun.ofNatTrans (𝟙 ((barGamma 2).obj (AddCommMonCat.of A)))) ↔
      ∀ a : A, IsAddUnit a := by
  rw [isInvertibleTheory_id_iff]
  constructor
  · intro h
    exact barGamma.forall_isInvertible_cells_two_iff.1 (h.2 2 (by decide) le_rfl)
  · intro h
    refine ⟨fun y => barGamma.isInvertibleObj y, fun j hj hj2 e => ?_⟩
    interval_cases j
    · exact barGamma.isInvertible_cells_one e
    · exact barGamma.forall_isInvertible_cells_two_iff.2 h e

/-- The identity theory of the double delooping of the natural numbers is not invertible: the
2-morphism `1` has no inverse, although the object and the 1-morphism are invertible. -/
theorem not_isInvertibleTheory_id_barGamma_two_nat :
    ¬ symmMonoidalFun.IsInvertibleTheory
      (symmMonoidalFun.ofNatTrans (𝟙 ((barGamma 2).obj (AddCommMonCat.of ℕ)))) := by
  intro h
  obtain ⟨b, hb⟩ := ((isInvertibleTheory_id_barGamma_two_iff ℕ).1 h 1).exists_neg
  omega

/-- The identity theory of the double delooping of the integers is invertible. -/
theorem isInvertibleTheory_id_barGamma_two_int :
    symmMonoidalFun.IsInvertibleTheory
      (symmMonoidalFun.ofNatTrans (𝟙 ((barGamma 2).obj (AddCommMonCat.of ℤ)))) :=
  (isInvertibleTheory_id_barGamma_two_iff ℤ).2 fun _ => AddGroup.isAddUnit _

/-- Every theory with values in the double delooping of an abelian group is invertible,
whatever its source; so is the theory of the inclusion of the natural numbers in the
integers, whose source has 2-morphisms that are not invertible. -/
theorem isInvertibleTheory_barGamma_two_of_addCommGroup (G : Type u) [AddCommGroup G]
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2)
    (Z : (symmMonoidalFun A ((barGamma 2).obj (AddCommMonCat.of G))).Obj) :
    symmMonoidalFun.IsInvertibleTheory Z :=
  isInvertibleTheory_of_forall (fun y => barGamma.isInvertibleObj y)
    (((isInvertibleTheory_id_iff _).1
      ((isInvertibleTheory_id_barGamma_two_iff G).2 fun _ => AddGroup.isAddUnit _)).2) Z

/-- The theory of the inclusion of the natural numbers in the integers, on the double
deloopings, is invertible. -/
theorem isInvertibleTheory_barGamma_two_natCast :
    symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans
      ((barGamma 2).map (AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ)))) :=
  isInvertibleTheory_barGamma_two_of_addCommGroup ℤ _ _

end Delooping

/-! ### A theory on a bordism category -/

section Bordism

/-- The trivial theory, which sends every cell of its source to the unit of a commutative
monoid `M`, is invertible, also when `M` has elements without an inverse. -/
theorem isInvertibleTheory_zeroTrans (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (M : Type u) [AddCommMonoid M] :
    symmMonoidalFun.IsInvertibleTheory (B := (gammaConst n).obj (AddCommMonCat.of M))
      (symmMonoidalFun.ofNatTrans
        (gammaMonoid.zeroTrans A ((Functor.const _).obj (AddCommMonCat.of M)))) :=
  (isInvertibleTheory_ofNatTrans_iff (B := (gammaConst n).obj (AddCommMonCat.of M)) _).2
    ⟨fun _ => (isInvertibleObj_gammaConst_iff M _).2 isAddUnit_zero,
      fun j _ _ _ => isInvertible_cellLine_gammaConst M j _⟩

/-- The trivial theory on the framed bordisms of dimension `n` with values in the integers,
the symmetric monoidal functor that sends every bordism to `0`, is an invertible field
theory. -/
theorem isInvertibleTheory_zeroTrans_framed_int (n : ℕ) :
    symmMonoidalFun.IsInvertibleTheory (B := (gammaConst n).obj (AddCommMonCat.of ℤ))
      (symmMonoidalFun.ofNatTrans (gammaMonoid.zeroTrans (HigherBord.PBordFrGamma n n)
        ((Functor.const _).obj (AddCommMonCat.of ℤ)))) :=
  isInvertibleTheory_gammaConst_of_addCommGroup n ℤ _ _

/-- The trivial theory on the framed bordisms of dimension `n` with values in the natural
numbers is an invertible field theory, although the identity theory of the natural numbers is
not: the values of the theory are invertible, not the objects of its target. -/
theorem isInvertibleTheory_zeroTrans_framed_nat (n : ℕ) :
    symmMonoidalFun.IsInvertibleTheory (B := (gammaConst n).obj (AddCommMonCat.of ℕ))
      (symmMonoidalFun.ofNatTrans (gammaMonoid.zeroTrans (HigherBord.PBordFrGamma n n)
        ((Functor.const _).obj (AddCommMonCat.of ℕ)))) :=
  isInvertibleTheory_zeroTrans _ ℕ

/-- The theory on the framed bordisms of dimension zero that sends `k` points to `k • c` is
invertible exactly when its value `c` at the point has an additive inverse. -/
theorem isInvertibleTheory_countTrans_iff {M : Type} [AddCommMonoid M] (c : M) :
    symmMonoidalFun.IsInvertibleTheory (A := HigherBord.PBordFrGamma 0 0)
        (B := (gammaConst 0).obj (AddCommMonCat.of M))
        (symmMonoidalFun.ofNatTrans (HigherBord.PBordStrGamma.countTrans
          (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) c)) ↔
      IsAddUnit c := by
  refine (isInvertibleTheory_ofNatTrans_iff (A := HigherBord.PBordFrGamma 0 0)
    (B := (gammaConst 0).obj (AddCommMonCat.of M)) _).trans ⟨fun h => ?_, fun hc => ?_⟩
  · have h1 := (isInvertibleObj_gammaConst_iff M _).1 (h.1 (HigherBord.PBordFrGamma.point 0))
    exact (congrArg IsAddUnit (HigherBord.PBordStrGamma.countTrans_framed_point c)).mp h1
  · exact ⟨fun _ => (isInvertibleObj_gammaConst_iff M _).2 (hc.nsmul _),
      fun j hj hj0 => absurd hj (Nat.not_lt.2 hj0)⟩

/-- Counting framed points in the integers is an invertible theory, and it is not trivial: its
value at the point is not the unit. -/
theorem isInvertibleTheory_countTrans_int :
    symmMonoidalFun.IsInvertibleTheory (A := HigherBord.PBordFrGamma 0 0)
        (B := (gammaConst 0).obj (AddCommMonCat.of ℤ))
        (symmMonoidalFun.ofNatTrans (HigherBord.PBordStrGamma.countTrans
          (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) (1 : ℤ))) ∧
      gammaConst.toElement (objMap ((HigherBord.PBordStrGamma.countTrans
        (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)))
          (1 : ℤ)).app (1 : ℕ)) (HigherBord.PBordFrGamma.point 0)) ≠ 0 := by
  exact ⟨(isInvertibleTheory_countTrans_iff _).2 (AddGroup.isAddUnit _),
    fun h => one_ne_zero ((HigherBord.PBordStrGamma.countTrans_framed_point (1 : ℤ)).symm.trans h)⟩

/-- Counting framed points in the natural numbers is not an invertible theory: its value at
the point has no inverse. -/
theorem not_isInvertibleTheory_countTrans_nat :
    ¬ symmMonoidalFun.IsInvertibleTheory (A := HigherBord.PBordFrGamma 0 0)
        (B := (gammaConst 0).obj (AddCommMonCat.of ℕ))
        (symmMonoidalFun.ofNatTrans (HigherBord.PBordStrGamma.countTrans
          (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) (1 : ℕ))) :=
  fun h => one_ne_zero (Nat.isAddUnit_iff.1 ((isInvertibleTheory_countTrans_iff _).1 h))

/-- The Euler theory in dimension zero with the parameter `z`, a complex number: the theory on
the framed points, with values in the complex numbers under multiplication, that sends `k`
points, a manifold of Euler characteristic `k`, to `z ^ k`.  Its value at the point is `z`, and it
is invertible exactly when `z` is not zero. -/
theorem isInvertibleTheory_euler_iff (z : ℂ) :
    gammaConst.toElement (objMap ((HigherBord.PBordStrGamma.countTrans
        (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)))
          (Additive.ofMul z)).app (1 : ℕ)) (HigherBord.PBordFrGamma.point 0)) =
        Additive.ofMul z ∧
      (symmMonoidalFun.IsInvertibleTheory (A := HigherBord.PBordFrGamma 0 0)
          (B := (gammaConst 0).obj (AddCommMonCat.of (Additive ℂ)))
          (symmMonoidalFun.ofNatTrans (HigherBord.PBordStrGamma.countTrans
            (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)))
              (Additive.ofMul z))) ↔ z ≠ 0) :=
  ⟨HigherBord.PBordStrGamma.countTrans_framed_point _, (isInvertibleTheory_countTrans_iff _).trans
    ((isAddUnit_iff_exists_neg (a := Additive.ofMul z)).trans
      ((isUnit_iff_exists_inv (a := z)).symm.trans isUnit_iff_ne_zero))⟩

end Bordism

/-! ### Theories on bordism categories of positive dimension -/

section PositiveDimension

open HigherBord

/-- The theory of framed 1-dimensional bordisms with a line at the positive point: its values are
powers of the line, integers under addition, and count the points with their signs.  It is
invertible, and its value at the point with the sign `ε` is `ε`. -/
theorem isInvertibleTheory_signedCountGamma :
    symmMonoidalFun.IsInvertibleTheory (A := PBordFrGamma 1 1)
        (B := (gammaConst 1).obj (AddCommMonCat.of ℤ))
        (symmMonoidalFun.ofNatTrans CobordismSingularities.SignedCount.signedCountGamma) ∧
      ∀ ε : ℤˣ, objMap (CobordismSingularities.SignedCount.signedCountGamma.app (1 : ℕ))
        (PBordFrGamma.signedPoint 1 ε) = gammaConst.ofElement 1 _ (ε : ℤ) :=
  ⟨isInvertibleTheory_gammaConst_of_addCommGroup 1 ℤ _ _,
    ShortProofs.HigherFusion.signedCountGamma_signedPoint⟩

/-- The Euler theory of a non-zero complex number `z`, on the `n`-dimensional bordisms cut
along two directions.  Its target is the symmetric monoidal 2-category of the 2-cocycles with values
in the non-zero complex numbers. -/
noncomputable def eulerTheory (n : ℕ) (z : ℂˣ) :
    PBordGamma n (1 + 1) ⟶ cocycleGamma (1 + 1) (Additive ℂˣ) :=
  PBordGamma.eulerTrans n (1 + 1) ≫
    { app := fun _ => { app := fun _ => { app := fun _ => ↾ULift.up } } } ≫
      barToCocycle (zmultiplesHom (Additive ℂˣ) (Additive.ofMul z))

/-- In every dimension the Euler theory of a non-zero complex number is invertible, and its target
is a symmetric monoidal complete 2-fold Segal space. -/
theorem isInvertibleTheory_eulerTheory (n : ℕ) (z : ℂˣ) :
    IsSymmetricMonoidalComplete (cocycleGamma (1 + 1) (Additive ℂˣ)) ∧
      symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans (eulerTheory n z)) :=
  ⟨isSymmetricMonoidalComplete_cocycleGamma, isInvertibleTheory_ofNatTrans_comp
    (isInvertibleTheory_barGamma_two_of_addCommGroup _ _ _) _⟩

/-- A closed `n`-manifold `S` is a 2-morphism from the empty manifold to itself, with no points over
the intervals at its ends, and the Euler theory of `z` takes it to the power of `z` by the Euler
characteristic of `S`. -/
theorem exists_closed_eulerTheory {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} (hS : IsSubmanifold n S) (hc : IsCompact S) (z : ℂˣ) :
    ∃ p : ((cellLine (1 + 1) ((PBordGamma n (1 + 1)).obj (1 : ℕ))) _⦋1⦌) _⦋0⦌,
      Nonempty (S ≃ₜ ↥(PBordGamma.total p 0)) ∧
        (∀ x ∈ PBordGamma.total p 0, ∀ i, (PBordGamma.intervals p i).b 0 x.2.2 < x.2.1 i ∧
          x.2.1 i < (PBordGamma.intervals p i).a (Fin.last _) x.2.2) ∧
        cocycleGamma.integral
          (((cellLineMap (1 + 1) ((eulerTheory n z).app (1 : ℕ))).app (op ⦋1⦌)).app (op ⦋0⦌) p) =
          Additive.ofMul (z ^ AlgebraicTopology.eulerCharacteristic S) := by
  obtain ⟨p, e, hpc, hp⟩ := PBordGamma.exists_closed_eulerBox_eq
    (K := (cellIndexFunctor (1 + 1) (1 + 1)).obj (⦋1⦌, ⦋0⦌))
    (fun i => by fin_cases i <;> exact one_ne_zero) hS hc
  exact ⟨p, e, hpc, (integral_barToCocycle _ _).trans
    (congrArg (fun m : ℤ => m • Additive.ofMul z) hp)⟩

/-- The value of the Euler theory of `z` for surfaces at the sphere is `z ^ 2`: the theory is not
trivial unless `z` is `1` or `-1`. -/
theorem exists_sphere_eulerTheory (z : ℂˣ) :
    ∃ p : ((cellLine (1 + 1) ((PBordGamma 2 (1 + 1)).obj (1 : ℕ))) _⦋1⦌) _⦋0⦌,
      Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ ↥(PBordGamma.total p 0)) ∧
        cocycleGamma.integral
          (((cellLineMap (1 + 1) ((eulerTheory 2 z).app (1 : ℕ))).app (op ⦋1⦌)).app (op ⦋0⦌) p) =
          Additive.ofMul (z ^ 2) := by
  obtain ⟨p, e, -, hp⟩ :=
    exists_closed_eulerTheory isSubmanifold_unitSphere (isCompact_sphere _ _) z
  have h : AlgebraicTopology.eulerCharacteristic
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
    rw [← AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (Homeomorph.punitProd.{0} _),
      ((AlgebraicTopology.isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).prod_sphere 2).2,
      BordismB.eulerCharacteristic_eq_one_of_contractibleSpace PUnit.{1}]
    norm_num
  refine ⟨p, e, hp.trans ?_⟩
  rw [h]
  rfl

/-- In the symmetric monoidal 2-category of the unit and an object `Z` with `Z ⊗ Z = Z`, the object
`Z`, the one with the truth value `false`, is not invertible. -/
theorem not_isInvertibleObj_zeroSquareGamma {c : MonoidChain (ZeroLineSquare 0 0) 1}
    (hc : (c.1 0 1).val 0 0 0 0 = false) :
    ¬ IsInvertibleObj zeroSquareGamma (show (zeroSquareGamma.obj (1 : ℕ)).Obj from c) := by
  have key : ∀ {a b : (zeroSquareSpace 1).Obj}, IsEquivalentObj (zeroSquareSpace 1) a b →
      (show MonoidChain (ZeroLineSquare 0 0) 1 from a) = b := fun {a b} h =>
    congrArg (π₀DiscreteEquiv (MonoidChain (ZeroLineSquare 0 0) 1))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_zeroSquareSpace 1) a b).1 h)
  rintro ⟨y, p, e, h0, -, hf⟩
  let q : MonoidChain (ZeroLineSquare 0 0) 2 := p
  have k0 : q.1 0 1 = c.1 0 1 := (MonoidChain.push_segalMorphism (0 : Fin 2) q).symm.trans
    (congrArg (fun c : MonoidChain (ZeroLineSquare 0 0) 1 => c.1 0 1) (key h0))
  have kf : q.1 0 1 * q.1 1 2 = 1 := by
    refine Eq.trans ?_ ((congrArg (fun c : MonoidChain (ZeroLineSquare 0 0) 1 => c.1 0 1)
      (key hf)).trans ((MonoidChain.push_step TensorCat.unitMorphism.hom.toFun
        (show MonoidChain (ZeroLineSquare 0 0) 0 from e) (0 : Fin 1)).trans (Fin.prod_univ_zero _)))
    refine Eq.trans ?_ (MonoidChain.push_step TensorCat.foldMorphism.hom.toFun q (0 : Fin 1)).symm
    rw [Fin.prod_univ_two]
    rfl
  have h := congrArg (fun s : ZeroLineSquare 0 0 => s.val 0 0 0 0) kf
  rw [k0] at h
  change ((c.1 0 1).val 0 0 0 0 && (q.1 1 2).val 0 0 0 0) = true at h
  rw [hc] at h
  exact Bool.noConfusion h

/-- The theory of framed surfaces that records which pieces have points, with values in the
symmetric monoidal 2-category of the unit and an object `Z` with `Z ⊗ Z = Z`, is not invertible: its
value at the framed point is `Z`. -/
theorem not_isInvertibleTheory_labelTrans :
    ¬ symmMonoidalFun.IsInvertibleTheory (A := PBordFrGamma (1 + 1) (1 + 1)) (B := zeroSquareGamma)
      (symmMonoidalFun.ofNatTrans (labelTrans (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) isClopen_univ)) := by
  intro h
  have h1 := ((isInvertibleTheory_ofNatTrans_iff _).1 h).1 (PBordFrGamma.point (1 + 1))
  refine not_isInvertibleObj_zeroSquareGamma ?_ h1
  refine (congrArg (fun s : ZeroLineSquare 0 0 => s.val 0 0 0 0)
    (MonoidChain.ofTuple_step _ (0 : Fin 1))).trans (Bool.eq_false_iff.2 fun h => ?_)
  refine (StableStrTuple.labelSquare_val_eq_true_iff (k := fun i => (zeroIndex (1 + 1) i).len)
    (PBordFrGamma.point (1 + 1)) isClopen_univ 0 le_rfl le_rfl).1 h ?_
  refine ⟨_, ⟨⟨((fun i => i.elim0, fun _ => 1 / 2, ExtSimplex.vertex 0), 0), fun i => ?_,
    Submodule.zero_mem _⟩, rfl⟩, trivial, fun i => ?_⟩
  · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

end PositiveDimension

end InvertibleTheorySanity

end HigherCat
