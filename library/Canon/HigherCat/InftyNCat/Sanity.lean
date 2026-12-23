import Canon.HigherCat.Extension.Sanity
import Canon.HigherCat.Hybrid.Sanity
import Canon.HigherCat.InftyCategory
import Canon.HigherCat.InftyNCat
import Canon.HigherCat.Truncation.Sanity
import Canon.HigherCat.WeakEquivalence.Sanity
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.IndiscreteMonoidNerve
import Canon.Lemmas.HigherCat.OrderExponential
import Canon.Lemmas.HigherCat.OrderSpaceAntisymm
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# Tests of the category of (∞,n)-categories and its weak equivalences

* An (∞,n)-category is a complete n-fold Segal space, and every complete n-fold Segal space is
  one; the nerve of the preorder on two elements related in both directions is a Segal space
  and is no object.
* The point and the nerve of `{0 < 1}` are objects; strict functors are all maps of n-uple
  simplicial spaces.
* For two directions, the double nerve of the monoid of unbounded monotone maps of the natural
  numbers is an object and that of the naturals with any two comparable is none: it is complete
  in the first direction, and in the second at no 1-morphisms, but has invertible 2-morphisms
  between different 1-morphisms. The nerve of `{0 < 1}` in the second direction alone is complete
  in both directions and is none: it is not globular.
* The objects are the 0-hybrid n-fold Segal spaces.  Truncations and extensions of objects are
  objects, and so is the space of monotone maps, which is the exponential of two nerves.
* Isomorphisms are levelwise weak equivalences, and so is a map that is no isomorphism: the
  constant space on the nerve of the codiscrete category on two elements over the point-like
  constant space on the nerve of the codiscrete category on one.  The map from two
  unrelated elements to `{0 < 1}` is a bijection on objects and is not one, the nerve of
  `{0 < 1}` having an arrow between its two objects; nor is the map from the constant space on the
  nerve of the group with two elements to the point, which is bijective on connected components.
* All levels count: from the naturals with equalities as only 2-morphisms to the naturals with
  their order there is a map which is bijective at every level without 2-morphisms, and it is
  no weak equivalence.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

namespace InftyNCatSanity

open InftyNCat NUpleSimplicialSpace

/-- Two elements related in both directions. -/
def Ends : Type := Bool

/-- All elements of `Ends` are related. -/
instance : Preorder Ends where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

/-- Two unrelated elements. -/
def Apart : Type := Bool

/-- Two elements of `Apart` are related only when they are equal. -/
instance : PartialOrder Apart where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h h' := h.trans h'
  le_antisymm _ _ h _ := h

variable {n : ℕ}

/-- An n-uple simplicial space is the space of an object exactly when it is a complete n-fold
Segal space. -/
theorem exists_obj_eq_iff (X : NUpleSimplicialSpace.{u} n) :
    (∃ E : InftyNCat.{u} n, E.obj = X) ↔ IsCompleteNFoldSegal X :=
  ⟨fun ⟨E, h⟩ => h ▸ E.property, fun h => ⟨⟨X, h⟩, rfl⟩⟩

/-- The objects are the (∞,n)-categories, in the sense of `HigherCat.IsInftyNCategory`. -/
theorem exists_obj_eq_iff_isInftyNCategory (X : NUpleSimplicialSpace.{u} n) :
    (∃ E : InftyNCat.{u} n, E.obj = X) ↔ IsInftyNCategory X :=
  exists_obj_eq_iff X

/-- The nerve of the preorder on two elements related in both directions is a 1-fold Segal
space and is not an (∞,1)-category: its two objects are isomorphic and distinct. -/
theorem isNFoldSegal_and_not_exists_ends :
    IsNFoldSegal (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace Ends)) ∧
      ¬ ∃ E : InftyNCat.{0} 1,
        E.space = NUpleSimplicialSpace.ofSimplicial.obj (orderSpace Ends) := by
  refine ⟨isNFoldSegal_ofSimplicial_orderSpace Ends, fun ⟨E, h⟩ => ?_⟩
  change E.obj = _ at h
  have hc := h ▸ E.property
  have := (isCompleteSegalSpace_orderSpace_iff Ends).1
    ((NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff _).1 hc) false true trivial trivial
  exact Bool.noConfusion this

/-- The point and the nerve of `{0 < 1}` are (∞,1)-categories. -/
theorem exists_obj_eq_point_and_order :
    (∃ E : InftyNCat.{0} 1, E.obj = NUpleSimplicialSpace.const 1 (Δ[0] : SSet.{0})) ∧
      ∃ E : InftyNCat.{0} 1, E.obj = orderNUple (Fin 2) :=
  ⟨⟨point 1, rfl⟩, ⟨orderCat (Fin 2), rfl⟩⟩

/-- Every map of the underlying n-uple simplicial spaces is a strict functor, exactly one. -/
theorem existsUnique_functor {E E' : InftyNCat.{u} n} (φ : E.obj ⟶ E'.obj) :
    ∃! f : E ⟶ E', f.hom = φ :=
  ⟨ObjectProperty.homMk φ, rfl, fun _ h => ObjectProperty.hom_ext _ h⟩

/-- The class is Mathlib's objectwise class of the weak homotopy equivalences, restricted to the
complete n-fold Segal spaces. -/
theorem levelwiseWeakEquivalences_eq_functorCategory (n : ℕ) :
    levelwiseWeakEquivalences.{u} n =
      (MorphismProperty.functorCategory (fun _ _ f => IsWeakEquivalence f : MorphismProperty SSet.{u})
        (Fin n → SimplexCategory)ᵒᵖ).inverseImage (ObjectProperty.ι _) :=
  MorphismProperty.ext _ _ fun _ _ _ => ⟨fun h k => h k.unop, fun h k => h (op k)⟩

/-- Isomorphisms of (∞,n)-categories are levelwise weak homotopy equivalences. -/
theorem levelwiseWeakEquivalences_of_iso {E E' : InftyNCat.{u} n} (e : E ≅ E') :
    levelwiseWeakEquivalences n e.hom := fun k => by
  have : IsIso e.hom.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map e.hom))
  exact isWeakEquivalence_of_isIso (e.hom.hom.app (op k))

/-- The constant n-fold space on the nerve of the codiscrete category on a type. -/
noncomputable def codiscrete (T : Type u) (n : ℕ) : InftyNCat.{u} n :=
  have := kanComplex_nerve_codiscrete T
  ⟨NUpleSimplicialSpace.const n (nerve (Codiscrete T)),
    isCompleteNFoldSegal_const_of_kanComplex n _⟩

/-- A levelwise weak homotopy equivalence need be no isomorphism: the constant spaces on the
contractible nerves of the codiscrete categories on two elements and on one. -/
theorem exists_levelwiseWeakEquivalences_not_isIso (n : ℕ) :
    ∃ (E E' : InftyNCat.{0} n) (f : E ⟶ E'),
      levelwiseWeakEquivalences n f ∧ ¬ IsIso (f.hom.app (op (zeroIndex n))) := by
  refine ⟨codiscrete Bool n, codiscrete PUnit n,
    ObjectProperty.homMk
      ((Functor.const _).map (nerveMap (Codiscrete.functorOfFun fun _ : Bool => PUnit.unit))),
    fun _ => isWeakEquivalence_nerveMap_functorOfFun _, fun h => ?_⟩
  change IsIso (nerveMap (Codiscrete.functorOfFun fun _ : Bool => PUnit.unit.{1})) at h
  have h₀ : IsIso ((nerveMap (Codiscrete.functorOfFun
      fun _ : Bool => PUnit.unit.{1})).app (op ⦋0⦌)) := inferInstance
  have := ((isIso_iff_bijective _).1 h₀).1
    (a₁ := nerveEquiv.symm (Codiscrete.mk true))
    (a₂ := nerveEquiv.symm (Codiscrete.mk false)) (nerveEquiv.injective rfl)
  exact Bool.noConfusion (congrArg Codiscrete.as (nerveEquiv.symm.injective this))

/-- Connected components do not decide: the map from the constant space on the nerve of the group
with two elements to the point is bijective on the connected components of every level and is no
levelwise weak homotopy equivalence. -/
theorem exists_bijective_mapπ₀_not_levelwiseWeakEquivalences (n : ℕ) :
    ∃ (E E' : InftyNCat.{0} n) (f : E ⟶ E'),
      (∀ k : Fin n → SimplexCategory, Function.Bijective (SSet.mapπ₀ (f.hom.app (op k)))) ∧
        ¬ levelwiseWeakEquivalences n f := by
  obtain ⟨a, ha, hn⟩ := exists_bijective_mapπ₀_not_isWeakEquivalence (Multiplicative (ZMod 2))
  have := kanComplex_nerve_of_groupoid (SingleObj (Multiplicative (ZMod 2)))
  have := discrete_kanComplex PUnit.{1}
  exact ⟨⟨NUpleSimplicialSpace.const n _, isCompleteNFoldSegal_const_of_kanComplex n _⟩,
    ⟨NUpleSimplicialSpace.const n (discrete.obj PUnit),
      isCompleteNFoldSegal_const_of_kanComplex n _⟩,
    ObjectProperty.homMk ((Functor.const _).map a), fun _ => ha, fun h => hn (h (zeroIndex n))⟩

/-- The monotone map from two unrelated elements to `{0 < 1}`. -/
def apartToOrder : Apart →o Fin 2 where
  toFun b := bif (b : Bool) then 1 else 0
  monotone' _ _ h := by cases h; exact le_rfl

/-- The functor from two unrelated objects to the nerve of `{0 < 1}` is bijective on objects
and is not a levelwise weak homotopy equivalence: the arrow from `0` to `1` is missed. -/
theorem bijective_and_not_levelwiseWeakEquivalences_apartToOrder :
    Function.Bijective apartToOrder ∧
      ¬ levelwiseWeakEquivalences 1 (orderCatMap apartToOrder) := by
  refine ⟨⟨fun a b h => ?_, fun i => ?_⟩, fun h => ?_⟩
  · change Bool at a b
    rcases a with _ | _ <;> rcases b with _ | _
    · rfl
    · exact absurd h (by simp [apartToOrder]; decide)
    · exact absurd h (by simp [apartToOrder]; decide)
    · rfl
  · fin_cases i
    · exact ⟨(false : Bool), rfl⟩
    · exact ⟨(true : Bool), rfl⟩
  · obtain ⟨y, hy⟩ := ((h fun _ => ⦋1⦌).bijective_mapπ₀).2
      (SSet.π₀.mk (orderNerve.edge (0 : Fin 2) 1 (by decide)))
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective y
    have hc := congrArg (π₀DiscreteEquiv _) hy
    change apartToOrder.comp (show Fin 2 →o Apart from c) =
      orderNerve.edge (0 : Fin 2) 1 (by decide) at hc
    have h0 := DFunLike.congr_fun hc 0
    have h1 := DFunLike.congr_fun hc 1
    have hle : (show Fin 2 →o Apart from c) 0 = (show Fin 2 →o Apart from c) 1 :=
      (show Fin 2 →o Apart from c).monotone (by decide)
    have : (show Fin 2 →o Fin 2 from orderNerve.edge (0 : Fin 2) 1 (by decide)) 0 =
        (show Fin 2 →o Fin 2 from orderNerve.edge (0 : Fin 2) 1 (by decide)) 1 :=
      h0.symm.trans ((congrArg apartToOrder hle).trans h1)
    exact absurd this (by decide)

/-- The double nerve of the monoid of unbounded monotone self-maps of the natural numbers is an
(∞,2)-category. -/
theorem exists_obj_eq_monoidNerve_unboundedEnd :
    ∃ E : InftyNCat.{0} 2,
      E.space = NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve UnboundedEnd) :=
  ⟨⟨_, isInftyNCategory_ofBisimplicial_monoidNerve_unboundedEnd⟩, rfl⟩

/-- The double nerve of the natural numbers with any two comparable is a 2-fold Segal space,
complete in the first direction and in the second direction above the object, and is no
(∞,2)-category: completeness is asked of the second direction above every 1-morphism. -/
theorem not_exists_obj_eq_indiscreteNatNerve :
    IsNFoldSegal indiscreteNatNerve ∧ SatisfiesCSS indiscreteNatNerve 0 ∧
      IsCompleteSegalSpace (indiscreteNatNerve.slice 1 (zeroIndex 2)) ∧
      ¬ ∃ E : InftyNCat.{0} 2, E.space = indiscreteNatNerve :=
  ⟨isNFoldSegal_indiscreteNatNerve, satisfiesCSS_zero_indiscreteNatNerve,
    (isCompleteSegalSpace_orderSpace_iff (MonoidChain IndiscreteNat 0)).2
      fun _ _ _ _ => MonoidChain.eq_of_eq_zero rfl _ _,
    fun ⟨⟨X, hX⟩, h⟩ => by
      obtain rfl : X = indiscreteNatNerve := h
      exact not_satisfiesCSS_one_indiscreteNatNerve (hX.2.2 1)⟩

/-- Globularity is asked: the double simplicial space `(k, l) ↦ N({0 < 1})_l`, which depends on the
second index also where the first is `0`, satisfies the Segal condition and completeness in both
directions and is no (∞,2)-category. -/
theorem not_exists_obj_eq_vertical :
    IsNUpleSegal (vertical (orderSpace (Fin 2))) ∧
      (∀ i, SatisfiesCSS (vertical (orderSpace (Fin 2))) i) ∧
      ¬ ∃ E : InftyNCat.{0} 2, E.space = vertical (orderSpace (Fin 2)) := by
  have hc : ∀ i k, IsCompleteSegalSpace ((vertical (orderSpace (Fin 2))).slice i k) := fun i k => by
    fin_cases i
    · exact (vertical_slice_zero (orderSpace (Fin 2)) k).symm ▸
        isCompleteSegalSpace_const_comp_discrete _
    · exact (isCompleteSegalSpace_orderSpace_iff (Fin 2)).2 fun _ _ => le_antisymm
  refine ⟨fun i k => (hc i k).1, fun i k => hc i _, fun ⟨⟨X, hX⟩, h⟩ => ?_⟩
  obtain rfl : X = _ := h
  have := hX.1.2 0 (zeroIndex 2) fun _ => ⦋1⦌
  obtain ⟨x, hx⟩ := ((isWeakEquivalence_discrete_map_iff _).1 this).2
    (orderNerve.edge (0 : Fin 2) 1 (by decide))
  have h0 := DFunLike.congr_fun hx 0
  have h1 := DFunLike.congr_fun hx 1
  exact absurd (h0.symm.trans h1) (by decide)
/-- The natural numbers under addition, each comparable to itself alone. -/
def FlatNat : Type := Multiplicative ℕ

/-- The product of `FlatNat` is the sum of natural numbers. -/
instance : CommMonoid FlatNat := inferInstanceAs (CommMonoid (Multiplicative ℕ))

/-- Two elements of `FlatNat` are related only when they are equal. -/
instance : Preorder FlatNat where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h h' := h.trans h'

instance : MulLeftMono FlatNat := ⟨fun a _ _ h => congrArg (a * ·) h⟩

instance : MulRightMono FlatNat := ⟨fun a _ _ h => congrArg (· * a) h⟩

/-- The identity from `FlatNat` to the ordered monoid of natural numbers. -/
def flatToOrder : FlatNat →* Multiplicative ℕ where
  toFun a := a
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Weak equivalence is asked at every level: the map from the naturals with equalities as
2-morphisms to the ordered naturals is one at every level without 2-morphisms and misses the
2-morphism from `0` to `1`. -/
theorem exists_forall_index_zero_and_not_levelwiseWeakEquivalences :
    ∃ (E E' : InftyNCat.{0} 2) (f : E ⟶ E'),
      (∀ k : Fin 2 → SimplexCategory, k 1 = ⦋0⦌ → IsWeakEquivalence (f.hom.app (op k))) ∧
        ¬ levelwiseWeakEquivalences 2 f := by
  have hflat : Monotone flatToOrder := fun _ _ h => (congrArg flatToOrder h).le
  let φ : monoidNerveSet FlatNat ⟶ monoidNerveSet (Multiplicative ℕ) :=
    { app := fun k => ↾fun c => (MonoidChain.mapHom flatToOrder hflat (k.unop 0).len).comp c
      naturality := fun _ _ _ => rfl }
  have unit_eq : ∀ a : Multiplicative ℕ, IsUnit a → a = 1 := fun a ha => by
    obtain ⟨b, hb, -⟩ := isUnit_iff_exists.1 ha
    have h0 : Multiplicative.toAdd a + Multiplicative.toAdd b = 0 :=
      congrArg Multiplicative.toAdd hb
    exact Multiplicative.toAdd.injective (Nat.eq_zero_of_add_eq_zero_right h0)
  refine ⟨⟨monoidNerveSet FlatNat ⋙ discrete,
      isCompleteNFoldSegal_monoidNerveSet_comp_discrete FlatNat (fun _ _ h _ => h)
        fun a ha => unit_eq a (ha.map flatToOrder)⟩,
    ⟨monoidNerveSet (Multiplicative ℕ) ⋙ discrete,
      isCompleteNFoldSegal_monoidNerveSet_comp_discrete _ (fun _ _ h h' => le_antisymm h h')
        unit_eq⟩,
    ObjectProperty.homMk (Functor.whiskerRight φ discrete), fun k hk => ?_, fun h => ?_⟩
  · have hlen : (k 1).len = 0 := by rw [hk, SimplexCategory.len_mk]
    have hb : Function.Bijective (φ.app (op k)) := by
      refine ⟨fun c c' hc => OrderHom.ext _ _ (funext fun t => Subtype.ext ?_),
        fun (c : Fin ((k 1).len + 1) →o MonoidChain (Multiplicative ℕ) (k 0).len) => ?_⟩
      · exact congrArg (fun d : Fin ((k 1).len + 1) →o MonoidChain (Multiplicative ℕ) (k 0).len =>
          (d t).1) hc
      · refine ⟨(⟨fun t => ⟨(c t).1, (c t).2⟩, fun t t' _ => ?_⟩ :
          Fin ((k 1).len + 1) →o MonoidChain FlatNat (k 0).len), rfl⟩
        obtain rfl : t = t' := Fin.ext (by have := t.2; have := t'.2; omega)
        exact le_rfl
    have : IsIso (φ.app (op k)) := (isIso_iff_bijective _).2 hb
    exact isWeakEquivalence_of_isIso (discrete.map (φ.app (op k)))
  · let c : (monoidNerveSet (Multiplicative ℕ)).obj (op fun _ => ⦋1⦌) :=
      ⟨fun t => MonoidChain.ofList [Multiplicative.ofAdd (t : ℕ)] 1, fun t t' htt' =>
        MonoidChain.ofList_ofFn_le (s := fun _ : Fin 1 => Multiplicative.ofAdd (t : ℕ))
          (s' := fun _ => Multiplicative.ofAdd (t' : ℕ)) fun _ => Fin.le_def.1 htt'⟩
    obtain ⟨y, hy⟩ := ((h fun _ => ⦋1⦌).bijective_mapπ₀).2 (SSet.π₀.mk c)
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective y
    have hc : (MonoidChain.mapHom flatToOrder hflat 1).comp (show Fin 2 →o MonoidChain FlatNat 1
        from b) = c := congrArg (π₀DiscreteEquiv _) hy
    have hb01 := (show Fin 2 →o MonoidChain FlatNat 1 from b).monotone
      (show (0 : Fin 2) ≤ 1 by decide) 0 1
    have h0 : flatToOrder (((show Fin 2 →o MonoidChain FlatNat 1 from b) 0).1 0 1) =
        Multiplicative.ofAdd 0 :=
      (congrArg (fun m : MonoidChain (Multiplicative ℕ) 1 => m.1 0 1)
        (DFunLike.congr_fun hc 0)).trans (MonoidChain.ofList_one_entry _)
    have h1 : flatToOrder (((show Fin 2 →o MonoidChain FlatNat 1 from b) 1).1 0 1) =
        Multiplicative.ofAdd 1 :=
      (congrArg (fun m : MonoidChain (Multiplicative ℕ) 1 => m.1 0 1)
        (DFunLike.congr_fun hc 1)).trans (MonoidChain.ofList_one_entry _)
    have : Multiplicative.ofAdd (0 : ℕ) = Multiplicative.ofAdd 1 :=
      h0.symm.trans ((congrArg flatToOrder hb01).trans h1)
    exact absurd (Multiplicative.ofAdd.injective this) (by decide)

/-- The (∞,n)-categories are the 0-hybrid n-fold Segal spaces. -/
theorem exists_obj_eq_iff_isHybrid_zero (X : NUpleSimplicialSpace.{u} n) :
    (∃ E : InftyNCat.{u} n, E.obj = X) ↔ IsHybrid 0 X :=
  (exists_obj_eq_iff X).trans (isHybrid_zero_iff X).symm

/-- The truncation of an (∞,k+m)-category is an (∞,k)-category. -/
theorem exists_obj_eq_truncation (k m : ℕ) (E : InftyNCat.{u} (k + m)) :
    ∃ E' : InftyNCat.{u} k, E'.space = (truncation k m).obj E.space :=
  ⟨⟨_, isCompleteNFoldSegal_truncation_obj_add k m E.property⟩, rfl⟩

/-- An (∞,n)-category, extended by a constant last direction, is an (∞,n+1)-category. -/
theorem exists_obj_eq_extension (E : InftyNCat.{u} n) :
    ∃ E' : InftyNCat.{u} (n + 1), E'.space = (extensionFunctor n).obj E.space :=
  ⟨⟨_, isCompleteNFoldSegal_extensionFunctor_obj E.property⟩, rfl⟩

open scoped MonoidalCategory in
/-- The exponential of the nerves of two partially ordered sets is an (∞,1)-category: maps
from any simplicial space into the nerve of the monotone maps are the maps from its product
with the first nerve into the second. -/
theorem exists_obj_exponential (P R : Type u) [PartialOrder P] [PartialOrder R]
    (X : NUpleSimplicialSpace.{u} 1) :
    ∃ (W : InftyNCat.{u} 1) (ev : W.space ⊗ orderNUple P ⟶ orderNUple R),
      Function.Bijective fun g : X ⟶ W.space =>
        MonoidalCategoryStruct.whiskerRight g (orderNUple P) ≫ ev :=
  ⟨orderCat (P →o R), orderEval P R, bijective_whiskerRight_comp_orderEval P R X⟩

end InftyNCatSanity

end HigherCat
