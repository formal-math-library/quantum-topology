import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.OrderedMonoidNerve
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals in the homotopy category of an ordered commutative monoid

The symmetric monoidal Segal space of a preordered commutative monoid `M` has as homotopy
category the preorder itself, with the multiplication as tensor product. So an element has a
dual there exactly when it is invertible up to the preorder; for a partial order these are the
units.

## Main results

* `CobordismLow.nonempty_hom_orderedGamma_iff`, `CobordismLow.subsingleton_hom_orderedGamma`
* `CobordismLow.nonempty_hasRightDual_orderedGamma_iff`
* `CobordismLow.nonempty_hasRightDual_orderedGamma_partialOrder_iff`
-/

namespace CobordismLow

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat NUpleSimplicialSpace

variable {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- A morphism of the homotopy category of a preordered commutative monoid goes from an
element to a larger one. -/
theorem le_of_hom_orderedGamma {x y : ((orderedGamma M).obj (1 : ℕ)).Obj}
    (f : hoCat.mk x ⟶ hoCat.mk y) : orderedGamma.element x ≤ orderedGamma.element y := by
  refine hoCat.hom_induction (X := (orderedGamma M).obj (1 : ℕ))
    (P := fun {x y} _ => orderedGamma.element x ≤ orderedGamma.element y) (fun _ => le_rfl) ?_ f
  intro x y z f a h
  refine h.trans ?_
  let e := discreteSpace.homObjEquiv (orderNerve (MonoidChain M 1)) y z a
  let c : Fin 2 →o MonoidChain M 1 := e.edge
  have hs : c 0 = monoidNerve.chain (k := 1) y :=
    congrArg (fun v => orderNerve.pt (P := MonoidChain M 1) v) e.src_eq
  have ht : c 1 = monoidNerve.chain (k := 1) z :=
    congrArg (fun v => orderNerve.pt (P := MonoidChain M 1) v) e.tgt_eq
  exact (MonoidChain.le_iff_one _ _).1 (hs ▸ ht ▸ c.monotone (Fin.zero_le 1))

/-- The morphisms of the homotopy category of a preordered commutative monoid are the
inequalities. -/
theorem nonempty_hom_orderedGamma_iff (x y : ((orderedGamma M).obj (1 : ℕ)).Obj) :
    Nonempty (hoCat.mk x ⟶ hoCat.mk y) ↔ orderedGamma.element x ≤ orderedGamma.element y := by
  refine ⟨fun ⟨f⟩ => le_of_hom_orderedGamma f, fun h => ?_⟩
  refine ⟨hoCat.homMk ((discreteSpace.homObjEquiv (orderNerve (MonoidChain M 1)) x y).symm
    (SSet.Edge.mk (orderNerve.edge (monoidNerve.chain (k := 1) x) (monoidNerve.chain (k := 1) y)
      ((MonoidChain.le_iff_one _ _).2 h)) ?_ ?_))⟩
  · exact orderNerve.pt_injective rfl
  · exact orderNerve.pt_injective rfl

/-- In the homotopy category of a preordered commutative monoid parallel morphisms are equal. -/
theorem subsingleton_hom_orderedGamma (p q : hoCat ((orderedGamma M).obj (1 : ℕ))) :
    Subsingleton (p ⟶ q) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
  have hS : IsSegalSpace ((orderedGamma M).obj (1 : ℕ)).zeroSlice := by
    rw [show ((orderedGamma M).obj (1 : ℕ)).zeroSlice =
        ((orderedGamma M).obj (1 : ℕ)).slice 0 (zeroIndex (0 + 1)) from
      congrArg (fun F => Functor.op F ⋙ (orderedGamma M).obj (1 : ℕ))
        (Functor.pi_ext (Prod.sectL SimplexCategory (zeroIndex 0) ⋙ consFunctor 0)
          (sliceFunctor 0 (zeroIndex (0 + 1))) fun i => by fin_cases i; rfl)]
    exact ((isSymmetricMonoidal_orderedGamma M).1 (1 : ℕ)).1 0 _
  refine ⟨fun f g => ?_⟩
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hS f
  obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hS g
  refine congrArg hoCat.homMk
    ((discreteSpace.homObjEquiv (orderNerve (MonoidChain M 1)) x y).injective (SSet.Edge.ext ?_))
  refine OrderHom.ext _ _ (funext fun i => ?_)
  let e := discreteSpace.homObjEquiv (orderNerve (MonoidChain M 1)) x y a
  let e' := discreteSpace.homObjEquiv (orderNerve (MonoidChain M 1)) x y b
  fin_cases i
  · exact congrArg (fun v => orderNerve.pt (P := MonoidChain M 1) v)
      (e.src_eq.trans e'.src_eq.symm)
  · exact congrArg (fun v => orderNerve.pt (P := MonoidChain M 1) v)
      (e.tgt_eq.trans e'.tgt_eq.symm)

variable [MonoidalCategory (hoCat ((orderedGamma M).obj (1 : ℕ)))]
  [SymmetricCategory (hoCat ((orderedGamma M).obj (1 : ℕ)))]

/-- For a structure read off a preordered commutative monoid, the tensor product of two
elements is isomorphic to their product. -/
theorem nonempty_tensor_iso_orderedGamma (h : Nonempty (InducedComparisons (orderedGamma M)))
    (a b : M) :
    Nonempty (hoCat.mk (X := (orderedGamma M).obj (1 : ℕ)) (orderedGamma.object a) ⊗
        hoCat.mk (orderedGamma.object b) ≅ hoCat.mk (orderedGamma.object (a * b))) := by
  obtain ⟨-, τ, -, -, -, -⟩ := h
  let c : MonoidChain M 2 := MonoidChain.ofList (List.ofFn ![a, b]) 2
  let T : ((orderedGamma M).obj (2 : ℕ)).Obj := monoidNerve.point c
  have h₀ : objMap ((orderedGamma M).map (SegalGamma.segalMorphism 2 0)) T =
      orderedGamma.object a :=
    (orderedGamma.object_element _).symm.trans (congrArg orderedGamma.object
      ((MonoidChain.push_segalMorphism 0 c).trans (MonoidChain.ofList_ofFn_step ![a, b] 0)))
  have h₁ : objMap ((orderedGamma M).map (SegalGamma.segalMorphism 2 1)) T =
      orderedGamma.object b :=
    (orderedGamma.object_element _).symm.trans (congrArg orderedGamma.object
      ((MonoidChain.push_segalMorphism 1 c).trans (MonoidChain.ofList_ofFn_step ![a, b] 1)))
  have h₂ : objMap ((orderedGamma M).map (SegalGamma.ofFun ![1, 1])) T =
      orderedGamma.object (a * b) := by
    refine (orderedGamma.object_element _).symm.trans (congrArg orderedGamma.object ?_)
    change (MonoidChain.push (SegalGamma.ofFun (m' := 1) ![1, 1]).hom.toFun c).1 0 1 = a * b
    refine (MonoidChain.push_step _ c (0 : Fin 1)).trans ?_
    rw [Fin.prod_univ_two]
    refine congrArg₂ (· * ·) ((if_pos rfl).trans ?_) ((if_pos rfl).trans ?_)
    · exact MonoidChain.ofList_ofFn_step ![a, b] 0
    · exact MonoidChain.ofList_ofFn_step ![a, b] 1
  have i := τ.app (hoCat.mk T)
  exact ⟨(eqToIso (congrArg hoCat.mk h₀.symm) ⊗ᵢ eqToIso (congrArg hoCat.mk h₁.symm)) ≪≫
    i ≪≫ eqToIso (congrArg hoCat.mk h₂)⟩

/-- For a structure read off a preordered commutative monoid, the unit is isomorphic to the
element `1`. -/
theorem nonempty_unit_iso_orderedGamma (h : Nonempty (InducedComparisons (orderedGamma M))) :
    Nonempty (𝟙_ (hoCat ((orderedGamma M).obj (1 : ℕ))) ≅
      hoCat.mk (orderedGamma.object (1 : M))) := by
  obtain ⟨-, -, ε, -, -, -⟩ := h
  let T : ((orderedGamma M).obj (0 : ℕ)).Obj :=
      monoidNerve.point (MonoidChain.ofList ([] : List M) 0)
  have h₀ : objMap ((orderedGamma M).map (SegalGamma.unitHom (1 : ℕ))) T =
      orderedGamma.object (1 : M) := by
    refine (orderedGamma.object_element _).symm.trans (congrArg orderedGamma.object ?_)
    exact (MonoidChain.push_step _ _ (0 : Fin 1)).trans (Finset.prod_of_isEmpty _)
  exact ⟨ε.app (hoCat.mk T) ≪≫ eqToIso (congrArg hoCat.mk h₀)⟩

/-- In a structure read off a preordered commutative monoid, the element `x` has a right dual
exactly when some `y` makes `x * y` both at least and at most `1`. -/
theorem nonempty_hasRightDual_orderedGamma_iff
    (h : Nonempty (InducedComparisons (orderedGamma M))) (x : M) :
    Nonempty (HasRightDual (hoCat.mk (X := (orderedGamma M).obj (1 : ℕ))
      (orderedGamma.object x))) ↔ ∃ y, 1 ≤ x * y ∧ x * y ≤ 1 := by
  obtain ⟨u⟩ := nonempty_unit_iso_orderedGamma h
  constructor
  · rintro ⟨d⟩
    obtain ⟨c, hc⟩ := hoCat.mk_bijective.2 d.rightDual
    obtain ⟨y, rfl⟩ : ∃ y, orderedGamma.object y = c := ⟨_, orderedGamma.object_element c⟩
    have p := d.exact
    rw [← hc] at p
    obtain ⟨i⟩ := nonempty_tensor_iso_orderedGamma h x y
    obtain ⟨j⟩ := nonempty_tensor_iso_orderedGamma h y x
    refine ⟨y, ?_, ?_⟩
    · simpa only [orderedGamma.element_object] using
        le_of_hom_orderedGamma (u.inv ≫ p.coevaluation' ≫ i.hom)
    · simpa only [orderedGamma.element_object, mul_comm y x] using
        le_of_hom_orderedGamma (j.inv ≫ p.evaluation' ≫ u.hom)
  · rintro ⟨y, h₁, h₂⟩
    obtain ⟨i⟩ := nonempty_tensor_iso_orderedGamma h x y
    obtain ⟨j⟩ := nonempty_tensor_iso_orderedGamma h y x
    obtain ⟨η'⟩ := (nonempty_hom_orderedGamma_iff (orderedGamma.object (1 : M))
      (orderedGamma.object (x * y))).2 (by rwa [orderedGamma.element_object,
        orderedGamma.element_object])
    obtain ⟨ε'⟩ := (nonempty_hom_orderedGamma_iff (orderedGamma.object (y * x))
      (orderedGamma.object (1 : M))).2 (by rwa [orderedGamma.element_object,
        orderedGamma.element_object, mul_comm y x])
    exact ⟨{ rightDual := hoCat.mk (orderedGamma.object y)
             exact :=
              { coevaluation' := u.hom ≫ η' ≫ i.inv
                evaluation' := j.hom ≫ ε' ≫ u.inv
                coevaluation_evaluation' := (subsingleton_hom_orderedGamma _ _).elim _ _
                evaluation_coevaluation' := (subsingleton_hom_orderedGamma _ _).elim _ _ } }⟩

/-- In a structure read off a partially ordered commutative monoid, the elements with a right
dual are the units. -/
theorem nonempty_hasRightDual_orderedGamma_partialOrder_iff {M : Type u} [CommMonoid M]
    [PartialOrder M] [MulLeftMono M] [MonoidalCategory (hoCat ((orderedGamma M).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((orderedGamma M).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (orderedGamma M))) (x : M) :
    Nonempty (HasRightDual (hoCat.mk (X := (orderedGamma M).obj (1 : ℕ))
      (orderedGamma.object x))) ↔ IsUnit x := by
  rw [nonempty_hasRightDual_orderedGamma_iff h, isUnit_iff_exists_inv]
  exact exists_congr fun y => ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

end CobordismLow
