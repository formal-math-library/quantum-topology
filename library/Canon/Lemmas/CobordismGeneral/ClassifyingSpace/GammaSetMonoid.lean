import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.GammaParts

/-!
# Special `Γ`-sets are commutative monoids

A `Γ`-set whose Segal maps are bijections is the `Γ`-set of a commutative monoid on its value at
`⟨1⟩`.

## Main definitions

* `CobordismGeneral.GammaSetMonoid.addCommMonoid`: the monoid on the value at `⟨1⟩`.
* `CobordismGeneral.GammaSetMonoid.toGammaSet`: the comparison with the `Γ`-set of that monoid.
-/

universe u

open CategoryTheory HigherCat

namespace CobordismGeneral

namespace GammaSetMonoid

open GammaHom

variable (S : SegalGamma ⥤ Type u)

/-- The components of an element of a `Γ`-set at `⟨m⟩` under the Segal morphisms. -/
def components (m : ℕ) (x : S.obj m) (i : Fin m) : S.obj (1 : ℕ) :=
  S.map (SegalGamma.segalMorphism m i) x

/-- The empty part factors through `⟨0⟩`. -/
theorem ofPart_empty (m : ℕ) :
    ofPart (∅ : Finset (Fin m)) =
      (InducedCategory.homMk { toFun := fun _ => (0 : Fin 1), map_point := rfl } :
        @Quiver.Hom SegalGamma _ m (0 : ℕ)) ≫ SegalGamma.fromZero :=
  ext_succ fun j => by
    show (if j ∈ (∅ : Finset (Fin m)) then (1 : Fin 2) else 0) = 0
    simp

/-- The fibre of a pointed map over an element other than the base point. -/
theorem comp_segalMorphism {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (j : Fin k) :
    f ≫ SegalGamma.segalMorphism k j =
      ofPart (Finset.univ.filter fun i => f.hom.toFun i.succ = j.succ) :=
  ext_succ fun i => by
    show (if (f.hom.toFun i.succ).val = j.succ.val then (1 : Fin 2) else 0) =
      if i ∈ Finset.univ.filter (fun i => f.hom.toFun i.succ = j.succ) then 1 else 0
    simp [Fin.ext_iff]

variable {S} (h : ∀ m, Function.Bijective (components S m))

/-- The sum of two elements: the fold of the pair that has them as components. -/
noncomputable def add (a b : S.obj (1 : ℕ)) : S.obj (1 : ℕ) :=
  S.map SegalGamma.fold ((Equiv.ofBijective _ (h 2)).symm ![a, b])

/-- The zero: the image of the element at `⟨0⟩`. -/
noncomputable def zero : S.obj (1 : ℕ) :=
  S.map SegalGamma.fromZero ((Equiv.ofBijective _ (h 0)).symm Fin.elim0)

include h in
/-- The fold of a pair is the sum of its components. -/
theorem map_fold (y : S.obj (2 : ℕ)) :
    S.map SegalGamma.fold y = add h (components S 2 y 0) (components S 2 y 1) := by
  refine congrArg (S.map SegalGamma.fold) ?_
  refine ((Equiv.ofBijective _ (h 2)).symm_apply_eq.2 (funext fun i => ?_)).symm
  fin_cases i <;> rfl

/-- The parts of a disjoint union add up. -/
theorem map_ofPart_union {m : ℕ} (x : S.obj m) {T U : Finset (Fin m)} (hTU : Disjoint T U) :
    S.map (ofPart (T ∪ U)) x = add h (S.map (ofPart T) x) (S.map (ofPart U) x) := by
  rw [← ofParts_comp_fold T U, ← ofParts_comp_fst T U, ← ofParts_comp_snd hTU,
    Functor.map_comp_apply, Functor.map_comp_apply, Functor.map_comp_apply, map_fold h]
  rfl

/-- The empty part gives the zero. -/
theorem map_ofPart_empty {m : ℕ} (x : S.obj m) :
    S.map (ofPart (∅ : Finset (Fin m))) x = zero h := by
  rw [ofPart_empty, Functor.map_comp_apply]
  exact congrArg (S.map SegalGamma.fromZero)
    ((h 0).1 (funext fun i => i.elim0))

/-- The element of the value at `⟨m⟩` with given components. -/
noncomputable def tuple {m : ℕ} (a : Fin m → S.obj (1 : ℕ)) : S.obj m :=
  (Equiv.ofBijective _ (h m)).symm a

/-- A one-element part of a tuple picks its component. -/
theorem map_ofPart_singleton {m : ℕ} (a : Fin m → S.obj (1 : ℕ)) (i : Fin m) :
    S.map (ofPart {i}) (tuple h a) = a i := by
  rw [← segalMorphism_eq_ofPart]
  exact congrFun ((Equiv.ofBijective _ (h m)).apply_symm_apply a) i

/-- The value at `⟨1⟩` of a special `Γ`-set as a commutative monoid. -/
@[implicit_reducible]
noncomputable def addCommMonoid : AddCommMonoid (S.obj (1 : ℕ)) where
  add := add h
  zero := zero h
  nsmul := @nsmulRec _ ⟨zero h⟩ ⟨add h⟩
  zero_add a := by
    have e := map_ofPart_union h (tuple h fun _ : Fin 1 => a)
      (Finset.disjoint_empty_left {(0 : Fin 1)})
    rw [Finset.empty_union, map_ofPart_singleton, map_ofPart_empty h] at e
    exact e.symm
  add_zero a := by
    have e := map_ofPart_union h (tuple h fun _ : Fin 1 => a)
      (Finset.disjoint_empty_right {(0 : Fin 1)})
    rw [Finset.union_empty, map_ofPart_singleton, map_ofPart_empty h] at e
    exact e.symm
  add_comm a b := by
    let x := tuple h ![a, b]
    have e₁ := map_ofPart_union h x (T := {0}) (U := {1}) (by decide)
    have e₂ := map_ofPart_union h x (T := {1}) (U := {0}) (by decide)
    rw [Finset.union_comm] at e₂
    rw [map_ofPart_singleton, map_ofPart_singleton] at e₁ e₂
    exact e₁.symm.trans e₂
  add_assoc a b c := by
    let x := tuple h ![a, b, c]
    have e₁ := map_ofPart_union h x (T := {0}) (U := {1}) (by decide)
    have e₂ := map_ofPart_union h x (T := {1}) (U := {2}) (by decide)
    have e₃ := map_ofPart_union h x (T := {0} ∪ {1}) (U := {2}) (by decide)
    have e₄ := map_ofPart_union h x (T := {0}) (U := {1} ∪ {2}) (by decide)
    rw [e₁] at e₃
    rw [e₂] at e₄
    rw [map_ofPart_singleton, map_ofPart_singleton, map_ofPart_singleton] at e₃ e₄
    rw [← Finset.union_assoc] at e₄
    exact e₃.symm.trans e₄

/-- An action of a map is the sum over the fibres. -/
theorem components_map {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (x : S.obj m) :
    letI := addCommMonoid h
    components S k (S.map f x) = gammaPush f.hom.toFun (components S m x) := by
  let _ := addCommMonoid h
  have key : ∀ T : Finset (Fin m), S.map (ofPart T) x = ∑ i ∈ T, components S m x i := by
    intro T
    induction T using Finset.induction with
    | empty => exact map_ofPart_empty h x
    | @insert i T hi ih =>
      rw [Finset.insert_eq, map_ofPart_union h x (Finset.disjoint_singleton_left.2 hi),
        ← segalMorphism_eq_ofPart, ih, ← Finset.insert_eq, Finset.sum_insert hi]
      rfl
  funext j
  rw [components, ← Functor.map_comp_apply, comp_segalMorphism, key, gammaPush,
    Finset.sum_filter]

/-- A special `Γ`-set maps to the `Γ`-set of its monoid by taking components. -/
noncomputable def toGammaSet :
    letI := addCommMonoid h
    S ⟶ gammaSet.obj (AddCommMonCat.of (S.obj (1 : ℕ))) :=
  letI := addCommMonoid h
  { app := fun m => ↾components S m
    naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x => components_map h f x }

end GammaSetMonoid

end CobordismGeneral
