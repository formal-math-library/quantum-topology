import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Special functors on finite based sets

A functor `F` from finite based sets to sets is special if its value at `⟨n⟩` is the `n`-th power of
its value at `⟨1⟩`.  Then `F⟨1⟩` is a commutative monoid, and a map of based sets takes the products
of the components over its fibres.

Original citation: Segal, Categories and cohomology theories.
See more: Santhanam, Units of equivariant ring spectra, arXiv:0912.4346, Definition 9.1 (after
Segal, 1974); Mandell, An inverse K-theory functor, arXiv:1002.3622.

## Main definitions and results

* `ComplementaryLemmas.SpecialFunctor.IsSpecial`: special functors.
* `ComplementaryLemmas.SpecialFunctor.IsSpecial.commMonoid`: the commutative monoid `F⟨1⟩`.
* `ComplementaryLemmas.SpecialFunctor.IsInvertible`: its units, described without the product.
* `ComplementaryLemmas.SpecialFunctor.IsSpecial.isInvertible_map`: tuples of units are stable under maps of
  based sets.
-/

universe w

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.SpecialFunctor

/-- The based set `⟨n⟩`. -/
abbrev fin (n : ℕ) : FinBasedSet.Skel := n

/-- The based map given by a partial map. -/
def ofPartial {m n : ℕ} (f : Fin m → Option (Fin n)) : fin m ⟶ fin n :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun x => x.bind f, rfl⟩)

/-- The partial map of a based map. -/
abbrev partialMap {m n : ℕ} (f : fin m ⟶ fin n) (i : Fin m) : Option (Fin n) :=
  f.hom.hom.toFun (some i)

/-- Maps of based sets are equal if they agree on the points. -/
theorem hom_ext {m n : ℕ} {f g : fin m ⟶ fin n} (h : ∀ i, partialMap f i = partialMap g i) :
    f = g := by
  refine InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x => ?_)))
  cases x with
  | none => exact f.hom.hom.map_point.trans g.hom.hom.map_point.symm
  | some i => exact h i

/-- The partial map of a composite. -/
theorem partialMap_comp {l m n : ℕ} (f : fin l ⟶ fin m) (g : fin m ⟶ fin n) (i : Fin l) :
    partialMap (f ≫ g) i = (partialMap f i).bind (partialMap g) := by
  change g.hom.hom.toFun (f.hom.hom.toFun (some i)) = _
  cases h : f.hom.hom.toFun (some i) with
  | none =>
    rw [partialMap, h]
    exact g.hom.hom.map_point
  | some j => rw [partialMap, h]; rfl

/-- The map `⟨n⟩ → ⟨1⟩` that keeps the points of a subset and sends all others to the base point. -/
def char {n : ℕ} (S : Finset (Fin n)) : fin n ⟶ fin 1 :=
  ofPartial fun i => if i ∈ S then some 0 else none

/-- The inert maps are maps of subsets. -/
theorem rho_eq {n : ℕ} (i : Fin n) : FinBasedSet.rho n i = char {i} :=
  hom_ext fun j => by simp [partialMap, FinBasedSet.rho, char, ofPartial]

/-- The map that joins all points is the map of a subset. -/
theorem fold_eq (n : ℕ) : FinBasedSet.fold n = char Finset.univ :=
  hom_ext fun j => by simp [partialMap, FinBasedSet.fold, char, ofPartial]

/-- A based map, followed by the map of a subset. -/
theorem comp_char {m n : ℕ} (f : fin m ⟶ fin n) (S : Finset (Fin n)) :
    f ≫ char S = char {i | ∃ j ∈ S, partialMap f i = some j} := by
  refine hom_ext fun i => ?_
  rw [partialMap_comp]
  change (partialMap f i).bind (fun k => if k ∈ S then some 0 else none) = if i ∈ _ then _ else _
  cases h : partialMap f i <;> simp [h]

variable (F : FinBasedSet.Skel ⥤ Type w)

/-- A functor on finite based sets is special if its value at `⟨n⟩` is the `n`-th power of its value
at `⟨1⟩`. -/
def IsSpecial : Prop :=
  ∀ n : ℕ, Function.Bijective fun (x : F.obj (fin n)) (i : Fin n) => F.map (FinBasedSet.rho n i) x

variable {F}

/-- The identity of `⟨1⟩` is the map of a subset. -/
theorem map_char_zero (a : F.obj (fin 1)) : F.map (char {0}) a = a := by
  have h : char {(0 : Fin 1)} = 𝟙 (fin 1) := hom_ext fun i => by
    obtain rfl := Subsingleton.elim i 0
    rfl
  rw [h, Functor.map_id_apply]

namespace IsSpecial

variable (hF : IsSpecial F)

/-- The element of `F⟨n⟩` with given components. -/
def tuple {n : ℕ} (a : Fin n → F.obj (fin 1)) : F.obj (fin n) :=
  (hF n).2 a |>.choose

/-- The components of a tuple. -/
theorem map_char_tuple {n : ℕ} (a : Fin n → F.obj (fin 1)) (i : Fin n) :
    F.map (char {i}) (hF.tuple a) = a i :=
  (congrArg (fun f => F.map f (hF.tuple a)) (rho_eq i).symm).trans
    (congrFun ((hF n).2 a).choose_spec i)

include hF in
/-- Elements with the same components are equal. -/
theorem ext {n : ℕ} {x y : F.obj (fin n)} (h : ∀ i, F.map (char {i}) x = F.map (char {i}) y) :
    x = y :=
  (hF n).1 (funext fun i => by simpa only [rho_eq] using h i)

/-- The product of two elements. -/
def mul (a b : F.obj (fin 1)) : F.obj (fin 1) :=
  F.map (char Finset.univ) (hF.tuple ![a, b])

/-- Natural maps keep products. -/
theorem app_mul {G : FinBasedSet.Skel ⥤ Type w} (hG : IsSpecial G) (α : F ⟶ G)
    (a b : F.obj (fin 1)) : α.app _ (hF.mul a b) = hG.mul (α.app _ a) (α.app _ b) := by
  refine (NatTrans.naturality_apply α _ _).trans (congrArg _ (hG.ext fun i => ?_))
  rw [map_char_tuple, ← NatTrans.naturality_apply, map_char_tuple]
  fin_cases i <;> rfl

/-- The unit. -/
def one : F.obj (fin 1) :=
  F.map (char ∅) (hF.tuple ![])

/-- The map of a disjoint union is the product. -/
theorem map_char_union {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) (x : F.obj (fin n)) :
    F.map (char (S ∪ T)) x = hF.mul (F.map (char S) x) (F.map (char T) x) := by
  let g : fin n ⟶ fin 2 :=
    ofPartial fun i => if i ∈ S then some 0 else if i ∈ T then some 1 else none
  have hg (i : Fin n) : partialMap g i = if i ∈ S then some 0 else if i ∈ T then some 1 else none :=
    rfl
  have h₀ : g ≫ char {0} = char S := by
    rw [comp_char]
    congr 1
    ext i
    by_cases hS : i ∈ S <;> simp [hg, hS]
  have h₁ : g ≫ char {1} = char T := by
    rw [comp_char]
    congr 1
    ext i
    by_cases hT : i ∈ T
    · simp [hg, Finset.disjoint_right.1 h hT, hT]
    · by_cases hS : i ∈ S <;> simp [hg, hS, hT]
  have h₂ : g ≫ char Finset.univ = char (S ∪ T) := by
    rw [comp_char]
    congr 1
    ext i
    by_cases hS : i ∈ S
    · simp [hg, hS]
    · by_cases hT : i ∈ T <;> simp [hg, hS, hT]
  have key : F.map g x = hF.tuple ![F.map (char S) x, F.map (char T) x] := by
    refine hF.ext fun i => ?_
    rw [map_char_tuple, ← Functor.map_comp_apply]
    fin_cases i
    · exact congrArg (fun f => F.map f x) h₀
    · exact congrArg (fun f => F.map f x) h₁
  rw [mul, ← key, ← Functor.map_comp_apply, h₂]

/-- The map of the empty subset is constant. -/
theorem map_char_empty {n : ℕ} (x : F.obj (fin n)) : F.map (char ∅) x = hF.one := by
  have h : (ofPartial fun _ => none : fin n ⟶ fin 0) ≫ char ∅ = char ∅ := by
    rw [comp_char]
    congr 1
    ext i
    simp
  rw [← h, Functor.map_comp_apply]
  exact congrArg _ (hF.ext fun i => i.elim0)

/-- Natural maps keep the unit. -/
theorem app_one {G : FinBasedSet.Skel ⥤ Type w} (hG : IsSpecial G) (α : F ⟶ G) :
    α.app _ hF.one = hG.one :=
  (NatTrans.naturality_apply α _ _).trans (hG.map_char_empty _)

/-- The commutative monoid `F⟨1⟩` of a special functor. -/
abbrev commMonoid : CommMonoid (F.obj (fin 1)) where
  mul := hF.mul
  one := hF.one
  mul_comm a b := by
    let x := hF.tuple ![a, b]
    have h := hF.map_char_union (S := {0}) (T := {1}) (by simp) x
    have h' := hF.map_char_union (S := {1}) (T := {0}) (by simp) x
    rw [map_char_tuple, map_char_tuple] at h h'
    exact h.symm.trans ((congrArg (fun S => F.map (char S) x) (Finset.union_comm _ _)).trans h')
  mul_assoc a b c := by
    let x := hF.tuple ![a, b, c]
    have h := hF.map_char_union (S := {0}) (T := {1}) (by simp) x
    have h' := hF.map_char_union (S := {1}) (T := {2}) (by simp) x
    have k := hF.map_char_union (S := {0} ∪ {1}) (T := {2}) (by simp) x
    have k' := hF.map_char_union (S := {0}) (T := {1} ∪ {2}) (by simp) x
    rw [h] at k
    rw [h'] at k'
    rw [map_char_tuple, map_char_tuple, map_char_tuple] at k k'
    exact k.symm.trans ((congrArg (fun S => F.map (char S) x) (Finset.union_assoc _ _ _)).trans k')
  one_mul a := by
    have h := hF.map_char_union (S := ∅) (T := {0}) (by simp) a
    rw [map_char_empty, Finset.empty_union, map_char_zero] at h
    exact h.symm
  mul_one a := by
    have h := hF.map_char_union (S := {0}) (T := ∅) (by simp) a
    rw [map_char_empty, Finset.union_empty, map_char_zero] at h
    exact h.symm

/-- **The map of a subset takes the product of the components in it.** -/
theorem map_char {n : ℕ} (S : Finset (Fin n)) (x : F.obj (fin n)) :
    letI := hF.commMonoid
    F.map (char S) x = ∏ i ∈ S, F.map (char {i}) x := by
  let := hF.commMonoid
  induction S using Finset.induction with
  | empty => exact hF.map_char_empty x
  | insert a S ha h =>
    rw [Finset.prod_insert ha, ← h, Finset.insert_eq]
    exact hF.map_char_union (Finset.disjoint_singleton_left.2 ha) x

end IsSpecial

variable (F) in
/-- An element `a` of `F⟨1⟩` is invertible if an element of `F⟨2⟩` has first component `a` and
product `1`. -/
def IsInvertible (a : F.obj (fin 1)) : Prop :=
  ∃ z : F.obj (fin 2), F.map (FinBasedSet.rho 2 0) z = a ∧
    F.map (FinBasedSet.fold 2) z = F.map (char ∅) z

/-- Natural maps keep invertible elements. -/
theorem IsInvertible.app {G : FinBasedSet.Skel ⥤ Type w} (α : F ⟶ G) {a : F.obj (fin 1)}
    (ha : IsInvertible F a) : IsInvertible G (α.app _ a) := by
  obtain ⟨z, rfl, hz⟩ := ha
  refine ⟨α.app _ z, (NatTrans.naturality_apply α _ z).symm, ?_⟩
  rw [← NatTrans.naturality_apply, hz, NatTrans.naturality_apply]

namespace IsSpecial

variable (hF : IsSpecial F)

/-- The product of the components. -/
theorem map_fold_two (z : F.obj (fin 2)) :
    F.map (FinBasedSet.fold 2) z = hF.mul (F.map (char {0}) z) (F.map (char {1}) z) :=
  (congrArg (fun f => F.map f z) (fold_eq 2)).trans
    (hF.map_char_union (S := {0}) (T := {1}) (by simp) z)

/-- An element is invertible exactly when it has an inverse. -/
theorem isInvertible_iff_exists (a : F.obj (fin 1)) :
    IsInvertible F a ↔ ∃ b, hF.mul a b = hF.one := by
  constructor
  · rintro ⟨z, rfl, hz⟩
    rw [hF.map_fold_two, hF.map_char_empty] at hz
    exact ⟨_, (congrArg (fun f => hF.mul (F.map f z) _) (rho_eq 0)).trans hz⟩
  · rintro ⟨b, hb⟩
    refine ⟨hF.tuple ![a, b], ?_, ?_⟩
    · exact (congrArg (fun f => F.map f _) (rho_eq 0)).trans (hF.map_char_tuple _ 0)
    · rw [hF.map_fold_two, hF.map_char_empty, hF.map_char_tuple, hF.map_char_tuple]
      exact hb

/-- The invertible elements are the units of the monoid. -/
theorem isInvertible_iff (a : F.obj (fin 1)) :
    letI := hF.commMonoid
    IsInvertible F a ↔ IsUnit a := by
  let := hF.commMonoid
  exact (hF.isInvertible_iff_exists a).trans isUnit_iff_exists_inv.symm

include hF

/-- The elements with invertible components are stable under the maps of based sets. -/
theorem isInvertible_map {m n : ℕ} (f : fin m ⟶ fin n) {x : F.obj (fin m)}
    (hx : ∀ i, IsInvertible F (F.map (FinBasedSet.rho m i) x)) (j : Fin n) :
    IsInvertible F (F.map (FinBasedSet.rho n j) (F.map f x)) := by
  let := hF.commMonoid
  rw [← Functor.map_comp_apply, rho_eq, comp_char, hF.map_char, hF.isInvertible_iff]
  refine IsUnit.prod_iff.2 fun i _ => (hF.isInvertible_iff _).1 ?_
  rw [← rho_eq]
  exact hx i

/-- If all elements are invertible, an element of `F⟨2⟩` is given by its first component and its
product. -/
theorem bijective_fold (h : ∀ a, IsInvertible F a) :
    Function.Bijective fun x : F.obj (fin 2) =>
      (F.map (FinBasedSet.rho 2 0) x, F.map (FinBasedSet.fold 2) x) := by
  let := hF.commMonoid
  constructor
  · intro x y hxy
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hxy
    rw [rho_eq] at h₁
    rw [hF.map_fold_two, hF.map_fold_two, h₁] at h₂
    refine hF.ext fun i => ?_
    fin_cases i
    · exact h₁
    · exact ((hF.isInvertible_iff _).1 (h _)).mul_left_cancel h₂
  · rintro ⟨a, b⟩
    obtain ⟨c, hc⟩ := ((hF.isInvertible_iff a).1 (h _)).exists_right_inv
    refine ⟨hF.tuple ![a, c * b], Prod.ext ?_ ?_⟩
    · refine (congrArg (fun f => F.map f _) (rho_eq 0)).trans (hF.map_char_tuple _ 0)
    · refine (hF.map_fold_two _).trans ?_
      rw [hF.map_char_tuple, hF.map_char_tuple]
      exact (mul_assoc a c b).symm.trans (by rw [hc, one_mul])

end IsSpecial

end ComplementaryLemmas.SpecialFunctor

end
