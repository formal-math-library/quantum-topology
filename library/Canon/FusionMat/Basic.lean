/-
The matrix model of a semisimple linear category with a tensor product given by
multiplicity-free fusion rules and F-symbols.

Labels `S` index the simple objects.  An object is a finite family of labels in `Option S`,
where `none` marks a zero summand; a morphism is a matrix (rows: source, columns: target) that
vanishes unless the two labels agree and are not `none`.  The tensor product of two objects is
indexed by triples (index, index, label); the triple `(i, j, u)` carries the label `u` when `u`
is admissible for the labels of `i` and `j`, and is a zero summand otherwise.  The associativity
morphisms have the F-symbols as entries, in the conventions of `Canon.Lemmas.FSymbol.Basic`.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.Submodule.Defs

universe u v

open CategoryTheory

namespace FusionMat

open scoped Classical

/-- A finite family of labels: an index type, its finiteness, and the label of each index.
The label `none` marks a zero summand. -/
def Obj (_k : Type v) (S : Type u) : Type (u + 1) :=
  Σ ι : Type u, Fintype ι × (ι → Option S)

variable {k : Type v} [CommRing k] {S : Type u}

/-- The finiteness of the index type of an object. -/
@[reducible] def Obj.fintype (X : Obj k S) : Fintype X.1 := X.2.1

attribute [local instance] Obj.fintype

/-- The matrices that vanish unless the row label and the column label agree and are not
`none`. -/
def homSubmodule (X Y : Obj k S) : Submodule k (Matrix X.1 Y.1 k) where
  carrier := {M | ∀ i j, ¬(X.2.2 i = Y.2.2 j ∧ X.2.2 i ≠ none) → M i j = 0}
  add_mem' := fun ha hb i j h => by simp [ha i j h, hb i j h]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ hM i j h => by simp [hM i j h]

/-- The identity matrix on the indices whose label is not `none`. -/
noncomputable def idMat (X : Obj k S) : Matrix X.1 X.1 k :=
  fun i j => if i = j ∧ X.2.2 i ≠ none then 1 else 0

theorem idMat_mem (X : Obj k S) : idMat X ∈ homSubmodule X X := by
  intro i j h
  simp only [idMat]
  rw [if_neg]
  rintro ⟨rfl, hi⟩
  exact h ⟨rfl, hi⟩

theorem mul_mem {X Y Z : Obj k S} {M : Matrix X.1 Y.1 k} {M' : Matrix Y.1 Z.1 k}
    (hM : M ∈ homSubmodule X Y) (hM' : M' ∈ homSubmodule Y Z) : M * M' ∈ homSubmodule X Z := by
  intro i l h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h1 : X.2.2 i = Y.2.2 j ∧ X.2.2 i ≠ none
  · by_cases h2 : Y.2.2 j = Z.2.2 l ∧ Y.2.2 j ≠ none
    · exact absurd ⟨h1.1.trans h2.1, h1.2⟩ h
    · rw [hM' j l h2, mul_zero]
  · rw [hM i j h1, zero_mul]

theorem idMat_mul {X Y : Obj k S} {M : Matrix X.1 Y.1 k} (hM : M ∈ homSubmodule X Y) :
    idMat X * M = M := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [idMat]
  by_cases hi : X.2.2 i ≠ none
  · simp [hi]
  · have : M i j = 0 := hM i j (fun h => hi h.2)
    simp [hi, this]

theorem mul_idMat {X Y : Obj k S} {M : Matrix X.1 Y.1 k} (hM : M ∈ homSubmodule X Y) :
    M * idMat Y = M := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hj : Y.2.2 j = none
    · simp [idMat, hj, hM i j (fun h => h.2 (h.1.trans hj))]
    · simp [idMat, hj]
  · intro b _ hb
    simp [idMat, hb]
  · simp

noncomputable instance category : Category.{max u v} (Obj k S) where
  Hom X Y := homSubmodule X Y
  id X := ⟨idMat X, idMat_mem X⟩
  comp f g := ⟨f.1 * g.1, mul_mem f.2 g.2⟩
  id_comp f := Subtype.ext (idMat_mul f.2)
  comp_id f := Subtype.ext (mul_idMat f.2)
  assoc f g h := Subtype.ext (Matrix.mul_assoc f.1 g.1 h.1)

instance preadditive : Preadditive (Obj k S) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSubmodule X Y))
  add_comp _ _ _ f f' g := Subtype.ext (Matrix.add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Matrix.mul_add f.1 g.1 g'.1)

instance linear : Linear k (Obj k S) where
  homModule X Y := inferInstanceAs (Module k (homSubmodule X Y))
  smul_comp _ _ _ r f g := Subtype.ext (Matrix.smul_mul r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Matrix.mul_smul f.1 r g.1)

variable [Fintype S] [DecidableEq S] (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)]

/-- The label of the summand `u` of the tensor product of two summands with labels `s` and `t`:
it is `u` when `u` is admissible for `s` and `t`, and the summand is zero otherwise. -/
def tensorLabel : Option S → Option S → S → Option S
  | some s, some t, u => if N s t u then some u else none
  | _, _, _ => none

/-- The tensor product of two objects: the summands are indexed by triples of an index of
each factor and a label. -/
@[reducible] def tensorObj (X Y : Obj k S) : Obj k S :=
  ⟨X.1 × Y.1 × S, inferInstance, fun p => tensorLabel N (X.2.2 p.1) (Y.2.2 p.2.1) p.2.2⟩

/-- The matrix of the tensor product of two morphisms: on each non-zero summand `u` it is the
Kronecker product of the two matrices. -/
noncomputable def tensorMat {X X' Y Y' : Obj k S} (M : Matrix X.1 X'.1 k) (M' : Matrix Y.1 Y'.1 k) :
    Matrix (X.1 × Y.1 × S) (X'.1 × Y'.1 × S) k :=
  fun (i, j, u) (i', j', u') =>
    if u = u' ∧ tensorLabel N (X.2.2 i) (Y.2.2 j) u ≠ none then M i i' * M' j j' else 0

/-- The F-symbol `F s t u v x y` on admissible labels (`x` in `s ⊗ t`, `v` in `x ⊗ u`, `y` in
`t ⊗ u`, `v` in `s ⊗ y`), and zero otherwise, in particular when a label is `none`. -/
def adm (F : S → S → S → S → S → S → k) : Option S → Option S → Option S → S → S → S → k
  | some s, some t, some u, v, x, y =>
    if N s t x ∧ N x u v ∧ N t u y ∧ N s y v then F s t u v x y else 0
  | _, _, _, _, _, _ => 0

/-- The matrix of the associativity morphism `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)`: the entry from the
summand `v` through the channel `x` of `X ⊗ Y` to the summand `v` through the channel `y` of
`Y ⊗ Z` is the F-symbol `F s t u v x y`, for the labels `s`, `t`, `u` of the three indices. -/
noncomputable def assocMat (F : S → S → S → S → S → S → k) (X Y Z : Obj k S) :
    Matrix ((X.1 × Y.1 × S) × Z.1 × S) (X.1 × (Y.1 × Z.1 × S) × S) k :=
  fun ((i, j, x), l, v) (i', (j', l', y), v') =>
    if i = i' ∧ j = j' ∧ l = l' ∧ v = v' then adm N F (X.2.2 i) (Y.2.2 j) (Z.2.2 l) v x y else 0

/-- The matrix of the inverse associativity morphism `X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z`, with entries
`G s t u v y x`. -/
noncomputable def assocInvMat (G : S → S → S → S → S → S → k) (X Y Z : Obj k S) :
    Matrix (X.1 × (Y.1 × Z.1 × S) × S) ((X.1 × Y.1 × S) × Z.1 × S) k :=
  fun (i', (j', l', y), v') ((i, j, x), l, v) =>
    if i = i' ∧ j = j' ∧ l = l' ∧ v = v' then
      adm N (fun s t u v x y => G s t u v y x) (X.2.2 i) (Y.2.2 j) (Z.2.2 l) v x y else 0

/-- The unit object: one summand, with the label `e`. -/
def unitObj (e : S) : Obj k S :=
  ⟨PUnit, inferInstance, fun _ => some e⟩

/-- The matrix of the unit morphism `𝟙 ⊗ X ⟶ X`: the summand `u` over an index of label `u`
is sent identically to that index. -/
noncomputable def lUnitorMat (e : S) (X : Obj k S) : Matrix (PUnit.{u + 1} × X.1 × S) X.1 k :=
  fun (_, i, u) i' => if i = i' ∧ X.2.2 i = some u ∧ N e u u then 1 else 0

/-- The matrix of the unit morphism `X ⟶ 𝟙 ⊗ X`. -/
noncomputable def lUnitorInvMat (e : S) (X : Obj k S) : Matrix X.1 (PUnit.{u + 1} × X.1 × S) k :=
  fun i' (_, i, u) => if i = i' ∧ X.2.2 i = some u ∧ N e u u then 1 else 0

/-- The matrix of the unit morphism `X ⊗ 𝟙 ⟶ X`. -/
noncomputable def rUnitorMat (e : S) (X : Obj k S) : Matrix (X.1 × PUnit.{u + 1} × S) X.1 k :=
  fun (i, _, u) i' => if i = i' ∧ X.2.2 i = some u ∧ N u e u then 1 else 0

/-- The matrix of the unit morphism `X ⟶ X ⊗ 𝟙`. -/
noncomputable def rUnitorInvMat (e : S) (X : Obj k S) : Matrix X.1 (X.1 × PUnit.{u + 1} × S) k :=
  fun i' (i, _, u) => if i = i' ∧ X.2.2 i = some u ∧ N u e u then 1 else 0

theorem tensorMat_mem {X X' Y Y' : Obj k S} {M : Matrix X.1 X'.1 k} {M' : Matrix Y.1 Y'.1 k}
    (hM : M ∈ homSubmodule X X') (hM' : M' ∈ homSubmodule Y Y') :
    tensorMat N M M' ∈ homSubmodule (tensorObj N X Y) (tensorObj N X' Y') := by
  rintro ⟨i, j, u⟩ ⟨i', j', u'⟩ h
  simp only [tensorMat]
  split_ifs with hc
  · obtain ⟨rfl, hne⟩ := hc
    by_cases h1 : X.2.2 i = X'.2.2 i' ∧ X.2.2 i ≠ none
    · by_cases h2 : Y.2.2 j = Y'.2.2 j' ∧ Y.2.2 j ≠ none
      · refine absurd ⟨?_, hne⟩ h
        simp only [h1.1, h2.1]
      · rw [hM' j j' h2, mul_zero]
    · rw [hM i i' h1, zero_mul]
  · rfl

omit [Fintype S] [DecidableEq S] in
theorem adm_ne_zero {F : S → S → S → S → S → S → k} {a b c : Option S} {v x y : S}
    (h : adm N F a b c v x y ≠ 0) :
    ∃ s t u, a = some s ∧ b = some t ∧ c = some u ∧ N s t x ∧ N x u v ∧ N t u y ∧ N s y v := by
  rcases a with _ | s <;> rcases b with _ | t <;> rcases c with _ | u <;>
    simp only [adm, ne_eq, not_true_eq_false] at h
  by_cases hc : N s t x ∧ N x u v ∧ N t u y ∧ N s y v
  · exact ⟨s, t, u, rfl, rfl, rfl, hc⟩
  · rw [if_neg hc] at h
    exact absurd rfl h

theorem assocMat_mem (F : S → S → S → S → S → S → k) (X Y Z : Obj k S) :
    assocMat N F X Y Z ∈
      homSubmodule (tensorObj N (tensorObj N X Y) Z) (tensorObj N X (tensorObj N Y Z)) := by
  rintro ⟨⟨i, j, x⟩, l, v⟩ ⟨i', ⟨j', l', y⟩, v'⟩ h
  simp only [assocMat]
  split_ifs with hc
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    by_contra hne
    obtain ⟨s, t, u, hs, ht, hu, h1, h2, h3, h4⟩ := adm_ne_zero N hne
    refine h ?_
    simp [tensorLabel, hs, ht, hu, h1, h2, h3, h4]
  · rfl

theorem assocInvMat_mem (G : S → S → S → S → S → S → k) (X Y Z : Obj k S) :
    assocInvMat N G X Y Z ∈
      homSubmodule (tensorObj N X (tensorObj N Y Z)) (tensorObj N (tensorObj N X Y) Z) := by
  rintro ⟨i', ⟨j', l', y⟩, v'⟩ ⟨⟨i, j, x⟩, l, v⟩ h
  simp only [assocInvMat]
  split_ifs with hc
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    by_contra hne
    obtain ⟨s, t, u, hs, ht, hu, h1, h2, h3, h4⟩ := adm_ne_zero N hne
    refine h ?_
    simp [tensorLabel, hs, ht, hu, h1, h2, h3, h4]
  · rfl

theorem lUnitorMat_mem (e : S) (X : Obj k S) :
    lUnitorMat N e X ∈ homSubmodule (tensorObj N (unitObj e) X) X := by
  rintro ⟨_, i, u⟩ i' h
  simp only [lUnitorMat]
  split_ifs with hc
  · obtain ⟨rfl, hi, hN⟩ := hc
    refine absurd ?_ h
    simp [tensorLabel, unitObj, hi, hN]
  · rfl

theorem lUnitorInvMat_mem (e : S) (X : Obj k S) :
    lUnitorInvMat N e X ∈ homSubmodule X (tensorObj N (unitObj e) X) := by
  rintro i' ⟨_, i, u⟩ h
  simp only [lUnitorInvMat]
  split_ifs with hc
  · obtain ⟨rfl, hi, hN⟩ := hc
    refine absurd ?_ h
    simp [tensorLabel, unitObj, hi, hN]
  · rfl

theorem rUnitorMat_mem (e : S) (X : Obj k S) :
    rUnitorMat N e X ∈ homSubmodule (tensorObj N X (unitObj e)) X := by
  rintro ⟨i, _, u⟩ i' h
  simp only [rUnitorMat]
  split_ifs with hc
  · obtain ⟨rfl, hi, hN⟩ := hc
    refine absurd ?_ h
    simp [tensorLabel, unitObj, hi, hN]
  · rfl

theorem rUnitorInvMat_mem (e : S) (X : Obj k S) :
    rUnitorInvMat N e X ∈ homSubmodule X (tensorObj N X (unitObj e)) := by
  rintro i' ⟨i, _, u⟩ h
  simp only [rUnitorInvMat]
  split_ifs with hc
  · obtain ⟨rfl, hi, hN⟩ := hc
    refine absurd ?_ h
    simp [tensorLabel, unitObj, hi, hN]
  · rfl

/-- The tensor product of two morphisms. -/
noncomputable def tensorHom {X X' Y Y' : Obj k S} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj N X Y ⟶ tensorObj N X' Y' :=
  ⟨tensorMat N f.1 g.1, tensorMat_mem N f.2 g.2⟩

/-- The associativity morphism `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)` with the F-symbols `F`. -/
noncomputable def assocHom (F : S → S → S → S → S → S → k) (X Y Z : Obj k S) :
    tensorObj N (tensorObj N X Y) Z ⟶ tensorObj N X (tensorObj N Y Z) :=
  ⟨assocMat N F X Y Z, assocMat_mem N F X Y Z⟩

/-- The morphism `X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z` with the inverse F-symbols `G`. -/
noncomputable def assocInv (G : S → S → S → S → S → S → k) (X Y Z : Obj k S) :
    tensorObj N X (tensorObj N Y Z) ⟶ tensorObj N (tensorObj N X Y) Z :=
  ⟨assocInvMat N G X Y Z, assocInvMat_mem N G X Y Z⟩

/-- The unit morphism `𝟙 ⊗ X ⟶ X`. -/
noncomputable def lUnitorHom (e : S) (X : Obj k S) : tensorObj N (unitObj e) X ⟶ X :=
  ⟨lUnitorMat N e X, lUnitorMat_mem N e X⟩

/-- The unit morphism `X ⟶ 𝟙 ⊗ X`. -/
noncomputable def lUnitorInv (e : S) (X : Obj k S) : X ⟶ tensorObj N (unitObj e) X :=
  ⟨lUnitorInvMat N e X, lUnitorInvMat_mem N e X⟩

/-- The unit morphism `X ⊗ 𝟙 ⟶ X`. -/
noncomputable def rUnitorHom (e : S) (X : Obj k S) : tensorObj N X (unitObj e) ⟶ X :=
  ⟨rUnitorMat N e X, rUnitorMat_mem N e X⟩

/-- The unit morphism `X ⟶ X ⊗ 𝟙`. -/
noncomputable def rUnitorInv (e : S) (X : Obj k S) : X ⟶ tensorObj N X (unitObj e) :=
  ⟨rUnitorInvMat N e X, rUnitorInvMat_mem N e X⟩

end FusionMat
