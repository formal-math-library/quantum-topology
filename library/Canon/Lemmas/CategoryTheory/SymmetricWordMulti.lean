/-
Morphisms with named arguments in a symmetric monoidal category.
-/
import Canon.Lemmas.CategoryTheory.SymmetricWord
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Erase

/-!
# Morphisms with named arguments

For a family `X : ν → C` in a symmetric monoidal category and an object `M`, an element of
`SymmetricWord.Multi X M` is a morphism to `M` from the tensor product of finitely many objects
`X a` with distinct names, the order of the factors being immaterial, or the zero, which stands
for a product in which a name occurs twice.

They form a lax symmetric monoidal functor of `M`: `Multi.tensor` is associative and commutative
up to the associator and the braiding. A monoid object makes them a monoid with zero, commutative
for a commutative monoid object, so that the usual calculation with products can be used for
string diagrams. `Multi.contract a b c` plugs `c : 𝟙 ⟶ X a ⊗ X b` into the arguments `a` and `b`.
-/

open CategoryTheory MonoidalCategory MonObj

universe w v u

namespace SymmetricWord

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {ν : Type w} [DecidableEq ν] (X : ν → C)

omit [SymmetricCategory C] [DecidableEq ν] in
/-- Concatenation is associative up to the associator. -/
theorem append_assoc : ∀ l m n : List ν,
    (append X (l ++ m) n).hom ≫ (append X l m).hom ▷ obj X n ≫ (α_ _ _ _).hom =
      (cast X (List.append_assoc l m n)).hom ≫ (append X l (m ++ n)).hom ≫
        obj X l ◁ (append X m n).hom
  | [], m, n => by
    simp [append_nil_left, obj]
  | a :: l, m, n => by
    change (append X (a :: (l ++ m)) n).hom ≫ _ = _
    rw [append_cons, append_cons, append_cons]
    have h := append_assoc l m n
    calc _ = X a ◁ ((append X (l ++ m) n).hom ≫ (append X l m).hom ▷ obj X n ≫
          (α_ _ _ _).hom) ≫ (α_ (X a) (obj X l) (obj X m ⊗ obj X n)).inv := by
          simp only [obj]; monoidal
      _ = _ := by
          rw [h, whiskerLeft_comp, whiskerLeft_cast]
          simp only [obj]; monoidal

/-- A morphism to `M` from finitely many named arguments, or zero. -/
inductive Multi (M : C) where
  /-- The zero. -/
  | zero
  /-- The morphism from the arguments in a chosen order. -/
  | mk (S : Finset ν) (f : obj X S.toList ⟶ M)

namespace Multi

variable {X} {M N R M' N' : C}

instance (M : C) : Zero (Multi X M) := ⟨zero⟩

/-- The element given by a morphism out of a word; zero if a letter repeats. -/
noncomputable def ofList (l : List ν) (f : obj X l ⟶ M) : Multi X M :=
  if h : l.Nodup then mk l.toFinset ((perm X (List.toFinset_toList h)).hom ≫ f) else 0

/-- A repeated letter gives zero. -/
theorem ofList_of_not_nodup {l : List ν} (h : ¬ l.Nodup) (f : obj X l ⟶ M) : ofList l f = 0 :=
  dif_neg h

/-- Rearranging the word does not change the element. -/
theorem ofList_perm {l m : List ν} (h : l.Perm m) (f : obj X m ⟶ M) :
    ofList l ((perm X h).hom ≫ f) = ofList m f := by
  by_cases hl : l.Nodup
  · rw [ofList, ofList, dif_pos hl, dif_pos (h.nodup_iff.1 hl)]
    have e : l.toFinset = m.toFinset := List.toFinset_eq_of_perm _ _ h
    rw [← Category.assoc, perm_trans]
    generalize_proofs p₁ p₂
    revert p₁
    rw [e]
    intro p₁
    rfl
  · rw [ofList_of_not_nodup hl, ofList_of_not_nodup fun hm => hl (h.nodup_iff.2 hm)]

/-- An identification of words does not change the element. -/
theorem ofList_cast {l m : List ν} (h : l = m) (f : obj X m ⟶ M) :
    ofList l ((cast X h).hom ≫ f) = ofList m f := by
  subst h
  simp

/-- Every element other than zero is given by the word of its arguments. -/
theorem mk_eq_ofList (S : Finset ν) (f : obj X S.toList ⟶ M) :
    mk S f = ofList S.toList f := by
  rw [ofList, dif_pos S.nodup_toList]
  generalize_proofs p
  revert p
  rw [Finset.toList_toFinset S]
  intro p
  simp

/-- An element with the arguments `S` can be given by any word listing `S`. -/
theorem exists_eq_ofList (S : Finset ν) (f : obj X S.toList ⟶ M) {l : List ν}
    (h : l.Perm S.toList) : mk S f = ofList l ((perm X h).hom ≫ f) := by
  rw [ofList_perm, mk_eq_ofList]

/-- Postcomposition. -/
noncomputable def map (φ : M ⟶ N) : Multi X M → Multi X N
  | zero => zero
  | mk S f => mk S (f ≫ φ)

omit [SymmetricCategory C] [DecidableEq ν] in
/-- Postcomposition keeps zero. -/
@[simp]
theorem map_zero (φ : M ⟶ N) : map φ (0 : Multi X M) = 0 := rfl

/-- Postcomposition of the element of a word. -/
@[simp]
theorem map_ofList (φ : M ⟶ N) (l : List ν) (f : obj X l ⟶ M) :
    map φ (ofList l f) = ofList l (f ≫ φ) := by
  unfold ofList
  split
  · simp [map]
  · rfl

omit [SymmetricCategory C] [DecidableEq ν] in
/-- Postcomposition with the identity. -/
@[simp]
theorem map_id : ∀ f : Multi X M, map (𝟙 M) f = f
  | zero => rfl
  | mk S f => by simp [map]

omit [SymmetricCategory C] [DecidableEq ν] in
/-- Postcompositions compose. -/
@[simp]
theorem map_map (φ : M ⟶ N) (ψ : N ⟶ R) : ∀ f : Multi X M, map ψ (map φ f) = map (φ ≫ ψ) f
  | zero => rfl
  | mk S f => by simp [map]

/-- To prove a property of all elements, prove it for zero and for words. -/
theorem induction {P : Multi X M → Prop} (h0 : P 0)
    (h : ∀ (l : List ν), l.Nodup → ∀ f : obj X l ⟶ M, P (ofList l f)) : ∀ f, P f
  | zero => h0
  | mk S f => mk_eq_ofList S f ▸ h S.toList S.nodup_toList f

/-- The element with no arguments given by a point. -/
noncomputable def point (m : 𝟙_ C ⟶ M) : Multi X M := ofList [] m

/-- The element that is the argument named `a`. -/
noncomputable def atom (a : ν) : Multi X (X a) := ofList [a] (ρ_ (X a)).hom

/-- The product of two elements: the arguments side by side, zero if a name repeats. -/
noncomputable def tensor : Multi X M → Multi X N → Multi X (M ⊗ N)
  | mk S f, mk T g => ofList (S.toList ++ T.toList) ((append X _ _).hom ≫ (f ⊗ₘ g))
  | _, _ => 0

/-- A product with zero is zero. -/
@[simp]
theorem zero_tensor (g : Multi X N) : tensor (0 : Multi X M) g = 0 := rfl

/-- A product with zero is zero. -/
@[simp]
theorem tensor_zero : ∀ f : Multi X M, tensor f (0 : Multi X N) = 0
  | zero => rfl
  | mk _ _ => rfl

/-- The product of two words. -/
theorem ofList_tensor (l m : List ν) (f : obj X l ⟶ M) (g : obj X m ⟶ N) :
    tensor (ofList l f) (ofList m g) =
      ofList (l ++ m) ((append X l m).hom ≫ (f ⊗ₘ g)) := by
  by_cases hl : l.Nodup
  · by_cases hm : m.Nodup
    · rw [ofList, ofList, dif_pos hl, dif_pos hm]
      simp only [tensor]
      have hp := List.Perm.append (List.toFinset_toList hl) (List.toFinset_toList hm)
      rw [← ofList_perm hp ((append X l m).hom ≫ (f ⊗ₘ g)),
        perm_append X (List.toFinset_toList hl) (List.toFinset_toList hm)]
      simp [tensorHom_comp_tensorHom]
    · rw [ofList_of_not_nodup hm, tensor_zero,
        ofList_of_not_nodup fun h => hm (List.nodup_append.1 h).2.1]
  · rw [ofList_of_not_nodup hl, zero_tensor,
      ofList_of_not_nodup fun h => hl (List.nodup_append.1 h).1]

/-- The product is associative. -/
theorem tensor_assoc (f : Multi X M) (g : Multi X N) (h : Multi X R) :
    map (α_ M N R).hom (tensor (tensor f g) h) = tensor f (tensor g h) := by
  induction f using Multi.induction with
  | h0 => simp
  | h l hl f =>
    induction g using Multi.induction with
    | h0 => simp
    | h m hm g =>
      induction h using Multi.induction with
      | h0 => simp
      | h n hn h =>
        simp only [ofList_tensor, map_ofList]
        rw [← ofList_cast (List.append_assoc l m n)]
        congr 1
        calc _ = ((append X (l ++ m) n).hom ≫ (append X l m).hom ▷ obj X n ≫ (α_ _ _ _).hom) ≫
              (f ⊗ₘ (g ⊗ₘ h)) := by
              simp only [Category.assoc, ← tensorHom_id]
              rw [← associator_naturality, tensorHom_comp_tensorHom_assoc]
              simp
          _ = _ := by
              rw [append_assoc]
              simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom]
              simp

/-- The product is commutative. -/
theorem tensor_comm (f : Multi X M) (g : Multi X N) :
    map (β_ M N).hom (tensor f g) = tensor g f := by
  induction f using Multi.induction with
  | h0 => simp
  | h l hl f =>
    induction g using Multi.induction with
    | h0 => simp
    | h m hm g =>
      simp only [ofList_tensor, map_ofList]
      by_cases h : (l ++ m).Nodup
      · rw [← ofList_perm (List.perm_append_comm : (l ++ m).Perm (m ++ l))]
        rw [perm_swap X m l fun a ha hb => (List.nodup_append.1 h).2.2 a hb a ha rfl]
        simp
      · rw [ofList_of_not_nodup h,
          ofList_of_not_nodup fun h' => h (List.perm_append_comm.nodup_iff.1 h')]

/-- The product is natural. -/
theorem map_tensor_map (φ : M ⟶ M') (ψ : N ⟶ N') (f : Multi X M) (g : Multi X N) :
    tensor (map φ f) (map ψ g) = map (φ ⊗ₘ ψ) (tensor f g) := by
  induction f using Multi.induction with
  | h0 => simp
  | h l hl f =>
    induction g using Multi.induction with
    | h0 => simp
    | h m hm g => simp [ofList_tensor]

/-- Naturality of the product in the first element. -/
theorem map_tensor (φ : M ⟶ M') (f : Multi X M) (g : Multi X N) :
    tensor (map φ f) g = map (φ ▷ N) (tensor f g) := by
  conv_lhs => rw [← map_id g, map_tensor_map, tensorHom_id]

/-- Naturality of the product in the second element. -/
theorem tensor_map (ψ : N ⟶ N') (f : Multi X M) (g : Multi X N) :
    tensor f (map ψ g) = map (M ◁ ψ) (tensor f g) := by
  conv_lhs => rw [← map_id f, map_tensor_map, id_tensorHom]

/-- A point in front of a product is postcomposition. -/
theorem point_tensor (m : 𝟙_ C ⟶ M) (f : Multi X N) :
    tensor (point m) f = map ((λ_ N).inv ≫ m ▷ N) f := by
  induction f using Multi.induction with
  | h0 => simp
  | h l hl f =>
    rw [point, ofList_tensor, map_ofList]
    rw [append_nil_left, tensorHom_def' m f]
    congr 1
    simp only [obj]
    rw [leftUnitor_inv_naturality_assoc]

/-- A point after a product is postcomposition. -/
theorem tensor_point (f : Multi X M) (n : 𝟙_ C ⟶ N) :
    tensor f (point n) = map ((ρ_ M).inv ≫ M ◁ n) f := by
  rw [← tensor_comm, point_tensor, map_map]
  congr 1
  simp

section Monoid

variable [MonObj M]

noncomputable instance : One (Multi X M) := ⟨point η[M]⟩

noncomputable instance : Mul (Multi X M) := ⟨fun f g => map μ[M] (tensor f g)⟩

/-- The product of elements of a monoid object. -/
theorem mul_def (f g : Multi X M) : f * g = map μ[M] (tensor f g) := rfl

/-- The unit element. -/
theorem one_def : (1 : Multi X M) = point η[M] := rfl

noncomputable instance : MonoidWithZero (Multi X M) where
  mul_assoc f g h := by
    simp only [mul_def, map_tensor, tensor_map, ← tensor_assoc f g h, map_map, MonObj.mul_assoc,
      Category.assoc]
  one_mul f := by simp [mul_def, one_def, point_tensor]
  mul_one f := by simp [mul_def, one_def, tensor_point]
  zero_mul f := by simp [mul_def]
  mul_zero f := by simp [mul_def]

noncomputable instance [IsCommMonObj M] : CommMonoidWithZero (Multi X M) where
  mul_comm f g := by rw [mul_def, mul_def, ← tensor_comm g f, map_map, IsCommMonObj.mul_comm]

variable [MonObj N] (φ : M ⟶ N) [IsMonHom φ]

/-- Postcomposition with a homomorphism is multiplicative. -/
theorem map_mul (f g : Multi X M) : map φ (f * g) = map φ f * map φ g := by
  simp [mul_def, map_tensor_map, IsMonHom.mul_hom φ]

end Monoid

section Contract

/-- The map which puts a point of two factors in front of a word. -/
def insertPair {A B : C} (c : 𝟙_ C ⟶ A ⊗ B) (R : C) : R ⟶ A ⊗ B ⊗ R :=
  (λ_ R).inv ≫ c ▷ R ≫ (α_ A B R).hom

omit [SymmetricCategory C] in
/-- Inserting a point is natural in the rest. -/
@[reassoc]
theorem insertPair_naturality {A B : C} (c : 𝟙_ C ⟶ A ⊗ B) {R S : C} (f : R ⟶ S) :
    f ≫ insertPair c S = insertPair c R ≫ A ◁ B ◁ f := by
  simp only [insertPair, Category.assoc, leftUnitor_inv_naturality_assoc]
  rw [whisker_exchange_assoc]
  simp

variable (a b : ν) (c : 𝟙_ C ⟶ X a ⊗ X b)

/-- The letters of a set with `a` and `b` moved to the front. -/
theorem front_perm {S : Finset ν} (h : a ∈ S ∧ b ∈ S ∧ a ≠ b) :
    (a :: b :: ((S.erase a).erase b).toList).Perm S.toList := by
  refine (List.perm_ext_iff_of_nodup ?_ S.nodup_toList).2 ?_
  · simp [Finset.nodup_toList, h.2.2]
  · intro x
    by_cases hx : x = a <;> by_cases hy : x = b <;> simp [*]

/-- Plugging `c` into the arguments named `a` and `b`; zero unless both occur. -/
noncomputable def contract : Multi X M → Multi X M
  | zero => zero
  | mk S f =>
    if h : a ∈ S ∧ b ∈ S ∧ a ≠ b then
      ofList ((S.erase a).erase b).toList
        (insertPair c _ ≫ (perm X (front_perm a b h)).hom ≫ f)
    else 0

/-- Contraction keeps zero. -/
@[simp]
theorem contract_zero : contract a b c (0 : Multi X M) = 0 := rfl

/-- Contraction of a word which starts with the two arguments. -/
theorem contract_ofList_cons {l : List ν} (hl : (a :: b :: l).Nodup)
    (f : obj X (a :: b :: l) ⟶ M) :
    contract a b c (ofList (a :: b :: l) f) = ofList l (insertPair c _ ≫ f) := by
  rw [ofList, dif_pos hl]
  have hab : a ≠ b := fun e => by simp [e] at hl
  have hS : a ∈ (a :: b :: l).toFinset ∧ b ∈ (a :: b :: l).toFinset ∧ a ≠ b := by simp [hab]
  simp only [contract, dif_pos hS, ← Category.assoc (perm X _).hom, perm_trans]
  generalize_proofs p
  have hp : (((a :: b :: l).toFinset.erase a).erase b).toList.Perm l := by
    simpa using (p.erase a).erase b
  have e : (perm X p).hom = X a ◁ X b ◁ (perm X hp).hom := by
    rw [perm_cons, perm_cons, takeOut_cons_self]
    have h' : ((a :: b :: (((a :: b :: l).toFinset.erase a).erase b).toList).erase a) =
        b :: (((a :: b :: l).toFinset.erase a).erase b).toList := by simp
    simp only [cast_takeOut_assoc, takeOut_cons_self, ← whiskerLeft_comp, cast_perm]
  rw [e, ← insertPair_naturality_assoc, ofList_perm]

/-- Contraction commutes with postcomposition. -/
theorem contract_map (φ : M ⟶ N) :
    ∀ f : Multi X M, contract a b c (map φ f) = map φ (contract a b c f)
  | zero => rfl
  | mk S f => by
    by_cases h : a ∈ S ∧ b ∈ S ∧ a ≠ b
    · simp only [contract, map, dif_pos h]
      exact (show _ = Multi.map φ (ofList _ _) by rw [map_ofList]; simp)
    · simp only [contract, map, dif_neg h]
      rfl

/-- The name `x` is not an argument. -/
def Avoids (x : ν) : Multi X M → Prop
  | zero => True
  | mk S _ => x ∉ S

/-- A word avoids the letters which it does not contain. -/
theorem avoids_ofList {x : ν} {l : List ν} (hx : x ∉ l) (f : obj X l ⟶ M) :
    Avoids x (ofList l f) := by
  unfold ofList
  split
  · simpa [Avoids] using hx
  · trivial

/-- Contraction of a product where the second element avoids both names. -/
theorem contract_tensor_left (f : Multi X M) {g : Multi X N} (ha : Avoids a g)
    (hb : Avoids b g) : contract a b c (tensor f g) = tensor (contract a b c f) g := by
  match f, g, ha, hb with
  | zero, _, _, _ => rfl
  | mk S f, zero, _, _ => exact (tensor_zero _).symm
  | mk S f, mk T g, ha, hb =>
    by_cases h : a ∈ S ∧ b ∈ S ∧ a ≠ b
    · rw [exists_eq_ofList S f (front_perm a b h), mk_eq_ofList T g, ofList_tensor]
      have hl : (a :: b :: ((S.erase a).erase b).toList).Nodup := by
        simp [Finset.nodup_toList, h.2.2]
      rw [contract_ofList_cons a b c hl, ofList_tensor]
      by_cases hn : (a :: b :: ((S.erase a).erase b).toList ++ T.toList).Nodup
      · refine (contract_ofList_cons a b c (l := ((S.erase a).erase b).toList ++ T.toList) hn
          _).trans ?_
        congr 1
        generalize (perm X (front_perm a b h)).hom ≫ f = f'
        rw [append_cons, append_cons]
        calc _ = ((append X _ _).hom ≫ insertPair c _) ≫
              (α_ (X a) (X b) _).inv ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).hom ▷ _ ≫ (f' ⊗ₘ g) := by
              rw [insertPair_naturality]; simp only [obj]; monoidal
          _ = _ := by
              rw [tensorHom_def, tensorHom_def, comp_whiskerRight]
              simp only [insertPair]
              monoidal
      · rw [ofList_of_not_nodup hn, contract_zero, ofList_of_not_nodup]
        intro hn'
        apply hn
        simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append,
          Finset.mem_toList]
        refine ⟨?_, ?_, hn'⟩
        · simp_all [Avoids]
        · simp_all [Avoids]
    · have hf : contract a b c (mk S f) = 0 := dif_neg h
      rw [hf, zero_tensor, mk_eq_ofList S f, mk_eq_ofList T g, ofList_tensor, ofList]
      split
      · refine dif_neg fun h' => h ?_
        simp_all [Avoids]
      · rfl

omit [SymmetricCategory C] [DecidableEq ν] in
/-- Postcomposition keeps the avoided names. -/
theorem Avoids.map {x : ν} (φ : M ⟶ N) : ∀ {f : Multi X M}, Avoids x f → Avoids x (map φ f)
  | zero, _ => trivial
  | mk _ _, h => h

/-- A product avoids a name which both elements avoid. -/
theorem Avoids.tensor {x : ν} : ∀ {f : Multi X M} {g : Multi X N},
    Avoids x f → Avoids x g → Avoids x (tensor f g)
  | zero, _, _, _ => trivial
  | mk _ _, zero, _, _ => trivial
  | mk S _, mk T _, h, h' => avoids_ofList (by simp_all [Avoids]) _

/-- A point avoids every name. -/
theorem avoids_point (x : ν) (m : 𝟙_ C ⟶ M) : Avoids x (point m : Multi X M) :=
  avoids_ofList (by simp) _

/-- An argument avoids the other names. -/
theorem avoids_atom {x y : ν} (h : x ≠ y) : Avoids x (atom y : Multi X (X y)) :=
  avoids_ofList (by simpa using h) _

/-- Contraction of a product where the first element avoids both names. -/
theorem contract_tensor_right {f : Multi X M} (g : Multi X N) (ha : Avoids a f)
    (hb : Avoids b f) : contract a b c (tensor f g) = tensor f (contract a b c g) := by
  rw [← tensor_comm g f, contract_map, contract_tensor_left a b c g ha hb, tensor_comm]

/-- Contraction of the two arguments themselves gives the inserted point. -/
theorem contract_atom_atom (h : a ≠ b) :
    contract a b c (tensor (atom a) (atom b) : Multi X (X a ⊗ X b)) = point c := by
  have hl : [a, b].Nodup := by simp [h]
  rw [atom, atom, ofList_tensor]
  refine (contract_ofList_cons a b c (l := []) hl _).trans ?_
  rw [point]
  congr 1
  rw [append_cons, append_nil_left, tensorHom_def]
  simp only [insertPair, obj]
  monoidal

end Contract

end Multi

end SymmetricWord
