import Canon.Lemmas.CategoryTheory.StandardSimples
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Objects with two involutions that commute up to a scalar

Let `C` be a linear category over a field `k` and `ε` a scalar.  An object of `C` with two
involutions `a` and `b` such that `a ≫ b = ε • (b ≫ a)` is, for `ε = 1`, an object with an action
of the group `V₄ = ℤ/2 × ℤ/2` and, for `ε = -1`, an object with a projective action of `V₄` for
its non-trivial class of 2-cocycles.  For `ε = 0` it is a zero object.

When a standard family of objects spans `C` and `2` is invertible in `k`, a standard family spans
the category of these objects: for `ε = 1` the members of the family of `C` with the four pairs
of signs, for `ε = -1` their doubles with the diagonal involution and the exchange.

## Main definitions and results

* `CategoryTheory.InvolutionPair C ε`: the category of objects with two such involutions.
* `CategoryTheory.InvolutionPair.line`, `CategoryTheory.InvolutionPair.double`: the members of
  the standard families.
* `CategoryTheory.InvolutionPair.isStandardFamily_line`,
  `CategoryTheory.InvolutionPair.isStandardFamily_double`,
  `CategoryTheory.InvolutionPair.isStandardFamily_zero`: the standard families for the scalars
  `1`, `-1` and `0`.
-/

universe w w' v u

namespace CategoryTheory

open Limits

variable {k : Type w} [Field k]

/-- An object with two involutions that commute up to the scalar `ε`. -/
structure InvolutionPair (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] (ε : k) where
  /-- The underlying object. -/
  X : C
  /-- The first involution. -/
  fst : X ⟶ X
  /-- The second involution. -/
  snd : X ⟶ X
  fst_sq : fst ≫ fst = 𝟙 X
  snd_sq : snd ≫ snd = 𝟙 X
  comm : fst ≫ snd = ε • (snd ≫ fst)

namespace InvolutionPair

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] {ε : k}

/-- A morphism that commutes with both involutions. -/
@[ext]
structure Hom (V W : InvolutionPair C ε) : Type v where
  /-- The underlying morphism. -/
  hom : V.X ⟶ W.X
  fst_comm : V.fst ≫ hom = hom ≫ W.fst
  snd_comm : V.snd ≫ hom = hom ≫ W.snd

instance : Category (InvolutionPair C ε) where
  Hom := Hom
  id V := ⟨𝟙 V.X, by simp, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom,
    by rw [← Category.assoc, f.fst_comm, Category.assoc, g.fst_comm, Category.assoc],
    by rw [← Category.assoc, f.snd_comm, Category.assoc, g.snd_comm, Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

variable {V W U : InvolutionPair C ε}

/-- Two morphisms with the same underlying morphism are equal. -/
@[ext]
theorem hom_ext {f g : V ⟶ W} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The underlying morphism of an identity. -/
@[simp]
theorem id_hom (V : InvolutionPair C ε) : (𝟙 V : V ⟶ V).hom = 𝟙 V.X :=
  rfl

/-- The underlying morphism of a composite. -/
@[simp]
theorem comp_hom (f : V ⟶ W) (g : W ⟶ U) : (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- The underlying morphism of the morphism of an equality. -/
theorem eqToHom_hom (h : V = W) : (eqToHom h : V ⟶ W).hom = eqToHom (congrArg X h) := by
  subst h
  rfl

instance : Zero (V ⟶ W) :=
  ⟨⟨0, by simp, by simp⟩⟩

instance : Add (V ⟶ W) :=
  ⟨fun f g => ⟨f.hom + g.hom, by simp [f.fst_comm, g.fst_comm],
    by simp [f.snd_comm, g.snd_comm]⟩⟩

instance : Neg (V ⟶ W) :=
  ⟨fun f => ⟨-f.hom, by simp [f.fst_comm], by simp [f.snd_comm]⟩⟩

instance : Sub (V ⟶ W) :=
  ⟨fun f g => ⟨f.hom - g.hom, by simp [f.fst_comm, g.fst_comm],
    by simp [f.snd_comm, g.snd_comm]⟩⟩

instance : SMul k (V ⟶ W) :=
  ⟨fun r f => ⟨r • f.hom, by simp [f.fst_comm], by simp [f.snd_comm]⟩⟩

instance instSMulNat : SMul ℕ (V ⟶ W) :=
  ⟨fun n f => ⟨n • f.hom, by simp [f.fst_comm], by simp [f.snd_comm]⟩⟩

instance instSMulInt : SMul ℤ (V ⟶ W) :=
  ⟨fun n f => ⟨n • f.hom, by simp [f.fst_comm], by simp [f.snd_comm]⟩⟩

/-- The underlying morphism of zero. -/
@[simp]
theorem zero_hom : (0 : V ⟶ W).hom = 0 :=
  rfl

/-- The underlying morphism of a sum. -/
@[simp]
theorem add_hom (f g : V ⟶ W) : (f + g).hom = f.hom + g.hom :=
  rfl

/-- The underlying morphism of a scalar multiple. -/
@[simp]
theorem smul_hom (r : k) (f : V ⟶ W) : (r • f).hom = r • f.hom :=
  rfl

/-- A morphism is determined by its underlying morphism. -/
theorem hom_injective : Function.Injective fun f : V ⟶ W => f.hom :=
  fun _ _ h => hom_ext h

instance : AddCommGroup (V ⟶ W) :=
  hom_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module k (V ⟶ W) :=
  hom_injective.module k ⟨⟨fun f : V ⟶ W => f.hom, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

instance : Preadditive (InvolutionPair C ε) where
  add_comp _ _ _ f f' g := hom_ext (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

instance : Linear k (InvolutionPair C ε) where
  smul_comp _ _ _ r f g := hom_ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := hom_ext (Linear.comp_smul _ _ _ f.hom r g.hom)

/-- The underlying morphism of a finite sum. -/
theorem sum_hom {J : Type*} (s : Finset J) (f : J → (V ⟶ W)) :
    (∑ j ∈ s, f j).hom = ∑ j ∈ s, (f j).hom := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, add_hom, ih]

/-- An isomorphism of the underlying objects that commutes with both involutions. -/
@[simps]
def isoMk (e : V.X ≅ W.X) (h₁ : V.fst ≫ e.hom = e.hom ≫ W.fst)
    (h₂ : V.snd ≫ e.hom = e.hom ≫ W.snd) : V ≅ W where
  hom := ⟨e.hom, h₁, h₂⟩
  inv := ⟨e.inv, by rw [← cancel_epi e.hom, ← Category.assoc, ← h₁]; simp,
    by rw [← cancel_epi e.hom, ← Category.assoc, ← h₂]; simp⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- The finite-dimensionality of the spaces of morphisms is inherited from `C`. -/
theorem finiteDimensional_hom [∀ A B : C, Module.Finite k (A ⟶ B)]
    (V W : InvolutionPair C ε) : FiniteDimensional k (V ⟶ W) :=
  FiniteDimensional.of_injective
    ({ toFun := fun f => f.hom
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (V ⟶ W) →ₗ[k] (V.X ⟶ W.X)) hom_injective

/-- The two involutions also commute up to the same scalar in the other order. -/
theorem comm_symm (V : InvolutionPair C ε) : V.snd ≫ V.fst = ε • (V.fst ≫ V.snd) := by
  calc V.snd ≫ V.fst = V.fst ≫ (V.fst ≫ V.snd) ≫ V.fst := by
        rw [Category.assoc, ← Category.assoc V.fst V.fst, V.fst_sq, Category.id_comp]
    _ = ε • (V.fst ≫ (V.snd ≫ V.fst) ≫ V.fst) := by
        rw [V.comm, Linear.smul_comp, Linear.comp_smul]
    _ = _ := by rw [Category.assoc V.snd, V.fst_sq, Category.comp_id]

section Biproducts

variable [HasFiniteBiproducts C] {J : Type} [Finite J] (F : J → InvolutionPair C ε)

/-- The direct sum of a finite family, formed on the underlying objects. -/
noncomputable abbrev bicone : Bicone F where
  pt :=
    { X := ⨁ fun j => (F j).X
      fst := biproduct.map fun j => (F j).fst
      snd := biproduct.map fun j => (F j).snd
      fst_sq := biproduct.hom_ext _ _ fun j => by
        rw [Category.assoc, biproduct.map_π, biproduct.map_π_assoc, (F j).fst_sq,
          Category.comp_id, Category.id_comp]
      snd_sq := biproduct.hom_ext _ _ fun j => by
        rw [Category.assoc, biproduct.map_π, biproduct.map_π_assoc, (F j).snd_sq,
          Category.comp_id, Category.id_comp]
      comm := biproduct.hom_ext _ _ fun j => by
        rw [Category.assoc, biproduct.map_π, biproduct.map_π_assoc, (F j).comm,
          Linear.comp_smul, Linear.smul_comp, Category.assoc, biproduct.map_π,
          biproduct.map_π_assoc] }
  π j := ⟨biproduct.π (fun j => (F j).X) j, biproduct.map_π (fun j => (F j).fst) j,
    biproduct.map_π (fun j => (F j).snd) j⟩
  ι j := ⟨biproduct.ι (fun j => (F j).X) j, (biproduct.ι_map (fun j => (F j).fst) j).symm,
    (biproduct.ι_map (fun j => (F j).snd) j).symm⟩
  ι_π i j := by
    classical
    apply hom_ext
    by_cases hij : i = j
    · subst hij
      rw [dif_pos rfl]
      exact biproduct.ι_π_self (fun j => (F j).X) i
    · rw [dif_neg hij]
      exact biproduct.ι_π_ne (fun j => (F j).X) hij

instance : HasFiniteBiproducts (InvolutionPair C ε) where
  out n := ⟨fun F => ⟨⟨⟨bicone F, isBilimitOfTotal _
    (hom_ext (by
      rw [sum_hom]
      exact biproduct.total (f := fun j => (F j).X)))⟩⟩⟩⟩

end Biproducts

instance [IsIdempotentComplete C] : IsIdempotentComplete (InvolutionPair C ε) where
  idempotents_split V p hp := by
    obtain ⟨Y, i, e, h₁, h₂⟩ :=
      IsIdempotentComplete.idempotents_split V.X p.hom (congrArg Hom.hom hp)
    have hi : i ≫ p.hom = i := by rw [← h₂, ← Category.assoc, h₁, Category.id_comp]
    have he : p.hom ≫ e = e := by rw [← h₂, Category.assoc, h₁, Category.comp_id]
    have hf : i ≫ V.fst = (i ≫ V.fst ≫ e) ≫ i := by
      rw [Category.assoc, Category.assoc, h₂, p.fst_comm, ← Category.assoc i, hi]
    have hs : i ≫ V.snd = (i ≫ V.snd ≫ e) ≫ i := by
      rw [Category.assoc, Category.assoc, h₂, p.snd_comm, ← Category.assoc i, hi]
    have hfe : V.fst ≫ e = e ≫ i ≫ V.fst ≫ e := by
      rw [← Category.assoc e i, h₂, ← Category.assoc p.hom, ← p.fst_comm, Category.assoc, he]
    have hse : V.snd ≫ e = e ≫ i ≫ V.snd ≫ e := by
      rw [← Category.assoc e i, h₂, ← Category.assoc p.hom, ← p.snd_comm, Category.assoc, he]
    refine ⟨⟨Y, i ≫ V.fst ≫ e, i ≫ V.snd ≫ e, ?_, ?_, ?_⟩, ⟨i, hf.symm, hs.symm⟩,
      ⟨e, hfe, hse⟩, hom_ext h₁, hom_ext h₂⟩
    · rw [Category.assoc, Category.assoc, ← hfe, ← Category.assoc V.fst, V.fst_sq,
        Category.id_comp, h₁]
    · rw [Category.assoc, Category.assoc, ← hse, ← Category.assoc V.snd, V.snd_sq,
        Category.id_comp, h₁]
    · rw [Category.assoc, Category.assoc, ← hse, Category.assoc, Category.assoc, ← hfe,
        ← Category.assoc V.fst, V.comm, Linear.smul_comp, Linear.comp_smul, Category.assoc]

/-- An isomorphism exchanges an involution and a scalar only if the two agree: if the first
involutions of two isomorphic objects are multiples of the identity, by `r` and by `r'`, and the
identity is not zero, then `r = r'`. -/
theorem eq_of_fst_eq_smul {r r' : k} (hV : V.fst = r • 𝟙 V.X) (hW : W.fst = r' • 𝟙 W.X)
    (h0 : 𝟙 V.X ≠ 0) (e : V ≅ W) : r = r' := by
  have h := e.hom.fst_comm
  rw [hV, hW, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at h
  have hz : e.hom.hom ≠ 0 := fun hz => h0 (by rw [← id_hom, ← e.hom_inv_id, comp_hom, hz, zero_comp])
  exact smul_left_injective k hz h

/-- The sign of a truth value. -/
def boolSign (s : Bool) : k :=
  if s then 1 else -1

/-- A sign squares to one. -/
theorem boolSign_mul_self (s : Bool) : (boolSign s : k) * boolSign s = 1 := by
  cases s <;> simp [boolSign]

/-- An object with the two involutions given by signs: an action of `V₄` by a character. -/
abbrev line (S : C) (s t : Bool) : InvolutionPair C (1 : k) where
  X := S
  fst := (boolSign s : k) • 𝟙 S
  snd := (boolSign t : k) • 𝟙 S
  fst_sq := by
    rw [Linear.smul_comp, Category.id_comp, smul_smul, boolSign_mul_self, one_smul]
  snd_sq := by
    rw [Linear.smul_comp, Category.id_comp, smul_smul, boolSign_mul_self, one_smul]
  comm := by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, one_mul,
      mul_comm]

/-- For the scalar `0` the underlying object is zero. -/
theorem id_eq_zero_of_eq_zero (hε : ε = 0) (V₀ : InvolutionPair C ε) : 𝟙 V₀.X = 0 := by
  subst hε
  have h : V₀.fst = 0 := by
    rw [← Category.comp_id V₀.fst, ← V₀.snd_sq, ← Category.assoc, V₀.comm, zero_smul, zero_comp]
  rw [← V₀.fst_sq, h, zero_comp]

/-- For the scalar `0` the empty family is standard. -/
theorem isStandardFamily_zero :
    IsStandardFamily k (fun i : PEmpty.{w' + 1} => (i.elim : InvolutionPair C (0 : k))) where
  id_ne_zero i := i.elim
  exists_eq_smul_id i := i.elim
  eq_zero_of_ne {i} := i.elim
  exists_decomposition V :=
    ⟨0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
      fun a => a.elim0, hom_ext (by simpa using (id_eq_zero_of_eq_zero rfl V).symm)⟩

variable {ι : Type w'} {S : ι → C} (hS : IsStandardFamily k S) (h2 : (2 : k) ≠ 0)
  [IsIdempotentComplete C]

include h2 in
omit [IsIdempotentComplete C] in
/-- A sign that differs from another is its negative, so that only zero is multiplied in the
same way by both. -/
theorem eq_zero_of_boolSign_smul {X Y : C} {s s' : Bool} (hs : s ≠ s') {φ : X ⟶ Y}
    (h : (boolSign s : k) • φ = (boolSign s' : k) • φ) : φ = 0 := by
  have h' : ((boolSign s : k) - boolSign s') • φ = 0 := by rw [sub_smul, h, sub_self]
  refine (smul_eq_zero.1 h').resolve_left ?_
  cases s <;> cases s' <;> simp [boolSign] at hs ⊢
  · intro h0
    apply h2
    rw [← neg_eq_zero, ← h0, ← one_add_one_eq_two]
    abel
  · rw [one_add_one_eq_two]
    exact h2

/-- The projector onto the part where an involution `a` is multiplication by the sign of `s`. -/
def eigenProj {X : C} (a : X ⟶ X) (s : Bool) : X ⟶ X :=
  (2 : k)⁻¹ • (𝟙 X + (boolSign s : k) • a)

omit [IsIdempotentComplete C] in
/-- Composing the projector of an involution with the involution multiplies it by the sign. -/
theorem eigenProj_comp {X : C} {a : X ⟶ X} (ha : a ≫ a = 𝟙 X) (s : Bool) :
    eigenProj (k := k) a s ≫ a = (boolSign s : k) • eigenProj (k := k) a s ∧
      a ≫ eigenProj (k := k) a s = (boolSign s : k) • eigenProj (k := k) a s := by
  constructor <;>
  · simp only [eigenProj, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp,
      Preadditive.comp_add, Category.id_comp, Category.comp_id, ha, smul_add, smul_smul]
    rw [mul_comm (boolSign s : k) ((2 : k)⁻¹ * boolSign s), mul_assoc, boolSign_mul_self,
      mul_one, mul_comm (boolSign s : k), add_comm]

omit [IsIdempotentComplete C] in
include h2 in
/-- The projector of an involution is idempotent. -/
theorem eigenProj_idem {X : C} {a : X ⟶ X} (ha : a ≫ a = 𝟙 X) (s : Bool) :
    eigenProj (k := k) a s ≫ eigenProj (k := k) a s = eigenProj (k := k) a s := by
  conv_lhs => arg 2; rw [eigenProj]
  rw [Linear.comp_smul, Preadditive.comp_add, Category.comp_id, Linear.comp_smul,
    (eigenProj_comp ha s).1, smul_smul, boolSign_mul_self, one_smul, ← two_smul k, smul_smul,
    inv_mul_cancel₀ h2, one_smul]

omit [IsIdempotentComplete C] in
include h2 in
/-- The two projectors of an involution add up to the identity. -/
theorem eigenProj_add {X : C} (a : X ⟶ X) :
    eigenProj (k := k) a true + eigenProj (k := k) a false = 𝟙 X := by
  simp only [eigenProj, boolSign, if_true, one_smul, Bool.false_eq_true, if_false, neg_smul]
  rw [← smul_add, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul k, smul_smul,
    inv_mul_cancel₀ h2, one_smul]

omit [IsIdempotentComplete C] in
/-- A morphism that commutes with an involution commutes with its projectors. -/
theorem eigenProj_natural {X : C} {a b : X ⟶ X} (hab : a ≫ b = b ≫ a) (s : Bool) :
    eigenProj (k := k) a s ≫ b = b ≫ eigenProj (k := k) a s := by
  simp only [eigenProj, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp,
    Preadditive.comp_add, Category.id_comp, Category.comp_id, hab]

omit [IsIdempotentComplete C] in
include h2 in
/-- The members of a standard family of `C` with signs have scalar endomorphisms and only zero
morphisms between different ones. -/
theorem line_hom (hS : IsStandardFamily k S) (i j : ι) (u u' : Bool × Bool)
    (φ : line (k := k) (S i) u.1 u.2 ⟶ line (S j) u'.1 u'.2) (h : (i, u) ≠ (j, u')) : φ = 0 := by
  apply hom_ext
  by_cases hij : i = j
  · subst hij
    have h1 := φ.fst_comm
    have h2' := φ.snd_comm
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at h1 h2'
    by_cases hu : u.1 = u'.1
    · exact eq_zero_of_boolSign_smul h2 (fun hv => h (by rw [Prod.ext hu hv])) h2'
    · exact eq_zero_of_boolSign_smul h2 hu h1
  · exact hS.eq_zero_of_ne hij φ.hom

include hS h2 in
/-- For the scalar `1` the members of a standard family of `C` with the four pairs of signs form
a standard family. -/
theorem isStandardFamily_line :
    IsStandardFamily k (fun p : ι × Bool × Bool => line (k := k) (S p.1) p.2.1 p.2.2) where
  id_ne_zero p h := hS.id_ne_zero p.1 (congrArg Hom.hom h)
  exists_eq_smul_id p φ := by
    obtain ⟨c, hc⟩ := hS.exists_eq_smul_id p.1 φ.hom
    exact ⟨c, hom_ext hc⟩
  eq_zero_of_ne {p q} h φ := line_hom h2 hS p.1 q.1 p.2 q.2 φ h
  exists_decomposition V := by
    have hab : V.fst ≫ V.snd = V.snd ≫ V.fst := by rw [V.comm, one_smul]
    let P : Bool × Bool → (V.X ⟶ V.X) := fun u => eigenProj (k := k) V.fst u.1 ≫ eigenProj (k := k) V.snd u.2
    have hPP : ∀ u, P u ≫ P u = P u := fun u => by
      simp only [P, Category.assoc]
      rw [← Category.assoc (eigenProj V.snd u.2),
        eigenProj_natural (eigenProj_natural hab u.1).symm u.2, Category.assoc,
        eigenProj_idem h2 V.snd_sq, ← Category.assoc, eigenProj_idem h2 V.fst_sq]
    have hPa : ∀ u, P u ≫ V.fst = (boolSign u.1 : k) • P u := fun u => by
      simp only [P]
      rw [Category.assoc, eigenProj_natural hab.symm, ← Category.assoc,
        (eigenProj_comp V.fst_sq u.1).1, Linear.smul_comp]
    have haP : ∀ u, V.fst ≫ P u = (boolSign u.1 : k) • P u := fun u => by
      simp only [P]
      rw [← Category.assoc, (eigenProj_comp V.fst_sq u.1).2, Linear.smul_comp]
    have hPb : ∀ u, P u ≫ V.snd = (boolSign u.2 : k) • P u := fun u => by
      simp only [P]
      rw [Category.assoc, (eigenProj_comp V.snd_sq u.2).1, Linear.comp_smul]
    have hbP : ∀ u, V.snd ≫ P u = (boolSign u.2 : k) • P u := fun u => by
      simp only [P]
      rw [← Category.assoc, ← eigenProj_natural hab, Category.assoc,
        (eigenProj_comp V.snd_sq u.2).2, Linear.comp_smul]
    choose U i e hie hei using fun u => IsIdempotentComplete.idempotents_split V.X (P u) (hPP u)
    have hiP : ∀ u, i u ≫ P u = i u := fun u => by
      rw [← hei u, ← Category.assoc, hie u, Category.id_comp]
    have hPe : ∀ u, P u ≫ e u = e u := fun u => by
      rw [← hei u, Category.assoc, hie u, Category.comp_id]
    choose n t inj prj h₁ h₂ h₃ using fun u => hS.exists_decomposition (U u)
    let ι' : ∀ a : Σ u, Fin (n u), line (k := k) (S (t a.1 a.2)) a.1.1 a.1.2 ⟶ V := fun a =>
      ⟨inj a.1 a.2 ≫ i a.1, by
          conv_rhs => rw [← hiP a.1, Category.assoc, Category.assoc, hPa, Linear.comp_smul,
            hiP, Linear.comp_smul]
          rw [Linear.smul_comp, Category.id_comp], by
          conv_rhs => rw [← hiP a.1, Category.assoc, Category.assoc, hPb, Linear.comp_smul,
            hiP, Linear.comp_smul]
          rw [Linear.smul_comp, Category.id_comp]⟩
    let π' : ∀ a : Σ u, Fin (n u), V ⟶ line (k := k) (S (t a.1 a.2)) a.1.1 a.1.2 := fun a =>
      ⟨e a.1 ≫ prj a.1 a.2, by
          conv_lhs => rw [← hPe a.1, Category.assoc, ← Category.assoc V.fst, haP,
            Linear.smul_comp, ← Category.assoc (P a.1), hPe]
          rw [Linear.comp_smul, Category.comp_id], by
          conv_lhs => rw [← hPe a.1, Category.assoc, ← Category.assoc V.snd, hbP,
            Linear.smul_comp, ← Category.assoc (P a.1), hPe]
          rw [Linear.comp_smul, Category.comp_id]⟩
    refine IsStandardFamily.exists_decomposition_of_fintype
      (S := fun p : ι × Bool × Bool => line (k := k) (S p.1) p.2.1 p.2.2)
      (fun a : Σ u, Fin (n u) => (t a.1 a.2, a.1)) ι' π' ?_ ?_ ?_
    · intro a
      refine hom_ext ?_
      change (inj a.1 a.2 ≫ i a.1) ≫ e a.1 ≫ prj a.1 a.2 = 𝟙 _
      rw [Category.assoc, ← Category.assoc (i a.1), hie, Category.id_comp, h₁]
    · rintro ⟨u, a⟩ ⟨u', a'⟩ hne
      by_cases hu : u = u'
      · subst hu
        refine hom_ext ?_
        change (inj u a ≫ i u) ≫ e u ≫ prj u a' = 0
        rw [Category.assoc, ← Category.assoc (i u), hie, Category.id_comp]
        exact h₂ u a a' fun h => hne (by rw [h])
      · exact line_hom h2 hS _ _ u u' _ fun h => hu (Prod.ext_iff.1 h).2
    · refine hom_ext ?_
      rw [sum_hom, Fintype.sum_sigma, id_hom]
      have hu : ∀ u, ∑ a, (π' ⟨u, a⟩ ≫ ι' ⟨u, a⟩).hom = P u := fun u => by
        change ∑ a, (e u ≫ prj u a) ≫ inj u a ≫ i u = P u
        rw [Finset.sum_congr rfl fun a _ => show (e u ≫ prj u a) ≫ inj u a ≫ i u =
          e u ≫ (prj u a ≫ inj u a) ≫ i u by simp only [Category.assoc]]
        rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, h₃, Category.id_comp, hei]
      simp only [hu, P]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← Preadditive.comp_add, eigenProj_add h2, Category.comp_id]

variable [HasBinaryBiproducts C]

/-- An object doubled, with the diagonal involution of signs `1`, `-1` and the exchange: the
projective action of `V₄`. -/
noncomputable abbrev double (T : C) : InvolutionPair C (-1 : k) where
  X := T ⊞ T
  fst := biprod.fst ≫ biprod.inl - biprod.snd ≫ biprod.inr
  snd := biprod.fst ≫ biprod.inr + biprod.snd ≫ biprod.inl
  fst_sq := by
    apply biprod.hom_ext <;> simp
  snd_sq := by
    apply biprod.hom_ext <;> simp
  comm := by
    apply biprod.hom_ext <;> simp

omit [IsIdempotentComplete C] in
include h2 in
/-- An endomorphism of a double is diagonal, with the same entry twice. -/
theorem double_entries {T : C} (φ : double (k := k) T ⟶ double T) :
    biprod.inl ≫ φ.hom ≫ biprod.snd = 0 ∧ biprod.inr ≫ φ.hom ≫ biprod.fst = 0 ∧
      biprod.inl ≫ φ.hom ≫ biprod.fst = biprod.inr ≫ φ.hom ≫ biprod.snd := by
  have key : ∀ x : T ⟶ T, x = -x → x = 0 := fun x hx => by
    have h' : (2 : k) • x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [hx]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h').resolve_left h2
  refine ⟨key _ ?_, key _ ?_, ?_⟩
  · have h := congrArg (fun z => biprod.inl ≫ z ≫ biprod.snd) φ.fst_comm
    simpa using h
  · have h := congrArg (fun z => biprod.inr ≫ z ≫ biprod.fst) φ.fst_comm
    simpa [eq_comm] using h
  · have h := congrArg (fun z => biprod.inl ≫ z ≫ biprod.snd) φ.snd_comm
    simpa using h.symm

include hS h2 in
/-- For the scalar `-1` the doubles of the members of a standard family of `C` form a standard
family. -/
theorem isStandardFamily_double :
    IsStandardFamily k (fun i : ι => double (k := k) (S i)) where
  id_ne_zero i h := hS.id_ne_zero i (by
    have h' : 𝟙 (S i ⊞ S i) = 0 := congrArg Hom.hom h
    rw [← biprod.inl_fst (X := S i) (Y := S i), ← Category.id_comp biprod.fst, h', zero_comp,
      comp_zero])
  exists_eq_smul_id i φ := by
    obtain ⟨h01, h10, hd⟩ := double_entries h2 φ
    obtain ⟨c, hc⟩ := hS.exists_eq_smul_id i (biprod.inl ≫ φ.hom ≫ biprod.fst)
    refine ⟨c, hom_ext ?_⟩
    rw [smul_hom, id_hom]
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [Category.assoc, h01, h10, ← hd, hc, Linear.comp_smul,
        Linear.smul_comp, Category.comp_id, biprod.inl_fst, biprod.inl_snd,
        biprod.inr_fst, biprod.inr_snd, smul_zero]
  eq_zero_of_ne {i j} hij φ := by
    apply hom_ext
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      exact (hS.eq_zero_of_ne hij _).trans (by simp)
  exists_decomposition V := by
    have hba : V.snd ≫ V.fst = -(V.fst ≫ V.snd) := by rw [V.comm, neg_one_smul, neg_neg]
    let P := eigenProj (k := k) V.fst true
    have hPa : P ≫ V.fst = P := (eigenProj_comp V.fst_sq true).1.trans (by simp [boolSign, P])
    have haP : V.fst ≫ P = P := (eigenProj_comp V.fst_sq true).2.trans (by simp [boolSign, P])
    obtain ⟨U, i, e, hie, hei⟩ :=
      IsIdempotentComplete.idempotents_split V.X P (eigenProj_idem h2 V.fst_sq true)
    have hia : i ≫ V.fst = i := by
      have hiP : i ≫ P = i := by rw [← hei, ← Category.assoc, hie, Category.id_comp]
      conv_lhs => rw [← hiP, Category.assoc, hPa, hiP]
    have hae : V.fst ≫ e = e := by
      have hPe : P ≫ e = e := by rw [← hei, Category.assoc, hie, Category.comp_id]
      conv_lhs => rw [← hPe, ← Category.assoc, haP, hPe]
    have hoff : i ≫ V.snd ≫ e = 0 := by
      have h : i ≫ V.snd ≫ e = -(i ≫ V.snd ≫ e) := by
        calc i ≫ V.snd ≫ e = (i ≫ V.fst) ≫ V.snd ≫ e := by rw [hia]
          _ = -(i ≫ V.snd ≫ V.fst ≫ e) := by
            rw [Category.assoc, ← Category.assoc V.fst, V.comm, neg_one_smul,
              Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc]
          _ = _ := by rw [hae]
      have h' : (2 : k) • (i ≫ V.snd ≫ e) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [h]
        exact neg_add_cancel _
      exact (smul_eq_zero.1 h').resolve_left h2
    obtain ⟨n, t, inj, prj, h₁, h₂, h₃⟩ := hS.exists_decomposition U
    let ι' : ∀ a, double (k := k) (S (t a)) ⟶ V := fun a =>
      ⟨biprod.fst ≫ inj a ≫ i + biprod.snd ≫ inj a ≫ i ≫ V.snd, by
          apply biprod.hom_ext' <;> simp [hia, hba, reassoc_of% hia], by
          apply biprod.hom_ext' <;> simp [V.snd_sq]⟩
    let π' : ∀ a, V ⟶ double (k := k) (S (t a)) := fun a =>
      ⟨e ≫ prj a ≫ biprod.inl + V.snd ≫ e ≫ prj a ≫ biprod.inr, by
          apply biprod.hom_ext <;>
            simp [reassoc_of% hae, reassoc_of% V.comm], by
          apply biprod.hom_ext <;> simp [reassoc_of% V.snd_sq]⟩
    refine IsStandardFamily.exists_decomposition_of_fintype
      (S := fun i : ι => double (k := k) (S i)) t ι' π' ?_ ?_ ?_
    · intro a
      refine hom_ext ?_
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [ι', π', reassoc_of% hie, reassoc_of% hoff, reassoc_of% V.snd_sq, h₁]
    · intro a b hab
      refine hom_ext ?_
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [ι', π', reassoc_of% hie, reassoc_of% hoff, reassoc_of% V.snd_sq, h₂ a b hab]
    · refine hom_ext ?_
      have hsum : ∀ a, (π' a ≫ ι' a).hom =
          e ≫ (prj a ≫ inj a) ≫ i + V.snd ≫ e ≫ (prj a ≫ inj a) ≫ i ≫ V.snd := fun a => by
        simp [ι', π']
      rw [sum_hom, id_hom, Finset.sum_congr rfl fun a _ => hsum a, Finset.sum_add_distrib]
      simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp, h₃, Category.id_comp]
      rw [hei, reassoc_of% hei]
      have hbPb : V.snd ≫ P ≫ V.snd = eigenProj (k := k) V.fst false := by
        simp only [P, eigenProj, boolSign, if_true, one_smul, Bool.false_eq_true, if_false,
          neg_smul, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp,
          Preadditive.comp_add, Category.id_comp, V.snd_sq, reassoc_of% hba,
          Preadditive.neg_comp, Category.comp_id, Category.assoc]
      rw [hbPb, eigenProj_add h2]

end InvolutionPair

end CategoryTheory
