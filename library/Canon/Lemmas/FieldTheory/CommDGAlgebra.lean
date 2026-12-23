/-
Commutative dg algebras cut out of a module.
-/
import Canon.Lemmas.AlgebraicTopology.DGAlgebra.CochainMonoid
import Canon.Lemmas.FieldTheory.AlgebraOfElements

/-!
# Commutative dg algebras cut out of a module

Pieces of a module form a commutative dg algebra exactly when they are the pieces of an object of
the category of commutative dg algebras.

## Main results

* `IsCommDGAlgebraOn.iff_exists_commDGAlgCat`: the comparison.
-/

open CategoryTheory MonoidalCategory DGAlgCat.CochainMonoid

universe u

namespace IsCommDGAlgebraOn

variable {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] {S : ℤ → Set V} {one : V}
  {mul : V → V → V} {d : V → V}

/-- The elements of a piece as elements of the module. -/
def incl (h : IsCommDGAlgebraOn R S one mul d) (p : ℤ) : h.complex.X p →ₗ[R] V :=
  (h.piece p).subtype

theorem incl_injective (h : IsCommDGAlgebraOn R S one mul d) (p : ℤ) :
    Function.Injective (h.incl p) := Subtype.val_injective

theorem incl_mem (h : IsCommDGAlgebraOn R S one mul d) {p : ℤ} (a : h.complex.X p) :
    h.incl p a ∈ S p := Subtype.prop (p := (· ∈ S p)) a

theorem exists_incl_eq (h : IsCommDGAlgebraOn R S one mul d) {p : ℤ} {a : V} (ha : a ∈ S p) :
    ∃ x : h.complex.X p, h.incl p x = a := ⟨(⟨a, ha⟩ : h.piece p), rfl⟩

theorem incl_d (h : IsCommDGAlgebraOn R S one mul d) (p : ℤ) (a : h.complex.X p) :
    h.incl (p + 1) ((h.complex.d p (p + 1)).hom a) = d (h.incl p a) := h.complex_d p a

/-- The product of elements of two pieces. -/
def pieceMul (h : IsCommDGAlgebraOn R S one mul d) {p q n : ℤ} (e : p + q = n) :
    h.complex.X p →ₗ[R] h.complex.X q →ₗ[R] h.complex.X n :=
  LinearMap.mk₂ R (fun (a : h.piece p) (b : h.piece q) =>
      (⟨mul a.1 b.1, e ▸ h.mul_mem p q a.1 a.2 b.1 b.2⟩ : h.piece n))
    (fun a a' b => Subtype.ext (h.add_mul p q a.1 a.2 a'.1 a'.2 b.1 b.2))
    (fun c a b => Subtype.ext (h.smul_mul p q c a.1 a.2 b.1 b.2))
    (fun a b b' => Subtype.ext (h.mul_add a.2 b.2 b'.2))
    fun c a b => Subtype.ext (h.mul_smul c a.2 b.2)

theorem incl_pieceMul (h : IsCommDGAlgebraOn R S one mul d) {p q n : ℤ} (e : p + q = n)
    (a : h.complex.X p) (b : h.complex.X q) :
    h.incl n (h.pieceMul e a b) = mul (h.incl p a) (h.incl q b) := rfl

/-- The unit as an element of its piece. -/
def pieceOne (h : IsCommDGAlgebraOn R S one mul d) : h.complex.X 0 :=
  (⟨one, h.one_mem⟩ : h.piece 0)

theorem incl_pieceOne (h : IsCommDGAlgebraOn R S one mul d) : h.incl 0 h.pieceOne = one := rfl

theorem mul_one (h : IsCommDGAlgebraOn R S one mul d) {p : ℤ} {a : V} (ha : a ∈ S p) :
    mul a one = a := by
  rw [h.mul_comm p 0 a ha one h.one_mem, h.one_mul p a ha, mul_zero, Int.negOnePow_zero, one_smul]

theorem d_one (h : IsCommDGAlgebraOn R S one mul d) : d one = 0 := by
  have e := h.d_mul 0 0 one h.one_mem one h.one_mem
  have e1 := h.d_mem 0 one h.one_mem
  rw [h.one_mul 0 one h.one_mem, h.mul_one e1, h.one_mul _ _ e1, Int.negOnePow_zero, one_smul] at e
  exact left_eq_add.1 e

/-- The monoid of complexes that the pieces form. -/
noncomputable def mon (h : IsCommDGAlgebraOn R S one mul d) :
    Mon (CochainComplex (ModuleCat.{u} R) ℤ) where
  X := h.complex
  mon :=
    { one := unitHom h.pieceOne (h.incl_injective _ (by
        refine (h.incl_d 0 _).trans ?_
        rw [h.incl_pieceOne, h.d_one, map_zero]))
      mul := mulHom h.pieceMul fun {p q n} e x y => by
        subst e
        refine h.incl_injective _ ((h.incl_d _ _).trans ?_)
        rw [map_add, map_zsmul, h.incl_pieceMul, h.incl_pieceMul, h.incl_pieceMul, h.incl_d,
          h.incl_d]
        exact h.d_mul p q _ (h.incl_mem x) _ (h.incl_mem y)
      one_mul := (one_mul_iff _ _).2 fun {n} x => by
        rw [unitElement_unitHom, degreeMul_mulHom]
        exact h.incl_injective _ (h.one_mul n _ (h.incl_mem x))
      mul_one := (mul_one_iff _ _).2 fun {n} x => by
        rw [unitElement_unitHom, degreeMul_mulHom]
        exact h.incl_injective _ (h.mul_one (h.incl_mem x))
      mul_assoc := (mul_assoc_iff _).2 fun {p q r n} e e' x y z => by
        simp only [degreeMul_mulHom]
        exact h.incl_injective _
          (h.mul_assoc p q r _ (h.incl_mem x) _ (h.incl_mem y) _ (h.incl_mem z)) }

/-- An element of a piece in the dg algebra of the pieces. -/
noncomputable def element (h : IsCommDGAlgebraOn R S one mul d) (p : ℤ) :
    h.complex.X p →ₗ[R] (ofMon h.mon).carrier :=
  cochain h.mon p

theorem element_mul (h : IsCommDGAlgebraOn R S one mul d) {p q n : ℤ} (e : p + q = n)
    (x : h.complex.X p) (y : h.complex.X q) :
    h.element p x * h.element q y = h.element n (h.pieceMul e x y) :=
  (cochain_mul_cochain h.mon e x y).trans (congrArg _ (degreeMul_mulHom _ _ _ _ _))

theorem element_d (h : IsCommDGAlgebraOn R S one mul d) (p : ℤ) (x : h.complex.X p) :
    (ofMon h.mon).d (h.element p x) = h.element (p + 1) ((h.complex.d p (p + 1)).hom x) :=
  totalD_cochain h.mon p x

theorem mem_deg_iff (h : IsCommDGAlgebraOn R S one mul d) {p m : ℤ} (e : -m = p)
    {a : (ofMon h.mon).carrier} :
    a ∈ (ofMon h.mon).deg m ↔ ∃ x : h.complex.X p, h.element p x = a := by
  subst e
  exact Iff.rfl

theorem element_one (h : IsCommDGAlgebraOn R S one mul d) : h.element 0 h.pieceOne = 1 :=
  congrArg (cochain h.mon 0) (unitElement_unitHom h.pieceOne _).symm

/-- The dg algebra of the pieces, mapped to the module. -/
noncomputable def toModule (h : IsCommDGAlgebraOn R S one mul d) :
    (ofMon h.mon).carrier →ₗ[R] V :=
  DirectSum.toModule R ℤ V h.incl

theorem toModule_element (h : IsCommDGAlgebraOn R S one mul d) (p : ℤ) (x : h.complex.X p) :
    h.toModule (h.element p x) = h.incl p x :=
  DirectSum.toModule_lof _ _ _

theorem isGradedCommutative (h : IsCommDGAlgebraOn R S one mul d) :
    (ofMon h.mon).IsGradedCommutative := fun {m n a b} ha hb => by
  obtain ⟨x, rfl⟩ := (h.mem_deg_iff rfl).1 ha
  obtain ⟨y, rfl⟩ := (h.mem_deg_iff rfl).1 hb
  rw [h.element_mul rfl, h.element_mul (add_comm _ _), ← map_zsmul]
  refine congrArg _ (h.incl_injective _ ?_)
  rw [map_zsmul, h.incl_pieceMul, h.incl_pieceMul, ← neg_mul_neg]
  exact h.mul_comm _ _ _ (h.incl_mem x) _ (h.incl_mem y)

theorem bijOn_toModule (h : IsCommDGAlgebraOn R S one mul d) (p : ℤ) :
    Set.BijOn h.toModule ((ofMon h.mon).deg (-p)) (S p) := by
  refine ⟨fun a ha => ?_, fun a ha b hb e => ?_, fun a ha => ?_⟩
  · obtain ⟨x, rfl⟩ := (h.mem_deg_iff (neg_neg p)).1 ha
    rw [toModule_element]
    exact h.incl_mem x
  · obtain ⟨x, rfl⟩ := (h.mem_deg_iff (neg_neg p)).1 ha
    obtain ⟨y, rfl⟩ := (h.mem_deg_iff (neg_neg p)).1 hb
    rw [toModule_element, toModule_element] at e
    rw [h.incl_injective p e]
  · obtain ⟨x, rfl⟩ := h.exists_incl_eq ha
    exact ⟨h.element p x, (h.mem_deg_iff (neg_neg p)).2 ⟨x, rfl⟩, h.toModule_element p x⟩

theorem toModule_one (h : IsCommDGAlgebraOn R S one mul d) : h.toModule 1 = one := by
  rw [← h.element_one, h.toModule_element, h.incl_pieceOne]

theorem toModule_mul (h : IsCommDGAlgebraOn R S one mul d) (p q : ℤ) {a b : (ofMon h.mon).carrier}
    (ha : a ∈ (ofMon h.mon).deg (-p)) (hb : b ∈ (ofMon h.mon).deg (-q)) :
    h.toModule (a * b) = mul (h.toModule a) (h.toModule b) := by
  obtain ⟨x, rfl⟩ := (h.mem_deg_iff (neg_neg p)).1 ha
  obtain ⟨y, rfl⟩ := (h.mem_deg_iff (neg_neg q)).1 hb
  rw [h.element_mul rfl, h.toModule_element, h.toModule_element, h.toModule_element,
    h.incl_pieceMul]

theorem toModule_d (h : IsCommDGAlgebraOn R S one mul d) (p : ℤ) {a : (ofMon h.mon).carrier}
    (ha : a ∈ (ofMon h.mon).deg (-p)) : h.toModule ((ofMon h.mon).d a) = d (h.toModule a) := by
  obtain ⟨x, rfl⟩ := (h.mem_deg_iff (neg_neg p)).1 ha
  rw [h.element_d, h.toModule_element, h.toModule_element, h.incl_d]

/-- **Comparison with commutative dg algebras.**  Pieces of a module form a commutative dg algebra
exactly when a linear map from an object of the category of commutative dg algebras carries its
homogeneous elements bijectively onto them, and its unit, products and differential to the given
ones. -/
theorem iff_exists_commDGAlgCat :
    IsCommDGAlgebraOn R S one mul d ↔
      ∃ (A : CommDGAlgCat.{u} R) (e : A.obj.carrier →ₗ[R] V),
        (∀ p, Set.BijOn e (A.obj.deg (-p)) (S p)) ∧ e 1 = one ∧
        (∀ p q, ∀ a ∈ A.obj.deg (-p), ∀ b ∈ A.obj.deg (-q), e (a * b) = mul (e a) (e b)) ∧
        ∀ p, ∀ a ∈ A.obj.deg (-p), e (A.obj.d a) = d (e a) := by
  constructor
  · exact fun h => ⟨⟨ofMon h.mon, h.isGradedCommutative⟩, h.toModule, h.bijOn_toModule,
      h.toModule_one, fun p q a ha b hb => h.toModule_mul p q ha hb,
      fun p a ha => h.toModule_d p ha⟩
  · rintro ⟨A, e, he, rfl, hm, hd⟩
    have hs : ∀ p, ∀ x ∈ S p, ∃ a ∈ A.obj.deg (-p), e a = x := fun p x hx => (he p).surjOn hx
    have hi : ∀ p, ∀ a ∈ A.obj.deg (-p), e a ∈ S p := fun p a ha => (he p).mapsTo ha
    have h1 : (1 : A.obj.carrier) ∈ A.obj.deg (-0) := by
      rw [neg_zero]
      exact SetLike.GradedOne.one_mem
    have hp : ∀ p q, ∀ a ∈ A.obj.deg (-p), ∀ b ∈ A.obj.deg (-q), a * b ∈ A.obj.deg (-(p + q)) :=
      fun p q a ha b hb => by
        rw [neg_add]
        exact SetLike.GradedMul.mul_mem ha hb
    have hD : ∀ p, ∀ a ∈ A.obj.deg (-p), A.obj.d a ∈ A.obj.deg (-(p + 1)) := fun p a ha => by
      rw [neg_add']
      exact A.obj.d_mem ha
    constructor
    · exact fun p => by simpa using hi p 0 (Submodule.zero_mem _)
    · intro p x hx y hy
      obtain ⟨a, ha, rfl⟩ := hs p x hx
      obtain ⟨b, hb, rfl⟩ := hs p y hy
      rw [← map_add]
      exact hi p _ (Submodule.add_mem _ ha hb)
    · intro p c x hx
      obtain ⟨a, ha, rfl⟩ := hs p x hx
      rw [← map_smul]
      exact hi p _ (Submodule.smul_mem _ c ha)
    · exact hi 0 1 h1
    · intro p q x hx y hy
      obtain ⟨a, ha, rfl⟩ := hs p x hx
      obtain ⟨b, hb, rfl⟩ := hs q y hy
      rw [← hm p q a ha b hb]
      exact hi _ _ (hp p q a ha b hb)
    · intro p x hx
      obtain ⟨a, ha, rfl⟩ := hs p x hx
      rw [← hd p a ha]
      exact hi _ _ (hD p a ha)
    · intro p q x hx x' hx' y hy
      obtain ⟨a, ha, rfl⟩ := hs p x hx
      obtain ⟨a', ha', rfl⟩ := hs p x' hx'
      obtain ⟨b, hb, rfl⟩ := hs q y hy
      rw [← map_add, ← hm p q _ (Submodule.add_mem _ ha ha') b hb, _root_.add_mul, map_add,
        hm p q a ha b hb, hm p q a' ha' b hb]
    · intro p q c x hx y hy
      obtain ⟨a, ha, rfl⟩ := hs p x hx
      obtain ⟨b, hb, rfl⟩ := hs q y hy
      rw [← map_smul, ← hm p q _ (Submodule.smul_mem _ c ha) b hb, smul_mul_assoc, map_smul,
        hm p q a ha b hb]
    · intro p x hx
      obtain ⟨a, ha, rfl⟩ := hs p x hx
      rw [← hm 0 p 1 h1 a ha, _root_.one_mul]
    · intro p q r x hx y hy z hz
      obtain ⟨a, ha, rfl⟩ := hs p x hx
      obtain ⟨b, hb, rfl⟩ := hs q y hy
      obtain ⟨c, hc, rfl⟩ := hs r z hz
      rw [← hm p q a ha b hb, ← hm _ r _ (hp p q a ha b hb) c hc, ← hm q r b hb c hc,
        ← hm p _ a ha _ (hp q r b hb c hc), _root_.mul_assoc]
    · intro p q x hx y hy
      obtain ⟨a, ha, rfl⟩ := hs p x hx
      obtain ⟨b, hb, rfl⟩ := hs q y hy
      rw [← hm p q a ha b hb, ← hm q p b hb a ha, A.property ha hb, map_zsmul, neg_mul_neg]
      rfl
    · intro p x hx y hy
      obtain ⟨a, ha, rfl⟩ := hs p x hx
      obtain ⟨b, hb, rfl⟩ := hs p y hy
      rw [← map_add, ← hd p _ (Submodule.add_mem _ ha hb), map_add, map_add, hd p a ha, hd p b hb]
    · intro p c x hx
      obtain ⟨a, ha, rfl⟩ := hs p x hx
      rw [← map_smul, ← hd p _ (Submodule.smul_mem _ c ha), map_smul, map_smul, hd p a ha]
    · intro p x hx
      obtain ⟨a, ha, rfl⟩ := hs p x hx
      rw [← hd p a ha, ← hd _ _ (hD p a ha), A.obj.d_d, map_zero]
    · intro p q x hx y hy
      obtain ⟨a, ha, rfl⟩ := hs p x hx
      obtain ⟨b, hb, rfl⟩ := hs q y hy
      rw [← hm p q a ha b hb, ← hd _ _ (hp p q a ha b hb), A.obj.d_mul b ha, map_add, map_zsmul,
        hm _ q _ (hD p a ha) b hb, hm p _ a ha _ (hD q b hb), hd p a ha, hd q b hb,
        Int.negOnePow_neg]
      rfl

end IsCommDGAlgebraOn
