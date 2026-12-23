import Canon.CategoryTheory.Monoidal.TwoSidedBar
import Canon.Lemmas.CategoryTheory.Monoidal.TwoSidedBar
import Canon.Lemmas.CategoryTheory.Monoidal.TypesModObj
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Data.ZMod.Basic

namespace CategoryTheory.TwoSidedBarSanity

universe v u

open CategoryTheory MonoidalCategory MonObj Opposite

section General

open Simplicial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Y G X : C) [MonObj G] [ModObj G X]
  [RightModObj G Y]

/-- The object of `q`-simplices of `B(Y, G, X)` is `Y ⊗ G^{⊗ q} ⊗ X`. -/
theorem twoSidedBar_obj (q : ℕ) : (twoSidedBar Y G X) _⦋q⦌ = Y ⊗ barTail G X q :=
  rfl

/-- The object of `0`-simplices of `B(Y, G, X)` is `Y ⊗ X`: there is no copy of `G`. -/
theorem twoSidedBar_obj_zero : (twoSidedBar Y G X) _⦋0⦌ = Y ⊗ X :=
  rfl

/-- The object of `2`-simplices of `B(Y, G, X)` is `Y ⊗ (G ⊗ (G ⊗ X))`: two copies of `G`. -/
theorem twoSidedBar_obj_two : (twoSidedBar Y G X) _⦋2⦌ = Y ⊗ (G ⊗ (G ⊗ X)) :=
  rfl

/-- The face `d_0` of `B(Y, G, X)` lets the first copy of `G` act on `Y` from the right. -/
theorem twoSidedBar_δ_zero (q : ℕ) :
    (twoSidedBar Y G X).δ (0 : Fin (q + 2)) =
      (α_ Y G (barTail G X q)).inv ≫ RightModObj.smul ▷ barTail G X q :=
  SimplicialObject.ofFaceDegeneracy_δ _ _ _ _ _ _ _ _ _ 0

/-- The face `d_{i + 1}` of `B(Y, G, X)` is the `i`-th face of `G^{⊗ (q + 1)} ⊗ X`, behind
`Y`. -/
theorem twoSidedBar_δ_succ (q : ℕ) (i : Fin (q + 1)) :
    (twoSidedBar Y G X).δ i.succ = Y ◁ barTailFace G X q i :=
  SimplicialObject.ofFaceDegeneracy_δ _ _ _ _ _ _ _ _ _ i.succ

/-- On `1`-simplices the last face `d_1 : Y ⊗ G ⊗ X ⟶ Y ⊗ X` lets `G` act on `X`. -/
theorem twoSidedBar_δ_one_of_one : (twoSidedBar Y G X).δ (1 : Fin 2) = Y ◁ γ[G, X] :=
  twoSidedBar_δ_succ Y G X 0 0

/-- On `2`-simplices the middle face `d_1 : Y ⊗ G ⊗ G ⊗ X ⟶ Y ⊗ G ⊗ X` multiplies the two copies
of `G`. -/
theorem twoSidedBar_δ_one_of_two :
    (twoSidedBar Y G X).δ (1 : Fin 3) = Y ◁ ((α_ G G X).inv ≫ μ ▷ X) :=
  twoSidedBar_δ_succ Y G X 1 0

/-- On `2`-simplices the last face `d_2 : Y ⊗ G ⊗ G ⊗ X ⟶ Y ⊗ G ⊗ X` lets the second copy of `G`
act on `X`. -/
theorem twoSidedBar_δ_two_of_two : (twoSidedBar Y G X).δ (2 : Fin 3) = Y ◁ G ◁ γ[G, X] :=
  twoSidedBar_δ_succ Y G X 1 1

/-- The degeneracy `s_j` of `B(Y, G, X)` is the `j`-th degeneracy of `G^{⊗ q} ⊗ X`, behind
`Y`. -/
theorem twoSidedBar_σ (q : ℕ) (j : Fin (q + 1)) :
    (twoSidedBar Y G X).σ j = Y ◁ barTailDegeneracy G X q j :=
  SimplicialObject.ofFaceDegeneracy_σ _ _ _ _ _ _ _ _ _ j

/-- On `0`-simplices the degeneracy `s_0 : Y ⊗ X ⟶ Y ⊗ G ⊗ X` inserts the unit of `G`. -/
theorem twoSidedBar_σ_zero_of_zero :
    (twoSidedBar Y G X).σ (0 : Fin 1) = Y ◁ ((λ_ X).inv ≫ η ▷ X) :=
  twoSidedBar_σ Y G X 0 0

/-- On `1`-simplices the degeneracy `s_1 : Y ⊗ G ⊗ X ⟶ Y ⊗ G ⊗ G ⊗ X` inserts the unit of `G`
after the copy of `G`. -/
theorem twoSidedBar_σ_one_of_one :
    (twoSidedBar Y G X).σ (1 : Fin 2) = Y ◁ G ◁ ((λ_ X).inv ≫ η ▷ X) :=
  twoSidedBar_σ Y G X 1 1

/-- The two-sided bar construction is determined by its simplices, faces and degeneracies: a
simplicial object `S` with isomorphisms `c q : S_q ≅ Y ⊗ G^{⊗ q} ⊗ X` that carry the faces and
degeneracies of `S` to those of the source is isomorphic to `B(Y, G, X)`, by exactly one
isomorphism with the components `c q`. In particular nothing depends on how a simplicial
operator is written as a composite of faces and degeneracies. -/
theorem twoSidedBar_existsUnique_iso (S : SimplicialObject C)
    (c : ∀ q : ℕ, S _⦋q⦌ ≅ Y ⊗ barTail G X q)
    (hδ₀ : ∀ q : ℕ, S.δ (0 : Fin (q + 2)) = (c (q + 1)).hom ≫
      ((α_ Y G (barTail G X q)).inv ≫ RightModObj.smul ▷ barTail G X q) ≫ (c q).inv)
    (hδ : ∀ (q : ℕ) (i : Fin (q + 1)), S.δ i.succ =
      (c (q + 1)).hom ≫ Y ◁ barTailFace G X q i ≫ (c q).inv)
    (hσ : ∀ (q : ℕ) (j : Fin (q + 1)), S.σ j =
      (c q).hom ≫ Y ◁ barTailDegeneracy G X q j ≫ (c (q + 1)).inv) :
    ∃! e : S ≅ twoSidedBar Y G X, ∀ q : ℕ, e.app (op ⦋q⦌) = c q := by
  obtain ⟨e, he⟩ := SimplicialObject.exists_iso_of_δ_σ (T := twoSidedBar Y G X) c
    (fun q i => by
      cases i using Fin.cases with
      | zero =>
        rw [hδ₀, twoSidedBar_δ_zero]
        simp only [Category.assoc]
        erw [Iso.inv_hom_id, Category.comp_id]
        rfl
      | succ i =>
        rw [hδ, twoSidedBar_δ_succ]
        simp only [Category.assoc]
        erw [Iso.inv_hom_id, Category.comp_id]
        rfl)
    (fun q j => by
      rw [hσ, twoSidedBar_σ]
      simp only [Category.assoc]
      erw [Iso.inv_hom_id, Category.comp_id]
      rfl)
  refine ⟨e, he, fun e' he' => ?_⟩
  ext n
  induction n using Opposite.rec with | _ n => ?_
  exact (congrArg Iso.hom (he' n.len)).trans (congrArg Iso.hom (he n.len)).symm

end General

section Types

attribute [local instance] typeMonObj typeModObj typeRightModObj

variable (A Y X : Type u) [Monoid A] [MulAction Aᵐᵒᵖ Y] [MulAction A X]

/-- `G^{⊗ q} ⊗ * ≃ Gᵠ` in the category of types. -/
def barTailPUnitEquiv : (q : ℕ) → barTail A PUnit.{u + 1} q ≃ (Fin q → A)
  | 0 =>
    { toFun _ := Fin.elim0
      invFun _ := PUnit.unit
      left_inv _ := rfl
      right_inv _ := funext fun i => i.elim0 }
  | q + 1 => (Equiv.prodCongr (Equiv.refl A) (barTailPUnitEquiv q)).trans
      (Fin.consEquiv fun _ => A)

open Simplicial

/-- For a monoid `A` acting on a set `Y` from the right and on a set `X` from the left,
`d_0(y, g, x) = (y · g, x)` on the `1`-simplices of `B(Y, A, X)`. -/
theorem twoSidedBar_δ_zero_apply (y : Y) (g : A) (x : X) :
    (twoSidedBar Y A X).δ (0 : Fin 2) (y, g, x) = (MulOpposite.op g • y, x) := by
  rw [twoSidedBar_δ_zero]
  rfl

/-- `d_1(y, g, x) = (y, g · x)` on the `1`-simplices of `B(Y, A, X)`. -/
theorem twoSidedBar_δ_one_apply (y : Y) (g : A) (x : X) :
    (twoSidedBar Y A X).δ (1 : Fin 2) (y, g, x) = (y, g • x) := by
  rw [twoSidedBar_δ_one_of_one]
  rfl

/-- `d_0(y, g, h, x) = (y · g, h, x)` on the `2`-simplices of `B(Y, A, X)`. -/
theorem twoSidedBar_δ_zero_apply₂ (y : Y) (g h : A) (x : X) :
    (twoSidedBar Y A X).δ (0 : Fin 3) (y, g, h, x) = (MulOpposite.op g • y, h, x) := by
  rw [twoSidedBar_δ_zero]
  rfl

/-- `d_1(y, g, h, x) = (y, g h, x)` on the `2`-simplices of `B(Y, A, X)`: the two copies of `A`
are multiplied in their order. -/
theorem twoSidedBar_δ_one_apply₂ (y : Y) (g h : A) (x : X) :
    (twoSidedBar Y A X).δ (1 : Fin 3) (y, g, h, x) = (y, g * h, x) := by
  rw [twoSidedBar_δ_one_of_two]
  rfl

/-- `d_2(y, g, h, x) = (y, g, h · x)` on the `2`-simplices of `B(Y, A, X)`. -/
theorem twoSidedBar_δ_two_apply₂ (y : Y) (g h : A) (x : X) :
    (twoSidedBar Y A X).δ (2 : Fin 3) (y, g, h, x) = (y, g, h • x) := by
  rw [twoSidedBar_δ_two_of_two]
  rfl

/-- `s_0(y, x) = (y, 1, x)` on the `0`-simplices of `B(Y, A, X)`. -/
theorem twoSidedBar_σ_zero_apply (y : Y) (x : X) :
    (twoSidedBar Y A X).σ (0 : Fin 1) (y, x) = (y, 1, x) := by
  rw [twoSidedBar_σ]
  rfl

/-- `s_0(y, g, x) = (y, 1, g, x)` on the `1`-simplices of `B(Y, A, X)`: the unit is inserted
before the copy of `A`. -/
theorem twoSidedBar_σ_zero_apply₁ (y : Y) (g : A) (x : X) :
    (twoSidedBar Y A X).σ (0 : Fin 2) (y, g, x) = (y, 1, g, x) := by
  rw [twoSidedBar_σ]
  rfl

/-- `s_1(y, g, x) = (y, g, 1, x)` on the `1`-simplices of `B(Y, A, X)`: the unit is inserted
after the copy of `A`. -/
theorem twoSidedBar_σ_one_apply₁ (y : Y) (g : A) (x : X) :
    (twoSidedBar Y A X).σ (1 : Fin 2) (y, g, x) = (y, g, 1, x) := by
  rw [twoSidedBar_σ]
  rfl

/-- The natural numbers under multiplication, acting on themselves from both sides:
`d_0(2, 3, 5) = (6, 5)`. -/
theorem twoSidedBar_nat_δ_zero :
    (twoSidedBar ℕ ℕ ℕ).δ (0 : Fin 2) ((2, 3, 5) : ℕ × ℕ × ℕ) = ((6, 5) : ℕ × ℕ) :=
  twoSidedBar_δ_zero_apply ℕ ℕ ℕ 2 3 5

/-- The natural numbers under multiplication, acting on themselves from both sides:
`d_1(2, 3, 5) = (2, 15)`. -/
theorem twoSidedBar_nat_δ_one :
    (twoSidedBar ℕ ℕ ℕ).δ (1 : Fin 2) ((2, 3, 5) : ℕ × ℕ × ℕ) = ((2, 15) : ℕ × ℕ) :=
  twoSidedBar_δ_one_apply ℕ ℕ ℕ 2 3 5

/-- The natural numbers under multiplication, acting on themselves from both sides:
`s_0(2, 3, 5) = (2, 1, 3, 5)`. The unit is put before the copy `3` of `ℕ`, not after it. -/
theorem twoSidedBar_nat_σ_zero :
    (twoSidedBar ℕ ℕ ℕ).σ (0 : Fin 2) ((2, 3, 5) : ℕ × ℕ × ℕ) =
      ((2, 1, 3, 5) : ℕ × ℕ × ℕ × ℕ) :=
  twoSidedBar_σ_zero_apply₁ ℕ ℕ ℕ 2 3 5

/-- The first and the last face of `B(ℕ, ℕ, ℕ)` on `1`-simplices differ. -/
theorem twoSidedBar_nat_δ_zero_ne_δ_one :
    (twoSidedBar ℕ ℕ ℕ).δ (0 : Fin 2) ≠ (twoSidedBar ℕ ℕ ℕ).δ (1 : Fin 2) := by
  intro h
  have h1 := congrArg (fun f => (f ((2, 3, 5) : ℕ × ℕ × ℕ) : ℕ × ℕ)) h
  simp only [twoSidedBar_nat_δ_zero, twoSidedBar_nat_δ_one] at h1
  exact absurd h1 (by decide)

/-- The face `d_0` of `B(ℕ, ℕ, ℕ)` on `1`-simplices is not injective: `(1, 2, 5)` and
`(2, 1, 5)` both go to `(2, 5)`. So `B(ℕ, ℕ, ℕ)` is not a constant simplicial object. -/
theorem twoSidedBar_nat_δ_zero_not_injective :
    ¬ Function.Injective ((twoSidedBar ℕ ℕ ℕ).δ (0 : Fin 2)) := by
  intro h
  have h1 : ((1, 2, 5) : ℕ × ℕ × ℕ) = (2, 1, 5) :=
    h ((twoSidedBar_δ_zero_apply ℕ ℕ ℕ 1 2 5).trans (twoSidedBar_δ_zero_apply ℕ ℕ ℕ 2 1 5).symm)
  exact absurd h1 (by decide)

/-- In the free monoid on two letters `a = true` and `b = false`, acting on itself from both
sides, the middle face of `B` sends `(1, a, b, 1)` to `(1, a b, 1)` and not to `(1, b a, 1)`. -/
theorem twoSidedBar_freeMonoid_δ_one :
    (twoSidedBar (FreeMonoid Bool) (FreeMonoid Bool) (FreeMonoid Bool)).δ (1 : Fin 3)
        ((1, FreeMonoid.of true, FreeMonoid.of false, 1) :
          FreeMonoid Bool × FreeMonoid Bool × FreeMonoid Bool × FreeMonoid Bool) ≠
      ((1, FreeMonoid.of false * FreeMonoid.of true, 1) :
        FreeMonoid Bool × FreeMonoid Bool × FreeMonoid Bool) := by
  intro h
  have h1 : FreeMonoid.of true * FreeMonoid.of false =
      FreeMonoid.of false * FreeMonoid.of true :=
    congrArg (fun p : FreeMonoid Bool × FreeMonoid Bool × FreeMonoid Bool => p.2.1)
      ((twoSidedBar_δ_one_apply₂ (FreeMonoid Bool) (FreeMonoid Bool) (FreeMonoid Bool) 1
        (FreeMonoid.of true) (FreeMonoid.of false) 1).symm.trans h)
  exact absurd (congrArg FreeMonoid.toList h1) (by decide)

/-- With the one-point set on both sides, the `q`-simplices of `B(*, A, *)` are the `q`-tuples
of elements of `A`: the simplices of the nerve of the monoid `A`. -/
theorem twoSidedBar_punit_equiv (q : ℕ) :
    Nonempty ((twoSidedBar PUnit.{u + 1} A PUnit.{u + 1}) _⦋q⦌ ≃ (Fin q → A)) :=
  ⟨(Equiv.punitProd _).trans (barTailPUnitEquiv A q)⟩

/-- `B(*, ℤ/2, *)`, for the multiplicative monoid of `ℤ/2`, is not isomorphic to the constant
simplicial object on its `0`-simplices: it has two `1`-simplices and one `0`-simplex. -/
theorem twoSidedBar_zmod_two_not_const :
    IsEmpty (twoSidedBar PUnit.{1} (ZMod 2) PUnit.{1} ≅
      (SimplicialObject.const (Type)).obj ((twoSidedBar PUnit.{1} (ZMod 2) PUnit.{1}) _⦋0⦌)) := by
  refine ⟨fun e => ?_⟩
  have e1 : (twoSidedBar PUnit.{1} (ZMod 2) PUnit.{1}) _⦋1⦌ ≃ PUnit.{1} × PUnit.{1} :=
    (e.app (op ⦋1⦌)).toEquiv
  obtain ⟨e2⟩ := twoSidedBar_punit_equiv (ZMod 2) 1
  have h := Fintype.card_congr (e2.symm.trans e1)
  revert h
  decide

end Types

section EG

attribute [local instance] typeMonObj typeModObj typeRightModObj

variable (G : Type u) [Group G]

/-- `E G` in homogeneous coordinates: the simplicial set `[q] ↦ G^{q + 1}`, on which a monotone
map `f` acts by `h ↦ h ∘ f`. -/
def egSimplicial : SimplicialObject (Type u) where
  obj n := Fin (n.unop.len + 1) → G
  map f := ↾fun h => h ∘ f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Bar to homogeneous coordinates: `(y, g₁, …, g_q) ↦ (y, y g₁, …, y g₁ ⋯ g_q)`. -/
def hmg : (q : ℕ) → G × barTail G PUnit.{u + 1} q → (Fin (q + 1) → G)
  | 0, p => fun _ => p.1
  | q + 1, p => Fin.cons p.1 (hmg q (p.1 * p.2.1, p.2.2))

/-- Homogeneous to bar coordinates: `(h₀, …, h_q) ↦ (h₀, h₀⁻¹ h₁, …, h_{q-1}⁻¹ h_q)`. -/
def bar : (q : ℕ) → (Fin (q + 1) → G) → G × barTail G PUnit.{u + 1} q
  | 0, h => (h 0, PUnit.unit)
  | q + 1, h => (h 0, ((h 0)⁻¹ * h 1, (bar q (Fin.tail h)).2))

/-- The first homogeneous coordinate is the coordinate in `Y = G`. -/
theorem hmg_zero (q : ℕ) (p : G × barTail G PUnit.{u + 1} q) : hmg G q p 0 = p.1 := by
  cases q <;> rfl

/-- The coordinate in `Y = G` is the first homogeneous coordinate. -/
theorem bar_fst (q : ℕ) (h : Fin (q + 1) → G) : (bar G q h).1 = h 0 := by
  cases q <;> rfl

/-- The two changes of coordinates are inverse to each other. -/
theorem hmg_bar : ∀ (q : ℕ) (h : Fin (q + 1) → G), hmg G q (bar G q h) = h
  | 0, h => funext fun i => by fin_cases i; rfl
  | q + 1, h => by
    change Fin.cons (h 0) (hmg G q (h 0 * ((h 0)⁻¹ * h 1), (bar G q (Fin.tail h)).2)) = h
    rw [mul_inv_cancel_left]
    have : (h 1, (bar G q (Fin.tail h)).2) = bar G q (Fin.tail h) :=
      Prod.ext (bar_fst G q (Fin.tail h)).symm rfl
    rw [this, hmg_bar q]
    exact Fin.cons_self_tail h

/-- The two changes of coordinates are inverse to each other. -/
theorem bar_hmg : ∀ (q : ℕ) (p : G × barTail G PUnit.{u + 1} q), bar G q (hmg G q p) = p
  | 0, _ => rfl
  | q + 1, p => by
    change (p.1, (p.1⁻¹ * hmg G q (p.1 * p.2.1, p.2.2) 0,
      (bar G q (hmg G q (p.1 * p.2.1, p.2.2))).2)) = p
    rw [hmg_zero, bar_hmg q, inv_mul_cancel_left]
    rfl

open Simplicial in
/-- The `q`-simplices of `E G` are those of `B(G, G, *)`, in the two coordinates. -/
def egIso (q : ℕ) : (egSimplicial G) _⦋q⦌ ≅ G ⊗ barTail G PUnit.{u + 1} q :=
  Equiv.toIso ⟨bar G q, hmg G q, fun h => hmg_bar G q h, fun p => bar_hmg G q p⟩

/-- Deleting the entry `0` of a tuple is the right action on `Y = G` in bar coordinates. -/
theorem hmg_face_zero (q : ℕ) (p : G × barTail G PUnit.{u + 1} (q + 1)) :
    hmg G (q + 1) p ∘ (SimplexCategory.δ (0 : Fin (q + 2))).toOrderHom =
      hmg G q (p.1 * p.2.1, p.2.2) :=
  rfl

/-- Deleting the entry `j + 1` of a tuple is the `j`-th face of `G^{⊗ (q + 1)} ⊗ *` in bar
coordinates. -/
theorem hmg_face_succ : ∀ (q : ℕ) (j : Fin (q + 1)) (p : G × barTail G PUnit.{u + 1} (q + 1)),
    hmg G (q + 1) p ∘ (SimplexCategory.δ j.succ).toOrderHom =
      hmg G q (p.1, barTailFace G PUnit.{u + 1} q j p.2)
  | 0, j, p => by
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    funext k
    fin_cases k
    rfl
  | q + 1, j, p => by
    funext k
    induction j using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => rfl
      | succ k =>
        change hmg G q (p.1 * p.2.1 * p.2.2.1, p.2.2.2) k =
          hmg G q (p.1 * (p.2.1 * p.2.2.1), p.2.2.2) k
        rw [_root_.mul_assoc]
    | succ j =>
      induction k using Fin.cases with
      | zero => rfl
      | succ k =>
        change (Fin.cons p.1 (hmg G (q + 1) (p.1 * p.2.1, p.2.2)) : Fin (q + 3) → G)
          (j.succ.succ.succAbove k.succ) = hmg G q (p.1 * p.2.1, barTailFace G _ q j p.2.2) k
        rw [Fin.succ_succAbove_succ, Fin.cons_succ]
        exact congrFun (hmg_face_succ q j (p.1 * p.2.1, p.2.2)) k

/-- The degeneracy `0` of `G^{⊗ q} ⊗ *` inserts the unit in front. -/
theorem hmg_face_degeneracy_zero (q : ℕ) (p : G × barTail G PUnit.{u + 1} q) :
    hmg G (q + 1) (p.1, barTailDegeneracy G PUnit.{u + 1} q 0 p.2) =
      hmg G (q + 1) (p.1, (1, p.2)) := by
  cases q <;> rfl

/-- Repeating the entry `j` of a tuple is the `j`-th degeneracy of `G^{⊗ q} ⊗ *` in bar
coordinates. -/
theorem hmg_degeneracy : ∀ (q : ℕ) (j : Fin (q + 1)) (p : G × barTail G PUnit.{u + 1} q),
    hmg G q p ∘ (SimplexCategory.σ j).toOrderHom =
      hmg G (q + 1) (p.1, barTailDegeneracy G PUnit.{u + 1} q j p.2)
  | q, j, p => by
    induction j using Fin.cases with
    | zero =>
      rw [hmg_face_degeneracy_zero]
      funext k
      induction k using Fin.cases with
      | zero =>
        change hmg G q p ((0 : Fin (q + 1)).predAbove 0) = p.1
        rw [Fin.predAbove_right_zero]
        exact hmg_zero G q p
      | succ k =>
        change hmg G q p ((0 : Fin (q + 1)).predAbove k.succ) = hmg G q (p.1 * 1, p.2) k
        rw [Fin.predAbove_zero_succ, _root_.mul_one]
    | succ j =>
      funext k
      cases q with
      | zero => exact j.elim0
      | succ q =>
        induction k using Fin.cases with
        | zero => rfl
        | succ k =>
          change (Fin.cons p.1 (hmg G q (p.1 * p.2.1, p.2.2)) : Fin (q + 2) → G)
            (j.succ.predAbove k.succ) =
              hmg G (q + 1) (p.1 * p.2.1, barTailDegeneracy G _ q j p.2.2) k
          rw [Fin.succ_predAbove_succ, Fin.cons_succ]
          exact congrFun (hmg_degeneracy q j (p.1 * p.2.1, p.2.2)) k

open Simplicial

/-- The change of coordinates commutes with the faces. -/
theorem eg_δ_comp (q : ℕ) (i : Fin (q + 2)) :
    (egSimplicial G).δ i ≫ (egIso G q).hom =
      (egIso G (q + 1)).hom ≫ twoSidedBarFace G G PUnit.{u + 1} q i := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  ext p
  induction i using Fin.cases with
  | zero => exact hmg_face_zero G q p
  | succ j => exact hmg_face_succ G q j p

/-- The change of coordinates commutes with the degeneracies. -/
theorem eg_σ_comp (q : ℕ) (j : Fin (q + 1)) :
    (egSimplicial G).σ j ≫ (egIso G (q + 1)).hom =
      (egIso G q).hom ≫ twoSidedBarDegeneracy G G PUnit.{u + 1} q j := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  ext p
  exact hmg_degeneracy G q j p

/-- For a group `G` acting on itself from the right and on a point, `B(G, G, *)` is the
simplicial set `E G`: its `q`-simplices are the `(q + 1)`-tuples in `G`, a simplicial operator
acts by reindexing, and the tuple `(h₀, …, h_q)` is the simplex
`(h₀, h₀⁻¹ h₁, …, h_{q - 1}⁻¹ h_q, *)` of the bar construction. -/
theorem twoSidedBar_group_iso_eg :
    ∃ e : egSimplicial G ≅ twoSidedBar G G PUnit.{u + 1},
      ∀ (q : ℕ) (h : Fin (q + 1) → G), e.hom.app (op ⦋q⦌) h = bar G q h :=
  ⟨twoSidedBarIsoOfFaceDegeneracy (egIso G) (eg_δ_comp G) (eg_σ_comp G), fun _ _ => rfl⟩

/-- In homogeneous coordinates the face `d_i` of `B(G, G, *)` deletes the `i`-th entry of a
tuple. -/
theorem twoSidedBar_group_δ_hmg (q : ℕ) (i : Fin (q + 2))
    (p : G × barTail G PUnit.{u + 1} (q + 1)) :
    hmg G q ((twoSidedBar G G PUnit.{u + 1}).δ i p) = hmg G (q + 1) p ∘ i.succAbove := by
  rw [twoSidedBar_δ]
  induction i using Fin.cases with
  | zero => exact (hmg_face_zero G q p).symm
  | succ j => exact (hmg_face_succ G q j p).symm

/-- In homogeneous coordinates the degeneracy `s_j` of `B(G, G, *)` repeats the `j`-th entry of
a tuple. -/
theorem twoSidedBar_group_σ_hmg (q : ℕ) (j : Fin (q + 1)) (p : G × barTail G PUnit.{u + 1} q) :
    hmg G (q + 1) ((twoSidedBar G G PUnit.{u + 1}).σ j p) = hmg G q p ∘ j.predAbove := by
  rw [twoSidedBar_σ]
  exact (hmg_degeneracy G q j p).symm

end EG

end CategoryTheory.TwoSidedBarSanity
