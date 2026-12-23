import Canon.AlgebraicTopology.LoopSpace.MonadicBar

universe u

open CategoryTheory Opposite

namespace HT.Witnesses.AlgebraicTopology.LoopSpace.MonadicBar

variable (G : Type u) [Group G]

/-- The writer monad `G × –` on `Type u`: unit `y ↦ (1, y)`, multiplication
`(g, (h, y)) ↦ (g h, y)`. -/
def writer : Monad (Type u) where
  obj Y := G × Y
  map f := ↾fun p => (p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl
  η := { app _ := ↾fun y => (1, y), naturality _ _ _ := rfl }
  μ := { app _ := ↾fun p => (p.1 * p.2.1, p.2.2), naturality _ _ _ := rfl }
  assoc _ := by ext p; exacts [(_root_.mul_assoc _ _ _).symm, rfl]
  left_unit _ := by ext p; exacts [_root_.one_mul _, rfl]
  right_unit _ := by ext p; exacts [_root_.mul_one _, rfl]

variable (X : Type u) [MulAction G X]

/-- The `G × –`-algebra `(X, ξ)`, `ξ (g, x) = g • x`, of a left `G`-set `X`. -/
def actionAlgebra : (writer G).Algebra where
  A := X
  a := ↾fun p => p.1 • (id p.2 : X)
  unit := by ext x; exact one_smul G (id x : X)
  assoc := by ext p; exact mul_smul p.1 p.2.1 (id p.2.2 : X)

/-- The free `T`-functor `(T, μ)` of the monad `T = G × –`. -/
def free : Monad.RightModule (writer G) (Type u) where
  F := (writer G : Type u ⥤ Type u)
  act := (writer G).μ
  unit Y := (writer G).right_unit Y
  assoc Y := (writer G).assoc Y

/-- The level `T Tᵠ X = G × Tᵠ X` of `B_*(T, T, X)`. -/
abbrev level (q : ℕ) : Type u := G × (writer G).barIter (actionAlgebra G X) q

/-- Homogeneous coordinates: `[q] ↦ G^{q+1} × X`, `f ↦ ((h, y) ↦ (h ∘ f, y))`. -/
def homSimplicial : SimplicialObject (Type u) where
  obj n := (Fin (n.unop.len + 1) → G) × X
  map f := ↾fun p => (p.1 ∘ f.unop.toOrderHom, p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Bar to homogeneous coordinates:
`(g₀, g₁, …, g_q, x) ↦ ((g₀, g₀ g₁, …, g₀ ⋯ g_q), g₀ ⋯ g_q • x)`. -/
def hmg : (q : ℕ) → level G X q → ((Fin (q + 1) → G) × X)
  | 0, p => ((fun _ => p.1), p.1 • (id p.2 : X))
  | q + 1, p => (Fin.cons p.1 (hmg q (p.1 * p.2.1, p.2.2)).1, (hmg q (p.1 * p.2.1, p.2.2)).2)

/-- Homogeneous to bar coordinates:
`((h₀, …, h_q), y) ↦ (h₀, h₀⁻¹ h₁, …, h_{q-1}⁻¹ h_q, h_q⁻¹ • y)`. -/
def bar : (q : ℕ) → (Fin (q + 1) → G) × X → (level G X q)
  | 0, h => (h.1 0, (h.1 0)⁻¹ • h.2)
  | q + 1, h => (h.1 0, ((h.1 0)⁻¹ * h.1 1, (bar q (Fin.tail h.1, h.2)).2))

theorem hmg_zero (q : ℕ) (p : level G X q) : (hmg G X q p).1 0 = p.1 := by
  cases q <;> rfl

theorem bar_fst (q : ℕ) (h : (Fin (q + 1) → G) × X) : (bar G X q h).1 = h.1 0 := by
  cases q <;> rfl

theorem hmg_bar : ∀ (q : ℕ) (h : (Fin (q + 1) → G) × X), (hmg G X q (bar G X q h) = h)
  | 0, h => by
    refine Prod.ext (funext fun i => ?_) (smul_inv_smul (h.1 0) h.2)
    fin_cases i
    rfl
  | q + 1, h => by
    change (Fin.cons (h.1 0)
        (hmg G X q (h.1 0 * ((h.1 0)⁻¹ * h.1 1), (bar G X q (Fin.tail h.1, h.2)).2)).1,
      (hmg G X q (h.1 0 * ((h.1 0)⁻¹ * h.1 1), (bar G X q (Fin.tail h.1, h.2)).2)).2) = h
    rw [mul_inv_cancel_left]
    have : (h.1 1, (bar G X q (Fin.tail h.1, h.2)).2) = bar G X q (Fin.tail h.1, h.2) :=
      Prod.ext (bar_fst G X q (Fin.tail h.1, h.2)).symm rfl
    rw [this, hmg_bar q]
    exact Prod.ext (Fin.cons_self_tail h.1) rfl

theorem bar_hmg : ∀ (q : ℕ) (p : level G X q), (bar G X q (hmg G X q p) = p)
  | 0, p => Prod.ext rfl (inv_smul_smul p.1 (id p.2 : X))
  | q + 1, p => by
    change (p.1, (p.1⁻¹ * (hmg G X q (p.1 * p.2.1, p.2.2)).1 0,
      (bar G X q (hmg G X q (p.1 * p.2.1, p.2.2))).2)) = p
    rw [hmg_zero, bar_hmg q, inv_mul_cancel_left]
    rfl

open Simplicial in
/-- `B_q ≅ T Tᵠ X` in homogeneous coordinates. -/
def homIso (q : ℕ) :
    (homSimplicial G X) _⦋q⦌ ≅ (free G).F.obj ((writer G).barIter (actionAlgebra G X) q) :=
  Equiv.toIso ⟨bar G X q, hmg G X q, fun h => hmg_bar G X q h, fun p => bar_hmg G X q p⟩

theorem hmg_face_zero (q : ℕ) (p : level G X (q + 1)) :
    ((hmg G X (q + 1) p).1 ∘ (SimplexCategory.δ (0 : Fin (q + 2))).toOrderHom,
      (hmg G X (q + 1) p).2) = hmg G X q (p.1 * p.2.1, p.2.2) :=
  rfl

theorem hmg_face_succ : ∀ (q : ℕ) (j : Fin (q + 1)) (p : level G X (q + 1)),
    (((hmg G X (q + 1) p).1 ∘ (SimplexCategory.δ j.succ).toOrderHom, (hmg G X (q + 1) p).2) =
      hmg G X q (p.1, (writer G).barTailFace (actionAlgebra G X) q j p.2))
  | 0, j, p => by
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    refine Prod.ext (funext fun k => ?_) (mul_smul p.1 p.2.1 (id p.2.2 : X))
    fin_cases k
    rfl
  | q + 1, j, p => by
    induction j using Fin.cases with
    | zero =>
      have e : p.1 * p.2.1 * p.2.2.1 = p.1 * (p.2.1 * p.2.2.1) := _root_.mul_assoc _ _ _
      refine Prod.ext (funext fun k => ?_) ?_
      · induction k using Fin.cases with
        | zero => rfl
        | succ k =>
          change (hmg G X q (p.1 * p.2.1 * p.2.2.1, p.2.2.2)).1 k =
            (hmg G X q (p.1 * (p.2.1 * p.2.2.1), p.2.2.2)).1 k
          rw [e]
      · change (hmg G X q (p.1 * p.2.1 * p.2.2.1, p.2.2.2)).2 =
          (hmg G X q (p.1 * (p.2.1 * p.2.2.1), p.2.2.2)).2
        rw [e]
    | succ j =>
      have ih := hmg_face_succ q j (p.1 * p.2.1, p.2.2)
      have ih2 := congrArg Prod.snd ih
      refine Prod.ext (funext fun k => ?_) ih2
      induction k using Fin.cases with
      | zero => rfl
      | succ k =>
        change (Fin.cons p.1 (hmg G X (q + 1) (p.1 * p.2.1, p.2.2)).1 : Fin (q + 3) → G)
          (j.succ.succ.succAbove k.succ) = (hmg G X q
            (p.1 * p.2.1, (writer G).barTailFace (actionAlgebra G X) q j p.2.2)).1 k
        rw [Fin.succ_succAbove_succ, Fin.cons_succ]
        exact congrFun (congrArg Prod.fst ih) k

theorem hmg_degeneracy : ∀ (q : ℕ) (j : Fin (q + 1)) (p : level G X q),
    (((hmg G X q p).1 ∘ (SimplexCategory.σ j).toOrderHom, (hmg G X q p).2) =
      hmg G X (q + 1) (p.1, (writer G).barTailDegeneracy (actionAlgebra G X) q j p.2))
  | q, j, p => by
    induction j using Fin.cases with
    | zero =>
      have e : hmg G X (q + 1) (p.1, (writer G).barTailDegeneracy (actionAlgebra G X) q 0 p.2) =
          (Fin.cons p.1 (hmg G X q (p.1 * 1, p.2)).1, (hmg G X q (p.1 * 1, p.2)).2) := by
        cases q <;> rfl
      rw [e, _root_.mul_one]
      refine Prod.ext (funext fun k => ?_) rfl
      induction k using Fin.cases with
      | zero =>
        change (hmg G X q p).1 ((0 : Fin (q + 1)).predAbove 0) = p.1
        rw [Fin.predAbove_right_zero]
        exact hmg_zero G X q p
      | succ k =>
        change (hmg G X q p).1 ((0 : Fin (q + 1)).predAbove k.succ) = (hmg G X q (p.1, p.2)).1 k
        rw [Fin.predAbove_zero_succ]
    | succ j =>
      cases q with
      | zero => exact j.elim0
      | succ q =>
        have ih := hmg_degeneracy q j (p.1 * p.2.1, p.2.2)
        have ih2 := congrArg Prod.snd ih
        refine Prod.ext (funext fun k => ?_) ih2
        induction k using Fin.cases with
        | zero => rfl
        | succ k =>
          change (Fin.cons p.1 (hmg G X q (p.1 * p.2.1, p.2.2)).1 : Fin (q + 2) → G)
            (j.succ.predAbove k.succ) = (hmg G X (q + 1)
              (p.1 * p.2.1, (writer G).barTailDegeneracy (actionAlgebra G X) q j p.2.2)).1 k
          rw [Fin.succ_predAbove_succ, Fin.cons_succ]
          exact congrFun (congrArg Prod.fst ih) k

/-- May's two-sided bar construction `B_*(T, T, X)` for the monad `T = G × –` of a group `G`,
the free `T`-functor `(T, μ)` and the `T`-algebra of a left `G`-set `X`, in homogeneous
coordinates `[q] ↦ G^{q+1} × X`. -/
def writerBar : (writer G).TwoSidedBar (actionAlgebra G X) (free G) where
  toSimplicialObject := homSimplicial G X
  iso := homIso G X
  δ_eq q i := by
    rw [← Iso.inv_comp_eq]
    refine ConcreteCategory.ext_apply fun p => ?_
    induction i using Fin.cases with
    | zero => exact hmg_face_zero G X q p
    | succ j => exact hmg_face_succ G X q j p
  σ_eq q j := by
    rw [← Iso.inv_comp_eq]
    refine ConcreteCategory.ext_apply fun p => ?_
    exact hmg_degeneracy G X q j p

/-- The model: May's two-sided bar construction `B_*(C, C, X)` (Construction 9.6) for the monad
`C = ℤ × –` on `Type` (`ℤ` multiplicative), the free `C`-functor `(C, μ)` and the `C`-algebra
`ℤ` (`ℤ` acting on itself by left translation); `B_q = C C^q ℤ = ℤ^{q+2}`, in homogeneous
coordinates `ℤ^{q+1} × ℤ` with faces deleting and degeneracies repeating a coordinate.
See more: May, The geometry of iterated loop spaces, §9, Construction 9.6.
Catalogue: ht-con-bar-construction-6. -/
def barInt :
    (writer (Multiplicative ℤ)).TwoSidedBar (actionAlgebra _ (Multiplicative ℤ))
      (free (Multiplicative ℤ)) :=
  writerBar _ _

/-- The two faces `d₀, d₁ : B₁ ⟶ B₀` of the model differ. -/
theorem barInt_δ_ne : barInt.toSimplicialObject.δ (0 : Fin 2) ≠ barInt.toSimplicialObject.δ 1 := by
  intro h
  have := congrArg (fun f => (f ((fun i : Fin 2 => if i = 0 then 1 else Multiplicative.ofAdd 1),
    (1 : Multiplicative ℤ))).1 0) h
  change Multiplicative.ofAdd (1 : ℤ) = 1 at this
  exact absurd this (by decide)

end HT.Witnesses.AlgebraicTopology.LoopSpace.MonadicBar

