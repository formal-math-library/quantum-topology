import Canon.Lemmas.ExtendedBloch.CrossRatioCocycle
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Decorated simplices

A vector of `ℂ²` up to sign lies over a point of the projective line, and the square of the
determinant of two of them is defined. A decorated simplex is a tuple of such vectors with a
symmetric choice of numbers `l i j` such that `exp (2 * l i j)` is the squared determinant of the
`i`-th and `j`-th vector. The group `SL(2, ℂ)` acts on decorated simplices, `-1` trivially.

## Main definitions

* `DecoratedSimplex.SignedVec`, `DecoratedSimplex.areaSq`
* `DecoratedSimplex.Simplex`, `DecoratedSimplex.Simplex.face`, `DecoratedSimplex.boundary`
* `DecoratedSimplex.Simplex.ofVertices`: the principal decoration.
-/

noncomputable section

open Complex CrossRatioCocycle Finset
open scoped MatrixGroups

namespace DecoratedSimplex

/-- Two nonzero vectors are the same up to sign. -/
@[reducible] def signSetoid : Setoid {v : ℂ × ℂ // v ≠ 0} where
  r u v := u.1 = v.1 ∨ u.1 = -v.1
  iseqv := by
    refine ⟨fun u => Or.inl rfl, fun h => ?_, fun h h' => ?_⟩
    · rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (eq_neg_iff_add_eq_zero.2 (by rw [h, add_neg_cancel]))
    · rcases h with h | h <;> rcases h' with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h')
      · exact Or.inr (by rw [h, h'])
      · exact Or.inl (by rw [h, h', neg_neg])

/-- A nonzero vector of `ℂ²` up to sign. -/
def SignedVec : Type :=
  Quotient signSetoid

namespace SignedVec

/-- The class of a nonzero vector. -/
def mk (v : ℂ × ℂ) (hv : v ≠ 0) : SignedVec :=
  Quotient.mk signSetoid ⟨v, hv⟩

/-- A representative of a vector up to sign. -/
def rep (u : SignedVec) : ℂ × ℂ :=
  (Quotient.out (s := signSetoid) u).1

/-- A representative is not zero. -/
theorem rep_ne_zero (u : SignedVec) : u.rep ≠ 0 :=
  (Quotient.out (s := signSetoid) u).2

/-- The class of the representative. -/
theorem mk_rep (u : SignedVec) : mk u.rep u.rep_ne_zero = u :=
  Quotient.out_eq (s := signSetoid) u

/-- Vectors equal up to sign have the same class. -/
theorem mk_eq_mk {v v' : ℂ × ℂ} (hv : v ≠ 0) (hv' : v' ≠ 0) :
    mk v hv = mk v' hv' ↔ v = v' ∨ v = -v' :=
  Quotient.eq (r := signSetoid)

/-- The representative of the class of a vector is the vector up to sign. -/
theorem rep_mk (v : ℂ × ℂ) (hv : v ≠ 0) :
    ∃ r : ℂ, (r = 1 ∨ r = -1) ∧ (mk v hv).rep = r • v := by
  rcases (mk_eq_mk (mk v hv).rep_ne_zero hv).1 (mk_rep (mk v hv)) with h | h
  · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul]⟩

end SignedVec

/-- The determinant of two multiples. -/
theorem area_smul_smul (r s : ℂ) (x y : ℂ × ℂ) : area (r • x) (s • y) = r * s * area x y := by
  simp only [area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- The squared determinant of two vectors up to sign. -/
def areaSq (u v : SignedVec) : ℂ :=
  area u.rep v.rep ^ 2

/-- The squared determinant computed on any representatives. -/
theorem areaSq_mk {u v : ℂ × ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    areaSq (.mk u hu) (.mk v hv) = area u v ^ 2 := by
  obtain ⟨r, hr, hru⟩ := SignedVec.rep_mk u hu
  obtain ⟨s, hs, hsv⟩ := SignedVec.rep_mk v hv
  rw [areaSq, hru, hsv, area_smul_smul, mul_pow, mul_pow]
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num

/-- The squared determinant is symmetric. -/
theorem areaSq_comm (u v : SignedVec) : areaSq u v = areaSq v u := by
  rw [areaSq, areaSq, area_swap, neg_sq]

/-- The action of a matrix on a vector of the plane. -/
def act (g : SL(2, ℂ)) (v : ℂ × ℂ) : ℂ × ℂ :=
  (g 0 0 * v.1 + g 0 1 * v.2, g 1 0 * v.1 + g 1 1 * v.2)

/-- The identity matrix fixes every vector. -/
theorem act_one (v : ℂ × ℂ) : act 1 v = v := by
  simp [act]

/-- The action of a product. -/
theorem act_mul (g h : SL(2, ℂ)) (v : ℂ × ℂ) : act (g * h) v = act g (act h v) := by
  simp only [act, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> ring

/-- The action is linear. -/
theorem act_smul (g : SL(2, ℂ)) (r : ℂ) (v : ℂ × ℂ) : act g (r • v) = r • act g v := by
  simp only [act, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
  ext <;> ring

/-- The action commutes with negation. -/
theorem act_neg (g : SL(2, ℂ)) (v : ℂ × ℂ) : act g (-v) = -act g v := by
  rw [← neg_one_smul ℂ v, act_smul, neg_one_smul]

/-- Minus the identity negates every vector. -/
theorem act_neg_one (v : ℂ × ℂ) : act (-1) v = -v := by
  ext <;> simp [act]

/-- The action preserves determinants. -/
theorem area_act (g : SL(2, ℂ)) (u v : ℂ × ℂ) : area (act g u) (act g v) = area u v := by
  have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  simp only [area, act]
  linear_combination (u.1 * v.2 - u.2 * v.1) * hg

/-- The action sends nonzero vectors to nonzero vectors. -/
theorem act_ne_zero (g : SL(2, ℂ)) {v : ℂ × ℂ} (hv : v ≠ 0) : act g v ≠ 0 := fun h => hv <| by
  rw [← act_one v, ← inv_mul_cancel g, act_mul, h]
  simp [act]

/-- The action on vectors up to sign. -/
instance : SMul SL(2, ℂ) SignedVec where
  smul g := Quotient.map (fun v => ⟨act g v.1, act_ne_zero g v.2⟩) fun u v h =>
    h.imp (congrArg (act g)) fun h => by rw [← act_neg, ← h]

/-- The action on the class of a vector. -/
theorem smul_mk (g : SL(2, ℂ)) (v : ℂ × ℂ) (hv : v ≠ 0) :
    g • SignedVec.mk v hv = .mk (act g v) (act_ne_zero g hv) :=
  rfl

/-- The special linear group acts on vectors up to sign. -/
instance : MulAction SL(2, ℂ) SignedVec where
  one_smul u := by
    rw [← u.mk_rep, smul_mk]
    simp only [act_one]
  mul_smul g h u := by
    rw [← u.mk_rep, smul_mk, smul_mk, smul_mk]
    simp only [act_mul]

/-- Minus the identity fixes vectors up to sign. -/
theorem neg_one_smul_signedVec (u : SignedVec) : (-1 : SL(2, ℂ)) • u = u := by
  rw [← u.mk_rep, smul_mk, SignedVec.mk_eq_mk]
  exact Or.inr (act_neg_one _)

/-- The action preserves squared determinants. -/
theorem areaSq_smul (g : SL(2, ℂ)) (u v : SignedVec) : areaSq (g • u) (g • v) = areaSq u v := by
  rw [← u.mk_rep, ← v.mk_rep, smul_mk, smul_mk, areaSq_mk, areaSq_mk, area_act]

/-- A decorated simplex with `k` vertices. -/
structure Simplex (k : ℕ) where
  /-- The vertices. -/
  vertex : Fin k → SignedVec
  /-- The numbers attached to the pairs of vertices. -/
  len : Fin k → Fin k → ℂ
  /-- They are symmetric. -/
  len_comm : ∀ i j, len i j = len j i
  /-- They vanish on the diagonal. -/
  len_self : ∀ i, len i i = 0
  /-- Twice such a number is a logarithm of the squared determinant. -/
  exp_len : ∀ i j, i ≠ j → exp (2 * len i j) = areaSq (vertex i) (vertex j)

namespace Simplex

variable {k m n : ℕ}

/-- Decorated simplices with the same vertices and numbers are equal. -/
@[ext]
theorem ext {σ τ : Simplex k} (hv : σ.vertex = τ.vertex)
    (hl : ∀ i j, i ≠ j → σ.len i j = τ.len i j) : σ = τ := by
  have hlen : σ.len = τ.len := by
    funext i j
    rcases eq_or_ne i j with rfl | h
    · rw [σ.len_self, τ.len_self]
    · exact hl i j h
  cases σ
  cases τ
  cases hv
  cases hlen
  rfl

/-- The determinant of two different vertices is not zero. -/
theorem area_ne_zero (σ : Simplex k) {i j : Fin k} (h : i ≠ j) :
    area (σ.vertex i).rep (σ.vertex j).rep ≠ 0 := fun h0 =>
  exp_ne_zero (2 * σ.len i j) (by rw [σ.exp_len i j h, areaSq, h0, zero_pow two_ne_zero])

/-- The decorated simplex spanned by some of the vertices. -/
def comap (σ : Simplex k) (f : Fin m ↪ Fin k) : Simplex m where
  vertex i := σ.vertex (f i)
  len i j := σ.len (f i) (f j)
  len_comm _ _ := σ.len_comm _ _
  len_self _ := σ.len_self _
  exp_len _ _ h := σ.exp_len _ _ fun h' => h (f.injective h')

/-- The face omitting the `i`-th vertex. -/
def face (σ : Simplex (k + 1)) (i : Fin (k + 1)) : Simplex k :=
  σ.comap i.succAboveEmb

/-- The vertices of a face. -/
@[simp]
theorem face_vertex (σ : Simplex (k + 1)) (i : Fin (k + 1)) (j : Fin k) :
    (σ.face i).vertex j = σ.vertex (i.succAbove j) :=
  rfl

/-- The numbers of a face. -/
@[simp]
theorem face_len (σ : Simplex (k + 1)) (i : Fin (k + 1)) (j j' : Fin k) :
    (σ.face i).len j j' = σ.len (i.succAbove j) (i.succAbove j') :=
  rfl

/-- The action on decorated simplices moves the vertices and keeps the numbers. -/
instance : SMul SL(2, ℂ) (Simplex k) where
  smul g σ :=
    { vertex := fun i => g • σ.vertex i
      len := σ.len
      len_comm := σ.len_comm
      len_self := σ.len_self
      exp_len := fun i j h => by rw [σ.exp_len i j h, areaSq_smul] }

/-- The vertices of a translate. -/
@[simp]
theorem smul_vertex (g : SL(2, ℂ)) (σ : Simplex k) (i : Fin k) :
    (g • σ).vertex i = g • σ.vertex i :=
  rfl

/-- The numbers of a translate. -/
@[simp]
theorem smul_len (g : SL(2, ℂ)) (σ : Simplex k) (i j : Fin k) : (g • σ).len i j = σ.len i j :=
  rfl

/-- The special linear group acts on decorated simplices. -/
instance : MulAction SL(2, ℂ) (Simplex k) where
  one_smul σ := by ext <;> simp
  mul_smul g h σ := by ext <;> simp [mul_smul]

/-- Minus the identity fixes decorated simplices. -/
theorem neg_one_smul_simplex (σ : Simplex k) : (-1 : SL(2, ℂ)) • σ = σ := by
  ext <;> simp [neg_one_smul_signedVec]

/-- Faces commute with the action. -/
theorem smul_face (g : SL(2, ℂ)) (σ : Simplex (k + 1)) (i : Fin (k + 1)) :
    (g • σ).face i = g • σ.face i :=
  rfl

/-- The principal decoration of vertices whose squared determinants are not zero. -/
def ofVertices (v : Fin k → SignedVec) (h : ∀ i j, i ≠ j → areaSq (v i) (v j) ≠ 0) :
    Simplex k where
  vertex := v
  len i j := if i = j then 0 else log (areaSq (v i) (v j)) / 2
  len_comm i j := by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · simp only [if_neg hij, if_neg hij.symm, areaSq_comm (v i)]
  len_self i := if_pos rfl
  exp_len i j hij := by
    rw [if_neg hij, mul_div_cancel₀ _ two_ne_zero, exp_log (h i j hij)]

end Simplex

/-- Chains of decorated simplices with `k` vertices. -/
abbrev Chain (k : ℕ) : Type :=
  Simplex k →₀ ℤ

/-- The alternating sum of the faces. -/
def boundary (k : ℕ) : Chain (k + 1) →+ Chain k :=
  Finsupp.liftAddHom fun σ => zmultiplesHom _
    (∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.face i) 1)

/-- The boundary of a simplex. -/
theorem boundary_single {k : ℕ} (σ : Simplex (k + 1)) (a : ℤ) :
    boundary k (Finsupp.single σ a) =
      a • ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.face i) 1 := by
  rw [boundary, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]

/-- The action on chains commutes with the boundary. -/
theorem boundary_mapDomain_smul {k : ℕ} (g : SL(2, ℂ)) (c : Chain (k + 1)) :
    boundary k (c.mapDomain (g • ·)) = (boundary k c).mapDomain (g • ·) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapDomain_add, map_add, ha, hb]
  | single σ a =>
    rw [Finsupp.mapDomain_single, boundary_single, boundary_single,
      ← Finsupp.mapDomain.addMonoidHom_apply, map_zsmul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
      Simplex.smul_face]

end DecoratedSimplex

end
