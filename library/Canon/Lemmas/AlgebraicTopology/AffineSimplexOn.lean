/-
Affine simplices around a point, read through a map: their classes in the local homology.
-/
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Orientation

/-!
# Affine simplices around a point

An affine `n`-simplex of a real vector space of dimension `n` which contains a point `p` in its
open interior represents a generator of the local homology at `p`, and the generator depends
only on the orientation of the frame of edge vectors.  This file proves it for simplices read
through a map `g` which is continuous near `p` and sends no other point to `g p`.

The proof moves simplices along straight homotopies whose boundaries miss `p`.  A simplex with
linearly independent edge vectors and `p` in its open interior is first shrunk towards `p` into
a ball on which `g` extends to the whole space through the radial retraction; there `p` is moved
to the barycentre.  For simplices with the barycentre `p` the class depends on the frame of edge
vectors only, and it does not change when the frame is sheared (a multiple of one vector is
added to another) or stretched by positive factors.  Exchanging the first two vertices reverses
the class, because the sum of the two simplices is the boundary of a degenerate simplex up to
simplices in proper faces; this reverses the first vector of the frame up to a shear, and two
quarter turns, each made of three shears, carry the reversal to any other vector.  Finally the
matrix of a change of basis is a product of transvections and a diagonal matrix, so the class
is multiplied by the sign of its determinant.

## Main definitions

* `AlgebraicTopology.affineSimplexOn hg a ha`: the singular simplex `t ↦ g (∑ k, t k • a k)`,
  for a map `g` which is continuous on a set that contains the affine simplex.
* `AlgebraicTopology.simplexAround p F t`: the vertices of the simplex with the edge vectors `F`
  in which `p` has the barycentric coordinates `t`.
* `AlgebraicTopology.aroundChain g p F`: the chain of the simplex with the edge vectors `F` and
  the barycentre `p`, read through `g`.
* `AlgebraicTopology.frameMul F A`: the family of vectors with the coordinate matrix `A` in the
  family `F`.
* `AlgebraicTopology.ballRetract p r`: the radial retraction onto a closed ball.

## Main results

* `AlgebraicTopology.homologousRel_aroundChain_basis`: the simplices with the barycentre `p`
  on two bases are homologous, or opposite, according to the sign of the determinant.
* `AlgebraicTopology.homologousRel_affineSimplexOn`: two affine simplices around `p`, read
  through a map which is continuous near `p`, are homologous relative to the complement of the
  point under `p` when their frames have the same orientation, and add up to zero otherwise.
-/

open CategoryTheory Simplicial Opposite Module
open scoped Topology

universe u

noncomputable section

namespace AlgebraicTopology

section AffineOn

variable {X : Type u} [TopologicalSpace X] {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- The singular simplex `t ↦ g (∑ k, t k • a k)`: the affine simplex with the vertices `a`, read
through a map `g` which is continuous on a set `D` that contains the affine simplex. -/
def affineSimplexOn {D : Set E} {g : E → X} (hg : ContinuousOn g D) {n : ℕ} (a : Fin (n + 1) → E)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ :=
  SingularSimplex.ofMap ⟨fun t => g (SingularSimplex.affine a t),
    hg.comp_continuous (SingularSimplex.affine a).continuous ha⟩

end AffineOn

section Frames

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Adding multiples of one vector of a linearly independent family to the other vectors of the
family keeps the family linearly independent. -/
theorem linearIndependent_add_smul_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → E}
    (hF : LinearIndependent ℝ F) (j : ι) {c : ι → ℝ} (hc : c j = 0) :
    LinearIndependent ℝ fun i => F i + c i • F j := by
  rw [Fintype.linearIndependent_iff] at hF ⊢
  intro l hl k
  have key : ∑ i, (l i + if i = j then ∑ m, l m * c m else 0) • F i = 0 := by
    rw [← hl]
    simp only [add_smul, smul_add, Finset.sum_add_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_smul, mul_smul]
  have h1 := hF _ key
  have hj : ∀ i, i ≠ j → l i = 0 := fun i hi => by simpa [hi] using h1 i
  have hsum : ∑ m, l m * c m = 0 := Finset.sum_eq_zero fun m _ => by
    by_cases hm : m = j
    · rw [hm, hc, mul_zero]
    · rw [hj m hm, zero_mul]
  by_cases hk : k = j
  · have h2 := h1 j
    rw [if_pos rfl, hsum, add_zero] at h2
    rw [hk]
    exact h2
  · exact hj k hk

/-- The vertices of the affine simplex with the edge vectors `F` from its first vertex in which
the point `p` has the barycentric coordinates `t`. -/
def simplexAround (p : E) {n : ℕ} (F : Fin n → E) (t : Fin (n + 1) → ℝ) : Fin (n + 1) → E :=
  Fin.cons (p - ∑ i, t i.succ • F i) fun i => p - ∑ i, t i.succ • F i + F i

/-- The edge vectors of `simplexAround p F t` from its first vertex are the vectors `F`. -/
theorem simplexAround_succ_sub (p : E) {n : ℕ} (F : Fin n → E) (t : Fin (n + 1) → ℝ)
    (i : Fin n) : simplexAround p F t i.succ - simplexAround p F t 0 = F i := by
  simp [simplexAround]

/-- A simplex in which `p` has the barycentric coordinates `t` is the simplex around `p` with
its own edge vectors and the coordinates `t`. -/
theorem eq_simplexAround {p : E} {n : ℕ} {a : Fin (n + 1) → E} {t : Fin (n + 1) → ℝ}
    (hsum : ∑ k, t k = 1) (hp : ∑ k, t k • a k = p) :
    a = simplexAround p (fun i => a i.succ - a 0) t := by
  have h0 : a 0 = p - ∑ i : Fin n, t i.succ • (a i.succ - a 0) := by
    rw [← hp, Fin.sum_univ_succ]
    have h1 : t 0 = 1 - ∑ i : Fin n, t i.succ := by
      rw [Fin.sum_univ_succ] at hsum
      linarith
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1]
    module
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simpa [simplexAround] using h0
  · simp only [simplexAround, Fin.cons_succ]
    rw [← h0]
    abel

/-- Nonzero multiples of the vectors of a linearly independent family are linearly
independent. -/
theorem linearIndependent_smul_of_ne_zero {n : ℕ} {F : Fin n → E} (hF : LinearIndependent ℝ F)
    {w : Fin n → ℝ} (hw : ∀ i, w i ≠ 0) : LinearIndependent ℝ fun i => w i • F i := by
  have e : (fun i => w i • F i) = (fun i => Units.mk0 (w i) (hw i)) • F := by
    funext i
    rw [Pi.smul_apply', Units.smul_mk0]
  rw [e]
  exact hF.units_smul _

/-- The family with some of the vectors of a linearly independent family reversed is linearly
independent. -/
theorem linearIndependent_ite_neg {n : ℕ} {F : Fin n → E} (hF : LinearIndependent ℝ F)
    (S : Finset (Fin n)) : LinearIndependent ℝ fun k => if k ∈ S then -F k else F k := by
  have e : (fun k => if k ∈ S then -F k else F k) =
      fun k => (if k ∈ S then (-1 : ℝ) else 1) • F k := by
    funext k
    by_cases hk : k ∈ S <;> simp [hk]
  rw [e]
  exact linearIndependent_smul_of_ne_zero hF fun k => by by_cases hk : k ∈ S <;> simp [hk]

/-- The family with one vector of a linearly independent family reversed is linearly
independent. -/
theorem linearIndependent_update_neg {n : ℕ} {F : Fin n → E} (hF : LinearIndependent ℝ F)
    (k : Fin n) : LinearIndependent ℝ (Function.update F k (-F k)) := by
  have e : Function.update F k (-F k) =
      fun j => if j ∈ ({k} : Finset (Fin n)) then -F j else F j := by
    funext j
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  rw [e]
  exact linearIndependent_ite_neg hF _

/-- The point `p` has the barycentric coordinates `t` in the simplex around `p` with the
coordinates `t`. -/
theorem sum_smul_simplexAround (p : E) {n : ℕ} (F : Fin n → E) {t : Fin (n + 1) → ℝ}
    (hsum : ∑ k, t k = 1) : ∑ k, t k • simplexAround p F t k = p := by
  have h1 : t 0 = 1 - ∑ i : Fin n, t i.succ := by
    rw [Fin.sum_univ_succ] at hsum
    linarith
  rw [Fin.sum_univ_succ]
  simp only [simplexAround, Fin.cons_zero, Fin.cons_succ, smul_add, Finset.sum_add_distrib,
    ← Finset.sum_smul, h1]
  module

/-- The family of vectors with the coordinate matrix `A` in the family `F`: its `j`-th vector is
`∑ i, A i j • F i`. -/
def frameMul {n : ℕ} (F : Fin n → E) (A : Matrix (Fin n) (Fin n) ℝ) : Fin n → E :=
  fun j => ∑ i, A i j • F i

/-- The unit matrix does not change a family. -/
theorem frameMul_one {n : ℕ} (F : Fin n → E) : frameMul F 1 = F := by
  funext j
  simp [frameMul, Matrix.one_apply, ite_smul]

/-- The family with the coordinate matrix `A * B` is the family with the matrix `B` in the
family with the matrix `A`. -/
theorem frameMul_mul {n : ℕ} (F : Fin n → E) (A B : Matrix (Fin n) (Fin n) ℝ) :
    frameMul F (A * B) = frameMul (frameMul F A) B := by
  funext k
  simp only [frameMul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- A transvection shears a family: it adds a multiple of one vector to another. -/
theorem frameMul_transvection {n : ℕ} (F : Fin n → E) (i j : Fin n) (c : ℝ) :
    frameMul F (Matrix.transvection i j c) =
      fun k => F k + (Pi.single j c : Fin n → ℝ) k • F i := by
  funext k
  simp only [frameMul, Matrix.transvection, Matrix.add_apply, add_smul, Finset.sum_add_distrib,
    Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Matrix.single_apply, Pi.single_apply]
  congr 1
  by_cases hk : k = j
  · subst hk
    simp
  · have hk' : ¬j = k := fun h => hk h.symm
    simp [hk, hk']

/-- A diagonal matrix multiplies the vectors of a family by its entries. -/
theorem frameMul_diagonal {n : ℕ} (F : Fin n → E) (d : Fin n → ℝ) :
    frameMul F (Matrix.diagonal d) = fun k => d k • F k := by
  funext k
  simp [frameMul, Matrix.diagonal_apply, ite_smul]

/-- A basis with the coordinate matrix of a family in it is the family. -/
theorem frameMul_toMatrix {n : ℕ} (b : Basis (Fin n) ℝ E) (v : Fin n → E) :
    frameMul b (b.toMatrix v) = v := by
  funext j
  simp only [frameMul, Basis.toMatrix_apply]
  exact b.sum_repr (v j)

/-- The sign of a product of nonzero real numbers is `(-1) ^ m`, where `m` is the number of
the negative factors. -/
theorem prod_eq_neg_one_pow_mul_prod_abs {n : ℕ} (d : Fin n → ℝ) :
    ∏ k, d k = (-1) ^ (Finset.univ.filter fun k => d k < 0).card * ∏ k, |d k| := by
  have e : ∀ k, d k = (if d k < 0 then (-1 : ℝ) else 1) * |d k| := fun k => by
    by_cases hk : d k < 0
    · simp [hk, abs_of_neg hk]
    · simp [hk, abs_of_nonneg (not_lt.1 hk)]
  have h1 : ∏ k, d k = ∏ k, (if d k < 0 then (-1 : ℝ) else 1) * |d k| :=
    Finset.prod_congr rfl fun k _ => e k
  rw [h1, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one]

end Frames

section AroundChains

variable {X : Type u} [TopologicalSpace X] {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (g : C(E, X)) {x : X} {p : E}

/-- The points of the simplex around `p` with the edge vectors `F` and the coordinates `t`. -/
theorem affine_simplexAround (p : E) {n : ℕ} (F : Fin n → E) (t : Fin (n + 1) → ℝ)
    (τ : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.affine (simplexAround p F t) τ = p + ∑ i, (τ i.succ - t i.succ) • F i := by
  have h1 : τ 0 = 1 - ∑ i : Fin n, τ i.succ := by
    have h := stdSimplex.sum_eq_one τ
    rw [Fin.sum_univ_succ] at h
    linarith
  rw [SingularSimplex.affine_apply, Fin.sum_univ_succ]
  simp only [simplexAround, Fin.cons_zero, Fin.cons_succ, smul_add, Finset.sum_add_distrib,
    ← Finset.sum_smul, sub_smul, Finset.sum_sub_distrib, h1]
  module

/-- **The boundary of a simplex around a point misses the point.**  If the edge vectors `F` are
linearly independent and the coordinates `t` are positive with sum `1`, no point of the boundary
of the simplex around `p` is `p`. -/
theorem affine_simplexAround_ne {n : ℕ} {F : Fin n → E} (hF : LinearIndependent ℝ F)
    {t : Fin (n + 1) → ℝ} (ht : ∀ k, 0 < t k) (hsum : ∑ k, t k = 1)
    (τ : stdSimplex ℝ (Fin (n + 1))) (hτ : ∃ i, τ i = 0) :
    SingularSimplex.affine (simplexAround p F t) τ ≠ p := by
  intro h
  rw [affine_simplexAround, add_eq_left] at h
  have h1 : ∀ i : Fin n, τ i.succ = t i.succ := fun i =>
    sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hF _ h i)
  have h0 : τ 0 = t 0 := by
    have h2 := stdSimplex.sum_eq_one τ
    rw [Fin.sum_univ_succ] at h2 hsum
    simp only [h1] at h2
    linarith
  obtain ⟨i, hi⟩ := hτ
  have h3 : τ i = t i := Fin.cases h0 h1 i
  exact (ht i).ne' (h3 ▸ hi)

/-- **A segment of frames.**  Two simplices around `p` with the same coordinates of `p` whose
frames of edge vectors are joined by a segment of linearly independent families are homologous
relative to the complement of the point under `p`. -/
theorem homologousRel_simplexAround_of_segment (hg : ∀ q, g q = x → q = p) {n : ℕ}
    {F F' : Fin n → E} {t : Fin (n + 1) → ℝ} (ht : ∀ k, 0 < t k) (hsum : ∑ k, t k = 1)
    (h : ∀ s : unitInterval, LinearIndependent ℝ fun i => (1 - (s : ℝ)) • F i + (s : ℝ) • F' i) :
    HomologousRel {x}ᶜ (affineChain g (simplexAround p F t))
      (affineChain g (simplexAround p F' t)) := by
  refine homologousRel_affineChain g hg _ _ fun τ hτ s => ?_
  have e : (1 - (s : ℝ)) • SingularSimplex.affine (simplexAround p F t) τ +
      (s : ℝ) • SingularSimplex.affine (simplexAround p F' t) τ =
      SingularSimplex.affine
        (simplexAround p (fun i => (1 - (s : ℝ)) • F i + (s : ℝ) • F' i) t) τ := by
    simp only [affine_simplexAround, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
    simp only [smul_smul, mul_comm]
    module
  rw [e]
  exact affine_simplexAround_ne (h s) ht hsum τ hτ

/-- **Moving the point inside a simplex.**  Two simplices with the same linearly independent
edge vectors which have `p` in their open interiors are homologous relative to the complement of
the point under `p`. -/
theorem homologousRel_simplexAround_coord (hg : ∀ q, g q = x → q = p) {n : ℕ}
    {F : Fin n → E} (hF : LinearIndependent ℝ F) {t t' : Fin (n + 1) → ℝ} (ht : ∀ k, 0 < t k)
    (hsum : ∑ k, t k = 1) (ht' : ∀ k, 0 < t' k) (hsum' : ∑ k, t' k = 1) :
    HomologousRel {x}ᶜ (affineChain g (simplexAround p F t))
      (affineChain g (simplexAround p F t')) := by
  refine homologousRel_affineChain g hg _ _ fun τ hτ s => ?_
  have e : (1 - (s : ℝ)) • SingularSimplex.affine (simplexAround p F t) τ +
      (s : ℝ) • SingularSimplex.affine (simplexAround p F t') τ =
      SingularSimplex.affine
        (simplexAround p F fun k => (1 - (s : ℝ)) * t k + (s : ℝ) * t' k) τ := by
    simp only [affine_simplexAround, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    module
  rw [e]
  refine affine_simplexAround_ne hF (fun k => ?_) ?_ τ hτ
  · rcases s.2.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using ht k
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.2.2) (ht k).le)
        (mul_pos h0 (ht' k))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hsum']
    ring

/-- The chain of the simplex with the edge vectors `F` and the barycentre `p`, read through
`g`. -/
def aroundChain (p : E) {n : ℕ} (F : Fin n → E) : singularChain X n :=
  affineChain g (simplexAround p F fun _ => ((n : ℝ) + 1)⁻¹)

/-- The barycentric coordinates of the barycentre are positive. -/
theorem inv_natCast_add_one_pos (n : ℕ) : 0 < ((n : ℝ) + 1)⁻¹ :=
  inv_pos.2 (by positivity)

/-- The barycentric coordinates of the barycentre add up to `1`. -/
theorem sum_inv_natCast_add_one (n : ℕ) : ∑ _k : Fin (n + 1), ((n : ℝ) + 1)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- A simplex with linearly independent edge vectors which has `p` in its open interior is
homologous, relative to the complement of the point under `p`, to the simplex with the same edge
vectors and the barycentre `p`. -/
theorem homologousRel_affineChain_aroundChain (hg : ∀ q, g q = x → q = p) {n : ℕ}
    {a : Fin (n + 1) → E} (ha : LinearIndependent ℝ fun i : Fin n => a i.succ - a 0)
    {t : Fin (n + 1) → ℝ} (ht : ∀ k, 0 < t k) (hsum : ∑ k, t k = 1)
    (hp : ∑ k, t k • a k = p) :
    HomologousRel {x}ᶜ (affineChain g a) (aroundChain g p fun i : Fin n => a i.succ - a 0) := by
  have h := homologousRel_simplexAround_coord g hg ha ht hsum
    (fun _ => inv_natCast_add_one_pos n) (sum_inv_natCast_add_one n)
  rwa [← eq_simplexAround hsum hp] at h

/-- **A segment of frames.**  Two frames joined by a segment of linearly independent families
give homologous simplices with the barycentre `p`. -/
theorem homologousRel_aroundChain_of_segment (hg : ∀ q, g q = x → q = p) {n : ℕ}
    {F F' : Fin n → E}
    (h : ∀ s : unitInterval, LinearIndependent ℝ fun i => (1 - (s : ℝ)) • F i + (s : ℝ) • F' i) :
    HomologousRel {x}ᶜ (aroundChain g p F) (aroundChain g p F') :=
  homologousRel_simplexAround_of_segment g hg (fun _ => inv_natCast_add_one_pos n)
    (sum_inv_natCast_add_one n) h

/-- **Shearing a frame.**  Adding multiples of one vector of a linearly independent frame to
the other vectors does not change the class of the simplex with the barycentre `p`. -/
theorem homologousRel_aroundChain_add_smul (hg : ∀ q, g q = x → q = p) {n : ℕ}
    {F : Fin n → E} (hF : LinearIndependent ℝ F) (j : Fin n) {c : Fin n → ℝ} (hc : c j = 0) :
    HomologousRel {x}ᶜ (aroundChain g p fun i => F i + c i • F j) (aroundChain g p F) := by
  refine (homologousRel_aroundChain_of_segment g hg fun s => ?_).symm
  have e : (fun i => (1 - (s : ℝ)) • F i + (s : ℝ) • (F i + c i • F j)) =
      fun i => F i + ((s : ℝ) * c i) • F j := by
    funext i
    module
  rw [e]
  exact linearIndependent_add_smul_apply hF j (by rw [hc, mul_zero])

/-- **Stretching a frame.**  Positive multiples of the vectors of a linearly independent frame
give the same class of the simplex with the barycentre `p`. -/
theorem homologousRel_aroundChain_smul (hg : ∀ q, g q = x → q = p) {n : ℕ}
    {F : Fin n → E} (hF : LinearIndependent ℝ F) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    HomologousRel {x}ᶜ (aroundChain g p fun i => w i • F i) (aroundChain g p F) := by
  refine (homologousRel_aroundChain_of_segment g hg fun s => ?_).symm
  have hpos : ∀ i, 0 < 1 - (s : ℝ) + (s : ℝ) * w i := fun i => by
    rcases s.2.1.eq_or_lt with h0 | h0
    · rw [← h0]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 s.2.2) (mul_pos h0 (hw i))
  have e : (fun i => (1 - (s : ℝ)) • F i + (s : ℝ) • w i • F i) =
      (fun i => Units.mk0 (1 - (s : ℝ) + (s : ℝ) * w i) (hpos i).ne') • F := by
    funext i
    rw [Pi.smul_apply', Units.smul_mk0]
    module
  rw [e]
  exact hF.units_smul _

/-- **Exchanging the first two vertices.**  A simplex around `p` plus the simplex with its
first two vertices exchanged is homologous to zero relative to the complement of the point under
`p`: the sum is the boundary of a degenerate simplex up to simplices in proper faces. -/
theorem homologousRel_affineChain_add_comp_swap (hg : ∀ q, g q = x → q = p) {n : ℕ}
    {F : Fin (n + 1) → E} (hF : LinearIndependent ℝ F) {t : Fin (n + 2) → ℝ}
    (ht : ∀ k, 0 < t k) (hsum : ∑ k, t k = 1) :
    HomologousRel {x}ᶜ (affineChain g (simplexAround p F t) +
      affineChain g (simplexAround p F t ∘ Equiv.swap 0 1)) 0 := by
  set a : Fin (n + 2) → E := simplexAround p F t with ha
  -- the faces of the degenerate simplex `(a 1, a 0, a 1, a 2, …)` other than the first
  have hface : ∀ j : Fin (n + 2), (Fin.cons (a 1) a : Fin (n + 3) → E) ∘ j.succ.succAbove =
      a ∘ (Fin.cons 1 j.succAbove : Fin (n + 2) → Fin (n + 2)) := fun j => by
    funext k
    refine Fin.cases ?_ (fun k' => ?_) k
    · simp
    · simp
  have hswap : (Fin.cons 1 (Fin.succAbove (1 : Fin (n + 2))) : Fin (n + 2) → Fin (n + 2)) =
      Equiv.swap 0 1 := by
    funext k
    refine Fin.cases ?_ (fun k' => ?_) k
    · simp
    · refine Fin.cases ?_ (fun k'' => ?_) k'
      · simp
      · have h1 : (k''.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
        have h2 : (k''.succ.succ : Fin (n + 2)) ≠ 1 := fun h =>
          Fin.succ_ne_zero k'' (Fin.succ_injective _ h)
        rw [Fin.cons_succ, Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])
  have hmem : ∀ j : Fin (n + 2), j ≠ 1 →
      affineChain g (a ∘ (Fin.cons 1 j.succAbove : Fin (n + 2) → Fin (n + 2))) ∈
        singularChainsIn X {x}ᶜ (n + 1) := fun j hj => by
    refine affineChain_mem_singularChainsIn g _ fun τ hx => ?_
    have h1 := hg _ hx
    rw [← SingularSimplex.affine_map] at h1
    refine affine_simplexAround_ne hF ht hsum _ ⟨j, ?_⟩ h1
    refine stdSimplex_map_apply_eq_zero _ τ j fun k => ?_
    refine Fin.cases ?_ (fun k' => ?_) k
    · simpa using hj.symm
    · simp [Fin.succAbove_ne j k']
  have e0 : (Fin.cons (a 1) a : Fin (n + 3) → E) ∘ Fin.succAbove 0 = a := by
    funext k
    simp
  have hb : singularChainBoundary X (n + 1 + 1)
      (affineChain g (Fin.cons (a 1) a : Fin (n + 3) → E)) =
      affineChain g a + (affineChain g (a ∘ Equiv.swap 0 1) +
        ∑ j ∈ Finset.univ.erase (1 : Fin (n + 2)), (-1 : ℤ) ^ ((j.succ : Fin (n + 3)) : ℕ) •
          affineChain g (a ∘ (Fin.cons 1 j.succAbove : Fin (n + 2) → Fin (n + 2)))) := by
    rw [singularChainBoundary_affineChain, Fin.sum_univ_succ,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin (n + 2))), e0, hface 1,
      hswap, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, Fin.val_one]
    have e2 : ((-1 : ℤ) ^ (1 + 1)) = 1 := by norm_num
    rw [e2, one_smul]
    exact congrArg₂ _ rfl (congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => by rw [hface j]))
  refine ⟨-affineChain g (Fin.cons (a 1) a : Fin (n + 3) → E),
    ∑ j ∈ Finset.univ.erase (1 : Fin (n + 2)), (-1 : ℤ) ^ ((j.succ : Fin (n + 3)) : ℕ) •
      affineChain g (a ∘ (Fin.cons 1 j.succAbove : Fin (n + 2) → Fin (n + 2))),
    Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (hmem j (Finset.mem_erase.1 hj).1), ?_⟩
  rw [map_neg, hb]
  abel

/-- If the sum of two chains is homologous to zero, the second is homologous to the opposite of
the first. -/
theorem HomologousRel.neg_of_add {S : Set X} {n : ℕ} {c c' : singularChain X n}
    (h : HomologousRel S (c + c') 0) : HomologousRel S c' (-c) := by
  obtain ⟨w, u, hu, hw⟩ := h
  exact ⟨w, u, hu, by rw [hw]; abel⟩

/-- **Reversing the first vector of a frame** reverses the class of the simplex with the
barycentre `p`. -/
theorem homologousRel_aroundChain_update_neg_zero (hg : ∀ q, g q = x → q = p) {n : ℕ}
    {F : Fin (n + 1) → E} (hF : LinearIndependent ℝ F) :
    HomologousRel {x}ᶜ (aroundChain g p (Function.update F 0 (-F 0))) (-aroundChain g p F) := by
  have hsum := sum_inv_natCast_add_one (n + 1)
  set t : Fin (n + 1 + 1) → ℝ := fun _ => (((n + 1 : ℕ) : ℝ) + 1)⁻¹ with ht
  set a : Fin (n + 2) → E := simplexAround p F t with ha
  have hsw := homologousRel_affineChain_add_comp_swap g hg hF (t := t)
    (fun _ => inv_natCast_add_one_pos (n + 1)) hsum
  have hp : ∑ k, t k • (a ∘ Equiv.swap 0 1) k = p := by
    have h1 := sum_smul_simplexAround p F hsum
    rw [← h1]
    exact Equiv.sum_comp (Equiv.swap (0 : Fin (n + 2)) 1) fun k => t k • a k
  have e1 : a ∘ Equiv.swap 0 1 =
      simplexAround p (fun i => Function.update F 0 (-F 0) i +
        (if i = 0 then (0 : ℝ) else 1) • Function.update F 0 (-F 0) 0) t := by
    rw [eq_simplexAround hsum hp]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · have h1 := simplexAround_succ_sub p F t 0
      simp only [Function.comp_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_right,
        Equiv.swap_apply_left, if_true, zero_smul, add_zero, Function.update_self]
      rw [← h1, Fin.succ_zero_eq_one]
      abel
    · have h1 := simplexAround_succ_sub p F t 0
      have h2 := simplexAround_succ_sub p F t i'.succ
      have h3 : (i'.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
      have h4 : (i'.succ.succ : Fin (n + 2)) ≠ 1 := fun h =>
        Fin.succ_ne_zero i' (Fin.succ_injective _ h)
      simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_left,
        Fin.succ_ne_zero, if_false, one_smul, Function.update_self, ne_eq, not_false_eq_true,
        Function.update_of_ne]
      rw [← h1, ← h2, Fin.succ_zero_eq_one]
      abel
  have h5 : HomologousRel {x}ᶜ (aroundChain g p fun i => Function.update F 0 (-F 0) i +
      (if i = 0 then (0 : ℝ) else 1) • Function.update F 0 (-F 0) 0) (-aroundChain g p F) := by
    have h6 := hsw.neg_of_add
    rw [e1] at h6
    exact h6
  exact (homologousRel_aroundChain_add_smul g hg (linearIndependent_update_neg hF 0) 0
    (by simp)).symm.trans h5

/-- **A quarter turn of two vectors of a frame.**  Replacing the vectors `F i`, `F j` of a
linearly independent frame by `F j`, `-F i` gives a linearly independent frame and the same
class of the simplex with the barycentre `p`: the quarter turn is made of three shears. -/
theorem homologousRel_aroundChain_quarter (hg : ∀ q, g q = x → q = p) {n : ℕ}
    {F : Fin n → E} (hF : LinearIndependent ℝ F) {i j : Fin n} (hij : i ≠ j) :
    LinearIndependent ℝ (Function.update (Function.update F i (F j)) j (-F i)) ∧
      HomologousRel {x}ᶜ (aroundChain g p (Function.update (Function.update F i (F j)) j (-F i)))
        (aroundChain g p F) := by
  have c1 : (Pi.single i (1 : ℝ) : Fin n → ℝ) j = 0 := Pi.single_eq_of_ne hij.symm _
  have c2 : (Pi.single j (-1 : ℝ) : Fin n → ℝ) i = 0 := Pi.single_eq_of_ne hij _
  have h1 := linearIndependent_add_smul_apply hF j c1
  have r1 := homologousRel_aroundChain_add_smul g (p := p) hg hF j c1
  have h2 := linearIndependent_add_smul_apply h1 i c2
  have r2 := homologousRel_aroundChain_add_smul g (p := p) hg h1 i c2
  have h3 := linearIndependent_add_smul_apply h2 j c1
  have r3 := homologousRel_aroundChain_add_smul g (p := p) hg h2 j c1
  have e : (fun k => F k + (Pi.single i (1 : ℝ) : Fin n → ℝ) k • F j +
      (Pi.single j (-1 : ℝ) : Fin n → ℝ) k • (F i + (Pi.single i (1 : ℝ) : Fin n → ℝ) i • F j) +
      (Pi.single i (1 : ℝ) : Fin n → ℝ) k • (F j + (Pi.single i (1 : ℝ) : Fin n → ℝ) j • F j +
        (Pi.single j (-1 : ℝ) : Fin n → ℝ) j •
          (F i + (Pi.single i (1 : ℝ) : Fin n → ℝ) i • F j))) =
      Function.update (Function.update F i (F j)) j (-F i) := by
    funext k
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [hki]
      · simp [hki, hkj]
  rw [← e]
  exact ⟨h3, r3.trans (r2.trans r1)⟩

/-- **Reversing a vector of a frame** reverses the class of the simplex with the barycentre
`p`: two quarter turns reverse two vectors at once, which reduces the claim to the first
vector. -/
theorem homologousRel_aroundChain_update_neg (hg : ∀ q, g q = x → q = p) {n : ℕ}
    {F : Fin n → E} (hF : LinearIndependent ℝ F) (k : Fin n) :
    HomologousRel {x}ᶜ (aroundChain g p (Function.update F k (-F k))) (-aroundChain g p F) := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    by_cases hk : k = 0
    · rw [hk]
      exact homologousRel_aroundChain_update_neg_zero g hg hF
    · obtain ⟨h1, r1⟩ := homologousRel_aroundChain_quarter g (p := p) hg hF (Ne.symm hk)
      obtain ⟨h2, r2⟩ := homologousRel_aroundChain_quarter g (p := p) hg h1 (Ne.symm hk)
      have r3 := homologousRel_aroundChain_update_neg_zero g (p := p) hg h2
      have e : Function.update (Function.update (Function.update
          (Function.update (Function.update F 0 (F k)) k (-F 0)) 0
          (Function.update (Function.update F 0 (F k)) k (-F 0) k)) k
          (-Function.update (Function.update F 0 (F k)) k (-F 0) 0)) 0
          (-Function.update (Function.update (Function.update (Function.update F 0 (F k)) k
            (-F 0)) 0 (Function.update (Function.update F 0 (F k)) k (-F 0) k)) k
            (-Function.update (Function.update F 0 (F k)) k (-F 0) 0) 0) =
          Function.update F k (-F k) := by
        funext j
        by_cases hj0 : j = 0
        · subst hj0
          simp [Ne.symm hk]
        · by_cases hjk : j = k
          · subst hjk
            have hj0' : (0 : Fin (n + 1)) ≠ j := fun h => hj0 h.symm
            simp [hj0, hj0']
          · simp [hj0, hjk]
      rw [e] at r3
      exact r3.trans (r2.trans r1).neg

/-- **Reversing several vectors of a frame** multiplies the class of the simplex with the
barycentre `p` by the sign `(-1) ^ m`, where `m` is the number of the vectors reversed. -/
theorem homologousRel_aroundChain_ite_neg (hg : ∀ q, g q = x → q = p) {n : ℕ}
    (S : Finset (Fin n)) : ∀ {F : Fin n → E}, LinearIndependent ℝ F →
      HomologousRel {x}ᶜ (aroundChain g p fun k => if k ∈ S then -F k else F k)
        ((-1 : ℤ) ^ S.card • aroundChain g p F) := by
  induction S using Finset.induction_on with
  | empty =>
    intro F _
    simpa using HomologousRel.refl {x}ᶜ (aroundChain g p F)
  | insert k S hk ih =>
    intro F hF
    have e : (fun j => if j ∈ insert k S then -F j else F j) =
        fun j => if j ∈ S then -Function.update F k (-F k) j else Function.update F k (-F k) j := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp [hk]
      · simp [hj]
    rw [e, Finset.card_insert_of_notMem hk, pow_succ, mul_smul, neg_one_smul]
    exact (ih (linearIndependent_update_neg hF k)).trans
      ((homologousRel_aroundChain_update_neg g hg hF k).zsmul _)

/-- **Multiplying the vectors of a frame by nonzero numbers** multiplies the class of the
simplex with the barycentre `p` by the sign `(-1) ^ m`, where `m` is the number of the negative
factors. -/
theorem homologousRel_aroundChain_smul_of_ne_zero (hg : ∀ q, g q = x → q = p) {n : ℕ}
    {F : Fin n → E} (hF : LinearIndependent ℝ F) {d : Fin n → ℝ} (hd : ∀ k, d k ≠ 0) :
    HomologousRel {x}ᶜ (aroundChain g p fun k => d k • F k)
      ((-1 : ℤ) ^ (Finset.univ.filter fun k => d k < 0).card • aroundChain g p F) := by
  have e : (fun k => d k • F k) = fun k => |d k| •
      (if k ∈ Finset.univ.filter (fun k => d k < 0) then -F k else F k) := by
    funext k
    by_cases hk : d k < 0
    · simp [hk, abs_of_neg hk]
    · simp [hk, abs_of_nonneg (not_lt.1 hk)]
  rw [e]
  exact (homologousRel_aroundChain_smul g hg (linearIndependent_ite_neg hF _)
    fun k => abs_pos.2 (hd k)).trans (homologousRel_aroundChain_ite_neg g hg _ hF)

/-- **Shearing a frame repeatedly.**  The family with a product of transvections as
coordinate matrix in a linearly independent frame is linearly independent and gives the same
class of the simplex with the barycentre `p`. -/
theorem homologousRel_aroundChain_frameMul_transvections (hg : ∀ q, g q = x → q = p) {n : ℕ}
    (L : List (Matrix.TransvectionStruct (Fin n) ℝ)) : ∀ {F : Fin n → E},
      LinearIndependent ℝ F →
      LinearIndependent ℝ (frameMul F (L.map Matrix.TransvectionStruct.toMatrix).prod) ∧
        HomologousRel {x}ᶜ
          (aroundChain g p (frameMul F (L.map Matrix.TransvectionStruct.toMatrix).prod))
          (aroundChain g p F) := by
  induction L with
  | nil =>
    intro F hF
    rw [List.map_nil, List.prod_nil, frameMul_one]
    exact ⟨hF, HomologousRel.refl _ _⟩
  | cons T L ih =>
    intro F hF
    have hc : (Pi.single T.j T.c : Fin n → ℝ) T.i = 0 := Pi.single_eq_of_ne T.hij _
    rw [List.map_cons, List.prod_cons, frameMul_mul, Matrix.TransvectionStruct.toMatrix,
      frameMul_transvection]
    obtain ⟨h2, r2⟩ := ih (linearIndependent_add_smul_apply hF T.i hc)
    exact ⟨h2, r2.trans (homologousRel_aroundChain_add_smul g hg hF T.i hc)⟩

/-- **The class of a frame depends only on its orientation.**  The simplices with the
barycentre `p` whose edge vectors are two bases of the space are homologous relative to the
complement of the point under `p` when the determinant of one basis in the other is positive,
and opposite when it is negative: the matrix of the change of basis is a product of
transvections and a diagonal matrix. -/
theorem homologousRel_aroundChain_basis (hg : ∀ q, g q = x → q = p) {n : ℕ}
    (b b' : Basis (Fin n) ℝ E) :
    (0 < b.det b' → HomologousRel {x}ᶜ (aroundChain g p b') (aroundChain g p b)) ∧
      (b.det b' < 0 → HomologousRel {x}ᶜ (aroundChain g p b') (-aroundChain g p b)) := by
  obtain ⟨L, L', d, hM⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec (b.toMatrix b')
  have hdet : b.det b' = ∏ k, d k := by
    rw [Basis.det_apply, hM, Matrix.det_mul, Matrix.det_mul,
      Matrix.TransvectionStruct.det_toMatrix_prod, Matrix.TransvectionStruct.det_toMatrix_prod,
      Matrix.det_diagonal, one_mul, mul_one]
  have hd : ∀ k, d k ≠ 0 := fun k => by
    have h0 : ∏ k, d k ≠ 0 := hdet ▸ (b.isUnit_det b').ne_zero
    exact Finset.prod_ne_zero_iff.1 h0 k (Finset.mem_univ k)
  obtain ⟨h1, r1⟩ := homologousRel_aroundChain_frameMul_transvections g (p := p) hg L
    b.linearIndependent
  have r2 := homologousRel_aroundChain_smul_of_ne_zero g (p := p) hg h1 hd
  obtain ⟨-, r3⟩ := homologousRel_aroundChain_frameMul_transvections g (p := p) hg L'
    (linearIndependent_smul_of_ne_zero h1 hd)
  have hb' : (b' : Fin n → E) = frameMul (fun k => d k •
      frameMul b (L.map Matrix.TransvectionStruct.toMatrix).prod k)
      (L'.map Matrix.TransvectionStruct.toMatrix).prod := by
    rw [← frameMul_diagonal, ← frameMul_mul, ← frameMul_mul, ← Matrix.mul_assoc, ← hM,
      frameMul_toMatrix]
  have r : HomologousRel {x}ᶜ (aroundChain g p b')
      ((-1 : ℤ) ^ (Finset.univ.filter fun k => d k < 0).card • aroundChain g p b) := by
    rw [hb']
    exact r3.trans (r2.trans (r1.zsmul _))
  have hpos : 0 < ∏ k, |d k| := Finset.prod_pos fun k _ => abs_pos.2 (hd k)
  rw [hdet, prod_eq_neg_one_pow_mul_prod_abs]
  rcases Nat.even_or_odd (Finset.univ.filter fun k => d k < 0).card with he | ho
  · rw [he.neg_one_pow, one_smul] at r
    rw [he.neg_one_pow, one_mul]
    exact ⟨fun _ => r, fun h => absurd h (not_lt.2 hpos.le)⟩
  · rw [ho.neg_one_pow, neg_one_smul] at r
    rw [ho.neg_one_pow, neg_one_mul]
    exact ⟨fun h => absurd h (not_lt.2 (neg_nonpos.2 hpos.le)), fun _ => r⟩

end AroundChains

section Local

variable {X : Type u} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction of a normed space onto the closed ball of radius `r` around `p`. -/
def ballRetract (p : E) (r : ℝ) (q : E) : E :=
  p + (r / max r ‖q - p‖) • (q - p)

/-- The radial retraction is continuous. -/
theorem continuous_ballRetract (p : E) {r : ℝ} (hr : 0 < r) :
    Continuous (ballRetract p r) := by
  have h1 : Continuous fun q : E => max r ‖q - p‖ :=
    continuous_const.max (continuous_norm.comp (continuous_id.sub continuous_const))
  exact continuous_const.add ((continuous_const.div h1 fun q =>
    (lt_max_of_lt_left hr).ne').smul (continuous_id.sub continuous_const))

/-- The radial retraction takes its values in the closed ball. -/
theorem ballRetract_mem_closedBall (p : E) {r : ℝ} (hr : 0 < r) (q : E) :
    ballRetract p r q ∈ Metric.closedBall p r := by
  have hm : 0 < max r ‖q - p‖ := lt_max_of_lt_left hr
  rw [mem_closedBall_iff_norm, ballRetract, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hr hm), div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

/-- The radial retraction fixes the points of the closed ball. -/
theorem ballRetract_of_mem_closedBall (p : E) {r : ℝ} (hr : 0 < r) {q : E}
    (hq : q ∈ Metric.closedBall p r) : ballRetract p r q = q := by
  rw [mem_closedBall_iff_norm] at hq
  rw [ballRetract, max_eq_left hq, div_self hr.ne', one_smul, add_sub_cancel]

/-- Only the centre is sent to the centre by the radial retraction. -/
theorem eq_of_ballRetract_eq (p : E) {r : ℝ} (hr : 0 < r) {q : E}
    (hq : ballRetract p r q = p) : q = p := by
  have hm : 0 < max r ‖q - p‖ := lt_max_of_lt_left hr
  rw [ballRetract, add_eq_left] at hq
  exact sub_eq_zero.1 ((smul_eq_zero.1 hq).resolve_left (div_pos hr hm).ne')

/-- The points of the simplex shrunk towards `p` by the factor `δ`. -/
theorem affine_homothety (p : E) (δ : ℝ) {n : ℕ} (a : Fin (n + 1) → E)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.affine (fun k => p + δ • (a k - p)) t =
      p + δ • (SingularSimplex.affine a t - p) := by
  have h := stdSimplex.sum_eq_one t
  simp only [SingularSimplex.affine_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    h, one_smul, smul_sub, Finset.sum_sub_distrib, smul_comm _ δ, ← Finset.smul_sum]

/-- **Shrinking a simplex towards an inner point.**  Let `g` be continuous on a set `D` in
which `p` is the only point over `x`.  An affine simplex in `D` with linearly independent edge
vectors and `p` in its open interior is homologous, relative to the complement of `x`, to its
image under the homothety with centre `p` and a factor `δ` in `(0, 1]`, both read through
`g`. -/
theorem homologousRel_affineSimplexOn_shrink {D : Set E} {g : E → X} (hg : ContinuousOn g D)
    {x : X} {p : E} (hgp : ∀ q ∈ D, g q = x → q = p) {n : ℕ} (a : Fin (n + 1) → E)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D)
    (hF : LinearIndependent ℝ fun i : Fin n => a i.succ - a 0)
    (t₀ : stdSimplex ℝ (Fin (n + 1))) (ht₀ : ∀ k, 0 < t₀ k)
    (h₀ : SingularSimplex.affine a t₀ = p) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ha' : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine (fun k => p + δ • (a k - p)) t ∈ D) :
    HomologousRel {x}ᶜ (Finsupp.single (affineSimplexOn hg a ha) (1 : ℤ))
      (Finsupp.single (affineSimplexOn hg (fun k => p + δ • (a k - p)) ha') 1) := by
  -- the segments from `p` to the points of the simplex stay in the simplex
  have key : ∀ (t : stdSimplex ℝ (Fin (n + 1))) (c : ℝ), 0 ≤ c → c ≤ 1 →
      p + c • (SingularSimplex.affine a t - p) ∈ D := fun t c hc0 hc1 => by
    have hmem : (1 - c) • (t₀ : Fin (n + 1) → ℝ) + c • (t : Fin (n + 1) → ℝ) ∈
        stdSimplex ℝ (Fin (n + 1)) :=
      convex_stdSimplex ℝ (Fin (n + 1)) t₀.2 t.2 (sub_nonneg.2 hc1) hc0 (by ring)
    have e : SingularSimplex.affine a ⟨_, hmem⟩ = p + c • (SingularSimplex.affine a t - p) := by
      rw [← h₀]
      change ∑ k, ((1 - c) • (t₀ : Fin (n + 1) → ℝ) + c • (t : Fin (n + 1) → ℝ)) k • a k = _
      simp only [SingularSimplex.affine_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      module
    rw [← e]
    exact ha _
  have hc : ∀ s : unitInterval, 0 ≤ 1 - (s : ℝ) * (1 - δ) ∧ 1 - (s : ℝ) * (1 - δ) ≤ 1 ∧
      0 < 1 - (s : ℝ) * (1 - δ) := fun s => by
    have h1 : (s : ℝ) * (1 - δ) ≤ 1 * (1 - δ) :=
      mul_le_mul_of_nonneg_right s.2.2 (sub_nonneg.2 hδ1)
    have h2 : 0 ≤ (s : ℝ) * (1 - δ) := mul_nonneg s.2.1 (sub_nonneg.2 hδ1)
    refine ⟨by linarith, by linarith, by linarith⟩
  let H : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, X) :=
    ⟨fun q => g (p + (1 - (q.2 : ℝ) * (1 - δ)) • (SingularSimplex.affine a q.1 - p)),
      hg.comp_continuous (by fun_prop) fun q => key q.1 _ (hc q.2).1 (hc q.2).2.1⟩
  have hsum := stdSimplex.sum_eq_one t₀
  have hp : ∑ k, t₀ k • a k = p := h₀
  have hS : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, (t : Fin (n + 1) → ℝ) i = 0) →
      ∀ s, H (t, s) ∈ ({x}ᶜ : Set X) := by
    intro t ht s hx
    have h1 := hgp _ (key t _ (hc s).1 (hc s).2.1) hx
    rw [add_eq_left] at h1
    have h2 : SingularSimplex.affine a t = p :=
      sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (hc s).2.2.ne')
    rw [eq_simplexAround hsum hp] at h2
    exact affine_simplexAround_ne hF ht₀ hsum t ht h2
  obtain ⟨w, u, hu, hw⟩ := exists_boundary_eq_sub_of_homotopy ({x}ᶜ : Set X) H hS
  have h1 : SingularSimplex.ofMap (H.comp ⟨fun t => (t, 1), by fun_prop⟩) =
      affineSimplexOn hg (fun k => p + δ • (a k - p)) ha' :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => by
      change g (p + (1 - ((1 : unitInterval) : ℝ) * (1 - δ)) • _) = g _
      rw [affine_homothety]
      simp)
  have h0 : SingularSimplex.ofMap (H.comp ⟨fun t => (t, 0), by fun_prop⟩) =
      affineSimplexOn hg a ha :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => by
      change g (p + (1 - ((0 : unitInterval) : ℝ) * (1 - δ)) • _) = g _
      simp)
  rw [h1, h0] at hw
  exact ⟨w, u, hu, hw⟩

/-- **From a simplex near `p` to the simplex with the barycentre `p`.**  Let `g` be continuous
on a set `D` that contains a closed ball around `p`, let `p` be the only point of `D` over `x`,
and let `g'` be a continuous map of the whole space which agrees with `g` on the ball and sends
only `p` to `x`.  An affine simplex in `D` with `p` in its open interior, read through `g`, is
homologous relative to the complement of `x` to the simplex with the same frame of edge vectors
and the barycentre `p`, read through `g'`: shrink the simplex into the ball, then move `p` to
the barycentre and stretch the frame. -/
theorem homologousRel_affineSimplexOn_aroundChain {D : Set E} {g : E → X}
    (hg : ContinuousOn g D) {x : X} {p : E} (hgp : ∀ q ∈ D, g q = x → q = p) {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall p r ⊆ D) (g' : C(E, X))
    (hg' : ∀ q ∈ Metric.closedBall p r, g' q = g q) (hg'p : ∀ q, g' q = x → q = p) {n : ℕ}
    (a : Fin (n + 1) → E)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D)
    (t₀ : stdSimplex ℝ (Fin (n + 1))) (ht₀ : ∀ k, 0 < t₀ k)
    (h₀ : SingularSimplex.affine a t₀ = p) (b : Basis (Fin n) ℝ E)
    (hb : ∀ i : Fin n, b i = a i.succ - a 0) :
    HomologousRel {x}ᶜ (Finsupp.single (affineSimplexOn hg a ha) (1 : ℤ))
      (aroundChain g' p b) := by
  have hF : LinearIndependent ℝ fun i : Fin n => a i.succ - a 0 := by
    have e : (fun i : Fin n => a i.succ - a 0) = b := funext fun i => (hb i).symm
    rw [e]
    exact b.linearIndependent
  have hR0 : 0 ≤ ∑ k, ‖a k - p‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hδ : 0 < r / (r + ∑ k, ‖a k - p‖) := div_pos hr (by linarith)
  have hδ1 : r / (r + ∑ k, ‖a k - p‖) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hvert : ∀ k, p + (r / (r + ∑ k, ‖a k - p‖)) • (a k - p) ∈ Metric.closedBall p r :=
    fun k => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have h1 : ‖a k - p‖ ≤ ∑ k, ‖a k - p‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (a j - p)) (Finset.mem_univ k)
    nlinarith [norm_nonneg (a k - p)]
  have hin : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine (fun k => p + (r / (r + ∑ k, ‖a k - p‖)) • (a k - p)) t ∈
        Metric.closedBall p r := fun t =>
    (convex_closedBall p r).sum_mem (fun k _ => t.2.1 k) t.2.2 fun k _ => hvert k
  have ha' : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine (fun k => p + (r / (r + ∑ k, ‖a k - p‖)) • (a k - p)) t ∈ D :=
    fun t => hball (hin t)
  have s1 := homologousRel_affineSimplexOn_shrink hg hgp a ha hF t₀ ht₀ h₀ hδ hδ1 ha'
  have e2 : affineSimplexOn hg (fun k => p + (r / (r + ∑ k, ‖a k - p‖)) • (a k - p)) ha' =
      SingularSimplex.affineSimplex g' fun k => p + (r / (r + ∑ k, ‖a k - p‖)) • (a k - p) :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => (hg' _ (hin t)).symm)
  have hsum := stdSimplex.sum_eq_one t₀
  have hp : ∑ k, t₀ k • (p + (r / (r + ∑ k, ‖a k - p‖)) • (a k - p)) = p := by
    have h1 := affine_homothety p (r / (r + ∑ k, ‖a k - p‖)) a t₀
    rw [h₀, sub_self, smul_zero, add_zero] at h1
    exact h1
  have e3 : (fun i : Fin n => p + (r / (r + ∑ k, ‖a k - p‖)) • (a i.succ - p) -
      (p + (r / (r + ∑ k, ‖a k - p‖)) • (a 0 - p))) =
      fun i => (r / (r + ∑ k, ‖a k - p‖)) • b i := by
    funext i
    rw [hb i]
    module
  have hF' : LinearIndependent ℝ fun i : Fin n =>
      p + (r / (r + ∑ k, ‖a k - p‖)) • (a i.succ - p) -
        (p + (r / (r + ∑ k, ‖a k - p‖)) • (a 0 - p)) := by
    rw [e3]
    exact linearIndependent_smul_of_ne_zero b.linearIndependent fun _ => hδ.ne'
  have s3 := homologousRel_affineChain_aroundChain g' hg'p hF' ht₀ hsum hp
  rw [e3] at s3
  rw [e2] at s1
  exact s1.trans (s3.trans
    (homologousRel_aroundChain_smul g' hg'p b.linearIndependent fun _ => hδ))

end Local

/-- **Affine simplices around a point.**  Let `g` be continuous on a neighbourhood `D` of the
point `p` of a normed space of dimension `n`, with `p` the only point of `D` over `x`.  Two
affine `n`-simplices in `D` with `p` in their open interiors, read through `g`, are homologous
relative to the complement of `x` when their frames of edge vectors have the same orientation;
when the orientations are opposite, their sum is homologous to zero. -/
theorem homologousRel_affineSimplexOn {X : Type u} [TopologicalSpace X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    {D : Set E} {g : E → X} (hg : ContinuousOn g D) {x : X} {p : E} (hD : D ∈ 𝓝 p)
    (hgp : ∀ q ∈ D, g q = x → q = p) (a a' : Fin (n + 1) → E)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D)
    (ha' : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a' t ∈ D)
    (t₀ t₀' : stdSimplex ℝ (Fin (n + 1))) (ht₀ : ∀ k, 0 < t₀ k) (ht₀' : ∀ k, 0 < t₀' k)
    (h₀ : SingularSimplex.affine a t₀ = p) (h₀' : SingularSimplex.affine a' t₀' = p)
    (b b' : Basis (Fin n) ℝ E) (hb : ∀ i : Fin n, b i = a i.succ - a 0)
    (hb' : ∀ i : Fin n, b' i = a' i.succ - a' 0) :
    (b.orientation = b'.orientation →
        HomologousRel {x}ᶜ (Finsupp.single (affineSimplexOn hg a ha) (1 : ℤ))
          (Finsupp.single (affineSimplexOn hg a' ha') 1)) ∧
      (b.orientation ≠ b'.orientation →
        HomologousRel {x}ᶜ (Finsupp.single (affineSimplexOn hg a ha) (1 : ℤ) +
          Finsupp.single (affineSimplexOn hg a' ha') 1) 0) := by
  obtain ⟨r, hr, hball'⟩ := Metric.mem_nhds_iff.1 hD
  have hr2 : 0 < r / 2 := by positivity
  have hball : Metric.closedBall p (r / 2) ⊆ D :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball'
  let g' : C(E, X) := ⟨fun q => g (ballRetract p (r / 2) q),
    hg.comp_continuous (continuous_ballRetract p hr2) fun q =>
      hball (ballRetract_mem_closedBall p hr2 q)⟩
  have hg' : ∀ q ∈ Metric.closedBall p (r / 2), g' q = g q := fun q hq =>
    congrArg g (ballRetract_of_mem_closedBall p hr2 hq)
  have hg'p : ∀ q, g' q = x → q = p := fun q hq =>
    eq_of_ballRetract_eq p hr2 (hgp _ (hball (ballRetract_mem_closedBall p hr2 q)) hq)
  have h1 := homologousRel_affineSimplexOn_aroundChain hg hgp hr2 hball g' hg' hg'p a ha t₀ ht₀
    h₀ b hb
  have h2 := homologousRel_affineSimplexOn_aroundChain hg hgp hr2 hball g' hg' hg'p a' ha' t₀'
    ht₀' h₀' b' hb'
  obtain ⟨c1, c2⟩ := homologousRel_aroundChain_basis g' (p := p) hg'p b b'
  refine ⟨fun ho => ?_, fun ho => ?_⟩
  · exact h1.trans (h2.trans (c1 ((Basis.orientation_eq_iff_det_pos b b').1 ho))).symm
  · have hdet : b.det b' < 0 :=
      lt_of_le_of_ne (not_lt.1 fun h => ho ((Basis.orientation_eq_iff_det_pos b b').2 h))
        (b.isUnit_det b').ne_zero
    have h3 := h1.add (h2.trans (c2 hdet))
    rwa [add_neg_cancel] at h3

end AlgebraicTopology
