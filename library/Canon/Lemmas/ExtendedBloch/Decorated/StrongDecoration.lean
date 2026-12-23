import Canon.Lemmas.ExtendedBloch.Decorated.Values
import Canon.Lemmas.ExtendedBloch.Decorated.StrongFlattening

/-!
# Decorations of glued tetrahedra with given vertex vectors

Tetrahedra with vertex vectors up to sign are glued along sides, the vectors agreeing after an
element of `SL(2, ℂ)`. Flattenings of their shapes with potentials and parity signs are the
flattenings of decorated simplices with exactly these vertices whose faces agree across the
gluing, and principal decorations show that such flattenings exist.

## Main results

* `StrongFlattening.exists_decoration`
* `StrongFlattening.exists_flattening`
-/

noncomputable section

open Complex CrossRatioCocycle DecoratedSimplex RogersSheets
open scoped MatrixGroups Real

namespace StrongFlattening

variable {ι : Type*}

/-- The determinants of the representing vectors, with the lower position first. -/
def repDet (v : Fin 4 → SignedVec) (a b : Fin 4) : ℂ :=
  if a ≤ b then area (v a).rep (v b).rep else area (v b).rep (v a).rep

/-- The determinants do not depend on the order of the arguments. -/
theorem repDet_comm (v : Fin 4 → SignedVec) (a b : Fin 4) : repDet v a b = repDet v b a := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [repDet, h.le, h.not_ge]
  · rfl
  · simp [repDet, h.le, h.not_ge]

/-- Their squares are the squared determinants. -/
theorem repDet_sq (v : Fin 4 → SignedVec) (a b : Fin 4) :
    repDet v a b ^ 2 = areaSq (v a) (v b) := by
  unfold repDet
  split
  · rfl
  · exact areaSq_comm _ _

/-- A corner ratio as a ratio of three determinants. -/
theorem cornerRatio_repDet {v : Fin 4 → SignedVec} (hv : ∀ a b, a ≠ b → areaSq (v a) (v b) ≠ 0)
    (i : Fin 4) (k : Fin 3) :
    cornerRatio (repDet v) i (i.succAbove k) =
      repDet v (i.succAbove k) (i.succAbove (k.succAbove 0)) *
        repDet v (i.succAbove k) (i.succAbove (k.succAbove 1)) /
          repDet v (i.succAbove (k.succAbove 0)) (i.succAbove (k.succAbove 1)) := by
  have hd : ∀ a b, a ≠ b → repDet v a b ≠ 0 := fun a b h h0 =>
    hv a b h (by rw [← repDet_sq, h0, zero_pow two_ne_zero])
  fin_cases i <;> fin_cases k <;>
    simp [cornerRatio, starProd, pairProd, pair, Fin.succAbove, repDet_comm v 1 0,
      repDet_comm v 2 0, repDet_comm v 3 0, repDet_comm v 2 1, repDet_comm v 3 1,
      repDet_comm v 3 2] <;>
    field_simp [hd 0 1 (by decide), hd 0 2 (by decide), hd 0 3 (by decide), hd 1 2 (by decide),
      hd 1 3 (by decide), hd 2 3 (by decide)]

/-- Corner ratios across a gluing of sides by an element of `SL(2, ℂ)`, up to multiples of the
vectors. -/
theorem cornerRatio_of_rep_eq {v v' : Fin 4 → SignedVec}
    (hv : ∀ a b, a ≠ b → areaSq (v a) (v b) ≠ 0)
    (hv' : ∀ a b, a ≠ b → areaSq (v' a) (v' b) ≠ 0) {i i' : Fin 4} (A : SL(2, ℂ)) {r : Fin 3 → ℂ}
    (h : ∀ k, (v' (i'.succAbove k)).rep = r k • act A (v (i.succAbove k)).rep) (k : Fin 3) :
    cornerRatio (repDet v') i' (i'.succAbove k) =
      r k * r k * cornerRatio (repDet v) i (i.succAbove k) := by
  have e : ∀ a b : Fin 3, repDet v' (i'.succAbove a) (i'.succAbove b) =
      r a * r b * repDet v (i.succAbove a) (i.succAbove b) := by
    intro a b
    by_cases hab : a ≤ b
    · rw [repDet, repDet, if_pos (Fin.succAbove_le_succAbove_iff.2 hab),
        if_pos (Fin.succAbove_le_succAbove_iff.2 hab), h, h, area_smul_smul, area_act]
    · rw [repDet, repDet, if_neg (mt Fin.succAbove_le_succAbove_iff.1 hab),
        if_neg (mt Fin.succAbove_le_succAbove_iff.1 hab), h, h, area_smul_smul, area_act]
      ring
  have hr : ∀ k, r k ≠ 0 := fun k h0 =>
    (v' (i'.succAbove k)).rep_ne_zero (by rw [h k, h0, zero_smul])
  rw [cornerRatio_repDet hv, cornerRatio_repDet hv', e, e, e,
    show ∀ x y P Q : ℂ, r k * x * P * (r k * y * Q) = x * y * ((r k * r k) * (P * Q)) from
      fun x y P Q => by ring, mul_div_mul_left _ _ (mul_ne_zero (hr _) (hr _)), mul_div_assoc]

/-- Corner ratios agree across a gluing of sides by an element of `SL(2, ℂ)`. -/
theorem cornerRatio_eq_of_smul {v v' : Fin 4 → SignedVec}
    (hv : ∀ a b, a ≠ b → areaSq (v a) (v b) ≠ 0)
    (hv' : ∀ a b, a ≠ b → areaSq (v' a) (v' b) ≠ 0) {i i' : Fin 4} (A : SL(2, ℂ))
    (h : ∀ k : Fin 3, A • v (i.succAbove k) = v' (i'.succAbove k)) (k : Fin 3) :
    cornerRatio (repDet v) i (i.succAbove k) = cornerRatio (repDet v') i' (i'.succAbove k) := by
  have hs : ∀ k : Fin 3, ∃ r : ℂ, r * r = 1 ∧
      (v' (i'.succAbove k)).rep = r • act A (v (i.succAbove k)).rep := fun k => by
    obtain ⟨r, hr, hrv⟩ := SignedVec.rep_mk _ (act_ne_zero A (v (i.succAbove k)).rep_ne_zero)
    refine ⟨r, by rcases hr with rfl | rfl <;> norm_num, ?_⟩
    rw [← hrv, ← smul_mk A _ (v (i.succAbove k)).rep_ne_zero, SignedVec.mk_rep, h k]
  choose r hr hrv using hs
  rw [cornerRatio_of_rep_eq hv hv' A hrv, hr, one_mul]

/-- The shape as a ratio of the determinants. -/
theorem shape_eq_repDet (σ : Simplex 4) :
    σ.shape = repDet σ.vertex 0 3 * repDet σ.vertex 1 2 /
        (repDet σ.vertex 0 2 * repDet σ.vertex 1 3) ∧
      (1 - σ.shape)⁻¹ = repDet σ.vertex 0 2 * repDet σ.vertex 1 3 /
        (repDet σ.vertex 0 1 * repDet σ.vertex 2 3) := by
  refine ⟨?_, ?_⟩
  · simp [Simplex.shape, ratio, repDet]
    ring
  · rw [Simplex.shape, one_sub_ratio σ.distinct_rep]
    simp [repDet]
    ring

/-- The exponentials of the log parameters of a flattening. -/
theorem exp_flat {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (p q : ℤ) :
    exp (flatFst z p) = (-1) ^ p * z ∧ exp (flatSnd z q) = (-1) ^ q * (1 - z)⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [flatFst, exp_add, exp_log hz0, exp_int_mul_pi_mul_I, mul_comm]
  · rw [flatSnd, exp_add, exp_neg, exp_log (sub_ne_zero.2 hz1.symm), exp_int_mul_pi_mul_I, mul_comm]

/-- Gluing by matrices: the sides omitting `i` and `i'` of `j` and `j'` have vectors that agree
after the matrix. -/
def Respects (v : ι → Fin 4 → SignedVec)
    (G : ι → Fin 4 → ι → Fin 4 → SL(2, ℂ) → Prop) : Prop :=
  ∀ j i j' i' A, G j i j' i' A → ∀ k : Fin 3, A • v j (i.succAbove k) = v j' (i'.succAbove k)

variable (G : ι → Fin 4 → ι → Fin 4 → SL(2, ℂ) → Prop) {v : ι → Fin 4 → SignedVec}

/-- **Strong flattenings are decorations with the given vectors.** Flattenings of the shapes with
potentials and parity signs come from decorated simplices with the given vertices whose faces
agree across the gluing. -/
theorem exists_decoration (hv : ∀ j a b, a ≠ b → areaSq (v j a) (v j b) ≠ 0) (hG : Respects v G)
    (z : ι → ℂ) (hz : ∀ j, z j =
      ratio (v j 0).rep (v j 1).rep (v j 2).rep (v j 3).rep) (p q : ι → ℤ)
    (c : ι → Fin 4 → ℂ) (g : ι → ℂ) (hg₂ : ∀ j, g j * g j = 1)
    (hc : ∀ j i j' i' A, G j i j' i' A → ∀ k : Fin 3,
      pairLog (flatFst (z j) (p j)) (flatSnd (z j) (q j)) (pair (i.succAbove k) i) +
          c j (i.succAbove k) =
        pairLog (flatFst (z j') (p j')) (flatSnd (z j') (q j')) (pair (i'.succAbove k) i') +
          c j' (i'.succAbove k))
    (hg : ∀ j i j' i' A, G j i j' i' A →
      g j * sideSign (p j) (q j) i = g j' * sideSign (p j') (q j') i') :
    ∃ σ : ι → Simplex 4, (∀ j, (σ j).vertex = v j) ∧
      (∀ j, (σ j).shape = z j ∧ (σ j).flatP = p j ∧ (σ j).flatQ = q j) ∧
      ∀ j i j' i' A, G j i j' i' A → (σ j').face i' = A • (σ j).face i := by
  set τ : ι → Simplex 4 := fun j => .ofVertices (v j) (hv j)
  have hτz : ∀ j, (τ j).shape = z j := fun j => (hz j).symm
  have hd : ∀ j a b, a ≠ b → repDet (v j) a b ≠ 0 := fun j a b h h0 =>
    hv j a b h (by rw [← repDet_sq, h0, zero_pow two_ne_zero])
  obtain ⟨l, hls, hl0, hlexp, hlw₀, hlw₁, hlg⟩ := exists_lengths
    (fun j i j' i' => ∃ A, G j i j' i' A) p q (fun j => flatFst (z j) (p j))
    (fun j => flatSnd (z j) (q j)) hd (fun j => repDet_comm (v j))
    (fun j => by
      rw [← hτz j, (exp_flat (τ j).shape_ne_zero (τ j).shape_ne_one (p j) (q j)).1,
        (shape_eq_repDet (τ j)).1]
      rfl)
    (fun j => by
      rw [← hτz j, (exp_flat (τ j).shape_ne_zero (τ j).shape_ne_one (p j) (q j)).2,
        (shape_eq_repDet (τ j)).2]
      rfl)
    (fun j i j' i' ⟨A, h⟩ k => cornerRatio_eq_of_smul (hv j) (hv j') A (hG j i j' i' A h) k)
    c (fun j i j' i' ⟨A, h⟩ => hc j i j' i' A h) g hg₂ (fun j i j' i' ⟨A, h⟩ => hg j i j' i' A h)
  let σ : ι → Simplex 4 := fun j =>
    { vertex := v j
      len := l j
      len_comm := hls j
      len_self := hl0 j
      exp_len := fun a b h => (hlexp j a b h).trans (repDet_sq _ a b) }
  have hs : ∀ j, (σ j).shape = z j := fun j => (hz j).symm
  refine ⟨σ, fun j => rfl, fun j => ⟨hs j, ?_, ?_⟩, fun j i j' i' A h => ?_⟩
  · refine Simplex.flatFst_injective (z j) ?_
    conv_lhs => rw [← hs j, Simplex.flatFst_flatP]
    exact (hlw₀ j).symm
  · refine Simplex.flatSnd_injective (z j) ?_
    conv_lhs => rw [← hs j, Simplex.flatSnd_flatQ]
    exact (hlw₁ j).symm
  · refine Simplex.ext (funext fun k => ?_) fun k k' hk => ?_
    · exact (hG j i j' i' A h k).symm
    · simp only [Simplex.face_len, Simplex.smul_len]
      exact (hlg j i j' i' ⟨A, h⟩ k k' hk).symm

/-- **Existence.** The principal decorations give flattenings with potentials and parity signs. -/
theorem exists_flattening (hv : ∀ j a b, a ≠ b → areaSq (v j a) (v j b) ≠ 0) (hG : Respects v G)
    (z : ι → ℂ) (hz : ∀ j, z j = ratio (v j 0).rep (v j 1).rep (v j 2).rep (v j 3).rep) :
    ∃ (p q : ι → ℤ) (c : ι → Fin 4 → ℂ) (g : ι → ℂ), (∀ j, g j * g j = 1) ∧
      (∀ j i j' i' A, G j i j' i' A → ∀ k : Fin 3,
        pairLog (flatFst (z j) (p j)) (flatSnd (z j) (q j)) (pair (i.succAbove k) i) +
            c j (i.succAbove k) =
          pairLog (flatFst (z j') (p j')) (flatSnd (z j') (q j')) (pair (i'.succAbove k) i') +
            c j' (i'.succAbove k)) ∧
      ∀ j i j' i' A, G j i j' i' A →
        g j * sideSign (p j) (q j) i = g j' * sideSign (p j') (q j') i' := by
  set τ : ι → Simplex 4 := fun j => .ofVertices (v j) (hv j)
  have hτz : ∀ j, (τ j).shape = z j := fun j => (hz j).symm
  have hd : ∀ j a b, a ≠ b → repDet (v j) a b ≠ 0 := fun j a b h h0 =>
    hv j a b h (by rw [← repDet_sq, h0, zero_pow two_ne_zero])
  refine ⟨fun j => (τ j).flatP, fun j => (τ j).flatQ, ?_⟩
  obtain ⟨c, g, hg₂, hc, hg⟩ := exists_potentials (fun j i j' i' => ∃ A, G j i j' i' A)
    (fun j => (τ j).flatP) (fun j => (τ j).flatQ) (fun j => (τ j).w0) (fun j => (τ j).w1) hd
    (fun j => by
      rw [← (τ j).flatFst_flatP,
        (exp_flat (τ j).shape_ne_zero (τ j).shape_ne_one (τ j).flatP (τ j).flatQ).1,
        (shape_eq_repDet (τ j)).1]
      rfl)
    (fun j => by
      rw [← (τ j).flatSnd_flatQ,
        (exp_flat (τ j).shape_ne_zero (τ j).shape_ne_one (τ j).flatP (τ j).flatQ).2,
        (shape_eq_repDet (τ j)).2]
      rfl)
    (fun j i j' i' ⟨A, h⟩ k => cornerRatio_eq_of_smul (hv j) (hv j') A (hG j i j' i' A h) k)
    (fun j => (τ j).len) (fun j => (τ j).len_comm)
    (fun j a b h => ((τ j).exp_len a b h).trans (repDet_sq (v j) a b).symm)
    (fun j => rfl) (fun j => rfl)
    (fun j i j' i' ⟨A, h⟩ k k' hk => by
      have e : areaSq (v j' (i'.succAbove k)) (v j' (i'.succAbove k')) =
          areaSq (v j (i.succAbove k)) (v j (i.succAbove k')) := by
        rw [← hG j i j' i' A h k, ← hG j i j' i' A h k', areaSq_smul]
      simp only [τ, Simplex.ofVertices,
        if_neg (fun h' => hk (Fin.succAbove_right_injective h')), e])
  refine ⟨c, g, hg₂, fun j i j' i' A h k => ?_, fun j i j' i' A h => hg j i j' i' ⟨A, h⟩⟩
  have := hc j i j' i' ⟨A, h⟩ k
  rwa [← (τ j).flatFst_flatP, ← (τ j').flatFst_flatP, ← (τ j).flatSnd_flatQ, ← (τ j').flatSnd_flatQ,
    hτz, hτz] at this

end StrongFlattening

end
