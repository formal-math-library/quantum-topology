import Canon.Lemmas.BMW.BaseChange
import Canon.Lemmas.BMW.BrauerGram
import Canon.Lemmas.BMW.BrauerPoint
import Canon.Lemmas.BMW.GenericFreeness
import Canon.Lemmas.BMW.KauffmanTrace
import Canon.Lemmas.LinkPoly.KauffmanExistence
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Birman–Murakami–Wenzl algebra at generic parameters

Let `F` be a field that contains the complex numbers and let the parameters `a`, `z` be
algebraically independent over `ℂ`. Then the `1 · 3 · 5 ⋯ (2 n - 1)` normal words of
`Canon.Lemmas.BMW.NormalWords` are a basis of the Birman–Murakami–Wenzl algebra on `n` strands,
and every Markov form on it is nondegenerate. The same holds over a domain that contains `ℂ`.

The proof specializes the Gram matrix of the normal words for a Markov form to the Brauer point
`a² = -1`, `z = 0`, `δ = -N` (`BMWAlgebraB.exists_brauerPoint`), where the model on the functions
of labellings has a trace form with nonzero Gram determinant (`BMWAlgebraB.Brauer.exists_model`);
the values of a Markov form on words lie in the local ring of the point and specialize to the
values of the trace of the model (`BMWAlgebraB.IsFamily.det_map_normalWord_mul_ne_zero`).

## Main results

* `BMWAlgebraB.IsMarkovFamily.delta_smul_apply_mul_gSeq_mul`, `…_eSeq_mul`: the Markov property
  of a Markov family inside one algebra of the tower, `δ τ (x g_t y) = a τ (x y)` and
  `δ τ (x e_t y) = τ (x y)` for `x`, `y` in the subalgebra of the first `t` letters;
  `BMWAlgebraB.exists_markov_form`: such a form exists over every field with `δ ≠ 0`.
* `BMWAlgebraB.det_map_normalWord_mul_ne_zero_of_markov`: the Gram determinant of a Markov form at
  algebraically independent parameters is not zero.
* `BMWAlgebraB.linearIndependent_normalWord_of_algebraicIndependent`,
  `BMWAlgebraB.finrank_eq_of_algebraicIndependent`: the normal words are linearly independent and
  the dimension is `1 · 3 · 5 ⋯ (2 n - 1)`.
* `BMWAlgebraB.eq_zero_of_markov_mul_eq_zero`: a Markov form is nondegenerate.
* `BMWAlgebraB.linearIndependent_normalWord_of_isDomain`,
  `BMWAlgebraB.mapRingHom_injective_of_isDomain`,
  `BMWAlgebraB.eq_zero_of_trace_mul_eq_zero_of_isDomain`: the same over a domain containing `ℂ`,
  for a linear form with the Markov rules written without the inverse of the loop value.
* `BMWAlgebraB.linearIndependent_normalWord`, `BMWAlgebraB.normalBasis`, `BMWAlgebraB.free`,
  `BMWAlgebraB.finrank_eq`: over every commutative ring and for all invertible parameters the
  normal words are a basis, so the algebra on `n` strands is free of rank
  `1 · 3 · 5 ⋯ (2 n - 1)` (the theorem of Morton and Wassermann). First for algebras over `ℂ`
  (`BMWAlgebraB.linearIndependent_normalWord_of_algebra`): the ring of Laurent polynomials in two
  variables over `ℂ` is a domain with algebraically independent parameters, and every pair of
  units is a specialization of its two variables. Then for all rings: the ring of Laurent
  polynomials over the integers embeds into the one over `ℂ`, so its normal words are
  independent as well (`BMWAlgebraB.linearIndependent_normalWord_of_injective`), and every pair
  of units of a commutative ring is a specialization of its two variables
  (`BMWAlgebraB.exists_ringHom_of_units`).
-/

namespace BMWAlgebraB

section Bridge

variable {R : Type*} [CommRing R] (a z : Rˣ)

/-- The subalgebra of the first `t` letters of the algebra on `n` strands lies in the image of
the algebra on `t + 1` strands. -/
theorem exists_incl_eq_of_mem_initialSub {n t : ℕ} (h : t + 1 ≤ n) {x : BMWAlgebraB R a z n}
    (hx : x ∈ initialSub R (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t) :
    ∃ x' : BMWAlgebraB R a z (t + 1), incl a z h x' = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, hx⟩ := hx
    have hin : i < n - 1 := by omega
    rcases hx with rfl | rfl | rfl
    · refine ⟨(g a z (⟨i, by omega⟩ : Fin (t + 1 - 1)) : BMWAlgebraB R a z (t + 1)), ?_⟩
      rw [incl_g, gSeq, dif_pos hin]
      rfl
    · refine ⟨(((g a z (⟨i, by omega⟩ : Fin (t + 1 - 1)))⁻¹ : (BMWAlgebraB R a z (t + 1))ˣ) :
        BMWAlgebraB R a z (t + 1)), ?_⟩
      rw [incl_g_inv, gInvSeq, dif_pos hin]
      rfl
    · refine ⟨e a z (⟨i, by omega⟩ : Fin (t + 1 - 1)), ?_⟩
      rw [incl_e, eSeq, dif_pos hin]
      rfl
  | algebraMap r => exact ⟨algebraMap R _ r, AlgHom.commutes _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' * y', map_mul _ _ _⟩

variable {a z}

/-- A Markov family is compatible with all the standard maps of the tower. -/
theorem IsMarkovFamily.apply_incl {M : Type*} [CommRing M] [Algebra R M]
    {τ : ∀ n, BMWAlgebraB R a z n →ₗ[R] M} (hτ : IsMarkovFamily a z τ) {m n : ℕ} (h : m ≤ n)
    (x : BMWAlgebraB R a z m) : τ n (incl a z h x) = τ m x := by
  induction n, h using Nat.le_induction with
  | base =>
    have h0 : incl a z (le_refl m) = AlgHom.id R (BMWAlgebraB R a z m) :=
      algHom_ext a z (fun i => incl_g a z _ i) fun i => incl_e a z _ i
    rw [h0, AlgHom.id_apply]
  | succ n h ih =>
    rw [← incl_incl a z h (Nat.le_succ n), hτ.tower, ih]

/-- The value of a Markov family at `1`. -/
theorem IsMarkovFamily.apply_one {M : Type*} [CommRing M] [Algebra R M]
    {τ : ∀ n, BMWAlgebraB R a z n →ₗ[R] M} (hτ : IsMarkovFamily a z τ) (n : ℕ) : τ n 1 = 1 := by
  rcases n with _ | n
  · rw [← hτ.tower 0 1, map_one, hτ.one]
  · rw [← map_one (incl a z (Nat.succ_le_succ (Nat.zero_le n))), hτ.apply_incl, hτ.one]

/-- The Markov property inside one algebra of the tower, for a crossing: for `x`, `y` in the
subalgebra of the first `t` letters, `δ τ (x g_t y) = a τ (x y)`. -/
theorem IsMarkovFamily.delta_smul_apply_mul_gSeq_mul {M : Type*} [CommRing M] [Algebra R M]
    {τ : ∀ n, BMWAlgebraB R a z n →ₗ[R] M} (hτ : IsMarkovFamily a z τ) {n t : ℕ}
    (ht : t < n - 1) {x y : BMWAlgebraB R a z n}
    (hx : x ∈ initialSub R (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t)
    (hy : y ∈ initialSub R (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t) :
    delta a z • τ n (x * gSeq a z n t * y) = (a : R) • τ n (x * y) := by
  have h1 : t + 1 ≤ n := by omega
  have h2 : t + 2 ≤ n := by omega
  obtain ⟨x', rfl⟩ := exists_incl_eq_of_mem_initialSub a z h1 hx
  obtain ⟨y', rfl⟩ := exists_incl_eq_of_mem_initialSub a z h1 hy
  have hg : gSeq a z n t = incl a z h2
      ((g a z (Fin.last t) : (BMWAlgebraB R a z (t + 2))ˣ) : BMWAlgebraB R a z (t + 2)) := by
    rw [incl_g, gSeq, dif_pos ht]
    rfl
  have hL : τ n (incl a z h1 x' * gSeq a z n t * incl a z h1 y') =
      τ (t + 2) (incl a z (Nat.le_succ (t + 1)) (y' * x') *
        ((g a z (Fin.last t) : (BMWAlgebraB R a z (t + 2))ˣ) : BMWAlgebraB R a z (t + 2))) := by
    rw [hg, ← incl_incl a z (Nat.le_succ (t + 1)) h2 x',
      ← incl_incl a z (Nat.le_succ (t + 1)) h2 y', ← map_mul, ← map_mul, hτ.apply_incl,
      hτ.comm, ← mul_assoc, ← map_mul]
  have hR : τ n (incl a z h1 x' * incl a z h1 y') = τ (t + 1) (x' * y') := by
    rw [← map_mul, hτ.apply_incl]
  rw [hL, hR, hτ.mul_g, hτ.comm]

/-- The Markov property inside one algebra of the tower, for a cup–cap: for `x`, `y` in the
subalgebra of the first `t` letters, `δ τ (x e_t y) = τ (x y)`. -/
theorem IsMarkovFamily.delta_smul_apply_mul_eSeq_mul {M : Type*} [CommRing M] [Algebra R M]
    {τ : ∀ n, BMWAlgebraB R a z n →ₗ[R] M} (hτ : IsMarkovFamily a z τ) {n t : ℕ}
    (ht : t < n - 1) {x y : BMWAlgebraB R a z n}
    (hx : x ∈ initialSub R (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t)
    (hy : y ∈ initialSub R (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t) :
    delta a z • τ n (x * eSeq a z n t * y) = τ n (x * y) := by
  have h1 : t + 1 ≤ n := by omega
  have h2 : t + 2 ≤ n := by omega
  obtain ⟨x', rfl⟩ := exists_incl_eq_of_mem_initialSub a z h1 hx
  obtain ⟨y', rfl⟩ := exists_incl_eq_of_mem_initialSub a z h1 hy
  have he : eSeq a z n t = incl a z h2 (e a z (Fin.last t) : BMWAlgebraB R a z (t + 2)) := by
    rw [incl_e, eSeq, dif_pos ht]
    rfl
  have hL : τ n (incl a z h1 x' * eSeq a z n t * incl a z h1 y') =
      τ (t + 2) (incl a z (Nat.le_succ (t + 1)) (y' * x') *
        (e a z (Fin.last t) : BMWAlgebraB R a z (t + 2))) := by
    rw [he, ← incl_incl a z (Nat.le_succ (t + 1)) h2 x',
      ← incl_incl a z (Nat.le_succ (t + 1)) h2 y', ← map_mul, ← map_mul, hτ.apply_incl,
      hτ.comm, ← mul_assoc, ← map_mul]
  have hR : τ n (incl a z h1 x' * incl a z h1 y') = τ (t + 1) (x' * y') := by
    rw [← map_mul, hτ.apply_incl]
  rw [hL, hR, hτ.mul_e, hτ.comm]

end Bridge

open Matrix

section Generic

variable {F : Type*} [Field F] [Algebra ℂ F] (a z : Fˣ)

/-- The Gram determinant of a Markov form at generic parameters. -/
theorem det_map_normalWord_mul_ne_zero_of_markov
    (hgen : AlgebraicIndependent ℂ ![(a : F), (z : F)]) (n : ℕ)
    (T : BMWAlgebraB F a z n →ₗ[F] F) (h1 : T 1 = 1)
    (hg : ∀ t, t < n - 1 → ∀ x ∈ initialSub F (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
      ∀ y ∈ initialSub F (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
        T (x * gSeq a z n t * y) = (a : F) * (delta a z)⁻¹ * T (x * y))
    (he : ∀ t, t < n - 1 → ∀ x ∈ initialSub F (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
      ∀ y ∈ initialSub F (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
        T (x * eSeq a z n t * y) = (delta a z)⁻¹ * T (x * y)) :
    (Matrix.of fun i j : NormalIndex (n - 1) =>
      T (normalWord (gSeq a z n) (gInvSeq a z n) (eSeq a z n) (n - 1) i *
        normalWord (gSeq a z n) (gInvSeq a z n) (eSeq a z n) (n - 1) j)).det ≠ 0 := by
  obtain ⟨K, π, ha, hz, hd, ha', hd', hπa, hπz, hπd⟩ :=
    exists_brauerPoint a z hgen Complex.I Complex.I_mul_I (max (n - 1 + 1) 2)
      (le_max_right _ _)
  have hN0 : ((max (n - 1 + 1) 2 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _)))
  let aK : Kˣ := ⟨⟨a, ha⟩, ⟨((a⁻¹ : Fˣ) : F), ha'⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  have hδ0 : delta a z ≠ 0 := by
    intro h0
    have h : (⟨delta a z, hd⟩ : K) = 0 := Subtype.ext h0
    rw [h, map_zero] at hπd
    exact hN0 (neg_eq_zero.1 hπd.symm)
  have hδK : (⟨delta a z, hd⟩ : K) * ⟨(delta a z)⁻¹, hd'⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ hδ0)
  have hπδ' : π ⟨(delta a z)⁻¹, hd'⟩ = (-((max (n - 1 + 1) 2 : ℕ) : ℂ))⁻¹ := by
    have h := congrArg π hδK
    rw [map_mul, map_one, hπd] at h
    exact eq_inv_of_mul_eq_one_right h
  obtain ⟨G', H', E', T', hF', hT'1, hg', he', hdet⟩ :=
    Brauer.exists_model (n - 1) (max (n - 1 + 1) 2) (le_max_left _ _)
      (Units.map (π : K →* ℂ) aK)
      (by
        rw [Units.coe_map]
        change π ⟨a, ha⟩ * π ⟨a, ha⟩ = -1
        rw [hπa, Complex.I_mul_I])
  let _ : Algebra K ℂ := (π : K →+* ℂ).toAlgebra
  have hFK : IsFamily aK (⟨z, hz⟩ : K) ⟨delta a z, hd⟩ (n - 1) (gSeq a z n) (gInvSeq a z n)
      (eSeq a z n) := (isFamily_seq a z n).of_tower K rfl rfl rfl
  have hF'K : IsFamily aK (⟨z, hz⟩ : K) ⟨delta a z, hd⟩ (n - 1) G' H' E' :=
    hF'.of_tower K rfl hπz hπd
  refine hFK.det_map_normalWord_mul_ne_zero hF'K T T' (aK * ⟨(delta a z)⁻¹, hd'⟩)
    ⟨(delta a z)⁻¹, hd'⟩ hg he ?_ ?_ h1 hT'1 Subtype.val_injective hdet
  · intro t ht x hx y hy
    rw [hg' t ht x hx y hy]
    congr 1
    change _ = π (aK * ⟨(delta a z)⁻¹, hd'⟩)
    rw [map_mul, hπδ', inv_neg, mul_neg]
    rfl
  · intro t ht x hx y hy
    rw [he' t ht x hx y hy]
    congr 1
    change _ = π ⟨(delta a z)⁻¹, hd'⟩
    rw [hπδ', inv_neg]

/-- For algebraically independent parameters the loop value is not zero. -/
theorem delta_ne_zero_of_algebraicIndependent
    (hgen : AlgebraicIndependent ℂ ![(a : F), (z : F)]) : delta a z ≠ 0 := by
  obtain ⟨K, π, ha, hz, hd, ha', hd', hπa, hπz, hπd⟩ :=
    exists_brauerPoint a z hgen Complex.I Complex.I_mul_I 2 le_rfl
  intro h0
  have h : (⟨delta a z, hd⟩ : K) = 0 := Subtype.ext h0
  rw [h, map_zero] at hπd
  have h2 : ((2 : ℕ) : ℂ) = 0 := neg_eq_zero.1 hπd.symm
  exact two_ne_zero (by exact_mod_cast h2)

end Generic

section Gram

variable {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- If the Gram matrix of a family of elements of an algebra for a linear form has a nonzero
determinant, a combination of the family that the form cannot tell from zero after
multiplication by the members of the family has zero coefficients. -/
theorem eq_zero_of_det_gram_ne_zero (T : A →ₗ[F] F) (v : ι → A)
    (hdet : (Matrix.of fun i j => T (v i * v j)).det ≠ 0) (d : ι → F)
    (h : ∀ j, T ((∑ i, d i • v i) * v j) = 0) : d = 0 := by
  refine Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun j => ?_)
  rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← h j, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, Matrix.of_apply]

end Gram

section Consequences

variable {F : Type*} [Field F] [Algebra ℂ F] (a z : Fˣ)

/-- At algebraically independent parameters the normal words are linearly independent as soon
as the algebra carries a Markov form. -/
theorem linearIndependent_normalWord_of_markov
    (hgen : AlgebraicIndependent ℂ ![(a : F), (z : F)]) (n : ℕ)
    (T : BMWAlgebraB F a z n →ₗ[F] F) (h1 : T 1 = 1)
    (hg : ∀ t, t < n - 1 → ∀ x ∈ initialSub F (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
      ∀ y ∈ initialSub F (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
        T (x * gSeq a z n t * y) = (a : F) * (delta a z)⁻¹ * T (x * y))
    (he : ∀ t, t < n - 1 → ∀ x ∈ initialSub F (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
      ∀ y ∈ initialSub F (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
        T (x * eSeq a z n t * y) = (delta a z)⁻¹ * T (x * y)) :
    LinearIndependent F (normalWord (gSeq a z n) (gInvSeq a z n) (eSeq a z n) (n - 1)) := by
  refine Fintype.linearIndependent_iff.2 fun d hd i => ?_
  have h := eq_zero_of_det_gram_ne_zero T _
    (det_map_normalWord_mul_ne_zero_of_markov a z hgen n T h1 hg he) d
    (fun j => by rw [hd, zero_mul, map_zero])
  exact congrFun h i

/-- At algebraically independent parameters a Markov form is nondegenerate: an element whose
products with all elements are killed by the form is zero. -/
theorem eq_zero_of_markov_mul_eq_zero
    (hgen : AlgebraicIndependent ℂ ![(a : F), (z : F)]) (n : ℕ)
    (T : BMWAlgebraB F a z n →ₗ[F] F) (h1 : T 1 = 1)
    (hg : ∀ t, t < n - 1 → ∀ x ∈ initialSub F (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
      ∀ y ∈ initialSub F (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
        T (x * gSeq a z n t * y) = (a : F) * (delta a z)⁻¹ * T (x * y))
    (he : ∀ t, t < n - 1 → ∀ x ∈ initialSub F (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
      ∀ y ∈ initialSub F (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
        T (x * eSeq a z n t * y) = (delta a z)⁻¹ * T (x * y))
    {w : BMWAlgebraB F a z n} (hw : ∀ y, T (w * y) = 0) : w = 0 := by
  have hspan := (isFamily_seq a z n).mem_span_normalWord (n - 1) le_rfl w
    (mem_initialSub_seq a z n w)
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hspan
  have h := eq_zero_of_det_gram_ne_zero T _
    (det_map_normalWord_mul_ne_zero_of_markov a z hgen n T h1 hg he) d (fun j => hw _)
  rw [h]
  simp

end Consequences

section Existence

variable {K : Type*} [Field K] (a z : Kˣ)

/-- Over a field in which the loop value is not zero, the algebra on `n` strands carries a Markov
form: a linear form `T` with `T 1 = 1`, `T (x g_t y) = a δ⁻¹ T (x y)` and
`T (x e_t y) = δ⁻¹ T (x y)` for `x`, `y` in the subalgebra of the first `t` letters. It is the
Markov trace obtained from Kauffman's invariant of regular isotopy. -/
theorem exists_markov_form (hδ : delta a z ≠ 0) (n : ℕ) :
    ∃ T : BMWAlgebraB K a z n →ₗ[K] K, T 1 = 1 ∧
      (∀ t, t < n - 1 → ∀ x ∈ initialSub K (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
        ∀ y ∈ initialSub K (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
          T (x * gSeq a z n t * y) = (a : K) * (delta a z)⁻¹ * T (x * y)) ∧
      ∀ t, t < n - 1 → ∀ x ∈ initialSub K (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
        ∀ y ∈ initialSub K (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
          T (x * eSeq a z n t * y) = (delta a z)⁻¹ * T (x * y) := by
  obtain ⟨Λ, hΛ⟩ := LinkPoly.exists_isKauffmanLambda a (z : K) (delta a z)
    (by rw [mul_add, mul_one, mul_delta]; ring)
  obtain ⟨τ, hτ, -⟩ := exists_isMarkovFamily_of_isKauffmanLambda hδ hΛ
  refine ⟨τ n, hτ.apply_one n, fun t ht x hx y hy => ?_, fun t ht x hx y hy => ?_⟩
  · have h := hτ.delta_smul_apply_mul_gSeq_mul ht hx hy
    rw [smul_eq_mul, smul_eq_mul] at h
    calc τ n (x * gSeq a z n t * y)
        = (delta a z)⁻¹ * (delta a z * τ n (x * gSeq a z n t * y)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
      _ = (a : K) * (delta a z)⁻¹ * τ n (x * y) := by
          rw [h]
          ring
  · have h := hτ.delta_smul_apply_mul_eSeq_mul ht hx hy
    rw [smul_eq_mul] at h
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]

end Existence

section Main

/-- Over every commutative ring the normal words span the algebra on `n` strands. -/
theorem span_normalWord_eq_top {R : Type*} [CommRing R] (a z : Rˣ) (n : ℕ) :
    Submodule.span R
      (Set.range (normalWord (gSeq a z n) (gInvSeq a z n) (eSeq a z n) (n - 1))) = ⊤ :=
  eq_top_iff.2 fun x _ => (isFamily_seq a z n).mem_span_normalWord (n - 1) le_rfl x
    (mem_initialSub_seq a z n x)

/-- The number of normal words of the algebra on `n` strands is `1 · 3 · 5 ⋯ (2 n - 1)`. -/
theorem card_normalIndex_pred (n : ℕ) :
    Fintype.card (NormalIndex (n - 1)) = Nat.doubleFactorial (2 * n - 1) := by
  rcases n with _ | n
  · rfl
  · rw [Nat.add_sub_cancel, card_normalIndex, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

/-- A ring homomorphism of the base rings carries the sequence of the crossing generators to the
sequence of the crossing generators. -/
theorem mapRingHom_gSeq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a z : Rˣ)
    (n j : ℕ) : mapRingHom f a z n (gSeq a z n j) =
      gSeq (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n j := by
  by_cases h : j < n - 1
  · simp [gSeq, h]
  · simp [gSeq, h]

/-- A ring homomorphism of the base rings carries the sequence of the inverse crossing
generators to the sequence of the inverse crossing generators. -/
theorem mapRingHom_gInvSeq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a z : Rˣ)
    (n j : ℕ) : mapRingHom f a z n (gInvSeq a z n j) =
      gInvSeq (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n j := by
  by_cases h : j < n - 1
  · simp [gInvSeq, h]
  · simp [gInvSeq, h]

/-- A ring homomorphism of the base rings carries the sequence of the cup–cap generators to the
sequence of the cup–cap generators. -/
theorem mapRingHom_eSeq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a z : Rˣ)
    (n j : ℕ) : mapRingHom f a z n (eSeq a z n j) =
      eSeq (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n j := by
  by_cases h : j < n - 1
  · simp [eSeq, h]
  · simp [eSeq, h]

/-- A ring homomorphism of the base rings carries the normal words to the normal words. -/
theorem mapRingHom_normalWord {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a z : Rˣ) (n t : ℕ) (i : NormalIndex t) :
    mapRingHom f a z n (normalWord (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t i) =
      normalWord (gSeq (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n)
        (gInvSeq (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n)
        (eSeq (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n) t i := by
  rw [map_normalWord]
  congr 1
  · exact funext fun j => mapRingHom_gSeq f a z n j
  · exact funext fun j => mapRingHom_gInvSeq f a z n j
  · exact funext fun j => mapRingHom_eSeq f a z n j

/-- A ring homomorphism of the base rings carries the subalgebra of the first `t` letters into
the subalgebra of the first `t` letters. -/
theorem mapRingHom_mem_initialSub {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a z : Rˣ) (n : ℕ) {t : ℕ} {x : BMWAlgebraB R a z n}
    (hx : x ∈ initialSub R (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t) :
    mapRingHom f a z n x ∈
      initialSub S (gSeq (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n)
        (gInvSeq (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n)
        (eSeq (Units.map (f : R →* S) a) (Units.map (f : R →* S) z) n) t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, hx⟩ := hx
    refine letter_mem_initialSub hi ?_
    rcases hx with rfl | rfl | rfl
    · exact Or.inl (mapRingHom_gSeq f a z n i)
    · exact Or.inr (Or.inl (mapRingHom_gInvSeq f a z n i))
    · exact Or.inr (Or.inr (mapRingHom_eSeq f a z n i))
  | algebraMap r =>
    rw [mapRingHom_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

variable {F : Type*} [Field F] [Algebra ℂ F] (a z : Fˣ)

/-- Over a field, at parameters that are algebraically independent over the complex numbers,
the normal words of the Birman–Murakami–Wenzl algebra on `n` strands are linearly
independent. -/
theorem linearIndependent_normalWord_of_algebraicIndependent
    (hgen : AlgebraicIndependent ℂ ![(a : F), (z : F)]) (n : ℕ) :
    LinearIndependent F (normalWord (gSeq a z n) (gInvSeq a z n) (eSeq a z n) (n - 1)) := by
  obtain ⟨T, h1, hg, he⟩ :=
    exists_markov_form a z (delta_ne_zero_of_algebraicIndependent a z hgen) n
  exact linearIndependent_normalWord_of_markov a z hgen n T h1 hg he

/-- Over a field, at parameters that are algebraically independent over the complex numbers,
the Birman–Murakami–Wenzl algebra on `n` strands has dimension `1 · 3 · 5 ⋯ (2 n - 1)`. -/
theorem finrank_eq_of_algebraicIndependent
    (hgen : AlgebraicIndependent ℂ ![(a : F), (z : F)]) (n : ℕ) :
    Module.finrank F (BMWAlgebraB F a z n) = Nat.doubleFactorial (2 * n - 1) := by
  have b := Module.Basis.mk (linearIndependent_normalWord_of_algebraicIndependent a z hgen n)
    (span_normalWord_eq_top a z n).ge
  rw [Module.finrank_eq_card_basis b, card_normalIndex_pred]

end Main

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R] (a z : Rˣ)

/-- Over a domain that contains the complex numbers, at algebraically independent parameters,
the normal words of the Birman–Murakami–Wenzl algebra on `n` strands are linearly
independent. -/
theorem linearIndependent_normalWord_of_isDomain
    (hgen : AlgebraicIndependent ℂ ![(a : R), (z : R)]) (n : ℕ) :
    LinearIndependent R (normalWord (gSeq a z n) (gInvSeq a z n) (eSeq a z n) (n - 1)) := by
  let f : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hinj : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have hgenF : AlgebraicIndependent ℂ
      ![((Units.map (f : R →* FractionRing R) a : (FractionRing R)ˣ) : FractionRing R),
        ((Units.map (f : R →* FractionRing R) z : (FractionRing R)ˣ) : FractionRing R)] := by
    have h := hgen.map' (f := IsScalarTower.toAlgHom ℂ R (FractionRing R)) hinj
    have h2 : (IsScalarTower.toAlgHom ℂ R (FractionRing R)) ∘ ![(a : R), (z : R)] =
        ![((Units.map (f : R →* FractionRing R) a : (FractionRing R)ˣ) : FractionRing R),
          ((Units.map (f : R →* FractionRing R) z : (FractionRing R)ˣ) : FractionRing R)] := by
      funext i
      fin_cases i <;> rfl
    rwa [h2] at h
  have hF := linearIndependent_normalWord_of_algebraicIndependent _ _ hgenF n
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  have h := congrArg (mapRingHom f a z n) hc
  rw [map_sum, map_zero] at h
  simp_rw [mapRingHom_smul, mapRingHom_normalWord] at h
  exact hinj (by rw [Fintype.linearIndependent_iff.1 hF (fun i => f (c i)) h i, map_zero])

/-- Over a domain that contains the complex numbers, at algebraically independent parameters,
the Birman–Murakami–Wenzl algebra on `n` strands embeds into the one over the field of
fractions. -/
theorem mapRingHom_injective_of_isDomain
    (hgen : AlgebraicIndependent ℂ ![(a : R), (z : R)]) (n : ℕ) :
    Function.Injective (mapRingHom (algebraMap R (FractionRing R)) a z n) := by
  let f : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hinj : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have hgenF : AlgebraicIndependent ℂ
      ![((Units.map (f : R →* FractionRing R) a : (FractionRing R)ˣ) : FractionRing R),
        ((Units.map (f : R →* FractionRing R) z : (FractionRing R)ˣ) : FractionRing R)] := by
    have h := hgen.map' (f := IsScalarTower.toAlgHom ℂ R (FractionRing R)) hinj
    have h2 : (IsScalarTower.toAlgHom ℂ R (FractionRing R)) ∘ ![(a : R), (z : R)] =
        ![((Units.map (f : R →* FractionRing R) a : (FractionRing R)ˣ) : FractionRing R),
          ((Units.map (f : R →* FractionRing R) z : (FractionRing R)ˣ) : FractionRing R)] := by
      funext i
      fin_cases i <;> rfl
    rwa [h2] at h
  have hF := linearIndependent_normalWord_of_algebraicIndependent _ _ hgenF n
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1
    ((span_normalWord_eq_top a z n).ge (Submodule.mem_top (x := w)))
  rw [map_sum] at hw
  simp_rw [mapRingHom_smul, mapRingHom_normalWord] at hw
  have hc : ∀ i, c i = 0 := fun i =>
    hinj (by rw [Fintype.linearIndependent_iff.1 hF (fun i => f (c i)) hw i, map_zero])
  simp [hc]

/-- Nondegeneracy of a Markov form over a domain. Let `R` be a domain that contains the complex
numbers, `a`, `z` algebraically independent units and `Tr` a linear form on the
Birman–Murakami–Wenzl algebra on `n` strands with `Tr 1 ≠ 0` that satisfies the Markov rules
`δ Tr (x g_t y) = a Tr (x y)` and `δ Tr (x e_t y) = Tr (x y)` for `x`, `y` in the subalgebra of
the first `t` letters. Then an element `w` with `Tr (w y) = 0` for all `y` is zero. -/
theorem eq_zero_of_trace_mul_eq_zero_of_isDomain
    (hgen : AlgebraicIndependent ℂ ![(a : R), (z : R)]) (n : ℕ)
    (Tr : BMWAlgebraB R a z n →ₗ[R] R) (h1 : Tr 1 ≠ 0)
    (hg : ∀ t, t < n - 1 → ∀ x ∈ initialSub R (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
      ∀ y ∈ initialSub R (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
        delta a z * Tr (x * gSeq a z n t * y) = (a : R) * Tr (x * y))
    (he : ∀ t, t < n - 1 → ∀ x ∈ initialSub R (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
      ∀ y ∈ initialSub R (gSeq a z n) (gInvSeq a z n) (eSeq a z n) t,
        delta a z * Tr (x * eSeq a z n t * y) = Tr (x * y))
    {w : BMWAlgebraB R a z n} (hw : ∀ y, Tr (w * y) = 0) : w = 0 := by
  let f : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hinj : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have hgenF : AlgebraicIndependent ℂ
      ![((Units.map (f : R →* FractionRing R) a : (FractionRing R)ˣ) : FractionRing R),
        ((Units.map (f : R →* FractionRing R) z : (FractionRing R)ˣ) : FractionRing R)] := by
    have h := hgen.map' (f := IsScalarTower.toAlgHom ℂ R (FractionRing R)) hinj
    have h2 : (IsScalarTower.toAlgHom ℂ R (FractionRing R)) ∘ ![(a : R), (z : R)] =
        ![((Units.map (f : R →* FractionRing R) a : (FractionRing R)ˣ) : FractionRing R),
          ((Units.map (f : R →* FractionRing R) z : (FractionRing R)ˣ) : FractionRing R)] := by
      funext i
      fin_cases i <;> rfl
    rwa [h2] at h
  have hδF := delta_ne_zero_of_algebraicIndependent _ _ hgenF
  have hδ : f (delta a z) = delta (Units.map (f : R →* FractionRing R) a)
      (Units.map (f : R →* FractionRing R) z) := map_delta f a z
  obtain ⟨T, hT1, hTg, hTe⟩ := exists_markov_form _ _ hδF n
  have hc : f (Tr 1) ≠ 0 := fun h => h1 (hinj (by rw [h, map_zero]))
  -- the two forms with values in the field of fractions
  let U₁ : BMWAlgebraB R a z n →ₗ[R] FractionRing R :=
    { toFun := fun w => T (mapRingHom f a z n w)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by
        rw [mapRingHom_smul, map_smul, RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
  let U₂ : BMWAlgebraB R a z n →ₗ[R] FractionRing R :=
    (f (Tr 1))⁻¹ • (Algebra.linearMap R (FractionRing R) ∘ₗ Tr)
  have hU₁ : ∀ w, U₁ w = T (mapRingHom f a z n w) := fun w => rfl
  have hU₂ : ∀ w, U₂ w = (f (Tr 1))⁻¹ * f (Tr w) := fun w => rfl
  have hD : ∀ w, U₁ w = U₂ w := by
    intro w
    have h := (isFamily_seq a z n).map_mem_of_forall_mem (U₁ - U₂) ⊥ ?_ ?_ ?_ (n - 1) le_rfl w
      (mem_initialSub_seq a z n w)
    · rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at h
      exact h
    · intro t ht x hx y hy hxy
      rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at hxy ⊢
      have e₁ : f (delta a z) * U₁ (x * gSeq a z n t * y) =
          f (a : R) * U₁ (x * y) := by
        have hm : mapRingHom f a z n (x * gSeq a z n t * y) =
            mapRingHom f a z n x * gSeq (Units.map (f : R →* FractionRing R) a)
              (Units.map (f : R →* FractionRing R) z) n t * mapRingHom f a z n y := by
          rw [map_mul, map_mul, mapRingHom_gSeq]
        rw [hU₁, hU₁, hm, hTg t ht _ (mapRingHom_mem_initialSub f a z n hx) _
            (mapRingHom_mem_initialSub f a z n hy), hδ, ← map_mul, ← mul_assoc, ← mul_assoc,
          mul_comm (delta _ _), mul_assoc _ (delta _ _), mul_inv_cancel₀ hδF, mul_one]
        rfl
      have e₂ : f (delta a z) * U₂ (x * gSeq a z n t * y) =
          f (a : R) * U₂ (x * y) := by
        rw [hU₂, hU₂, mul_left_comm, ← map_mul, hg t ht x hx y hy, map_mul, mul_left_comm]
      have h3 : f (delta a z) * U₁ (x * gSeq a z n t * y) =
          f (delta a z) * U₂ (x * gSeq a z n t * y) := by rw [e₁, e₂, hxy]
      exact mul_left_cancel₀ (by rw [hδ]; exact hδF) h3
    · intro t ht x hx y hy hxy
      rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at hxy ⊢
      have e₁ : f (delta a z) * U₁ (x * eSeq a z n t * y) = U₁ (x * y) := by
        have hm : mapRingHom f a z n (x * eSeq a z n t * y) =
            mapRingHom f a z n x * eSeq (Units.map (f : R →* FractionRing R) a)
              (Units.map (f : R →* FractionRing R) z) n t * mapRingHom f a z n y := by
          rw [map_mul, map_mul, mapRingHom_eSeq]
        rw [hU₁, hU₁, hm, hTe t ht _ (mapRingHom_mem_initialSub f a z n hx) _
            (mapRingHom_mem_initialSub f a z n hy), hδ, ← map_mul, ← mul_assoc,
          mul_inv_cancel₀ hδF, one_mul]
      have e₂ : f (delta a z) * U₂ (x * eSeq a z n t * y) = U₂ (x * y) := by
        rw [hU₂, hU₂, mul_left_comm, ← map_mul, he t ht x hx y hy]
      have h3 : f (delta a z) * U₁ (x * eSeq a z n t * y) =
          f (delta a z) * U₂ (x * eSeq a z n t * y) := by rw [e₁, e₂, hxy]
      exact mul_left_cancel₀ (by rw [hδ]; exact hδF) h3
    · rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero, hU₁, hU₂, map_one, hT1,
        inv_mul_cancel₀ hc]
  -- the image of `w` is killed by the Markov form of the field of fractions
  have hwF : ∀ y', T (mapRingHom f a z n w * y') = 0 := by
    intro y'
    have hy' := (span_normalWord_eq_top (Units.map (f : R →* FractionRing R) a)
      (Units.map (f : R →* FractionRing R) z) n).ge (Submodule.mem_top (x := y'))
    induction hy' using Submodule.span_induction with
    | mem y' hy' =>
      obtain ⟨j, rfl⟩ := hy'
      rw [← mapRingHom_normalWord, ← map_mul, ← hU₁, hD, hU₂, hw, map_zero, mul_zero]
    | zero => rw [mul_zero, map_zero]
    | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [mul_smul_comm, map_smul, hx, smul_zero]
  exact mapRingHom_injective_of_isDomain a z hgen n
    (by rw [eq_zero_of_markov_mul_eq_zero _ _ hgenF n T hT1 hTg hTe hwF, map_zero])

end Domain

section GenericRing

/-- The two units of the ring of Laurent polynomials in two variables over the complex numbers
are algebraically independent. -/
theorem algebraicIndependent_genericRing :
    AlgebraicIndependent ℂ ![(genericA : GenericRing), (genericX : GenericRing)] := by
  have h := algebraicIndependent_generic (FractionRing GenericRing)
  refine AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℂ GenericRing
    (FractionRing GenericRing)) ?_
  have h2 : (IsScalarTower.toAlgHom ℂ GenericRing (FractionRing GenericRing)) ∘
      ![(genericA : GenericRing), (genericX : GenericRing)] =
        ![algebraMap GenericRing (FractionRing GenericRing) genericA,
          algebraMap GenericRing (FractionRing GenericRing) genericX] := by
    funext i
    fin_cases i <;> rfl
  rw [h2]
  exact h

end GenericRing

section Algebra

open MvPolynomial in
/-- Every pair of units of a commutative algebra over the complex numbers is the image of the
two variables under a ring homomorphism from the ring of Laurent polynomials in two
variables. -/
theorem exists_ringHom_genericRing {S : Type*} [CommRing S] [Algebra ℂ S] (a z : Sˣ) :
    ∃ φ : GenericRing →+* S, Units.map (φ : GenericRing →* S) genericA = a ∧
      Units.map (φ : GenericRing →* S) genericX = z := by
  have hg : ∀ y : Submonoid.powers (X 0 * X 1 : MvPolynomial (Fin 2) ℂ),
      IsUnit ((aeval ![(a : S), (z : S)] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] S).toRingHom y) := by
    rintro ⟨_, k, rfl⟩
    simpa using ((a * z).isUnit.pow k)
  refine ⟨IsLocalization.lift hg, Units.ext ?_, Units.ext ?_⟩
  · rw [Units.coe_map]
    change IsLocalization.lift hg (genericA : GenericRing) = a
    rw [coe_genericA, IsLocalization.lift_eq]
    simp
  · rw [Units.coe_map]
    change IsLocalization.lift hg (genericX : GenericRing) = z
    rw [coe_genericX, IsLocalization.lift_eq]
    simp

/-- Over every commutative algebra over the complex numbers, and for all invertible parameters,
the normal words of the Birman–Murakami–Wenzl algebra on `n` strands are linearly independent:
they are the images of the normal words over the ring of Laurent polynomials in two variables,
which form a basis there, and bases are carried to bases by a change of the base ring. -/
theorem linearIndependent_normalWord_of_algebra {S : Type*} [CommRing S] [Algebra ℂ S]
    (a z : Sˣ) (n : ℕ) :
    LinearIndependent S (normalWord (gSeq a z n) (gInvSeq a z n) (eSeq a z n) (n - 1)) := by
  obtain ⟨φ, rfl, rfl⟩ := exists_ringHom_genericRing a z
  obtain ⟨b', hb'⟩ := exists_basis_mapRingHom φ genericA genericX n
    (Module.Basis.mk
      (linearIndependent_normalWord_of_isDomain genericA genericX
        algebraicIndependent_genericRing n)
      (span_normalWord_eq_top genericA genericX n).ge)
  have h : ⇑b' = normalWord (gSeq (Units.map (φ : GenericRing →* S) genericA)
      (Units.map (φ : GenericRing →* S) genericX) n)
      (gInvSeq (Units.map (φ : GenericRing →* S) genericA)
        (Units.map (φ : GenericRing →* S) genericX) n)
      (eSeq (Units.map (φ : GenericRing →* S) genericA)
        (Units.map (φ : GenericRing →* S) genericX) n) (n - 1) :=
    funext fun i => by rw [hb', Module.Basis.mk_apply, mapRingHom_normalWord]
  rw [← h]
  exact b'.linearIndependent

/-- Linear independence of the normal words descends along an injective homomorphism of the
base rings into a commutative algebra over the complex numbers. -/
theorem linearIndependent_normalWord_of_injective {S₀ S : Type*} [CommRing S₀] [CommRing S]
    [Algebra ℂ S] (ι : S₀ →+* S) (hι : Function.Injective ι) (a z : S₀ˣ) (n : ℕ) :
    LinearIndependent S₀ (normalWord (gSeq a z n) (gInvSeq a z n) (eSeq a z n) (n - 1)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (mapRingHom ι a z n) hc
  rw [map_sum, map_zero] at h
  have h' : ∑ j, ι (c j) • normalWord (gSeq (Units.map (ι : S₀ →* S) a)
      (Units.map (ι : S₀ →* S) z) n) (gInvSeq (Units.map (ι : S₀ →* S) a)
      (Units.map (ι : S₀ →* S) z) n) (eSeq (Units.map (ι : S₀ →* S) a)
      (Units.map (ι : S₀ →* S) z) n) (n - 1) j = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mapRingHom_smul, mapRingHom_normalWord]
  have h0 := Fintype.linearIndependent_iff.1
    (linearIndependent_normalWord_of_algebra (Units.map (ι : S₀ →* S) a)
      (Units.map (ι : S₀ →* S) z) n)
    (fun j => ι (c j)) h' i
  exact hι (by rw [h0, map_zero])

open MvPolynomial in
/-- Every pair of units of a commutative ring is the image of the two variables under a ring
homomorphism from the ring `ℤ[a, a⁻¹, x, x⁻¹]` of Laurent polynomials over the integers, and
this ring embeds into the ring of Laurent polynomials over the complex numbers. -/
theorem exists_ringHom_of_units {S : Type*} [CommRing S] (a z : Sˣ) :
    ∃ (S₀ : Type) (_ : CommRing S₀) (a₀ z₀ : S₀ˣ) (ι : S₀ →+* GenericRing) (φ : S₀ →+* S),
      Function.Injective ι ∧ Units.map (φ : S₀ →* S) a₀ = a ∧
        Units.map (φ : S₀ →* S) z₀ = z := by
  have hne : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℤ)
      (Localization.Away (X 0 * X 1 : MvPolynomial (Fin 2) ℤ))) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  have hunit : IsUnit (algebraMap (MvPolynomial (Fin 2) ℤ)
      (Localization.Away (X 0 * X 1 : MvPolynomial (Fin 2) ℤ)) (X 0) *
      algebraMap (MvPolynomial (Fin 2) ℤ)
        (Localization.Away (X 0 * X 1 : MvPolynomial (Fin 2) ℤ)) (X 1)) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (X 0 * X 1)
  have hg : ∀ y : Submonoid.powers (X 0 * X 1 : MvPolynomial (Fin 2) ℤ),
      IsUnit (((algebraMap (MvPolynomial (Fin 2) ℂ) GenericRing).comp
        (MvPolynomial.map (Int.castRingHom ℂ))) y) := by
    rintro ⟨_, k, rfl⟩
    simpa using isUnit_algebraMap_X_zero_mul_X_one.pow k
  have hginj : Function.Injective ((algebraMap (MvPolynomial (Fin 2) ℂ) GenericRing).comp
      (MvPolynomial.map (Int.castRingHom ℂ))) :=
    algebraMap_genericRing_injective.comp
      (MvPolynomial.map_injective _ (Int.castRingHom ℂ).injective_int)
  have hf : ∀ y : Submonoid.powers (X 0 * X 1 : MvPolynomial (Fin 2) ℤ),
      IsUnit ((MvPolynomial.eval₂Hom (Int.castRingHom S) ![(a : S), (z : S)]) y) := by
    rintro ⟨_, k, rfl⟩
    simpa using ((a * z).isUnit.pow k)
  refine ⟨Localization.Away (X 0 * X 1 : MvPolynomial (Fin 2) ℤ), inferInstance,
    (isUnit_of_mul_isUnit_left hunit).unit, (isUnit_of_mul_isUnit_right hunit).unit,
    IsLocalization.lift hg, IsLocalization.lift hf, ?_, Units.ext ?_, Units.ext ?_⟩
  · rw [IsLocalization.lift_injective_iff]
    intro x y
    rw [hinj.eq_iff, hginj.eq_iff]
  · rw [Units.coe_map]
    change IsLocalization.lift hf (algebraMap (MvPolynomial (Fin 2) ℤ) _ (X 0)) = a
    rw [IsLocalization.lift_eq]
    simp
  · rw [Units.coe_map]
    change IsLocalization.lift hf (algebraMap (MvPolynomial (Fin 2) ℤ) _ (X 1)) = z
    rw [IsLocalization.lift_eq]
    simp

variable {S : Type*} [CommRing S] (a z : Sˣ)

/-- Over every commutative ring, and for all invertible parameters, the normal words of the
Birman–Murakami–Wenzl algebra on `n` strands are linearly independent: they are the images of
the normal words over the ring of Laurent polynomials in two variables over the integers, which
form a basis there because this ring embeds into a commutative algebra over the complex
numbers, and bases are carried to bases by a change of the base ring. -/
theorem linearIndependent_normalWord (n : ℕ) :
    LinearIndependent S (normalWord (gSeq a z n) (gInvSeq a z n) (eSeq a z n) (n - 1)) := by
  obtain ⟨S₀, _, a₀, z₀, ι, φ, hι, rfl, rfl⟩ := exists_ringHom_of_units a z
  obtain ⟨b', hb'⟩ := exists_basis_mapRingHom φ a₀ z₀ n
    (Module.Basis.mk (linearIndependent_normalWord_of_injective ι hι a₀ z₀ n)
      (span_normalWord_eq_top a₀ z₀ n).ge)
  have h : ⇑b' = normalWord (gSeq (Units.map (φ : S₀ →* S) a₀) (Units.map (φ : S₀ →* S) z₀) n)
      (gInvSeq (Units.map (φ : S₀ →* S) a₀) (Units.map (φ : S₀ →* S) z₀) n)
      (eSeq (Units.map (φ : S₀ →* S) a₀) (Units.map (φ : S₀ →* S) z₀) n) (n - 1) :=
    funext fun i => by rw [hb', Module.Basis.mk_apply, mapRingHom_normalWord]
  rw [← h]
  exact b'.linearIndependent

/-- The normal words as a basis of the Birman–Murakami–Wenzl algebra on `n` strands over a
commutative ring. -/
noncomputable def normalBasis (n : ℕ) :
    Module.Basis (NormalIndex (n - 1)) S (BMWAlgebraB S a z n) :=
  Module.Basis.mk (linearIndependent_normalWord a z n) (span_normalWord_eq_top a z n).ge

/-- The members of the basis of normal words are the normal words. -/
theorem normalBasis_apply (n : ℕ) (i : NormalIndex (n - 1)) :
    normalBasis a z n i = normalWord (gSeq a z n) (gInvSeq a z n) (eSeq a z n) (n - 1) i :=
  Module.Basis.mk_apply _ _ i

/-- Over every commutative ring, and for all invertible parameters, the Birman–Murakami–Wenzl
algebra on `n` strands is a free module. -/
theorem free (n : ℕ) : Module.Free S (BMWAlgebraB S a z n) :=
  Module.Free.of_basis (normalBasis a z n)

/-- Over every commutative ring that is not zero, and for all invertible parameters, the
Birman–Murakami–Wenzl algebra on `n` strands has rank `1 · 3 · 5 ⋯ (2 n - 1)`. -/
theorem finrank_eq [Nontrivial S] (n : ℕ) :
    Module.finrank S (BMWAlgebraB S a z n) = Nat.doubleFactorial (2 * n - 1) := by
  rw [Module.finrank_eq_card_basis (normalBasis a z n), card_normalIndex_pred]

end Algebra

end BMWAlgebraB
