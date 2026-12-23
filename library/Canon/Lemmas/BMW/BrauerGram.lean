import Canon.Lemmas.BMW.BrauerIndependence
import Canon.Lemmas.BMW.NormalWords
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The trace form of the model at the Brauer point

For the model of `Canon.Lemmas.BMW.BrauerModel` on the functions of the labellings of finitely
many sites:

* the trace satisfies the Markov rules for the letters of the model: for `x`, `y` in the
  subalgebra of the first `t` letters, `card Λ * tr (x * gOp t * y) = lam * tr (x * y)` and
  `card Λ * tr (x * eOp t * y) = - tr (x * y)`, because the elements of this subalgebra commute
  with the matrix units at the site `t + 1`
  (`BMWAlgebraB.Brauer.card_mul_trace_mul_gOp_mul`, `BMWAlgebraB.Brauer.card_mul_trace_mul_eOp_mul`);
* over the complex numbers the subalgebras of the first letters are closed under the adjoint
  `BMWAlgebraB.Brauer.adj` (the conjugate transpose of the matrix in the basis of the labellings),
  and `tr (adj x * x) = 0` only for `x = 0`;
* hence the Gram matrix of the normal words for a linear form that is definite for the adjoint
  has a nonzero determinant as soon as the normal words are linearly independent
  (`BMWAlgebraB.Brauer.det_map_normalWord_mul_ne_zero`);
* `BMWAlgebraB.Brauer.exists_model`: for `L + 1 ≤ N` sites and labels the normalised trace is a
  Markov form on a family with twist parameter `a₀`, `a₀² = -1`, skein parameter `0` and loop
  value `-N`, and the Gram matrix of the normal words for it has a nonzero determinant.
-/

namespace BMWAlgebraB

namespace Brauer

open Function

section Rules

variable {k : Type*} [CommRing k] {X Λ : Type*} [DecidableEq X] [Fintype Λ] [DecidableEq Λ]
  (site : ℕ → X) (lam : k) {L : ℕ}

/-- The elements of the subalgebra of the first `t` letters of the model commute with the matrix
units at the site `site (t + 1)`. -/
theorem commute_unitOp_of_mem_initialSub
    (hsite : ∀ i j, i ≤ L → j ≤ L → site i = site j → i = j) {t : ℕ} (ht : t < L)
    {w : Module.End k ((X → Λ) → k)}
    (hw : w ∈ initialSub k (gOp (Λ := Λ) site lam) (hOp site lam) (eOp site) t) (c d : Λ) :
    Commute w (unitOp k (site (t + 1)) c d) := by
  induction hw using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨i, hi, hw⟩ := hw
    have h1 : site (t + 1) ≠ site i := fun h => by
      have := hsite _ _ (by omega) (by omega) h
      omega
    have h2 : site (t + 1) ≠ site (i + 1) := fun h => by
      have := hsite _ _ (by omega) (by omega) h
      omega
    have hP : Commute (permOp k (Equiv.swap (site i) (site (i + 1))))
        (unitOp k (site (t + 1)) c d : Module.End k ((X → Λ) → k)) :=
      (unitOp_commute_permOp c d (Equiv.swap_apply_of_ne_of_ne h1 h2)).symm
    rcases hw with rfl | rfl | rfl
    · exact hP.smul_left lam
    · exact hP.smul_left (-lam)
    · exact Commute.neg_left (unitOp_commute_capOp (k := k) c d h1 h2).symm
  | algebraMap r => exact Algebra.commute_algebraMap_left r _
  | add x y _ _ hx hy => exact hx.add_left hy
  | mul x y _ _ hx hy => exact hx.mul_left hy

/-- The Markov property of the trace of the model for a crossing. -/
theorem card_mul_trace_mul_gOp_mul
    (hsite : ∀ i j, i ≤ L → j ≤ L → site i = site j → i = j) {t : ℕ} (ht : t < L)
    {x y : Module.End k ((X → Λ) → k)}
    (hx : x ∈ initialSub k (gOp (Λ := Λ) site lam) (hOp site lam) (eOp site) t)
    (hy : y ∈ initialSub k (gOp (Λ := Λ) site lam) (hOp site lam) (eOp site) t) :
    (Fintype.card Λ : k) * LinearMap.trace k _ (x * gOp site lam t * y) =
      lam * LinearMap.trace k _ (x * y) := by
  have hne : site t ≠ site (t + 1) := fun h => by
    have := hsite _ _ (by omega) (by omega) h
    omega
  have hw := card_smul_trace_mul
    (fun c d => commute_unitOp_of_mem_initialSub site lam hsite ht (mul_mem hy hx) c d)
    (permOp k (Equiv.swap (site t) (site (t + 1))))
  rw [sum_unitOp_mul_permOp_mul_unitOp hne, mul_one] at hw
  have h1 : LinearMap.trace k _ (x * gOp site lam t * y) =
      lam * LinearMap.trace k _ (y * x * permOp k (Equiv.swap (site t) (site (t + 1)))) := by
    rw [LinearMap.trace_mul_comm, ← mul_assoc, gOp, mul_smul_comm, map_smul, smul_eq_mul]
  rw [h1, mul_left_comm, hw, LinearMap.trace_mul_comm]

/-- The Markov property of the trace of the model for a cup–cap. -/
theorem card_mul_trace_mul_eOp_mul
    (hsite : ∀ i j, i ≤ L → j ≤ L → site i = site j → i = j) {t : ℕ} (ht : t < L)
    {x y : Module.End k ((X → Λ) → k)}
    (hx : x ∈ initialSub k (gOp (Λ := Λ) site lam) (hOp site lam) (eOp site) t)
    (hy : y ∈ initialSub k (gOp (Λ := Λ) site lam) (hOp site lam) (eOp site) t) :
    (Fintype.card Λ : k) * LinearMap.trace k _ (x * eOp site t * y) =
      -LinearMap.trace k _ (x * y) := by
  have hne : site t ≠ site (t + 1) := fun h => by
    have := hsite _ _ (by omega) (by omega) h
    omega
  have hw := card_smul_trace_mul
    (fun c d => commute_unitOp_of_mem_initialSub site lam hsite ht (mul_mem hy hx) c d)
    (capOp k (site t) (site (t + 1)))
  rw [sum_unitOp_mul_capOp_mul_unitOp hne, mul_one] at hw
  have h1 : LinearMap.trace k _ (x * eOp site t * y) =
      -LinearMap.trace k _ (y * x * capOp k (site t) (site (t + 1))) := by
    rw [LinearMap.trace_mul_comm, ← mul_assoc, eOp,
      mul_neg (y * x) (capOp k (site t) (site (t + 1))), map_neg]
  rw [h1, mul_neg, hw, LinearMap.trace_mul_comm]

end Rules

section Star

open scoped ComplexOrder

variable {X Λ : Type*} [DecidableEq X] [Fintype X] [Fintype Λ] [DecidableEq Λ]

/-- The adjoint of an operator on the functions of labellings: the operator whose matrix in the
basis of the labellings is the conjugate transpose of the matrix of the operator. -/
noncomputable def adj (w : Module.End ℂ ((X → Λ) → ℂ)) : Module.End ℂ ((X → Λ) → ℂ) :=
  Matrix.toLin' (LinearMap.toMatrix' w).conjTranspose

/-- The adjoint reverses products. -/
theorem adj_mul (x y : Module.End ℂ ((X → Λ) → ℂ)) : adj (x * y) = adj y * adj x := by
  rw [adj, adj, adj, LinearMap.toMatrix'_mul, Matrix.conjTranspose_mul, Matrix.toLin'_mul]
  rfl

/-- The adjoint is additive. -/
theorem adj_add (x y : Module.End ℂ ((X → Λ) → ℂ)) : adj (x + y) = adj x + adj y := by
  rw [adj, adj, adj, map_add, Matrix.conjTranspose_add, map_add]

/-- The adjoint is conjugate linear. -/
theorem adj_smul (r : ℂ) (x : Module.End ℂ ((X → Λ) → ℂ)) : adj (r • x) = star r • adj x := by
  rw [adj, adj, map_smul, Matrix.conjTranspose_smul, map_smul]

/-- The adjoint of the identity. -/
theorem adj_one : adj (1 : Module.End ℂ ((X → Λ) → ℂ)) = 1 := by
  rw [adj, LinearMap.toMatrix'_one, Matrix.conjTranspose_one, Matrix.toLin'_one]
  rfl

/-- The adjoint of the negative. -/
theorem adj_neg (x : Module.End ℂ ((X → Λ) → ℂ)) : adj (-x) = -adj x := by
  rw [adj, adj, map_neg, Matrix.conjTranspose_neg, map_neg]

/-- An operator whose product with its adjoint has trace zero is zero. -/
theorem eq_zero_of_trace_adj_mul_self {x : Module.End ℂ ((X → Λ) → ℂ)}
    (h : LinearMap.trace ℂ _ (adj x * x) = 0) : x = 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (X → Λ)),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_mul, adj, LinearMap.toMatrix'_toLin',
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at h
  exact LinearMap.toMatrix'.injective (by rw [h, map_zero])

/-- The adjoint of a permutation of the sites is the inverse permutation. -/
theorem adj_permOp (σ : Equiv.Perm X) :
    adj (permOp ℂ σ : Module.End ℂ ((X → Λ) → ℂ)) = permOp ℂ σ⁻¹ := by
  have h : (LinearMap.toMatrix' (permOp ℂ σ : Module.End ℂ ((X → Λ) → ℂ))).conjTranspose =
      LinearMap.toMatrix' (permOp ℂ σ⁻¹ : Module.End ℂ ((X → Λ) → ℂ)) := by
    ext f g
    rw [Matrix.conjTranspose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply,
      permOp_apply, permOp_apply]
    have hiff : g ∘ σ = f ↔ f ∘ (σ⁻¹ : Equiv.Perm X) = g := by
      constructor
      · rintro rfl
        funext x
        simp
      · rintro rfl
        funext x
        simp
    rw [Pi.single_apply, Pi.single_apply]
    by_cases hfg : g ∘ σ = f
    · rw [if_pos hfg, if_pos (hiff.1 hfg), star_one]
    · rw [if_neg hfg, if_neg fun h => hfg (hiff.2 h), star_zero]
  rw [adj, h, Matrix.toLin'_toMatrix']

/-- The matrix entries of a contraction–creation operator. -/
theorem toMatrix'_capOp_apply (p q : X) (f g : X → Λ) :
    LinearMap.toMatrix' (capOp ℂ p q : Module.End ℂ ((X → Λ) → ℂ)) f g =
      if f p = f q ∧ g p = g q ∧ ∀ x, x ≠ p → x ≠ q → f x = g x then 1 else 0 := by
  rw [LinearMap.toMatrix'_apply, capOp_apply]
  by_cases hf : f p = f q
  · rw [if_pos hf]
    by_cases hg : g p = g q ∧ ∀ x, x ≠ p → x ≠ q → f x = g x
    · rw [if_pos ⟨hf, hg⟩, Finset.sum_eq_single (g q)]
      · have : update (update f p (g q)) q (g q) = g := by
          funext x
          by_cases hxq : x = q
          · subst hxq
            simp
          · by_cases hxp : x = p
            · subst hxp
              simp [hxq, hg.1]
            · simp [hxq, hxp, hg.2 x hxp hxq]
        simp [this]
      · intro c _ hc
        have : update (update f p c) q c ≠ g := fun h => hc (by rw [← h]; simp)
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg fun h => hg h.2]
      refine Finset.sum_eq_zero fun c _ => ?_
      have : update (update f p c) q c ≠ g := by
        rintro rfl
        refine hg ⟨?_, fun x hxp hxq => ?_⟩
        · by_cases hpq : p = q
          · subst hpq
            rfl
          · simp [hpq]
        · simp [hxp, hxq]
      simp [this]
  · rw [if_neg hf, if_neg fun h => hf h.1]

/-- A contraction–creation operator is its own adjoint. -/
theorem adj_capOp (p q : X) :
    adj (capOp ℂ p q : Module.End ℂ ((X → Λ) → ℂ)) = capOp ℂ p q := by
  have h : (LinearMap.toMatrix' (capOp ℂ p q : Module.End ℂ ((X → Λ) → ℂ))).conjTranspose =
      LinearMap.toMatrix' (capOp ℂ p q : Module.End ℂ ((X → Λ) → ℂ)) := by
    ext f g
    rw [Matrix.conjTranspose_apply, toMatrix'_capOp_apply, toMatrix'_capOp_apply]
    have hiff : (g p = g q ∧ f p = f q ∧ ∀ x, x ≠ p → x ≠ q → g x = f x) ↔
        (f p = f q ∧ g p = g q ∧ ∀ x, x ≠ p → x ≠ q → f x = g x) :=
      ⟨fun h => ⟨h.2.1, h.1, fun x hp hq => (h.2.2 x hp hq).symm⟩,
        fun h => ⟨h.2.1, h.1, fun x hp hq => (h.2.2 x hp hq).symm⟩⟩
    by_cases hc : f p = f q ∧ g p = g q ∧ ∀ x, x ≠ p → x ≠ q → f x = g x
    · rw [if_pos hc, if_pos (hiff.2 hc), star_one]
    · rw [if_neg hc, if_neg fun h => hc (hiff.1 h), star_zero]
  rw [adj, h, Matrix.toLin'_toMatrix']

/-- A complex number with square `-1` is the negative of its conjugate. -/
theorem star_eq_neg_of_mul_self {lam : ℂ} (h : lam * lam = -1) : star lam = -lam := by
  have h2 : (lam - Complex.I) * (lam + Complex.I) = 0 := by
    have := Complex.I_mul_I
    linear_combination h - this
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rw [sub_eq_zero.1 h3]
    exact Complex.conj_I
  · rw [eq_neg_of_add_eq_zero_left h3, star_neg, neg_neg,
      show star Complex.I = -Complex.I from Complex.conj_I, neg_neg]

variable (site : ℕ → X) {lam : ℂ}

/-- The subalgebras of the first letters of the model are closed under the adjoint. -/
theorem adj_mem_initialSub (hlam : lam * lam = -1) {t : ℕ}
    {x : Module.End ℂ ((X → Λ) → ℂ)}
    (hx : x ∈ initialSub ℂ (gOp (Λ := Λ) site lam) (hOp site lam) (eOp site) t) :
    adj x ∈ initialSub ℂ (gOp (Λ := Λ) site lam) (hOp site lam) (eOp site) t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, hx⟩ := hx
    rcases hx with rfl | rfl | rfl
    · refine letter_mem_initialSub hi (Or.inr (Or.inl ?_))
      rw [gOp, hOp, adj_smul, adj_permOp, Equiv.swap_inv, star_eq_neg_of_mul_self hlam]
    · refine letter_mem_initialSub hi (Or.inl ?_)
      rw [gOp, hOp, adj_smul, adj_permOp, Equiv.swap_inv, star_neg,
        star_eq_neg_of_mul_self hlam, neg_neg]
    · refine letter_mem_initialSub hi (Or.inr (Or.inr ?_))
      rw [eOp, adj_neg, adj_capOp]
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, adj_smul, adj_one, ← Algebra.algebraMap_eq_smul_one]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [adj_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [adj_mul]
    exact mul_mem hy hx

end Star

section Gram

open Matrix

variable {X Λ : Type*} [DecidableEq X] [Fintype X] [Fintype Λ] [DecidableEq Λ] (site : ℕ → X)
  {lam : ℂ} {L : ℕ}

/-- The Gram matrix of the normal words of the model, for a linear form that is definite for
the adjoint, has a nonzero determinant as soon as the normal words are linearly independent. -/
theorem det_map_normalWord_mul_ne_zero (hlam : lam * lam = -1) {a : ℂˣ} {δ : ℂ}
    (hF : IsFamily (A := Module.End ℂ ((X → Λ) → ℂ)) a 0 δ L (gOp site lam) (hOp site lam)
      (eOp site))
    (hind : LinearIndependent ℂ
      (normalWord (gOp (Λ := Λ) site lam) (hOp site lam) (eOp site) L))
    (T : Module.End ℂ ((X → Λ) → ℂ) →ₗ[ℂ] ℂ) (hT : ∀ x, T (adj x * x) = 0 → x = 0) :
    (Matrix.of fun i j : NormalIndex L =>
      T (normalWord (gOp (Λ := Λ) site lam) (hOp site lam) (eOp site) L i *
        normalWord (gOp (Λ := Λ) site lam) (hOp site lam) (eOp site) L j)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set n := normalWord (gOp (Λ := Λ) site lam) (hOp site lam) (eOp site) L with hn
  have h1 : ∀ i, T (n i * ∑ j, v j • n j) = 0 := by
    intro i
    have h := congrFun hv i
    rw [Matrix.mulVec, dotProduct] at h
    rw [Finset.mul_sum, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [mul_smul_comm, map_smul, smul_eq_mul, Matrix.of_apply, mul_comm]
  have h2 : adj (∑ j, v j • n j) ∈
      initialSub ℂ (gOp (Λ := Λ) site lam) (hOp site lam) (eOp site) L :=
    adj_mem_initialSub site hlam
      (sum_mem fun j _ => Subalgebra.smul_mem _ (normalWord_mem_initialSub L j) _)
  have h3 : ∀ y ∈ Submodule.span ℂ (Set.range n), T (y * ∑ j, v j • n j) = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact h1 i
    | zero => rw [zero_mul, map_zero]
    | add y y' _ _ h h' => rw [add_mul, map_add, h, h', add_zero]
    | smul r y _ h => rw [smul_mul_assoc, map_smul, h, smul_zero]
  have h4 := hT _ (h3 _ (hF.mem_span_normalWord L le_rfl _ h2))
  exact hv0 (funext (Fintype.linearIndependent_iff.1 hind v h4))

end Gram

section Model

/-- The model at the Brauer point: for `L + 1 ≤ N` and a complex unit `a₀` with square `-1`
there are a family with twist parameter `a₀`, skein parameter `0` and loop value `-N` and a
Markov form on its algebra, with the constants `-a₀ / N` and `-1 / N` of the Markov trace at
these parameters, for which the Gram matrix of the normal words has a nonzero determinant. -/
theorem exists_model (L N : ℕ) (hN : L + 1 ≤ N) (a₀ : ℂˣ) (ha₀ : (a₀ : ℂ) * a₀ = -1) :
    ∃ (G H E : ℕ → Module.End ℂ ((Fin (L + 1) → Fin N) → ℂ))
      (T : Module.End ℂ ((Fin (L + 1) → Fin N) → ℂ) →ₗ[ℂ] ℂ),
      IsFamily a₀ 0 (-(N : ℂ)) L G H E ∧ T 1 = 1 ∧
      (∀ t, t < L → ∀ x ∈ initialSub ℂ G H E t, ∀ y ∈ initialSub ℂ G H E t,
        T (x * G t * y) = -((a₀ : ℂ) * (N : ℂ)⁻¹) * T (x * y)) ∧
      (∀ t, t < L → ∀ x ∈ initialSub ℂ G H E t, ∀ y ∈ initialSub ℂ G H E t,
        T (x * E t * y) = -(N : ℂ)⁻¹ * T (x * y)) ∧
      (Matrix.of fun i j : NormalIndex L =>
        T (normalWord G H E L i * normalWord G H E L j)).det ≠ 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let site : ℕ → Fin (L + 1) := fun i => Fin.ofNat (L + 1) i
  have hsite : ∀ i j, i ≤ L → j ≤ L → site i = site j → i = j := by
    intro i j hi hj h
    have h' := congrArg Fin.val h
    simp only [site, Fin.val_ofNat] at h'
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  have hlam : (-(a₀ : ℂ)) * (-(a₀ : ℂ)) = -1 := by rw [neg_mul_neg, ha₀]
  have hcard : (Fintype.card (Fin N) : ℂ) = N := by rw [Fintype.card_fin]
  have hF : IsFamily (A := Module.End ℂ ((Fin (L + 1) → Fin N) → ℂ)) a₀ 0 (-(N : ℂ)) L
      (gOp site (-(a₀ : ℂ))) (hOp site (-(a₀ : ℂ))) (eOp site) := by
    have h := isFamily (Λ := Fin N) site (-(a₀ : ℂ)) hsite (a := a₀) (by rw [neg_neg]) hlam
    rwa [hcard] at h
  have hc : ((N : ℂ) ^ (L + 1)) ≠ 0 := pow_ne_zero _ hN0
  refine ⟨gOp site (-(a₀ : ℂ)), hOp site (-(a₀ : ℂ)), eOp site,
    ((N : ℂ) ^ (L + 1))⁻¹ • LinearMap.trace ℂ _, hF, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.trace_one, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, Nat.cast_pow,
      inv_mul_cancel₀ hc]
  · intro t ht x hx y hy
    have h := card_mul_trace_mul_gOp_mul site (-(a₀ : ℂ)) hsite ht hx hy
    rw [hcard] at h
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    have h' : LinearMap.trace ℂ _ (x * gOp site (-(a₀ : ℂ)) t * y) =
        (N : ℂ)⁻¹ * (-(a₀ : ℂ) * LinearMap.trace ℂ _ (x * y)) := by
      rw [← h, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
    rw [h']
    ring
  · intro t ht x hx y hy
    have h := card_mul_trace_mul_eOp_mul site (-(a₀ : ℂ)) hsite ht hx hy
    rw [hcard] at h
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    have h' : LinearMap.trace ℂ _ (x * eOp site t * y) =
        (N : ℂ)⁻¹ * (-LinearMap.trace ℂ _ (x * y)) := by
      rw [← h, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
    rw [h']
    ring
  · refine det_map_normalWord_mul_ne_zero site hlam hF
      (linearIndependent_normalWord site hlam hsite (by rw [Fintype.card_fin]; exact hN)) _ ?_
    intro x hx
    rw [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at hx
    exact eq_zero_of_trace_adj_mul_self (hx.resolve_left (inv_ne_zero hc))

end Model

end Brauer

end BMWAlgebraB
