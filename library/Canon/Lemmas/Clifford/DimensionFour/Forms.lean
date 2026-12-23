/-
Spinor endomorphisms as complex forms in dimension four.
-/
import Canon.Lemmas.Clifford.DimensionFour.Pairing
import Canon.Lemmas.Clifford.DimensionFour.SpinModel
import Canon.Lemmas.Clifford.Forms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Forms and endomorphisms of spinors

In dimension four the words in the Clifford matrices of a spin frame on different sets of letters
are orthogonal for the trace pairing, so complex forms of all degrees are the endomorphisms of
`S⁺ ⊕ S⁻`.  Left multiplication by the grading takes degree `k` to degree `4 - k` and is the
Hodge star on two-forms.
-/

open Finset Matrix
open scoped Nat

noncomputable section

namespace CliffordFour

variable {c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}

/-- The number of letters different from `e` in a tuple without repetition. -/
theorem countP_ofFn {k : ℕ} {v : Fin k → Fin 4} (hv : v.Injective) (e : Fin 4) :
    (List.ofFn v).countP (fun a => a != e) = ((univ.image v).erase e).card := by
  have h : (univ.image v).erase e = ((List.ofFn v).filter fun a => a != e).toFinset := by
    ext a
    simp [List.mem_ofFn, and_comm]
  rw [h, List.toFinset_card_of_nodup ((List.nodup_ofFn.2 hv).filter _),
    List.countP_eq_length_filter]

/-- Two sets of letters that differ leave one letter odd. -/
theorem exists_odd_of_ne : ∀ S T : Finset (Fin 4), S ≠ T →
    ∃ e, ((S.erase e).card + (T.erase e).card) % 2 = 1 := by decide

/-- Two sets of letters whose sizes do not add to four leave one letter odd with all four. -/
theorem exists_odd_of_card_add : ∀ S T : Finset (Fin 4), S.card + T.card ≠ 4 →
    ∃ e, ((S.erase e).card + (3 + (T.erase e).card)) % 2 = 1 := by decide

/-- The size of the image of an injective tuple. -/
theorem card_image_tuple {k : ℕ} {v : Fin k → Fin 4} (hv : v.Injective) :
    (univ.image v).card = k := by
  rw [card_image_of_injective _ hv, card_univ, Fintype.card_fin]

/-- The product of two words is a word. -/
theorem word_append {A : Type*} [Ring A] {ι : Type*} (γ : ι → A) (l l' : List ι) :
    word γ (l ++ l') = word γ l * word γ l' := by
  simp [word]

variable (hc : IsSpinFrame c)
include hc

/-- A word with an odd letter has trace zero. -/
theorem IsSpinFrame.trace_word_eq_zero {l : List (Fin 4)} {e : Fin 4}
    (he : l.countP (fun a => a != e) % 2 = 1) : Matrix.trace (word (spinGamma c) l) = 0 := by
  have hγ := hc.isCliffordFamily
  have hw := hγ.mul_word e l
  rw [(Nat.odd_iff.2 he).neg_one_pow] at hw
  have h2 : Matrix.trace (spinGamma c e * (spinGamma c e * word (spinGamma c) l))
      = Matrix.trace (spinGamma c e * word (spinGamma c) l * spinGamma c e) := trace_mul_comm _ _
  rw [← Matrix.mul_assoc, hγ.sq, Matrix.neg_mul, Matrix.one_mul, hw, Matrix.neg_mul,
    Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc (word (spinGamma c) l), hγ.sq,
    Matrix.mul_neg, Matrix.mul_one, neg_neg, trace_neg] at h2
  simpa using neg_eq_iff_add_eq_zero.1 h2

omit hc in
/-- The adjoint of a word. -/
theorem conjTranspose_word (l : List (Fin 4)) :
    (word (spinGamma c) l)ᴴ = (-1 : ℂ) ^ l.length • word (spinGamma c) l.reverse := by
  rw [← star_eq_conjTranspose, star_word (star_spinGamma c), Algebra.smul_def, map_pow, map_neg,
    map_one]

/-- A word times its adjoint is one. -/
theorem IsSpinFrame.conjTranspose_word_mul (l : List (Fin 4)) :
    (word (spinGamma c) l)ᴴ * word (spinGamma c) l = 1 := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    rw [show word (spinGamma c) (a :: l) = spinGamma c a * word (spinGamma c) l by simp [word],
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (spinGamma c a)ᴴ,
      ← star_eq_conjTranspose (spinGamma c a), star_spinGamma, Matrix.neg_mul,
      hc.isCliffordFamily.sq, neg_neg, Matrix.one_mul, ih]

/-- Words on different sets of letters are orthogonal. -/
theorem IsSpinFrame.trace_word_word {j k : ℕ} {u : Fin j → Fin 4} {v : Fin k → Fin 4}
    (hu : u.Injective) (hv : v.Injective) (h : univ.image u ≠ univ.image v) :
    Matrix.trace ((word (spinGamma c) (List.ofFn u))ᴴ * word (spinGamma c) (List.ofFn v)) = 0 := by
  obtain ⟨e, he⟩ := exists_odd_of_ne _ _ h
  rw [conjTranspose_word, Matrix.smul_mul, trace_smul, ← word_append]
  rw [hc.trace_word_eq_zero (e := e), smul_zero]
  rw [List.countP_append, List.countP_reverse, countP_ofFn hu, countP_ofFn hv]
  exact he

/-- **The trace pairing reads off the values of a form.** -/
theorem IsSpinFrame.trace_word_cliffordForm {k : ℕ} {η : (Fin k → Fin 4) → ℂ}
    (hη : IsAlternating η) {v : Fin k → Fin 4} (hv : v.Injective) :
    Matrix.trace ((word (spinGamma c) (List.ofFn v))ᴴ * cliffordForm (spinGamma c) k η) = 4 * η v := by
  classical
  simp only [cliffordForm_apply, Matrix.mul_smul, trace_smul, Matrix.mul_sum, trace_sum,
    smul_eq_mul]
  have hinj : Function.Injective fun σ : Equiv.Perm (Fin k) => v ∘ σ := fun σ τ h =>
    Equiv.ext fun i => hv (congrFun h i)
  rw [← Fintype.sum_of_injective (fun σ : Equiv.Perm (Fin k) => v ∘ σ) hinj
    (fun _ => 4 * η v) _ ?_ ?_]
  · rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by exact_mod_cast k.factorial_ne_zero)]
  · intro w hw
    by_cases hwi : w.Injective
    · rw [hc.trace_word_word hv hwi, mul_zero]
      intro he
      refine hw ?_
      have hmem : ∀ i, ∃ l, v l = w i := fun i => by
        have h' : w i ∈ univ.image v := he ▸ mem_image_of_mem w (mem_univ i)
        obtain ⟨l, _, hl⟩ := mem_image.1 h'
        exact ⟨l, hl⟩
      choose f hf using hmem
      have hfi : f.Injective := fun a b hab => hwi (by rw [← hf a, hab, hf b])
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi), funext hf⟩
    · simp [hη.eq_zero hwi]
  · intro σ
    rw [hη v σ, word_comp_perm hc.isCliffordFamily σ hv, Matrix.mul_smul, trace_smul,
      hc.conjTranspose_word_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Spinor, mul_comm]

/-- Forms of other degrees pair to zero. -/
theorem IsSpinFrame.trace_word_cliffordForm_of_ne {j k : ℕ} (hjk : j ≠ k)
    {η : (Fin k → Fin 4) → ℂ} (hη : IsAlternating η) {u : Fin j → Fin 4} (hu : u.Injective) :
    Matrix.trace ((word (spinGamma c) (List.ofFn u))ᴴ * cliffordForm (spinGamma c) k η) = 0 := by
  simp only [cliffordForm_apply, Matrix.mul_smul, trace_smul, Matrix.mul_sum, trace_sum]
  rw [sum_eq_zero, smul_zero]
  intro v _
  by_cases hv : v.Injective
  · rw [hc.trace_word_word hu hv, smul_zero]
    intro he
    exact hjk (by rw [← card_image_tuple hu, he, card_image_tuple hv])
  · simp [hη.eq_zero hv]

/-- **An endomorphism of spinors is zero when it pairs to zero with all words.** -/
theorem IsSpinFrame.eq_zero_of_trace_word {X : Matrix Spinor Spinor ℂ}
    (h : ∀ (k : ℕ) (v : Fin k → Fin 4), v.Injective →
      Matrix.trace ((word (spinGamma c) (List.ofFn v))ᴴ * X) = 0) : X = 0 := by
  classical
  let W : Finset (Fin 4) → Matrix Spinor Spinor ℂ := fun s =>
    word (spinGamma c) (List.ofFn (s.orderEmbOfFin rfl))
  let L : Matrix Spinor Spinor ℂ →ₗ[ℂ] (Finset (Fin 4) → ℂ) :=
    LinearMap.pi fun s => (traceLinearMap Spinor ℂ ℂ).comp (LinearMap.mulLeft ℂ (W s)ᴴ)
  have hW : ∀ s t, Matrix.trace ((W s)ᴴ * W t) = if s = t then 4 else 0 := by
    intro s t
    split
    · subst t
      rw [hc.conjTranspose_word_mul]
      simp [Spinor]
    · rename_i hst
      refine hc.trace_word_word (RelEmbedding.injective _) (RelEmbedding.injective _) ?_
      simpa [image_orderEmbOfFin_univ] using hst
  have hsurj : Function.Surjective L := fun a =>
    ⟨∑ s, (a s / 4) • W s, funext fun t => by
      simp [L, hW]⟩
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_matrix, Module.finrank_fintype_fun_eq_card]
      simp [Spinor])).2 hsurj
  refine hinj ?_
  rw [map_zero]
  funext s
  exact h _ _ (RelEmbedding.injective _)

omit hc

/-- The values of the form of degree `k` in an endomorphism of spinors. -/
def formCoeff (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (X : Matrix Spinor Spinor ℂ)
    (u : Fin k → Fin 4) : ℂ :=
  if Function.Injective u then Matrix.trace ((word (spinGamma c) (List.ofFn u))ᴴ * X) / 4 else 0

include hc

/-- The values are alternating. -/
theorem IsSpinFrame.isAlternating_formCoeff (k : ℕ) (X : Matrix Spinor Spinor ℂ) :
    IsAlternating (formCoeff c k X) := fun v σ => by
  by_cases hv : v.Injective
  · rw [formCoeff, formCoeff, if_pos (hv.comp σ.injective), if_pos hv,
      word_comp_perm hc.isCliffordFamily σ hv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, neg_div, conjTranspose_neg]
  · rw [formCoeff, formCoeff, if_neg hv, if_neg, smul_zero]
    intro h
    exact hv (by simpa [Function.comp_assoc] using h.comp σ.symm.injective)

/-- **Every endomorphism of spinors is a sum of forms of the five degrees.** -/
theorem IsSpinFrame.sum_cliffordForm_formCoeff (X : Matrix Spinor Spinor ℂ) :
    ∑ k ∈ range 5, cliffordForm (spinGamma c) k (formCoeff c k X) = X := by
  rw [← sub_eq_zero]
  refine hc.eq_zero_of_trace_word fun j v hv => ?_
  have hj : j ∈ range 5 := by
    have := Fintype.card_le_of_injective v hv
    simp only [Fintype.card_fin] at this
    simpa using Nat.lt_succ_of_le this
  rw [Matrix.mul_sub, trace_sub, Matrix.mul_sum, trace_sum, sum_eq_single_of_mem j hj fun k _ hk =>
      hc.trace_word_cliffordForm_of_ne (Ne.symm hk) (hc.isAlternating_formCoeff k X) hv,
    hc.trace_word_cliffordForm (hc.isAlternating_formCoeff j X) hv, formCoeff, if_pos hv]
  ring

/-- The grading times a form pairs to zero outside the complementary degree. -/
theorem IsSpinFrame.trace_word_grading_mul {j k : ℕ} (hjk : j + k ≠ 4)
    {η : (Fin k → Fin 4) → ℂ} (hη : IsAlternating η) {u : Fin j → Fin 4} (hu : u.Injective) :
    Matrix.trace ((word (spinGamma c) (List.ofFn u))ᴴ * (grading * cliffordForm (spinGamma c) k η))
      = 0 := by
  have hg : grading = -word (spinGamma c) [0, 1, 2, 3] := by
    rw [show word (spinGamma c) [0, 1, 2, 3] = volume (spinGamma c) by simp [volume, word],
      hc.volume_eq, neg_neg]
  simp only [cliffordForm_apply, hg, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, trace_neg,
    trace_smul, Matrix.mul_sum, trace_sum, conjTranspose_word, Matrix.smul_mul, ← word_append]
  rw [sum_eq_zero, smul_zero]
  intro v _
  by_cases hv : v.Injective
  · obtain ⟨e, he⟩ := exists_odd_of_card_add (univ.image u) (univ.image v)
      (by rwa [card_image_tuple hu, card_image_tuple hv])
    rw [hc.trace_word_eq_zero (e := e)]
    · simp
    rw [List.countP_append, List.countP_append, List.countP_reverse, countP_ofFn hu,
      countP_ofFn hv, show [(0 : Fin 4), 1, 2, 3].countP (fun a => a != e) = 3 by
        clear he; revert e; decide]
    exact he
  · simp [hη.eq_zero hv]

/-- **The grading exchanges the degrees `k` and `4 - k`.** -/
theorem IsSpinFrame.grading_mul_cliffordForm {j k : ℕ} (hjk : j + k = 4)
    {η : (Fin k → Fin 4) → ℂ} (hη : IsAlternating η) :
    grading * cliffordForm (spinGamma c) k η
      = cliffordForm (spinGamma c) j
          (formCoeff c j (grading * cliffordForm (spinGamma c) k η)) := by
  conv_lhs => rw [← hc.sum_cliffordForm_formCoeff (grading * cliffordForm (spinGamma c) k η)]
  rw [sum_eq_single_of_mem j (mem_range.2 (by omega)) fun i _ hi => ?_]
  rw [show formCoeff c i (grading * cliffordForm (spinGamma c) k η) = 0 from funext fun u => by
    rw [formCoeff]
    split
    · rename_i hu
      rw [hc.trace_word_grading_mul (by omega) hη hu, zero_div]
      rfl
    · rfl, map_zero]

omit hc in
/-- A form of degree two is a combination of the six products of two generators. -/
theorem cliffordForm_two {A : Type*} [Ring A] [Algebra ℂ A] {γ : Fin 4 → A}
    (hγ : IsCliffordFamily γ) {η : (Fin 2 → Fin 4) → ℂ} (hη : IsAlternating η) :
    cliffordForm γ 2 η = η ![0, 1] • (γ 0 * γ 1) + η ![0, 2] • (γ 0 * γ 2)
      + η ![0, 3] • (γ 0 * γ 3) + η ![1, 2] • (γ 1 * γ 2) + η ![1, 3] • (γ 1 * γ 3)
      + η ![2, 3] • (γ 2 * γ 3) := by
  have hd : ∀ a, η ![a, a] = 0 := fun a =>
    hη.eq_zero fun h => Fin.zero_ne_one (h (rfl : ![a, a] 0 = ![a, a] 1))
  have hs : ∀ a b, η ![b, a] = -η ![a, b] := fun a b => by
    have e := hη ![a, b] (Equiv.swap 0 1)
    rwa [Equiv.Perm.sign_swap Fin.zero_ne_one, show ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a]
      from funext fun i => by fin_cases i <;> rfl, Units.val_neg, Units.val_one, neg_one_smul]
      at e
  have hw : ∀ a b, word γ (List.ofFn ![a, b]) = γ a * γ b := fun a b => by simp [word]
  rw [cliffordForm_apply, ← (finTwoArrowEquiv (Fin 4)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, hw, Fin.sum_univ_four, hd, zero_smul, add_zero, zero_add,
    hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3,
    hγ.anticomm (show (1 : Fin 4) ≠ 0 by decide), hγ.anticomm (show (2 : Fin 4) ≠ 0 by decide),
    hγ.anticomm (show (3 : Fin 4) ≠ 0 by decide), hγ.anticomm (show (2 : Fin 4) ≠ 1 by decide),
    hγ.anticomm (show (3 : Fin 4) ≠ 1 by decide), hγ.anticomm (show (3 : Fin 4) ≠ 2 by decide),
    neg_smul, smul_neg, neg_neg, Nat.factorial]
  module

/-- **On two-forms the grading is the Hodge star.** -/
theorem IsSpinFrame.grading_mul_cliffordForm_two {η η' : (Fin 2 → Fin 4) → ℂ}
    (hη : IsAlternating η) (hη' : IsAlternating η')
    (h01 : η' ![2, 3] = η ![0, 1]) (h02 : η' ![3, 1] = η ![0, 2]) (h03 : η' ![1, 2] = η ![0, 3])
    (h23 : η' ![0, 1] = η ![2, 3]) (h31 : η' ![0, 2] = η ![3, 1])
    (h12 : η' ![0, 3] = η ![1, 2]) :
    grading * cliffordForm (spinGamma c) 2 η = cliffordForm (spinGamma c) 2 η' := by
  have hγ := hc.isCliffordFamily
  have hs : ∀ {θ : (Fin 2 → Fin 4) → ℂ}, IsAlternating θ → θ ![3, 1] = -θ ![1, 3] := fun hθ => by
    have e := hθ ![1, 3] (Equiv.swap 0 1)
    rwa [Equiv.Perm.sign_swap Fin.zero_ne_one, show ![1, 3] ∘ Equiv.swap (0 : Fin 2) 1
      = ![(3 : Fin 4), 1] from funext fun i => by fin_cases i <;> rfl, Units.val_neg,
      Units.val_one, neg_one_smul] at e
  rw [hs hη'] at h02
  rw [hs hη] at h31
  have e13 : η' ![1, 3] = -η ![0, 2] := by rw [← h02, neg_neg]
  have hg : grading = -volume (spinGamma c) := by rw [hc.volume_eq, neg_neg]
  obtain ⟨p02, p03, p12, p13, p23⟩ := hγ.pair_mul_pair
  have sq : ∀ {a b : Fin 4}, a ≠ b →
      spinGamma c a * spinGamma c b * (spinGamma c a * spinGamma c b) = -1 := by
    intro a b h
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (spinGamma c a), hγ.anticomm h.symm,
      Matrix.mul_neg, ← Matrix.mul_assoc, hγ.sq]
    simp [hγ.sq]
  have v01 : volume (spinGamma c) * (spinGamma c 0 * spinGamma c 1)
      = -(spinGamma c 2 * spinGamma c 3) := by
    rw [← p23, Matrix.mul_assoc, sq (by decide), Matrix.mul_neg, Matrix.mul_one]
  have v02 : volume (spinGamma c) * (spinGamma c 0 * spinGamma c 2)
      = spinGamma c 1 * spinGamma c 3 := by
    rw [← neg_neg (volume (spinGamma c)), ← p13, Matrix.neg_mul, Matrix.mul_assoc,
      sq (by decide), Matrix.mul_neg, Matrix.mul_one, neg_neg]
  have v03 : volume (spinGamma c) * (spinGamma c 0 * spinGamma c 3)
      = -(spinGamma c 1 * spinGamma c 2) := by
    rw [← p12, Matrix.mul_assoc, sq (by decide), Matrix.mul_neg, Matrix.mul_one]
  have v12 : volume (spinGamma c) * (spinGamma c 1 * spinGamma c 2)
      = -(spinGamma c 0 * spinGamma c 3) := by
    rw [← p03, Matrix.mul_assoc, sq (by decide), Matrix.mul_neg, Matrix.mul_one]
  have v13 : volume (spinGamma c) * (spinGamma c 1 * spinGamma c 3)
      = spinGamma c 0 * spinGamma c 2 := by
    rw [← neg_neg (volume (spinGamma c)), ← p02, Matrix.neg_mul, Matrix.mul_assoc,
      sq (by decide), Matrix.mul_neg, Matrix.mul_one, neg_neg]
  have v23 : volume (spinGamma c) * (spinGamma c 2 * spinGamma c 3)
      = -(spinGamma c 0 * spinGamma c 1) := by
    rw [show volume (spinGamma c) = spinGamma c 0 * spinGamma c 1 * (spinGamma c 2 * spinGamma c 3)
        from (Matrix.mul_assoc _ _ _).symm, Matrix.mul_assoc, sq (by decide), Matrix.mul_neg,
      Matrix.mul_one]
  rw [cliffordForm_two hγ hη, cliffordForm_two hγ hη', hg, h23, h31, h12, h03, e13, h01]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.neg_mul, v01, v02, v03, v12, v13, v23]
  module

end CliffordFour
