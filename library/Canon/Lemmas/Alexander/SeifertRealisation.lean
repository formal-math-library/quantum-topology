/-
Every admissible Seifert matrix presents the Alexander module of a knot.
-/
import Canon.Knot.TameKnot
import Canon.Lemmas.Alexander.BandKnotModule
import Canon.Lemmas.Burau.BandWindows
import Canon.Lemmas.Knot.PolygonalApproximation
import Canon.Lemmas.Matrix.SeifertReduction
import Canon.Lemmas.Matrix.SeifertStandardForm
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Realisation of Seifert matrices

Let `V` be an integer matrix with `det (V - Vᵀ) = ± 1`.  After a congruence, `V` is the form of a
configuration of bands with junctions.  The bands, sorted by rank after the junctions, give a
braid; eliminating the junctions from the form of this braid gives `V`.  So there is a knot whose
Alexander module is presented by `T V - Vᵀ`.

## Main results

* `Burau.BandConfig.exists_isGood_form_eq`: every matrix with the standard skew part is a form.
* `Alexander.exists_knot_presentation_of_seifertMatrix`: the realisation.
-/

open scoped Manifold Matrix
open LaurentPolynomial Metric

namespace Burau.BandConfig

variable {n : ℕ}

/-- Every matrix with the standard skew part is the form of a good configuration. -/
theorem exists_isGood_form_eq {V : Matrix (Fin n) (Fin n) ℤ}
    (hV : V - Vᵀ = Matrix.strictLowerOnes n - (Matrix.strictLowerOnes n)ᵀ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (c : BandConfig n κ),
      c.IsGood ∧ c.form = V := by
  refine Matrix.induction_of_sub_transpose_eq_strictLowerOnes
    (p := fun V => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (c : BandConfig n κ),
      c.IsGood ∧ c.form = V) ?_ ?_ ?_ hV
  · obtain ⟨c, hc, hform⟩ := exists_isGood_lowerOnes n
    exact ⟨Fin 0, inferInstance, inferInstance, c, hc, hform⟩
  · rintro _ a s hs ⟨κ, _, _, c, hc, rfl⟩
    obtain ⟨c', hc', h⟩ := exists_isGood_add_single hc a hs
    exact ⟨_, inferInstance, inferInstance, c', hc', by rw [h, Matrix.smul_single, smul_eq_mul,
      mul_one]⟩
  · rintro _ a b s hab hs ⟨κ, _, _, c, hc, rfl⟩
    obtain ⟨c', hc', h⟩ := exists_isGood_add_single_add_single hc hab hs
    exact ⟨_, inferInstance, inferInstance, c', hc', by
      rw [h, smul_add, Matrix.smul_single, Matrix.smul_single, smul_eq_mul, mul_one]⟩

/-- The bands of a good configuration, sorted by rank after the junctions, as intervals between
the points `0, …, N`: the form of the intervals restricts to the form of the configuration. -/
theorem IsGood.exists_bandForm {κ : Type} [Fintype κ] [DecidableEq κ] {c : BandConfig n κ}
    (hc : c.IsGood) : ∃ (N m : ℕ) (lo' hi' : Fin m → Fin (N + 1)) (F : Finset (Fin m))
      (K : Matrix (Fin m) (Fin n) ℤ) (o : Fin n → Fin m), 0 < N ∧
      (∀ a, (lo' a).val < (hi' a).val) ∧
      (∀ f ∈ F, ∀ q, bandForm lo' hi' f q = 0) ∧ (∀ f ∈ F, ∀ a, K f a = 0) ∧
      (∀ a b, K (o a) b = if a = b then 1 else 0) ∧
      (∀ f ∈ F, ∀ a, ((bandForm lo' hi')ᵀ * K) f a = 0) ∧
      (∀ v : Fin m → ℤ, (∀ f ∈ F, v f = 0) → (∀ a, v (o a) = 0) →
        (∀ f ∈ F, ((bandForm lo' hi')ᵀ *ᵥ v) f = 0) → v = 0) ∧
      (∀ y : Fin m → ℤ, ∃ v, (∀ f ∈ F, v f = 0) ∧
        ∀ f ∈ F, ((bandForm lo' hi')ᵀ *ᵥ v) f = y f) ∧
      Kᵀ * bandForm lo' hi' * K = c.form := by
  set k := Fintype.card κ with hk
  let eκ : Fin k ≃ κ := (Fintype.equivFin κ).symm
  let e₀ : Fin (k + n) ≃ κ ⊕ Fin n := finSumFinEquiv.symm.trans (eκ.sumCongr (Equiv.refl _))
  let band : Fin (k + n) ≃ κ ⊕ Fin n := (Tuple.sort (c.allRank ∘ e₀)).trans e₀
  have hmono : Monotone fun l => c.allRank (band l) := Tuple.monotone_sort (c.allRank ∘ e₀)
  set N := c.bound + n + 1 with hN
  have hb : ∀ p, c.allLo p < c.allHi p ∧ c.allHi p < N + 1 := fun p =>
    ⟨hc.allLo_lt_allHi p, by
      rcases p with i | a
      · have := hc.hi_lt i
        change c.hi i < _
        omega
      · have := a.isLt
        change c.bound + a.val < _
        omega⟩
  have hf : ∀ f, c.flo f < c.fhi f ∧ c.fhi f < N + 1 := fun f =>
    ⟨hc.flo_lt_fhi f, by have := hc.fhi_lt f; omega⟩
  let lo' : Fin (k + (k + n)) → Fin (N + 1) := Fin.addCases
    (fun f => ⟨c.flo (eκ f), (hf _).1.trans (hf _).2⟩)
    (fun l => ⟨c.allLo (band l), (hb _).1.trans (hb _).2⟩)
  let hi' : Fin (k + (k + n)) → Fin (N + 1) := Fin.addCases
    (fun f => ⟨c.fhi (eκ f), (hf _).2⟩) (fun l => ⟨c.allHi (band l), (hb _).2⟩)
  have hlt : ∀ f : Fin k, ∀ l : Fin (k + n),
      Fin.castAdd (k + n) f < Fin.natAdd k l := fun f l => by
    simp [Fin.lt_def]; omega
  have hff : ∀ f g, bandForm lo' hi' (Fin.castAdd (k + n) f) (Fin.castAdd (k + n) g) = 0 := by
    intro f g
    simp only [bandForm, Matrix.of_apply, crossing, lo', hi', Fin.addCases_left]
    by_cases h : Fin.castAdd (k + n) g < Fin.castAdd (k + n) f
    · rw [if_pos h]
      exact hc.junction _ _ fun e => h.ne' (by rw [eκ.injective e])
    · rw [if_neg h]
  have hfb : ∀ f l, bandForm lo' hi' (Fin.castAdd (k + n) f) (Fin.natAdd k l) = 0 := fun f l => by
    simp only [bandForm, Matrix.of_apply]
    rw [if_neg (hlt f l).not_gt]
  have hbf : ∀ l f, bandForm lo' hi' (Fin.natAdd k l) (Fin.castAdd (k + n) f) =
      c.fcross (band l) (eκ f) := fun l f => by
    simp only [bandForm, Matrix.of_apply, if_pos (hlt f l), crossing, lo', hi', Fin.addCases_left,
      Fin.addCases_right]
    rfl
  have hbb : ∀ l r, bandForm lo' hi' (Fin.natAdd k l) (Fin.natAdd k r) =
      if c.allRank (band r) < c.allRank (band l) then c.cross (band l) (band r) else 0 := by
    intro l r
    simp only [bandForm, Matrix.of_apply, crossing, lo', hi', Fin.addCases_right]
    by_cases h : c.allRank (band r) < c.allRank (band l)
    · rw [if_pos h, if_pos]
      · rfl
      · have hrl : r < l := hmono.reflect_lt h
        rw [Fin.lt_def] at hrl ⊢
        simpa using hrl
    · rw [if_neg h]
      by_cases h' : Fin.natAdd k r < Fin.natAdd k l
      · have hrl : r < l := by
          rw [Fin.lt_def] at h' ⊢
          simpa using h'
        rw [if_pos h']
        exact hc.tie (band l) (band r) (band.injective.ne hrl.ne')
          (le_antisymm (not_lt.1 h) (hmono hrl.le))
      · rw [if_neg h']
  let K : Matrix (Fin (k + (k + n))) (Fin n) ℤ :=
    Matrix.of (Fin.addCases (fun _ => 0) fun l => c.allVal (band l))
  let o : Fin n → Fin (k + (k + n)) := fun a => Fin.natAdd k (band.symm (Sum.inr a))
  set F : Finset (Fin (k + (k + n))) := Finset.univ.map (Fin.castAddEmb (k + n)) with hF
  have hmem : ∀ f ∈ F, ∃ g, Fin.castAdd (k + n) g = f := fun f h => by
    obtain ⟨g, -, hg⟩ := Finset.mem_map.1 h
    exact ⟨g, hg⟩
  have hsumv : ∀ (v : Fin (k + (k + n)) → ℤ), (∀ g, v (Fin.castAdd (k + n) g) = 0) → ∀ f,
      ((bandForm lo' hi')ᵀ *ᵥ v) (Fin.castAdd (k + n) f) =
        ∑ p, c.fcross p (eκ f) * v (Fin.natAdd k (band.symm p)) := by
    intro v hv f
    rw [← band.sum_comp]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, hv, hbf]
  set A : Matrix κ κ ℤ := Matrix.of fun i f => c.fcross (Sum.inl i) f with hA
  refine ⟨N, k + (k + n), lo', hi', F, K, o, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    induction a using Fin.addCases with
    | left f => simpa [lo', hi'] using (hf (eκ f)).1
    | right l => simpa [lo', hi'] using (hb (band l)).1
  · intro f h q
    obtain ⟨g, rfl⟩ := hmem f h
    induction q using Fin.addCases with
    | left r => exact hff g r
    | right r => exact hfb g r
  · intro f h a
    obtain ⟨g, rfl⟩ := hmem f h
    simp [K]
  · intro a b
    simp [K, o, allVal, Pi.single_apply, eq_comm]
  · intro f h a
    obtain ⟨g, rfl⟩ := hmem f h
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    simp only [Matrix.transpose_apply, K, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
      hbf, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    rw [band.sum_comp fun p => c.fcross p (eκ g) * c.allVal p a, ← hc.kernel (eκ g) a]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  · intro v hv hvo hW
    have hv' : ∀ g, v (Fin.castAdd (k + n) g) = 0 := fun g => hv _ (by simp [F])
    have hclosed : (fun i => v (Fin.natAdd k (band.symm (Sum.inl i)))) ᵥ* A = 0 := by
      funext f
      have h := hW (Fin.castAdd (k + n) (eκ.symm f)) (by simp [F])
      have hvo' : ∀ a, v (Fin.natAdd k (band.symm (Sum.inr a))) = 0 := hvo
      rw [hsumv v hv', eκ.apply_symm_apply, Fintype.sum_sum_type] at h
      simp only [hvo', mul_zero, Finset.sum_const_zero, add_zero] at h
      simpa [Matrix.vecMul, dotProduct, A, mul_comm] using h
    have h0 := congrArg (· ᵥ* A⁻¹) hclosed
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hc.det, Matrix.vecMul_one,
      Matrix.zero_vecMul] at h0
    funext l
    induction l using Fin.addCases with
    | left g => exact hv' g
    | right l =>
      obtain ⟨p, rfl⟩ := band.symm.surjective l
      rcases p with i | a
      · exact congrFun h0 i
      · exact hvo a
  · intro y
    set u : κ → ℤ := (fun f => y (Fin.castAdd (k + n) (eκ.symm f))) ᵥ* A⁻¹ with hu
    refine ⟨Fin.addCases 0 fun l => Sum.elim u 0 (band l), fun f h => ?_, fun f h => ?_⟩
    · obtain ⟨g, rfl⟩ := hmem f h
      simp
    · obtain ⟨g, rfl⟩ := hmem f h
      rw [hsumv _ (fun g => by simp), Fintype.sum_sum_type]
      have h1 : (u ᵥ* A) (eκ g) = y (Fin.castAdd (k + n) g) := by
        rw [hu, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A hc.det, Matrix.vecMul_one]
        simp
      rw [← h1]
      simp [Matrix.vecMul, dotProduct, A, mul_comm]
  · ext a b
    simp only [form, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      Fin.sum_univ_add (a := k) (b := k + n), K, Fin.addCases_left, Fin.addCases_right,
      Pi.zero_apply, zero_mul,
      mul_zero, Finset.sum_const_zero, zero_add, hbb]
    rw [Finset.sum_comm, ← band.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← band.sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring

end Burau.BandConfig

namespace Alexander

/-- A square integer matrix is unimodular if it presents only the trivial module. -/
theorem isUnit_det_of_subsingleton {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (h : Subsingleton ((Fin m → ℤ) ⧸ LinearMap.range A.mulVecLin)) : IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 h)

/-- **Realisation of Seifert matrices.**  For every integer matrix `V` with `det (V - Vᵀ) = ± 1`
there is a tame knot whose Alexander module, for some surjection of the group onto the integers,
is presented by `T V - Vᵀ`. -/
theorem exists_knot_presentation_of_seifertMatrix {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ)
    (hV : IsUnit (V - Vᵀ).det) :
    ∃ k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Knot.IsTameKnot k.toSphere.carrier ∧ ∀ x : ↥k.toSphere.complement,
        ∃ (φ : FundamentalGroup ↥k.toSphere.complement x →* Multiplicative ℤ)
          (hφ : Function.Surjective φ),
          _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module φ hφ)
            ((T 1 : ℤ[T;T⁻¹]) • V.map C - Vᵀ.map C) := by
  obtain ⟨P, hP, hstd⟩ := Matrix.exists_congruent_strictLowerOnes V hV
  obtain ⟨κ, _, _, c, hc, hform⟩ := Burau.BandConfig.exists_isGood_form_eq hstd
  obtain ⟨N, m, lo', hi', F, K, o, hN, hlt, hW, hK, hKo, hWK, hinj, hsurj, hKWK⟩ :=
    hc.exists_bandForm
  have hdet : IsUnit (Burau.bandForm lo' hi' - (Burau.bandForm lo' hi')ᵀ).det := by
    refine isUnit_det_of_subsingleton _ ?_
    have hid : ∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ), A.map (Int.cast : ℤ → ℤ) = A :=
      fun A => Matrix.ext fun _ _ => Int.cast_id
    have hp : _root_.Module.IsPresentationMatrix ℤ ((Fin m → ℤ) ⧸ LinearMap.range
        (Burau.bandForm lo' hi' - (Burau.bandForm lo' hi')ᵀ).mulVecLin)
        (((1 : ℤˣ) : ℤ) • (Burau.bandForm lo' hi').map Int.cast -
          (Burau.bandForm lo' hi')ᵀ.map Int.cast) :=
      ⟨Submodule.mkQ _, Submodule.mkQ_surjective _, by
        rw [Submodule.ker_mkQ, Units.val_one, one_smul, hid, hid]⟩
    obtain ⟨p, hp, hker⟩ := hp.seifert_restrict 1 _ F K o hW hK hKo hWK hinj hsurj
    have hu : IsUnit ((Pᵀ * V * P) - (Pᵀ * V * P)ᵀ).det := by
      rw [show (Pᵀ * V * P) - (Pᵀ * V * P)ᵀ = Pᵀ * (V - Vᵀ) * P by
          simp [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc],
        Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      exact (hP.mul hV).mul hP
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := hp a
    obtain ⟨y, rfl⟩ := hp b
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hker, hKWK, hform]
    refine ⟨((Pᵀ * V * P) - (Pᵀ * V * P)ᵀ)⁻¹ *ᵥ (x - y), ?_⟩
    rw [Units.val_one, one_smul, hid, hid, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  obtain ⟨k, hk⟩ := exists_knot_presentation_bandForm hN hlt hdet
  refine ⟨k, k.toSphere.exists_isPolygonal_ambientIsotopic, fun x => ?_⟩
  obtain ⟨φ, hφ, hpres⟩ := hk x
  refine ⟨φ, hφ, ?_⟩
  have h := _root_.Module.IsPresentationMatrix.seifert_restrict (R := ℤ[T;T⁻¹]) Burau.tUnit _ F K o
    hW hK hKo hWK hinj hsurj (by rwa [Burau.tUnit_val])
  rw [hKWK, hform] at h
  have hinv : IsUnit P⁻¹.det := Matrix.isUnit_nonsing_inv_det P hP
  have h' := h.seifert_congr (Burau.tUnit : ℤ[T;T⁻¹]) hinv
  have e : P⁻¹ᵀ * (Pᵀ * V * P) * P⁻¹ = V := by
    rw [Matrix.transpose_nonsing_inv, Matrix.mul_assoc Pᵀ, Matrix.nonsing_inv_mul_cancel_left _ _
      (by rwa [Matrix.det_transpose]), Matrix.mul_nonsing_inv_cancel_right _ _ hP]
  rw [e, Burau.tUnit_val] at h'
  exact h'

end Alexander
