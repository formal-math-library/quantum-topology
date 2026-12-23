/-
The Maslov index of isotropic subspaces of an oriented plane.
-/
import Canon.LinearAlgebra.MaslovIndex
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Three lines of a plane

In a plane with an alternating form `ω` and a basis `a`, `b` with `ω a b ≠ 0`, an isotropic
subspace with a non-zero vector is the line of that vector, and the Maslov index of the lines of
`a`, `b` and `x • a + y • b` is the sign of `x y ω b a`.

## Main results

* `BordismPresentation.SignatureLayer.eq_span_of_isotropic`.
* `BordismPresentation.SignatureLayer.maslovIndexB_threeLines`.
-/

open LinearMap.BilinForm QuadraticMap

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V} {a b : V}

/-- An isotropic subspace of a symplectic plane with a non-zero vector is the line of it. -/
theorem eq_span_of_isotropic (hω : ω.IsAlt) (hspan : ∀ w, ∃ s t : ℝ, w = s • a + t • b)
    (hab : ω a b ≠ 0) {L : Submodule ℝ V} (hL : ∀ u ∈ L, ∀ u' ∈ L, ω u u' = 0) {v : V}
    (hv : v ∈ L) (hv0 : v ≠ 0) : L = Submodule.span ℝ {v} := by
  refine le_antisymm (fun w hw => ?_) (Submodule.span_le.2 (Set.singleton_subset_iff.2 hv))
  obtain ⟨x, y, rfl⟩ := hspan v
  obtain ⟨s, t, rfl⟩ := hspan w
  have h := hL _ hv _ hw
  have hba : ω b a = -ω a b := (LinearMap.IsAlt.neg hω a b).symm
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hω a, hω b, mul_zero, add_zero, zero_add, hba] at h
  have hst : x * t = y * s := by
    have : (x * t - y * s) * ω a b = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hab)
  refine Submodule.mem_span_singleton.2 ?_
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun hy => hv0 (by simp [hy])
    have hs : s = 0 := by
      rw [zero_mul] at hst
      exact (mul_eq_zero.1 hst.symm).resolve_left hy
    exact ⟨t / y, by simp [hs, smul_smul, div_mul_cancel₀ t hy]⟩
  · refine ⟨s / x, ?_⟩
    rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ s hx,
      show s / x * y = t by field_simp; linarith]

/-- The vectors of a symplectic plane have unique coordinates. -/
theorem eq_and_eq_of_smul_add (hω : ω.IsAlt) (hab : ω a b ≠ 0) {s t s' t' : ℝ}
    (h : s • a + t • b = s' • a + t' • b) : s = s' ∧ t = t' := by
  have h1 := congrArg (fun w => ω w b) h
  have h2 := congrArg (fun w => ω a w) h
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hω a, hω b, mul_zero, add_zero, zero_add] at h1 h2
  exact ⟨mul_right_cancel₀ hab h1, mul_right_cancel₀ hab h2⟩

/-- **The Maslov index of three lines of a plane** is the sign of `x y ω b a`. -/
theorem maslovIndexB_threeLines (hω : ω.IsAlt) (hab : ω a b ≠ 0) (x y : ℝ) :
    ω.maslovIndexB (Submodule.span ℝ {a}) (Submodule.span ℝ {b})
        (Submodule.span ℝ {x • a + y • b}) =
      SignType.sign (x * y * ω b a) := by
  set L₁ := Submodule.span ℝ ({a} : Set V)
  set L₂ := Submodule.span ℝ ({b} : Set V)
  set L₃ := Submodule.span ℝ ({x • a + y • b} : Set V)
  set d : ℝ := x * y * ω b a
  have hmem : ((x • a, y • b) : V × V) ∈ maslovDomain L₁ L₂ L₃ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact Submodule.smul_mem _ x (Submodule.mem_span_singleton_self a)
    · exact Submodule.smul_mem _ y (Submodule.mem_span_singleton_self b)
    · exact Submodule.mem_span_singleton_self _
  let p : maslovDomain L₁ L₂ L₃ := ⟨(x • a, y • b), hmem⟩
  have hall : ∀ q : maslovDomain L₁ L₂ L₃, ∃ c : ℝ, q = c • p := by
    rintro ⟨⟨u, u'⟩, ⟨hu, hu'⟩, hsum⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hu
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu'
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hsum
    have hc' : (c * x) • a + (c * y) • b = s • a + t • b := by
      rw [← smul_smul, ← smul_smul, ← smul_add]
      exact hc
    obtain ⟨h1, h2⟩ := eq_and_eq_of_smul_add hω hab hc'
    exact ⟨c, Subtype.ext (Prod.ext (by simp [p, smul_smul, h1]) (by simp [p, smul_smul, h2]))⟩
  have hp : maslovForm ω L₁ L₂ L₃ p = d := by
    have h : maslovForm ω L₁ L₂ L₃ p = ω (y • b) (x • a + y • b) := by simp [maslovForm, p]
    rw [h]
    simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, hω b, d]
    ring
  have hQ : ∀ c : ℝ, maslovForm ω L₁ L₂ L₃ (c • p) = c * c * d := fun c => by
    rw [QuadraticMap.map_smul, smul_eq_mul, hp]
  have hfin : FiniteDimensional ℝ (maslovDomain L₁ L₂ L₃) :=
    Module.Finite.of_surjective (LinearMap.toSpanSingleton ℝ _ p) fun q => by
      obtain ⟨c, hc⟩ := hall q
      exact ⟨c, hc.symm⟩
  have hone : Module.finrank ℝ (maslovDomain L₁ L₂ L₃) ≤ 1 :=
    finrank_le_one p fun q => by obtain ⟨c, hc⟩ := hall q; exact ⟨c, hc.symm⟩
  have hneg : 0 ≤ d → sigNeg (maslovForm ω L₁ L₂ L₃) = 0 := fun hd => by
    have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -maslovForm ω L₁ L₂ L₃) (V := ⊤)
      fun q _ => by
        obtain ⟨c, rfl⟩ := hall q
        rw [neg_apply, hQ, neg_nonpos]
        exact mul_nonneg (mul_self_nonneg c) hd
    rw [finrank_top, sigPos_neg] at h
    omega
  have hpos : d ≤ 0 → sigPos (maslovForm ω L₁ L₂ L₃) = 0 := fun hd => by
    have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := maslovForm ω L₁ L₂ L₃) (V := ⊤)
      fun q _ => by
        obtain ⟨c, rfl⟩ := hall q
        rw [hQ]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg c) hd
    rw [finrank_top] at h
    omega
  have hdef : d ≠ 0 → Module.finrank ℝ (⊤ : Submodule ℝ (maslovDomain L₁ L₂ L₃)) = 1 :=
    fun hd => by
      have hp0 : p ≠ 0 := fun h0 => hd (by rw [← hp, h0, QuadraticMap.map_zero])
      rw [finrank_top]
      exact le_antisymm hone (Module.finrank_pos_iff_exists_ne_zero.2 ⟨p, hp0⟩)
  have hc0 : ∀ (c : ℝ), c • p ≠ 0 → 0 < c * c := fun c hc =>
    mul_self_pos.2 fun h0 => hc (by rw [h0, zero_smul])
  rw [maslovIndexB]
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have h := le_sigNeg_of_negDef (maslovForm ω L₁ L₂ L₃) (V := ⊤) fun q hq => by
      obtain ⟨c, hc⟩ := hall q.1
      have hq' : c • p ≠ 0 := fun h0 => hq (Subtype.ext (hc.trans h0))
      rw [QuadraticMap.restrict_apply, hc, neg_apply, hQ]
      nlinarith [hc0 c hq']
    have h' : sigNeg (maslovForm ω L₁ L₂ L₃) ≤ _ := sigPos_le_finrank (-maslovForm ω L₁ L₂ L₃)
    rw [hdef hd.ne] at h
    rw [sign_neg hd, hpos hd.le, show sigNeg (maslovForm ω L₁ L₂ L₃) = 1 by omega]
    rfl
  · rw [hd, sign_zero, hpos hd.le, hneg hd.ge]
    rfl
  · have h := le_sigPos_of_posDef (maslovForm ω L₁ L₂ L₃) (V := ⊤) fun q hq => by
      obtain ⟨c, hc⟩ := hall q.1
      have hq' : c • p ≠ 0 := fun h0 => hq (Subtype.ext (hc.trans h0))
      rw [QuadraticMap.restrict_apply, hc, hQ]
      exact mul_pos (hc0 c hq') hd
    have h' := sigPos_le_finrank (maslovForm ω L₁ L₂ L₃)
    rw [hdef hd.ne'] at h
    rw [sign_pos hd, hneg hd.le, show sigPos (maslovForm ω L₁ L₂ L₃) = 1 by omega]
    rfl

end BordismPresentation.SignatureLayer
