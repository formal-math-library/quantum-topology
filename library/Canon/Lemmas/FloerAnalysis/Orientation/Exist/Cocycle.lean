/-
The sign by which gluing changes orientations of normal forms, and its cocycle identity.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Nesting
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignConstant

/-!
# Gluing signs

For orientations of the normal forms with the ends `a, b`, `b, c` and `a, c`, the orientation of
a glued pair differs from the product of the two by the sign of reordering and one sign that
depends only on the three orientations.  These signs satisfy the cocycle identity.

## Main definitions

* `FloerAnalysis.Orientation.IsGlueSign`: that sign.

## Main results

* `FloerAnalysis.Orientation.IsModelSign.exists_isGlueSign`: it exists.
* `FloerAnalysis.Orientation.IsGlueSign.cocycle`: the identity.
-/

open scoped Topology
open Set Filter HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- `κ` is the sign by which gluing at the common end `b` multiplies the orientations `sab` and
`sbc` into `sac`, next to the sign of reordering. -/
def IsGlueSign (a b c : Fin d → ℝ)
    (sab sbc sac : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) (κ : ℤ) : Prop :=
  ∀ (R : ℝ) (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f f' : StripBorder d),
    IsPotential a b S → IsStatic a b R S → IsPotential b c S' → IsStatic b c R S' →
    IsModelFraming f S → IsModelFraming f' S' →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, IsModelFraming (gluedBorder f f' T) (glueField S S' T) ∧
        sac (glueField S S' T) (gluedBorder f f' T) =
          κ * ((-1) ^ (f.m * (f'.m + f'.n)) * (sab S f * sbc S' f'))

/-- The level of a glued border. -/
theorem gluedBorder_level (f f' : StripBorder d) (T : ℝ) :
    (gluedBorder f f' T).m = f.m + f'.m ∧ (gluedBorder f f' T).n = f.n + f'.n := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := f'
  exact ⟨rfl, rfl⟩

/-- The square of a power of minus one. -/
theorem neg_one_pow_mul_self (k : ℕ) : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by
  rw [← mul_pow]
  norm_num

/-- A sign squares to one. -/
theorem mul_self_of_eq_one_or {z : ℤ} (h : z = 1 ∨ z = -1) : z * z = 1 := by
  rcases h with rfl | rfl <;> rfl

variable {a b c e : Fin d → ℝ}
  {sab sbc sac : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- The value of a gluing sign at one pair, for one pair of framings. -/
def IsGlueValue (sab sbc sac : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f f' : StripBorder d) (κ : ℤ) : Prop :=
  ∃ T₀ : ℝ, ∀ T ≥ T₀, IsModelFraming (gluedBorder f f' T) (glueField S S' T) ∧
    sac (glueField S S' T) (gluedBorder f f' T) =
      κ * ((-1) ^ (f.m * (f'.m + f'.n)) * (sab S f * sbc S' f'))

section Value

variable (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) (hab : IsModelSign a b sab)
  (hbc : IsModelSign b c sbc) (hac : IsModelSign a c sac) {R : ℝ}
  {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S)
  (hR : IsStatic a b R S) (hS' : IsPotential b c S') (hR' : IsStatic b c R S')

include ha hb hc hab hbc hac hS hR hS' hR'

/-- For large times of gluing the value does not change. -/
theorem exists_isGlueValue {f f' : StripBorder d} (hf : IsModelFraming f S)
    (hf' : IsModelFraming f' S') :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ IsGlueValue sab sbc sac S S' f f' κ := by
  obtain ⟨T₀, hT₀⟩ := exists_isFraming_gluedBorder (K := (univ : Set Unit)) isCompact_univ ha hb hc
    (S := fun _ => S) (S' := fun _ => S') (fun _ _ => ⟨hS, hR⟩) (fun _ _ => ⟨hS', hR'⟩)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simp [hε.le])
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simp [hε.le])
    (fun _ _ => hf) (fun _ _ => hf')
  set T₁ := max T₀ (|R| + 1)
  have hT₁ : ∀ {T}, T₁ ≤ T → |R| < T ∧ IsModelFraming (gluedBorder f f' T) (glueField S S' T) :=
    fun {T} hT => ⟨by linarith [le_max_right T₀ (|R| + 1)],
      hT₀ T ((le_max_left _ _).trans hT) () (mem_univ _)⟩
  set ρ := (-1 : ℤ) ^ (f.m * (f'.m + f'.n)) * (sab S f * sbc S' f') with hρdef
  have hρ : ρ = 1 ∨ ρ = -1 := Int.isUnit_iff.1 <| by
    rw [hρdef]
    exact (isUnit_one.neg.pow _).mul ((Int.isUnit_iff.2 (hab.eq_one_or _ _ hS hf)).mul
      (Int.isUnit_iff.2 (hbc.eq_one_or _ _ hS' hf')))
  refine ⟨sac (glueField S S' T₁) (gluedBorder f f' T₁) * ρ, ?_, T₁, fun T hT => ⟨(hT₁ hT).2, ?_⟩⟩
  · rcases hac.eq_one_or _ _ (hS.glue hR hS' hR' (hT₁ le_rfl).1) (hT₁ le_rfl).2 with h | h <;>
      rcases hρ with hρ | hρ <;> simp [h, hρ]
  · rw [mul_assoc, mul_self_of_eq_one_or hρ, mul_one]
    refine hac.gluedBorder_eq ha hc hS hR hS' hR' f f' hf.1 hf.2.1 hf'.1 hf'.2.1 (hT₁ le_rfl).1
      (hT₁ hT).1 fun U hU => (hT₁ ?_).2
    rw [uIcc_of_le hT] at hU
    exact hU.1

/-- The value is the same for all framings. -/
theorem isGlueValue_congr {f f' g g' : StripBorder d} (hf : IsModelFraming f S)
    (hf' : IsModelFraming f' S') (hg : IsModelFraming g S) (hg' : IsModelFraming g' S') {κ : ℤ}
    (h : IsGlueValue sab sbc sac S S' f f' κ) : IsGlueValue sab sbc sac S S' g g' κ := by
  obtain ⟨T₀, hT₀⟩ := h
  obtain ⟨T₁, hT₁⟩ := exists_relSign_gluedBorder ha hb hc hS hR hS' hR' hf hg hf' hg'
  obtain ⟨T₂, hT₂⟩ := exists_isFraming_gluedBorder (K := (univ : Set Unit)) isCompact_univ ha hb hc
    (S := fun _ => S) (S' := fun _ => S') (fun _ _ => ⟨hS, hR⟩) (fun _ _ => ⟨hS', hR'⟩)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simp [hε.le])
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simp [hε.le])
    (fun _ _ => hg) (fun _ _ => hg')
  refine ⟨max (max T₀ T₁) (max T₂ (|R| + 1)), fun T hT => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  have hfr := hT₂ T hT.2.1 () (mem_univ _)
  obtain ⟨hfr', hv⟩ := hT₀ T hT.1.1
  refine ⟨hfr, ?_⟩
  rw [hac.mul_relSign _ _ _ (hS.glue hR hS' hR' (by linarith [hT.2.2])) hfr' hfr, hv, hT₁ T hT.1.2,
    hab.mul_relSign S f g hS hf hg, hbc.mul_relSign S' f' g' hS' hf' hg']
  have hidx : f'.n + g'.m = g'.n + f'.m := Border.IsFraming.index_eq
    (T0 := targetSubmodule d) (Q0 := stripForms d)
    ((stripModel d).realises b c S' hb hc hS').isLinearMap hf' hg'
  have hpar : ((-1 : ℤ) ^ (f.m * (f'.m + f'.n))) * (-1) ^ ((f.m + g.m) * (f'.m + f'.n)) =
      (-1) ^ (g.m * (g'.m + g'.n)) := by
    have he : ((-1 : ℤ) ^ (g'.m + g'.n)) = (-1) ^ (f'.m + f'.n) := by
      have : g'.m + g'.n + (2 * f'.m) = f'.m + f'.n + 2 * g'.m := by omega
      have h2 := congrArg (fun k => ((-1 : ℤ) ^ k)) this
      simpa [pow_add, pow_mul] using h2
    have hsq := neg_one_pow_mul_self (f.m * (f'.m + f'.n))
    rw [mul_comm g.m, pow_mul (-1 : ℤ) (g'.m + g'.n) g.m, he, ← pow_mul, add_mul, pow_add, ← mul_assoc, hsq, one_mul,
      mul_comm (f'.m + f'.n)]
  rw [← hpar]
  ring

end Value

/-- A value of the gluing sign is determined by its large times. -/
theorem IsGlueValue.unique {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f f' : StripBorder d}
    (hab : IsModelSign a b sab) (hbc : IsModelSign b c sbc) (hS : IsPotential a b S)
    (hS' : IsPotential b c S') (hf : IsModelFraming f S) (hf' : IsModelFraming f' S') {κ κ' : ℤ}
    (h : IsGlueValue sab sbc sac S S' f f' κ) (h' : IsGlueValue sab sbc sac S S' f f' κ') :
    κ = κ' := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨T', hT'⟩ := h'
  have := (hT (max T T') (le_max_left _ _)).2.symm.trans (hT' _ (le_max_right _ _)).2
  refine mul_right_cancel₀ ?_ this
  rcases hab.eq_one_or S f hS hf with h | h <;> rcases hbc.eq_one_or S' f' hS' hf' with h' | h' <;>
    simp [h, h']

/-- **Gluing signs exist.** -/
theorem IsModelSign.exists_isGlueSign (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (hab : IsModelSign a b sab) (hbc : IsModelSign b c sbc) (hac : IsModelSign a c sac) :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ IsGlueSign a b c sab sbc sac κ := by
  obtain ⟨S₀, hS₀, hR₀⟩ := exists_static_potential a b
  obtain ⟨S₀', hS₀', hR₀'⟩ := exists_static_potential b c
  have hfr : ∀ {x y : Fin d → ℝ} {S}, IsGeneric x → IsGeneric y → IsPotential x y S →
      ∃ f, IsModelFraming f S := fun hx hy hS =>
    (realisation d).exists_framing ((stripModel d).realises _ _ _ hx hy hS)
      ((stripModel d).isFredholm _ _ _ hx hy hS)
  obtain ⟨f₀, hf₀⟩ := hfr ha hb hS₀
  obtain ⟨f₀', hf₀'⟩ := hfr hb hc hS₀'
  obtain ⟨κ, hκ, hv₀⟩ := exists_isGlueValue ha hb hc hab hbc hac hS₀ hR₀ hS₀' hR₀' hf₀ hf₀'
  refine ⟨κ, hκ, fun R S S' f f' hS hR hS' hR' hf hf' => ?_⟩
  set R₁ := max R 1
  let P : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ p => (1 - τ) • S₀ p + τ • S p
  let P' : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ p => (1 - τ) • S₀' p + τ • S' p
  have seg : ∀ {x y : Fin d → ℝ} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {r : ℝ},
      IsPotential x y A → IsStatic x y 1 A → IsPotential x y B → IsStatic x y r B →
      (∀ τ ∈ Icc (0 : ℝ) 1, IsPotential x y (fun p => (1 - τ) • A p + τ • B p) ∧
        IsStatic x y (max r 1) fun p => (1 - τ) • A p + τ • B p) ∧
      IsSupContinuous (fun τ p => (1 - τ) • A p + τ • B p) (Icc (0 : ℝ) 1) := by
    intro x y A B r hA hA' hB hB'
    obtain ⟨C, hC⟩ := hA.exists_bound
    obtain ⟨C', hC'⟩ := hB.exists_bound
    refine ⟨fun τ hτ => ⟨convex_isPotential x y hA hB (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ),
      fun s t => ?_⟩, isSupContinuous_segment continuousOn_id (C := C' + C)
        fun p hp => (norm_sub_le _ _).trans (add_le_add (hC' p hp) (hC p hp))⟩
    have e₁ := (hA'.mono (le_max_right r 1)) s t
    have e₂ := (hB'.mono (le_max_left r 1)) s t
    exact ⟨fun ht => by simp only [e₁.1 ht, e₂.1 ht]; module,
      fun ht => by simp only [e₁.2 ht, e₂.2 ht]; module⟩
  obtain ⟨hP, hPc⟩ := seg hS₀ hR₀ hS hR
  obtain ⟨hP', hPc'⟩ := seg hS₀' hR₀' hS' hR'
  choose! k hk hkv using fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) =>
    show ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ g g', IsModelFraming g (P τ) → IsModelFraming g' (P' τ) →
        IsGlueValue sab sbc sac (P τ) (P' τ) g g' k by
      obtain ⟨g, hg⟩ := hfr ha hb (hP τ hτ).1
      obtain ⟨g', hg'⟩ := hfr hb hc (hP' τ hτ).1
      obtain ⟨k, hk, hv⟩ := exists_isGlueValue ha hb hc hab hbc hac (hP τ hτ).1 (hP τ hτ).2
        (hP' τ hτ).1 (hP' τ hτ).2 hg hg'
      exact ⟨k, hk, fun g₁ g₁' h₁ h₁' => isGlueValue_congr ha hb hc hab hbc hac (hP τ hτ).1
        (hP τ hτ).2 (hP' τ hτ).1 (hP' τ hτ).2 hg hg' h₁ h₁' hv⟩
  have hloc : ContinuousOn k (Icc 0 1) := by
    intro τ₀ hτ₀
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => k τ₀) continuousWithinAt_const
      ?_ rfl
    obtain ⟨g, hg⟩ := hfr ha hb (hP τ₀ hτ₀).1
    obtain ⟨g', hg'⟩ := hfr hb hc (hP' τ₀ hτ₀).1
    have hev : ∀ {x y : Fin d → ℝ} {Q : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        {q : StripBorder d}, IsGeneric x → IsGeneric y →
        (∀ τ ∈ Icc (0 : ℝ) 1, IsPotential x y (Q τ)) → IsSupContinuous Q (Icc 0 1) →
        IsModelFraming q (Q τ₀) → ∀ᶠ τ in 𝓝[Icc 0 1] τ₀, IsModelFraming q (Q τ) := fun hx hy hQ hQc =>
      (realisation d).eventually_isFraming (fun τ hτ => (stripModel d).realises _ _ _ hx hy (hQ τ hτ))
        (fun τ hτ => (stripModel d).isFredholm _ _ _ hx hy (hQ τ hτ))
        ((stripModel d).continuousOn _ _ _ _ hx hy hQ hQc) hτ₀
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hev ha hb (fun τ hτ => (hP τ hτ).1) hPc hg).and
        (hev hb hc (fun τ hτ => (hP' τ hτ).1) hPc' hg'))
    filter_upwards [inter_mem_nhdsWithin (Icc (0 : ℝ) 1) (Metric.ball_mem_nhds τ₀ hδ)] with τ hτ
    have hsub : uIcc τ₀ τ ⊆ Icc (0 : ℝ) 1 := (ordConnected_Icc.uIcc_subset hτ₀ hτ.1)
    have hin : ∀ σ ∈ uIcc τ₀ τ, IsModelFraming g (P σ) ∧ IsModelFraming g' (P' σ) := fun σ hσ =>
      hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq]
        refine lt_of_le_of_lt (Set.abs_sub_left_of_mem_uIcc hσ) ?_
        simpa [Real.dist_eq, abs_sub_comm] using hτ.2, hsub hσ⟩
    obtain ⟨T₀, hT₀⟩ := exists_isFraming_gluedBorder (K := uIcc τ₀ τ) isCompact_uIcc ha hb hc
      (R := R₁) (fun σ hσ => hP σ (hsub hσ)) (fun σ hσ => hP' σ (hsub hσ))
      (hPc.comp continuousOn_id hsub) (hPc'.comp continuousOn_id hsub)
      (fun σ hσ => (hin σ hσ).1) fun σ hσ => (hin σ hσ).2
    obtain ⟨T₁, hT₁⟩ := hkv τ₀ hτ₀ g g' hg hg'
    refine (hkv τ hτ.1 g g' (hin τ right_mem_uIcc).1 (hin τ right_mem_uIcc).2).unique hab hbc
      (hP τ hτ.1).1 (hP' τ hτ.1).1 (hin τ right_mem_uIcc).1 (hin τ right_mem_uIcc).2
      ⟨max (max T₀ T₁) (|R₁| + 1), fun T hT => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hT
    refine ⟨hT₀ T hT.1.1 τ right_mem_uIcc, ?_⟩
    rw [hac.eq_of_framing ha hc (S := fun σ => glueField (P σ) (P' σ) T) (u := τ₀)
        (fun σ hσ => (hP σ (hsub hσ)).1.glue (hP σ (hsub hσ)).2 (hP' σ (hsub hσ)).1
          (hP' σ (hsub hσ)).2 (show |R₁| < T by linarith [hT.2]))
        (((hPc.comp continuousOn_id hsub)).glue (hPc'.comp continuousOn_id hsub) T)
        (fun σ hσ => hT₀ T hT.1.1 σ hσ),
      (hT₁ T hT.1.2).2,
      hab.eq_of_framing ha hb (u := τ₀) (fun σ hσ => (hP σ (hsub hσ)).1)
        (hPc.comp continuousOn_id hsub) fun σ hσ => (hin σ hσ).1,
      hbc.eq_of_framing hb hc (u := τ₀) (fun σ hσ => (hP' σ (hsub hσ)).1)
        (hPc'.comp continuousOn_id hsub) fun σ hσ => (hin σ hσ).2]
  have h01 : k 0 = k 1 :=
    isPreconnected_Icc.constant hloc (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hP0 : P 0 = S₀ := funext fun p => by simp only [P]; module
  have hP0' : P' 0 = S₀' := funext fun p => by simp only [P']; module
  have hP1 : P 1 = S := funext fun p => by simp only [P]; module
  have hP1' : P' 1 = S' := funext fun p => by simp only [P']; module
  have e₀ : k 0 = κ := by
    have := hkv 0 (left_mem_Icc.2 zero_le_one) f₀ f₀' (by rwa [hP0]) (by rwa [hP0'])
    rw [hP0, hP0'] at this
    exact this.unique hab hbc hS₀ hS₀' hf₀ hf₀' hv₀
  have := hkv 1 (right_mem_Icc.2 zero_le_one) f f' (by rwa [hP1]) (by rwa [hP1'])
  rwa [hP1, hP1', ← h01, e₀] at this

/-- **The cocycle identity.** -/
theorem IsGlueSign.cocycle (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (he : IsGeneric e)
    {sce sae sbe : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hab : IsModelSign a b sab) (hbc : IsModelSign b c sbc) (hce : IsModelSign c e sce)
    (hae : IsModelSign a e sae) {k₁ k₂ k₃ k₄ : ℤ} (h₁ : IsGlueSign a b c sab sbc sac k₁)
    (h₂ : IsGlueSign a c e sac sce sae k₂) (h₃ : IsGlueSign b c e sbc sce sbe k₃)
    (h₄ : IsGlueSign a b e sab sbe sae k₄) : k₁ * k₂ = k₃ * k₄ := by
  obtain ⟨S₁, hS₁, hR₁⟩ := exists_static_potential a b
  obtain ⟨S₂, hS₂, hR₂⟩ := exists_static_potential b c
  obtain ⟨S₃, hS₃, hR₃⟩ := exists_static_potential c e
  have hfr : ∀ {x y : Fin d → ℝ} {S}, IsGeneric x → IsGeneric y → IsPotential x y S →
      ∃ f, IsModelFraming f S := fun hx hy hS =>
    (realisation d).exists_framing ((stripModel d).realises _ _ _ hx hy hS)
      ((stripModel d).isFredholm _ _ _ hx hy hS)
  obtain ⟨f, hf⟩ := hfr ha hb hS₁
  obtain ⟨g, hg⟩ := hfr hb hc hS₂
  obtain ⟨h, hh⟩ := hfr hc he hS₃
  obtain ⟨L, hL⟩ := exists_isFraming_gluedBorder_left ha hb hc he hS₁ hR₁ hS₂ hR₂ hS₃ hR₃ hf hg hh
  obtain ⟨L', hL'⟩ :=
    exists_isFraming_gluedBorder_right ha hb hc he hS₁ hR₁ hS₂ hR₂ hS₃ hR₃ hf hg hh
  obtain ⟨A, hA⟩ := h₁ 1 S₁ S₂ f g hS₁ hR₁ hS₂ hR₂ hf hg
  obtain ⟨B, hB⟩ := h₃ 1 S₂ S₃ g h hS₂ hR₂ hS₃ hR₃ hg hh
  set L₀ := max (max L L') (max (max A B) 2)
  set T := 2 * L₀ with hTdef
  set U := 3 * L₀ with hUdef
  have hL₀ : L ≤ L₀ ∧ L' ≤ L₀ ∧ A ≤ L₀ ∧ B ≤ L₀ ∧ 2 ≤ L₀ :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨hLL, hLL', hAL, hBL, h2L⟩ := hL₀
  have h1T : |(1 : ℝ)| < T := by rw [abs_one]; linarith
  have hUT : |(1 : ℝ) + T| < U := by rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨hfg, vfg⟩ := hA T (by linarith)
  obtain ⟨hgh, vgh⟩ := hB T (by linarith)
  have hXl := hS₁.glue hR₁ hS₂ hR₂ h1T
  have hXr := hS₂.glue hR₂ hS₃ hR₃ h1T
  have sXl := hR₁.glue hR₂ h1T
  have sXr := hR₂.glue hR₃ h1T
  have hR₁' := hR₁.mono (show (1 : ℝ) ≤ 1 + T by linarith)
  have hR₃' := hR₃.mono (show (1 : ℝ) ≤ 1 + T by linarith)
  obtain ⟨A', hA'⟩ := h₂ (1 + T) _ S₃ _ h hXl sXl hS₃ hR₃' hfg hh
  obtain ⟨B', hB'⟩ := h₄ (1 + T) S₁ _ f _ hS₁ hR₁' hXr sXr hf hgh
  -- the two nestings, the outer time moved to `U`
  have hl := (hA' (max A' U) (le_max_left _ _)).2
  rw [hae.gluedBorder_eq ha he hXl sXl hS₃ hR₃' _ h hfg.1 hfg.2.1 hh.1 hh.2.1 hUT
    (hUT.trans_le (le_max_right A' U)) (fun V hV => hL T V (by linarith) (by
      rw [uIcc_of_le (le_max_right _ _)] at hV; linarith [hV.1])), vfg,
    (gluedBorder_level f g T).1] at hl
  have hr := (hB' (max B' U) (le_max_left _ _)).2
  rw [hae.gluedBorder_eq ha he hS₁ hR₁' hXr sXr f _ hf.1 hf.2.1 hgh.1 hgh.2.1 hUT
    (hUT.trans_le (le_max_right B' U)) (fun V hV => hL' T V (by linarith) (by
      rw [uIcc_of_le (le_max_right _ _)] at hV; linarith [hV.1])), vgh,
    (gluedBorder_level g h T).1, (gluedBorder_level g h T).2] at hr
  -- they agree up to a translation and a bracketing
  obtain ⟨P, Q, W, eL, eR⟩ := gluedBorder_nested f g h (T := T) (U := U)
    (by rw [hTdef, hUdef]; ring)
  have hY := hXl.glue sXl hS₃ hR₃' hUT
  have hYfr := hL T U (by linarith) (by linarith)
  have hY' := hS₁.glue hR₁' hXr sXr hUT
  have hYfr' := hL' T U (by linarith) (by linarith)
  have epot : (fun q => glueField (glueField S₁ S₂ T) S₃ U (q.1, q.2 - T)) =
      glueField S₁ (glueField S₂ S₃ T) U :=
    funext fun q => (glueField_nested hR₁ hR₂ hR₃ (by rw [hTdef, hUdef]; ring)
      (by rw [abs_one]; linarith) q).symm
  have hmove := hae.translate (stripModel d) ha he T _ hY hYfr
  rw [epot, eL] at hmove
  have hlin := ((stripModel d).realises a e _ ha he hY').isLinearMap
  rw [eR] at hYfr' hr
  obtain ⟨hassoc, hrel⟩ := relSign_append_assoc (T0 := targetSubmodule d) (Q0 := stripForms d)
    hlin hYfr'
  have hrel' : modelRelSign _ _ _ = 1 := hrel
  rw [hae.mul_relSign _ _ _ hY' hassoc hYfr', hrel', mul_one, hmove, hl] at hr
  have hsf := hab.eq_one_or S₁ f hS₁ hf
  have hsg := hbc.eq_one_or S₂ g hS₂ hg
  have hsh := hce.eq_one_or S₃ h hS₃ hh
  set σ := (-1 : ℤ) ^ (f.m * (g.m + g.n)) * ((-1) ^ (f.m * (h.m + h.n)) *
    (-1) ^ (g.m * (h.m + h.n))) * (sab S₁ f * (sbc S₂ g * sce S₃ h))
  have e₁ : k₁ * k₂ * σ = k₃ * k₄ * σ := by
    have a1 : ((-1 : ℤ) ^ ((f.m + g.m) * (h.m + h.n))) =
        (-1) ^ (f.m * (h.m + h.n)) * (-1) ^ (g.m * (h.m + h.n)) := by rw [add_mul, pow_add]
    have a2 : ((-1 : ℤ) ^ (f.m * (g.m + h.m + (g.n + h.n)))) =
        (-1) ^ (f.m * (g.m + g.n)) * (-1) ^ (f.m * (h.m + h.n)) := by rw [← pow_add]; ring_nf
    rw [a1, a2] at hr
    linear_combination hr
  refine mul_right_cancel₀ ?_ e₁
  rcases hsf with h1 | h1 <;> rcases hsg with h2 | h2 <;> rcases hsh with h3 | h3 <;>
    simp [σ, h1, h2, h3]

end FloerAnalysis.Orientation
