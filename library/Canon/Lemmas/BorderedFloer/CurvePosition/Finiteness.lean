/-
Finitely many translates of a compact piece meet another.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.SelfMeeting

/-!
# Finiteness of meetings

Only finitely many translates of one period of a curve in the disc meet one period of another.
Hence a tight line meets its translates at finitely many pairs of parameters in one period.

## Main results

* `BorderedFloer.CurvePosition.finite_translates_meeting`: proper discontinuity on two periods.
* `BorderedFloer.CurvePosition.IsTightLine.finite_selfIntersections`: finitely many double points.
-/

open Set

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus

variable {W W' : FreeGroup (Fin 2)} {L L' : ℝ → ℝ × ℝ}

/-- A compact piece of the disc stays away from the circle. -/
theorem exists_pos_le_form_of_isCompact {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hd : K ⊆ disc) :
    ∃ δ > 0, ∀ z ∈ K, δ ≤ form (1, z) (1, z) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  have hc : Continuous fun z : ℝ × ℝ => form (1, z) (1, z) := by
    unfold form
    fun_prop
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  exact ⟨_, (mem_disc_iff.1 (hd hz₀)).2, fun z hz => hmin hz⟩

/-- One period of a curve in the disc stays away from the circle. -/
theorem exists_pos_le_form (hL : IsEquivariantCurve W L) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ form (1, L t) (1, L t) :=
  let ⟨δ, hδ, hle⟩ := exists_pos_le_form_of_isCompact
    (isCompact_Icc.image hL.1) (image_subset_iff.2 fun t _ => hL.2.1 t)
  ⟨δ, hδ, fun _ ht => hle _ (mem_image_of_mem L ht)⟩

/-- Only finitely many translates of one compact piece of the disc meet another. -/
theorem finite_translates_of_isCompact {K K' : Set (ℝ × ℝ)} (hK : IsCompact K) (hd : K ⊆ disc)
    (hK' : IsCompact K') (hd' : K' ⊆ disc) :
    {g | ∃ z ∈ K, ∃ w ∈ K', z = act g w}.Finite := by
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_form_of_isCompact hK hd
  obtain ⟨δ', hδ', hle'⟩ := exists_pos_le_form_of_isCompact hK' hd'
  set k := 4 / δ' + 2
  refine (finite_fst_le (k * (2 / δ + 1))).subset ?_
  rintro g ⟨z, hz, w, hw, e⟩
  have htw := timelike_boost g (mem_disc_iff.1 (hd' hw))
  set a := (boost g (1, w)).1
  have e1 : a • ((1 : ℝ), z) = boost g (1, w) := by
    rw [e]
    exact smul_pr htw.1.ne'
  have ha : a ≤ 2 / δ + 1 := by
    have h1 := congrArg (fun x => form x x) e1
    simp only [form_smul_left, form_smul_right, form_boost] at h1
    have h2 : form (1, w) (1, w) ≤ 2 := by
      simp [form]
      nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    have h3 : a ^ 2 ≤ 2 / δ := by
      rw [le_div_iff₀ hδ]
      nlinarith [hle z hz, sq_nonneg a]
    nlinarith [sq_nonneg (a - 1), htw.1, div_pos (two_pos (α := ℝ)) hδ]
  have hk : 2 < k := by
    have : 0 < 4 / δ' := by positivity
    linarith
  have hv : Causal (k • ((1 : ℝ), w) - origin) := by
    refine ⟨by simp [origin]; linarith, ?_⟩
    have h1 := hle' w hw
    have h2 : δ' * k = 4 + 2 * δ' := by
      simp only [k]
      field_simp
    simp [form, origin] at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg k)]
  have h1 := (causal_boost g hv).1
  simp only [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h1
  show (boost g origin).1 ≤ _
  nlinarith

/-- Only finitely many translates of one period of a curve meet one period of another. -/
theorem finite_translates_meeting (hL : IsEquivariantCurve W L) (hL' : IsEquivariantCurve W' L') :
    {g | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, L s = act g (L' t)}.Finite :=
  (finite_translates_of_isCompact (isCompact_Icc.image hL.1) (image_subset_iff.2 fun s _ => hL.2.1 s)
      (isCompact_Icc.image hL'.1) (image_subset_iff.2 fun t _ => hL'.2.1 t)).subset
    fun _ ⟨_, hs, _, ht, e⟩ => ⟨_, mem_image_of_mem L hs, _, mem_image_of_mem L' ht, e⟩

/-- A lift that meets each translate off the powers at most once meets itself finitely often. -/
theorem IsTightLine.finite_selfIntersections (hT : IsTightLine W L) :
    (selfIntersections fun t => proj (L t)).Finite := by
  refine Set.Finite.subset (((finite_translates_meeting hT.equivariant hT.equivariant).inter_of_left
    {g | ∀ n : ℤ, g ≠ W ^ n}).biUnion fun g hg => Set.Subsingleton.finite (s := {x : ℝ × ℝ |
      L x.1 = act g (L x.2)}) fun x hx y hy => ?_) ?_
  · obtain ⟨h1, h2⟩ := (hT.meet g hg.2 _ _ hx).1 _ _ hy
    exact Prod.ext h1.symm h2.symm
  · rintro x ⟨h1, h2, h3, p, hp⟩
    obtain ⟨g, hg, -⟩ := (proj_eq_proj_add_iff (hT.equivariant.2.1 x.1) (hT.equivariant.2.1 x.2)
      p).1 hp
    refine mem_biUnion (x := g) ⟨⟨_, ⟨h1, by linarith⟩, _, ⟨by linarith, h3.le⟩, hg⟩, ?_⟩ hg
    rintro n rfl
    rw [← hT.equivariant.apply_add_intCast] at hg
    have e : x.1 = x.2 + n := hT.injective hg
    have : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast this : |n| < 1), Int.cast_zero, add_zero] at e
    exact h2.ne e

end BorderedFloer.CurvePosition
