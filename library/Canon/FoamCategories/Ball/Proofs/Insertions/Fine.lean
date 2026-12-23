/-
Regular surfaces in general position over a closed set have fine neighbours of the same kind.
-/
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.FineExistence

/-!
# Fine surfaces near regular ones

A surface without critical points whose ends are in general position, which at all times is in
general position over a closed set and crosses the rim of a disc transversally at no two points
over one, has a fine surface with these properties between the same links: a small shift gives one.

## Main results

* `Canon.LinkCobordism.exists_isFine_of_regular`, `exists_isFine_of_regular_avoiding`.
-/

noncomputable section

open Set Metric

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {S : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r : ℝ} {U : Set (ℝ × ℝ)}

/-- General position over a closed set during an interval of time survives small shifts. -/
theorem exists_stable_genericOver_Icc (hU : IsClosed U) {a b : ℝ}
    (hgen : ∀ τ ∈ Icc a b, S.IsGenericOver τ U) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ T : LinkCobordism L₀ L₁,
      T.carrier = (fun q => q + w q) '' S.carrier → ∀ τ ∈ Icc a b, T.IsGenericOver τ U := by
  choose e he hmid using fun t : Icc a b => (hgen t t.2).exists_stable hU
  obtain ⟨I, hI⟩ := isCompact_Icc.elim_finite_subcover (fun t : Icc a b => ball (t : ℝ) (e t))
    (fun _ => isOpen_ball) fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, mem_ball_self (he _)⟩
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ t ∈ I, ε ≤ e t := by
    rcases I.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨t, ht, hmin⟩ := I.exists_min_image e hne
      exact ⟨e t, he t, hmin⟩
  refine ⟨ε, hε, fun w hw T hT τ hτ => ?_⟩
  obtain ⟨t, htI, hτt⟩ := mem_iUnion₂.1 (hI hτ)
  exact hmid t w (hw.mono (hle t htI)) T hT τ (by rw [mem_ball, Real.dist_eq] at hτt; exact hτt.le)

/-- A surface without critical points keeps none under small shifts. -/
theorem exists_stable_regular_all (hreg : ∀ p ∈ S.carrier, ¬ S.IsCriticalPoint p) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ T : LinkCobordism L₀ L₁,
      T.carrier = (fun q => q + w q) '' S.carrier → ∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p := by
  obtain ⟨R, hR⟩ := S.isCompact.isBounded.exists_norm_le
  obtain ⟨ε, hε, h⟩ := exists_stable_regular (T := S) (centre := 0) (radius := 2 * (|R| + 1))
    zero_le_one fun p hp _ _ => hreg p hp
  refine ⟨min ε 1, lt_min hε one_pos, fun w hw T hT q hq => h w (hw.mono (min_le_left _ _)) T hT
    0 1 (by simpa using hε.le) (by simpa using hε.le) q hq (T.mem_slab q hq) ?_⟩
  rw [hT] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  have hnorm : ‖(x + w x).1‖ ≤ |R| + 1 := (norm_fst_le _).trans <| (norm_add_le _ _).trans <|
    add_le_add ((hR x hx).trans (le_abs_self R)) ((hw.norm_le x).trans (min_le_right _ _))
  have hcoord : ∀ i : Fin 3, |(x + w x).1 i| ≤ |R| + 1 := fun i =>
    ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (x + w x).1 i)).trans hnorm
  simp only [roundDisc, shadowPoint, mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, sub_zero]
  nlinarith [sq_le_sq.2 ((hcoord 0).trans (le_abs_self (|R| + 1))),
    sq_le_sq.2 ((hcoord 1).trans (le_abs_self (|R| + 1)))]

/-- A closed set of space-time that a surface misses is missed after small shifts. -/
theorem exists_stable_avoiding {K : Set SpaceTime} (hK : IsClosed K)
    (hmiss : ∀ p ∈ S.carrier, p ∉ K) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ T : LinkCobordism L₀ L₁,
      T.carrier = (fun q => q + w q) '' S.carrier → ∀ p ∈ T.carrier, p ∉ K := by
  obtain ⟨ε, hε, hP⟩ := S.exists_size_forall hK (P := fun _ _ => False)
    fun δ w x p _ _ hx hxp hp =>
      absurd hp (hmiss p (S.isCompact.isClosed.mem_of_tendsto hxp (Filter.Eventually.of_forall hx)))
  refine ⟨ε, hε, fun w hw T hT p hp hpK => ?_⟩
  rw [hT] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  exact hP w hw x hx ⟨x + w x, hpK, by simpa using hε.le⟩

/-- A surface without critical points has a fine neighbour with the same properties that still
misses a closed set. -/
theorem exists_isFine_of_regular_avoiding {K : Set SpaceTime} (hK : IsClosed K)
    (hmiss : ∀ p ∈ S.carrier, p ∉ K) (hreg : ∀ p ∈ S.carrier, ¬ S.IsCriticalPoint p)
    (h₀ : S.IsGenericOver 0 univ) (h₁ : S.IsGenericOver 1 univ) (hU : IsClosed U)
    (hgen : ∀ τ ∈ Icc (0 : ℝ) 1, S.IsGenericOver τ U) (hr : 0 < r)
    (htrans : ∀ p ∈ S.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      ∀ v ∈ tangentSpan S.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (hinj : ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 → p.2 = q.2 →
        shadowPoint p = shadowPoint q → p = q) :
    ∃ T : LinkCobordism L₀ L₁, T.IsFine ∧ (∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, T.IsGenericOver τ U) ∧
      (∀ p ∈ T.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
        (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
        ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
          (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0) ∧
      (∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
        (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 → p.2 = q.2 →
          shadowPoint p = shadowPoint q → p = q) ∧
      ∀ p ∈ T.carrier, p ∉ K := by
  have hwin : S.IsWindow c r 0 1 :=
    ⟨hr, zero_lt_one, subset_rfl, fun p hp _ _ => hreg p hp, fun p hp _ _ => hreg p hp, htrans,
      hinj⟩
  obtain ⟨ε₁, hε₁, hw₁⟩ := hwin.exists_stable
  obtain ⟨ε₂, hε₂, hw₂⟩ := exists_stable_genericOver_Icc hU hgen
  obtain ⟨ε₃, hε₃, hw₃⟩ := exists_stable_regular_all hreg
  obtain ⟨ε₄, hε₄, hw₄⟩ := exists_stable_avoiding hK hmiss
  obtain ⟨v, hv, hT⟩ := exists_shift_forall_isFine (fun _ : Unit => S) (fun _ => h₀) (fun _ => h₁)
    (lt_min hε₁ (lt_min (lt_min hε₂ hε₄) hε₃))
  obtain ⟨T, -, hcar, -, hfine⟩ := hT ()
  have hW := hw₁ v (hv.mono (min_le_left _ _)) T hcar 0 1 subset_rfl (by simpa using hε₁.le)
    (by simpa using hε₁.le)
  exact ⟨T, hfine, hw₃ v (hv.mono ((min_le_right _ _).trans (min_le_right _ _))) T hcar,
    hw₂ v (hv.mono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) T hcar,
    hW.rim_transverse, hW.rim_injective,
    hw₄ v (hv.mono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) T hcar⟩

/-- **A surface without critical points has a fine neighbour with the same properties**: generic
over the closed set at all times, the rim crossed transversally and at no two points over one. -/
theorem exists_isFine_of_regular (hreg : ∀ p ∈ S.carrier, ¬ S.IsCriticalPoint p)
    (h₀ : S.IsGenericOver 0 univ) (h₁ : S.IsGenericOver 1 univ) (hU : IsClosed U)
    (hgen : ∀ τ ∈ Icc (0 : ℝ) 1, S.IsGenericOver τ U) (hr : 0 < r)
    (htrans : ∀ p ∈ S.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      ∀ v ∈ tangentSpan S.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (hinj : ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 → p.2 = q.2 →
        shadowPoint p = shadowPoint q → p = q) :
    ∃ T : LinkCobordism L₀ L₁, T.IsFine ∧ (∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, T.IsGenericOver τ U) ∧
      (∀ p ∈ T.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
        (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
        ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
          (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0) ∧
      ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
        (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 → p.2 = q.2 →
          shadowPoint p = shadowPoint q → p = q := by
  obtain ⟨T, hfine, hreg', hgen', htrans', hinj', -⟩ := exists_isFine_of_regular_avoiding
    isClosed_empty (fun _ _ => notMem_empty _) hreg h₀ h₁ hU hgen hr htrans hinj
  exact ⟨T, hfine, hreg', hgen', htrans', hinj'⟩

end Canon.LinkCobordism

end
