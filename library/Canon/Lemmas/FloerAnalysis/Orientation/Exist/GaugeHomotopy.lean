/-
Changes of frame that are one on the boundary of the strip are joined to the identity.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeFill
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Ends
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.PlaneHomotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Potentials

/-!
# Homotopies of changes of frame

A change is a smooth field of invertible complex linear maps that is one on the two edges and
tends to one at the two ends.  It is first made one beyond a finite time, then constant near the
edges, and then contracted in the plane; the path so obtained is continuous, with its first
derivatives, uniformly on the strip, so the potentials changed by it form such a path too.

## Main definitions

* `FloerAnalysis.Orientation.IsChange`: the changes.
* `FloerAnalysis.Orientation.ChangeJoined`: joined by a uniformly continuous path of changes.

## Main results

* `FloerAnalysis.Orientation.IsChange.joined_one`: every change is joined to one.
* `FloerAnalysis.Orientation.IsChange.isPotential`,
  `FloerAnalysis.Orientation.isSupContinuous_changePotential`: the changed potentials.
-/

open Set Filter HeegaardFloer
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-! ### Uniform continuity of families -/

section Families

variable {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F] {K : Set P}

/-- Sums of uniformly continuous families. -/
theorem IsSupContinuous.add {S S' : P → ℝ × ℝ → F} (hS : IsSupContinuous S K)
    (hS' : IsSupContinuous S' K) : IsSupContinuous (fun τ p => S τ p + S' τ p) K := by
  intro τ₀ hτ₀ ε hε
  filter_upwards [hS τ₀ hτ₀ (ε / 2) (half_pos hε), hS' τ₀ hτ₀ (ε / 2) (half_pos hε)]
    with τ h h' p hp
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (h p hp) (h' p hp)).trans_eq (add_halves ε))

/-- Differences of uniformly continuous families. -/
theorem IsSupContinuous.sub {S S' : P → ℝ × ℝ → F} (hS : IsSupContinuous S K)
    (hS' : IsSupContinuous S' K) : IsSupContinuous (fun τ p => S τ p - S' τ p) K := by
  intro τ₀ hτ₀ ε hε
  filter_upwards [hS τ₀ hτ₀ (ε / 2) (half_pos hε), hS' τ₀ hτ₀ (ε / 2) (half_pos hε)]
    with τ h h' p hp
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (h p hp) (h' p hp)).trans_eq (add_halves ε))

variable {R : Type*} [NormedRing R]

/-- Products of uniformly continuous families of bounded fields. -/
theorem IsSupContinuous.mul {S S' : P → ℝ × ℝ → R} (hS : IsSupContinuous S K)
    (hS' : IsSupContinuous S' K) (hb : ∀ τ ∈ K, ∃ C, ∀ p ∈ strip, ‖S τ p‖ ≤ C)
    (hb' : ∀ τ ∈ K, ∃ C, ∀ p ∈ strip, ‖S' τ p‖ ≤ C) :
    IsSupContinuous (fun τ p => S τ p * S' τ p) K := by
  intro τ₀ hτ₀ ε hε
  obtain ⟨C, hC⟩ := hb τ₀ hτ₀
  obtain ⟨C', hC'⟩ := hb' τ₀ hτ₀
  set k := |C| + |C'| + 1
  have hk : 0 < k := by positivity
  set η := min 1 (ε / k)
  have hη : 0 < η := lt_min one_pos (by positivity)
  filter_upwards [hS τ₀ hτ₀ η hη, hS' τ₀ hτ₀ η hη] with τ h h' p hp
  have e : S τ p * S' τ p - S τ₀ p * S' τ₀ p = (S τ p - S τ₀ p) * (S' τ p - S' τ₀ p) +
      (S τ p - S τ₀ p) * S' τ₀ p + S τ₀ p * (S' τ p - S' τ₀ p) := by noncomm_ring
  rw [e]
  refine norm_add₃_le.trans ?_
  calc ‖(S τ p - S τ₀ p) * (S' τ p - S' τ₀ p)‖ + ‖(S τ p - S τ₀ p) * S' τ₀ p‖ +
        ‖S τ₀ p * (S' τ p - S' τ₀ p)‖
      ≤ η * 1 + η * |C'| + |C| * η := by
        gcongr
        · exact (norm_mul_le _ _).trans (mul_le_mul (h p hp) ((h' p hp).trans (min_le_left _ _))
            (norm_nonneg _) hη.le)
        · exact (norm_mul_le _ _).trans (mul_le_mul (h p hp) ((hC' p hp).trans (le_abs_self _))
            (norm_nonneg _) hη.le)
        · exact (norm_mul_le _ _).trans (mul_le_mul ((hC p hp).trans (le_abs_self _)) (h' p hp)
            (norm_nonneg _) (abs_nonneg _))
    _ = η * k := by ring
    _ ≤ ε / k * k := by gcongr; exact min_le_right _ _
    _ = ε := by field_simp

/-- Inverses of uniformly continuous families of fields with bounded inverses. -/
theorem IsSupContinuous.inverse {S : P → ℝ × ℝ → R} (hS : IsSupContinuous S K)
    (hu : ∀ τ ∈ K, ∀ p ∈ strip, IsUnit (S τ p))
    (hb : ∀ τ ∈ K, ∃ C, ∀ p ∈ strip, ‖Ring.inverse (S τ p)‖ ≤ C) :
    IsSupContinuous (fun τ p => Ring.inverse (S τ p)) K := by
  intro τ₀ hτ₀ ε hε
  obtain ⟨C, hC⟩ := hb τ₀ hτ₀
  set k := |C| + 1 with hk
  have hk0 : 0 < k := by positivity
  set η := min (1 / (2 * k)) (ε / (2 * k * k))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  filter_upwards [hS τ₀ hτ₀ η hη, self_mem_nhdsWithin] with τ h hτ p hp
  set x := S τ p
  set y := S τ₀ p
  have e : Ring.inverse x - Ring.inverse y = Ring.inverse y * (y - x) * Ring.inverse x := by
    rw [mul_sub, Ring.inverse_mul_cancel _ (hu τ₀ hτ₀ p hp), sub_mul, one_mul, mul_assoc,
      Ring.mul_inverse_cancel _ (hu τ hτ p hp), mul_one]
  have hy : ‖Ring.inverse y‖ ≤ k := (hC p hp).trans ((le_abs_self C).trans (by linarith))
  have h1 : ‖Ring.inverse x - Ring.inverse y‖ ≤ k * η * ‖Ring.inverse x‖ := by
    rw [e]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_mul_le _ _).trans (mul_le_mul hy (by rw [norm_sub_rev]; exact h p hp)
      (norm_nonneg _) hk0.le)
  have hkη : k * η ≤ 1 / 2 := by
    calc k * η ≤ k * (1 / (2 * k)) := by gcongr; exact min_le_left _ _
      _ = 1 / 2 := by field_simp
  have h2 : ‖Ring.inverse x‖ ≤ 2 * k := by
    have := norm_le_norm_add_norm_sub' (Ring.inverse x) (Ring.inverse y)
    nlinarith [norm_nonneg (Ring.inverse x)]
  refine h1.trans ?_
  calc k * η * ‖Ring.inverse x‖ ≤ k * (ε / (2 * k * k)) * (2 * k) := by
        gcongr; exact min_le_right _ _
    _ = ε := by field_simp

/-- A family on the unit interval, jointly continuous and constant at late times, is uniformly
continuous. -/
theorem isSupContinuous_of_static {G : ℝ × (ℝ × ℝ) → F} {c : F} {T : ℝ}
    (hG : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ strip))
    (hc : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, T < |p.2| → G (σ, p) = c) :
    IsSupContinuous (fun σ p => G (σ, p)) (Icc 0 1) := by
  set B : Set (ℝ × (ℝ × ℝ)) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-|T|) |T|
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hu := hB.uniformContinuousOn_of_continuous
    (hG.mono fun a ha => ⟨ha.1, ha.2.1, mem_univ _⟩)
  intro σ₀ hσ₀ ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds σ₀ hδ)] with σ hσ hd p hp
  by_cases hT : T < |p.2|
  · rw [hc σ hσ p hp hT, hc σ₀ hσ₀ p hp hT, sub_self, norm_zero]
    exact hε.le
  · have hp2 : p.2 ∈ Icc (-|T|) |T| := abs_le.1 ((not_lt.1 hT).trans (le_abs_self T))
    rw [← dist_eq_norm]
    refine (hδ' (σ, p) ⟨hσ, hp.1, hp2⟩ (σ₀, p) ⟨hσ₀, hp.1, hp2⟩ ?_).le
    simpa [Prod.dist_eq] using hd

variable [NormedSpace ℝ F]

/-- A smooth family on the unit interval, constant at late times, is uniformly continuous with
its partial derivatives in the strip. -/
theorem isSupContinuous_fderivWithin_of_static {G : ℝ × (ℝ × ℝ) → F} {c : F} {T : ℝ}
    (hG : ContDiffOn ℝ ∞ G (Icc (0 : ℝ) 1 ×ˢ strip))
    (hc : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, T < |p.2| → G (σ, p) = c) (v : ℝ × ℝ) :
    IsSupContinuous (fun σ p => fderivWithin ℝ (fun q => G (σ, q)) strip p v) (Icc 0 1) := by
  set B := Icc (0 : ℝ) 1 ×ˢ strip
  have hU : UniqueDiffOn ℝ B := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_strip
  have key : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, fderivWithin ℝ (fun q => G (σ, q)) strip p v =
      fderivWithin ℝ G B (σ, p) (0, v) := fun σ hσ p hp => by
    have h1 : HasFDerivWithinAt (fun q => G (σ, q))
        ((fderivWithin ℝ G B (σ, p)).comp ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (.id ℝ _))) strip p :=
      ((hG.differentiableOn (by simp)) (σ, p) ⟨hσ, hp⟩).hasFDerivWithinAt.comp p
        ((hasFDerivWithinAt_const σ p _).prodMk (hasFDerivWithinAt_id p _))
        fun q hq => ⟨hσ, hq⟩
    rw [h1.fderivWithin (uniqueDiffOn_strip p hp)]
    rfl
  refine (isSupContinuous_of_static (G := fun a => fderivWithin ℝ G B a (0, v)) (c := 0) (T := T)
    ((hG.continuousOn_fderivWithin hU (by simp)).clm_apply continuousOn_const)
    fun σ hσ p hp hT => ?_).congr fun σ hσ p hp => key σ hσ p hp
  rw [← key σ hσ p hp]
  have hev : (fun q => G (σ, q)) =ᶠ[𝓝[strip] p] fun _ => c := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isOpen_lt continuous_const
      (continuous_abs.comp continuous_snd)).mem_nhds hT)] with q hq hqT
    exact hc σ hσ q hq hqT
  rw [hev.fderivWithin_eq (hev.eq_of_nhdsWithin hp), fderivWithin_fun_const]
  rfl

end Families

/-! ### Changes -/

/-- A smooth field of invertible complex linear maps, one on the edges and at the ends. -/
structure IsChange (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ M strip
  isUnit : ∀ p ∈ strip, IsUnit (M p)
  commute : ∀ p ∈ strip, Commute (M p) (Gauge.mulI d)
  edge : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → M p = 1
  endLimit : ∀ σ : ℤˣ, EndLimit M (fun _ => 1) σ

/-- The first derivatives are continuous uniformly on the strip along with the fields. -/
def IsSupContinuousC1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : ℝ → ℝ × ℝ → F) (K : Set ℝ) : Prop :=
  IsSupContinuous S K ∧
    ∀ v : ℝ × ℝ, IsSupContinuous (fun σ p => fderivWithin ℝ (S σ) strip p v) K

/-- Joined by a path of changes that is continuous with its first derivatives uniformly on the
strip. -/
def ChangeJoined (M M' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  ∃ Q : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), EqOn (Q 0) M strip ∧ EqOn (Q 1) M' strip ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, IsChange (Q σ)) ∧ IsSupContinuousC1 Q (Icc 0 1)

/-- Reparametrised families stay continuous with their derivatives. -/
theorem IsSupContinuousC1.comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : ℝ → ℝ × ℝ → F} {K K' : Set ℝ} (h : IsSupContinuousC1 S K) {g : ℝ → ℝ}
    (hg : ContinuousOn g K') (hm : MapsTo g K' K) : IsSupContinuousC1 (fun σ => S (g σ)) K' :=
  ⟨h.1.comp hg hm, fun v => (h.2 v).comp hg hm⟩

/-- The derivatives only depend on the values on the strip. -/
theorem IsSupContinuousC1.congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S S' : ℝ → ℝ × ℝ → F} {K : Set ℝ} (h : IsSupContinuousC1 S K)
    (he : ∀ σ ∈ K, EqOn (S' σ) (S σ) strip) : IsSupContinuousC1 S' K :=
  ⟨h.1.congr he, fun v => (h.2 v).congr fun σ hσ p hp => by
    beta_reduce
    rw [fderivWithin_congr (he σ hσ) (he σ hσ hp)]⟩

namespace IsChange

variable {M M' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Equal fields on the strip. -/
theorem congr (h : IsChange M) (he : EqOn M' M strip) : IsChange M' where
  contDiffOn := h.contDiffOn.congr he
  isUnit p hp := he hp ▸ h.isUnit p hp
  commute p hp := he hp ▸ h.commute p hp
  edge p hp hs := (he hp).trans (h.edge p hp hs)
  endLimit σ := (h.endLimit σ).congr (T₀ := 0) fun _ hp _ => he hp

/-- A change has bounded derivatives. -/
theorem hasBoundedDeriv (h : IsChange M) : HasBoundedDeriv M strip :=
  hasBoundedDeriv_of_endLimits h.contDiffOn (h.endLimit 1) (h.endLimit (-1))

/-- The inverse of a change is a change. -/
theorem inverse (h : IsChange M) : IsChange fun p => Ring.inverse (M p) where
  contDiffOn := contDiffOn_inverse h.contDiffOn h.isUnit
  isUnit p hp := (h.isUnit p hp).ringInverse
  commute p hp := commute_inverse (h.commute p hp) (h.isUnit p hp)
  edge p hp hs := by simp [h.edge p hp hs]
  endLimit σ := ((h.endLimit σ).inverse fun _ _ => isUnit_one).congr_limit fun _ _ => by simp

/-- A bound. -/
theorem exists_bound (h : IsChange M) : ∃ C, ∀ p ∈ strip, ‖M p‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.hasBoundedDeriv.2 0
  exact ⟨C, fun p hp => by simpa using hC p hp⟩

/-- A bound for the derivatives. -/
theorem exists_bound_fderivWithin (h : IsChange M) (v : ℝ × ℝ) :
    ∃ C, ∀ p ∈ strip, ‖fderivWithin ℝ M strip p v‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.hasBoundedDeriv.2 1
  refine ⟨C * ‖v‖, fun p hp => ((fderivWithin ℝ M strip p).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))⟩
  have := hC p hp
  rwa [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip p hp)] at this

/-- The changed potential has the ends of the old one. -/
theorem isPotential (h : IsChange M) {a b : Fin d → ℝ}
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S) :
    IsPotential a b (changePotential M S) := by
  have h0 : ∀ σ : ℤˣ, EndLimit M (zeroRotation d 0) σ := fun σ =>
    (h.endLimit σ).congr_limit fun s _ => zeroRotation_zero s
  simpa [shiftEnd_zero] using
    isPotential_changePotential (n := 0) hS h.contDiffOn h.isUnit (h0 _) (h0 _)

end IsChange

namespace ChangeJoined

variable {M M' M'' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The reverse path. -/
theorem symm : ChangeJoined M M' → ChangeJoined M' M := by
  rintro ⟨Q, h0, h1, hQ, hc⟩
  have hm : MapsTo (fun σ : ℝ => 1 - σ) (Icc 0 1) (Icc 0 1) := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  exact ⟨fun σ => Q (1 - σ), by simpa using h1, by simpa using h0, fun σ hσ => hQ _ (hm hσ),
    hc.comp (continuousOn_const.sub continuousOn_id) hm⟩

/-- One path after the other. -/
theorem trans : ChangeJoined M M' → ChangeJoined M' M'' → ChangeJoined M M'' := by
  rintro ⟨Q, h0, h1, hQ, hc⟩ ⟨Q', h0', h1', hQ', hc'⟩
  set R : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun σ => if σ ≤ 1 / 2 then Q (2 * σ) else Q' (2 * σ - 1)
  have hm : MapsTo (fun σ : ℝ => 2 * σ) (Icc 0 (1 / 2)) (Icc 0 1) := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hm' : MapsTo (fun σ : ℝ => 2 * σ - 1) (Icc (1 / 2) 1) (Icc 0 1) := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have e : ∀ σ ∈ Icc (0 : ℝ) (1 / 2), EqOn (R σ) (Q (2 * σ)) strip := fun σ hσ p _ => by
    simp only [R, if_pos hσ.2]
  have e' : ∀ σ ∈ Icc (1 / 2 : ℝ) 1, EqOn (R σ) (Q' (2 * σ - 1)) strip := fun σ hσ p hp => by
    rcases hσ.1.lt_or_eq with h | h
    · simp only [R, if_neg (not_le.2 h)]
    · simp only [R, if_pos h.symm.le]
      rw [← h, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, h1 hp, h0' hp]
  have hcd := (hc.comp (continuousOn_const.mul continuousOn_id) hm).congr e
  have hcd' := (hc'.comp ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
    hm').congr e'
  refine ⟨R, fun p hp => ?_, fun p hp => ?_, fun σ hσ => ?_, ?_⟩
  · rw [e 0 ⟨le_rfl, by norm_num⟩ hp, mul_zero, h0 hp]
  · rw [e' 1 ⟨by norm_num, le_rfl⟩ hp, show (2 : ℝ) * 1 - 1 = 1 by norm_num, h1' hp]
  · rcases le_total σ (1 / 2) with h | h
    · exact (hQ _ (hm ⟨hσ.1, h⟩)).congr (e σ ⟨hσ.1, h⟩)
    · exact (hQ' _ (hm' ⟨h, hσ.2⟩)).congr (e' σ ⟨h, hσ.2⟩)
  · rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
    exact ⟨hcd.1.union isClosed_Icc isClosed_Icc hcd'.1,
      fun v => (hcd.2 v).union isClosed_Icc isClosed_Icc (hcd'.2 v)⟩

end ChangeJoined

/-- A smooth family of changes that is one at late times joins its members. -/
theorem changeJoined_of_static {G : ℝ × (ℝ × ℝ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T : ℝ}
    (hG : ContDiffOn ℝ ∞ G (Icc (0 : ℝ) 1 ×ˢ strip))
    (hu : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, IsUnit (G (σ, p)) ∧ Commute (G (σ, p)) (Gauge.mulI d))
    (he : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → G (σ, p) = 1)
    (hc : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, T < |p.2| → G (σ, p) = 1) :
    ChangeJoined (fun p => G (0, p)) fun p => G (1, p) := by
  refine ⟨fun σ p => G (σ, p), fun _ _ => rfl, fun _ _ => rfl,
    fun σ hσ => ⟨hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨hσ, hp⟩,
      fun p hp => (hu σ hσ p hp).1, fun p hp => (hu σ hσ p hp).2, he σ hσ, fun ε => ?_⟩,
    isSupContinuous_of_static hG.continuousOn hc,
    fun v => isSupContinuous_fderivWithin_of_static hG hc v⟩
  refine (EndLimit.const 1 ε).congr (T₀ := T + 1) fun p hp hT => hc σ hσ p hp ?_
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_mul] at hT
    linarith [le_abs_self p.2]
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    linarith [neg_le_abs p.2]

/-- The segment of two changes, when it consists of invertible maps, joins them. -/
theorem changeJoined_segment {M M' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hM : IsChange M)
    (hM' : IsChange M')
    (hu : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, IsUnit ((1 - σ) • M p + σ • M' p)) :
    ChangeJoined M M' := by
  refine ⟨fun σ p => (1 - σ) • M p + σ • M' p, fun p _ => by module, fun p _ => by module,
    fun σ hσ => ⟨(hM.contDiffOn.const_smul (1 - σ)).add (hM'.contDiffOn.const_smul σ), hu σ hσ,
      fun p hp => (commute_smul (hM.commute p hp) _).add_left (commute_smul (hM'.commute p hp) _),
      fun p hp hs => by
        beta_reduce
        rw [hM.edge p hp hs, hM'.edge p hp hs]
        module,
      fun ε => (((hM.endLimit ε).comp_contDiff (contDiff_const_smul (1 - σ))).add
        ((hM'.endLimit ε).comp_contDiff (contDiff_const_smul σ))).congr_limit
          fun s _ => by module⟩,
    ?_, fun v => ?_⟩
  · obtain ⟨C, hC⟩ := hM.exists_bound
    obtain ⟨C', hC'⟩ := hM'.exists_bound
    exact isSupContinuous_segment continuousOn_id (C := C' + C) fun p hp =>
      (norm_sub_le _ _).trans (add_le_add (hC' p hp) (hC p hp))
  · obtain ⟨C, hC⟩ := hM.exists_bound_fderivWithin v
    obtain ⟨C', hC'⟩ := hM'.exists_bound_fderivWithin v
    refine (isSupContinuous_segment (c := id) continuousOn_id (C := C' + C)
      (S := fun p => fderivWithin ℝ M strip p v) (S' := fun p => fderivWithin ℝ M' strip p v)
      fun p hp =>
      (norm_sub_le _ _).trans (add_le_add (hC' p hp) (hC p hp))).congr fun σ hσ p hp => ?_
    have h1 := ((hM.contDiffOn p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h2 := ((hM'.contDiffOn p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
    beta_reduce
    rw [((h1.fun_const_smul (1 - σ)).fun_add (h2.fun_const_smul σ)).fderivWithin
      (uniqueDiffOn_strip p hp)]
    rfl

/-- **Homotopy of changes.** Every change is joined to one. -/
theorem IsChange.joined_one {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hM : IsChange M) :
    ChangeJoined (fun _ => 1) M := by
  obtain ⟨T₁, hT₁⟩ := (hM.endLimit 1).exists_norm_sub_le (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨T₂, hT₂⟩ := (hM.endLimit (-1)).exists_norm_sub_le (show (0 : ℝ) < 1 / 2 by norm_num)
  set T := max (max T₁ T₂) 1
  have hsmall : ∀ p ∈ strip, T ≤ |p.2| → ‖M p - 1‖ ≤ 1 / 2 := fun p hp h => by
    rcases le_total 0 p.2 with h0 | h0
    · refine hT₁ p hp ?_
      simp only [Units.val_one, Int.cast_one, one_mul]
      linarith [le_max_left T₁ T₂, le_max_left (max T₁ T₂) 1, abs_of_nonneg h0]
    · refine hT₂ p hp ?_
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith [le_max_right T₁ T₂, le_max_left (max T₁ T₂) 1, abs_of_nonpos h0]
  have hnear : ∀ p ∈ strip, T ≤ |p.2| → ∀ c ∈ Icc (0 : ℝ) 1, IsUnit (1 + c • (M p - 1)) := by
    intro p hp h c hc
    have hn : ‖-(c • (M p - 1))‖ < 1 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hc.1]
      calc c * ‖M p - 1‖ ≤ 1 * (1 / 2) :=
            mul_le_mul hc.2 (hsmall p hp h) (norm_nonneg _) zero_le_one
        _ < 1 := by norm_num
    simpa [Units.val_oneSub] using (Units.oneSub _ hn).isUnit
  -- one beyond a finite time
  set ρ : ℝ → ℝ := fun t => Real.smoothTransition (t - T) + Real.smoothTransition (-t - T)
  have hρs : ContDiff ℝ ∞ ρ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).add
    (Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const))
  have hT1 : (1 : ℝ) ≤ T := le_max_right _ _
  have hρ : ∀ t, ρ t ∈ Icc (0 : ℝ) 1 ∧ (|t| ≤ T → ρ t = 0) ∧ (T + 1 ≤ |t| → ρ t = 1) := fun t => by
    rcases le_total 0 t with h | h
    · have e : ρ t = Real.smoothTransition (t - T) := by
        simp [ρ, Real.smoothTransition.zero_of_nonpos (show -t - T ≤ 0 by linarith)]
      rw [e, abs_of_nonneg h]
      exact ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
        fun h' => Real.smoothTransition.zero_of_nonpos (by linarith),
        fun h' => Real.smoothTransition.one_of_one_le (by linarith)⟩
    · have e : ρ t = Real.smoothTransition (-t - T) := by
        simp [ρ, Real.smoothTransition.zero_of_nonpos (show t - T ≤ 0 by linarith)]
      rw [e, abs_of_nonpos h]
      exact ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
        fun h' => Real.smoothTransition.zero_of_nonpos (by linarith),
        fun h' => Real.smoothTransition.one_of_one_le (by linarith)⟩
  set M₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => 1 + (1 - ρ p.2) • (M p - 1) with hM₁
  have hone : ∀ p : ℝ × ℝ, T + 1 ≤ |p.2| → M₁ p = 1 := fun p h => by
    simp only [M₁, (hρ p.2).2.2 h]; module
  have hunit : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, IsUnit ((1 - σ) • M p + σ • M₁ p) := by
    intro σ hσ p hp
    rcases lt_or_ge |p.2| T with h | h
    · rw [show (1 - σ) • M p + σ • M₁ p = M p by
        simp only [M₁, (hρ p.2).2.1 h.le]; module]
      exact hM.isUnit p hp
    · rw [show (1 - σ) • M p + σ • M₁ p = 1 + (1 - σ * ρ p.2) • (M p - 1) by simp only [M₁]; module]
      have hr := (hρ p.2).1
      exact hnear p hp h _
        ⟨by nlinarith [hσ.1, hσ.2, hr.1, hr.2], by nlinarith [hσ.1, hr.1]⟩
  have hM₁c : IsChange M₁ := by
    refine ⟨contDiffOn_const.add ((contDiffOn_const.sub (hρs.comp contDiff_snd).contDiffOn).smul
      (hM.contDiffOn.sub contDiffOn_const)), fun p hp => ?_,
      fun p hp => (Commute.one_left _).add_left
        (commute_smul ((hM.commute p hp).sub_left (Commute.one_left _)) _),
      fun p hp hs => by simp only [M₁, hM.edge p hp hs, sub_self]; module,
      fun ε => (EndLimit.const 1 ε).congr (T₀ := T + 1) fun p hp hT' => hone p ?_⟩
    · have e : M₁ p = (1 - (1 : ℝ)) • M p + (1 : ℝ) • M₁ p := by module
      rw [e]
      exact hunit 1 (right_mem_Icc.2 zero_le_one) p hp
    refine hT'.trans ((le_abs_self _).trans_eq ?_)
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  refine ChangeJoined.trans ?_ (changeJoined_segment hM hM₁c hunit).symm
  -- constant near the edges
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1 / 2)
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hχI : ∀ s, χ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ0 : ∀ s, s ≤ 1 / 4 → χ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 : ∀ s, 3 / 4 ≤ s → χ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  set G : ℝ × (ℝ × ℝ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun a =>
    M₁ ((1 - a.1) * a.2.1 + a.1 * χ a.2.1, a.2.2)
  have hmem : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ strip, ((1 - a.1) * a.2.1 + a.1 * χ a.2.1, a.2.2) ∈ strip := by
    rintro ⟨σ, s, t⟩ ⟨hσ, hs, -⟩
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;>
      nlinarith [hσ.1, hσ.2, hs.1, hs.2, (hχI s).1, (hχI s).2]
  have hGs : ContDiffOn ℝ ∞ G (Icc (0 : ℝ) 1 ×ˢ strip) := hM₁c.contDiffOn.comp
    ((((contDiff_const.sub contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).add
      (contDiff_fst.mul (hχs.comp (contDiff_fst.comp contDiff_snd)))).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn hmem
  have hJ : ChangeJoined (fun p => G (0, p)) fun p => G (1, p) := by
    refine changeJoined_of_static (T := T + 1) hGs
      (fun σ hσ p hp => ⟨hM₁c.isUnit _ (hmem _ ⟨hσ, hp⟩), hM₁c.commute _ (hmem _ ⟨hσ, hp⟩)⟩)
      (fun σ hσ p hp hs => hM₁c.edge _ (hmem _ ⟨hσ, hp⟩) ?_) fun σ _ p _ hT' => hone _ hT'.le
    rcases hs with h | h
    · left; simp [h, hχ0 0 (by norm_num)]
    · right; simp [h, hχ1 1 (by norm_num)]
  have hG0 : (fun p => G (0, p)) = M₁ := funext fun p => by simp [G]
  rw [hG0] at hJ
  refine ChangeJoined.trans ?_ hJ.symm
  -- in the plane
  set M₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => M₁ (χ p.1, p.2)
  have hχΩ : ∀ p : ℝ × ℝ, (χ p.1, p.2) ∈ strip := fun p => ⟨hχI p.1, mem_univ _⟩
  have hG1 : (fun p => G (1, p)) = M₂ := funext fun p => by simp [G, M₂]
  rw [hG1]
  have hM₂s : ContDiff ℝ ∞ M₂ := contDiffOn_univ.1
    (hM₁c.contDiffOn.comp ((hχs.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun p _ => hχΩ p)
  have hM₂o : ∀ p ∈ offBox (1 / 4, -(T + 1)) (3 / 4, T + 1), M₂ p = 1 := fun p hp => by
    simp only [offBox, mem_compl_iff, mem_prod, mem_Ioo, not_and_or, not_lt] at hp
    rcases hp with (h | h) | h
    · exact hM₁c.edge _ (hχΩ p) (Or.inl (hχ0 _ h))
    · exact hM₁c.edge _ (hχΩ p) (Or.inr (hχ1 _ h))
    · refine hone _ ?_
      rcases h with h | h
      · linarith [neg_le_abs p.2]
      · linarith [le_abs_self p.2]
  obtain ⟨P, hP, hPd, hP0, hP1, hPo⟩ := exists_planeHomotopy (1 / 4, -(T + 1)) (3 / 4, T + 1) d
    (fun p => toMatrixC (M₂ p)) (contDiff_toMatrixC hM₂s)
    (fun p => det_toMatrixC_ne_zero (hM₁c.commute _ (hχΩ p)) (hM₁c.isUnit _ (hχΩ p)))
    (fun p hp => by
      ext i j
      simp [hM₂o p hp, toMatrixC, Matrix.one_apply, Pi.single_apply])
  have hR : ChangeJoined (fun p => ofMatrix (P (0, p))) fun p => ofMatrix (P (1, p)) := by
    refine changeJoined_of_static (G := fun a => ofMatrix (P a)) (T := T + 1)
      (contDiff_ofMatrix hP).contDiffOn
      (fun σ _ p _ => ⟨isUnit_ofMatrix (hPd _), commute_ofMatrix _⟩)
      (fun σ _ p _ hs => ?_) fun σ _ p _ hT' => ?_
    · rw [hPo σ p fun h => ?_, ofMatrix_one]
      rcases hs with hs | hs
      · linarith [h.1.1]
      · linarith [h.1.2]
    · rw [hPo σ p fun h => ?_, ofMatrix_one]
      have := abs_lt.2 (show -(T + 1) < p.2 ∧ p.2 < T + 1 from h.2)
      linarith
  have h0 : (fun p => ofMatrix (P (0, p))) = fun _ : ℝ × ℝ =>
      (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := funext fun p => by simp [hP0]
  have h1 : (fun p => ofMatrix (P (1, p))) = M₂ := funext fun p => by
    rw [hP1, ofMatrix_toMatrixC (hM₁c.commute _ (hχΩ p))]
  rwa [h0, h1] at hR

/-- The potentials changed along a path of changes form a uniformly continuous path. -/
theorem isSupContinuous_changePotential {Q : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {K : Set ℝ}
    (hQ : ∀ σ ∈ K, IsChange (Q σ)) (hc : IsSupContinuousC1 Q K) {a b : Fin d → ℝ}
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S) :
    IsSupContinuous (fun σ => changePotential (Q σ) S) K := by
  have hdb : IsSupContinuous (fun σ p => dbarField (Q σ) p) K :=
    (hc.2 (1, 0)).add ((isSupContinuous_const fun _ => Gauge.mulI d).mul (hc.2 (0, 1))
      (fun _ _ => ⟨‖Gauge.mulI d‖, fun _ _ => le_rfl⟩)
      fun σ hσ => (hQ σ hσ).exists_bound_fderivWithin _)
  refine ((hc.1.mul (isSupContinuous_const S) (fun σ hσ => (hQ σ hσ).exists_bound)
    fun _ _ => hS.exists_bound).sub hdb).mul
      (hc.1.inverse (fun σ hσ => (hQ σ hσ).isUnit) fun σ hσ => (hQ σ hσ).inverse.exists_bound)
      (fun σ hσ => ?_) fun σ hσ => (hQ σ hσ).inverse.exists_bound
  obtain ⟨C, hC⟩ := (hQ σ hσ).exists_bound
  obtain ⟨C', hC'⟩ := hS.exists_bound
  obtain ⟨C₁, hC₁⟩ := (hQ σ hσ).exists_bound_fderivWithin (1, 0)
  obtain ⟨C₂, hC₂⟩ := (hQ σ hσ).exists_bound_fderivWithin (0, 1)
  refine ⟨|C| * C' + (C₁ + ‖Gauge.mulI d‖ * C₂), fun p hp => ?_⟩
  refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul ((hC p hp).trans (le_abs_self C)) (hC' p hp) (norm_nonneg _) (abs_nonneg _))) ?_)
  exact (norm_add_le _ _).trans (add_le_add (hC₁ p hp)
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC₂ p hp) (norm_nonneg _))))

end FloerAnalysis.Orientation
