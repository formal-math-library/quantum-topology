import Canon.CobordismLow.DimensionTwo.Proofs.Moves.Shear

/-!
# Moving the lower times by shears

Each lower time is written into a spare coordinate of the ambient space.  Then any functions of
the coordinates and the last time may be added to all lower times at once: the composite of the
two shears is a move, whatever the slopes of the functions, and it keeps the last time.

## Main definitions

* `CobordismGeneral.Shear.move`: the moves.
* `CobordismGeneral.Shear.IsWindow`: functions which move points only inside given sets of times,
  one for each direction.

## Main results

* `CobordismGeneral.Shear.fits`: such functions give fitting moves.
-/

open CategoryTheory Set Filter Canon Canon.Bordism CobordismLow
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Shear

variable {n N : ℕ} {ι : Type} [Fintype ι]

/-- The coordinates read by the functions: the spatial ones and the last time. -/
abbrev Slot (n N : ℕ) : Type := (Fin (N + n) → ℝ) × ℝ

/-- The coordinates moved by the shears. -/
abbrev Coords (n N : ℕ) : Type := (Fin (N + n) → ℝ) × (Fin (n + 1) → ℝ)

/-- Values at the lower times as values at all times, zero at the last. -/
def lowerTimes : (Fin n → ℝ) →L[ℝ] Fin (n + 1) → ℝ :=
  ContinuousLinearMap.pi (Fin.lastCases 0 fun j ↦ ContinuousLinearMap.proj j)

@[simp]
theorem lowerTimes_castSucc (v : Fin n → ℝ) (j : Fin n) : lowerTimes v j.castSucc = v j := by
  simp [lowerTimes]

@[simp]
theorem lowerTimes_last (v : Fin n → ℝ) : lowerTimes v (Fin.last n) = 0 := by
  simp [lowerTimes]

/-- It is Mathlib's tuple with a zero appended. -/
theorem lowerTimes_eq_snoc (v : Fin n → ℝ) : lowerTimes v = Fin.snoc v 0 :=
  funext <| Fin.lastCases (by simp) fun j ↦ by simp

/-- Values at the lower times in the spare coordinates. -/
def spare : (Fin n → ℝ) →L[ℝ] Fin (N + n) → ℝ :=
  ContinuousLinearMap.pi (Fin.addCases (fun _ ↦ 0) fun j ↦ ContinuousLinearMap.proj j)

@[simp]
theorem spare_natAdd (v : Fin n → ℝ) (j : Fin n) : spare (N := N) v (Fin.natAdd N j) = v j := by
  simp [spare]

@[simp]
theorem spare_castAdd (v : Fin n → ℝ) (j : Fin N) : spare v (Fin.castAdd n j) = 0 := by
  simp [spare]

/-- The arc tangents of the lower times. -/
def spread (t : Fin (n + 1) → ℝ) (j : Fin n) : ℝ := Real.arctan (t j.castSucc)

/-- The arc tangents are smooth. -/
theorem contDiff_spread : ContDiff ℝ ∞ (spread (n := n)) :=
  contDiff_pi.2 fun j ↦ Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ j.castSucc)

/-- The point of the slot space under a point: the lower times, scaled, are added to the spare
coordinates. -/
def slot (a : ℝ) (e : Coords n N) : Slot n N :=
  (e.1 + a • spare (spread e.2), e.2 (Fin.last n))

/-- The change of a point by the two shears. -/
def change (H : ι → Slot n N → Fin n → ℝ) (z : Coords n N × ℝ × (ι → ℝ)) : Coords n N :=
  (z.2.1 • spare (spread z.1.2), lowerTimes (∑ i, z.2.2 i • H i (slot z.2.1 z.1)))

/-- The derivative of the arc tangents of the lower times, on the coordinates. -/
def spreadForm (e : Coords n N) : Coords n N →L[ℝ] Fin n → ℝ :=
  ContinuousLinearMap.pi fun j ↦ (1 / (1 + e.2 j.castSucc ^ 2)) •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j.castSucc).comp
      (ContinuousLinearMap.snd ℝ (Fin (N + n) → ℝ) (Fin (n + 1) → ℝ))

/-- The arc tangents of the lower times have the stated derivative. -/
theorem hasFDerivAt_spread (e : Coords n N) :
    HasFDerivAt (fun x : Coords n N ↦ spread x.2) (spreadForm e) e := by
  refine hasFDerivAt_pi'' fun j ↦ ?_
  have h : HasFDerivAt (fun x : Coords n N ↦ x.2 j.castSucc)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j.castSucc).comp
        (ContinuousLinearMap.snd ℝ (Fin (N + n) → ℝ) (Fin (n + 1) → ℝ))) e :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j.castSucc).comp
      (ContinuousLinearMap.snd ℝ (Fin (N + n) → ℝ) (Fin (n + 1) → ℝ))).hasFDerivAt
  exact h.arctan.congr_fderiv (by simp [spreadForm])

/-- The slot is smooth. -/
theorem contDiff_slot : ContDiff ℝ ∞ fun z : ℝ × Coords n N ↦ slot z.1 z.2 :=
  ((contDiff_fst.comp contDiff_snd).add (contDiff_fst.smul ((spare (N := N)).contDiff.comp
    (contDiff_spread.comp (contDiff_snd.comp contDiff_snd))))).prodMk
      ((contDiff_apply ℝ ℝ (Fin.last n)).comp (contDiff_snd.comp contDiff_snd))

/-- The change is smooth. -/
theorem contDiff_change {H : ι → Slot n N → Fin n → ℝ} (hH : ∀ i, ContDiff ℝ ∞ (H i)) :
    ContDiff ℝ ∞ (change H) := by
  have hsum : ContDiff ℝ ∞ fun z : Coords n N × ℝ × (ι → ℝ) ↦
      ∑ i, z.2.2 i • H i (slot z.2.1 z.1) := ContDiff.sum fun i _ ↦
    ((contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_snd)).smul ((hH i).comp
      (contDiff_slot.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst)))
  exact ((contDiff_fst.comp contDiff_snd).smul ((spare (N := N)).contDiff.comp
    (contDiff_spread.comp (contDiff_snd.comp contDiff_fst)))).prodMk
      ((lowerTimes (n := n)).contDiff.comp hsum)

/-- The derivative of the slot. -/
def slotDeriv (a : ℝ) (e : Coords n N) : Coords n N →L[ℝ] Slot n N :=
  (ContinuousLinearMap.fst ℝ (Fin (N + n) → ℝ) (Fin (n + 1) → ℝ) +
    a • spare.comp (spreadForm e)).prod
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp
      (ContinuousLinearMap.snd ℝ (Fin (N + n) → ℝ) (Fin (n + 1) → ℝ)))

/-- The derivative of the slot is the stated one. -/
theorem hasFDerivAt_slot (a : ℝ) (e : Coords n N) :
    HasFDerivAt (slot a) (slotDeriv a e) e :=
  (hasFDerivAt_fst.add (((spare (N := N)).hasFDerivAt.comp e
    (hasFDerivAt_spread e)).const_smul a)).prodMk
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp
        (ContinuousLinearMap.snd ℝ (Fin (N + n) → ℝ) (Fin (n + 1) → ℝ))).hasFDerivAt

/-- The linear form by which the lower times change. -/
def timeShift (H : ι → Slot n N → Fin n → ℝ) (a : ℝ) (w : ι → ℝ) (e : Coords n N) :
    Coords n N →L[ℝ] Fin n → ℝ :=
  ∑ i, w i • (fderiv ℝ (H i) (slot a e)).comp (slotDeriv a e)

/-- The derivative of the change at a point. -/
theorem hasFDerivAt_change {H : ι → Slot n N → Fin n → ℝ} (hH : ∀ i, ContDiff ℝ ∞ (H i)) (a : ℝ)
    (w : ι → ℝ) (e : Coords n N) :
    HasFDerivAt (fun x ↦ change H (x, a, w))
      ((a • spare.comp (spreadForm e)).prod (lowerTimes.comp (timeShift H a w e))) e := by
  refine (((spare (N := N)).hasFDerivAt.comp e (hasFDerivAt_spread e)).const_smul a).prodMk
    ((lowerTimes (n := n)).hasFDerivAt.comp e ?_)
  exact HasFDerivAt.fun_sum fun i _ ↦
    ((((hH i).differentiable (by simp)) (slot a e)).hasFDerivAt.comp e
      (hasFDerivAt_slot a e)).const_smul (w i)

/-- Times which agree below and at the end agree. -/
theorem eq_of_lower {s t : Fin (n + 1) → ℝ} (h : ∀ j : Fin n, s j.castSucc = t j.castSucc)
    (hl : s (Fin.last n) = t (Fin.last n)) : s = t :=
  funext (Fin.lastCases hl h)

variable {P : Type} [TopologicalSpace P] {H : ι → Slot n N → Fin n → ℝ}

/-- The move by the shears with coefficients at the parameters. -/
def move (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hHs : ∀ i, HasCompactSupport (H i)) (a : C(P, ℝ))
    (ha : ∀ p, |a p| ≤ 1) (w : C(P, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1) :
    Generic.Move (n + 1) (N + n) P where
  change q := change H (q.1, a q.2, w q.2)
  isSmoothAlongFibres :=
    IsSmoothAlongFibres.of_contDiff_param (contDiff_change hH) (a.continuous.prodMk w.continuous) _
  injective s x y h := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have el : x.2 (Fin.last n) = y.2 (Fin.last n) := by
      simpa [change] using congrFun h₂ (Fin.last n)
    have hz : slot (a s) x = slot (a s) y := Prod.ext h₁ el
    have e : x.2 = y.2 := eq_of_lower
      (fun j ↦ by simpa [change, hz] using congrFun h₂ j.castSucc) el
    refine Prod.ext ?_ e
    simp only [change, Prod.fst_add, e] at h₁
    exact add_right_cancel h₁
  injective_fibreDeriv q := by
    have hd : fibreDeriv (fun q : _ × P ↦ change H (q.1, a q.2, w q.2)) q = _ :=
      (hasFDerivAt_change hH (a q.2) (w q.2) q.1).fderiv
    refine (injective_iff_map_eq_zero
      (ContinuousLinearMap.id ℝ _ + fibreDeriv (fun q : _ × P ↦ change H (q.1, a q.2, w q.2)) q :
        _ →L[ℝ] _)).2 fun v hv ↦ ?_
    rw [hd] at hv
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
    have el : v.2 (Fin.last n) = 0 := by simpa using congrFun h₂ (Fin.last n)
    have hz : slotDeriv (a q.2) q.1 v = 0 := Prod.ext (by simpa [slotDeriv] using h₁) el
    have e : v.2 = 0 := eq_of_lower
      (fun j ↦ by simpa [timeShift, hz] using congrFun h₂ j.castSucc) el
    have hs : spreadForm q.1 v = 0 := funext fun j ↦ by simp [spreadForm, e]
    refine Prod.ext ?_ e
    simpa [hs] using h₁
  bounded := by
    choose C hC using fun i ↦ (hH i).continuous.bounded_above_of_compact_support (hHs i)
    refine ⟨Real.pi + ∑ i, C i, fun q ↦ (max_le ?_ ?_ : max _ _ ≤ _)⟩
    · refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun i _ ↦
        (norm_nonneg _).trans (hC i 0))
      rw [change, norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans ?_
      refine (pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 fun j ↦ ?_
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
      · simp [Real.pi_pos.le]
      · rw [spare_natAdd, spread, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.neg_pi_div_two_lt_arctan (q.1.2 j.castSucc),
          Real.arctan_lt_pi_div_two (q.1.2 j.castSucc), Real.pi_pos]
    · have hC₀ : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ ↦ (norm_nonneg _).trans (hC i 0)
      refine le_add_of_nonneg_of_le Real.pi_pos.le ((pi_norm_le_iff_of_nonneg hC₀).2 fun j ↦ ?_)
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simpa [change] using hC₀
      · simp only [change, lowerTimes_castSucc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hw _ i)).trans
          ((norm_le_pi_norm _ j).trans (hC i _))

/-- The times after the move. -/
theorem time_apply (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hHs : ∀ i, HasCompactSupport (H i))
    (a : C(P, ℝ)) (ha : ∀ p, |a p| ≤ 1) (w : C(P, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1)
    (p : Ambient (n + 1) × P) :
    ((move hH hHs a ha w hw).apply p).1.2 = p.1.2 +
      lowerTimes (∑ i, w p.2 i • H i (slot (a p.2) (projLinear (n + 1) (N + n) p.1))) :=
  (move hH hHs a ha w hw).time_apply p

section Family

variable {m : ℕ} {k : Fin (n + 1) → ℕ} {l b : SimplexCategory}

/-- Over a set of parameters a function moves the points that it sees only inside the given sets
of times, each time by itself. -/
def IsWindow (σ : BordismFamily (n + 1) m k b.len)
    (K : Fin (n + 1) → Set (ℝ × TopologicalSimplex b.len)) (O : Set (TopologicalSimplex b.len))
    (h : Slot n N → Fin n → ℝ) : Prop :=
  ∀ q ∈ σ.total, q.2 ∈ O → slot 1 (projLinear (n + 1) (N + n) q.1) ∈ tsupport h →
    ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1,
      (q.1.2 i + θ * lowerTimes (h (slot 1 (projLinear (n + 1) (N + n) q.1))) i, q.2) ∈ K i

/-- **Windows give fitting moves.** Along a map of parameters the shears fit a family when each
function with nonzero weight is a window there, with the lower times fully spread, and the weights
have sum at most one. -/
theorem fits {σ : BordismFamily (n + 1) m k b.len} (hN : Generic.IsChartBound σ (N + n))
    {K : Fin (n + 1) → Set (ℝ × TopologicalSimplex b.len)} (hK : ∀ i, IsCompact (K i))
    (hKbox : ∀ i, ∀ z ∈ K i,
      z.1 ∈ Ioo ((σ.intervals i).lo 0 z.2) ((σ.intervals i).hi (Fin.last (k i)) z.2))
    (hKfree : ∀ i, ∀ z ∈ K i, ∀ j,
      z.1 ∉ Icc ((σ.intervals i).lo j z.2) ((σ.intervals i).hi j z.2))
    {O : ι → Set (TopologicalSimplex b.len)} (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (hHs : ∀ i, HasCompactSupport (H i)) (hwin : ∀ i, IsWindow σ K (O i) (H i))
    (u : C(TopologicalSimplex l.len, TopologicalSimplex b.len))
    (a : C(TopologicalSimplex l.len, ℝ)) (ha : ∀ p, |a p| ≤ 1)
    (w : C(TopologicalSimplex l.len, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1)
    (hw0 : ∀ p i, 0 ≤ w p i) (hsum : ∀ p, ∑ i, w p i ≤ 1)
    (hsupp : ∀ p i, w p i ≠ 0 → a p = 1 ∧ u p ∈ O i) :
    (move hH hHs a ha w hw).Fits (DimensionOne.pullFamily u σ) := by
  set K' : Set ((Fin (n + 1) → ℝ) × TopologicalSimplex l.len) :=
    {z | ∀ i, (z.1 i, u z.2) ∈ K i} with hK'
  have hK'c : IsCompact K' := by
    refine ((isCompact_univ_pi fun i ↦ (hK i).image continuous_fst).prod
      isCompact_univ).of_isClosed_subset ?_ fun z hz ↦ ⟨fun i _ ↦ ⟨_, hz i, rfl⟩, trivial⟩
    simp only [hK', Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ (hK i).isClosed.preimage
      (((continuous_apply i).comp continuous_fst).prodMk (u.continuous.comp continuous_snd))
  have hdisp : ∀ q ∈ (DimensionOne.pullFamily u σ).total,
      ∑ i, w q.2 i • H i (slot (a q.2) (projLinear (n + 1) (N + n) q.1)) ≠ 0 →
      (q.1.2, q.2) ∈ K' ∧ (((move hH hHs a ha w hw).apply q).1.2, q.2) ∈ K' := by
    intro q hq hne
    have hmem : ∀ i, w q.2 i ≠ 0 → H i (slot 1 (projLinear (n + 1) (N + n) q.1)) ≠ 0 →
        ∀ r, ∀ θ ∈ Icc (0 : ℝ) 1, (q.1.2 r + θ * lowerTimes (H i
          (slot 1 (projLinear (n + 1) (N + n) q.1))) r, u q.2) ∈ K r := fun i hi hHi ↦
      hwin i (q.1, u q.2) (DimensionOne.pullPoint u σ ⟨q, hq⟩).2 (hsupp _ _ hi).2
        (subset_tsupport _ hHi)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hi, hHi⟩ := smul_ne_zero_iff.1 hi
    have ha1 : a q.2 = 1 := (hsupp _ _ hi).1
    rw [ha1] at hHi
    have h₀ : ∀ r, (q.1.2 r, u q.2) ∈ K r := fun r ↦ by
      simpa using hmem i hi hHi r 0 ⟨le_rfl, zero_le_one⟩
    refine ⟨h₀, fun r ↦ ?_⟩
    show ((((move hH hHs a ha w hw).apply q).1.2 r), u q.2) ∈ K r
    rw [time_apply, ha1, Pi.add_apply, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hr : ∑ i, w q.2 i *
        lowerTimes (H i (slot 1 (projLinear (n + 1) (N + n) q.1))) r = 0
    · simpa [hr] using h₀ r
    · obtain ⟨i', hi', hHi', θ, hθ, he⟩ :=
        DimensionTwo.Shear.exists_mul_eq_sum (hw0 q.2) (hsum q.2) hr
      rw [← he]
      exact hmem i' hi' (fun h ↦ hHi' (by simp [h])) r θ hθ
  refine ⟨⟨K', hK'c, fun z hz i ↦ hKbox i _ (hz i), fun q hq ↦ ?_⟩,
    fun β q hq i j hj ↦ ?_, hN.pull u⟩
  · by_cases hne : ∑ i, w q.2 i • H i (slot (a q.2) (projLinear (n + 1) (N + n) q.1)) = 0
    · exact Or.inl (by simp [move, change, hne, -map_sum])
    · obtain ⟨h₁, h₂⟩ := hdisp q hq hne
      rw [Generic.Move.time_apply] at h₂
      exact Or.inr ⟨h₁, h₂⟩
  · have hq' : q ∈ (DimensionOne.pullFamily u σ).total := mem_iUnion.2 ⟨β, hq⟩
    -- a moved time in an interval is an old one, away from all windows
    have hzero : ∑ i, w q.2 i • H i (slot (a q.2) (projLinear (n + 1) (N + n) q.1)) = 0 := by
      by_contra hne
      exact hKfree i _ ((hdisp q hq' hne).2 i) j hj
    rw [time_apply, hzero, map_zero, add_zero] at hj
    have hflat : timeShift H (a q.2) (w q.2) (projLinear (n + 1) (N + n) q.1) = 0 := by
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      rcases eq_or_ne (w q.2 i') 0 with h | h
      · rw [h, zero_smul]
      · obtain ⟨ha1, hO⟩ := hsupp _ _ h
        have hns : slot (a q.2) (projLinear (n + 1) (N + n) q.1) ∉ tsupport (H i') := by
          rw [ha1]
          intro hmem
          refine hKfree i _ (hwin i' (q.1, u q.2) (DimensionOne.pullPoint u σ ⟨q, hq'⟩).2 hO hmem i
            0 ⟨le_rfl, zero_le_one⟩) j ?_
          simp only [zero_mul, add_zero]
          exact hj
        rw [fderiv_of_notMem_tsupport ℝ hns, ContinuousLinearMap.zero_comp, smul_zero]
    have hd : fibreDeriv (move hH hHs a ha w hw).change
        (projLinear (n + 1) (N + n) q.1, q.2) = _ :=
      (hasFDerivAt_change hH (a q.2) (w q.2) (projLinear (n + 1) (N + n) q.1)).fderiv
    intro v
    obtain ⟨e, he, hev⟩ := ((DimensionOne.pullFamily u σ).isBordismFamily β).submersive q hq i j
      hj v
    refine ⟨_, Submodule.mem_map_of_mem he, fun j' hj' ↦ ?_⟩
    rw [← hev j' hj']
    simp [Generic.Move.tangentMap, hd, hflat, inclLinear]

end Family

end CobordismGeneral.Shear
