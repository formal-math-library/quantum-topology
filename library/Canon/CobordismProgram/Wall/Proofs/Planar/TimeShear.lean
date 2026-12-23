import Canon.CobordismLow.DimensionTwo.Proofs.Moves.Shear

/-!
# Shears of the first time across cuts of the second direction

A shear of the first time by functions which move points only between the intervals of the first
direction fits a family: over the intervals of the second direction it keeps the last time.  Such
functions may be given on the coordinates themselves, since on the points of a member the slot
determines them, and derivatives along the member do not change.

## Main definitions

* `CobordismProgram.Walls.slotBack`: coordinates read off a slot.

## Main results

* `CobordismProgram.Walls.fits_timeShear`: the moves fit.
* `CobordismProgram.Walls.fderiv_slotShift`: derivatives along the members.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (Coords)
open CobordismLow.DimensionTwo.Shear (Slot slot slotDeriv timeShift move change IsWindow
  exists_mul_eq_sum hasFDerivAt_change hasFDerivAt_slot)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Walls

open CobordismLow

variable {N M m : ℕ} {k : Fin 2 → ℕ} {l b : SimplexCategory} {ι : Type} [Fintype ι]
  {H : ι → Slot N → ℝ} {P : Type} [TopologicalSpace P]

/-- **Windows free in the first direction give fitting shears of the first time.** -/
theorem fits_timeShear {σ : BordismFamily 2 m k b.len} (hN : Generic.IsChartBound σ (N + 1))
    {K : Set ((Fin 2 → ℝ) × TopologicalSimplex b.len)} (hK : IsCompact K)
    (hKbox : K ⊆ σ.intervals.box)
    (hKfree : ∀ z ∈ K, ∀ j, z.1 0 ∉ Icc ((σ.intervals 0).lo j z.2) ((σ.intervals 0).hi j z.2))
    {O : ι → Set (TopologicalSimplex b.len)} (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (hHs : ∀ i, HasCompactSupport (H i)) (hwin : ∀ i, IsWindow σ K (O i) (H i))
    (u : C(TopologicalSimplex l.len, TopologicalSimplex b.len))
    (a : C(TopologicalSimplex l.len, ℝ)) (ha : ∀ p, |a p| ≤ 1)
    (w : C(TopologicalSimplex l.len, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1)
    (hw0 : ∀ p i, 0 ≤ w p i) (hsum : ∀ p, ∑ i, w p i ≤ 1)
    (hsupp : ∀ p i, w p i ≠ 0 → a p = 1 ∧ u p ∈ O i) :
    (move hH hHs a ha w hw).Fits (DimensionOne.pullFamily u σ) ∧
      ∀ q ∈ (DimensionOne.pullFamily u σ).total, ∀ j,
        (((move hH hHs a ha w hw).apply q).1.2 0 ∈
            Icc ((σ.intervals 0).lo j (u q.2)) ((σ.intervals 0).hi j (u q.2))) →
          ((move hH hHs a ha w hw).apply q).1.2 = q.1.2 := by
  have hdisp : ∀ q ∈ (DimensionOne.pullFamily u σ).total,
      ∑ i, w q.2 i * H i (slot (a q.2) (projLinear 2 (N + 1) q.1)) ≠ 0 →
      (q.1.2, u q.2) ∈ K ∧ (((move hH hHs a ha w hw).apply q).1.2, u q.2) ∈ K := by
    intro q hq hne
    obtain ⟨i, hi, hHi, θ, hθ, he⟩ := exists_mul_eq_sum (hw0 q.2) (hsum q.2) hne
    obtain ⟨ha1, hO⟩ := hsupp _ _ hi
    rw [DimensionTwo.Shear.time_apply, ← he, ha1]
    rw [ha1] at hHi
    have hmem := hwin i (q.1, u q.2) (DimensionOne.pullPoint u σ ⟨q, hq⟩).2 hO
      (subset_tsupport _ hHi)
    exact ⟨by simpa using hmem 0 ⟨le_rfl, zero_le_one⟩, hmem θ hθ⟩
  have hzero : ∀ q ∈ (DimensionOne.pullFamily u σ).total, ∀ j,
      (((move hH hHs a ha w hw).apply q).1.2 0 ∈
        Icc ((σ.intervals 0).lo j (u q.2)) ((σ.intervals 0).hi j (u q.2))) →
      ∑ i, w q.2 i * H i (slot (a q.2) (projLinear 2 (N + 1) q.1)) = 0 := fun q hq j hj ↦ by
    by_contra hne
    exact hKfree _ (hdisp q hq hne).2 j hj
  refine ⟨⟨⟨((Prod.fst '' K) ×ˢ univ) ∩ Prod.map id u ⁻¹' K,
    ((hK.image continuous_fst).prod isCompact_univ).inter_right
      (hK.isClosed.preimage (continuous_id.prodMap u.continuous)),
    fun z hz i ↦ hKbox hz.2 i, fun q hq ↦ ?_⟩, fun β q hq i j hj ↦ ?_, hN.pull u⟩,
    fun q hq j hj ↦ ?_⟩
  · by_cases hne : ∑ i, w q.2 i * H i (slot (a q.2) (projLinear 2 (N + 1) q.1)) = 0
    · exact Or.inl (by simp [move, change, hne])
    · obtain ⟨h₁, h₂⟩ := hdisp q hq hne
      rw [Generic.Move.time_apply] at h₂
      exact Or.inr ⟨⟨⟨⟨_, h₁, rfl⟩, trivial⟩, h₁⟩, ⟨⟨⟨_, h₂, rfl⟩, trivial⟩, h₂⟩⟩
  · have hq' : q ∈ (DimensionOne.pullFamily u σ).total := mem_iUnion.2 ⟨β, hq⟩
    have hd : fibreDeriv (move hH hHs a ha w hw).change (projLinear 2 (N + 1) q.1, q.2) = _ :=
      (hasFDerivAt_change hH (a q.2) (w q.2) (projLinear 2 (N + 1) q.1)).fderiv
    have hcut : q.1.2 i ∈ Icc (((DimensionOne.pullFamily u σ).intervals i).lo j q.2)
        (((DimensionOne.pullFamily u σ).intervals i).hi j q.2) ∧
          (i = 0 → timeShift H (a q.2) (w q.2) (projLinear 2 (N + 1) q.1) = 0) := by
      rcases eq_or_ne i 0 with rfl | hi
      · have h0 := hzero q hq' j hj
        rw [DimensionTwo.Shear.time_apply, h0, zero_smul, add_zero] at hj
        refine ⟨hj, fun _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_⟩
        rcases eq_or_ne (w q.2 i') 0 with h | h
        · rw [h, zero_smul]
        · obtain ⟨ha1, hO⟩ := hsupp _ _ h
          have hns : slot (a q.2) (projLinear 2 (N + 1) q.1) ∉ tsupport (H i') := by
            rw [ha1]
            intro hmem
            refine hKfree _ (hwin i' (q.1, u q.2) (DimensionOne.pullPoint u σ ⟨q, hq'⟩).2 hO
              hmem 0 ⟨le_rfl, zero_le_one⟩) j ?_
            simp only [zero_mul, zero_smul, add_zero]
            exact hj
          rw [fderiv_of_notMem_tsupport ℝ hns, ContinuousLinearMap.zero_comp, smul_zero]
      · rw [DimensionTwo.Shear.time_apply] at hj
        exact ⟨by simpa [Pi.single_eq_of_ne hi] using hj, fun h ↦ absurd h hi⟩
    intro v
    obtain ⟨e, he, hev⟩ := ((DimensionOne.pullFamily u σ).isBordismFamily β).submersive q hq i j
      hcut.1 v
    refine ⟨_, Submodule.mem_map_of_mem he, fun j' hj' ↦ ?_⟩
    rw [← hev j' hj']
    rcases eq_or_ne i 0 with hi | hi
    · simp [Generic.Move.tangentMap, hd, hcut.2 hi, inclLinear]
    · have : j' ≠ 0 := fun h ↦ hi (le_antisymm (h ▸ hj') (Fin.zero_le i))
      simp [Generic.Move.tangentMap, hd, inclLinear, Pi.single_eq_of_ne this]
  · rw [DimensionTwo.Shear.time_apply, hzero q hq j hj, zero_smul, add_zero]

/-- A shear of the first time keeps the other coordinates and times of points. -/
theorem apply_timeShear_of_ne (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hHs : ∀ i, HasCompactSupport (H i))
    (a : C(P, ℝ)) (ha : ∀ p, |a p| ≤ 1) (w : C(P, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1)
    (q : Ambient 2 × P) :
    (∀ j, j ≠ N → ((move hH hHs a ha w hw).apply q).1.1 j = q.1.1 j) ∧
      ((move hH hHs a ha w hw).apply q).1.2 1 = q.1.2 1 := by
  refine ⟨fun j hj ↦ ?_, by rw [DimensionTwo.Shear.time_apply]; simp⟩
  by_cases hlt : j < N + 1
  · simp [Generic.Move.apply, move, change, inclLinear, Nat.le_of_lt_succ hlt, Pi.single_eq_of_ne
      (fun e : (⟨j, hlt⟩ : Fin (N + 1)) = Fin.last N ↦ hj (congrArg Fin.val e))]
  · simp [Generic.Move.apply, move, change, inclLinear, show ¬j ≤ N by omega]

/-- The derivative of a shear of the first time. -/
theorem tangentMap_timeShear (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (hHs : ∀ i, HasCompactSupport (H i)) (a : C(P, ℝ)) (ha : ∀ p, |a p| ≤ 1)
    (w : C(P, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1) (q : Ambient 2 × P) (v : Ambient 2) :
    (∀ j, j ≠ N → ((move hH hHs a ha w hw).tangentMap q v).1 j = v.1 j) ∧
      ((move hH hHs a ha w hw).tangentMap q v).2 1 = v.2 1 ∧
      ((move hH hHs a ha w hw).tangentMap q v).2 0 = v.2 0 +
        timeShift H (a q.2) (w q.2) (projLinear 2 (N + 1) q.1) (projLinear 2 (N + 1) v) := by
  have hd : fibreDeriv (move hH hHs a ha w hw).change (projLinear 2 (N + 1) q.1, q.2) = _ :=
    (hasFDerivAt_change hH (a q.2) (w q.2) (projLinear 2 (N + 1) q.1)).fderiv
  refine ⟨fun j hj ↦ ?_, by simp [Generic.Move.tangentMap, hd, inclLinear],
    by simp [Generic.Move.tangentMap, hd, inclLinear]⟩
  by_cases hlt : j < N + 1
  · simp [Generic.Move.tangentMap, hd, inclLinear, Nat.le_of_lt_succ hlt, Pi.single_eq_of_ne
      (fun e : (⟨j, hlt⟩ : Fin (N + 1)) = Fin.last N ↦ hj (congrArg Fin.val e))]
  · simp [Generic.Move.tangentMap, hd, inclLinear, show ¬j ≤ N by omega]

/-- The coordinates read off a slot: the spare coordinate gives the first time. -/
def slotBack (N M : ℕ) (y : Slot N) : Coords M :=
  (fun j ↦ if h : (j : ℕ) < N then y.1 ⟨j, h.trans N.lt_succ_self⟩ else 0,
    ![Real.tan (y.1 (Fin.last N)), y.2])

/-- Reading is smooth where the tangent is. -/
theorem contDiffAt_slotBack {y : Slot N} (hy : Real.cos (y.1 (Fin.last N)) ≠ 0) :
    ContDiffAt ℝ ∞ (slotBack N M) y := by
  have hc : ∀ j, ContDiffAt ℝ ∞ (fun z : Slot N ↦ z.1 j) y := fun j ↦
    ((contDiff_apply ℝ ℝ j).comp contDiff_fst).contDiffAt
  refine (contDiffAt_pi.2 fun j ↦ ?_).prodMk (contDiffAt_pi.2 fun i ↦ ?_)
  · by_cases h : (j : ℕ) < N
    · simpa [h] using hc _
    · simp only [h, dite_false]
      exact contDiffAt_const
  · fin_cases i
    · have h : ContDiffAt ℝ ∞ (fun z : Slot N ↦ Real.tan (z.1 (Fin.last N))) y :=
        ContDiffAt.comp (g := Real.tan) (f := fun z : Slot N ↦ z.1 (Fin.last N)) y
          (Real.contDiffAt_tan.2 hy) (hc _)
      exact h
    · exact contDiffAt_snd

/-- On points with vanishing spare coordinate reading undoes the slot. -/
theorem slotBack_slot {x : (Fin (N + 1) → ℝ) × (Fin 2 → ℝ)} (hx : x.1 (Fin.last N) = 0) :
    slotBack N M (slot 1 x) = projLinear 2 M (inclLinear 2 (N + 1) x) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext (Fin.forall_fin_two.2
    ⟨by simp [slotBack, slot, hx, Real.tan_arctan, projLinear, inclLinear], by
      simp [slotBack, slot, projLinear, inclLinear]⟩))
  rcases lt_trichotomy (j : ℕ) N with h | h | h
  · simp [slotBack, slot, projLinear, inclLinear, h, h.le, Pi.single_eq_of_ne
      (fun e : (⟨j, h.trans N.lt_succ_self⟩ : Fin (N + 1)) = Fin.last N ↦
        h.ne (congrArg Fin.val e))]
  · simp only [slotBack, h, lt_irrefl, dite_false]
    simpa [projLinear, inclLinear, h, Fin.last] using hx.symm
  · simp [slotBack, projLinear, inclLinear, not_lt.2 h.le, not_le.2 h]

/-- **Derivatives along the members.** Where a function of the slot is one of the coordinates
read off it, their derivatives agree along vectors with vanishing spare coordinate. -/
theorem fderiv_slotShift {h : Slot N → ℝ} (hh : ContDiff ℝ ∞ h) {g : Coords M → ℝ}
    (hg : ContDiff ℝ ∞ g) {x v : (Fin (N + 1) → ℝ) × (Fin 2 → ℝ)}
    (hx : x.1 (Fin.last N) = 0) (hv : v.1 (Fin.last N) = 0)
    (heq : h =ᶠ[𝓝 (slot 1 x)] g ∘ slotBack N M) :
    fderiv ℝ h (slot 1 x) (slotDeriv 1 x v) =
      fderiv ℝ g (projLinear 2 M (inclLinear 2 (N + 1) x))
        (projLinear 2 M (inclLinear 2 (N + 1) v)) := by
  let L : (Fin (N + 1) → ℝ) × (Fin 2 → ℝ) →L[ℝ] Coords M :=
    (projLinear 2 M).comp (inclLinear 2 (N + 1))
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h₁ : HasDerivAt (fun t : ℝ ↦ h (slot 1 (x + t • v)))
      (fderiv ℝ h (slot 1 x) (slotDeriv 1 x v)) 0 :=
    (((hh.differentiable (by simp)) (slot 1 x)).hasFDerivAt.comp x
      (hasFDerivAt_slot 1 x)).comp_hasDerivAt_of_eq 0 hline (by simp)
  have h₂ : HasDerivAt (fun t : ℝ ↦ g (L (x + t • v))) (fderiv ℝ g (L x) (L v)) 0 :=
    (((hg.differentiable (by simp)) (L x)).hasFDerivAt.comp x
      L.hasFDerivAt).comp_hasDerivAt_of_eq 0 hline (by simp)
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  have hc : ContinuousAt (fun t : ℝ ↦ slot 1 (x + t • v)) 0 :=
    ((hasFDerivAt_slot 1 x).continuousAt).comp_of_eq hline.continuousAt (by simp)
  have he : ∀ᶠ y in 𝓝 (slot 1 (x + (0 : ℝ) • v)), h y = (g ∘ slotBack N M) y := by
    rwa [zero_smul, add_zero]
  filter_upwards [hc.eventually he] with t ht
  rw [ht, Function.comp_apply, slotBack_slot (by simp [hx, hv])]
  rfl

end CobordismProgram.Walls
