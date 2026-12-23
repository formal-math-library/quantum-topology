/-
The alternating sum of the multiplicities around a crossing counts the corners at it.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerFunction
import Canon.Lemmas.FloerAnalysis.TRI.PencilDiscWinding
import Canon.Lemmas.FloerAnalysis.TRI.WindingPartition

/-!
# The corners of a polygon and the multiplicities around a crossing

Let the boundary of a disc in the symmetric product be cut into edges, each lifted to tuples of
points on a family of curves.  At a crossing `p`, twice the alternating sum of the multiplicities
at the four points around `p` is the sum over the edges of the side of the family times the change
of the number of entries at `p`.  So a combination of polygons whose corners cancel has
alternating sums zero: its domain is periodic.

## Main result

* `FloerAnalysis.corner_identity`: the formula, for any number of edges.
-/

noncomputable section

namespace FloerAnalysis

open HeegaardFloer HeegaardFloer.DivisorLift HeegaardFloer.ModelDisk Complex Metric Set Filter
open scoped Topology Manifold ContDiff Real

variable {d : ℕ} {S : Type*} [TopologicalSpace S]

open Classical in
/-- The number of entries of a tuple that are equal to a point. -/
def entryCount (p : S) (P : Fin d → S) : ℤ :=
  ((Finset.univ.filter fun k => P k = p).card : ℤ)

omit [TopologicalSpace S] in
/-- The number does not depend on the order of the entries. -/
theorem entryCount_comp_perm (p : S) (P : Fin d → S) (σ : Equiv.Perm (Fin d)) :
    entryCount p (P ∘ σ) = entryCount p P := by
  classical
  rw [entryCount, entryCount]
  refine congrArg _ (Finset.card_nbij' σ σ.symm ?_ ?_ ?_ ?_) <;> intro a <;> simp

variable [ChartedSpace ℂ S] {p : S} {κ : ℂ} {δ : ℝ}

open Classical in
/-- The sum over the entries away from `p` of the principal arguments of the ratio. -/
def awaySum (p : S) (κ : ℂ) (P : Fin d → S) : ℝ :=
  ∑ k, if P k = p then 0 else Complex.arg (cornerRatio p κ (P k))

/-- It does not depend on the order of the entries. -/
theorem awaySum_comp_perm (p : S) (κ : ℂ) (P : Fin d → S) (σ : Equiv.Perm (Fin d)) :
    awaySum p κ (P ∘ σ) = awaySum p κ P :=
  Fintype.sum_equiv σ _ _ fun _ => rfl

/-- At an end of an edge all entries of which are at `p` or away from it, the sum of the
branches is `π` times the side times the number at `p`, plus the sum away from `p`. -/
theorem sum_cornerAngle (hκ : κ ≠ 0) (hδ : 0 < δ) (hκδ : ‖κ‖ * radius p < δ) {C : Set S}
    {ν : ℤ} (hC : HasCornerSide p κ δ C ν) {P : Fin d → S} (hP : ∀ k, P k ∈ C)
    (hend : ∀ k, P k = p ∨ ¬ IsNear p δ (P k)) :
    ∑ k, cornerAngle p κ ν (P k) = (ν : ℝ) * π * entryCount p P + awaySum p κ P := by
  classical
  rw [entryCount, awaySum, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : P k = p
  · have hnear : IsNear p δ (P k) := by
      rw [h]
      exact ⟨mem_chart_source ℂ p, by simpa using hδ⟩
    have hν : ν = 1 ∨ ν = -1 := hC.1.resolve_left (hC.2 _ (hP k) hnear).1
    simp [h, cornerAngle_self hκ hν]
  · simp [h, cornerAngle_eq_arg hC.1 (re_cornerRatio_pos hδ hκδ ((hend k).resolve_left h))]

/-- The points `exp (i s)`, `t i ≤ s ≤ t (i + 1)`, cover the circle. -/
theorem exists_mem_arc {m : ℕ} {t : ℕ → ℝ} (hend : t m = t 0 + 2 * π) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ i < m, ∃ s ∈ Icc (t i) (t (i + 1)), Complex.exp (s * I) = z := by
  obtain ⟨s, hs, hsz⟩ : ∃ s ∈ Ico (t 0) (t 0 + 2 * π), Complex.exp (s * I) = z := by
    refine ⟨toIcoMod Real.two_pi_pos (t 0) z.arg, toIcoMod_mem_Ico _ _ _, ?_⟩
    rw [toIcoMod]
    have hz' : Complex.exp (z.arg * I) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz, ofReal_one, one_mul] at this
    conv_rhs => rw [← hz']
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(toIcoDiv Real.two_pi_pos (t 0) z.arg), ?_⟩
    push_cast [zsmul_eq_mul]
    ring
  have hex : ∀ j, j ≤ m → t 0 ≤ s → s < t j → ∃ i < m, s ∈ Icc (t i) (t (i + 1)) := by
    intro j
    induction j with
    | zero => exact fun _ h0 h => absurd h (not_lt.2 h0)
    | succ j ih =>
      intro hj h0 h
      by_cases h' : s < t j
      · exact ih (by omega) h0 h'
      · exact ⟨j, by omega, not_lt.1 h', h.le⟩
  obtain ⟨i, hi, his⟩ := hex m le_rfl hs.1 (hend ▸ hs.2)
  exact ⟨i, hi, s, his, hsz⟩

variable [RiemannSurface S] [Nonempty S]

omit [RiemannSurface S] [Nonempty S] in
/-- A curve with a side avoids the four points around the crossing. -/
theorem pencilForm_ne_zero_of_side (hκ : κ ≠ 0) (hδ : 0 < δ) (hδr : δ ≤ radius p)
    (hκδ : ‖κ‖ * radius p < δ) {C : Set S} {ν : ℤ} (hC : HasCornerSide p κ δ C ν) {s : S}
    (hs : s ∈ C) : pencilForm p κ s ≠ 0 ∧ pencilForm p (-κ) s ≠ 0 ∧
      pencilForm p (I * κ) s ≠ 0 ∧ pencilForm p (-(I * κ)) s ≠ 0 := by
  have h := right_ne_zero_of_mul
    (slitPlane_ne_zero (mul_cornerRatio_mem_slitPlane hκ hδ hδr hκδ hC hs))
  rw [cornerRatio, div_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- **The corner identity.**  `n₀, n₁, n₂, n₃` are the multiplicities of the disc at the four
points around `p`, as windings about their divisors; on the `i`-th edge the disc lifts to tuples `P i` on the curves `C i` of side
`ν i`, and at the ends of the edge every entry is `p` or away from `p`.  Then
`2 (n₀ - n₁ + n₂ - n₃)` is the sum of `ν i` times the change of the number of entries at `p`. -/
theorem corner_identity {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hκ : κ ≠ 0)
    (hδ : 0 < δ) (hδr : δ ≤ radius p) (hκδ : ‖κ‖ * radius p < δ) {n₀ n₁ n₂ n₃ : ℤ}
    (h₀ : HasDiscWinding SymmetricProductSpace.mk (pencilPoint p κ) (diskExtension u) n₀)
    (h₁ : HasDiscWinding SymmetricProductSpace.mk (pencilPoint p (I * κ)) (diskExtension u) n₁)
    (h₂ : HasDiscWinding SymmetricProductSpace.mk (pencilPoint p (-κ)) (diskExtension u) n₂)
    (h₃ : HasDiscWinding SymmetricProductSpace.mk (pencilPoint p (-(I * κ))) (diskExtension u) n₃)
    {m : ℕ} {t : ℕ → ℝ} (hmono : ∀ i < m, t i ≤ t (i + 1)) (hend : t m = t 0 + 2 * π)
    {C : ℕ → Set S} {ν : ℕ → ℤ} {P : ℕ → ℝ → Fin d → S}
    (hC : ∀ i < m, HasCornerSide p κ δ (C i) (ν i))
    (hPc : ∀ i < m, ContinuousOn (P i) (Icc (t i) (t (i + 1))))
    (hPq : ∀ i < m, ∀ s ∈ Icc (t i) (t (i + 1)),
      SymmetricProductSpace.mk (P i s) = diskExtension u (Complex.exp (s * I)))
    (hPC : ∀ i < m, ∀ s ∈ Icc (t i) (t (i + 1)), ∀ k, P i s k ∈ C i)
    (hends : ∀ i < m, ∀ k, (P i (t i) k = p ∨ ¬ IsNear p δ (P i (t i) k)) ∧
      (P i (t (i + 1)) k = p ∨ ¬ IsNear p δ (P i (t (i + 1)) k))) :
    2 * (n₀ - n₁ + n₂ - n₃) = ∑ i ∈ Finset.range m,
      ν i * (entryCount p (P i (t (i + 1))) - entryCount p (P i (t i))) := by
  have hq := SymmetricProductSpace.isQuotientMap_mk (S := S) (d := d)
  have hfib := fun P P' : Fin d → S => SymmetricProductSpace.mk_eq_mk_iff P P'
  obtain ⟨G, hGc, hGl⟩ := exists_lift p hq hfib (isCompact_closedBall (0 : ℂ) 1)
    (fun z hz r hr => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem (by simp) hz hr)
    (MultiplicityUnique.continuousOn_diskExtension u)
  have hoff : ∀ z ∈ sphere (0 : ℂ) 1, ∀ Q, SymmetricProductSpace.mk Q = diskExtension u z →
      ∀ k, pencilForm p κ (Q k) ≠ 0 ∧ pencilForm p (-κ) (Q k) ≠ 0 ∧
        pencilForm p (I * κ) (Q k) ≠ 0 ∧ pencilForm p (-(I * κ)) (Q k) ≠ 0 := by
    intro z hz Q hQ k
    obtain ⟨i, hi, s, hs, rfl⟩ := exists_mem_arc hend z (mem_sphere_zero_iff_norm.1 hz)
    obtain ⟨σ, rfl⟩ := (hfib _ _).1 ((hPq i hi s hs).trans hQ.symm)
    exact pencilForm_ne_zero_of_side hκ hδ hδr hκδ (hC i hi) (hPC i hi s hs (σ k))
  have w₀ := hasWinding_pencilEval_of_hasDiscWinding hGc hGl (fun z hz Q hQ k e =>
    (hoff z hz Q hQ k).1 ((pencilForm_eq_zero_iff p κ).2 e)) h₀
  have w₁ := hasWinding_pencilEval_of_hasDiscWinding hGc hGl (fun z hz Q hQ k e =>
    (hoff z hz Q hQ k).2.2.1 ((pencilForm_eq_zero_iff p _).2 e)) h₁
  have w₂ := hasWinding_pencilEval_of_hasDiscWinding hGc hGl (fun z hz Q hQ k e =>
    (hoff z hz Q hQ k).2.1 ((pencilForm_eq_zero_iff p _).2 e)) h₂
  have w₃ := hasWinding_pencilEval_of_hasDiscWinding hGc hGl (fun z hz Q hQ k e =>
    (hoff z hz Q hQ k).2.2.2 ((pencilForm_eq_zero_iff p _).2 e)) h₃
  -- the ratio along the boundary
  set Hs : ℂ → ℂ := fun z => pencilEval κ (G z) * pencilEval (-κ) (G z) /
    (pencilEval (I * κ) (G z) * pencilEval (-(I * κ)) (G z)) with hHs
  have hne : ∀ z : ℂ, ‖z‖ = 1 → pencilEval κ (G z) * pencilEval (-κ) (G z) ≠ 0 ∧
      pencilEval (I * κ) (G z) * pencilEval (-(I * κ)) (G z) ≠ 0 := fun z hz =>
    ⟨mul_ne_zero (w₀.ne_zero hz) (w₂.ne_zero hz), mul_ne_zero (w₁.ne_zero hz) (w₃.ne_zero hz)⟩
  have hHc : ContinuousOn Hs (sphere 0 1) := by
    have hc : ∀ c : ℂ, ContinuousOn (fun z => pencilEval c (G z)) (sphere 0 1) := fun c =>
      (continuous_pencilEval c).comp_continuousOn (hGc.mono sphere_subset_closedBall)
    exact ((hc _).mul (hc _)).div ((hc _).mul (hc _))
      fun z hz => (hne z (mem_sphere_zero_iff_norm.1 hz)).2
  obtain ⟨w, hw⟩ := exists_hasWinding hHc fun z hz => div_ne_zero (hne z hz).1 (hne z hz).2
  have hsum : n₀ + n₂ = w + (n₁ + n₃) :=
    ((w₀.mul w₂).congr fun z hz => by
      simp only [hHs]
      rw [div_mul_cancel₀ _ (hne z hz).2]).unique (hw.mul (w₁.mul w₃))
  -- on the boundary it is the product over the entries
  have hprod : ∀ i < m, ∀ s ∈ Icc (t i) (t (i + 1)),
      Hs (Complex.exp (s * I)) = ∏ k, cornerRatio p κ (P i s k) := by
    intro i hi s hs
    obtain ⟨a, ha, hGa⟩ :=
      hGl _ (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le) _ (hPq i hi s hs)
    simp only [hHs, hGa, pencilEval_smul_coordVec, cornerRatio]
    rw [mul_mul_mul_comm, mul_mul_mul_comm a (∏ k, pencilForm p (I * κ) (P i s k)),
      mul_div_mul_left _ _ (mul_ne_zero ha ha), Finset.prod_div_distrib,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hϑ : ∀ i < m, ∀ s ∈ Icc (t i) (t (i + 1)),
      Complex.exp (((∑ k, cornerAngle p κ (ν i) (P i s k) : ℝ) : ℂ) * I) =
        Hs (Complex.exp (s * I)) / ‖Hs (Complex.exp (s * I))‖ := by
    intro i hi s hs
    have h0 := div_ne_zero (hne _ (Complex.norm_exp_ofReal_mul_I s)).1
      (hne _ (Complex.norm_exp_ofReal_mul_I s)).2
    change Hs (Complex.exp (s * I)) ≠ 0 at h0
    rw [hprod i hi s hs] at h0 ⊢
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum, norm_prod]
    push_cast
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ =>
      exp_cornerAngle fun h => h0 (Finset.prod_eq_zero (Finset.mem_univ k) h)
  have hϑc : ∀ i < m, ContinuousOn (fun s => ∑ k, cornerAngle p κ (ν i) (P i s k))
      (Icc (t i) (t (i + 1))) := fun i hi => continuousOn_finsetSum _ fun k _ =>
    (continuousOn_cornerAngle hκ hδ hδr hκδ (hC i hi)).comp
      ((continuous_apply k).comp_continuousOn (hPc i hi)) fun s hs => hPC i hi s hs k
  have hkey := sum_angle_increase_eq hw hHc hmono hend hϑc hϑ
  -- the sum away from `p` is the same on both sides of a corner
  set F : ℕ → ℝ := fun i =>
    if i < m then awaySum p κ (P i (t i)) else awaySum p κ (P 0 (t 0)) with hF
  have hnext : ∀ i < m, awaySum p κ (P i (t (i + 1))) = F (i + 1) := by
    intro i hi
    have hqe := hPq i hi _ (right_mem_Icc.2 (hmono i hi))
    simp only [hF]
    split_ifs with h
    · obtain ⟨σ, hσ⟩ := (hfib _ _).1
        (hqe.trans (hPq (i + 1) h _ (left_mem_Icc.2 (hmono _ h))).symm)
      rw [hσ, awaySum_comp_perm]
    · have him : i + 1 = m := by omega
      have hcl : Complex.exp ((t (i + 1) : ℂ) * I) = Complex.exp ((t 0 : ℂ) * I) := by
        rw [him, hend]
        exact exp_add_two_pi_mul_I _
      obtain ⟨σ, hσ⟩ := (hfib _ _).1
        ((hPq 0 (by omega) _ (left_mem_Icc.2 (hmono 0 (by omega)))).trans (hcl ▸ hqe).symm)
      rw [hσ, awaySum_comp_perm]
  have hedge : ∀ i ∈ Finset.range m,
      (∑ k, cornerAngle p κ (ν i) (P i (t (i + 1)) k) -
        ∑ k, cornerAngle p κ (ν i) (P i (t i) k)) =
      π * ((ν i * (entryCount p (P i (t (i + 1))) - entryCount p (P i (t i))) : ℤ) : ℝ) +
        (F (i + 1) - F i) := by
    intro i hi'
    have hi := Finset.mem_range.1 hi'
    rw [sum_cornerAngle hκ hδ hκδ (hC i hi)
        (hPC i hi _ (right_mem_Icc.2 (hmono i hi))) fun k => (hends i hi k).2,
      sum_cornerAngle hκ hδ hκδ (hC i hi)
        (hPC i hi _ (left_mem_Icc.2 (hmono i hi))) fun k => (hends i hi k).1,
      hnext i hi, show awaySum p κ (P i (t i)) = F i by simp [hF, hi]]
    push_cast
    ring
  have hF0 : F m = F 0 := by
    simp only [hF, lt_irrefl, if_false]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl hedge, Finset.sum_add_distrib, Finset.sum_range_sub F, hF0, sub_self,
    add_zero, ← Finset.mul_sum, ← Int.cast_sum] at hkey
  have hreal := mul_left_cancel₀ Real.pi_ne_zero (hkey.trans (by ring : _ = π * (2 * (w : ℝ))))
  have hint : (∑ i ∈ Finset.range m,
      ν i * (entryCount p (P i (t (i + 1))) - entryCount p (P i (t i)))) = 2 * w := by
    exact_mod_cast hreal
  rw [hint]
  omega

end FloerAnalysis
