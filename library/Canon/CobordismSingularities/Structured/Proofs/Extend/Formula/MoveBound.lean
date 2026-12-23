import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.BandSources
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Bumps

/-!
# Bounds for the moved points

The points of a stratum are bounded, and the retracted values of the approximations lie in the
doubles of the finitely many links, which are compact.  The weights of a stage lie between zero
and one, so the moved points are bounded.

## Main results

* `CobordismSingularities.Extend.abs_isotopy_le`: the bound of the isotopy.
* `CobordismSingularities.Extend.exists_forall_abs_le`: the points of a stratum are bounded.
* `CobordismSingularities.Extend.IsStage.exists_bound_movedPoint`: the moved points are bounded.
-/

open HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l}

/-- Extending by zero does not increase the norm. -/
theorem abs_extendZero_le {r : ℕ} (e : Fin r → ℝ) (c : ℕ) : |extendZero r e c| ≤ ‖e‖ := by
  unfold extendZero
  split_ifs with hc
  · exact norm_le_pi_norm e ⟨c, hc⟩
  · simp

/-- A combination by a weight between zero and one keeps a bound. -/
theorem abs_combination_le {a x y B : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |(1 - a) * x + a * y| ≤ B := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ha.2), abs_of_nonneg ha.1]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ha.2), mul_le_mul_of_nonneg_left hy ha.1]

/-- The weights of the witness are between zero and one. -/
theorem slotWeight_mem_Icc {k i : ℕ} (δ : ℝ) (x : ℕ → ℝ) (p : ℕ) :
    slotWeight k i δ x p ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _,
    Finset.prod_le_one (fun _ _ => Real.smoothTransition.nonneg _)
      fun _ _ => Real.smoothTransition.le_one _⟩

/-- **The isotopy is bounded** by twice the bound of the sequences. -/
theorem abs_isotopy_le {k i : ℕ} {δ a c t B : ℝ} {q e : ℕ → ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hq : ∀ p, |q p| ≤ B)
    (he : ∀ p, |e p| ≤ B) (p : ℕ) : |isotopy k i δ a c t q e p| ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hq 0)
  have hx : ∀ p, |((1 - t) • q + t • e) p| ≤ B := fun p => abs_combination_le ht (hq p) (he p)
  by_cases hp : ∃ b, blockCoord k i b = p
  swap
  · rw [isotopy_of_forall_ne _ _ _ _ _ _ (not_exists.1 hp)]
    exact (abs_combination_le ht (hq p) (he p)).trans (by linarith)
  obtain ⟨b, rfl⟩ := hp
  simp only [isotopy, Pi.add_apply (spread _ _ _ _), Pi.smul_apply c, spread_blockCoord,
    witness_blockCoord, smul_eq_mul]
  rw [two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · exact abs_combination_le ha (hx _) (hx _)
    · simpa using abs_combination_le ha (hx (blockCoord k i b)) (abs_zero.trans_le hB)
  · split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg hc.1, abs_of_nonneg (slotWeight_mem_Icc _ _ _).1]
      exact mul_le_of_le_one_left hB hc.2 |>.trans' (mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (abs_nonneg _) (slotWeight_mem_Icc _ _ _).2).trans (hq _)) hc.1)
    · simpa using hB

/-- **The points of a stratum are bounded.** -/
theorem exists_forall_abs_le (J : Fin (k + 1)) (β : Fin m) :
    ∃ B : ℝ, ∀ z ∈ p.strata J β, ∀ c, |z.1.1.1 c| ≤ B := by
  obtain ⟨r, σ, -, hσ⟩ := p.2.1 J
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (σ β).isBounded
  refine ⟨B, fun z hz c => ?_⟩
  obtain ⟨x, hx, he⟩ := (hσ β).2.2.exists_mem hz
  rw [he]
  exact (abs_extendZero_le x.1 c).trans (hB _ ⟨x, hx, rfl⟩)

variable (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)

include h hX hk in
/-- **The moved points are bounded.** -/
theorem IsStage.exists_bound_movedPoint (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    ∃ B : ℝ, ∀ z ∈ p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β,
      z.1.1.1 (radialCoord k i) < W → ∀ zS ∈ p.strata i.succ β, zS.1 = stratumPart k i z.1 →
        ∀ c, |movedPoint X i R W τ A C G zS.2.proj j β z.1.1 c| ≤ B := by
  obtain ⟨Bq, hBq⟩ := exists_forall_abs_le (p := p) (j.castLE (Nat.succ_le_succ i.isLt.le)) β
  have := discreteTopology_label (X := X) i
  choose Be hBe using fun x : (X.toStructured.bundle i.succ).Base =>
    (isCompact_linkDouble (SingularityShape.isLinkFibre_toStructured hX i) (i.isLt.trans_le hk)
      (R x).room j).isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := ((finite_labels (p.2.1 i.succ) β).image Be).bddAbove
  refine ⟨3 * max Bq M, fun z hz hlt zS hS hzS c => ?_⟩
  obtain ⟨q, hq, -, he⟩ := exists_eq_bandVector h.flat ⟨z, hz, rfl⟩ hlt
  have hq1 : zS.1 = q.1 := by
    rw [hzS, he, stratumPart_bandVector hq]
  have hO := h.sourceApprox_mem hq hS hq1
  rw [← approxValue_bandVector hq, ← he] at hO
  obtain ⟨e, heD, heq⟩ := retract_mem_linkDouble (R := R) hO
  have hfree : ∀ d, |freePart k i z.1.1.1 d| ≤ max Bq M ∧
      |(z.1.1.1 - freePart k i z.1.1.1) d| ≤ max Bq M := by
    intro d
    have h0 : (0 : ℝ) ≤ max Bq M := (abs_nonneg _).trans ((hBq z hz 0).trans (le_max_left _ _))
    have h1 := (hBq z hz d).trans (le_max_left _ M)
    rw [Pi.sub_apply, freePart_eq_indicator i.isLt.le]
    by_cases hd : d ∈ range (linkCoord k i) <;> simp [hd, h0, h1]
  have hbe : ∀ d, |retract X i R zS.2.proj j (approxValue i W G j β z.1.1) d| ≤ max Bq M :=
    fun d => by
      rw [heq]
      exact ((abs_extendZero_le e d).trans (hBe _ e heD)).trans
        ((hM ⟨_, ⟨zS, hS, rfl⟩, rfl⟩).trans (le_max_right _ _))
  obtain ⟨hτ, hA, hC⟩ := h.mem_Icc z.1.1.2.2
  have hσ0 := Real.smoothTransition.nonneg
  have hσ1 := Real.smoothTransition.le_one
  simp only [movedPoint, Pi.add_apply]
  refine (abs_add_le _ _).trans ?_
  rw [show (3 : ℝ) * max Bq M = max Bq M + 2 * max Bq M by ring]
  refine add_le_add (hfree c).2 (abs_isotopy_le ?_ ?_ (stepWeight_mem_Icc _)
    (fun d => (hfree d).1) hbe c)
  · exact unitInterval.mul_mem (unitInterval.mul_mem hA ⟨hσ0 _, hσ1 _⟩)
      ⟨sub_nonneg.2 (hσ1 _), sub_le_self _ (hσ0 _)⟩
  · exact unitInterval.mul_mem (unitInterval.mul_mem hC ⟨hσ0 _, hσ1 _⟩)
      ⟨sub_nonneg.2 (hσ1 _), sub_le_self _ (hσ0 _)⟩

end CobordismSingularities.Extend
