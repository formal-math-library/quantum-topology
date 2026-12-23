/-
Forms of top degree on configurations with a contracted cluster.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ConfigurationScales
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterModel
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Domination at a contracting cluster

When the relative positions of a cluster are contracted by `t ≤ 1`, a velocity which respects the
scales at scale one gives one which respects the scales at scale `t`, with a constant independent
of `t`, provided no pair of one class joins the cluster to the outside and, for a cluster in the
interior, its points keep away from the boundary.  So the forms of top degree bounded on such
velocities, pulled back by the coordinates at scale `t`, are dominated by one locally integrable
function.

* `BVBFV.IsClusterTame`: the velocities respecting the scales of a clustering.
* `BVBFV.exists_boundaryModelMap_tame`, `BVBFV.exists_interiorModelMap_tame`: scaled velocities.
* `BVBFV.exists_linearCoordinates_bound`: the domination.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {α : Type*}

/-- The velocity `x` at the configuration `w` is bounded and respects, with constant `C`, the
scales of the pairs of each class of `cl`. -/
def IsClusterTame (cl : Fin k ⊕ Fin m → α) (C : ℝ) (w x : ConfigurationVector n k m) : Prop :=
  ‖x‖ ≤ C ∧ ∀ p q, cl p = cl q → p ≠ q →
    IsPairTame C (configurationPosition p w) (configurationPosition q w)
      (configurationPosition p x, configurationPosition q x)

/-- The velocities respecting the scales grow with the constant. -/
theorem IsPairTame.mono {C C' : ℝ} (h : C ≤ C') {a b : EuclideanSpace ℝ (Fin (n + 1))}
    {v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))} (ha : 0 ≤ a 0)
    (hv : IsPairTame C a b v) : IsPairTame C' a b v := by
  obtain ⟨h1, σ, lam, hlam, hlamσ, h2, h3, h4, h5⟩ := hv
  refine ⟨h1.trans h, σ, lam, hlam, hlamσ.trans h, h2, fun hσ => ?_, h4, fun hσ => ?_⟩
  · exact ⟨(h3 hσ).1.trans (mul_le_mul_of_nonneg_right h ha),
      (h3 hσ).2.trans (mul_le_mul_of_nonneg_right h ha)⟩
  · exact ⟨(h5 hσ).1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
      (h5 hσ).2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

/-- Positions bound a configuration. -/
theorem norm_le_of_configurationPosition {x : ConfigurationVector n k m} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ p, ‖configurationPosition p x‖ ≤ R) : ‖x‖ ≤ (1 + ‖horizontalProj n‖) * R := by
  have h1 : R ≤ (1 + ‖horizontalProj n‖) * R :=
    le_mul_of_one_le_left hR (le_add_of_nonneg_right (norm_nonneg _))
  have h2 : ‖horizontalProj n‖ * R ≤ (1 + ‖horizontalProj n‖) * R :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hR
  rw [Prod.norm_def, max_le_iff]
  constructor
  · exact (pi_norm_le_iff_of_nonneg (hR.trans h1)).2 fun v => (h (Sum.inl v)).trans h1
  · refine (pi_norm_le_iff_of_nonneg (hR.trans h1)).2 fun b => ?_
    have hb : horizontalProj n (configurationPosition (Sum.inr b) x) = x.2 b := by
      ext i
      rfl
    rw [← hb]
    exact ((horizontalProj n).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)).trans h2)

/-- The norm of a contracted vector. -/
theorem norm_add_smul_sub_le {t C : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {g v : EuclideanSpace ℝ (Fin (n + 1))} (hg : ‖g‖ ≤ C) (hv : ‖v‖ ≤ C) :
    ‖g + t • (v - g)‖ ≤ C := by
  have h : g + t • (v - g) = (1 - t) • g + t • v := by module
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg ht]
  calc (1 - t) * ‖g‖ + t * ‖v‖ ≤ (1 - t) * C + t * C := by gcongr
    _ = C := by ring

/-- A pair contracted towards a point of the boundary which moves along it. -/
theorem IsPairTame.contract {C C' t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hCC : C ≤ C')
    {a b f : EuclideanSpace ℝ (Fin (n + 1))} (hf : f 0 = 0) (ha : 0 ≤ a 0)
    {v v' : EuclideanSpace ℝ (Fin (n + 1))}
    {g : EuclideanSpace ℝ (Fin (n + 1))} (hg0 : g 0 = 0) (hg : ‖g‖ ≤ C')
    (h : IsPairTame C a b (v, v')) :
    IsPairTame C' (f + t • (a - f)) (f + t • (b - f))
      (g + t • (v - g), g + t • (v' - g)) := by
  obtain ⟨h1, σ, lam, hlam, hlamσ, h2, h3, h4, h5⟩ := h.mono hCC ha
  dsimp only at h1 h2 h3 h4 h5
  have hC' : 0 ≤ C' := (norm_nonneg _).trans h1
  have ha' : (f + t • (a - f)) 0 = t * a 0 := by simp [hf]
  have hd : f + t • (b - f) - (f + t • (a - f)) = t • (b - a) := by module
  have hv : (g + t • (v' - g)) - (g + t • (v - g)) = t • (v' - v) := by module
  have hv0 : (g + t • (v - g)) 0 = t * v 0 := by simp [hg0]
  refine ⟨norm_add_smul_sub_le ht.le ht1 hg h1, t * σ, lam, hlam, ?_, fun hσ => ?_,
    fun hσ => ?_, fun hσ => ?_, fun hσ => ?_⟩
  · calc lam * (t * σ) = t * (lam * σ) := by ring
      _ ≤ t * C' := mul_le_mul_of_nonneg_left hlamσ ht.le
      _ ≤ C' := mul_le_of_le_one_left hC' ht1
  · rw [ha'] at hσ ⊢
    rw [hv0, h2 (le_of_mul_le_mul_left hσ ht)]
    ring
  · rw [ha'] at hσ
    obtain ⟨h3a, h3b⟩ := h3 (lt_of_mul_lt_mul_left hσ ht.le)
    rw [ha', hv0, abs_mul, abs_of_pos ht]
    constructor
    · calc t * |v 0| ≤ t * (C' * a 0) := mul_le_mul_of_nonneg_left h3a ht.le
        _ = C' * (t * a 0) := by ring
    · calc lam * (t * σ) = t * (lam * σ) := by ring
        _ ≤ t * (C' * a 0) := mul_le_mul_of_nonneg_left h3b ht.le
        _ = C' * (t * a 0) := by ring
  · rw [hd, coordinateNorm_smul, abs_of_pos ht] at hσ
    simp only [hv, hd, h4 (le_of_mul_le_mul_left hσ ht)]
    module
  · rw [hd, coordinateNorm_smul, abs_of_pos ht] at hσ
    obtain ⟨h5a, h5b⟩ := h5 (lt_of_mul_lt_mul_left hσ ht.le)
    simp only [hv, hd, coordinateNorm_smul, abs_of_pos ht]
    constructor
    · calc t * coordinateNorm (v' - v) ≤ t * (C' * coordinateNorm (b - a)) :=
          mul_le_mul_of_nonneg_left h5a ht.le
        _ = C' * (t * coordinateNorm (b - a)) := by ring
    · calc lam * (t * σ) = t * (lam * σ) := by ring
        _ ≤ t * (C' * coordinateNorm (b - a)) := mul_le_mul_of_nonneg_left h5b ht.le
        _ = C' * (t * coordinateNorm (b - a)) := by ring

/-- A pair contracted towards a point, staying at height at least `δ`: only the separation
remains a scale. -/
theorem IsPairTame.contract_interior {C R C' δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hCR : C ≤ R) (hRC : R ≤ C') (hRδ : 2 * R / δ ≤ C')
    {a b f : EuclideanSpace ℝ (Fin (n + 1))} (ha : δ ≤ a 0) (hf : δ ≤ f 0)
    {v v' : EuclideanSpace ℝ (Fin (n + 1))}
    {g : EuclideanSpace ℝ (Fin (n + 1))} (hg : ‖g‖ ≤ R) (h : IsPairTame C a b (v, v')) :
    IsPairTame C' (f + t • (a - f)) (f + t • (b - f))
      (g + t • (v - g), g + t • (v' - g)) := by
  obtain ⟨h1, σ, lam, hlam, hlamσ, -, -, h4, h5⟩ := h
  dsimp only at h1 h4 h5
  have hC : 0 ≤ C := (norm_nonneg _).trans h1
  have hR : 0 ≤ R := hC.trans hCR
  have hC' : 0 ≤ C' := hR.trans hRC
  have hn := norm_add_smul_sub_le ht.le ht1 hg (h1.trans hCR)
  have hat : δ ≤ (f + t • (a - f)) 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left ha ht.le,
      mul_le_mul_of_nonneg_left hf (sub_nonneg.2 ht1)]
  have hRa : R ≤ C' * (f + t • (a - f)) 0 := by
    have h2 : 2 * R ≤ C' * δ := (div_le_iff₀ hδ).1 hRδ
    linarith [mul_le_mul_of_nonneg_left hat hC']
  have hv0 : |(g + t • (v - g)) 0| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans hn
  have hd : f + t • (b - f) - (f + t • (a - f)) = t • (b - a) := by module
  have hv : (g + t • (v' - g)) - (g + t • (v - g)) = t • (v' - v) := by module
  set D := coordinateNorm (b - a) with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  by_cases hA : D ≤ σ ∧ 2 * C / δ < lam
  · obtain ⟨hDσ, hlarge⟩ := hA
    have hσ : σ < δ := by
      by_contra hcon
      have h2 : 2 * C < lam * δ := (div_lt_iff₀ hδ).1 hlarge
      linarith [mul_le_mul_of_nonneg_left (not_lt.1 hcon) hlam]
    refine ⟨hn.trans hRC, σ, lam, hlam, (hlamσ.trans hCR).trans hRC,
      fun hσ' => absurd hσ' (not_le.2 (hσ.trans_le hat)),
      fun _ => ⟨hv0.trans hRa, (hlamσ.trans hCR).trans hRa⟩, fun _ => ?_, fun hσ' => ?_⟩
    · simp only [hv, hd, h4 hDσ]
      module
    · rw [hd, coordinateNorm_smul, abs_of_pos ht, ← hD] at hσ'
      exact absurd hσ' (not_lt.2 ((mul_le_of_le_one_left hD0 ht1).trans hDσ))
  · have hdiff : coordinateNorm (v' - v) ≤ C' * D := by
      by_cases hDσ : D ≤ σ
      · have hle : lam ≤ 2 * C / δ := not_lt.1 fun h' => hA ⟨hDσ, h'⟩
        rw [h4 hDσ, coordinateNorm_smul, abs_of_nonneg hlam, ← hD]
        refine mul_le_mul_of_nonneg_right (hle.trans (le_trans ?_ hRδ)) hD0
        gcongr
      · exact (h5 (not_le.1 hDσ)).1.trans
          (mul_le_mul_of_nonneg_right (hCR.trans hRC) hD0)
    refine ⟨hn.trans hRC, 0, 0, le_rfl, by simpa using hC',
      fun hσ' => absurd hσ' (not_le.2 (hδ.trans_le hat)),
      fun _ => ⟨hv0.trans hRa, by simpa using (hR.trans hRa)⟩, fun hσ' => ?_, fun _ => ?_⟩
    · rw [hd, coordinateNorm_smul, abs_of_pos ht, ← hD] at hσ'
      have hD' : D = 0 := le_antisymm (nonpos_of_mul_nonpos_right hσ' ht) hD0
      have hzero : v' - v = 0 := by
        by_contra hne
        have := coordinateNorm_pos hne
        rw [hD', mul_zero] at hdiff
        linarith
      simp only [hv, hzero, smul_zero, zero_smul]
    · simp only [hv, hd, coordinateNorm_smul, abs_of_pos ht, ← hD, zero_mul]
      refine ⟨?_, mul_nonneg hC' (mul_nonneg ht.le hD0)⟩
      calc t * coordinateNorm (v' - v) ≤ t * (C' * D) := mul_le_mul_of_nonneg_left hdiff ht.le
        _ = C' * (t * D) := by ring

/-- A bound on a configuration bounds its positions. -/
theorem norm_configurationPosition_le {x : ConfigurationVector n k m} {C : ℝ} (h : ‖x‖ ≤ C)
    (p : Fin k ⊕ Fin m) : ‖configurationPosition p x‖ ≤ (1 + ‖horizontalLift n‖) * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans h
  rcases p with v | b
  · exact (((norm_le_pi_norm x.1 v).trans (norm_fst_le x)).trans h).trans
      (le_mul_of_one_le_left hC (le_add_of_nonneg_right (norm_nonneg _)))
  · exact ((horizontalLift n).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      (((norm_le_pi_norm x.2 b).trans (norm_snd_le x)).trans h) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hC))

variable {cl : Fin k ⊕ Fin m → α}

/-- Contracting a union of classes keeps the velocities tame, given this for each of its pairs. -/
theorem IsClusterTame.contract {C C' R t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {w w' x x' : ConfigurationVector n k m} {f g : EuclideanSpace ℝ (Fin (n + 1))}
    {S : Set (Fin k ⊕ Fin m)} (hcl : ∀ p q, cl p = cl q → (p ∈ S ↔ q ∈ S))
    (hin : ∀ p ∈ S, configurationPosition p w' = f + t • (configurationPosition p w - f) ∧
      configurationPosition p x' = g + t • (configurationPosition p x - g))
    (hout : ∀ p ∉ S, configurationPosition p w' = configurationPosition p w ∧
      configurationPosition p x' = configurationPosition p x)
    (hCC : C ≤ C') (hR : (1 + ‖horizontalProj n‖) * R ≤ C')
    (hCR : (1 + ‖horizontalLift n‖) * C ≤ R) (hg : ‖g‖ ≤ R)
    (hh : ∀ p ∉ S, 0 ≤ configurationPosition p w 0) (hx : IsClusterTame cl C w x)
    (hpair : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      IsPairTame C (configurationPosition p w) (configurationPosition q w)
        (configurationPosition p x, configurationPosition q x) →
      IsPairTame C' (f + t • (configurationPosition p w - f))
        (f + t • (configurationPosition q w - f))
        (g + t • (configurationPosition p x - g), g + t • (configurationPosition q x - g))) :
    IsClusterTame cl C' w' x' := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hg
  have hpos : ∀ p, ‖configurationPosition p x'‖ ≤ R := fun p => by
    have h1 := (norm_configurationPosition_le hx.1 p).trans hCR
    by_cases hp : p ∈ S
    · rw [(hin p hp).2]
      exact norm_add_smul_sub_le ht ht1 hg h1
    · rw [(hout p hp).2]
      exact h1
  refine ⟨(norm_le_of_configurationPosition hR0 hpos).trans hR, fun p q hpq hne => ?_⟩
  by_cases hp : p ∈ S
  · have hq := (hcl p q hpq).1 hp
    rw [(hin p hp).1, (hin p hp).2, (hin q hq).1, (hin q hq).2]
    exact hpair p hp q hq hne (hx.2 p q hpq hne)
  · have hq : q ∉ S := fun h => hp ((hcl p q hpq).2 h)
    rw [(hout p hp).1, (hout p hp).2, (hout q hq).1, (hout q hq).2]
    exact (hx.2 p q hpq hne).mono hCC (hh p hp)

section Boundary

variable {k' kOut m' mOut : ℕ} (σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k)
  (π : Fin m' ⊕ Fin mOut ≃ Fin m)

/-- The points of a cluster at the boundary. -/
def boundaryClusterSet : Set (Fin k ⊕ Fin m) :=
  range (Sum.map (σ ∘ Sum.inl) (π ∘ Sum.inl))

theorem configurationPosition_boundaryModelMap_of_mem {p : Fin k ⊕ Fin m}
    (hp : p ∈ boundaryClusterSet σ π) (t : ℝ) (z : BoundaryModel n k' kOut m' mOut) :
    configurationPosition p (boundaryModelMap σ π t z) = horizontalLift n (z.1.2 0) +
      t • (configurationPosition p (boundaryModelMap σ π 1 z) - horizontalLift n (z.1.2 0)) := by
  obtain ⟨i | i, rfl⟩ := hp
  · simp [configurationPosition_inl, boundaryModelMap_fst_inl]
  · simp [configurationPosition_inr, boundaryModelMap_snd_inl, map_add, map_smul]

theorem configurationPosition_boundaryModelMap_of_notMem {p : Fin k ⊕ Fin m}
    (hp : p ∉ boundaryClusterSet σ π) (t : ℝ) (z : BoundaryModel n k' kOut m' mOut) :
    configurationPosition p (boundaryModelMap σ π t z) =
      configurationPosition p (boundaryModelMap σ π 1 z) := by
  rcases p with v | b
  · obtain ⟨i | i, rfl⟩ := σ.surjective v
    · exact absurd ⟨Sum.inl i, rfl⟩ hp
    · simp [configurationPosition_inl, boundaryModelMap_fst_inr]
  · obtain ⟨i | i, rfl⟩ := π.surjective b
    · exact absurd ⟨Sum.inr i, rfl⟩ hp
    · simp [configurationPosition_inr, boundaryModelMap_snd_inr]

/-- The point of collapse is the foot of the first point of the cluster. -/
theorem horizontalProj_boundaryModelMap (z : BoundaryModel n k' kOut m' mOut) :
    horizontalProj n ((boundaryModelMap σ π 1 z).1 (σ (Sum.inl 0))) = z.1.2 0 := by
  rw [boundaryModelMap_fst_inl, map_add]
  ext i
  simp [boundaryModelBulk, horizontalPart, Fin.succ_ne_zero]

/-- **Contracting a cluster at the boundary keeps velocities tame**, uniformly in the scale. -/
theorem exists_boundaryModelMap_tame
    (hcl : ∀ p q, cl p = cl q → (p ∈ boundaryClusterSet σ π ↔ q ∈ boundaryClusterSet σ π))
    (C : ℝ) : ∃ C', ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z ξ : BoundaryModel n k' kOut m' mOut,
      (∀ p, 0 ≤ configurationPosition p (boundaryModelMap σ π 1 z) 0) →
      IsClusterTame cl C (boundaryModelMap σ π 1 z) (boundaryModelMap σ π 1 ξ) →
      IsClusterTame cl C' (boundaryModelMap σ π t z) (boundaryModelMap σ π t ξ) := by
  set R := (1 + ‖horizontalLift n‖) * |C| * (1 + ‖horizontalLift n‖ * ‖horizontalProj n‖)
  refine ⟨max |C| ((1 + ‖horizontalProj n‖) * R), fun t ht ht1 z ξ hh hx => ?_⟩
  have hC : C ≤ |C| := le_abs_self C
  have hC1 : ‖(boundaryModelMap σ π 1 ξ).1 (σ (Sum.inl 0))‖ ≤ |C| :=
    (((norm_le_pi_norm _ _).trans (norm_fst_le _)).trans hx.1).trans hC
  have hg : ‖horizontalLift n (ξ.1.2 0)‖ ≤ R := by
    refine ((horizontalLift n).le_opNorm _).trans ?_
    rw [← horizontalProj_boundaryModelMap σ π ξ]
    refine (mul_le_mul_of_nonneg_left (((horizontalProj n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hC1 (norm_nonneg _))) (norm_nonneg _)).trans ?_
    calc ‖horizontalLift n‖ * (‖horizontalProj n‖ * |C|)
        = |C| * (‖horizontalLift n‖ * ‖horizontalProj n‖) := by ring
      _ ≤ R := mul_le_mul (le_mul_of_one_le_left (abs_nonneg C)
          (le_add_of_nonneg_right (norm_nonneg _))) (le_add_of_nonneg_left zero_le_one)
          (by positivity) (by positivity)
  have hCR : (1 + ‖horizontalLift n‖) * C ≤ R :=
    (mul_le_mul_of_nonneg_left hC (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  have hRC' : R ≤ max |C| ((1 + ‖horizontalProj n‖) * R) :=
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (norm_nonneg _))).trans
      (le_max_right _ _)
  refine hx.contract ht.le ht1 hcl
    (fun p hp => ⟨configurationPosition_boundaryModelMap_of_mem σ π hp t z,
      configurationPosition_boundaryModelMap_of_mem σ π hp t ξ⟩)
    (fun p hp => ⟨configurationPosition_boundaryModelMap_of_notMem σ π hp t z,
      configurationPosition_boundaryModelMap_of_notMem σ π hp t ξ⟩)
    (hC.trans (le_max_left _ _)) (le_max_right _ _) hCR hg (fun p _ => hh p)
    fun p _ q _ _ h => h.contract ht ht1 (hC.trans (le_max_left _ _))
      (horizontalLift_apply_zero _) (hh p) (horizontalLift_apply_zero _) (hg.trans hRC')

end Boundary

section Interior

variable {j kOut : ℕ} (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k)

/-- The points of a cluster in the interior. -/
def interiorClusterSet : Set (Fin k ⊕ Fin m) :=
  range (Sum.inl ∘ σ ∘ Sum.inl)

theorem configurationPosition_interiorModelMap_of_mem {p : Fin k ⊕ Fin m}
    (hp : p ∈ interiorClusterSet (m := m) σ) (t : ℝ) (z : InteriorModel n j kOut m) :
    configurationPosition p (interiorModelMap σ t z) = z.1.1 0 +
      t • (configurationPosition p (interiorModelMap σ 1 z) - z.1.1 0) := by
  obtain ⟨i, rfl⟩ := hp
  simp [configurationPosition_inl, interiorModelMap_fst_inl]

theorem configurationPosition_interiorModelMap_of_notMem {p : Fin k ⊕ Fin m}
    (hp : p ∉ interiorClusterSet (m := m) σ) (t : ℝ) (z : InteriorModel n j kOut m) :
    configurationPosition p (interiorModelMap σ t z) =
      configurationPosition p (interiorModelMap σ 1 z) := by
  rcases p with v | b
  · obtain ⟨i | i, rfl⟩ := σ.surjective v
    · exact absurd ⟨i, rfl⟩ hp
    · simp [configurationPosition_inl, interiorModelMap_fst_inr]
  · simp [configurationPosition_inr, interiorModelMap_snd]

/-- The point of collapse is the first point of the cluster. -/
theorem interiorModelMap_fst_first (t : ℝ) (z : InteriorModel n j kOut m) :
    (interiorModelMap σ t z).1 (σ (Sum.inl 0)) = z.1.1 0 := by
  simp [interiorModelMap_fst_inl, interiorModelBulk]

/-- **Contracting a cluster in the interior keeps velocities tame**, uniformly in the scale, at
configurations with the cluster at height at least `δ`. -/
theorem exists_interiorModelMap_tame
    (hcl : ∀ p q, cl p = cl q →
      (p ∈ interiorClusterSet (m := m) σ ↔ q ∈ interiorClusterSet (m := m) σ))
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C', ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z ξ : InteriorModel n j kOut m,
      (∀ p, 0 ≤ configurationPosition p (interiorModelMap σ 1 z) 0) →
      (∀ i, δ ≤ (interiorModelMap σ 1 z).1 (σ (Sum.inl i)) 0) →
      IsClusterTame cl C (interiorModelMap σ 1 z) (interiorModelMap σ 1 ξ) →
      IsClusterTame cl C' (interiorModelMap σ t z) (interiorModelMap σ t ξ) := by
  set R := (1 + ‖horizontalLift n‖) * |C|
  refine ⟨max (max |C| ((1 + ‖horizontalProj n‖) * R)) (2 * R / δ),
    fun t ht ht1 z ξ hh hhδ hx => ?_⟩
  have hC : C ≤ |C| := le_abs_self C
  have hCR : (1 + ‖horizontalLift n‖) * C ≤ R := mul_le_mul_of_nonneg_left hC (by positivity)
  have hCR' : C ≤ R :=
    hC.trans (le_mul_of_one_le_left (abs_nonneg C) (le_add_of_nonneg_right (norm_nonneg _)))
  have hg : ‖ξ.1.1 0‖ ≤ R := by
    rw [← interiorModelMap_fst_first σ 1 ξ]
    exact (((norm_le_pi_norm _ _).trans (norm_fst_le _)).trans hx.1).trans hCR'
  have hRC' : R ≤ max (max |C| ((1 + ‖horizontalProj n‖) * R)) (2 * R / δ) :=
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (norm_nonneg _))).trans
      (le_max_of_le_left (le_max_right _ _))
  refine hx.contract ht.le ht1 hcl
    (fun p hp => ⟨configurationPosition_interiorModelMap_of_mem σ hp t z,
      configurationPosition_interiorModelMap_of_mem σ hp t ξ⟩)
    (fun p hp => ⟨configurationPosition_interiorModelMap_of_notMem σ hp t z,
      configurationPosition_interiorModelMap_of_notMem σ hp t ξ⟩)
    (hC.trans (le_max_of_le_left (le_max_left _ _))) (le_max_of_le_left (le_max_right _ _))
    hCR hg (fun p _ => hh p) fun p hp q _ _ h => ?_
  obtain ⟨i, rfl⟩ := hp
  refine h.contract_interior hδ ht ht1 hCR' hRC' (le_max_right _ _) (hhδ i) ?_ hg
  rw [← interiorModelMap_fst_first σ 1 z]
  exact hhδ 0

end Interior

variable (cl)

/-- **Domination in linear coordinates.** For coordinates `M` of configurations there are a
constant and a function, integrable on bounded sets, which bounds the value on the coordinate
frame of every pull-back of a form of top degree that is bounded on the tame velocities. -/
theorem exists_linearCoordinates_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    (M : X →L[ℝ] ConfigurationVector n k m) (e : Basis (Fin (k * (n + 1) + m * n)) ℝ X)
    (he : ∀ i, M (e i) = configurationBasis n k m i) :
    ∃ (C : ℝ) (g : X → ℝ), (∀ S : Set X, Bornology.IsBounded S → IntegrableOn g S μ) ∧
      ∀ z, IsSeparated cl (M z) → ∀ (T : X →ₗ[ℝ] ConfigurationVector n k m)
        (Ω : ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℝ) (R : ℝ),
        (∀ ξ : Fin (k * (n + 1) + m * n) → X,
          (∀ i, IsClusterTame cl C (M z) (M (ξ i))) → |Ω (T ∘ ξ)| ≤ R) →
        |Ω (T ∘ e)| ≤ R * g z := by
  have := e.finiteDimensional_of_finite
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  obtain ⟨C, g, hg, hbound⟩ := exists_configurationBound (n := n) cl
  let E : X ≃ₗ[ℝ] ConfigurationVector n k m := e.equiv (configurationBasis n k m) (Equiv.refl _)
  have hE : (E : X →ₗ[ℝ] ConfigurationVector n k m) = M.toLinearMap :=
    e.ext fun i => by simp [E, Basis.equiv_apply, he]
  let E' : X ≃L[ℝ] ConfigurationVector n k m := E.toContinuousLinearEquiv
  have hE' : ∀ x, E' x = M x := fun x => LinearMap.congr_fun hE x
  have hmap : (Measure.map E' μ).IsAddHaarMeasure := E'.isAddHaarMeasure_map μ
  refine ⟨C, fun z => g (M z), fun S hS => ?_, fun z hz T Ω R hΩ => ?_⟩
  · let em := E'.toHomeomorph.toMeasurableEquiv
    obtain ⟨c, hc⟩ : ∃ c : NNReal, Measure.map em μ =
        c • (volume : Measure (ConfigurationVector n k m)) :=
      ⟨_, Measure.isAddLeftInvariant_eq_smul (Measure.map E' μ) _⟩
    have hbd : Bornology.IsBounded (em '' S) :=
      (E' : X →L[ℝ] ConfigurationVector n k m).lipschitz.isBounded_image hS
    have h1 : IntegrableOn g (em '' S) (Measure.map em μ) := by
      rw [hc, IntegrableOn, Measure.restrict_smul]
      exact (hg _ hbd).smul_measure ENNReal.coe_ne_top
    have h2 := (integrableOn_map_equiv em).1 h1
    rw [em.injective.preimage_image] at h2
    exact h2.congr_fun_ae (ae_of_all _ fun x => congrArg g (hE' x))
  · have h := hbound (M z) hz (Ω.compLinearMap (T.comp E.symm.toLinearMap)) R fun x hx => by
      rw [AlternatingMap.compLinearMap_apply]
      refine hΩ (fun i => E.symm (x i)) fun i => ?_
      rw [show M (E.symm (x i)) = x i from
        (LinearMap.congr_fun hE (E.symm (x i))).symm.trans (E.apply_symm_apply _)]
      exact hx i
    rw [AlternatingMap.compLinearMap_apply] at h
    refine le_trans (le_of_eq (congrArg abs (congrArg Ω (funext fun i => ?_)))) h
    simp [E, Basis.equiv_symm, Basis.equiv_apply]

end BVBFV
