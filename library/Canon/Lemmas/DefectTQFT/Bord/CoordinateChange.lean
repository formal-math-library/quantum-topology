/-
Maps that change one coordinate of a space with labelled, oriented pieces.
-/
import Canon.Lemmas.DefectTQFT.Bord.StratifiedEmbedding

/-!
# Changes of one coordinate

A map of a space with labelled, oriented pieces that changes one coordinate keeps the strata when
the new value is an increasing function of the old one, for fixed other coordinates, and one of
finitely many affine functions of all coordinates.

## Main results

* `DefectTQFT.Coordinates.keepsAt_of_update`: such a map keeps the strata.
* `DefectTQFT.Coordinates.isStratifiedEmbedding_of_update`: such a homeomorphism is an isomorphism.
-/

open Set Topology Filter Function

noncomputable section

universe u

namespace DefectTQFT

/-- A small multiple of a vector whose entries sum to zero can be added to a point of the
simplex. -/
theorem exists_add_smul_mem_stdSimplex {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∑ i, a i = 0) :
    ∃ t : ℝ, 0 < t ∧ ∃ w ∈ stdSimplex ℝ (Fin k), w + t • a ∈ stdSimplex ℝ (Fin k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hT : 0 < ∑ i, |a i| + 1 := by positivity
  refine ⟨(k : ℝ)⁻¹ / (∑ i, |a i| + 1), by positivity, fun _ => (k : ℝ)⁻¹,
    ⟨fun i => (inv_pos.2 hk').le, by simp [hk'.ne']⟩, fun i => ?_, by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, ha, hk'.ne']⟩
  have h1 := Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
  have ht : (k : ℝ)⁻¹ / (∑ i, |a i| + 1) * (∑ i, |a i| + 1) = (k : ℝ)⁻¹ :=
    div_mul_cancel₀ _ hT.ne'
  have ht0 : 0 < (k : ℝ)⁻¹ / (∑ i, |a i| + 1) := by positivity
  have h3 := neg_abs_le (a i)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

namespace Coordinates

open StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {X : Type*} [TopologicalSpace X]
  {D : Coordinates L c X}

/-- A map that changes one coordinate by finitely many affine functions is piecewise linear. -/
theorem _root_.PL.isAffineSelectionAt_of_update {X : Type*} [TopologicalSpace X]
    {ι f : X → ℕ → ℝ} {v : ℕ} {A : Finset ((ℕ → ℝ) →ᵃ[ℝ] ℝ)}
    (h : ∀ x, ∃ a ∈ A, f x = update (ι x) v (a (ι x))) (x : X) : PL.IsAffineSelectionAt ι f x := by
  classical
  refine ⟨univ, univ_mem, A.image fun a =>
    AffineMap.pi (update (fun u => (LinearMap.proj u : (ℕ → ℝ) →ₗ[ℝ] ℝ).toAffineMap) v a),
    fun y _ => ?_⟩
  obtain ⟨a, ha, hay⟩ := h y
  refine ⟨_, Finset.mem_image_of_mem _ ha, funext fun u => ?_⟩
  by_cases hu : u = v
  · subst hu
    simp [hay]
  · simp [hay, hu]

/-- A map that changes one coordinate monotonically keeps the strata. -/
theorem keepsAt_of_update {f : X → X} {v : ℕ} {g : X → ℝ}
    (hf : ∀ x, D.val (f x) = update (D.val x) v (g x)) (hc : Continuous f)
    {A : Finset ((ℕ → ℝ) →ᵃ[ℝ] ℝ)} (hA : ∀ x, ∃ a ∈ A, g x = a (D.val x))
    (hl : ∀ x, D.label (f x) = D.label x) (h0 : ∀ x, g x = 0 ↔ D.val x v = 0)
    (hmono : ∀ x y, (∀ u ≠ v, D.val x u = D.val y u) → D.val x v ≤ D.val y v → g x ≤ g y)
    (hv : D.weight (Pi.single v 1) = 0) (x : X) : D.KeepsAt D f x := by
  refine ⟨.of_forall fun y => hc.continuousAt, PL.isAffineSelectionAt_of_update (fun y => by
    obtain ⟨a, ha, hay⟩ := hA y
    exact ⟨a, ha, by rw [comp_apply, hf, hay]⟩) x, .of_forall hl, univ, univ_mem,
    fun k s t hs ht p hk hp hp0 hp0' => ?_⟩
  have hne (y : X) (u : ℕ) : D.val (f y) u ≠ 0 ↔ D.val y u ≠ 0 := by
    by_cases hu : u = v
    · subst hu
      simp [hf, h0]
    · simp [hf, hu]
  have hps (a) := (hp.vertex a).2.1
  obtain rfl : s = t := Finset.ext fun u => by
    rw [← hps ⟨0, hk⟩, ← (hp.vertex ⟨0, hk⟩).2.2.1, hne]
  let P : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b => D.val (p a) (s.orderEmbOfFin hs b)
  let Q : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b => D.val (f (p a)) (s.orderEmbOfFin hs b)
  have hP : P.det ≠ 0 := vol_ne_zero_iff.1 hp0
  have hQ : Q.det ≠ 0 := vol_ne_zero_iff.1 hp0'
  suffices h : 0 ≤ P.det * Q.det by
    have h1 : 0 < P.det * Q.det := h.lt_of_ne' (mul_ne_zero hP hQ)
    have h2 : ((D.orient s : ℤ) : ℝ) * ((D.orient s : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    refine lt_of_lt_of_eq h1 ?_
    rw [show D.vol s hs p = (D.orient s : ℤ) * P.det from rfl,
      show D.vol s ht (f ∘ p) = (D.orient s : ℤ) * Q.det from rfl]
    linear_combination -(P.det * Q.det) * h2
  by_cases hvs : v ∈ s
  · obtain ⟨b, rfl⟩ : v ∈ range (s.orderEmbOfFin hs) := by rwa [Finset.range_orderEmbOfFin]
    let a (i : Fin k) : ℝ := P.det * P.adjugate b i
    have ha : ∑ i, a i • D.val (p i) = Pi.single (s.orderEmbOfFin hs b) (P.det ^ 2) := by
      funext u
      rw [Finset.sum_apply]
      by_cases hu : u ∈ s
      · obtain ⟨l, rfl⟩ : u ∈ range (s.orderEmbOfFin hs) := by rwa [Finset.range_orderEmbOfFin]
        have h1 := congrFun (congrFun P.adjugate_mul b) l
        rw [Matrix.mul_apply] at h1
        have h2 : ∑ i, (a i • D.val (p i)) (s.orderEmbOfFin hs l) =
            P.det * ∑ i, P.adjugate b i * P i l := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
        rw [h2, h1, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply, smul_eq_mul, sq]
        simp [eq_comm]
      · rw [Pi.single_eq_of_ne fun h : u = _ => hu (h ▸ hvs)]
        exact Finset.sum_eq_zero fun i _ => by
          rw [Pi.smul_apply, not_not.1 fun h => hu ((hps i u).1 h), smul_zero]
    have haQ : ∑ i, a i * g (p i) = P.det * Q.det := by
      have h1 : Q = P.updateCol b fun i => g (p i) := by
        ext i l
        by_cases hl : l = b
        · subst hl
          simp [Q, hf]
        · simp [Q, P, hf, hl]
      rw [h1, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    have ha0 : ∑ i, a i = 0 := by
      have h1 := congrArg D.weight ha
      rw [map_sum] at h1
      simp only [map_smul, D.weight_val, smul_eq_mul, mul_one] at h1
      rw [h1, ← mul_one (P.det ^ 2), ← smul_eq_mul, Pi.single_smul, map_smul, hv, smul_zero]
    obtain ⟨t, ht0, w, hw, hw'⟩ := exists_add_smul_mem_stdSimplex hk ha0
    obtain ⟨y, -, hy, hfy, -⟩ := hp w hw
    obtain ⟨z, -, hz, hfz, -⟩ := hp _ hw'
    have key (x : Fin k → ℕ → ℝ) :
        ∑ i, (w + t • a) i • x i = ∑ i, w i • x i + t • ∑ i, a i • x i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
        mul_smul, Finset.smul_sum]
    have hg (x : X) : g x = D.val (f x) (s.orderEmbOfFin hs b) := by simp [hf]
    rw [key, ← hy, ha] at hz
    rw [key, ← hfy] at hfz
    have h1 := hmono y z (fun u hu => by simp [hz, hu]) (by
      rw [hz]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      nlinarith [sq_nonneg P.det])
    have h2 : g z = g y + t * (P.det * Q.det) := by
      rw [hg, hfz, ← haQ]
      simp [hg, Finset.sum_apply]
    exact nonneg_of_mul_nonneg_right (by linarith) ht0
  · have he : Q = P := by
      ext i l
      have h1 : s.orderEmbOfFin hs l ≠ v := fun h =>
        hvs (h ▸ Finset.orderEmbOfFin_mem s hs l)
      simp [P, Q, hf, h1]
    rw [he]
    exact mul_self_nonneg _

/-- A homeomorphism that changes one coordinate monotonically is an isomorphism. -/
theorem isStratifiedEmbedding_of_update (f : X ≃ₜ X) {v : ℕ} {g g' : X → ℝ}
    (hf : ∀ x, D.val (f x) = update (D.val x) v (g x))
    (hf' : ∀ x, D.val (f.symm x) = update (D.val x) v (g' x)) {A A' : Finset ((ℕ → ℝ) →ᵃ[ℝ] ℝ)}
    (hA : ∀ x, ∃ a ∈ A, g x = a (D.val x)) (hA' : ∀ x, ∃ a ∈ A', g' x = a (D.val x))
    (hl : ∀ x, D.label (f x) = D.label x) (h0 : ∀ x, g x = 0 ↔ D.val x v = 0)
    (hmono : ∀ x y, (∀ u ≠ v, D.val x u = D.val y u) → D.val x v ≤ D.val y v → g x ≤ g y)
    (hv : D.weight (Pi.single v 1) = 0) : D.IsStratifiedEmbedding D f where
  isEmbedding := f.isEmbedding
  keepsAt := keepsAt_of_update hf f.continuous hA hl h0 hmono hv
  isPL_symm := PL.isAffineSelectionAt_of_update fun x => by
    obtain ⟨a, ha, hax⟩ := hA' (f x)
    exact ⟨a, ha, by rw [comp_apply, ← hax, ← hf', f.symm_apply_apply]⟩

end Coordinates

end DefectTQFT
