/-
Coordinates of the strata of the largest linear functions on a sphere.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Cone
import Canon.Lemmas.DefectTQFT.SmoothSphere.TopCoordinates
import Canon.Lemmas.OrientedStratified.LineProduct

/-!
# Coordinates on a sphere

The strata of the largest ones among linear functions on the unit sphere have quotients of linear
functions as coordinates. Their sign is that of the linear functions as coordinates of Euclidean
space, where the strata are cones.

## Main definition

* `OrientedStratified.quotients`: the quotients of linear coordinates by the last one.

## Main results

* `OrientedStratified.IsAdapted.hasTopCoordinates`: adapted charts give coordinates of the strata.
* `OrientedStratified.hasTopCoordinates_quotients`: quotients as coordinates.
-/

open Set Filter Topology SignedModel MaximalAtlas
open scoped Manifold InnerProductSpace

noncomputable section

universe v

namespace SignedModel

variable {j : ℕ}

/-- The quotients of the first coordinates by the last one, followed by a function that increases
along the rays, keep the orientation. -/
theorem hasLocalDegree_quotients {φ : (Fin j → ℝ) → ℝ} (hφ : Continuous φ) {z : Fin (j + 1) → ℝ}
    (hz : 0 < z (Fin.last j)) :
    HasLocalDegree 1 (fun w => snocEquiv j ((w (Fin.last j))⁻¹ • Fin.init w,
      Real.log (w (Fin.last j)) + φ ((w (Fin.last j))⁻¹ • Fin.init w))) z := by
  have hb : ∀ w ∈ Metric.ball z (z (Fin.last j)), 0 < w (Fin.last j) := fun w hw => by
    have h := (dist_le_pi_dist w z (Fin.last j)).trans_lt hw
    rw [Real.dist_eq] at h
    linarith [neg_abs_le (w (Fin.last j) - z (Fin.last j))]
  let m : ℝ → (Fin (j + 1) → ℝ) → ℝ := fun t w => (1 - t) + t * w (Fin.last j)
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Metric.ball z (z (Fin.last j)), 0 < m t w := by
    rintro t ⟨h0, h1⟩ w hw
    have := hb w hw
    rcases h1.lt_or_eq with h | rfl
    · have := mul_nonneg h0 this.le
      simp only [m]
      linarith
    · simpa [m] using this
  have key := HasLocalDegree.of_family (σ := 1) (x := z) (s := 0) (t := 1) (I := Icc 0 1)
    (K := fun t w => snocEquiv j ((m t w)⁻¹ • Fin.init w,
      (1 - t) * w (Fin.last j) + t * (Real.log (w (Fin.last j)) + φ ((m t w)⁻¹ • Fin.init w))))
    (convex_Icc 0 1) hz ?_ ?_ (by simp) (by simp) ?_
  · simpa [m] using key
  · have hu : ContinuousOn (fun q : ℝ × (Fin (j + 1) → ℝ) => (m q.1 q.2)⁻¹ • Fin.init q.2)
        (Icc 0 1 ×ˢ Metric.ball z (z (Fin.last j))) :=
      (ContinuousOn.inv₀ (by fun_prop) fun q hq => (hm _ hq.1 _ hq.2).ne').smul (by fun_prop)
    have hl : ContinuousOn (fun q : ℝ × (Fin (j + 1) → ℝ) => Real.log (q.2 (Fin.last j)))
        (Icc 0 1 ×ˢ Metric.ball z (z (Fin.last j))) :=
      ContinuousOn.log (by fun_prop) fun q hq => (hb _ hq.2).ne'
    exact (snocEquiv j).continuous.comp_continuousOn (hu.prodMk
      ((by fun_prop : ContinuousOn _ _).add
        (continuousOn_fst.mul (hl.add (hφ.comp_continuousOn hu)))))
  · intro t ht w hw w' hw' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((snocEquiv j).injective h)
    simp only at h1 h2
    rw [h1] at h2
    have hlast : w (Fin.last j) = w' (Fin.last j) := by
      have hlt : ∀ {a b : ℝ}, 0 < a → a < b → (1 - t) * a + t * Real.log a <
          (1 - t) * b + t * Real.log b := fun ha hab => by
        have := Real.log_lt_log ha hab
        rcases ht.1.eq_or_lt with rfl | h0
        · simpa using hab
        · nlinarith [ht.2, mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 hab).le]
      rcases lt_trichotomy (w (Fin.last j)) (w' (Fin.last j)) with h | h | h
      · linarith [hlt (hb w hw) h]
      · exact h
      · linarith [hlt (hb w' hw') h]
    have hmm : m t w = m t w' := by simp only [m, hlast]
    rw [hmm] at h1
    rw [← Fin.snoc_init_self w, ← Fin.snoc_init_self w', hlast,
      smul_right_injective _ (inv_ne_zero (hm t ht w' hw').ne') h1]
  · convert hasLocalDegree_id z using 1
    funext w
    simp [snocEquiv_apply, m]

end SignedModel

namespace OrientedStratified

section Adapted

variable {n j : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  {V : Type v} [Fintype V] [LinearOrder V] {l : M → V → ℝ} {s : ℤˣ}
  {a : MaximalAtlas (smoothGroupoid (fullSpace n)) M}

/-- An adapted chart without its first coordinates gives coordinates of the stratum. -/
theorem IsAdapted.hasTopCoordinates {c : OpenPartialHomeomorph M (SignedModel (fullSpace n))}
    (hca : IsAdapted s l j c) (h : ∀ x, IsTransverseAt a l x) (hc : c ∈ a.charts) {x : M}
    (hx : x ∈ c.source) (hxT : x ∈ (Stratification.ofLargest s a l h).stratum j) :
    (Stratification.ofLargest s a l h).HasTopCoordinates j (c x).1
      (fun y => resize n j (c y).2) x := by
  have hm : MaximalAtlas.sliceChart hca.1
      (hca.isSliceChart fun x => (h x).card_largest_le) ⟨x, hxT⟩ ∈
        (MaximalAtlas.slice (isSlice s h j)).charts :=
    subset_generate _ _ ⟨c, ⟨hc, hca⟩, fun _ hy => hy, fun _ _ => rfl⟩
  refine ⟨hxT, _, hm, hx, id, ?_, .of_forall fun y => rfl⟩
  change HasLocalDegree ((c x).1 * (c x).1) id _
  rw [Int.units_mul_self]
  exact hasLocalDegree_id _

end Adapted

variable {n j : ℕ} {T : Euc (n + 1) →L[ℝ] Euc (n + 1)}

/-- The `j` coordinates of `T y` before the last one, divided by the last one. -/
def quotients (j : ℕ) (T : Euc (n + 1) →L[ℝ] Euc (n + 1)) (y : Euc (n + 1)) : Fin j → ℝ :=
  fun i => T y ⟨i + n - j, by omega⟩ / T y (Fin.last n)

theorem continuousAt_quotients {y : Euc (n + 1)} (h : T y (Fin.last n) ≠ 0) :
    ContinuousAt (quotients j T) y :=
  continuousAt_pi.2 fun _ => ContinuousAt.div (by fun_prop) (by fun_prop) h

theorem quotients_smul {c : ℝ} (hc : c ≠ 0) (y : Euc (n + 1)) :
    quotients j T (c • y) = quotients j T y := by
  ext i
  simp only [quotients, map_smul, PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

/-- Where the first coordinates vanish, the quotients determine the direction. -/
theorem eq_of_quotients_eq (hT : Function.Injective T) {y y' : UnitSphere n}
    (h : ∀ i : Fin (n + 1), i + j < n → T y i = 0) (h' : ∀ i : Fin (n + 1), i + j < n → T y' i = 0)
    (h0 : 0 < T y (Fin.last n)) (h0' : 0 < T y' (Fin.last n))
    (hq : quotients j T y = quotients j T y') : y = y' := by
  set c := T y' (Fin.last n) / T y (Fin.last n) with hc
  have h1 : (y' : Euc (n + 1)) = c • (y : Euc (n + 1)) := hT (by
    rw [map_smul]
    ext i
    rw [PiLp.smul_apply, smul_eq_mul]
    by_cases hi : i + j < n
    · rw [h i hi, h' i hi, mul_zero]
    rcases i.le_last.eq_or_lt with rfl | hin
    · rw [hc, div_mul_cancel₀ _ h0.ne']
    · have hi' : (⟨i + j - n + n - j, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp; omega)
      have := congrFun hq ⟨i + j - n, by have := Fin.lt_def.1 hin; simp at this; omega⟩
      simp only [quotients, hi'] at this
      rw [hc, div_mul_eq_mul_div, mul_div_assoc, this, mul_div_cancel₀ _ h0'.ne'])
  have h2 : c = 1 := by
    have := congrArg norm h1
    rw [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (div_pos h0' h0).le] at this
    exact this.symm
  exact Subtype.ext (by rw [h1, h2, one_smul])

/-- The quotients are coordinates of a stratum on which the first coordinates vanish. -/
theorem exists_hasTopCoordinates_quotients {S : Stratification fullSpace n (UnitSphere n)}
    (hT : Function.Injective T) {d : UnitSphere n} (hd : d ∈ S.stratum j)
    (h : ∀ᶠ y in 𝓝 d, y ∈ S.stratum j → ∀ i : Fin (n + 1), i + j < n → T y i = 0)
    (h0 : 0 < T d (Fin.last n)) : ∃ σ, S.HasTopCoordinates j σ (fun y => quotients j T y) d := by
  have hc : Continuous fun y : UnitSphere n => T y (Fin.last n) := by fun_prop
  obtain ⟨U, hU, hUo, hdU⟩ :=
    eventually_nhds_iff.1 (h.and (hc.continuousAt.eventually (lt_mem_nhds h0)))
  refine (exists_hasSign (a := S.strataAtlas j)
    (q := fun y => quotients j T (y : UnitSphere n)) (x := ⟨d, hd⟩)
    (hUo.preimage continuous_subtype_val) (fun y hy => ?_) (fun y hy y' hy' hq => ?_) hdU).imp
      fun τ hτ => ⟨hd, hτ⟩
  · exact (ContinuousAt.comp (g := quotients j T)
      (f := fun y : S.stratum j => ((y : UnitSphere n) : Euc (n + 1)))
      (continuousAt_quotients (hU y hy).2.ne') (by fun_prop)).continuousWithinAt
  · exact Subtype.ext (eq_of_quotients_eq hT ((hU y hy).1 y.2) ((hU y' hy').1 y'.2) (hU y hy).2
      (hU y' hy').2 hq)

/-- Where the first coordinates vanish, the quotients and the logarithm of the norm are an
orientation-preserving function of the other coordinates. -/
theorem exists_hasLocalDegree_quotients (hT : T.det ≠ 0) (hj : j ≤ n) {d : Euc (n + 1)}
    (h0 : 0 < T d (Fin.last n)) : ∃ g : (Fin (j + 1) → ℝ) → Fin (j + 1) → ℝ,
      HasLocalDegree 1 g (resize (n + 1) (j + 1) (T d).ofLp) ∧
      ∀ y : Euc (n + 1), (∀ i : Fin (n + 1), i + j < n → T y i = 0) → 0 < T y (Fin.last n) →
        snocEquiv j (quotients j T y, Real.log ‖y‖) = g (resize (n + 1) (j + 1) (T y).ofLp) := by
  let B := (T.toContinuousLinearEquivOfDetNeZero hT).symm
  let ψ : (Fin (j + 1) → ℝ) →L[ℝ] Euc (n + 1) := (B : Euc (n + 1) →L[ℝ] Euc (n + 1)) ∘L
    ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm : (Fin (n + 1) → ℝ) →L[ℝ] Euc (n + 1)) ∘L
      resize (j + 1) (n + 1)
  have hψ0 (u : Fin j → ℝ) : ψ (snocEquiv j (u, 1)) ≠ 0 := fun h => by
    have h1 : resize (j + 1) (n + 1) (snocEquiv j (u, 1)) = 0 := by
      simpa [ψ] using h
    have h2 := congrFun ((resize_resize (Nat.succ_le_succ hj) _).symm.trans
      (congrArg (resize (n + 1) (j + 1)) h1)) (Fin.last j)
    simp [snocEquiv_apply] at h2
  have hlast (y : Euc (n + 1)) :
      resize (n + 1) (j + 1) (T y).ofLp (Fin.last j) = T y (Fin.last n) :=
    (resize_apply_of_le _ (by simp)).trans (congrArg (T y) (Fin.ext (by simp; omega)))
  refine ⟨_, hasLocalDegree_quotients (φ := fun u => Real.log ‖ψ (snocEquiv j (u, 1))‖)
    (Continuous.log (by fun_prop) fun u => norm_ne_zero_iff.2 (hψ0 u)) (by rwa [hlast]),
      fun y hy hy0 => ?_⟩
  have hq : ((T y (Fin.last n))⁻¹ • Fin.init (resize (n + 1) (j + 1) (T y).ofLp) : Fin j → ℝ) =
      quotients j T y := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul, quotients, div_eq_inv_mul]
    exact congrArg _ ((resize_apply_of_le _ (by rw [Fin.val_castSucc]; omega)).trans
      (congrArg (T y) (Fin.ext (by simp; omega))))
  have hs : snocEquiv j (quotients j T y, 1) =
      (T y (Fin.last n))⁻¹ • resize (n + 1) (j + 1) (T y).ofLp := by
    rw [← hq, snocEquiv_apply]
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last, Pi.smul_apply, hlast, smul_eq_mul, inv_mul_cancel₀ hy0.ne']
    · rw [Fin.snoc_castSucc]
      rfl
  have hψ : ψ (resize (n + 1) (j + 1) (T y).ofLp) = y := by
    change B (WithLp.toLp 2 (resize (j + 1) (n + 1) (resize (n + 1) (j + 1) (T y).ofLp))) = y
    rw [resize_resize_of_forall fun i hi => hy i (by omega)]
    exact (T.toContinuousLinearEquivOfDetNeZero hT).symm_apply_apply y
  have hy' : y ≠ 0 := fun h => by simp [h] at hy0
  simp only [hlast, hq, hs, map_smul, hψ, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy0.le)]
  rw [Real.log_mul (inv_ne_zero hy0.ne') (norm_ne_zero_iff.2 hy'), Real.log_inv,
    add_neg_cancel_left]

variable {V : Type v} [Fintype V] [LinearOrder V] {p : V → Euc (n + 1)} {s σ : ℤˣ}
  (hS : ∀ x, IsTransverseAt (roundSphere n) (fun x v => ⟪p v, (x : Euc (n + 1))⟫_ℝ) x)
  (hE : ∀ y, IsTransverseAt (ofOrientation (Manifold.Orientation.euclidean (n + 1)))
    (fun y v => ⟪p v, y⟫_ℝ) y)

include hE in
/-- **Quotients of linear functions as coordinates.** Let the first coordinates of `T y` be, up to
the sign `s`, the differences of the linear functions that are largest at `d`, and the last one be
positive there. Then the quotients of the others by the last one are coordinates of the stratum
of `d`, of the sign that the determinant of `T` has. -/
theorem hasTopCoordinates_quotients (hT : 0 < sign σ * T.det) (hj : j ≤ n) {e : ℕ → V}
    (he : StrictMonoOn e (Iic (n - j))) {d : UnitSphere n}
    (hd : ∀ v, v ∈ largest (fun v => ⟪p v, (d : Euc (n + 1))⟫_ℝ) ↔ ∃ i ≤ n - j, e i = v)
    (hTe : ∀ y (i : Fin (n + 1)), i + j < n →
      T y i = sign s * (⟪p (e (i + 1)), y⟫_ℝ - ⟪p (e 0), y⟫_ℝ))
    (h0 : 0 < T d (Fin.last n)) :
    (Stratification.ofLargest s _ _ hS).HasTopCoordinates j σ (fun y => quotients j T y) d := by
  have hT0 : T.det ≠ 0 := fun h => by simp [h] at hT
  have hd0 : (d : Euc (n + 1)) ≠ 0 := fun h => by simp [h] at h0
  have hlS x := (hS x).card_largest_le
  have hlE y := (hE y).card_largest_le
  have hnS := eventually_largest_subset (hS d).continuousAt
  have hnE := eventually_largest_subset (hE d).continuousAt
  have hj' : n + 1 - (j + 1) = n - j := Nat.add_sub_add_right ..
  have hz {y : Euc (n + 1)} (hy : ∀ i ≤ n - j, e i ∈ largest (fun v => ⟪p v, y⟫_ℝ))
      (i : Fin (n + 1)) (hi : i + j < n) : T y i = 0 := by
    rw [hTe y i hi, (mem_largest.1 (hy (i + 1) (by omega)) _).antisymm
      (mem_largest.1 (hy 0 (by omega)) _), sub_self, mul_zero]
  have hds : d ∈ (Stratification.ofLargest s _ _ hS).stratum j :=
    (mem_stratumOf_iff_of_isAdapted hlS hj he fun v hv => (hd v).1 hv).2 fun i hi =>
      (hd _).2 ⟨i, hi, rfl⟩
  obtain ⟨τ, hτ⟩ := exists_hasTopCoordinates_quotients
    (T.toContinuousLinearEquivOfDetNeZero hT0).injective hds (by
      filter_upwards [hnS] with y hy hyS
      exact hz ((mem_stratumOf_iff_of_isAdapted hlS hj he fun v hv => (hd v).1 (hy hv)).1 hyS)) h0
  have hC := hτ.cone (isSphereOriented_ofLargest hS) 1 0
    (q' := fun y => snocEquiv j (quotients j T y, Real.log ‖y‖)) fun d r => by
      rw [quotients_smul (Real.exp_ne_zero r)]
      simp [norm_smul]
  rw [Real.exp_zero, one_smul] at hC
  replace hC := (Stratification.hasTopCoordinates_iff_of_isIsoAt
    (isOrientedIsoAt_cone_ofLargest_of_ne hS hE 1 hd0).2
    (q' := fun y => snocEquiv j (quotients j T y, Real.log ‖y‖)) (.of_forall fun _ _ => rfl)).2 hC
  obtain ⟨c, hc, hcs, hcT⟩ := exists_chart_eq hT
  obtain ⟨U, hU, hUo, hdU⟩ := eventually_nhds_iff.1 hnE
  have hca : IsAdapted s (fun y v => ⟪p v, y⟫_ℝ) (j + 1) (c.restr U) := by
    refine ⟨Nat.succ_le_succ hj, e, fun _ => 1, by rwa [hj'], fun y hy => ?_⟩
    rw [c.restr_source' U hUo] at hy
    refine ⟨continuousAt_const, one_pos, fun v hv => ?_, fun i hi => ?_⟩
    · rw [hj']
      exact (hd v).1 (hU y hy.2 hv)
    · rw [one_mul, ← hTe y i (by omega)]
      exact congrArg (fun z : SignedModel (fullSpace (n + 1)) => (z.2 : Fin (n + 1) → ℝ) i) (hcT y)
  have hR := hca.hasTopCoordinates hE (restr_mem _ hc hUo) (x := d)
    (by rw [c.restr_source' U hUo, hcs]; exact ⟨trivial, hdU⟩) hC.1
  rw [show ⇑(c.restr U) = fun y => (σ, ⟨WithLp.ofLp (T y), trivial⟩) from funext hcT] at hR
  obtain ⟨g, hg, hgq⟩ := exists_hasLocalDegree_quotients hT0 hj h0
  obtain ⟨_, hR⟩ := hR.change hg
    (q' := fun y => snocEquiv j (quotients j T y, Real.log ‖y‖)) (by
      have hc : Continuous fun y => T y (Fin.last n) := by fun_prop
      filter_upwards [hnE, hc.continuousAt.eventually (lt_mem_nhds h0)] with y hy hy0 hyE
      have := (mem_stratumOf_iff_of_isAdapted hlE (Nat.succ_le_succ hj) (e := e) (by rwa [hj'])
        (by rw [hj']; exact fun v hv => (hd v).1 (hy hv))).1 hyE
      exact hgq y (hz (by rwa [hj'] at this)) hy0)
  obtain ⟨_, hC⟩ := hC
  rwa [← mul_one σ, (HasSign.unique smoothGroupoid_le_degreeGroupoid hR hC : σ * 1 = τ)]

end OrientedStratified

end
