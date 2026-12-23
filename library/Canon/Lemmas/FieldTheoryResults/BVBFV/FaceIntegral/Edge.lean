/-
Two points of a face joined by an edge.
-/
import Canon.Lemmas.FieldTheory.BVBFV.BulkPermutation
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.PairFace
import Canon.Lemmas.FieldTheoryResults.BVBFV.FaceIntegral.Points

/-!
# Two points joined by an edge

A form on pairs of points that is normalised on small spheres has integral one over the directions
from one point to the other, up to a sign.  So a product with it has, at the face where two points
come together, the other factor as its integral over the fibre.

## Main definitions

* `FieldTheoryResults.BVBFV.edgeProduct`: the product of a form on two points and one without the second.

## Main results

* `FieldTheoryResults.BVBFV.chartSign_mul_fibreIntegral_edgeProduct`: its integral over the fibre of the face.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Finset
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV BulkFaceExample Supplements QuantisationTheory.BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {η : P.PairForm n}

/-- The integral of a form over the unit sphere of relative positions. -/
abbrev fibreIntegral {j : ℕ}
    (F : RelativePositions n j → RelativePositions n j [⋀^Fin (j * (n + 1) + n)]→L[ℝ] ℝ) : ℝ :=
  Manifold.integral (𝓡 (j * (n + 1) + n)) (Manifold.sphereOrientation (j * (n + 1) + n))
    (Manifold.pullback (𝓡 (j * (n + 1) + n)) 𝓘(ℝ, RelativePositions n j)
      (Subtype.val : Metric.sphere (0 : RelativePositions n j) 1 → RelativePositions n j) F)

/-- The fibre integral sees the form on the sphere only and is linear. -/
theorem fibreIntegral_eq_mul {j : ℕ} {c : ℝ}
    {F F' : RelativePositions n j → RelativePositions n j [⋀^Fin (j * (n + 1) + n)]→L[ℝ] ℝ}
    (h : ∀ u : Metric.sphere (0 : RelativePositions n j) 1, F u = c • F' u) :
    fibreIntegral F = c * fibreIntegral F' := by
  refine (congrArg (Manifold.integral _ _) (a₂ := c • Manifold.pullback (𝓡 (j * (n + 1) + n))
    𝓘(ℝ, RelativePositions n j) (Subtype.val : Metric.sphere (0 : RelativePositions n j) 1 →
      RelativePositions n j) F') (funext fun u => ?_)).trans
        (Manifold.LocalCohomology.integral_smul_form _ _ _ finrank_euclideanSpace_fin.symm)
  exact congrArg (fun f => ContinuousAlternatingMap.compContinuousLinearMap f _) (h u)

section Edge

variable {r : ℕ} {e : Fin (0 + 2) ⊕ Fin r ≃ Fin k}
  {θ : (Fin k → P.M) → (Fin m → P.N) → HomForm (ConfigurationVector n k m)}

/-- The fibre of two points joined by an edge. -/
theorem chartSign_mul_fibreIntegral_faceLimit (hη : IsSmoothOnTwoPoints P η)
    {x : Fin (r + 1) → P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint (x 0)) (hη1 : IsNormalisedAt η (x 0))
    {y : Fin m → P.N} {q : ℕ} {w : Fin q → ConfigurationVector n (r + 1) m} {c : ℝ}
    (h : ∀ u (v : Fin (0 * (n + 1) + n) → RelativePositions n 0), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      formValue (θ (facePoints e x t u) y) (Fin.append (fun i => faceVelocity e (x 0) t u (v i) 0)
        fun i => faceVelocity e (x 0) t u 0 (w i)) = c *
        (show (EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n 0) [⋀^Fin n]→L[ℝ] ℝ from
          Manifold.pullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n 0)
            ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (fun z => (collapsingPoints (x 0) t z 0, collapsingPoints (x 0) t z 1)) η (0, u))
          fun i => (0, v (Fin.cast (by omega) i))) :
    chartSign P (x 0) * fibreIntegral (faceLimit e θ x y w) = (-1) ^ (n + 1) * c := by
  let B := fun u : RelativePositions n 0 => [(⟨n, pairLimit η (x 0) 0 1 u⟩ :
    HomForm (EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n 0))]
  let z : Fin 0 → EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n 0 := fun i =>
    ((![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) i, 0)
  let F' := fun u => formOfValues fun v : Fin (0 * (n + 1) + n) → RelativePositions n 0 =>
    wedgeValue (B u) (Fin.append z fun i => (0, v i))
  have hone : chartSign P (x 0) * fibreIntegral F' = (-1) ^ (n + 1) := by
    simpa using chartSign_mul_sphereIntegral hη hx hη1 (m := 0) (c := 0) (B := B) fun u => rfl
  obtain ⟨α, -, hα⟩ := exists_clusterEdgeLimit hη hx
  rw [fibreIntegral_eq_mul (c := c) (F' := F'), mul_left_comm, hone, mul_comm]
  intro u
  have hu : relativePoints (u : RelativePositions n 0) 0 ≠
      relativePoints (u : RelativePositions n 0) 1 := by
    intro h0
    refine ne_zero_of_mem_unit_sphere u (PiLp.ext fun i => ?_)
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z (Fin.cast (by omega) i)) h0
    exact (congrArg (u : RelativePositions n 0) (Fin.ext (by simp [finProdFinEquiv]))).trans h1.symm
  have hT := tendsto_pullback_collapsingPoints hx hα hu
  have hL : pairLimit η (x 0) 0 1 u = _ := hT.limUnder_eq
  obtain ⟨β, hβ⟩ := exists_form_append (q := 0) (N := 0 * (n + 1) + n)
    (wedgeForm (0 + (0 * (n + 1) + n)) (B u)) z
  have hβ' : ∀ v : Fin (0 * (n + 1) + n) → RelativePositions n 0,
      β.compContinuousLinearMap (ContinuousLinearMap.inr ℝ _ _) v =
        wedgeValue (B u) (Fin.append z fun i => (0, v i)) :=
    fun v => (hβ _).trans (wedgeForm_apply _ _)
  rw [show F' u = _ from formOfValues_eq _ hβ']
  refine formOfValues_eq _ fun v => ?_
  refine Eq.trans (b := c * pairLimit η (x 0) 0 1 u fun i => (0, v (Fin.cast (by omega) i)))
    ?_ (Tendsto.limUnder_eq ?_).symm
  · refine congrArg (c * ·) ((hβ' v).trans ?_)
    refine (wedgeValue_congr_cast (B u) (by omega : n = 0 + (0 * (n + 1) + n)) _).trans
      ((wedgeValue_singleton_apply (pairLimit η (x 0) 0 1 u) _).trans
        (congrArg (pairLimit η (x 0) 0 1 u) (funext fun i => ?_)))
    have hi : Fin.cast (by omega : n = 0 + (0 * (n + 1) + n)) i =
        Fin.natAdd 0 (Fin.cast (by omega : n = 0 * (n + 1) + n) i) := Fin.ext (by simp)
    rw [Function.comp_apply, hi, Fin.append_right]
  · rw [hL]
    exact (((continuous_eval_const _).tendsto _).comp hT |>.const_mul c).congr'
      ((h u v).mono fun t ht => ht.symm)

end Edge

/-- The configurations without the point `b`, on tangent vectors. -/
def forgetPoint (b : Fin (k + 1)) :
    ConfigurationVector n (k + 1) m →L[ℝ] ConfigurationVector n k m :=
  .prodMap (.pi fun i => .proj (b.succAbove i)) (.id ℝ _)

/-- A form on the pair of the points `a` and `b` times a form on the configurations without `b`. -/
def edgeProduct (η : P.PairForm n) (a b : Fin (k + 1)) {q : ℕ}
    (ψ : (Fin k → P.M) → (Fin m → P.N) → ConfigurationVector n k m [⋀^Fin q]→L[ℝ] ℝ)
    (x : Fin (k + 1) → P.M) (y : Fin m → P.N) : HomForm (ConfigurationVector n (k + 1) m) :=
  ⟨n + q, Manifold.wedgeAt
    ((show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ from
      η (x a, x b)).compContinuousLinearMap
        (((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.fst ℝ _ _)).prod
          ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.fst ℝ _ _))))
    ((ψ (x ∘ b.succAbove) y).compContinuousLinearMap (forgetPoint b))⟩

section Product

variable {r : ℕ} {e : Fin (0 + 2) ⊕ Fin r ≃ Fin (r + 2)} {a : Fin (r + 1)} {b : Fin (r + 2)}
  (h0 : e (Sum.inl 0) = b.succAbove a) (h1 : e (Sum.inl 1) = b)
  (h2 : ∀ i, e (Sum.inr i) = b.succAbove (a.succAbove i))

include h0 h1 h2

/-- **The integral over the fibre** of a product with an edge between the two points. -/
theorem chartSign_mul_fibreIntegral_edgeProduct (hη : IsSmoothOnTwoPoints P η)
    {x : Fin (r + 1) → P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint (x 0)) (hη1 : IsNormalisedAt η (x 0))
    {q : ℕ} (ψ : (Fin (r + 1) → P.M) → (Fin m → P.N) →
      ConfigurationVector n (r + 1) m [⋀^Fin q]→L[ℝ] ℝ) (y : Fin m → P.N)
    (w : Fin q → ConfigurationVector n (r + 1) m) :
    chartSign P (x 0) * fibreIntegral (faceLimit e (edgeProduct η (b.succAbove a) b ψ) x y w) =
      (-1) ^ (n + 1) * ψ (x ∘ a.cycleRange) y (bulkPermute n m a.cycleRange ∘ w) := by
  have hs0 : e.symm (b.succAbove a) = Sum.inl 0 := by rw [← h0, e.symm_apply_apply]
  have hs1 : e.symm b = Sum.inl 1 := by rw [← h1, e.symm_apply_apply]
  have hs2 : ∀ i, e.symm (b.succAbove (a.succAbove i)) = Sum.inr i := fun i => by
    rw [← h2, e.symm_apply_apply]
  refine chartSign_mul_fibreIntegral_faceLimit hη hx hη1 fun u v => ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_hasMFDerivAt_collapsingPoints hx u 0),
    nhdsWithin_le_nhds (eventually_hasMFDerivAt_collapsingPoints hx u 1)] with t ht0 ht1
  have hc0 : collapsingPoints (x 0) t (0, u) 0 = x 0 := by
    show (extChartAt (𝓡∂ (n + 1)) (x 0)).symm (extChartAt (𝓡∂ (n + 1)) (x 0) (x 0) + 0 +
      t • (0 : EuclideanSpace ℝ (Fin (n + 1)))) = x 0
    rw [smul_zero, add_zero, add_zero, extChartAt_to_inv]
  have hx' : facePoints e x t u ∘ b.succAbove = x ∘ a.cycleRange := by
    funext i
    refine Fin.succAboveCases a ?_ (fun i => ?_) i
    · simp [facePoints, hs0, hc0]
    · simp [facePoints, hs2, Fin.tail]
  have hD : ∀ z : EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n 0,
      (show EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n 0) (𝓡∂ (n + 1))
          (fun z => collapsingPoints (x 0) t z 0) (0, u) z) = z.1 := fun z => by
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n 0 →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) => L z) ht0.mfderiv).trans ?_
    show tangentCoordChange (𝓡∂ (n + 1)) (x 0) (collapsingPoints (x 0) t (0, u) 0)
      (collapsingPoints (x 0) t (0, u) 0) (z.1 + t • (0 : EuclideanSpace ℝ (Fin (n + 1)))) = z.1
    rw [smul_zero, add_zero, hc0]
    exact tangentCoordChange_self (mem_extChartAt_source (x 0))
  have hv0 : ∀ (v : RelativePositions n 0) (w : ConfigurationVector n (r + 1) m),
      (faceVelocity e (x 0) t u v w).1 (b.succAbove a) = w.1 0 := fun v w => by
    simp only [faceVelocity, hs0]
    exact hD _
  have hv1 : ∀ (v : RelativePositions n 0) (w : ConfigurationVector n (r + 1) m),
      (faceVelocity e (x 0) t u v w).1 b = (show EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n 0) (𝓡∂ (n + 1))
          (fun z => collapsingPoints (x 0) t z 1) (0, u) (w.1 0, v)) := fun v w => by
    simp only [faceVelocity, hs1]
    rfl
  have hv2 : ∀ (v : RelativePositions n 0) (w : ConfigurationVector n (r + 1) m) i,
      (faceVelocity e (x 0) t u v w).1 (b.succAbove (a.succAbove i)) = w.1 i.succ :=
    fun v w i => by
      simp only [faceVelocity, hs2]
      rfl
  have hf : ∀ (v : RelativePositions n 0) (w : ConfigurationVector n (r + 1) m),
      forgetPoint b (faceVelocity e (x 0) t u v w) = bulkPermute n m a.cycleRange w := fun v w => by
    refine Prod.ext (funext fun i => ?_) rfl
    refine Fin.succAboveCases a ?_ (fun i => ?_) i
    · refine (hv0 v w).trans ?_
      simp [bulkPermute]
    · refine (hv2 v w i).trans ?_
      simp [bulkPermute]
  have hcast : ∀ {N M : ℕ} (h : N = M) (Ω : ConfigurationVector n (r + 2) m [⋀^Fin (N + q)]→L[ℝ] ℝ)
      (v' : Fin M → ConfigurationVector n (r + 2) m) (w' : Fin q → ConfigurationVector n (r + 2) m),
      formValue ⟨N + q, Ω⟩ (Fin.append v' w') = Ω (Fin.append (v' ∘ Fin.cast h) w') := by
    rintro N _ rfl Ω v' w'
    exact dif_pos rfl
  rw [edgeProduct, hcast (by omega : n = 0 * (n + 1) + n), wedgeAt_append_of_forall,
    mul_comm]
  · refine congrArg₂ (· * ·) ?_ ?_
    · rw [hx']
      exact congrArg (ψ _ y) (funext fun i => hf 0 (w i))
    · have hp0 : facePoints e x t u (b.succAbove a) = collapsingPoints (x 0) t (0, u) 0 := by
        simp only [facePoints, hs0, Sum.elim_inl]
      have hp1 : facePoints e x t u b = collapsingPoints (x 0) t (0, u) 1 := by
        simp only [facePoints, hs1, Sum.elim_inl]
      rw [hp0, hp1]
      refine Eq.trans ?_ (Manifold.pullback_apply _ _ _ _).symm
      refine congrArg (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin n]→L[ℝ] ℝ from
          η (collapsingPoints (x 0) t (0, u) 0, collapsingPoints (x 0) t (0, u) 1))
            (funext fun i => ?_)
      rw [mfderiv_prodMk ht0.mdifferentiableAt ht1.mdifferentiableAt]
      exact Prod.ext ((hv0 _ _).trans (hD (0, v (Fin.cast _ i))).symm) (hv1 _ _)
  · intro i z i' hz
    refine (ψ _ y).toAlternatingMap.map_coord_zero i' ?_
    refine (congrArg (forgetPoint b) hz).trans ((hf _ _).trans (map_zero _))

end Product

section Sign

variable {r : ℕ} {a : Fin (r + 1)} {b : Fin (r + 2)}

/-- The order of two points and the others. -/
theorem finSumEquivOfFinset_pair (hab : b.succAbove a < b)
    (hs : ({b.succAbove a, b} : Finset (Fin (r + 2))).card = 0 + 2)
    (hr : ({b.succAbove a, b} : Finset (Fin (r + 2)))ᶜ.card = r) :
    finSumEquivOfFinset hs hr (Sum.inl 0) = b.succAbove a ∧
      finSumEquivOfFinset hs hr (Sum.inl 1) = b ∧
      ∀ i, finSumEquivOfFinset hs hr (Sum.inr i) = b.succAbove (a.succAbove i) := by
  have h1 : (![b.succAbove a, b] : Fin (0 + 2) → Fin (r + 2)) = _ :=
    orderEmbOfFin_unique hs (fun i => by fin_cases i <;> simp)
      (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; exact hab)
  have h2 : (fun i => b.succAbove (a.succAbove i)) = _ :=
    orderEmbOfFin_unique hr (fun i => by
      simp [Fin.succAbove_ne, (Fin.succAbove_right_injective (p := b)).eq_iff])
      ((Fin.strictMono_succAbove b).comp (Fin.strictMono_succAbove a))
  simp only [finSumEquivOfFinset_inl, finSumEquivOfFinset_inr]
  exact ⟨(congrFun h1 0).symm, (congrFun h1 1).symm, fun i => (congrFun h2 i).symm⟩

/-- The pairs of another point and a later one of the two. -/
theorem card_inversions_pair (hab : b.succAbove a < b) :
    {p ∈ ({b.succAbove a, b} : Finset (Fin (r + 2)))ᶜ ×ˢ {b.succAbove a, b} | p.1 < p.2}.card + 1 =
      a + b := by
  have ha : (b.succAbove a : ℕ) = a := by
    rw [Fin.succAbove_lt_iff_castSucc_lt] at hab
    rw [Fin.succAbove_of_castSucc_lt _ _ hab, Fin.val_castSucc]
  set c := b.succAbove a
  have h0 : ({x ∈ ({c, b} : Finset (Fin (r + 2)))ᶜ | x < c} : Finset _) = Iio c := by
    ext x
    simp only [mem_filter, mem_compl, mem_insert, mem_singleton, mem_Iio, not_or,
      and_iff_right_iff_imp]
    exact fun h => ⟨h.ne, (h.trans hab).ne⟩
  have h1 : ({x ∈ ({c, b} : Finset (Fin (r + 2)))ᶜ | x < b} : Finset _) = (Iio b).erase c := by
    ext x
    simp only [mem_filter, mem_compl, mem_insert, mem_singleton, mem_Iio, not_or, mem_erase]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.ne⟩, h.2⟩⟩
  rw [card_filter, sum_product_right, sum_pair hab.ne, ← card_filter, ← card_filter, h0, h1,
    card_erase_of_mem (mem_Iio.2 hab), Fin.card_Iio, Fin.card_Iio, ha]
  have : 0 < (b : ℕ) := (Nat.zero_le _).trans_lt (Fin.lt_def.1 hab)
  omega

/-- **The integral over the face** of a product with an edge, without the sign of the face. -/
theorem configurationIntegral_edgeProduct (hη : IsSmoothOnTwoPoints P η)
    (hη1 : ∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → IsNormalisedAt η x) (hab : b.succAbove a < b)
    (hs : ({b.succAbove a, b} : Finset (Fin (r + 2))).card = 0 + 2)
    (hr : ({b.succAbove a, b} : Finset (Fin (r + 2)))ᶜ.card = r)
    (ψ : (Fin (r + 1) → P.M) → (Fin m → P.N) →
      ConfigurationVector n (r + 1) m [⋀^Fin ((r + 1) * (n + 1) + m * n)]→L[ℝ] ℝ) :
    (configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
        ((chartSign P (x 0) * fibreIntegral (faceLimit (finSumEquivOfFinset hs hr)
          (edgeProduct η (b.succAbove a) b ψ) x y w) : ℝ) : ℂ)) =
      (-1) ^ ((n + 1) * (a + 1)) * configurationIntegral P.orientation P.boundaryOrientation
        fun x y w => (ψ x y w : ℂ) := by
  obtain ⟨h0, h1, h2⟩ := finSumEquivOfFinset_pair hab hs hr
  have h := configurationIntegral_congr (oM := P.orientation) (oN := P.boundaryOrientation)
    (F := fun x y w => ((chartSign P (x 0) * fibreIntegral (faceLimit (finSumEquivOfFinset hs hr)
      (edgeProduct η (b.succAbove a) b ψ) x y w) : ℝ) : ℂ))
    (F' := fun x y w => (-1) ^ (n + 1) *
      (ψ (x ∘ a.cycleRange) y (bulkPermute n m a.cycleRange ∘ w) : ℂ)) fun x y _ _ hx w => by
    rw [chartSign_mul_fibreIntegral_edgeProduct h0 h1 h2 hη (hx 0) (hη1 _ (hx 0)) ψ y w]
    push_cast
    rfl
  rw [h.2, configurationIntegral_const_mul]
  have h3 := configurationIntegral_bulkPermute P.orientation P.boundaryOrientation a.cycleRange
    (fun x y w => (ψ x y w : ℂ)) fun x y π w => by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (((ψ x y).toAlternatingMap.map_perm w π).trans
        (zsmul_eq_mul _ _))
  rw [h3, Fin.sign_cycleRange, ← mul_assoc]
  refine congrArg (· * _) ?_
  push_cast
  rw [← pow_mul, ← pow_add]
  congr 1
  ring

end Sign

end FieldTheoryResults.BVBFV
