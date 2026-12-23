/-
The integral over the sphere of relative positions by two slices.
-/
import Canon.Lemmas.Supplements.BVBFV.SphereFace
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Points

/-!
# The sphere of relative positions by two slices

A product of forms that is constant along the rays of relative positions and does not see radial
velocities has an integral over the sphere of relative positions.  It is the difference of the
integrals over the two slices where the first coordinate of the second point is `1` and `-1`.

## Main results

* `FieldTheoryResults.BVBFV.integral_sphere_eq_slices`: **the integral.**
-/

open Function MeasureTheory Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV Supplements

variable {n m j r : ℕ}

/-- **The integral over the sphere of relative positions** is the difference of those over two
slices. -/
theorem integral_sphere_eq_slices
    {B : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) → List (HomForm (InteriorModel n j r m))}
    (hB : ∀ s, Injective (Fin.cons 0 s : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) →
      ∀ ρ : ℝ, 0 < ρ → ∀ {D : ℕ} (c : Fin D → ℝ)
        (v : Fin D → Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))
        (w : Fin D → ConfigurationVector n (r + 1) m),
        wedgeValue (B (ρ • s)) (fun i => (w i, ρ • (v i - c i • s))) =
          wedgeValue (B s) fun i => (w i, v i))
    {C : ℝ} {q : ℕ} {w : Fin q → ConfigurationVector n (r + 1) m}
    {α : RelativePositions n j → RelativePositions n j [⋀^Fin (j * (n + 1) + n)]→L[ℝ] ℝ}
    (hα : ∀ u, Injective (relativePoints u) → ∀ v, α u v = C * wedgeValue (B (relativeTail u))
      (Fin.append (fun i => (w i, 0)) fun i => (0, relativeTail (v i))))
    {f : ℝ → ConfigurationVector n j 1 → ℝ}
    (hf : ∀ ε u, u ∈ interiorDomain ε → f ε u = C * wedgeValue (B (interiorSlice ε u))
      (Fin.append (fun i => (w i, 0)) fun i => (0, interiorSlice 0 (configurationBasis n j 1 i))))
    (hint : ∀ ε, IntegrableOn (f ε) (interiorDomain ε)) :
    Manifold.integral (𝓡 (j * (n + 1) + n)) (Manifold.sphereOrientation (j * (n + 1) + n))
        (Manifold.pullback (𝓡 (j * (n + 1) + n)) 𝓘(ℝ, RelativePositions n j)
          (Subtype.val : Metric.sphere (0 : RelativePositions n j) 1 → RelativePositions n j) α) =
      (∫ u in interiorDomain 1, f 1 u) - ∫ u in interiorDomain (-1), f (-1) u := by
  obtain ⟨κ, π, hπ, hκ, hκπ, hm⟩ := exists_planeEquiv n j
  let a : RelativePositions n j := EuclideanSpace.single 0 1
  let J := horizontalLift (j * (n + 1) + n)
  let ε : Bool → ℝ := fun s => bif s then 1 else -1
  have hε : ∀ s, ε s ≠ 0 := by simp [ε]
  have hσ : ∀ (s : Bool) y, (bif s then a else -a) + J y = WithLp.toLp 2 (Fin.cons (ε s) y) :=
    fun s y => PiLp.ext fun i => by
      cases s <;> refine Fin.cases ?_ (fun i => ?_) i <;> simp [a, J, ε]
  have hJ : ∀ i, J (EuclideanSpace.single i 1) = EuclideanSpace.single i.succ 1 := fun i =>
    horizontalLift_single_one i
  have htail : ∀ (ε : ℝ) (y : EuclideanSpace ℝ (Fin (j * (n + 1) + n))),
      relativeTail (WithLp.toLp 2 (Fin.cons ε y) : RelativePositions n j) =
        interiorSlice ε (κ y) := fun ε y => funext fun i =>
    (relativePoint_apply i.succ _).trans (congrFun (hκ ε y) i.succ)
  have hinj : ∀ s, ∀ᵐ y : EuclideanSpace ℝ (Fin (j * (n + 1) + n)),
      Injective (relativePoints (n := n) (j := j) (WithLp.toLp 2 (Fin.cons (ε s) y))) := fun s =>
    ae_injective_relativePoints (hε s)
  -- the form on a plane is the density of the slice
  have hplane : ∀ s, (fun y => α ((bif s then a else -a) + J y) fun i =>
      J (EuclideanSpace.single i 1)) =ᵐ[volume] f (ε s) ∘ κ := fun s => by
    filter_upwards [hinj s] with y hy
    have hmem : κ y ∈ interiorDomain (ε s) := by
      show Injective (interiorRelative (ε s) (κ y))
      rwa [← hκ]
    have hJ0 : ∀ y, J y = WithLp.toLp 2 (Fin.cons 0 y) := fun y =>
      PiLp.ext fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp [J]
    have hperm := (α (WithLp.toLp 2 (Fin.cons (ε s) y))).toAlternatingMap.map_perm
      (fun i => J (EuclideanSpace.single i 1)) π
    rw [hπ, one_smul] at hperm
    rw [hσ, comp_apply, hf _ _ hmem]
    refine hperm.symm.trans ((hα _ hy _).trans ?_)
    rw [htail, wedgeValue_congr_cast _ (show q + (j * (n + 1) + n) = q + (j * (n + 1) + 1 * n) by
      rw [one_mul])]
    refine congrArg (C * ·) ?_
    let W : Fin (q + (j * (n + 1) + 1 * n)) → InteriorModel n j r m := Fin.append
      (fun i => (w i, 0)) fun i => (0, interiorSlice 0 (configurationBasis n j 1 i))
    have hl : ∀ i, W (Fin.castAdd _ i) = (w i, 0) := fun i => by simp only [W, Fin.append_left]
    have hr : ∀ i, W (Fin.natAdd q i) = (0, interiorSlice 0 (configurationBasis n j 1 i)) :=
      fun i => by simp only [W, Fin.append_right]
    refine congrArg _ (funext fun i => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact (Fin.append_left _ _ i).trans (hl i).symm
    · refine (Fin.append_right _ _ i).trans
        (Eq.trans ?_ (hr (Fin.cast (by rw [one_mul]) i)).symm)
      rw [comp_apply, hJ0, htail, hκπ]
      exact congrArg (fun a => (0, interiorSlice 0 a))
        (congrFun coordinateBasis_eq_interiorFrame _).symm
  have hset : ∀ s, (∫ y, f (ε s) (κ y)) = ∫ u in interiorDomain (ε s), f (ε s) u := fun s => by
    refine (hm.integral_comp κ.toHomeomorph.measurableEmbedding _).trans ?_
    rw [← setIntegral_univ, setIntegral_congr_set (interiorDomain_ae_eq_univ (hε s)).symm]
  refine (integral_sphere_eq_sub (a := a) (J := J) (α := α) ?_ (fun s => ?_) fun s => ?_).trans ?_
  · refine Eq.trans (congrArg _ (funext fun i => ?_)) (Module.Basis.det_self _)
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [a]
    · simp [hJ]
  · filter_upwards [hinj s] with y hy t ht c
    rw [hσ]
    set u : RelativePositions n j := WithLp.toLp 2 (Fin.cons (ε s) y)
    have hy' : Injective (relativePoints (t • u)) := fun b b' h => hy (by
      simp only [← relativePoint_apply, map_smul] at h ⊢
      exact smul_right_injective _ ht.ne' h)
    have key := hB (relativeTail u) (by rwa [cons_relativeTail]) t ht
      (Fin.append (fun _ : Fin q => 0) c)
      (Fin.append (fun _ => 0) fun i => relativeTail (J (EuclideanSpace.single i 1)))
      (Fin.append w fun _ => 0)
    rw [hα _ hy', hα _ hy, map_smul]
    refine congrArg (C * ·) (Eq.trans (congrArg _ (funext fun i => ?_))
      (key.trans (congrArg _ (funext fun i => ?_))))
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  · refine (integrable_congr (hplane s)).2 ((hm.integrable_comp_emb
      κ.toHomeomorph.measurableEmbedding).2 ?_)
    rw [← integrableOn_univ, integrableOn_congr_set_ae (interiorDomain_ae_eq_univ (hε s)).symm]
    exact hint _
  · exact congrArg₂ (· - ·) ((integral_congr_ae (hplane true)).trans (hset true))
      ((integral_congr_ae (hplane false)).trans (hset false))

end FieldTheoryResults.BVBFV
