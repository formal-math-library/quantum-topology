/-
The cylinder of an inserted braid as a box in a ball, after Habiro, Claspers and finite type
invariants of links, §5.3.
-/
import Canon.Braid.Box
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.FiniteType.Goussarov.GeometricBraid
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Lemmas.Manifold.CurveCrossings

/-!
# The cylinder of an inserted braid as a box in a ball

`Clasper.Link.IsBraidInsertion` takes its cylinder to be the image of the box `Braid.braidBox n`,
with the strands over `0, …, n - 1`, under a local diffeomorphism that is injective on the box.
`Canon.ProperLink.ReplacesBraid` takes the image of the larger box `Canon.BraidWord.box n`, with
the strands over `1, …, n`, under an embedding of all of space.  An increasing change of the first
coordinate, equal to the translation by one on `[0, n - 1]`, carries the first box onto the
second, and the space around the first box is squeezed into the neighbourhood on which the local
diffeomorphism is injective.

## Main results

* `Clasper.BraidBall.widen`: the change of the first coordinate.
* `Clasper.BraidBall.exists_chart`: the cylinder is the box of an embedded ball.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper.BraidBall

variable {n : ℕ}

/-- The increasing change of the first coordinate that is the translation by one on `[0, n - 1]`
and carries `[-1/2, n - 1/2]` onto `[0, n + 1]`. -/
def widen (n : ℕ) (u : ℝ) : ℝ :=
  u + 1 - Real.smoothTransition (-2 * u) / 2 +
    Real.smoothTransition (2 * (u - ((n : ℝ) - 1))) / 2

/-- The change of coordinate is smooth. -/
theorem contDiff_widen (n : ℕ) : ContDiff ℝ ∞ (widen n) :=
  ((contDiff_id.add contDiff_const).sub
    ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).div_const 2)).add
    ((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const 2)

/-- The change of coordinate stretches. -/
theorem le_widen_sub (n : ℕ) {s t : ℝ} (h : s ≤ t) : t - s ≤ widen n t - widen n s := by
  have hm := Real.smoothTransition.monotone
  have h₁ := hm (show -2 * t ≤ -2 * s by linarith)
  have h₂ := hm (show 2 * (s - ((n : ℝ) - 1)) ≤ 2 * (t - ((n : ℝ) - 1)) by linarith)
  simp only [widen]
  linarith

/-- The change of coordinate increases strictly. -/
theorem strictMono_widen (n : ℕ) : StrictMono (widen n) := fun s t h => by
  linarith [le_widen_sub n h.le]

/-- The derivative of the change of coordinate is positive. -/
theorem deriv_widen_pos (n : ℕ) (u : ℝ) : 0 < deriv (widen n) u := by
  have hm : Monotone fun t => widen n t - t := fun s t h => by
    simp only
    linarith [le_widen_sub n h]
  have hd := ((contDiff_widen n).differentiable (by simp) u).hasDerivAt.sub (hasDerivAt_id' u)
  have h0 := hm.deriv_nonneg (x := u)
  have hd' : HasDerivAt (fun t => widen n t - t) (deriv (widen n) u - 1) u := hd
  rw [hd'.deriv] at h0
  linarith

/-- Every number is a changed coordinate. -/
theorem surjective_widen (n : ℕ) : Surjective (widen n) := by
  have hc := (contDiff_widen n).continuous
  have h0 : ∀ u, u ≤ widen n u + 1 ∧ widen n u ≤ u + 2 := fun u => by
    have := Real.smoothTransition.nonneg (-2 * u)
    have := Real.smoothTransition.le_one (-2 * u)
    have := Real.smoothTransition.nonneg (2 * (u - ((n : ℝ) - 1)))
    have := Real.smoothTransition.le_one (2 * (u - ((n : ℝ) - 1)))
    simp only [widen]
    constructor <;> linarith
  refine hc.surjective (tendsto_atTop_mono (fun u => ?_) (tendsto_atTop_add_const_right _ (-1)
    tendsto_id)) (tendsto_atBot_mono (fun u => (h0 u).2) (tendsto_atBot_add_const_right _ 2
    tendsto_id))
  show u + -1 ≤ widen n u
  linarith [(h0 u).1]

/-- On `[0, n - 1]` the change of coordinate is the translation by one. -/
theorem widen_of_mem {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ (n : ℝ) - 1) : widen n u = u + 1 := by
  rw [widen, Real.smoothTransition.zero_of_nonpos (x := -2 * u) (by linarith),
    Real.smoothTransition.zero_of_nonpos (x := 2 * (u - ((n : ℝ) - 1))) (by linarith)]
  ring

/-- The slot `k` goes to the slot `k + 1`. -/
theorem widen_natCast (k : Fin n) : widen n (k.val : ℝ) = (k.val : ℝ) + 1 := by
  have h : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  exact widen_of_mem (Nat.cast_nonneg _) (by linarith)

/-- The ends of `[-1/2, n - 1/2]` go to those of `[0, n + 1]`. -/
theorem widen_ends (hn : n ≠ 0) :
    widen n (-1 / 2) = 0 ∧ widen n ((n : ℝ) - 1 / 2) = (n : ℝ) + 1 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  constructor
  · rw [widen, Real.smoothTransition.one_of_one_le (x := -2 * (-1 / 2)) (by norm_num),
      Real.smoothTransition.zero_of_nonpos (x := 2 * (-1 / 2 - ((n : ℝ) - 1))) (by linarith)]
    norm_num
  · rw [widen, Real.smoothTransition.zero_of_nonpos (x := -2 * ((n : ℝ) - 1 / 2)) (by linarith),
      Real.smoothTransition.one_of_one_le (x := 2 * ((n : ℝ) - 1 / 2 - ((n : ℝ) - 1)))
        (by linarith)]
    ring

/-- A changed coordinate lies in `[0, n + 1]` exactly when the coordinate lies in
`[-1/2, n - 1/2]`. -/
theorem widen_mem_Icc_iff (hn : n ≠ 0) {u : ℝ} :
    widen n u ∈ Icc (0 : ℝ) (n + 1) ↔ u ∈ Icc (-1 / 2 : ℝ) (n - 1 / 2) := by
  rw [mem_Icc, mem_Icc, ← (strictMono_widen n).le_iff_le (a := -1 / 2) (b := u),
    ← (strictMono_widen n).le_iff_le (a := u) (b := (n : ℝ) - 1 / 2), (widen_ends hn).1,
    (widen_ends hn).2]

/-- The change of coordinate has a smooth increasing inverse. -/
theorem exists_inverse_widen (n : ℕ) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧
    (∀ x, widen n (g x) = x) ∧ ∀ u, g (widen n u) = u := by
  set W := ((strictMono_widen n).orderIsoOfSurjective _ (surjective_widen n)).toHomeomorph
  have hWd : ∀ u, HasDerivAt W (deriv (widen n) u) u := fun u =>
    ((contDiff_widen n).differentiable (by simp) u).hasDerivAt
  have hWs : ContDiff ℝ ∞ W.symm :=
    W.contDiff_symm_deriv (fun u => (deriv_widen_pos n u).ne') hWd (contDiff_widen n)
  refine ⟨W.symm, hWs, fun x => ?_, W.apply_symm_apply, W.symm_apply_apply⟩
  have h := (hWd (W.symm x)).comp x (hWs.differentiable (by simp) x).hasDerivAt
  have h' : deriv (widen n) (W.symm x) * deriv W.symm x = 1 :=
    h.unique ((hasDerivAt_id x).congr_of_eventuallyEq
      (Eventually.of_forall fun y => W.apply_symm_apply y))
  exact pos_of_mul_pos_right (h'.symm ▸ one_pos) (deriv_widen_pos n _).le

/-- An increasing smooth map of the line that fixes `[l, r]` and takes its values in a given
neighbourhood of it. -/
theorem exists_squeeze {l r δ : ℝ} (hlr : l ≤ r) (hδ : 0 < δ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t ∈ Icc l r, f t = t) ∧
      ∀ t, f t ∈ Ioo (l - δ) (r + δ) := by
  obtain ⟨g, hg, hgd, hgid, hgb⟩ := Canon.exists_bounded_squeeze (show r < r + δ by linarith)
  obtain ⟨h, hh, hhd, hhid, hhb⟩ := Canon.exists_bounded_squeeze (show -l < -l + δ by linarith)
  have hk : ∀ t, HasDerivAt (fun t => -h (-g t)) (deriv h (-g t) * deriv g t) t := fun t => by
    refine (((hh.differentiable (by simp) _).hasDerivAt.comp t
      (hg.differentiable (by simp) t).hasDerivAt.neg).neg).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hfix : ∀ t, l ≤ t → -h (-t) = t := fun t ht => by
    rw [hhid _ (by linarith), neg_neg]
  refine ⟨fun t => -h (-g t), (hh.comp hg.neg).neg, fun t => ?_, fun t ht => ?_, fun t => ⟨?_, ?_⟩⟩
  · rw [(hk t).deriv]
    exact mul_pos (hhd _) (hgd t)
  · show -h (-g t) = t
    rw [hgid t ht.2, hfix t ht.1]
  · show l - δ < -h (-g t)
    linarith [hhb (-g t)]
  · have hm := (strictMono_of_deriv_pos hhd) (show -(r + δ) < -g t by linarith [hgb t])
    have := hfix (r + δ) (by linarith)
    show -h (-g t) < r + δ
    linarith

/-- The map of space that changes each coordinate by itself. -/
def coordMap (f : Fin 3 → ℝ → ℝ) (x : (EuclideanSpace ℝ (Fin 3))) : (EuclideanSpace ℝ (Fin 3)) :=
    !₂[f 0 (x 0), f 1 (x 1), f 2 (x 2)]

variable {f : Fin 3 → ℝ → ℝ}

/-- The coordinates of the changed point. -/
@[simp] theorem coordMap_apply (f : Fin 3 → ℝ → ℝ) (x : (EuclideanSpace ℝ (Fin 3))) (j : Fin 3) :
    coordMap f x j = f j (x j) := by
  fin_cases j <;> rfl

/-- Smooth changes of the coordinates give a smooth map. -/
theorem contDiff_coordMap (hf : ∀ j, ContDiff ℝ ∞ (f j)) : ContDiff ℝ ∞ (coordMap f) := by
  refine contDiff_euclidean.2 fun j => ?_
  simp only [coordMap_apply]
  exact (hf j).comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

/-- Increasing changes of the coordinates give an injective map. -/
theorem injective_coordMap (hf : ∀ j, Injective (f j)) : Injective (coordMap f) := fun x y h => by
  refine PiLp.ext fun j => hf j ?_
  simpa using congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v j) h

/-- Increasing changes of the coordinates preserve the orientation of space. -/
theorem isOrientationPreserving_coordMap (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hd : ∀ j t, 0 < deriv (f j) t) :
    Canon.IsOrientationPreserving (Canon.standardOrientation 3) (Canon.standardOrientation 3)
      (coordMap f) := fun x => by
  show Canon.PreservesOrientation _ (Canon.euclideanOrientation 3) (Canon.euclideanOrientation 3)
  rw [Canon.preservesOrientation_self_iff_det_pos, Canon.Skein.Closure.differential_eq_fderiv]
  have hA : HasFDerivAt (coordMap f) (fderiv ℝ (coordMap f) x) x :=
    ((contDiff_coordMap hf).differentiable (by simp) x).hasFDerivAt
  have key : ∀ i j : Fin 3, fderiv ℝ (coordMap f) x (EuclideanSpace.single j 1) i =
      deriv (f i) (x i) * if i = j then 1 else 0 := by
    intro i j
    have hp : HasFDerivAt (fun v : (EuclideanSpace ℝ (Fin 3)) => v i) (EuclideanSpace.proj (𝕜 := ℝ)
        i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have h1 : HasFDerivAt (fun v => coordMap f v i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (coordMap f) x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hA
    have h2 : HasFDerivAt (fun v => coordMap f v i)
        (deriv (f i) (x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
      simpa [Function.comp_def] using
        ((hf i).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x hp
    simpa [Pi.single_apply] using congrArg
      (fun L : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) (h1.unique h2)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, key, hd]

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]

omit [T2Space M] in
/-- A smooth map of space with invertible differentials is locally injective. -/
theorem exists_nhds_injOn {i : (EuclideanSpace ℝ (Fin 3)) → M} (hi : ContMDiff (𝓡 3) J ∞ i)
    (hb : ∀ x, Bijective (mfderiv (𝓡 3) J i x)) (x : (EuclideanSpace ℝ (Fin 3))) : ∃ U ∈ 𝓝 x, InjOn
        i U := by
  set κ := extChartAt J (i x)
  have hκ : ContMDiffAt J 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) ∞ κ (i x) := contMDiffAt_extChartAt
  have hf : ContDiffAt ℝ ∞ (κ ∘ i) x := contMDiffAt_iff_contDiffAt.1 (hκ.comp x (hi x))
  have hd : fderiv ℝ (κ ∘ i) x = (mfderiv J 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) κ (i x)).comp (mfderiv
      (𝓡 3) J i x) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x (hκ.mdifferentiableAt (by simp)) ((hi x).mdifferentiableAt (by simp))
  have hinj : Injective (fderiv ℝ (κ ∘ i) x) := by
    obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := J) (mem_extChartAt_source (i x))
    rw [hd, ← hA]
    exact A.injective.comp (hb x).injective
  obtain ⟨U, hU, hUi⟩ := (hf.hasStrictFDerivAt (by simp)).exists_nhds_injOn hinj
  exact ⟨U, hU, fun y hy z hz e => hUi hy hz (congrArg κ e)⟩

/-- The cylinder of an inserted braid is the image of the box of a ball, the point with the
coordinates `(u, y, z)` in the cylinder being the image of `(widen n u, y, z)`. -/
theorem exists_chart (o : Manifold.Orientation J M) (hn : n ≠ 0) {i : (EuclideanSpace ℝ (Fin 3)) →
    M}
    (hi : ContMDiff (𝓡 3) J ∞ i) (ho : (Manifold.Orientation.euclidean 3).Preserves o i)
    (hinj : InjOn i (Braid.braidBox n)) :
    ∃ e, Canon.Skein.IsPositiveEmbedding o.toOther e ∧
      e '' Canon.BraidWord.box n = i '' Braid.braidBox n ∧
      ∀ p ∈ Braid.braidBox n, e !₂[widen n (p 0), p 1, p 2] = i p := by
  have ho' : Canon.IsOrientationPreserving (Canon.standardOrientation 3) o.toOther i := by
    rw [← Manifold.Orientation.toOther_euclidean]
    exact ((Manifold.Orientation.euclidean 3).preserves_toOther_iff o i).2 ho
  have hb : ∀ x, Bijective (mfderiv (𝓡 3) J i x) := fun x => (ho' x).bijective
  have hK : IsCompact (Braid.braidBox n) := by
    have h : Braid.braidBox n = (EuclideanSpace.equiv (Fin 3) ℝ).symm '' pi univ
        ![Icc (-1 / 2 : ℝ) (n - 1 / 2), Icc (-1 : ℝ) 1, Icc (0 : ℝ) 1] := by
      rw [ContinuousLinearEquiv.image_symm_eq_preimage]
      ext p
      simp [Braid.braidBox, Fin.forall_fin_succ, and_assoc]
    rw [h]
    refine (isCompact_univ_pi fun j => ?_).image (ContinuousLinearEquiv.continuous _)
    fin_cases j <;> exact isCompact_Icc
  obtain ⟨T, hT, hTi⟩ := hinj.exists_mem_nhdsSet hK (fun x _ => hi.continuous.continuousAt)
    fun x _ => exists_nhds_injOn hi hb x
  obtain ⟨U, hU, hKU, hUT⟩ := mem_nhdsSet_iff_exists.1 hT
  obtain ⟨ε, hε, hεU⟩ := hK.exists_thickening_subset_open hU hKU
  set δ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hlr : (-1 / 2 : ℝ) ≤ n - 1 / 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  obtain ⟨f₀, hf₀, hd₀, hid₀, hr₀⟩ := exists_squeeze hlr hδ0
  obtain ⟨f₁, hf₁, hd₁, hid₁, hr₁⟩ := exists_squeeze (show (-1 : ℝ) ≤ 1 by norm_num) hδ0
  obtain ⟨f₂, hf₂, hd₂, hid₂, hr₂⟩ := exists_squeeze (show (0 : ℝ) ≤ 1 by norm_num) hδ0
  obtain ⟨η, hηs, hηd, hη, hη'⟩ := exists_inverse_widen n
  set g : Fin 3 → ℝ → ℝ := ![f₀ ∘ η, f₁, f₂] with hg
  have hgs : ∀ j, ContDiff ℝ ∞ (g j) := fun j => by
    fin_cases j
    exacts [hf₀.comp hηs, hf₁, hf₂]
  have hgd : ∀ j t, 0 < deriv (g j) t := fun j t => by
    fin_cases j
    · show 0 < deriv (f₀ ∘ η) t
      rw [deriv_comp t (hf₀.differentiable (by simp) _) (hηs.differentiable (by simp) t)]
      exact mul_pos (hd₀ _) (hηd t)
    exacts [hd₁ t, hd₂ t]
  have hrange : ∀ x, coordMap g x ∈ U := fun x => hεU <| by
    rw [Metric.mem_thickening_iff]
    refine ⟨!₂[max (-1 / 2) (min (coordMap g x 0) (n - 1 / 2)),
      max (-1) (min (coordMap g x 1) 1), max 0 (min (coordMap g x 2) 1)], ?_, ?_⟩
    · simp [Braid.braidBox]
      linarith
    · have key : ∀ {l r t : ℝ}, t ∈ Ioo (l - δ) (r + δ) → l ≤ r →
          (t - max l (min t r)) ^ 2 ≤ δ ^ 2 := fun {l r t} ht hlr => by
        have hab : |t - max l (min t r)| ≤ δ := by
          rw [abs_le]
          rcases le_or_gt t l with h | h
          · rw [min_eq_left (h.trans hlr), max_eq_left h]
            constructor <;> linarith [ht.1]
          rcases le_or_gt t r with h' | h'
          · rw [min_eq_left h', max_eq_right h.le]
            constructor <;> linarith
          · rw [min_eq_right h'.le, max_eq_right hlr]
            constructor <;> linarith [ht.2]
        exact sq_le_sq' (abs_le.1 hab).1 (abs_le.1 hab).2
      have h0 : coordMap g x 0 ∈ Ioo (-1 / 2 - δ) ((n : ℝ) - 1 / 2 + δ) := by
        rw [coordMap_apply]; exact hr₀ _
      have h1 : coordMap g x 1 ∈ Ioo (-1 - δ) (1 + δ) := by
        rw [coordMap_apply]; exact hr₁ _
      have h2 : coordMap g x 2 ∈ Ioo (0 - δ) (1 + δ) := by
        rw [coordMap_apply]; exact hr₂ _
      rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hε, Fin.sum_univ_three]
      simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have := key h0 hlr
      have := key h1 (by norm_num)
      have := key h2 zero_le_one
      nlinarith
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (coordMap g) := (contDiff_coordMap hgs).contMDiff
  have hval : ∀ p ∈ Braid.braidBox n, coordMap g !₂[widen n (p 0), p 1, p 2] = p := by
    rintro p ⟨h0, h0', h1, h1', h2, h2'⟩
    refine PiLp.ext fun j => ?_
    fin_cases j <;> simp [hg]
    · rw [hη']
      exact hid₀ _ ⟨h0, h0'⟩
    · exact hid₁ _ ⟨h1, h1'⟩
    · exact hid₂ _ ⟨h2, h2'⟩
  refine ⟨i ∘ coordMap g, Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving
    (hi.comp hsm) (fun x y h => injective_coordMap
      (fun j => (strictMono_of_deriv_pos (hgd j)).injective)
      (hTi (hUT (hrange x)) (hUT (hrange y)) h))
    (ho'.comp (isOrientationPreserving_coordMap hgs hgd) (hi.mdifferentiable (by simp))
      (hsm.mdifferentiable (by simp))), ?_, fun p hp => congrArg i (hval p hp)⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨h0, h1, h2⟩, rfl⟩
    refine ⟨coordMap g x, ?_, rfl⟩
    have hu : η (x 0) ∈ Icc (-1 / 2 : ℝ) (n - 1 / 2) :=
      (widen_mem_Icc_iff hn).1 (by rw [hη]; exact h0)
    simp [Braid.braidBox, hg, hid₀ _ hu, hid₁ _ h1, hid₂ _ h2]
    exact ⟨hu.1, by linarith [hu.2], h1.1, h1.2, h2.1, h2.2⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨!₂[widen n (p 0), p 1, p 2], ?_, congrArg i (hval p hp)⟩
    obtain ⟨h0, h0', h1, h1', h2, h2'⟩ := hp
    have := (widen_mem_Icc_iff hn).2 ⟨h0, h0'⟩
    simp [Canon.BraidWord.box]
    exact ⟨this, ⟨h1, h1'⟩, h2, h2'⟩

end Clasper.BraidBall
