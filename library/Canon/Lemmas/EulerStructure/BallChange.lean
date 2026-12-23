/-
A vector field without zeros changed inside a closed ball of a chart keeps its class.
-/
import Canon.Lemmas.EulerStructure.Homologous
import Canon.Lemmas.EulerStructure.PunctureMove
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Fields that differ inside a ball

On a three-manifold two fields without zeros that agree outside a closed ball of a chart are
homologous: off the centre of the ball each is pushed radially to its values on the boundary
sphere, where the two agree.  By transitivity the same holds for finitely many disjoint balls.

## Main results

* `SmoothEulerStructure.homologous_of_eqOn_compl_ball`: one ball.
* `SmoothEulerStructure.homologous_of_eqOn_compl_balls`: finitely many disjoint balls.
-/

open scoped Manifold Topology ContDiff
open Set Metric Filter

noncomputable section

namespace SmoothEulerStructure

namespace BallChange

/-- The radial push by the time `t` of the ball with centre `c` and radius `r` towards its
boundary sphere; outside the ball it is the identity. -/
def push (c : EuclideanSpace ℝ (Fin 3)) (r t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  c + max 1 ((1 - t) + t * (r / ‖y - c‖)) • (y - c)

variable {c y : EuclideanSpace ℝ (Fin 3)} {r t : ℝ}

theorem push_zero : push c r 0 y = y := by simp [push]

theorem push_of_le (ht : 0 ≤ t) (hy : r ≤ ‖y - c‖) (hc : y ≠ c) : push c r t y = y := by
  have h0 : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have h1 : r / ‖y - c‖ ≤ 1 := (div_le_one h0).2 hy
  have h2 : t * (r / ‖y - c‖) ≤ t := mul_le_of_le_one_right ht h1
  rw [push, max_eq_left (by linarith), one_smul, add_sub_cancel]

theorem push_mem (ht : t ∈ Icc (0 : ℝ) 1) (hy : ‖y - c‖ ≤ r) (hc : y ≠ c) :
    push c r t y ∈ closedBall c r := by
  have h0 : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have h1 : 1 ≤ r / ‖y - c‖ := (one_le_div h0).2 hy
  have h2 : t ≤ t * (r / ‖y - c‖) := le_mul_of_one_le_right ht.1 h1
  have h3 : ((1 - t) + t * (r / ‖y - c‖)) * ‖y - c‖ = (1 - t) * ‖y - c‖ + t * r := by
    field_simp
  rw [push, max_eq_right (by linarith), mem_closedBall, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg (by linarith), h3]
  nlinarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.2 ht.2)]

theorem norm_push_one (hy : ‖y - c‖ ≤ r) (hc : y ≠ c) : ‖push c r 1 y - c‖ = r := by
  have h0 : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have h1 : 1 ≤ r / ‖y - c‖ := (one_le_div h0).2 hy
  rw [push, max_eq_right (by simpa using h1), add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (by linarith)]
  field_simp
  ring

theorem continuousOn_push {f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => push c r (f q) q.2) (univ ×ˢ {c}ᶜ) := by
  have h : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => r / ‖q.2 - c‖) (univ ×ˢ {c}ᶜ) :=
    continuousOn_const.div (continuous_snd.sub continuous_const).norm.continuousOn fun q hq =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 hq.2)
  exact continuousOn_const.add ((continuousOn_const.sup
    ((continuousOn_const.sub hf.continuousOn).add (hf.continuousOn.mul h))).smul
      (continuous_snd.sub continuous_const).continuousOn)

/-- The double push, with `a` on the first half of the time and `b` on the second. -/
def glue (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) {Z : Type*}
    (a b : EuclideanSpace ℝ (Fin 3) → Z) (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : Z :=
  if t ≤ 1 / 2 then a (push c r (2 * t) y) else b (push c r (2 - 2 * t) y)

theorem push_mem_of_closedBall_subset {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : closedBall c r ⊆ T) (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ T) (hc : y ≠ c) :
    push c r t y ∈ T := by
  rcases le_or_gt ‖y - c‖ r with hl | hl
  · exact hT (push_mem ht hl hc)
  · rwa [push_of_le ht.1 hl.le hc]

theorem continuousOn_glue {Z : Type*} [TopologicalSpace Z] {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : closedBall c r ⊆ T) {a b : EuclideanSpace ℝ (Fin 3) → Z} (ha : ContinuousOn a T)
    (hb : ContinuousOn b T) (hab : ∀ y ∈ T, r ≤ ‖y - c‖ → a y = b y) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => glue c r a b p.1 p.2)
      (Icc 0 1 ×ˢ (T \ {c})) := by
  have ha' : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => a (push c r (2 * p.1) p.2))
      (Icc 0 (1 / 2) ×ˢ (T \ {c})) :=
    ha.comp ((continuousOn_push (f := fun p => 2 * p.1) (continuous_const.mul continuous_fst)).mono
        fun p hp => ⟨trivial, hp.2.2⟩)
      fun p hp => push_mem_of_closedBall_subset hT
        ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ hp.2.1 hp.2.2
  have hb' : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => b (push c r (2 - 2 * p.1) p.2))
      (Icc (1 / 2) 1 ×ˢ (T \ {c})) :=
    hb.comp ((continuousOn_push (f := fun p => 2 - 2 * p.1) (continuous_const.sub
        (continuous_const.mul continuous_fst))).mono fun p hp => ⟨trivial, hp.2.2⟩)
      fun p hp => push_mem_of_closedBall_subset hT
        ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩ hp.2.1 hp.2.2
  refine ContinuousOn.if ?_ (ha'.mono fun p hp => ⟨⟨hp.1.1.1, ?_⟩, hp.1.2⟩)
    (hb'.mono fun p hp => ⟨⟨?_, hp.1.1.2⟩, hp.1.2⟩)
  · rintro ⟨t, y⟩ ⟨⟨-, hy, hyc⟩, hfr⟩
    obtain rfl : t = 1 / 2 := by
      simpa using frontier_le_subset_eq continuous_fst continuous_const hfr
    norm_num
    refine hab _ (push_mem_of_closedBall_subset hT ⟨zero_le_one, le_rfl⟩ hy hyc) ?_
    rcases le_or_gt ‖y - c‖ r with hl | hl
    · rw [norm_push_one hl hyc]
    · rw [push_of_le zero_le_one hl.le hyc]
      exact hl.le
  · exact closure_minimal (fun _ hx => hx)
      (isClosed_le (f := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.1) (g := fun _ => 1 / 2)
        continuous_fst continuous_const) hp.2
  · exact closure_minimal (fun x hx => le_of_not_ge hx)
      (isClosed_le (f := fun _ => (1 / 2 : ℝ)) (g := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.1)
        continuous_const continuous_fst) hp.2

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The coordinates in the chart `e` of the field `w` at the point with coordinates `y`. -/
def coordinates (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (w : ∀ x : M, TangentSpace (𝓡 3) x) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (w (e.symm y))

/-- The tangent vector at `x` with the coordinates `w` at the point `q` of the chart `e`. -/
def vectorAt (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (q : M)
    (w : EuclideanSpace ℝ (Fin 3)) (x : M) : TangentSpace (𝓡 3) x :=
  mfderiv (𝓡 3) (𝓡 3) e.symm (e q) w

variable {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
  {w : ∀ x : M, TangentSpace (𝓡 3) x}

theorem continuousOn_coordinates [IsManifold (𝓡 3) ∞ M]
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) 1 M)
    (hw : Continuous fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M)) :
    ContinuousOn (coordinates e w) e.target := by
  have h1 : ContinuousOn (tangentMap (𝓡 3) (𝓡 3) e) (Bundle.TotalSpace.proj ⁻¹' e.source) :=
    ((contMDiffOn_of_mem_maximalAtlas he).continuousOn_tangentMapWithin le_rfl
      e.open_source.uniqueMDiffOn).congr fun p hp =>
        (tangentMapWithin_eq_tangentMap (e.open_source.uniqueMDiffWithinAt hp)
          (mdifferentiableAt_of_mem_maximalAtlas he hp)).symm
  exact (continuous_snd.comp (tangentBundleModelSpaceHomeomorph (𝓡 3)).continuous).comp_continuousOn
    (h1.comp (hw.comp_continuousOn e.continuousOn_symm) fun y hy => e.map_target hy)

theorem vectorAt_coordinates (hed : e.MDifferentiable (𝓡 3) (𝓡 3))
    (w : ∀ x : M, TangentSpace (𝓡 3) x) {q : M} (hq : q ∈ e.source) :
    vectorAt e q (coordinates e w (e q)) q = w q := by
  have := hed.symm_comp_deriv hq
  simp only [coordinates, vectorAt]
  rw [e.left_inv hq]
  exact DFunLike.congr_fun this (w q)

theorem continuousOn_vectorAt [IsManifold (𝓡 3) ∞ M] {X : Type*} [TopologicalSpace X]
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) 1 M) {f : X → M}
    {g : X → EuclideanSpace ℝ (Fin 3)} {s : Set X} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (hs : MapsTo f s e.source) :
    ContinuousOn (fun p => (⟨f p, vectorAt e (f p) (g p) (f p)⟩ : TangentBundle (𝓡 3) M)) s := by
  have h1 : ContinuousOn (tangentMap (𝓡 3) (𝓡 3) e.symm) (Bundle.TotalSpace.proj ⁻¹' e.target) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he).continuousOn_tangentMapWithin le_rfl
      e.open_target.uniqueMDiffOn).congr fun p hp =>
        (tangentMapWithin_eq_tangentMap (e.open_target.uniqueMDiffWithinAt hp)
          (mdifferentiableAt_symm_of_mem_maximalAtlas he hp)).symm
  refine (h1.comp ((tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp_continuousOn
    ((e.continuousOn.comp hf hs).prodMk hg)) fun p hp => e.map_source (hs hp)).congr fun p hp => ?_
  exact Bundle.TotalSpace.ext (e.left_inv (hs hp)).symm HEq.rfl

end BallChange

open BallChange

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {u v : ∀ x : M, TangentSpace (𝓡 3) x}

/-- **One ball.**  Two fields without zeros which agree outside a closed ball of a chart are
homologous. -/
theorem homologous_of_eqOn_compl_ball (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v) {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hr : 0 < r) (hball : closedBall c r ⊆ e.target)
    (h : ∀ q ∉ e.symm '' closedBall c r, u q = v q) : Homologous (𝓡 3) u v := by
  classical
  have he1 : e ∈ IsManifold.maximalAtlas (𝓡 3) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by decide) he
  have hed : e.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨fun x hx => (mdifferentiableAt_of_mem_maximalAtlas he1 hx).mdifferentiableWithinAt,
      fun x hx => (mdifferentiableAt_symm_of_mem_maximalAtlas he1 hx).mdifferentiableWithinAt⟩
  set B := e.symm '' closedBall c r with hBdef
  have hBsub : B ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hball hy)
  have hBcl : IsClosed B :=
    ((isCompact_closedBall c r).image_of_continuousOn (e.continuousOn_symm.mono hball)).isClosed
  let co := coordinates e
  let up := vectorAt e
  have hco : ∀ w, IsRelativeVectorField (𝓡 3) w → ContinuousOn (co w) e.target :=
    fun w hw => continuousOn_coordinates he1 hw.1
  have hcone : ∀ w, IsRelativeVectorField (𝓡 3) w → ∀ y ∈ e.target, co w y ≠ 0 :=
    fun w hw y hy h0 => hw.2.1 _ (hed.mfderiv_injective (e.map_target hy)
      (h0.trans (map_zero _).symm))
  have hback := @vectorAt_coordinates M _ _ e hed
  -- the two fields agree on the boundary sphere
  have hsph : ∀ y, ‖y - c‖ = r → co u y = co v y := by
    intro y hy
    have hyt : y ∈ e.target := hball (by rw [mem_closedBall, dist_eq_norm, hy])
    let s : ℕ → EuclideanSpace ℝ (Fin 3) := fun n => y + (1 / ((n : ℝ) + 1)) • (y - c)
    have hs : Tendsto s atTop (𝓝 y) := by
      have : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • (y - c)) atTop (𝓝 ((0 : ℝ) • (y - c))) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.smul_const _
      simpa [s] using tendsto_const_nhds.add this
    have hs' : ∀ᶠ n in atTop, s n ∈ e.target := hs.eventually (e.open_target.mem_nhds hyt)
    have hw : ∀ w, IsRelativeVectorField (𝓡 3) w →
        Tendsto (fun n => co w (s n)) atTop (𝓝 (co w y)) := fun w hw =>
      (((hco w hw).continuousAt (e.open_target.mem_nhds hyt)).tendsto).comp hs
    refine tendsto_nhds_unique ((hw u hu).congr' ?_) (hw v hv)
    filter_upwards [hs'] with n hn
    have hout : e.symm (s n) ∉ B := by
      rintro ⟨z, hz, hze⟩
      rw [e.symm.injOn (hball hz) hn hze, mem_closedBall, dist_eq_norm] at hz
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have : s n - c = (1 + 1 / ((n : ℝ) + 1)) • (y - c) := by
        simp only [s, add_smul, one_smul]
        abel
      rw [this, norm_smul, Real.norm_of_nonneg (by linarith), hy] at hz
      nlinarith
    exact congrArg (fun w => mfderiv (𝓡 3) (𝓡 3) e (e.symm (s n)) w) (h _ hout)
  have hagree : ∀ y ∈ e.target, r ≤ ‖y - c‖ → co u y = co v y := by
    intro y hy hle
    rcases hle.lt_or_eq with hl | hl
    · have hout' : e.symm y ∉ B := by
        rintro ⟨z, hz, hze⟩
        rw [e.symm.injOn (hball hz) hy hze, mem_closedBall, dist_eq_norm] at hz
        linarith
      exact congrArg (fun w => mfderiv (𝓡 3) (𝓡 3) e (e.symm y) w) (h _ hout')
    · exact hsph y hl.symm
  -- the homotopy
  let g := glue c r (co u) (co v)
  let F : ℝ → ∀ x : M, TangentSpace (𝓡 3) x := fun t q =>
    if q ∈ e.source then up q (g t (e q)) q else u q
  have hg0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ e.target, y ≠ c → g t y ≠ 0 := by
    intro t ht y hy hyc
    simp only [g, glue]
    split_ifs with ht'
    · exact hcone u hu _ (push_mem_of_closedBall_subset hball
        ⟨by linarith [ht.1], by linarith⟩ hy hyc)
    · exact hcone v hv _ (push_mem_of_closedBall_subset hball
        ⟨by linarith [ht.2], by linarith⟩ hy hyc)
  have hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∉ B, F t q = u q := by
    intro t ht q hq
    by_cases hqs : q ∈ e.source
    · have hlt : r < ‖e q - c‖ := by
        by_contra hle
        exact hq ⟨e q, by rwa [mem_closedBall, dist_eq_norm, ← not_lt], e.left_inv hqs⟩
      have hqc : e q ≠ c := by
        intro h0
        simp [h0] at hlt
        linarith
      simp only [F, up, co, if_pos hqs, g, glue]
      split_ifs with ht'
      · rw [push_of_le (by linarith [ht.1]) hlt.le hqc, hback u hqs]
      · rw [push_of_le (by linarith [ht.2]) hlt.le hqc, hback v hqs, h q hq]
    · simp [F, hqs]
  have hx0 : ∀ q ∈ e.source, q ≠ e.symm c → e q ≠ c := fun q hq hne h0 =>
    hne (by rw [← h0, e.left_inv hq])
  have hgc := continuousOn_glue hball (hco u hu) (hco v hv) hagree
  have hsrc : ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) M))
      (Icc 0 1 ×ˢ (e.source \ {e.symm c})) := by
    have h2 : ContinuousOn (fun p : ℝ × M => e p.2) (Icc 0 1 ×ˢ (e.source \ {e.symm c})) :=
      e.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2.1
    have h3 : ContinuousOn (fun p : ℝ × M => g p.1 (e p.2)) (Icc 0 1 ×ˢ (e.source \ {e.symm c})) :=
      hgc.comp (continuous_fst.continuousOn.prodMk h2) fun p hp =>
        ⟨hp.1, e.map_source hp.2.1, hx0 _ hp.2.1 hp.2.2⟩
    exact (continuousOn_vectorAt he1 continuous_snd.continuousOn h3 fun p hp => hp.2.1).congr
      fun p hp => congrArg (Bundle.TotalSpace.mk p.2) (if_pos hp.2.1)
  refine homologous_of_homotopy_off_point hu hv (e.symm c) (F := F) ?_ ?_ ?_
  · rintro ⟨t, q⟩ ⟨ht, hq⟩
    by_cases hqs : q ∈ e.source
    · refine (hsrc _ ⟨ht, hqs, hq⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((e.open_source.preimage continuous_snd).mem_nhds (show (t, q).2 ∈ e.source from hqs))]
        with p hp hp' using ⟨hp.1, hp', hp.2⟩
    · have hqB : q ∉ B := fun hb => hqs (hBsub hb)
      have hc0 : ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) M))
          (Icc 0 1 ×ˢ Bᶜ) :=
        (hu.1.comp continuous_snd).continuousOn.congr fun p hp =>
          congrArg (Bundle.TotalSpace.mk p.2) (hout _ hp.1 _ hp.2)
      refine (hc0 _ ⟨ht, hqB⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hBcl.isOpen_compl.preimage continuous_snd).mem_nhds (show (t, q).2 ∈ Bᶜ from hqB))]
        with p hp hp' using ⟨hp.1, hp'⟩
  · intro t ht q hq
    by_cases hqs : q ∈ e.source
    · simp only [F, if_pos hqs]
      exact fun h0 => hg0 t ht _ (e.map_source hqs) (hx0 q hqs hq)
        (hed.symm.mfderiv_injective (e.map_source hqs) (h0.trans (map_zero _).symm))
    · simpa [F, hqs] using hu.2.1 q
  · intro q hq
    by_cases hqs : q ∈ e.source
    · simp only [F, g, glue, up, co, if_pos hqs]
      norm_num
      exact ⟨by rw [push_zero]; exact hback u hqs, by rw [push_zero]; exact hback v hqs⟩
    · have hqB : q ∉ B := fun hb => hqs (hBsub hb)
      exact ⟨by simp [F, hqs], by simpa [F, hqs] using h q hqB⟩

/-- **Finitely many balls.**  Two fields without zeros which agree outside finitely many disjoint
closed balls of charts are homologous. -/
theorem homologous_of_eqOn_compl_balls (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v) {ι : Type*} [Finite ι] (B : ι → Set M)
    (hB : ∀ k, ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
      0 < r ∧ closedBall c r ⊆ e.target ∧ B k = e.symm '' closedBall c r)
    (hd : Pairwise fun k l => Disjoint (B k) (B l))
    (h : ∀ q ∉ ⋃ k, B k, u q = v q) : Homologous (𝓡 3) u v := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hcl : ∀ k, IsClosed (B k) := fun k => by
    obtain ⟨e, -, c, r, -, hsub, hk⟩ := hB k
    exact hk ▸ ((isCompact_closedBall c r).image_of_continuousOn
      (e.continuousOn_symm.mono hsub)).isClosed
  let W : Finset ι → ∀ x : M, TangentSpace (𝓡 3) x := fun s q =>
    if q ∈ ⋃ k ∈ s, B k then v q else u q
  have hWu : ∀ (s : Finset ι) (q : M), q ∉ ⋃ k ∈ s, B k → W s q = u q := fun s q hq => if_neg hq
  have hWv : ∀ (s : Finset ι) (q : M), (∀ k ∉ s, q ∉ B k) → W s q = v q := by
    intro s q hq
    by_cases hs : q ∈ ⋃ k ∈ s, B k
    · exact if_pos hs
    · rw [hWu s q hs]
      refine h q fun hm => ?_
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      by_cases hks : k ∈ s
      · exact hs (mem_iUnion₂.2 ⟨k, hks, hk⟩)
      · exact hq k hks hk
  have hrel : ∀ s : Finset ι, IsRelativeVectorField (𝓡 3) (W s) := by
    intro s
    refine ⟨continuous_iff_continuousAt.2 fun q => ?_, fun q => ?_, fun q hq => ?_⟩
    · by_cases hs : q ∈ ⋃ k ∈ s, B k
      · obtain ⟨k, hk, hqk⟩ := mem_iUnion₂.1 hs
        have hopen : ∀ l ∉ s, ∀ᶠ p in 𝓝 q, p ∉ B l := fun l hl =>
          (hcl l).isOpen_compl.mem_nhds fun hql =>
            Set.disjoint_left.1 (hd (show k ≠ l from fun e => hl (e ▸ hk))) hqk hql
        have hev : ∀ᶠ p in 𝓝 q, ∀ l ∉ s, p ∉ B l := by
          refine eventually_all.2 fun l => ?_
          by_cases hl : l ∈ s
          · exact Eventually.of_forall fun p hl' => absurd hl hl'
          · filter_upwards [hopen l hl] with p hp _ using hp
        refine hv.1.continuousAt.congr ?_
        filter_upwards [hev] with p hp
        exact congrArg (Bundle.TotalSpace.mk p) (hWv s p hp).symm
      · refine hu.1.continuousAt.congr ?_
        filter_upwards [(isClosed_biUnion_finset fun k _ => hcl k).isOpen_compl.mem_nhds hs]
          with p hp
        exact congrArg (Bundle.TotalSpace.mk p) (hWu s p hp).symm
    · simp only [W]
      split_ifs
      exacts [hv.2.1 q, hu.2.1 q]
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
      exact absurd hq (notMem_empty q)
  have key : ∀ s : Finset ι, Homologous (𝓡 3) u (W s) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have : W ∅ = u := funext fun q => hWu ∅ q (by simp)
      rw [this]
      exact Homologous.of_isRelativeVectorField hu
    | insert a s ha ih =>
      obtain ⟨e, he, c, r, hr, hsub, hk⟩ := hB a
      refine ih.trans (homologous_of_eqOn_compl_ball (hrel s) (hrel _) he hr hsub fun q hq => ?_)
      rw [← hk] at hq
      simp only [W, Finset.set_biUnion_insert, mem_union, hq, false_or]
  have : W Finset.univ = v := funext fun q => hWv _ q fun k hk => absurd (Finset.mem_univ k) hk
  exact this ▸ key Finset.univ

end SmoothEulerStructure
