/-
Positive frames of a thickened oriented surface, in coordinates.
-/
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc
import Canon.Other.Proofs.Skein.Stated.Tangle
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Positive frames of a thickened oriented surface

A frame of three vectors at a point of `F × ℝ`, each given by the coordinates of the chart of the
point, has a signed volume: the determinant times the sign of the orientation of `F` in that
chart.  Being positive is linear in each vector and is an open condition on continuous frame
fields, so along a connected parameter space a frame field without zero volume keeps its sign.

## Main definitions and results

* `Skein.MarkedBridge.vol`: the signed volume.
* `Skein.MarkedBridge.eventually_vol_pos`: positivity is open.
* `Skein.MarkedBridge.forall_vol_pos_of_isPreconnected`: the sign is constant on connected sets.
-/

noncomputable section

open Set Filter Module Canon
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- The vectors of a thickened surface, in the coordinates of a chart. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 2) × ℝ

/-- The determinant of three vectors of `ℝ² × ℝ`, the height being the last coordinate. -/
def det3 (a b c : Vec3) : ℝ :=
  a.2 * SmoothDisc.cross b.1 c.1 - b.2 * SmoothDisc.cross a.1 c.1 + c.2 * SmoothDisc.cross a.1 b.1

theorem det3_add_left (a a' b c : Vec3) : det3 (a + a') b c = det3 a b c + det3 a' b c := by
  simp [det3, SmoothDisc.cross]; ring

theorem det3_smul_left (r : ℝ) (a b c : Vec3) : det3 (r • a) b c = r * det3 a b c := by
  simp [det3, SmoothDisc.cross]; ring

theorem det3_swap_left (a b c : Vec3) : det3 b a c = -det3 a b c := by
  simp [det3, SmoothDisc.cross]; ring

theorem det3_swap_right (a b c : Vec3) : det3 a c b = -det3 a b c := by
  simp [det3, SmoothDisc.cross]; ring

theorem det3_self_left (a c : Vec3) : det3 a a c = 0 := by
  unfold det3 SmoothDisc.cross; ring

/-- The determinant with the upward vector last. -/
theorem det3_up (a b : Vec3) (c : ℝ) :
    det3 a b (0, c) = c * SmoothDisc.cross a.1 b.1 := by
  simp [det3, SmoothDisc.cross]

/-- A frame with nonzero determinant is independent. -/
theorem linearIndependent_of_det3_ne_zero {a b c : Vec3} (h : det3 a b c ≠ 0) :
    LinearIndependent ℝ ![a, b, c] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
  have e1 : g 0 * det3 a b c = 0 := by
    have := congrArg (fun v => det3 v b c) hg
    simp [det3, SmoothDisc.cross, -mul_eq_zero] at this ⊢
    linear_combination this
  have e2 : g 1 * det3 a b c = 0 := by
    have := congrArg (fun v => det3 a v c) hg
    simp [det3, SmoothDisc.cross, -mul_eq_zero] at this ⊢
    linear_combination this
  have e3 : g 2 * det3 a b c = 0 := by
    have := congrArg (fun v => det3 a b v) hg
    simp [det3, SmoothDisc.cross, -mul_eq_zero] at this ⊢
    linear_combination this
  intro i
  fin_cases i
  exacts [(mul_eq_zero.1 e1).resolve_right h, (mul_eq_zero.1 e2).resolve_right h,
    (mul_eq_zero.1 e3).resolve_right h]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] (o : ManifoldOrientation (𝓡∂ 2) F)

/-- The standard frame of the plane, indexed by the dimension. -/
def stdFrame : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) :=
  fun i => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)

open Classical in
/-- The sign of an orientation in the chart at a point. -/
def chartSign (x : F) : ℝ :=
  if IsPositiveFrame (o.orient x) stdFrame then 1 else -1

/-- The signed volume of a frame at a point of the thickened surface. -/
def vol (x : F) (a b c : Vec3) : ℝ := chartSign o x * det3 a b c

theorem chartSign_mul_self (x : F) : chartSign o x * chartSign o x = 1 := by
  unfold chartSign
  split_ifs <;> norm_num

theorem chartSign_ne_zero (x : F) : chartSign o x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (chartSign_mul_self o x)

/-- A linear map of the plane between orientations has a determinant with the sign of their
product in the charts. -/
theorem chartSign_mul_det_pos {x y : F}
    (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : PreservesOrientation T (o.orient x) (o.orient y)) :
    0 < chartSign o x * chartSign o y * LinearMap.det T := by
  classical
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) with hb_def
  have hb : ⇑b = stdFrame := by
    funext i
    simp [hb_def, stdFrame]
  unfold chartSign
  revert h
  generalize o.orient x = ox
  generalize o.orient y = oy
  intro h
  induction ox using Module.Ray.ind with | h f hf =>
  induction oy using Module.Ray.ind with | h g hg =>
  rw [preservesOrientation_rayOfNeZero_iff hf hg rfl b] at h
  have hg' : g (frameMap T rfl b) = LinearMap.det T * g b := by
    rw [show frameMap T rfl b = T ∘ b from rfl]
    conv_lhs => rw [g.eq_smul_basis_det b]
    simp [Basis.det_comp, b.det_self, mul_comm]
  rw [hg'] at h
  simp only [isPositiveFrame_rayOfNeZero, ← hb]
  split_ifs with h1 h2 h2 <;>
    rcases lt_or_ge 0 (LinearMap.det T) with h3 | h3
  all_goals first
    | linarith
    | (exfalso; have := le_of_not_gt ‹¬0 < f b›; have := le_of_not_gt ‹¬0 < g b›
       nlinarith [mul_nonneg_of_nonpos_of_nonpos h3 ‹g b ≤ 0›])
    | (exfalso; have := le_of_not_gt ‹¬0 < f b›
       nlinarith [mul_nonneg (le_of_lt h3) (le_of_lt ‹0 < g b›)])
    | (exfalso; have := le_of_not_gt ‹¬0 < g b›
       nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt h3) ‹g b ≤ 0›])
    | (exfalso; nlinarith [mul_nonpos_of_nonpos_of_nonneg h3 (le_of_lt ‹0 < g b›)])
    | (rcases h3.lt_or_eq with h4 | h4
       · linarith
       · rw [h4] at h; simp at h)

theorem vol_add_right (x : F) (a b c c' : Vec3) :
    vol o x a b (c + c') = vol o x a b c + vol o x a b c' := by
  simp [vol, det3, SmoothDisc.cross]; ring

theorem vol_smul_right (x : F) (r : ℝ) (a b c : Vec3) :
    vol o x a b (r • c) = r * vol o x a b c := by
  simp [vol, det3, SmoothDisc.cross]; ring

theorem vol_add_middle (x : F) (a b b' c : Vec3) :
    vol o x a (b + b') c = vol o x a b c + vol o x a b' c := by
  simp [vol, det3, SmoothDisc.cross]; ring

theorem vol_smul_middle (x : F) (r : ℝ) (a b c : Vec3) :
    vol o x a (r • b) c = r * vol o x a b c := by
  simp [vol, det3, SmoothDisc.cross]; ring

/-- A frame of nonzero volume is independent. -/
theorem linearIndependent_of_vol_ne_zero {x : F} {a b c : Vec3} (h : vol o x a b c ≠ 0) :
    LinearIndependent ℝ ![a, b, c] :=
  linearIndependent_of_det3_ne_zero (right_ne_zero_of_mul h)

/-! ### Continuity -/

section Continuity

variable {X : Type*} [TopologicalSpace X] {s : Set X} {z : X}

/-- The coordinates of a continuous field in a fixed chart depend continuously on the
parameter. -/
theorem continuousWithinAt_coord {A : X → Canon.Skein.FramedPoint F}
    (hA : ContinuousWithinAt A s z) :
    ContinuousWithinAt (fun q => (tangentCoordChange (𝓡∂ 2) (A q).proj.1 (A z).proj.1
      (A q).proj.1 (A q).2.1, (A q).2.2)) s z := by
  have h1 : Continuous fun p : Canon.Skein.FramedPoint F =>
      (equivTangentBundleProd (𝓡∂ 2) F 𝓘(ℝ) ℝ p) :=
    (contMDiff_equivTangentBundleProd (n := 0)).continuous
  set a : TangentBundle (𝓡∂ 2) F := ⟨(A z).proj.1, (A z).2.1⟩
  have h2 : ContinuousWithinAt (fun q => (⟨(A q).proj.1, (A q).2.1⟩ : TangentBundle (𝓡∂ 2) F))
      s z := (continuous_fst.comp h1).continuousAt.comp_continuousWithinAt hA
  have h3 : ContinuousWithinAt (fun q => (⟨(A q).proj.2, (A q).2.2⟩ : TangentBundle 𝓘(ℝ) ℝ))
      s z := (continuous_snd.comp h1).continuousAt.comp_continuousWithinAt hA
  have h4 := (FiberBundle.continuousWithinAt_totalSpace (EuclideanSpace ℝ (Fin 2)) _).1 h2
  refine ContinuousWithinAt.prodMk ?_ ?_
  · simpa [TangentBundle.trivializationAt_apply, tangentCoordChange_def] using h4.2
  · exact (continuous_snd.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous).continuousAt.comp_continuousWithinAt h3

/-- The volume of continuous fields, multiplied by a positive factor, is continuous. -/
theorem exists_continuousWithinAt_vol {A B C : X → Canon.Skein.FramedPoint F}
    (hA : ContinuousWithinAt A s z) (hB : ContinuousWithinAt B s z)
    (hC : ContinuousWithinAt C s z) (hAB : ∀ q ∈ insert z s, (B q).proj.1 = (A q).proj.1)
    (hAC : ∀ q ∈ insert z s, (C q).proj.1 = (A q).proj.1) :
    ∃ g : X → ℝ, ContinuousWithinAt g s z ∧
      g z = vol o (A z).proj.1 (A z).vector (B z).vector (C z).vector ∧
      ∀ᶠ q in 𝓝[s] z, ∃ r > 0, g q = r * vol o (A q).proj.1 (A q).vector (B q).vector
        (C q).vector := by
  set T : X → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun q =>
    tangentCoordChange (𝓡∂ 2) (A q).proj.1 (A z).proj.1 (A q).proj.1 with hT
  set co : (X → Canon.Skein.FramedPoint F) → X → Vec3 := fun D q => (T q (D q).2.1, (D q).2.2)
  have hco : ∀ D, ContinuousWithinAt D s z → (∀ q ∈ insert z s, (D q).proj.1 = (A q).proj.1) →
      ContinuousWithinAt (co D) s z := by
    intro D hD he
    refine (continuousWithinAt_coord hD).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      simp only [co, hT, he q (mem_insert_of_mem _ hq), he z (mem_insert _ _)]
    · simp only [co, hT, he z (mem_insert _ _)]
  refine ⟨fun q => chartSign o (A z).proj.1 * det3 (co A q) (co B q) (co C q), ?_, ?_, ?_⟩
  · refine continuousWithinAt_const.mul ?_
    have hd : Continuous fun p : Vec3 × Vec3 × Vec3 => det3 p.1 p.2.1 p.2.2 := by
      unfold det3 SmoothDisc.cross
      fun_prop
    exact hd.continuousAt.comp_continuousWithinAt
      ((hco A hA fun _ _ => rfl).prodMk ((hco B hB hAB).prodMk (hco C hC hAC)))
  · have e : ∀ v, T z v = v := fun v =>
      tangentCoordChange_self (I := 𝓡∂ 2) (mem_extChartAt_source (A z).proj.1)
    simp only [co, e, vol]
    rfl
  · have hc : ContinuousWithinAt (fun q => (A q).proj.1) s z :=
      (continuous_fst.comp (FiberBundle.continuous_proj _ _)).continuousAt.comp_continuousWithinAt
        hA
    filter_upwards [hc.eventually (o.eventually_preserves (A z).proj.1)] with q hq
    have hpos := chartSign_mul_det_pos o (T q).toLinearMap hq
    refine ⟨chartSign o (A q).proj.1 * chartSign o (A z).proj.1 *
      LinearMap.det (T q).toLinearMap, hpos, ?_⟩
    have hd : det3 (co A q) (co B q) (co C q) = LinearMap.det (T q).toLinearMap *
        det3 (A q).vector (B q).vector (C q).vector := by
      simp only [det3, co]
      rw [← ContinuousLinearMap.coe_coe, SmoothDisc.cross_map, SmoothDisc.cross_map,
        SmoothDisc.cross_map]
      simp only [Canon.Skein.FramedPoint.vector]
      ring
    rw [hd, vol]
    linear_combination (- chartSign o (A z).proj.1 * LinearMap.det (T q).toLinearMap *
      det3 (A q).vector (B q).vector (C q).vector) * chartSign_mul_self o (A q).proj.1

/-- Positive volume is an open condition on continuous fields of frames. -/
theorem eventually_vol_pos {A B C : X → Canon.Skein.FramedPoint F}
    (hA : ContinuousWithinAt A s z) (hB : ContinuousWithinAt B s z)
    (hC : ContinuousWithinAt C s z) (hAB : ∀ q ∈ insert z s, (B q).proj.1 = (A q).proj.1)
    (hAC : ∀ q ∈ insert z s, (C q).proj.1 = (A q).proj.1)
    (h : 0 < vol o (A z).proj.1 (A z).vector (B z).vector (C z).vector) :
    ∀ᶠ q in 𝓝[s] z, 0 < vol o (A q).proj.1 (A q).vector (B q).vector (C q).vector := by
  obtain ⟨g, hg, hz, he⟩ := exists_continuousWithinAt_vol o hA hB hC hAB hAC
  filter_upwards [hg.eventually (lt_mem_nhds (hz ▸ h)), he] with q hq ⟨r, hr, e⟩
  exact (pos_iff_pos_of_mul_pos (e ▸ hq)).1 hr

/-- On a connected parameter set a field of frames without zero volume keeps its sign. -/
theorem forall_vol_pos_of_isPreconnected {A B C : X → Canon.Skein.FramedPoint F}
    (hs : IsPreconnected s) (hA : ContinuousOn A s) (hB : ContinuousOn B s) (hC : ContinuousOn C s)
    (hAB : ∀ q ∈ s, (B q).proj.1 = (A q).proj.1) (hAC : ∀ q ∈ s, (C q).proj.1 = (A q).proj.1)
    (hne : ∀ q ∈ s, vol o (A q).proj.1 (A q).vector (B q).vector (C q).vector ≠ 0)
    (hz : z ∈ s) (hpos : 0 < vol o (A z).proj.1 (A z).vector (B z).vector (C z).vector) :
    ∀ q ∈ s, 0 < vol o (A q).proj.1 (A q).vector (B q).vector (C q).vector := by
  have := Subtype.preconnectedSpace hs
  set v : X → ℝ := fun q => vol o (A q).proj.1 (A q).vector (B q).vector (C q).vector with hv
  have key : IsClopen {q : s | 0 < v q} := by
    have hcon : ∀ q : s, ∀ᶠ p in 𝓝[s] (q : X), (0 < v q → 0 < v p) ∧ (v q < 0 → v p < 0) := by
      intro q
      obtain ⟨g, hg, hgz, he⟩ := exists_continuousWithinAt_vol o (hA q q.2) (hB q q.2) (hC q q.2)
        (fun p hp => hAB p (insert_subset q.2 subset_rfl hp))
        (fun p hp => hAC p (insert_subset q.2 subset_rfl hp))
      rcases lt_trichotomy (v q) 0 with hq | hq | hq
      · filter_upwards [hg.eventually (gt_mem_nhds (hgz.trans_lt hq)), he] with p hp ⟨r, hr, e⟩
        exact ⟨fun h => absurd h hq.not_gt, fun _ => neg_of_mul_neg_right (e ▸ hp) hr.le⟩
      · exact absurd hq (hne q q.2)
      · filter_upwards [hg.eventually (lt_mem_nhds (hq.trans_eq hgz.symm)), he] with p hp ⟨r, hr, e⟩
        exact ⟨fun _ => (pos_iff_pos_of_mul_pos (e ▸ hp)).1 hr, fun h => absurd h hq.not_gt⟩
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_eventually]
      intro q hq
      rw [nhds_subtype_eq_comap_nhdsWithin, eventually_comap]
      filter_upwards [hcon q] with p hp r hr
      subst hr
      exact fun h => lt_asymm h (hp.2 ((hne q q.2).lt_or_gt.resolve_right hq))
    · rw [isOpen_iff_eventually]
      intro q hq
      rw [nhds_subtype_eq_comap_nhdsWithin, eventually_comap]
      filter_upwards [hcon q] with p hp r hr
      subst hr
      exact hp.1 hq
  have h' := key.eq_univ ⟨⟨z, hz⟩, hpos⟩
  exact fun q hq => (h'.ge (mem_univ (⟨q, hq⟩ : s)) : _)

end Continuity

end Skein.MarkedBridge
