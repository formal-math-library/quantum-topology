/-
Homotopies of fields off finitely many points, and maps to four-space off a ray.
-/
import Canon.Lemmas.EulerStructure.BallChange
import Canon.Lemmas.Manifold.TangentSection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.UrysohnsLemma

/-!
# Homotopies off finitely many points

Two fields without zeros of a closed three-manifold that are homotopic, through fields without
zeros, off a finite set are homologous: small balls about the points are left alone.  A continuous
map without zeros from such a manifold to `ℝ × ℝ³` is homotopic to the constant `(1, 0)` through
maps whose zeros lie in a finite set: it is near a smooth map, which by Sard's theorem meets some
line through the origin in finitely many points.

## Main results

* `FloerAnalysis.SpinClass.homologous_of_homotopy_off_finite`
* `FloerAnalysis.SpinClass.exists_homotopy_one_off_finite`
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric MeasureTheory SmoothEulerStructure

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Homotopic off a finite set, hence homologous. -/
theorem homologous_of_homotopy_off_finite {u v : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : IsRelativeVectorField (𝓡 3) u) (hv : IsRelativeVectorField (𝓡 3) v) {F : Set M}
    (hF : F.Finite) {H : ℝ → ∀ x : M, TangentSpace (𝓡 3) x}
    (hH : ContinuousOn (fun p : ℝ × M => (⟨p.2, H p.1 p.2⟩ : TangentBundle (𝓡 3) M))
      (Icc 0 1 ×ˢ Fᶜ))
    (hH0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ F, H t x ≠ 0)
    (hH01 : ∀ x ∉ F, H 0 x = u x ∧ H 1 x = v x) :
    Homologous (𝓡 3) u v := by
  classical
  obtain ⟨U, hU, hUd⟩ := hF.t2_separation
  have hball : ∀ x : F, ∃ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (r : ℝ),
      e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧ (x : M) ∈ e.source ∧ 0 < r ∧
        closedBall (e x) r ⊆ e.target ∩ e.symm ⁻¹' U x := fun x => by
    set e := chartAt (EuclideanSpace ℝ (Fin 3)) (x : M)
    have hx : (x : M) ∈ e.source := mem_chart_source _ _
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 ((e.isOpen_inter_preimage_symm
      (hU x).2).mem_nhds ⟨e.map_source hx, by
        rw [mem_preimage, e.left_inv hx]; exact (hU x).1⟩)
    exact ⟨e, r, IsManifold.chart_mem_maximalAtlas _, hx, hr, hsub⟩
  choose e r he hxe hr hsub using hball
  set B : F → Set M := fun x => (e x).symm '' closedBall (e x x) (r x)
  set O : Set M := ⋃ x : F, (e x).symm '' ball (e x x) (r x) with hO
  have hbt : ∀ x : F, closedBall (e x x) (r x) ⊆ (e x).target := fun x =>
    (hsub x).trans inter_subset_left
  have hOo : IsOpen O := isOpen_iUnion fun x =>
    (e x).isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans (hbt x))
  set K : Set M := ⋃ x : F, (e x).symm '' closedBall (e x x) (r x / 2) with hK
  have := hF.to_subtype
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun x =>
    ((isCompact_closedBall _ _).image_of_continuousOn ((e x).continuousOn_symm.mono
      ((closedBall_subset_closedBall (by linarith [hr x])).trans (hbt x)))).isClosed
  have hKO : K ⊆ O := iUnion_mono fun x =>
    image_mono (closedBall_subset_ball (by linarith [hr x]))
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := exists_continuous_zero_one_of_isClosed hKc hOo.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKO)
  have hFK : F ⊆ interior K := fun x hx => by
    refine interior_maximal (t := (e ⟨x, hx⟩).symm '' ball (e ⟨x, hx⟩ x) (r ⟨x, hx⟩ / 2))
      ((image_mono ball_subset_closedBall).trans (subset_iUnion_of_subset ⟨x, hx⟩ subset_rfl))
      ((e _).isOpen_image_symm_of_subset_target isOpen_ball ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith [hr ⟨x, hx⟩]))).trans (hbt _)))
      ⟨_, mem_ball_self (by linarith [hr ⟨x, hx⟩]), (e ⟨x, hx⟩).left_inv (hxe ⟨x, hx⟩)⟩
  -- the field `u` moved by the homotopy, except near the points
  let G : ℝ → ∀ x : M, TangentSpace (𝓡 3) x := fun t x =>
    if x ∈ F then u x else H (t * φ x) x
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : M, t * φ x ∈ Icc (0 : ℝ) 1 := fun t ht x =>
    ⟨mul_nonneg ht.1 (hφ x).1, mul_le_one₀ ht.2 (hφ x).1 (hφ x).2⟩
  have hGu : ∀ t : ℝ, ∀ x ∈ K, G t x = u x := fun t x hx => by
    simp only [G]
    split_ifs with hxF
    · rfl
    · rw [hφ0 hx, Pi.zero_apply, mul_zero, (hH01 x hxF).1]
  have hGc : ContinuousOn (fun p : ℝ × M => (⟨p.2, G p.1 p.2⟩ : TangentBundle (𝓡 3) M))
      (Icc 0 1 ×ˢ univ) := by
    have hcov : (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) =
        Icc 0 1 ×ˢ K ∪ Icc 0 1 ×ˢ (interior K)ᶜ := by
      rw [← prod_union]
      congr 1
      exact (eq_univ_of_forall fun x => (em (x ∈ interior K)).elim
        (fun h => Or.inl (interior_subset h)) Or.inr).symm
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod hKc)
      (isClosed_Icc.prod isOpen_interior.isClosed_compl)
    · exact (hu.1.comp continuous_snd).continuousOn.congr fun p hp =>
        congrArg (Bundle.TotalSpace.mk p.2) (hGu p.1 p.2 hp.2)
    · refine (hH.comp (f := fun p : ℝ × M => (p.1 * φ p.2, p.2)) (by fun_prop)
        fun p hp => ⟨hmem p.1 hp.1 p.2, fun hpF => hp.2 (hFK hpF)⟩).congr fun p hp => ?_
      exact congrArg (Bundle.TotalSpace.mk p.2) (if_neg fun hpF => hp.2 (hFK hpF))
  have hG0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, G t x ≠ 0 := fun t ht x => by
    simp only [G]
    split_ifs with hxF
    exacts [hu.2.1 x, hH0 _ (hmem t ht x) x hxF]
  have hbd : ∀ x : M, x ∉ (𝓡 3).boundary M := fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact notMem_empty x hx
  have hG1 : IsRelativeVectorField (𝓡 3) (G 1) :=
    ⟨hGc.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨by simp, trivial⟩,
      hG0 1 (by simp), fun x hx => absurd hx (hbd x)⟩
  have h1 : Homologous (𝓡 3) u (G 1) := fun x =>
    ⟨G, hGc.mono (prod_mono subset_rfl (subset_univ _)),
      fun t ht y _ => ⟨hG0 t ht y, fun hy => absurd hy (hbd y)⟩, fun y _ => ⟨by
        simp only [G]
        split_ifs with hyF
        · rfl
        · rw [zero_mul, (hH01 y hyF).1], rfl⟩⟩
  refine h1.trans (homologous_of_eqOn_compl_balls hG1 hv B
    (fun x => ⟨e x, he x, e x x, r x, hr x, hbt x, rfl⟩) (fun x y hxy => ?_) fun q hq => ?_)
  · refine disjoint_left.2 fun q hqx hqy => ?_
    obtain ⟨a, ha, rfl⟩ := hqx
    obtain ⟨b, hb, hba⟩ := hqy
    exact disjoint_left.1 (hUd x.2 y.2 fun h => hxy (Subtype.ext h)) (hsub x ha).2
      (hba ▸ (hsub y hb).2)
  · have hqO : q ∉ O := fun h => hq (iUnion_mono (fun x => image_mono ball_subset_closedBall) h)
    have hqF : q ∉ F := fun h => hqO (hKO (interior_subset (hFK h)))
    simp only [G, if_neg hqF, hφ1 hqO, Pi.one_apply, mul_one]
    exact (hH01 q hqF).2

/-- A map without zeros to `ℝ × ℝ³` is homotopic to `(1, 0)` through maps which vanish at most at
finitely many points. -/
theorem exists_homotopy_one_off_finite {G : M → ℝ × EuclideanSpace ℝ (Fin 3)} (hG : Continuous G)
    (hG0 : ∀ x, G x ≠ 0) :
    ∃ (F : Set M) (H : ℝ → M → ℝ × EuclideanSpace ℝ (Fin 3)), F.Finite ∧
      Continuous (fun p : ℝ × M => H p.1 p.2) ∧
      (∀ x, H 0 x = G x ∧ H 1 x = (1, 0)) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ F, H t x ≠ 0 := by
  obtain ⟨P, hP, -⟩ := Continuous.exists_contMDiff_approx (𝓡 3) ⊤ hG hG.norm
    fun x => norm_pos_iff.2 (hG0 x)
  have hGP : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (1 - t) • G x + t • P x ≠ 0 := fun t ht x h => by
    have h1 : G x = t • (G x - P x) := by
      rw [smul_sub, eq_sub_iff_add_eq, ← sub_eq_zero]
      refine Eq.trans ?_ h
      module
    have h2 := hP x
    rw [dist_eq_norm, norm_sub_rev] at h2
    have h3 : ‖G x‖ ≤ ‖G x - P x‖ := by
      conv_lhs => rw [h1, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    linarith
  have hP0 : ∀ x, P x ≠ 0 := fun x h => hGP 1 (by simp) x (by simp [h])
  have hP1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ P := P.contMDiff
  -- a line through `(1, y)` which the smooth map meets in finitely many points
  set π : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => p.1⁻¹ • p.2
  set q : M → EuclideanSpace ℝ (Fin 3) := fun x => π (P x)
  have hqd : ∀ (x₀ : M), ∀ y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).target,
      (P ((chartAt (EuclideanSpace ℝ (Fin 3)) x₀).symm y)).1 ≠ 0 →
        ContDiffAt ℝ 1 (fun y => q ((chartAt (EuclideanSpace ℝ (Fin 3)) x₀).symm y)) y := by
    intro x₀ y hy hne
    have hc : ContDiffAt ℝ 1
        (fun y => P ((chartAt (EuclideanSpace ℝ (Fin 3)) x₀).symm y)) y :=
      contMDiffAt_iff_contDiffAt.1 (((hP1.of_le (by simp)) _).comp y
        ((contMDiffOn_chart_symm (x := x₀)).contMDiffAt
          ((chartAt _ x₀).open_target.mem_nhds hy) |>.of_le le_rfl))
    exact (hc.fst.inv hne).smul hc.snd
  have hnull : ∀ x₀ : M, volume ((fun y => q ((chartAt (EuclideanSpace ℝ (Fin 3)) x₀).symm y)) ''
      {y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).target |
        (P ((chartAt (EuclideanSpace ℝ (Fin 3)) x₀).symm y)).1 ≠ 0 ∧
          (fderiv ℝ (fun y => q ((chartAt (EuclideanSpace ℝ (Fin 3)) x₀).symm y)) y).det = 0}) = 0 :=
    fun x₀ => addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun y hy => ((hqd x₀ y hy.1 hy.2.1).differentiableAt one_ne_zero).hasFDerivAt
        |>.hasFDerivWithinAt) fun y hy => hy.2.2
  obtain ⟨s, hs⟩ := (isCompact_univ (X := M)).elim_finite_subcover
    (fun x : M => (chartAt (EuclideanSpace ℝ (Fin 3)) x).source) (fun x => (chartAt _ x).open_source)
    fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
  obtain ⟨c, hc⟩ := Filter.nonempty_of_mem ((compl_mem_ae_iff (μ := volume)).2
    ((measure_biUnion_null_iff s.countable_toSet).2 fun x₀ _ => hnull x₀))
  have hval : ∀ x, (∃ l : ℝ, P x = l • ((1 : ℝ), c)) → (P x).1 ≠ 0 ∧ q x = c := by
    rintro x ⟨l, hl⟩
    have hl0 : l ≠ 0 := fun h0 => hP0 x (by rw [hl, h0, zero_smul])
    simp [q, π, hl, hl0]
  set F : Set M := {x | ∃ l : ℝ, P x = l • ((1 : ℝ), c)} with hFdef
  have hFc : IsClosed F := by
    have e : F = {x | (P x).2 = (P x).1 • c} := by
      ext x
      refine ⟨fun ⟨l, hl⟩ => ?_, fun h => ⟨(P x).1, Prod.ext (by simp) (by simpa using h)⟩⟩
      show (P x).2 = (P x).1 • c
      simp [hl]
    rw [e]
    exact isClosed_eq P.contMDiff.continuous.snd (P.contMDiff.continuous.fst.smul continuous_const)
  have hiso : ∀ x ∈ F, ∃ V ∈ 𝓝 x, V ∩ F ⊆ {x} := by
    intro x hx
    obtain ⟨x₀, hx₀s, hx₀⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    set e := chartAt (EuclideanSpace ℝ (Fin 3)) x₀
    have hxe := e.map_source hx₀
    have hne : (P (e.symm (e x))).1 ≠ 0 := by rw [e.left_inv hx₀]; exact (hval x hx).1
    have hd := hqd x₀ (e x) hxe hne
    have hdet : (fderiv ℝ (fun y => q (e.symm y)) (e x)).det ≠ 0 := fun h0 => hc <|
      mem_iUnion₂.2 ⟨x₀, hx₀s, e x, ⟨hxe, hne, h0⟩, by
        show q (e.symm (e x)) = c
        rw [e.left_inv hx₀]
        exact (hval x hx).2⟩
    set D := (fderiv ℝ (fun y => q (e.symm y)) (e x)).toContinuousLinearEquivOfDetNeZero hdet
    have hstrict : HasStrictFDerivAt (fun y => q (e.symm y))
        (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (e x) := by
      rw [show (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        fderiv ℝ (fun y => q (e.symm y)) (e x) from
          ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
      exact hd.hasStrictFDerivAt one_ne_zero
    set Q := HasStrictFDerivAt.toOpenPartialHomeomorph (fun y => q (e.symm y)) hstrict
    refine ⟨e.source ∩ e ⁻¹' Q.source, (e.continuousOn.isOpen_inter_preimage e.open_source
      Q.open_source).mem_nhds ⟨hx₀, HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hstrict⟩,
      fun y ⟨⟨hys, hyQ⟩, hyF⟩ => ?_⟩
    refine e.injOn hys hx₀ (Q.injOn hyQ (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hstrict) ?_)
    show q (e.symm (e y)) = q (e.symm (e x))
    rw [e.left_inv hys, e.left_inv hx₀, (hval y hyF).2, (hval x hx).2]
  have hFfin : F.Finite := by
    refine hFc.isCompact.finite ⟨discreteTopology_subtype_iff'.2 fun x hx => ?_⟩
    obtain ⟨V, hV, hVF⟩ := hiso x hx
    obtain ⟨O, hOV, hOo, hxO⟩ := mem_nhds_iff.1 hV
    exact ⟨O, hOo, subset_antisymm (fun y hy => hVF ⟨hOV hy.1, hy.2⟩)
      fun y hy => mem_singleton_iff.1 hy ▸ ⟨hxO, hx⟩⟩
  -- straight on to `(1, c)` and to `(1, 0)`
  let H : ℝ → M → ℝ × EuclideanSpace ℝ (Fin 3) := fun t x =>
    if t ≤ 1 / 3 then (1 - 3 * t) • G x + (3 * t) • P x
    else if t ≤ 2 / 3 then (2 - 3 * t) • P x + (3 * t - 1) • ((1 : ℝ), c)
    else ((1 : ℝ), (3 - 3 * t) • c)
  refine ⟨F, H, hFfin, ?_, fun x => ⟨by simp [H], by simp [H]; norm_num⟩, fun t ht x hx => ?_⟩
  · refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop)
      continuous_fst continuous_const fun p hp => ?_) continuous_fst continuous_const fun p hp => ?_
    · rw [hp]; norm_num
    · rw [hp, if_pos (by norm_num)]; norm_num
  · simp only [H]
    split_ifs with h1 h2
    · exact hGP _ ⟨by linarith [ht.1], by linarith⟩ x
    · intro h0
      rcases eq_or_ne (2 - 3 * t) 0 with h3 | h3
      · rw [h3, zero_smul, zero_add, show 3 * t - 1 = (1 : ℝ) by linarith, one_smul] at h0
        simp at h0
      · refine hx ⟨-(3 * t - 1) / (2 - 3 * t), ?_⟩
        rw [eq_neg_of_add_eq_zero_left h0 |> fun h => (inv_smul_smul₀ h3 (P x)).symm.trans
          (congrArg ((2 - 3 * t)⁻¹ • ·) h), smul_neg, smul_smul, ← neg_smul]
        congr 1
        field_simp
    · simp

end FloerAnalysis.SpinClass
