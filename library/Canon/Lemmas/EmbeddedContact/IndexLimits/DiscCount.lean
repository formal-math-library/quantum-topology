/-
Finite families of surfaces count the intersections with discs.
-/
import Canon.Lemmas.EmbeddedContact.Index.Additive
import Canon.Lemmas.EmbeddedContact.Index.AffineParameter
import Canon.Lemmas.EmbeddedContact.Index.IntersectionExists
import Canon.Lemmas.EmbeddedContact.IndexLimits.Basic
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Basic

/-!
# Families of surfaces count discs

The number of intersections of a disc with a punctured surface does not change under motions that
keep the boundary of the disc off the surface.  So a finite family of surfaces with multiplicities
counts the intersections with discs.

## Main results

* `EmbeddedContact.exists_countsDiscs`: the numbers of intersections with discs.
-/

open Complex Manifold3 Metric Set
open scoped ContDiff Manifold ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u : Parametrisation M} {n : ℤ}

/-- The common points of a surface with a compact family of points. -/
theorem IsFramedSurface.isCompact_setOf_eq [T2Space M] (hα : IsContactForm o α)
    (hu : IsFramedSurface α ψ u) {Y : Type*} [TopologicalSpace Y] [T2Space Y] {B : Set Y}
    (hB : IsCompact B) {H : Y → ℝ × M} (hH : ContinuousOn H B) :
    IsCompact {q : u.Domain × Y | q.1 ∈ u.interior ∧ q.2 ∈ B ∧ u.map q.1 = H q.2} := by
  obtain ⟨σ, C, hC⟩ := hu.exists_ends hα
  obtain ⟨_, _, _, hs, -⟩ := hu
  obtain ⟨R, hR⟩ := hB.exists_bound_of_continuousOn hH.fst
  have hS := (isCompact_setOf_abs_height_le hs.continuousOn (fun p hp => (hC p hp).1.1) R).prod hB
  have h1 := hS.isClosed.isClosed_eq (f := fun q : u.Domain × Y => u.map q.1) (g := fun q => H q.2)
    (hs.continuousOn.comp continuousOn_fst fun q hq => hq.1.1)
    (hH.comp continuousOn_snd fun q hq => hq.2)
  convert hS.of_isClosed_subset h1 fun q hq => hq.1 using 1
  exact ext fun q => ⟨fun h => ⟨⟨⟨h.1, (congrArg (fun x : ℝ × M => |x.1|) h.2.2).trans_le
    (hR _ h.2.1)⟩, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1.1, h.1.2, h.2⟩⟩

/-- The common points of a surface with discs whose boundaries are off the surface. -/
theorem IsFramedSurface.isCompact_common [T2Space M] (hα : IsContactForm o α)
    (hu : IsFramedSurface α ψ u) {H : ℝ × ℂ → ℝ × M} (hH : Continuous H)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ‖w‖ = 1 → H (t, w) ∉ u.image) :
    IsCompact {q : ℝ × u.Domain × ℂ | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ u.interior ×ˢ ball (0 : ℂ) 1 ∧
      u.map q.2.1 = H (q.1, q.2.2)} := by
  convert (hu.isCompact_setOf_eq hα ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : ℂ) 1)) hH.continuousOn).image
      (f := fun q : u.Domain × ℝ × ℂ => (q.2.1, q.1, q.2.2)) (by fun_prop) using 1
  ext ⟨t, z, w⟩
  constructor
  · exact fun h => ⟨(z, t, w), ⟨h.2.1.1, ⟨h.1, ball_subset_closedBall h.2.1.2⟩, h.2.2⟩, rfl⟩
  · rintro ⟨q, h, he⟩
    obtain ⟨rfl, rfl, rfl⟩ : q.2.1 = t ∧ q.1 = z ∧ q.2.2 = w := by simpa using he
    refine ⟨h.2.1.1, ⟨h.1, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 h.2.1.2).lt_of_ne
      fun h1 => hb _ h.2.1.1 _ h1 ⟨_, h.1, h.2.2⟩)⟩, h.2.2⟩

/-- The common points of a surface with a disc whose boundary is off the surface. -/
theorem IsFramedSurface.isCompact_common_disc [T2Space M] (hα : IsContactForm o α)
    (hu : IsFramedSurface α ψ u) {D : ℂ → ℝ × M} (hD : Continuous D)
    (hb : ∀ w, ‖w‖ = 1 → D w ∉ u.image) :
    IsCompact {r ∈ u.interior ×ˢ ball (0 : ℂ) 1 | u.map r.1 = D r.2} := by
  convert (hu.isCompact_common hα (H := fun q => D q.2) (hD.comp continuous_snd)
    fun _ _ w hw => hb w hw).image continuous_snd using 1
  ext r
  exact ⟨fun h => ⟨(0, r), ⟨left_mem_Icc.2 zero_le_one, h⟩, rfl⟩, by rintro ⟨q, h, rfl⟩; exact h.2⟩

/-- A surface has an intersection number with each disc whose boundary is off the surface. -/
theorem IsFramedSurface.exists_hasIntersectionNumber [T2Space M] (hα : IsContactForm o α)
    (hu : IsFramedSurface α ψ u) {D : ℂ → ℝ × M}
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) (hb : ∀ w, ‖w‖ = 1 → D w ∉ u.image) :
    ∃ n, HasIntersectionNumber α (u.interior ×ˢ ball 0 1) u.map D n := by
  have h1 := hu.isCompact_common_disc hα hD.continuous hb
  obtain ⟨_, _, _, hs, -⟩ := hu
  have hI := u.isOpen_interior
  exact EmbeddedContact.exists_hasIntersectionNumber hα hI isOpen_ball (hI.prod isOpen_ball)
    subset_rfl hs hD.contMDiffOn h1

variable [CompactSpace M] [T2Space M]

/-- **Families of surfaces count discs.** -/
theorem exists_countsDiscs (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {K : Type*} [Fintype K]
    {u : K → Parametrisation M} (hu : ∀ k, IsFramedSurface α ψ (u k)) (d : K → ℕ) :
    ∃ c, CountsDiscs α u d c ∧ IsDiscCount (⋃ k, (u k).image) c := by
  let S (k : K) : Set ((u k).Domain × ℂ) := (u k).interior ×ˢ ball 0 1
  let N (k : K) (D : ℂ → ℝ × M) : ℤ :=
    Classical.epsilon fun n => HasIntersectionNumber α (S k) (u k).map D n
  have hN {k} {D : ℂ → ℝ × M} (hD : Continuous D) {n : ℤ}
      (h : HasIntersectionNumber α (S k) (u k).map D n) : N k D = n := by
    obtain ⟨_, _, _, hs, -⟩ := hu k
    refine HasIntersectionNumber.unique hα he ((u k).isOpen_interior.prod isOpen_ball)
      ((hs.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
        (hD.comp continuous_snd).continuousOn) (Classical.epsilon_spec ⟨n, h⟩) h
  have hex (k) {D : ℂ → ℝ × M} (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D)
      (hb : ∀ w, ‖w‖ = 1 → D w ∉ ⋃ k, (u k).image) :
      HasIntersectionNumber α (S k) (u k).map D (N k D) :=
    Classical.epsilon_spec ((hu k).exists_hasIntersectionNumber hα hD fun w hw h =>
      hb w hw (mem_iUnion.2 ⟨k, h⟩))
  refine ⟨fun D => ∑ k, d k * N k D, fun D hD hb => ⟨fun k => N k D, fun k => hex k hD fun w hw h =>
    (mem_iUnion.1 h).elim fun k hk => hb k w hw hk, rfl⟩, ⟨fun D D' h => ?_, fun H hH hb => ?_,
    fun D hD hb => ?_, fun D B hD hB hBd hDB => ?_⟩⟩
  · refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (congrArg Classical.epsilon ?_)
    have h1 (r) (hr : r ∈ S k) : D r.2 = D' r.2 := h (ball_subset_closedBall hr.2)
    exact funext fun n => propext ⟨fun h => h.congr (fun _ _ => rfl) h1,
      fun h => h.congr (fun _ _ => rfl) fun r hr => (h1 r hr).symm⟩
  · refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) ?_
    have hHt (t : ℝ) : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z => H (t, z) :=
      hH.comp (contDiff_const.prodMk contDiff_id).contMDiff
    have h1 := hex k (hHt 0) (hb 0 (left_mem_Icc.2 zero_le_one))
    have h2 := (hu k).isCompact_common hα hH.continuous fun t ht w hw h =>
      hb t ht w hw (mem_iUnion.2 ⟨k, h⟩)
    obtain ⟨_, _, _, hs, -⟩ := hu k
    refine (hN (hHt 1).continuous (HasIntersectionNumber.of_homotopy (G := fun _ => (u k).map)
      (H := fun t z => H (t, z)) (U' := univ) ((u k).isOpen_interior.prod isOpen_ball)
      (prod_mono subset_rfl (subset_univ _)) (hs.continuousOn.comp continuousOn_snd
        fun q hq => hq.2) hH.continuous.continuousOn h2 h1)).symm
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := (hex k hD hb).comp_affine conjCLE 0
    have h2 : ((conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).det = -1 := det_conjAe
    have h3 : (fun r : (u k).Domain × ℂ => (r.1, conjCLE r.2 + 0)) ⁻¹' S k = S k := by
      ext r
      simp [S]
    rw [h2, h3, sign_neg (by norm_num)] at h1
    simp only [add_zero, SignType.coe_neg_one, neg_one_mul] at h1
    have h4 : N k (fun z => D (conj z)) = -N k D := hN (hD.continuous.comp continuous_conj) h1
    rw [h4, mul_neg]
  · have hk (k) : N k D = ∑ b ∈ B, N k fun z => D (b.1 + b.2 * z) := by
      obtain ⟨_, _, _, -⟩ := hu k
      refine hN hD.continuous ((HasIntersectionNumber.biUnion (s := B)
        (Ω := fun b => (u k).interior ×ˢ ball b.1 b.2) (fun b hb b' hb' hbb' => ?_)
          fun b hb => ?_).mono (iUnion₂_subset fun b hb => ?_) fun r hr h => ?_)
      · exact disjoint_left.2 fun r hr hr' => disjoint_left.1 (hBd hb hb' hbb')
          (ball_subset_closedBall hr.2) (ball_subset_closedBall hr'.2)
      · have hb0 := (hB b hb).1
        have h1 : ∀ w, ‖w‖ = 1 → D (b.1 + b.2 * w) ∉ ⋃ k, (u k).image := fun w hw h => by
          have h2 : dist (b.1 + b.2 * w) b.1 = b.2 := by
            rw [dist_eq, add_sub_cancel_left, norm_mul, hw, mul_one, norm_real,
              Real.norm_of_nonneg hb0.le]
          have h3 : b.1 + b.2 * w ∈ closedBall b.1 b.2 := h2.le
          obtain ⟨b', hb', h4⟩ := hDB _
            (mem_ball_zero_iff.1 ((hB b hb).2 h3)).le h
          by_cases h5 : b = b'
          · subst h5
            exact (mem_ball.1 h4).ne h2
          · exact disjoint_left.1 (hBd hb hb' h5) h3 (ball_subset_closedBall h4)
        have h2 : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z : ℂ => D (b.1 + b.2 * z) :=
          hD.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
        exact (hex k h2 h1).of_add_mul hb0
      · exact prod_mono subset_rfl (ball_subset_closedBall.trans (hB b hb).2)
      · obtain ⟨b, hb, h1⟩ := hDB r.2 (mem_ball_zero_iff.1 hr.2).le
          (mem_iUnion.2 ⟨k, r.1, hr.1, h⟩)
        exact mem_iUnion₂.2 ⟨b, hb, hr.1, h1⟩
    simp only [hk, Finset.mul_sum]
    exact Finset.sum_comm

end EmbeddedContact
