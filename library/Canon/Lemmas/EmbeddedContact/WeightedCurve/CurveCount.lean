/-
Intersections of discs with a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Index.Additive
import Canon.Lemmas.EmbeddedContact.Index.AffineParameter
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.EmbeddedContact.Local.Branches
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Pieces

/-!
# Intersections of discs with a holomorphic curve

The heights of a holomorphic curve tend to infinity at its punctures. So a disc whose boundary does
not meet the curve has an intersection number with it.

## Main results

* `EmbeddedContact.exists_isIntersectionCount`: these numbers are a count of intersections with the
  image of the curve.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric Manifold3 FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M}

/-- The intersections of a family of discs with a holomorphic curve form a compact set, if the
boundaries do not meet it. -/
theorem Parametrisation.IsTamedCurve.isCompact_common_disc (hu : u.IsTamedCurve α X)
    {H : ℝ × ℂ → ℝ × M} (hH : Continuous H)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ‖z‖ = 1 → H (t, z) ∉ u.image) :
    IsCompact {q : ℝ × ℂ × u.Domain | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ ball 0 1 ×ˢ u.interior ∧
      H (q.1, q.2.1) = u.map q.2.2} := by
  have := hu.2.1
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hH.fst.continuousOn
  have hK := hu.isCompact_height R
  have hKc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_closedBall (0 : ℂ) 1).prod hK)
  have h0 : ContinuousOn (fun q : ℝ × ℂ × u.Domain => u.map q.2.2)
      (Icc 0 1 ×ˢ closedBall 0 1 ×ˢ {w ∈ u.interior | |(u.map w).1| ≤ R}) :=
    hu.2.2.2.2.1.continuousOn.comp (by fun_prop) fun q hq => hq.2.2.1
  convert hKc.of_isClosed_subset (hKc.isClosed.isClosed_eq (f := fun q => H (q.1, q.2.1))
    (by fun_prop) h0) fun q hq => hq.1 using 1
  ext ⟨t, z, w⟩
  refine ⟨fun ⟨ht, hz, h⟩ => ⟨⟨ht, ball_subset_closedBall hz.1, hz.2, ?_⟩, h⟩,
    fun ⟨⟨ht, hz, hw, _⟩, h⟩ => ⟨ht, ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne
      (mem_closedBall_zero_iff.1 hz) fun h' => hb t ht z h' ⟨w, hw, h.symm⟩), hw⟩, h⟩⟩
  have h1 := hR (t, z) ⟨ht, ball_subset_closedBall hz.1⟩
  rwa [show H (t, z) = u.map w from h] at h1

/-- **Intersections of discs** with a holomorphic curve are counted by a function as in
`IsDiscCount`. -/
theorem exists_isIntersectionCount [CompactSpace M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hα : IsContactForm o α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hu : u.IsTamedCurve α X) : ∃ c, IsIntersectionCount α u c ∧ IsDiscCount u.image c := by
  obtain ⟨h1, h2, -, h4, hs, -⟩ := id hu
  let Ω : Set (ℂ × u.Domain) := ball 0 1 ×ˢ u.interior
  have hΩ : IsOpen Ω := isOpen_ball.prod u.isOpen_interior
  let c (D : ℂ → ℝ × M) : ℤ := Classical.epsilon fun n => HasIntersectionNumber α Ω D u.map n
  have hcont {D : ℂ → ℝ × M} (hD : Continuous D) :
      ContinuousOn (fun r : ℂ × u.Domain => (D r.1, u.map r.2)) Ω :=
    (hD.comp continuous_fst).continuousOn.prodMk
      (hs.continuousOn.comp continuousOn_snd fun r hr => hr.2)
  have hc : IsIntersectionCount α u c := fun D hD hb => Classical.epsilon_spec <|
    exists_hasIntersectionNumber hα isOpen_univ u.isOpen_interior hΩ
      (prod_mono_left (subset_univ _)) hD.contMDiffOn hs <| by
        convert (hu.isCompact_common_disc (H := fun q => D q.2)
          (hD.continuous.comp continuous_snd) fun _ _ => hb).image continuous_snd using 1
        ext r
        exact ⟨fun h => ⟨(0, r), ⟨⟨le_rfl, zero_le_one⟩, h⟩, rfl⟩, by rintro ⟨_, h, rfl⟩; exact h.2⟩
  refine ⟨c, hc, fun D D' h => ?_, fun H hH hb => ?_, fun D hD hb => ?_, fun D B hD hB hBd hb => ?_⟩
  · have h3 (n : ℤ) : HasIntersectionNumber α Ω D u.map n ↔ HasIntersectionNumber α Ω D' u.map n :=
      ⟨fun h' => h'.congr (fun r hr => h (ball_subset_closedBall hr.1)) fun _ _ => rfl,
        fun h' => h'.congr (fun r hr => (h (ball_subset_closedBall hr.1)).symm) fun _ _ => rfl⟩
    exact congrArg Classical.epsilon (funext fun n => propext (h3 n))
  · have hHt (t : ℝ) : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z => H (t, z) :=
      hH.comp (ContDiff.contMDiff (by fun_prop))
    have h3 := (hc _ (hHt 0) (hb 0 ⟨le_rfl, zero_le_one⟩)).of_homotopy hΩ
      (prod_mono_left (subset_univ _)) (G := fun t z => H (t, z)) (H := fun _ => u.map)
      hH.continuous.continuousOn (hs.continuousOn.comp continuousOn_snd fun r hr => hr.2)
      (hu.isCompact_common_disc hH.continuous hb)
    exact h3.unique hα he hΩ (hcont (hHt 1).continuous) (hc _ (hHt 1) (hb 1 ⟨zero_le_one, le_rfl⟩))
  · have h3 : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
    have h4 := ((hc D hD hb).swap.comp_affine Complex.conjCLE 0).swap
    have h5 : Prod.swap ⁻¹' ((fun r : u.Domain × ℂ => (r.1, Complex.conjCLE r.2 + 0)) ⁻¹'
        (Prod.swap ⁻¹' Ω)) = Ω := by
      ext r
      simp [Ω, and_comm]
    rw [h3, sign_neg (by norm_num), h5] at h4
    simp only [add_zero, SignType.coe_neg, SignType.coe_one, neg_one_mul] at h4
    have h7 : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z => D (conj z) :=
      hD.comp Complex.conjCLE.contDiff.contMDiff
    exact (hc _ h7 fun z hz => hb _ (by simpa using hz)).unique hα he hΩ (hcont h7.continuous) h4
  · have hDb (b : ℂ × ℝ) : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z => D (b.1 + b.2 * z) :=
      hD.comp (ContDiff.contMDiff (by fun_prop))
    have hb3 (b : ℂ × ℝ) (hb' : b ∈ B) (z : ℂ) (hz : ‖z‖ = 1) : D (b.1 + b.2 * z) ∉ u.image := by
      have h3 : b.1 + b.2 * z ∈ sphere b.1 b.2 := by
        rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, hz, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hB b hb').1.le]
      intro h
      obtain ⟨b', hb'', h4⟩ := hb _ (mem_closedBall_zero_iff.1 (ball_subset_closedBall
        ((hB b hb').2 (sphere_subset_closedBall h3)))) h
      by_cases h5 : b' = b
      · exact (mem_ball.1 (h5 ▸ h4)).ne (mem_sphere.1 h3)
      · exact disjoint_left.1 (hBd hb'' hb' h5) (ball_subset_closedBall h4)
          (sphere_subset_closedBall h3)
    have h3 (b : ℂ × ℝ) (hb' : b ∈ B) : HasIntersectionNumber α (ball b.1 b.2 ×ˢ u.interior) D u.map
        (c fun z => D (b.1 + b.2 * z)) := by
      have h3 := (hc _ (hDb b) (hb3 b hb')).swap
      rw [preimage_swap_prod] at h3
      simpa only [preimage_swap_prod] using (h3.of_add_mul (hB b hb').1).swap
    have h4 := (HasIntersectionNumber.biUnion (fun b hb b' hb' hbb' => ?_) h3).mono (Ω' := Ω)
      (iUnion₂_subset fun b hb' => prod_mono_left (ball_subset_closedBall.trans (hB b hb').2))
      fun r hr h => ?_
    · refine (hc D hD fun z hz h => ?_).unique hα he hΩ (hcont hD.continuous) h4
      obtain ⟨b, hb', h5⟩ := hb z hz.le h
      exact (mem_ball_zero_iff.1 ((hB b hb').2 (ball_subset_closedBall h5))).ne hz
    · exact ((hBd hb hb' hbb').mono ball_subset_closedBall ball_subset_closedBall).set_prod_left _ _
    · obtain ⟨b, hb', h5⟩ := hb r.1 (mem_ball_zero_iff.1 hr.1).le ⟨r.2, hr.2, h.symm⟩
      exact mem_biUnion hb' ⟨h5, hr.2⟩

end EmbeddedContact
