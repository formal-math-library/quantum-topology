/-
The surface of a stage is its frontier, and is flat there.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.HalfCharts
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.SolidParam

/-!
# The frontier of a stage

A stage of a flat position is a half space in a chart about each point of its surface and is a
neighbourhood of its other points, so its surface is its frontier.

## Main results

* `CyclicSurgery.TubedPosition.SolidParam.frontier_stage`
* `CyclicSurgery.TubedPosition.SolidParam.hasHalfCharts_stage`
-/

open Set Metric Topology Real

noncomputable section

namespace CyclicSurgery

/-- Next to a zero of the sine its sign is that of the linear part. -/
theorem sin_add_nonpos_iff {a z : ℝ} (h0 : sin a = 0) (hz : |z| < π) :
    sin (a + z) ≤ 0 ↔ cos a * z ≤ 0 := by
  have hc : cos a ≠ 0 := fun h => by simpa [h0, h] using sin_sq_add_cos_sq a
  rw [sin_add, h0, zero_mul, zero_add]
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hz
  rcases lt_trichotomy z 0 with h | rfl | h
  · have := sin_neg_of_neg_of_neg_pi_lt h hlo
    rcases hc.lt_or_gt with hc | hc <;> constructor <;> intro <;> nlinarith
  · simp
  · have := sin_pos_of_pos_of_lt_pi h hhi
    rcases hc.lt_or_gt with hc | hc <;> constructor <;> intro <;> nlinarith

namespace TubedPosition.SolidParam

variable {W : Type*} [TopologicalSpace W] {P : TubedPosition W} (E : P.SolidParam)
  {A : Set Circle} (hA : IsArcs P.num A)
include hA

/-- The surface of a stage is in the stage. -/
theorem stageSurface_subset_stage : E.stageSurface A ⊆ E.stage A := by
  rintro x (h | ⟨y, hy, rfl⟩)
  · exact E.pieceOne_subset_stage h.1
  · rw [E.hat_mem_stage y hA.subset]
    rcases hy with ⟨h1, h2⟩ | ⟨-, h2, -⟩
    exacts [⟨h2.1, .inl (mem_sphere_zero_iff_norm.1 h1).ge⟩, ⟨hA.subset h2, .inr h2⟩]

/-- The other points of a stage are interior. -/
theorem mem_interior_stage {x : W} (hx : x ∈ E.stage A) (hxS : x ∉ E.stageSurface A) :
    x ∈ interior (E.stage A) := by
  by_cases hr : x ∈ range E.hat
  swap
  · rw [E.mem_stage_iff_of_notMem_range hr] at hx
    refine mem_interior.2 ⟨(P.pieceTwo ∪ P.solid)ᶜ, fun y hy => E.pieceOne_subset_stage ?_,
      (P.isClosed_pieceTwo.union P.isClosed_solid).isOpen_compl, fun h => ?_⟩
    · rcases (P.union_eq_univ ▸ mem_univ y : y ∈ P.solid ∪ P.pieceOne ∪ P.pieceTwo) with
        (h | h) | h
      exacts [absurd (.inr h) hy, h, absurd (.inl h) hy]
    · rcases h with h | h
      exacts [hxS (E.surface_subset_stageSurface ⟨hx, h⟩), hr (E.solid_subset h)]
  obtain ⟨⟨z, θ⟩, rfl⟩ := hr
  rw [E.hat_mem_stage _ hA.subset] at hx
  rw [E.hat_mem_stageSurface, not_or, not_or] at hxS
  obtain ⟨hθ, hor⟩ := hx
  obtain ⟨h1, h2, h3⟩ := hxS
  have hneg : ((θ : ℂ) ^ P.num).im < 0 := lt_of_le_of_ne hθ fun h => by
    rcases le_total 1 ‖z‖ with hz | hz
    · exact h1 ⟨hz, h⟩
    · rcases hor with hz' | hz'
      exacts [h1 ⟨hz', h⟩, h3 ⟨hz, hz', h⟩]
  let O : Set Circle := {η | ((η : ℂ) ^ P.num).im < 0}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  by_cases hθA : θ ∈ A
  · refine mem_interior.2 ⟨E.hat '' (univ ×ˢ (O ∩ (negAngles P.num \ A)ᶜ)), ?_,
      E.isOpenEmbedding_hat.isOpenMap _ (isOpen_univ.prod (hO.inter hA.isClosed_diff.isOpen_compl)),
      mem_image_of_mem _ ⟨trivial, hneg, fun h => h.2 hθA⟩⟩
    rintro _ ⟨⟨w, η⟩, ⟨-, hη, hη'⟩, rfl⟩
    refine (E.hat_mem_stage _ hA.subset).2 ⟨le_of_lt (show (_ : ℝ) < 0 from hη), .inr ?_⟩
    exact by_contra fun h => hη' ⟨le_of_lt (show (_ : ℝ) < 0 from hη), h⟩
  · have hz : 1 < ‖z‖ := (hor.resolve_right hθA).lt_of_ne fun h => h2 ⟨h.symm, hθ, hθA⟩
    refine mem_interior.2 ⟨E.hat '' ({w | 1 < ‖w‖} ×ˢ O), ?_, E.isOpenEmbedding_hat.isOpenMap _
      ((isOpen_lt continuous_const continuous_norm).prod hO), mem_image_of_mem _ ⟨hz, hneg⟩⟩
    rintro _ ⟨⟨w, η⟩, ⟨hw, hη⟩, rfl⟩
    exact (E.hat_mem_stage _ hA.subset).2
      ⟨le_of_lt (show (_ : ℝ) < 0 from hη), .inl (le_of_lt (show (1 : ℝ) < ‖w‖ from hw))⟩

variable (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
include hflat

/-- At each point of its surface a stage has a half-space chart, with the point at height zero. -/
theorem exists_stage_chart {x : W} (hx : x ∈ E.stageSurface A) :
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧ (Φ x).2 = 0 ∧
      ∀ y ∈ Φ.source, y ∈ E.stage A ↔ 0 ≤ (Φ y).2 := by
  by_cases hr : x ∈ range E.hat
  swap
  · -- away from the torus
    rw [E.mem_stageSurface_iff_of_notMem_range hr] at hx
    obtain ⟨Φ, hxΦ, hΦ⟩ := hflat x hx fun h => hr (E.range_chart_subset h)
    refine ⟨Φ.restrOpen P.solidᶜ P.isClosed_solid.isOpen_compl,
      ⟨hxΦ, fun h => hr (E.solid_subset h)⟩,
      le_antisymm ((hΦ x hxΦ).2.1 (.inr hx.2)) ((hΦ x hxΦ).1.1 hx.1), fun y hy => ?_⟩
    refine Iff.trans (or_iff_left ?_) (hΦ y hy.1).1
    rintro ⟨⟨w, η⟩, ⟨hw, -⟩, rfl⟩
    exact hy.2 ((E.hat_mem_solid _).2 (mem_closedBall_zero_iff.1 hw))
  obtain ⟨⟨z, θ⟩, rfl⟩ := hr
  have hx' := (E.hat_mem_stageSurface _).1 hx
  by_cases hθA : θ ∈ A
  · -- on a filled meridian disc
    have h0 : ((θ : ℂ) ^ P.num).im = 0 := by
      rcases hx' with h | h | h
      exacts [h.2, absurd hθA h.2.2, h.2.2]
    obtain ⟨b₀, rfl⟩ := Circle.exp_surjective θ
    rw [im_exp_pow] at h0
    obtain ⟨c, hc, hce⟩ := isLocalHomeomorph_circleExp b₀
    have hn : (P.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.num_pos.ne'
    set σ := cos (P.num * b₀) with hσdef
    have hσ : σ ≠ 0 := fun h => by
      have := sin_sq_add_cos_sq ((P.num : ℝ) * b₀)
      rw [h0, ← hσdef, h] at this
      norm_num at this
    let G : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) × ℝ :=
      Complex.orthonormalBasisOneI.repr.toHomeomorph.prodCongr
        ((Homeomorph.subRight b₀).trans (Homeomorph.mulLeft₀ (-(σ * P.num))
          (neg_ne_zero.2 (mul_ne_zero hσ hn))))
    let e := E.isOpenEmbedding_hat.toOpenPartialHomeomorph E.hat
    let U : Set Circle := interior {η | η ∈ A ↔ η ∈ negAngles P.num}
    let Φ₀ := ((OpenPartialHomeomorph.refl ℂ).prod
      (c.restrOpen {b | |(P.num : ℝ) * (b - b₀)| < π ∧ Circle.exp b ∈ U}
        ((isOpen_lt (by fun_prop) continuous_const).and
          (isOpen_interior.preimage Circle.exp.continuous))).symm).transHomeomorph G
    have hΦ₀ : ∀ y : ℂ × Circle, y ∈ Φ₀.source → ∃ b, Circle.exp b = y.2 ∧
        |(P.num : ℝ) * (b - b₀)| < π ∧ Circle.exp b ∈ U ∧ (Φ₀ y).2 = -(σ * P.num) * (b - b₀) := by
      rintro ⟨w, η⟩ hy
      simp [Φ₀] at hy
      refine ⟨c.symm η, ?_, by rw [abs_mul, Nat.abs_cast]; exact hy.2.1, hy.2.2, ?_⟩
      · rw [hce]
        exact c.right_inv hy.1
      · simp [Φ₀, G]
    have hmem : ((z, Circle.exp b₀) : ℂ × Circle) ∈ Φ₀.source := by
      have h1 : c.symm (Circle.exp b₀) = b₀ := by rw [hce]; exact c.left_inv hc
      have h2 : Circle.exp b₀ ∈ c.target := by rw [hce]; exact c.map_source hc
      simp only [Φ₀, OpenPartialHomeomorph.transHomeomorph_source,
        OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.refl_source, mem_prod, mem_univ,
        true_and, OpenPartialHomeomorph.symm_source]
      refine ⟨h2, ?_, ?_⟩ <;> erw [h1]
      · simpa using pi_pos
      · exact mem_interior_iff_mem_nhds.2 (hA.eventually_mem_iff hθA)
    have hsource : ∀ y ∈ (e.symm.trans Φ₀).source, ∃ w : ℂ × Circle, E.hat w = y ∧
        w ∈ Φ₀.source ∧ (e.symm.trans Φ₀) y = Φ₀ w := by
      rintro y ⟨⟨w, -, rfl⟩, hy⟩
      have he : e.symm (E.hat w) = w := E.isOpenEmbedding_hat.toOpenPartialHomeomorph_left_inv _
      refine ⟨w, rfl, he ▸ hy, ?_⟩
      show Φ₀ (e.symm (E.hat w)) = _
      rw [he]
    have he : e.symm (E.hat (z, Circle.exp b₀)) = (z, Circle.exp b₀) :=
      E.isOpenEmbedding_hat.toOpenPartialHomeomorph_left_inv _
    refine ⟨e.symm.trans Φ₀, ⟨⟨(z, Circle.exp b₀), trivial, rfl⟩, ?_⟩, ?_, fun y hy => ?_⟩
    · show e.symm (E.hat (z, Circle.exp b₀)) ∈ Φ₀.source
      rwa [he]
    · show (Φ₀ (e.symm (E.hat (z, Circle.exp b₀)))).2 = 0
      rw [he]
      have h1 : c.symm (Circle.exp b₀) = b₀ := by rw [hce]; exact c.left_inv hc
      simp [Φ₀, G, h1]
    · obtain ⟨w, rfl, hw, hval⟩ := hsource y hy
      obtain ⟨b, hb, hnear, hU, hlast⟩ := hΦ₀ w hw
      rw [hval, hlast, E.hat_mem_stage _ hA.subset, ← hb]
      rw [show ((Circle.exp b : Circle) ∈ negAngles P.num ∧
          (1 ≤ ‖w.1‖ ∨ Circle.exp b ∈ A)) ↔ Circle.exp b ∈ negAngles P.num from
        and_iff_left_of_imp fun h => .inr
          (Iff.mpr (interior_subset (s := {η | η ∈ A ↔ η ∈ negAngles P.num}) hU) h)]
      show ((Circle.exp b : ℂ) ^ P.num).im ≤ 0 ↔ _
      rw [im_exp_pow, show (P.num : ℝ) * b = P.num * b₀ + P.num * (b - b₀) by ring,
        sin_add_nonpos_iff h0 hnear, ← hσdef]
      constructor <;> intro <;> nlinarith
  · -- on the straight surface or on a tube
    have hz : 1 ≤ ‖z‖ := by
      rcases hx' with h | h | h
      exacts [h.1, h.1.ge, absurd h.2.1 hθA]
    obtain ⟨q, hq⟩ := exists_radial_eq (x := (z, θ))
      (norm_pos_iff.1 (one_pos.trans_le hz) : z ≠ 0)
    have hqc : P.chart q = E.hat (z, θ) := by rw [← E.hat_radial, hq]
    have ht : E.hat (z, θ) ∈ P.tubed := by
      rcases hx' with h | h | h
      · exact .inl ((E.hat_mem_surface _).2 h)
      · exact .inr ⟨(E.hat_mem_pieceOne _).2 ⟨hz, h.2.1⟩, (E.hat_mem_solid _).2 h.1.le⟩
      · exact absurd h.2.1 hθA
    obtain ⟨Φ, hxΦ, hΦ⟩ := P.exists_flat_chart (q := q) (hqc ▸ ht)
    rw [hqc] at hxΦ
    rw [P.tubed_eq_inter] at ht
    refine ⟨Φ.restrOpen (E.hat '' (univ ×ˢ Aᶜ)) (E.isOpenEmbedding_hat.isOpenMap _
      (isOpen_univ.prod hA.isClosed.isOpen_compl)), ⟨hxΦ, (z, θ), ⟨trivial, hθA⟩, rfl⟩,
      le_antisymm ((hΦ _ hxΦ).2.1 ht.2) ((hΦ _ hxΦ).1.1 ht.1), ?_⟩
    rintro y ⟨hy, w, ⟨-, hw⟩, rfl⟩
    refine Iff.trans ?_ (hΦ _ hy).1
    rw [E.hat_mem_stage _ hA.subset, E.hat_mem_pieceOne, or_iff_left hw, and_comm]

/-- The surface of a stage is its frontier. -/
theorem frontier_stage [T2Space W] : frontier (E.stage A) = E.stageSurface A := by
  refine Subset.antisymm (fun x hx => by_contra fun hxS => hx.2 (E.mem_interior_stage hA
    ((E.isClosed_stage hA.isClosed).frontier_subset hx) hxS)) fun x hx => ?_
  obtain ⟨Φ, hxΦ, h0, hΦ⟩ := E.exists_stage_chart hA hflat hx
  exact (mem_frontier_iff_of_halfChart hΦ hxΦ (E.isClosed_stage hA.isClosed)).2 h0

/-- A stage has half-space charts along its frontier. -/
theorem hasHalfCharts_stage [T2Space W] : HasHalfCharts (E.stage A) := fun x hx => by
  obtain ⟨Φ, hxΦ, -, hΦ⟩ := E.exists_stage_chart hA hflat (E.frontier_stage hA hflat ▸ hx)
  exact ⟨Φ, hxΦ, hΦ⟩

end TubedPosition.SolidParam

end CyclicSurgery
