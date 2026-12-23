/-
The marked points of the outer circle of a picture can be moved.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Circles
import Canon.Lemmas.Jordan.Anticlockwise
import Canon.Lemmas.Jordan.DiscReplace

/-!
# Moving the marked points of the outer circle

A turn of the outer circle extends to an isotopy of the plane that fixes the holes, so the marked
points of the outer circle of a picture can be moved to any others in the same order.

## Main results

* `Jordan.IsTurn.exists_isotopicB_eq`: the isotopy.
* `BarNatan.ArcPicture.exists_isotopic_angle_eq`: the picture with the other marked points.
-/

open Set Metric Filter Topology
open scoped Real unitInterval

noncomputable section

/-- A homeomorphism of the unit circle that preserves the orientation extends to the end of an
isotopy of the plane that fixes a smaller disc and preserves the distances from the origin. -/
theorem Jordan.IsTurn.exists_isotopicB_eq {ψ : Circle ≃ₜ Circle} (hψ : IsTurn ψ) {r : ℝ}
    (hr : r < 1) : ∃ f : ℂ ≃ₜ ℂ, (Homeomorph.refl ℂ).IsotopicB f ∧ (∀ z, ‖f z‖ = ‖z‖) ∧
      (∀ z, ‖z‖ ≤ r → f z = z) ∧ ∀ t : Circle, f t = ψ t := by
  obtain ⟨S, hS, hS0, hSn, -, hS1⟩ := hψ.exists_cone one_pos
  let u (z : ℂ) : I := projIcc 0 1 zero_le_one ((‖z‖ - r) / (1 - r))
  have hu : ∀ {z w : ℂ}, ‖z‖ = ‖w‖ → u z = u w := fun h => by simp only [u, h]
  have h1 : ∀ {z : ℂ}, 1 ≤ ‖z‖ → u z = 1 := fun h =>
    projIcc_of_right_le _ ((one_le_div (sub_pos.2 hr)).2 (sub_le_sub_right h r))
  have huc : Continuous u := continuous_projIcc.comp (by fun_prop)
  have hc : Continuous fun z => S (u z) z := hS.comp (huc.prodMk continuous_id)
  have hf : IsHomeomorph fun z => S (u z) z := by
    refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hc,
      (isProperMap_iff_tendsto_cocompact.2 ⟨hc, ?_⟩).isClosedMap, fun z w h => ?_, fun w => ?_⟩
    · rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
      exact tendsto_comap.congr fun z => (hSn _ z).symm
    · have hn : ‖z‖ = ‖w‖ := by rw [← hSn (u z), ← hSn (u w) w]; exact congrArg _ h
      simp only [hu hn] at h
      exact (S (u w)).injective h
    · have hn : ‖(S (u w)).symm w‖ = ‖w‖ := by rw [← hSn (u w), (S (u w)).apply_symm_apply]
      exact ⟨(S (u w)).symm w, by simp only [hu hn, (S (u w)).apply_symm_apply]⟩
  refine ⟨hf.homeomorph _, isotopicB_of_forall_one_le_norm hS hS0 hSn fun z hz => ?_,
    fun z => hSn _ z, fun z hz => ?_, fun t => ?_⟩
  · exact congrArg (fun v => S v z) (h1 hz)
  · have : u z = 0 := projIcc_of_le_left _
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) (sub_nonneg.2 hr.le))
    exact (congrArg (fun v => S v z) this).trans (by rw [hS0]; rfl)
  · have := hS1 1 ⟨zero_le_one, le_rfl⟩ t
    rw [Complex.ofReal_one, one_mul, one_mul] at this
    exact (congrArg (fun v => S v t) (h1 t.norm_coe.ge)).trans this

namespace BarNatan.ArcPicture

variable {ι : Type} [Finite ι] {ks : ι → ℕ} {k : ℕ}

/-- The marked points of the outer circle of a picture can be moved to any others in the same
order. -/
theorem exists_isotopic_angle_eq (P : ArcPicture ι ks k) {θ : Fin k → ℝ} (hθ : StrictMono θ)
    (hθ' : ∀ q, θ q ∈ Ioo 0 (2 * π)) :
    ∃ P' : ArcPicture ι ks k, P.Isotopic P' ∧ ∀ q, P'.angle (Sum.inl q) = θ q := by
  obtain ⟨φ, hφ, hφ0, hφθ⟩ := Jordan.exists_orderIso_angles P.angle_outer hθ
    (fun q => P.angle_mem _) hθ'
  obtain ⟨r, hr, hPr⟩ := exists_lt_subset_ball
    (isClosed_iUnion_of_finite fun i => isClosed_closedBall (x := P.centre i) (ε := P.radius i))
    (iUnion_subset P.closedBall_subset)
  obtain ⟨f, hf, hfn, hfr, hfψ⟩ := ((Jordan.isTurn_mulLeft (P.start none)).symm.trans
    (Jordan.IsTurn.trans ⟨φ, hφ, Circle.homeomorphOfOrderIso_exp _ hφ⟩
      (Jordan.isTurn_mulLeft (P.start none)))).exists_isotopicB_eq hr
  have hfi : ∀ i, ∀ z ∈ closedBall (P.centre i) (P.radius i), f z = z := fun i z hz =>
    hfr z (mem_ball_zero_iff.1 (hPr (mem_iUnion.2 ⟨i, hz⟩))).le
  have hrim : ∀ u : Circle, P.circleMap none u = u := fun u => by simp [HoledDisc.circleMap]
  have hfp : ∀ t, f (P.point none t) = P.point none (φ t) := fun t => by
    rw [HoledDisc.point_eq, HoledDisc.point_eq, hrim, hrim, hfψ, Homeomorph.trans_apply,
      Homeomorph.trans_apply, ← Circle.homeomorphOfOrderIso_exp φ hφ]
    exact congrArg (fun u => ((P.start none * Circle.homeomorphOfOrderIso φ hφ u : Circle) : ℂ))
      ((Homeomorph.mulLeft (P.start none)).symm_apply_apply (Circle.exp t))
  have hmem : ∀ {z : ℂ} {i}, f z ∈ closedBall (P.centre i) (P.radius i) ↔
      z ∈ closedBall (P.centre i) (P.radius i) := fun {z i} =>
    ⟨fun h => f.injective (hfi i _ h) ▸ h, fun h => (hfi i z h).symm ▸ h⟩
  have hinner : ∀ {A}, A ⊆ P.inner → f '' A ⊆ P.inner := fun {A} h => by
    rintro _ ⟨z, hz, rfl⟩
    have hz := h hz
    refine ⟨by rw [mem_ball_zero_iff, hfn]; exact mem_ball_zero_iff.1 hz.1, fun h' => hz.2 ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    exact mem_iUnion.2 ⟨i, hmem.1 hi⟩
  have hpoint : ∀ i t, f (P.point (some i) t) = P.point (some i) t := fun i t =>
    hfi i _ (sphere_subset_closedBall (P.range_circleMap_some i ▸ ⟨_, (P.point_eq _ t).symm⟩))
  let α : ArcEnd ι ks k → ℝ := Sum.elim θ fun y => P.angle (Sum.inr y)
  have hm : ∀ x, f (P.point (ArcDiagram.circle x) (P.angle x)) =
      P.point (ArcDiagram.circle x) (α x) := by
    rintro (q | y)
    exacts [(hfp _).trans (congrArg _ (hφθ q)), hpoint _ _]
  let P' : ArcPicture ι ks k :=
    { P.toHoledDisc with
      angle := α
      angle_mem := Sum.rec hθ' fun y => P.angle_mem _
      angle_outer := hθ
      angle_hole := P.angle_hole
      arcs := (f '' ·) '' P.arcs
      finite_arcs := P.finite_arcs.image _
      disjoint_arcs := by
        rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ h
        exact (disjoint_image_iff f.injective).2 (P.disjoint_arcs hA hB fun e => h (e ▸ rfl))
      closed_or_ends := by
        rintro _ ⟨A, hA, rfl⟩
        refine (P.closed_or_ends A hA).imp (fun h => ⟨h.1.image f, hinner h.2⟩) ?_
        rintro ⟨x, y, h, h'⟩
        refine ⟨x, y, ?_, ?_⟩
        · have := h.image f.continuous.continuousOn f.injective.injOn
          rwa [hm, hm] at this
        · have := hinner h'
          rwa [image_sdiff f.injective, image_pair, hm, hm] at this
      exists_arc := fun x => by
        obtain ⟨A, hA, hx⟩ := P.exists_arc x
        exact ⟨_, mem_image_of_mem _ hA, _, hx, hm x⟩ }
  refine ⟨P', ⟨f, hf, ?_, fun i => ?_, ?_, rfl⟩, fun q => rfl⟩
  · ext z
    rw [← f.apply_symm_apply z, f.injective.mem_set_image, mem_closedBall_zero_iff,
      mem_closedBall_zero_iff, hfn]
  · exact (image_congr (hfi i)).trans (image_id' _)
  · rintro (_ | i)
    exacts [(hfp 0).trans (by rw [hφ0]), hpoint i 0]

end BarNatan.ArcPicture
