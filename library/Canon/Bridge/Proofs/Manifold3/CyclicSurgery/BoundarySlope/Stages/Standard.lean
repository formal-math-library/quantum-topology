/-
The standard position of a flat split in its filling along the surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.SplitType
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.SolidParam
import Canon.Lemmas.Manifold3.ComplexSphere.Degree
import Canon.Lemmas.Manifold3.DehnSurgeryTube

/-!
# The standard position

A flat split of a compact orientable manifold bounded by the torus has a filling along its
surface in which the meridian discs of the new solid torus end on the circles of constant angle,
so that the solid part is parametrised with the discs at fixed angle.

## Main results

* `CyclicSurgery.Split.exists_standard_position`
-/

open Set Function Metric Topology Manifold3.ComplexSphere
open scoped NNReal

noncomputable section

namespace CyclicSurgery

/-- About each point the circle is the line. -/
private theorem exists_circle_chart (θ : Circle) :
    ∃ c : OpenPartialHomeomorph Circle ℝ, θ ∈ c.source := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective θ
  obtain ⟨c, hc, hce⟩ := isLocalHomeomorph_circleExp a
  exact ⟨c.symm, by rw [hce]; exact c.map_source hc⟩

/-- The direction of the point at a place of the chart about the torus. -/
theorem unitDirection_radial (q : (Circle × Circle) × ℝ) :
    unitDirection (radial q).1 = q.1.1 := by
  refine Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (radius_pos q.2).ne') ?_)
  conv_lhs => rw [← norm_radial_fst q]
  rw [norm_mul_unitDirection]
  simp [radial]

namespace Split

/-- A flat split has a tubed position with a parametrised solid part in an orientable closed
filling along its surface. -/
theorem exists_standard_position {M : Type} [TopologicalSpace M] [CompactSpace M] (S : Split M)
    (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0)) :
    ∃ (W : Type) (_ : TopologicalSpace W) (j : M → W) (P : TubedPosition W) (_ : P.SolidParam),
      T2Space W ∧ CompactSpace W ∧ SecondCountableTopology W ∧
      Canon.manifoldInterior 3 W = univ ∧ Canon.IsOrientableManifold 3 W ∧
      IsClosedEmbedding j ∧ P.num = S.num ∧ P.pieceOne = j '' S.pieceOne ∧
      P.pieceTwo = j '' S.pieceTwo ∧ P.solid ∩ range j = j '' range S.torus ∧
      (∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r))) ∧
      (∀ x ∈ P.surface, x ∉ range P.chart →
        ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
          ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0)) := by
  have := hor.1.t2Space
  have hτ : IsClosedEmbedding S.torus := S.torus.continuous.isClosedEmbedding
    (S.isOpenEmbedding_collar.injective.comp fun p q h => congrArg Prod.fst h)
  have hgl := Manifold3.isDehnFillingGluing_gluedSpace_of_unique (ι := Unit) hτ
  have hW := hgl.isDehnFilling_of_subset_boundary
    (TopManifold.IsTopologicalManifold.ofOther hor.1) fun _ => hbd.subset
  let W := GluedSpace S.torus Manifold3.torusToSolidTorus
  let j : M → W := GluedSpace.inl S.torus Manifold3.torusToSolidTorus
  let g : closedBall (0 : ℂ) 1 × Circle → W :=
    GluedSpace.inr S.torus Manifold3.torusToSolidTorus
  have hWm := hW.isTopologicalManifold_filling
  have := hWm.t2Space
  have hWint : Canon.manifoldInterior 3 W = univ :=
    eq_univ_of_forall (hWm.boundary_eq_empty_iff.1
      (hW.boundary_eq_empty (by rw [iUnion_const, hbd])))
  have hseam : ∀ (z : ℂ) (hz : ‖z‖ = 1) (θ : Circle),
      g (⟨z, mem_closedBall_zero_iff.2 hz.le⟩, θ) = j (S.torus (unitDirection z, θ)) :=
    fun z hz θ => by
      rw [show j (S.torus (unitDirection z, θ)) =
        g (Manifold3.torusToSolidTorus (unitDirection z, θ)) from GluedSpace.inl_seam _]
      refine congrArg g (Prod.ext (Subtype.ext ?_) rfl)
      simpa [Manifold3.torusToSolidTorus, SolidTorusExtension.circleToDisc, hz] using
        (norm_mul_unitDirection z).symm
  have hj : IsClosedEmbedding j := hgl.1
  have hg : IsClosedEmbedding g := hgl.2.1 ()
  have hnorm : ∀ x, g x ∈ range j ↔ ‖(x.1 : ℂ)‖ = 1 := hgl.apply_mem_range_iff_norm_eq_one ()
  have hint : range j ∩ range g = j '' range S.torus := hgl.2.2.2.2.1 ()
  have hcov : range j ∪ range g = univ := by simpa [iUnion_const] using hgl.2.2.2.1
  have hpre : ∀ {n}, j n ∈ range g → ∃ q, S.collar (q, 0) = n := fun {n} h => by
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hint.subset ⟨mem_range_self n, h⟩
    exact ⟨q, hj.injective hq⟩
  let toDisc : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨((max 1 ‖z‖)⁻¹ : ℝ) • z, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_max_right _ _⟩
  have htoDisc : ∀ z, ‖z‖ ≤ 1 → (toDisc z : ℂ) = z := fun z hz => by simp [toDisc, hz]
  let hat : ℂ × Circle → W := fun x =>
    if ‖x.1‖ ≤ 1 then g (toDisc x.1, x.2)
    else j (S.collar ((unitDirection x.1, x.2), (‖x.1‖ - 1).toNNReal))
  have hin : ∀ x : ℂ × Circle, ‖x.1‖ ≤ 1 → hat x = g (toDisc x.1, x.2) := fun x hx => if_pos hx
  have hout : ∀ x : ℂ × Circle, 1 ≤ ‖x.1‖ →
      hat x = j (S.collar ((unitDirection x.1, x.2), (‖x.1‖ - 1).toNNReal)) := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · rw [hin x h.ge, ← h, sub_self, Real.toNNReal_zero]
      refine (congrArg (fun y => g (y, x.2)) (Subtype.ext (htoDisc x.1 h.ge) :
        toDisc x.1 = ⟨x.1, mem_closedBall_zero_iff.2 h.ge⟩)).trans ?_
      exact hseam _ h.symm _
  have hcont : Continuous hat := by
    have hd : Continuous toDisc := Continuous.subtype_mk (Continuous.smul
      (Continuous.inv₀ (continuous_const.max continuous_norm) fun z => by positivity)
        continuous_id) _
    refine continuous_if_le (continuous_norm.comp continuous_fst) continuous_const
      (hg.continuous.comp ((hd.comp continuous_fst).prodMk continuous_snd)).continuousOn ?_
      fun x hx => ?_
    · refine hj.continuous.comp_continuousOn (S.isOpenEmbedding_collar.continuous.comp_continuousOn
        ((ContinuousOn.prodMk (fun x hx => ?_) continuous_snd.continuousOn).prodMk
          (by fun_prop : Continuous fun x : ℂ × Circle => (‖x.1‖ - 1).toNNReal).continuousOn))
      have hx0 : x.1 ≠ 0 := norm_ne_zero_iff.1 (lt_of_lt_of_le one_pos hx).ne'
      exact ((continuousAt_unitDirection hx0).comp continuousAt_fst).continuousWithinAt
    · exact ((hin x hx.le).symm.trans (hout x hx.ge) :)
  have hinj : Injective hat := by
    rintro ⟨z, θ⟩ ⟨w, η⟩ h
    have key : ∀ (z w : ℂ) (θ η : Circle), ‖z‖ ≤ 1 → 1 < ‖w‖ → hat (z, θ) ≠ hat (w, η) := by
      intro z w θ η hz hw h
      rw [hin _ hz, hout _ hw.le] at h
      obtain ⟨q, hq⟩ := hpre ⟨_, h⟩
      have := congrArg Prod.snd (S.isOpenEmbedding_collar.injective hq)
      rw [eq_comm, Real.toNNReal_eq_zero] at this
      linarith
    rcases le_or_gt ‖z‖ 1 with hz | hz <;> rcases le_or_gt ‖w‖ 1 with hw | hw
    · rw [hin _ hz, hin _ hw] at h
      have h' := hg.injective h
      simp only [Prod.mk.injEq] at h'
      rw [← htoDisc z hz, ← htoDisc w hw, h'.1, h'.2]
    · exact absurd h (key z w θ η hz hw)
    · exact absurd h.symm (key w z η θ hw hz)
    · rw [hout _ hz.le, hout _ hw.le] at h
      have h' := S.isOpenEmbedding_collar.injective (hj.injective h)
      simp only [Prod.mk.injEq] at h'
      have hn : ‖z‖ = ‖w‖ := by
        have := congrArg NNReal.toReal h'.2
        rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)] at this
        linarith
      rw [← norm_mul_unitDirection z, ← norm_mul_unitDirection w, hn, h'.1.1, h'.1.2]
  have hhat : IsOpenEmbedding hat := by
    refine .of_continuous_injective_isOpenMap hcont hinj
      (Canon.isOpenMap_of_injective_interior (n := 3) (fun x => ?_)
        (fun y => hWint ▸ mem_univ y) hcont hinj)
    obtain ⟨c, hc⟩ := exists_circle_chart x.2
    let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
    exact ⟨((OpenPartialHomeomorph.refl ℂ).prod c).trans L.toHomeomorph.toOpenPartialHomeomorph,
      by simp [hc]⟩
  -- membership, in the filling
  have hsolid : ∀ x, hat x ∈ range g ↔ ‖x.1‖ ≤ 1 := fun x => by
    refine ⟨fun h => not_lt.1 fun hx => ?_, fun h => ⟨_, (hin x h).symm⟩⟩
    rw [hout x hx.le] at h
    obtain ⟨q, hq⟩ := hpre h
    have := congrArg Prod.snd (S.isOpenEmbedding_collar.injective hq)
    rw [eq_comm, Real.toNNReal_eq_zero] at this
    linarith
  have hpiece : ∀ (Q : Set M) (p : Circle → Prop),
      (∀ q, S.collar q ∈ Q ↔ p q.1.2) → ∀ q, hat (radial q) ∈ j '' Q ↔ 0 ≤ q.2 ∧ p q.1.2 := by
    intro Q p hQ q
    rcases le_or_gt 0 q.2 with hq | hq
    · rw [hout _ (by rw [norm_radial_fst]; exact one_le_radius_iff.2 hq),
        hj.injective.mem_set_image, hQ, and_iff_right hq]
      rfl
    · refine iff_of_false (fun h => ?_) fun h => absurd h.1 (not_le.2 hq)
      have h1 : ‖(radial q).1‖ ≤ 1 := by rw [norm_radial_fst]; exact radius_le_one_iff.2 hq.le
      rw [hin _ h1] at h
      have h2 := (hnorm _).1 (image_subset_range _ _ h)
      rw [show ((toDisc (radial q).1 : closedBall (0 : ℂ) 1) : ℂ) = (radial q).1 from htoDisc _ h1,
        norm_radial_fst] at h2
      exact (not_le.2 hq) (one_le_radius_iff.1 h2.ge)
  have hradial : IsOpenEmbedding radial := by
    have hinj : Injective radial := fun p q h => by
      have h1 : radius p.2 = radius q.2 := by rw [← norm_radial_fst, h, norm_radial_fst]
      have h2 : p.2 = q.2 := by
        rcases le_total 0 p.2 with hp | hp
        · have hq := one_le_radius_iff.1 (h1 ▸ one_le_radius_iff.2 hp)
          rw [radius_of_nonneg hp, radius_of_nonneg hq] at h1
          linarith
        · have hq := radius_le_one_iff.1 (h1 ▸ radius_le_one_iff.2 hp)
          rw [radius_of_nonpos hp, radius_of_nonpos hq,
            div_eq_div_iff (by linarith) (by linarith)] at h1
          linarith
      exact Prod.ext (Prod.ext (by rw [← unitDirection_radial, h, unitDirection_radial])
        (congrArg Prod.snd h :)) h2
    refine .of_continuous_injective_isOpenMap continuous_radial hinj
      (Canon.isOpenMap_of_injective_interior (n := 3) (fun x => ?_) (fun x => ?_)
        continuous_radial hinj)
    · obtain ⟨a, ha⟩ := exists_circle_chart x.1.1
      obtain ⟨b, hb⟩ := exists_circle_chart x.1.2
      let L : ((ℝ × ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        ContinuousLinearEquiv.ofFinrankEq (by simp)
      exact ⟨((a.prod b).prod (OpenPartialHomeomorph.refl ℝ)).trans
        L.toHomeomorph.toOpenPartialHomeomorph, by simp [ha, hb]⟩
    · obtain ⟨c, hc⟩ := exists_circle_chart x.2
      let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
      exact ⟨((OpenPartialHomeomorph.refl ℂ).prod c).trans L.toHomeomorph.toOpenPartialHomeomorph,
        by simp [hc]⟩
  have hpos : ∀ q (r : ℝ≥0), hat (radial (q, (r : ℝ))) = j (S.collar (q, r)) := fun q r => by
    rw [hout _ (by rw [norm_radial_fst]; exact one_le_radius_iff.2 r.coe_nonneg), norm_radial_fst,
      unitDirection_radial, radius_of_nonneg r.coe_nonneg, add_sub_cancel_left, Real.toNNReal_coe]
    rfl
  refine ⟨W, inferInstance, j, {
      solid := range g
      pieceOne := j '' S.pieceOne
      pieceTwo := j '' S.pieceTwo
      isClosed_solid := hg.isClosed_range
      isClosed_pieceOne := hj.isClosedMap _ S.isClosed_pieceOne
      isClosed_pieceTwo := hj.isClosedMap _ S.isClosed_pieceTwo
      union_eq_univ := by
        rw [union_assoc, ← image_union, S.union_eq_univ, image_univ, union_comm, hcov]
      num := S.num
      num_pos := S.num_pos
      chart := hat ∘ radial
      isOpenEmbedding_chart := hhat.comp hradial
      chart_mem_solid := fun q => by
        rw [Function.comp_apply, hsolid, norm_radial_fst, radius_le_one_iff]
      chart_mem_pieceOne := hpiece _ (fun θ => ((θ : ℂ) ^ S.num).im ≤ 0) S.collar_mem_pieceOne
      chart_mem_pieceTwo := hpiece _ (fun θ => 0 ≤ ((θ : ℂ) ^ S.num).im) S.collar_mem_pieceTwo
      solid_inter := by
        rintro x ⟨⟨⟨z, θ⟩, rfl⟩, h⟩
        rw [← image_union, S.union_eq_univ, image_univ] at h
        have hz := (hnorm _).1 h
        refine ⟨((unitDirection z, θ), 0), ?_⟩
        rw [Function.comp_apply, show radial ((unitDirection (z : ℂ), θ), (0 : ℝ)) = ((z : ℂ), θ)
          from Prod.ext (by simpa [radial, radius, hz] using norm_mul_unitDirection (z : ℂ)) rfl,
          hin _ (le_of_eq hz)]
        exact congrArg (fun y => g (y, θ)) (Subtype.ext (htoDisc _ (le_of_eq hz))) },
    ⟨hat, hhat, fun q => rfl, hsolid, ?_⟩, inferInstance, hW.compactSpace_filling,
    hWm.secondCountableTopology, hWint, hW.isOrientableManifold hor, hj, rfl, rfl, rfl,
    (inter_comm _ _).trans hint, ?_, ?_⟩
  · rintro _ ⟨⟨z, θ⟩, rfl⟩
    exact ⟨((z : ℂ), θ), (hin _ (mem_closedBall_zero_iff.1 z.2)).trans
      (congrArg (fun y => g (y, θ)) (Subtype.ext (htoDisc _ (mem_closedBall_zero_iff.1 z.2))))⟩
  · exact hpos
  · exact S.exists_flat_chart_image hj rfl rfl ((inter_comm _ _).trans hint) hpos hflat

end Split

end CyclicSurgery
