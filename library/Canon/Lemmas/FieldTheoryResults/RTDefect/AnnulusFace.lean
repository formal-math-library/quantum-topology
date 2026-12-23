/-
Faces of connected sets across an annulus.
-/
import Canon.Lemmas.Manifold.SphereRadialMap
import Canon.Lemmas.Surface.PlaneDiscs

/-!
# Faces across an annulus

A bounded component of the complement of a closed connected set of the plane is a plane.  So a
compact connected set of an annulus which joins its two rims cuts it into planes, whatever its
shape.

Route: read the annulus in the plane by polar coordinates; the set with the inside of the inner
circle and the outside of the outer one is closed and connected.

## Main results

* `FieldTheoryResults.RTDefect.nonempty_homeomorph_boundedFace`: bounded faces of connected sets.
* `FieldTheoryResults.RTDefect.nonempty_homeomorph_annulusFace`: faces in an annulus.
-/

open Set Metric Topology Function

namespace FieldTheoryResults.RTDefect

/-- **A bounded component of the complement of a closed connected plane set is a plane.** -/
theorem nonempty_homeomorph_boundedFace {F : Set ℂ} (hF : IsClosed F) (hFc : IsPreconnected F)
    (hne : F.Nonempty) {x : ℂ} (hx : x ∉ F)
    (hb : Bornology.IsBounded (connectedComponentIn Fᶜ x)) :
    Nonempty (connectedComponentIn Fᶜ x ≃ₜ ℝ × ℝ) := by
  obtain ⟨ψ, hψ, hr⟩ := Surface.exists_isOpenEmbedding_range_eq
    hF.isOpen_compl.connectedComponentIn
    ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩ hb
    (Surface.isPreconnected_compl_connectedComponentIn hF hFc hne x)
  exact ⟨((Homeomorph.setCongr hr.symm).trans hψ.isEmbedding.toHomeomorph.symm).trans
    Complex.equivRealProdCLM.toHomeomorph⟩

/-- The point of the plane of a logarithmic radius and an angle. -/
noncomputable def annulusPoint (q : ℝ × Circle) : ℂ :=
  (Real.exp q.1 : ℂ) * (q.2 : ℂ)

/-- The norm of a point of an annulus. -/
theorem norm_annulusPoint (q : ℝ × Circle) : ‖annulusPoint q‖ = Real.exp q.1 := by
  simp [annulusPoint, Circle.norm_coe]

/-- The plane is read off the origin. -/
theorem exists_annulusPoint_eq {w : ℂ} (hw : w ≠ 0) : ∃ q, annulusPoint q = w := by
  obtain ⟨p, hp⟩ := (Manifold.SphereRadial.polarHomeomorph (E := ℂ)).surjective ⟨w, hw⟩
  refine ⟨(p.2, ⟨p.1.1, p.1.2⟩), ?_⟩
  exact Complex.real_smul.symm.trans (congrArg Subtype.val hp)

/-- The annulus is open in the plane. -/
theorem isOpenEmbedding_annulusPoint : IsOpenEmbedding annulusPoint := by
  let e : ℝ × Circle ≃ₜ {w : ℂ // w ≠ 0} :=
    ((Homeomorph.prodComm ℝ Circle).trans
      ((Homeomorph.setCongr (Submonoid.coe_unitSphere ℂ)).prodCongr
        (Homeomorph.refl ℝ))).trans Manifold.SphereRadial.polarHomeomorph
  have he : annulusPoint = Subtype.val ∘ e := funext fun q => Complex.real_smul.symm
  rw [he]
  exact (isOpen_ne.isOpenEmbedding_subtypeVal).comp e.isOpenEmbedding

variable {a b : ℝ}

/-- The inside of a circle with the outside of a larger one and a set joining them. -/
theorem isPreconnected_rims_union {Br : Set (ℝ × Circle)} (hp : IsPreconnected Br)
    (ha : ∃ z, (a, z) ∈ Br) (hb : ∃ z, (b, z) ∈ Br) :
    IsPreconnected (closedBall (0 : ℂ) (Real.exp a) ∪ annulusPoint '' Br ∪
      (ball (0 : ℂ) (Real.exp b))ᶜ) := by
  obtain ⟨z, hz⟩ := ha
  obtain ⟨z', hz'⟩ := hb
  have hout : (ball (0 : ℂ) (Real.exp b))ᶜ = annulusPoint '' (Ici b ×ˢ univ) := by
    refine Subset.antisymm (fun w hw => ?_) ?_
    · have hw' : Real.exp b ≤ ‖w‖ := by simpa using hw
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((Real.exp_pos b).trans_le hw')
      obtain ⟨q, rfl⟩ := exists_annulusPoint_eq hw0
      rw [norm_annulusPoint, Real.exp_le_exp] at hw'
      exact ⟨q, ⟨hw', trivial⟩, rfl⟩
    · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
      simpa [norm_annulusPoint] using hq
  have hball : annulusPoint (a, z) ∈ closedBall (0 : ℂ) (Real.exp a) := by
    simp [norm_annulusPoint]
  refine ((convex_closedBall _ _).isPreconnected.union _ hball (mem_image_of_mem _ hz)
    (hp.image _ isOpenEmbedding_annulusPoint.continuous.continuousOn)).union (annulusPoint (b, z'))
    (Or.inr (mem_image_of_mem _ hz')) ?_ ?_
  · simp [norm_annulusPoint]
  · rw [hout]
    exact (isPreconnected_Ici.prod isPreconnected_univ).image _
      isOpenEmbedding_annulusPoint.continuous.continuousOn

/-- **A compact connected set joining the rims of an annulus cuts it into planes.** -/
theorem nonempty_homeomorph_annulusFace {Br : Set (ℝ × Circle)} (hc : IsCompact Br)
    (hp : IsPreconnected Br) (ha : ∃ z, (a, z) ∈ Br) (hb : ∃ z, (b, z) ∈ Br) {q : ℝ × Circle}
    (hq : q ∈ (Ioo a b ×ˢ univ) \ Br) :
    Nonempty (connectedComponentIn ((Ioo a b ×ˢ univ) \ Br) q ≃ₜ ℝ × ℝ) := by
  set F := closedBall (0 : ℂ) (Real.exp a) ∪ annulusPoint '' Br ∪ (ball (0 : ℂ) (Real.exp b))ᶜ
  set A := (Ioo a b ×ˢ (univ : Set Circle)) \ Br
  have hF : IsClosed F := (isClosed_closedBall.union
    (hc.image isOpenEmbedding_annulusPoint.continuous).isClosed).union isOpen_ball.isClosed_compl
  have himg : annulusPoint '' A = Fᶜ := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨p, ⟨⟨⟨h1, h2⟩, -⟩, h3⟩, rfl⟩ ((h | ⟨p', hp', h⟩) | h)
      · simp [norm_annulusPoint, not_le.2 h1] at h
      · exact h3 (isOpenEmbedding_annulusPoint.injective h ▸ hp')
      · simp [norm_annulusPoint, not_le.2 h2] at h
    · obtain ⟨p, rfl⟩ := exists_annulusPoint_eq (w := w) fun h => hw (Or.inl (Or.inl
        (by simp [h, Real.exp_nonneg])))
      simp only [F, mem_compl_iff, mem_union, mem_closedBall_zero_iff, mem_ball_zero_iff,
        norm_annulusPoint, Real.exp_le_exp, Real.exp_lt_exp, not_or, not_le, not_not] at hw
      exact ⟨p, ⟨⟨⟨hw.1.1, hw.2⟩, trivial⟩, fun h => hw.1.2 ⟨p, h, rfl⟩⟩, rfl⟩
  have hcomp : annulusPoint '' connectedComponentIn A q =
      connectedComponentIn Fᶜ (annulusPoint q) := by
    rw [← himg]
    refine (isOpenEmbedding_annulusPoint.continuous.continuousOn
      |>.image_connectedComponentIn_subset hq).antisymm ?_
    intro w hw
    obtain ⟨p, -, rfl⟩ := connectedComponentIn_subset _ _ hw
    refine ⟨p, ?_, rfl⟩
    have hpre : IsPreconnected
        (annulusPoint ⁻¹' connectedComponentIn (annulusPoint '' A) (annulusPoint q)) :=
      isPreconnected_connectedComponentIn.preimage_of_isOpenMap
        isOpenEmbedding_annulusPoint.injective isOpenEmbedding_annulusPoint.isOpenMap
        ((connectedComponentIn_subset _ _).trans (image_subset_range _ _))
    exact hpre.subset_connectedComponentIn
      (show annulusPoint q ∈ _ from mem_connectedComponentIn (mem_image_of_mem _ hq))
      (fun p hp => isOpenEmbedding_annulusPoint.injective.mem_set_image.1
        (connectedComponentIn_subset _ _ hp)) hw
  have hbd : Bornology.IsBounded (connectedComponentIn Fᶜ (annulusPoint q)) :=
    isBounded_ball.subset fun w hw => by
      by_contra h
      exact connectedComponentIn_subset _ _ hw (Or.inr h)
  obtain ⟨e⟩ := nonempty_homeomorph_boundedFace hF (isPreconnected_rims_union hp ha hb)
    ⟨0, Or.inl (Or.inl (mem_closedBall_self (Real.exp_nonneg a)))⟩
    (show annulusPoint q ∉ F from himg.subset (mem_image_of_mem _ hq)) hbd
  exact ⟨((isOpenEmbedding_annulusPoint.isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr hcomp)).trans e⟩

end FieldTheoryResults.RTDefect
