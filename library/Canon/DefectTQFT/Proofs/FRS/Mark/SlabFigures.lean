/-
Figures and planar parts of networks moved in a slab.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.ShrinkMotion
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Level

/-!
# Figures of networks moved in a slab

A slide and the slide of the reversed isotopy undo each other on figures, so agreement of two
networks can be read before or after a slide.  A network whose figure is in the slice over an open
set has all its ribbons there in the slice, and a planar part in the slice moves as the slice does.

## Main results

* `DefectTQFT.FRS.movePoint_slabLift_symm`: the two slides undo each other.
* `DefectTQFT.FRS.Network.strandFigure_eq_slabMotion`: a network is the slide of its slide back.
* `DefectTQFT.FRS.Network.IsInRegion.slice_of_figure`: the slice from the figure.
* `DefectTQFT.FRS.Network.IsPlanarIn.slabMotion`: planar parts move along.
* `DefectTQFT.FRS.Network.mem_trace_slabMotion_iff`: the points over a point in the slice.
-/

open CategoryTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) (a b : ℝ)

omit [RightRigidCategory C] in
/-- The slide of the reversed isotopy is the inverse slide. -/
theorem slabLift_symm_eq :
    slabLift ψ.symm (heightCutoff a b) (contDiff_heightCutoff a b) 1 =
      (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1).symm :=
  Diffeomorph.ext fun _ => rfl

omit [RightRigidCategory C] in
/-- **A slide and the slide back undo each other** on coloured points. -/
theorem movePoint_slabLift_symm (z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
    TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :
    movePoint (slabLift ψ.symm (heightCutoff a b) (contDiff_heightCutoff a b) 1)
      (movePoint (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1) z) = z := by
  rw [slabLift_symm_eq]
  set Φ := slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1
  exact Network.figurePoint_ext (Φ.symm_apply_apply _) (Network.mfderiv_symm_mfderiv Φ z.1 z.2.1)
    (Network.mfderiv_symm_mfderiv Φ z.1 z.2.2.1)

omit [RightRigidCategory C] in
/-- The slide back and the slide undo each other on coloured points. -/
theorem movePoint_slabLift_of_symm (z : Σ x : X.carrier × ℝ,
    TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :
    movePoint (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1)
      (movePoint (slabLift ψ.symm (heightCutoff a b) (contDiff_heightCutoff a b) 1) z) = z :=
  movePoint_slabLift_symm ψ.symm a b z

variable {a b} (N : Network X) (ha : 0 < a) (hab : a < b)
  (hb : ∀ x ∈ ψ.support, b ^ 2 < D.height x)

include hb in
/-- The ribbons of a moved network in the region. -/
theorem Network.strandFigure_slabMotion :
    (N.slabMotion ψ ha hab).moved.strandFigure D.height =
      movePoint (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1) ''
        N.strandFigure D.height := by
  refine (N.slabMotion ψ ha hab).strandFigure_moved fun p => ?_
  show (slabLift ψ _ (contDiff_heightCutoff a b) 1 p).2 ^ 2 <
    D.height (slabLift ψ _ (contDiff_heightCutoff a b) 1 p).1 ↔ _
  by_cases hp : p.1 ∈ ψ.support ∧ |p.2| < b
  · have hlt : p.2 ^ 2 < b ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2]
    rw [slabLift_apply]
    exact iff_of_true (hlt.trans (hb _ (ψ.mapsTo_support _ hp.1))) (hlt.trans (hb _ hp.1))
  · rw [slabLift_eq_self]
    rcases not_and_or.1 hp with h' | h'
    exacts [Or.inl h', Or.inr (heightCutoff_of_le_abs ha.le hab (not_lt.1 h'))]

include hb in
/-- **A network is the slide of its slide back**, as far as figures go. -/
theorem Network.strandFigure_eq_slabMotion :
    N.strandFigure D.height =
        movePoint (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1) ''
          (N.slabMotion ψ.symm ha hab).moved.strandFigure D.height ∧
      N.couponFigure = (fun w => (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1 ∘ w.1,
        w.2)) '' (N.slabMotion ψ.symm ha hab).moved.couponFigure := by
  constructor
  · rw [N.strandFigure_slabMotion ψ.symm ha hab hb, image_image]
    exact ((image_congr fun z _ => movePoint_slabLift_of_symm ψ a b z).trans (image_id _)).symm
  · rw [(N.slabMotion ψ.symm ha hab).couponFigure_moved, image_image]
    refine (Eq.trans (image_congr (g := id) fun w _ => ?_) (image_id _)).symm
    refine Prod.ext (funext fun q => ?_) rfl
    exact Prod.ext (ψ.right_inv _ _) rfl

/-- **The slice from the figure.** If the figure is in the slice over an open set, so are all
ribbons there. -/
theorem Network.IsInRegion.slice_of_figure {N : Network X} (hN : N.IsInRegion D)
    {U : Set X.carrier} (hU : IsOpen U)
    (h : ∀ z ∈ N.strandFigure D.height, z.1.1 ∈ U → z.1.2 = 0) :
    ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ U → (N.strand r s).2 = 0 := by
  intro r s hs hx
  by_contra hne
  have hcont := (N.strand_contMDiffOn r).continuousOn s hs
  have hev : ∀ᶠ u in 𝓝[Ioo 0 1] s, (N.strand r u).1 ∈ U ∧ (N.strand r u).2 ≠ 0 :=
    ((hcont.fst.eventually_mem (hU.mem_nhds hx)).and (hcont.snd.eventually_ne hne)).filter_mono
      (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have : (𝓝[Ioo (0 : ℝ) 1] s).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact hs
  obtain ⟨u, ⟨h1, h2⟩, hu⟩ := (hev.and self_mem_nhdsWithin).exists
  exact h2 (h ⟨N.strand r u, (1 : ℝ) • curveVelocity (N.strand r) u,
    (1 : ℝ) • N.framing r u + (0 : ℝ) • curveVelocity (N.strand r) u, N.colouring.ribbon r⟩
    ⟨r, u, Ioo_subset_Icc_self hu, hN.inner r u hu, 1, one_pos, 1, one_pos, 0, rfl⟩ h1)

variable {N}

/-- **Planar parts move along**, where the moved ribbons are known to be in the slice. -/
theorem Network.IsPlanarIn.slabMotion {T U : Set X.carrier} (h : N.IsPlanarIn T)
    (hiff : ∀ x, ψ.toFun 1 x ∈ U ↔ x ∈ T)
    (hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ((N.slabMotion ψ ha hab).moved.strand r s).1 ∈ U →
      ((N.slabMotion ψ ha hab).moved.strand r s).2 = 0) :
    (N.slabMotion ψ ha hab).moved.IsPlanarIn U := by
  have hstr : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ((N.slabMotion ψ ha hab).moved.strand r s).1 ∈ U →
      (N.strand r s).2 = 0 ∧ (N.strand r s).1 ∈ T := fun r s hs hx => by
    have h0 := hslice r s hs hx
    rw [N.slabMotion_strand ψ ha hab r s] at h0 hx
    have h0' : (N.strand r s).2 = 0 := h0
    rw [h0', heightCutoff_of_abs_le ha.le hab (by simpa using ha.le)] at hx
    exact ⟨h0', (hiff _).1 hx⟩
  refine ⟨fun c q hq hx => ?_, fun c q hq hx => h.coupon c q hq ((hiff _).1 hx), hslice,
    fun r s hs hx => ?_, fun r s hs hx => h.colour r s hs (hstr r s hs hx).2⟩
  · rintro _ ⟨q', hq', rfl⟩
    exact (hiff _).2 (h.coupon_subset c q hq ((hiff _).1 hx) (mem_image_of_mem _ hq'))
  · obtain ⟨h0, hT⟩ := hstr r s hs hx
    show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1) (N.strand r s)
      (N.framing r s) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1)
    rw [h.framing r s hs hT]
    exact (mfderiv_slabLift_one ψ (contDiff_heightCutoff a b)
      (heightCutoff_eventuallyEq ha.le hab (by rw [h0, abs_zero]; exact ha)) _).trans
      (Prod.ext (ContinuousLinearMap.map_zero _) rfl)

/-- **The points over a point in the slice** move as the slice does. -/
theorem Network.mem_trace_slabMotion_iff {x : X.carrier}
    (h : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ((N.slabMotion ψ ha hab).moved.strand r s).1 = ψ.toFun 1 x ∨
      (N.strand r s).1 = x → (N.strand r s).2 = 0) :
    ψ.toFun 1 x ∈ (N.slabMotion ψ ha hab).moved.trace ↔ x ∈ N.trace := by
  simp only [Network.trace, mem_union, mem_iUnion, mem_image]
  have key : ∀ r, ∀ s, (N.strand r s).2 = 0 →
      ((N.slabMotion ψ ha hab).moved.strand r s).1 = ψ.toFun 1 (N.strand r s).1 := fun r s h0 => by
    rw [N.slabMotion_strand ψ ha hab r s, h0,
      heightCutoff_of_abs_le ha.le hab (by simpa using ha.le)]
  refine or_congr (exists_congr fun c => exists_congr fun q => and_congr_right fun _ =>
    (ψ.diffeo 1).injective.eq_iff) (exists_congr fun r => exists_congr fun s =>
      and_congr_right fun hs => ⟨fun e => (ψ.diffeo 1).injective ?_, fun e => ?_⟩)
  · exact (key r s (h r s hs (Or.inl e))).symm.trans e
  · exact (key r s (h r s hs (Or.inr e))).trans (congrArg (ψ.toFun 1) e)

end DefectTQFT.FRS

end
