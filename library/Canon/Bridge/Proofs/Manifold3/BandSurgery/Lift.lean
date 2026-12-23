/-
Lifts of circle maps off a surface after surgery along a band.
-/
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Band
import Canon.Manifold3.Hierarchy.Proofs.Bounded.SlabLift

/-!
# Lifts off a surface after surgery along a band

Both ends of the band approach a connected surface from its positive side, across which the jump
of a lift is one constant. Adding it inside the tube gives a lift off the surgered surface.

## Main results

* `Canon.SlabBand.exists_lift_surface`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

open BandModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}

/-- A band for surgery whose level is the height in a slab of the surface. -/
structure SlabBand (S : Set M) extends SurgeryBand S where
  /-- The level at the height one. -/
  width : ℝ
  /-- The slab. -/
  slab : S × Ioo (-1 : ℝ) 1 → M
  width_pos : 0 < width
  isOpenEmbedding : IsOpenEmbedding slab
  dom_eq : dom = range slab
  slab_zero : ∀ s : S, slab (s, ⟨0, by norm_num⟩) = s
  level_slab : ∀ p, level (slab p) = width * p.2
  slab_mem_boundary : ∀ p, slab p ∈ manifoldBoundary 3 M ↔ (p.1 : M) ∈ manifoldBoundary 3 M

namespace SlabBand

variable (B : SlabBand S)

/-- The tube without its ends. -/
def tube : Set M :=
  {x | x ∈ B.chart.source ∧ B.coord x 1 ∈ Ioo (0 : ℝ) 1 ∧ B.fn x < 0}

theorem slab_mem_dom (p : S × Ioo (-1 : ℝ) 1) : B.slab p ∈ B.dom :=
  B.dom_eq.ge (mem_range_self p)

theorem slab_mem_iff (p : S × Ioo (-1 : ℝ) 1) : B.slab p ∈ S ↔ (p.2 : ℝ) = 0 := by
  have h : B.level (B.slab p) = 0 ↔ (p.2 : ℝ) = 0 := by
    rw [B.level_slab, mul_eq_zero, or_iff_right B.width_pos.ne']
  exact ⟨fun hp => h.1 (B.eq_zero.le hp).2,
    fun hp => B.eq_zero.ge ⟨B.slab_mem_dom p, h.2 hp⟩⟩

theorem tube_subset_core : B.tube ⊆ B.core := fun x ⟨hx, hm, hneg⟩ => by
  refine B.mem_core_iff.2 ⟨hx, ⟨by linarith [hm.1, B.margin_pos], by linarith [hm.2, B.margin_pos]⟩,
    not_lt.1 fun hr => ?_⟩
  rw [B.fn_of_source hx, fn_eq_of_notMem_core B.margin_pos (.inr hr.le)] at hneg
  exact lt_asymm hneg (crossLevel_pos hm)

/-- A map to the circle with a lift off a connected surface has one off the surgered surface. -/
theorem exists_lift_surface [T2Space M] (hS : IsClosed S) (hc : IsConnected S) (f : C(M, Circle))
    {θ : M → ℝ} (hθ : ContinuousOn θ Sᶜ) (hθf : ∀ x ∉ S, Circle.exp (θ x) = f x) :
    ∃ θ' : M → ℝ, ContinuousOn θ' B.surfaceᶜ ∧ ∀ x ∉ B.surface, Circle.exp (θ' x) = f x := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hc.isPreconnected
  have hcont : ∀ x ∈ B.chart.source, ContinuousAt B.coord x := fun x hx =>
    continuous_subtype_val.continuousAt.comp (B.chart.continuousAt hx)
  have hΩ : IsOpen B.tube := by
    let O : Set (EuclideanHalfSpace 3) :=
      {p | p.1 1 ∈ Ioo (0 : ℝ) 1 ∧ BandModel.fn B.margin p.1 < 0}
    have hO : IsOpen O :=
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : EuclideanHalfSpace 3 => p.1 1)).inter
        (isOpen_Iio.preimage (contDiff_fn.continuous.comp continuous_subtype_val))
    convert B.chart.isOpen_inter_preimage hO using 1
    ext x
    exact ⟨fun ⟨h, hm, hn⟩ => ⟨h, hm, (B.fn_of_source h) ▸ hn⟩,
      fun ⟨h, hm, hn⟩ => ⟨h, hm, (B.fn_of_source h).symm ▸ hn⟩⟩
  -- the closed tube
  let A : Set (EuclideanHalfSpace 3) := {p | (p.1 1 ∈ Icc (-(B.margin / 2)) (1 + B.margin / 2) ∧
    radiusSq p.1 ≤ 1 / 2) ∧ p.1 1 ∈ Icc (0 : ℝ) 1 ∧ BandModel.fn B.margin p.1 ≤ 0}
  let T : Set M := B.chart.symm '' A
  have hT : IsClosed T :=
    (B.isCompact_image_symm (B.isClosed_coreModel.inter
      ((isClosed_Icc.preimage (by fun_prop : Continuous fun p : EuclideanHalfSpace 3 => p.1 1)).inter
        (isClosed_Iic.preimage (contDiff_fn.continuous.comp continuous_subtype_val))))
      fun p hp => hp.1).isClosed
  have hTsub : T ⊆ S ∪ B.surface ∪ B.tube := by
    rintro _ ⟨p, hp, rfl⟩
    have ht := B.coreModel_subset_target hp.1
    have hsrc := B.chart.map_target ht
    have hcoord : B.coord (B.chart.symm p) = p.1 := congrArg Subtype.val (B.chart.right_inv ht)
    rcases hp.2.1.1.eq_or_lt with h0 | h0
    · exact .inl (.inl (B.mem_of_end _ hsrc (.inl (by rw [B.chart.right_inv ht]; exact h0.symm))))
    rcases hp.2.1.2.eq_or_lt with h1 | h1
    · exact .inl (.inl (B.mem_of_end _ hsrc (.inr (by rw [B.chart.right_inv ht]; exact h1))))
    rcases hp.2.2.eq_or_lt with hn | hn
    · exact .inl (.inr ⟨.inr hsrc, by rwa [B.fn_of_source hsrc, hcoord]⟩)
    · exact .inr ⟨hsrc, by rw [hcoord]; exact ⟨h0, h1⟩, by rwa [B.fn_of_source hsrc, hcoord]⟩
  have hΩT : B.tube ⊆ T := fun x hx => by
    obtain ⟨hs, hm, hr⟩ := B.mem_core_iff.1 (B.tube_subset_core hx)
    exact ⟨_, ⟨⟨hm, hr⟩, Ioo_subset_Icc_self hx.2.1,
      ((B.fn_of_source hs) ▸ hx.2.2.le :)⟩, B.chart.left_inv hs⟩
  have hdisj : Disjoint B.tube S := disjoint_left.2 fun x hx hxS => by
    rcases (B.mem_iff_of_source hx.1).1 hxS with h | h
    exacts [hx.2.1.1.ne' h, hx.2.1.2.ne h]
  refine NormalSurfaces.Haken.Hierarchy.exists_lift_compl_of_germ f hS hθ hθf B.isOpenEmbedding
    B.slab_mem_iff ?_ hΩ hdisj ?_ fun p hp => ?_
  · exact fun x hx => ⟨(⟨x, hx.1⟩, ⟨0, by norm_num⟩), B.slab_zero ⟨x, hx.1⟩⟩
  · rw [show (S ∪ B.surface)ᶜ \ B.tube = (S ∪ B.surface ∪ T)ᶜ from ?_]
    · exact ((hS.union (B.isClosed_surface hS)).union hT).isOpen_compl
    ext x
    exact ⟨fun h h' => h'.elim h.1 fun hxT => (hTsub hxT).elim h.1 h.2,
      fun h => ⟨fun h' => h (.inl h'), fun h' => h (.inr (hΩT h'))⟩⟩
  -- near the old surface the tube is the positive side
  have hcore : B.slab p ∈ B.core :=
    by_contra fun h => hp.2 ((B.mem_surface_iff_of_notMem_core h).2 hp.1)
  have hsrc := B.core_subset hcore
  have hneg : BandModel.fn B.margin (B.coord (B.slab p)) < 0 := by
    refine lt_of_le_of_ne ((fn_le_crossLevel _ _).trans_eq ?_) fun h =>
      hp.2 ⟨.inr hsrc, (B.fn_of_source hsrc).trans h⟩
    rcases (B.mem_iff_of_source hsrc).1 hp.1 with h | h <;> rw [h]
    exacts [crossLevel_zero B.margin_pos B.margin_lt, crossLevel_one B.margin_pos B.margin_lt]
  have hs := B.isOpenEmbedding.continuous
  have hev1 : ∀ᶠ q in 𝓝 p, B.slab q ∈ B.chart.source :=
    hs.continuousAt.eventually (B.chart.open_source.mem_nhds hsrc)
  have hev2 : ∀ᶠ q in 𝓝 p, BandModel.fn B.margin (B.coord (B.slab q)) < 0 :=
    ((contDiff_fn.continuous.continuousAt.comp (hcont _ hsrc)).comp hs.continuousAt).eventually
      (eventually_lt_nhds hneg)
  filter_upwards [hev1, hev2] with q hq hqn _
  have := B.width_pos
  have := B.margin_lt
  have hL := B.level_slab q
  constructor
  · rintro ⟨-, hm, -⟩
    have : 0 < B.level (B.slab q) := by
      rcases B.level_eq _ hq (B.slab_mem_dom q) with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · exact hm.1
      · exact sub_pos.2 hm.2
    rw [hL] at this
    exact pos_of_mul_pos_right (by linarith) B.width_pos.le
  · intro ht
    refine ⟨hq, ?_, (B.fn_of_source hq).trans_lt hqn⟩
    have hpos : 0 < B.level (B.slab q) := hL ▸ mul_pos B.width_pos ht
    rcases B.level_eq _ hq (B.slab_mem_dom q) with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] at hpos
    · exact ⟨hpos, by show (B.chart (B.slab q)).1 1 < 1; linarith⟩
    · exact ⟨by show 0 < (B.chart (B.slab q)).1 1; linarith, by
        show (B.chart (B.slab q)).1 1 < 1; linarith⟩

end SlabBand

end Canon

end
