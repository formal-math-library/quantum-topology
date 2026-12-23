/-
The enlarged fixed part of a simple fringe, and the legs of boundary fields at it.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Fringe
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Exists

/-!
# The enlarged fixed part

A connected set inside the enlarged fixed part is in the band or in one ring.  The legs of
boundary fields of a drawn network leave it, and so do the ends at coupons of an outer part.

## Main results

* `DefectTQFT.FRS.IsFringe.inside_cases`: connected sets inside.
* `DefectTQFT.FRS.IsFringe.kept_cases`: ribbons which stay inside.
* `DefectTQFT.FRS.IsOuterPart.end_out`: the ends at coupons of outer parts are outside.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G₁ V₁ E₁ G V E : Set X.carrier} {disc₁ disc : X.carrier → Net.Disc X.carrier}
  {t : X.Bulk → ℝ → ℝ} {ε : ℝ} {K₁ K : Network X}

namespace IsFringe

variable (hf : IsFringe P K₁ ε)
include hf

theorem target_half (b : X.Bulk) :
    closedBall (P.zone b).centre ((P.zone b).radius + ε) ⊆ (P.zone b).coord.target :=
  (closedBall_subset_closedBall (by linarith [hf.pos])).trans (hf.target b)

theorem one_lt_depth_of_mem_ring {b : X.Bulk} {y : X.carrier}
    (hy : y ∈ P.ring b (Iic ((P.zone b).radius + ε))) : 1 < P.depth y :=
  (hf.deep b (P.ring_mono (Iic_subset_Iic.2 (by linarith [hf.pos])) hy)).1

/-- The closure of an enlarged zone is the closed one. -/
theorem closure_ring_subset (b : X.Bulk) :
    closure (P.ring b (Iio ((P.zone b).radius + ε))) ⊆
      P.ring b (Iic ((P.zone b).radius + ε)) :=
  closure_minimal (P.ring_mono Iio_subset_Iic_self)
    (P.isCompact_ring_Iic (hf.target_half b)).isClosed

theorem zones_subset_inside : P.zones ⊆ P.inside ε :=
  iUnion_subset fun b => by
    rw [P.openPart_eq_ring]
    exact (P.ring_mono (Iio_subset_Iio (by linarith [hf.pos]))).trans
      ((subset_iUnion (fun b => P.ring b (Iio ((P.zone b).radius + ε))) b).trans
        subset_union_right)

theorem fixedPart_subset_inside : P.fixedPart ⊆ P.inside ε :=
  union_subset (fun _ hx => Or.inl (show _ < _ from
    lt_trans (show _ < (1 / 2 : ℝ) from hx) (by linarith [hf.pos]))) hf.zones_subset_inside

/-- A point inside deeper than the line lies in a ring. -/
theorem exists_ring_of_one_le {y : X.carrier} (hy : y ∈ P.inside ε) (hd : 1 ≤ P.depth y) :
    ∃ b, y ∈ P.ring b (Iio ((P.zone b).radius + ε)) := by
  rcases hy with hy | hy
  · exact absurd (show P.depth y < _ from hy) (by linarith [hf.small, hf.pos])
  · exact mem_iUnion.1 hy

/-- **A connected set inside lies in the band or in one ring.** -/
theorem inside_cases {S : Set X.carrier} (hS : IsPreconnected S) (hsub : S ⊆ P.inside ε) :
    (∀ y ∈ S, P.depth y < 1 / 2 + ε) ∨
      ∃ b, S ⊆ P.ring b (Iio ((P.zone b).radius + ε)) := by
  refine or_iff_not_imp_left.2 fun hband => ?_
  push Not at hband
  obtain ⟨y, hy, hyd⟩ := hband
  obtain ⟨b, hb⟩ := mem_iUnion.1 ((hsub hy).resolve_left (not_lt.2 hyd))
  refine ⟨b, hS.subset_left_of_subset_union (v := {x | P.depth x < 1 / 2 + ε} ∪
    ⋃ b', ⋃ (_ : b' ≠ b), P.ring b' (Iio ((P.zone b').radius + ε))) (P.isOpen_ring isOpen_Iio)
    ((isOpen_lt P.continuous_depth continuous_const).union
      (isOpen_iUnion fun b' => isOpen_iUnion fun _ => P.isOpen_ring isOpen_Iio))
    (disjoint_left.2 ?_) (fun x hx => ?_) ⟨y, hy, hb⟩⟩
  · rintro x hxb (hxd | hxr)
    · have := hf.one_lt_depth_of_mem_ring (P.ring_mono Iio_subset_Iic_self hxb)
      linarith [show P.depth x < _ from hxd, hf.small, hf.pos]
    · obtain ⟨b', hne, hxb'⟩ := mem_iUnion₂.1 hxr
      have hsub' : ∀ i, P.ring i (Iio ((P.zone i).radius + ε)) ⊆
          P.ring i (Iic ((P.zone i).radius + 2 * ε)) := fun i =>
        P.ring_mono ((Iio_subset_Iio (by linarith [hf.pos])).trans Iio_subset_Iic_self)
      exact disjoint_left.1 (hf.apart b' b hne) (hsub' b' hxb') (hsub' b hxb)
  · rcases hsub hx with h | h
    · exact Or.inr (Or.inl h)
    · obtain ⟨b', hb'⟩ := mem_iUnion.1 h
      rcases eq_or_ne b' b with rfl | hne
      · exact Or.inl hb'
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨b', hne, hb'⟩))

variable (hP : IsDrawnAlong P G₁ V₁ E₁ disc₁ K₁)
include hP

/-- The legs of boundary fields of the drawn network end outside. -/
theorem leg_out {b : X.Bdry} {ρ : Fin K₁.graph.ribbons} (hb : K₁.IsBoundaryLeg b ρ) :
    (K₁.strand ρ 1).1 ∉ P.inside ε := by
  obtain ⟨-, h1, -⟩ := hP.leg_end hb
  obtain ⟨c, -, hget⟩ := hb
  obtain ⟨x, hx, hp⟩ := K₁.leg_point (List.mem_of_getElem? hget)
  have hmem := mem_image_of_mem (K₁.plaque c) (Network.mk_level_mem_unitSquare hx false)
  have he : (K₁.strand ρ 1).1 = K₁.plaque c (x, RibbonGraphB.level false) := congrArg Prod.fst hp
  rw [he] at h1 ⊢
  rcases hf.coupon c with hsub | hd
  · exact absurd (hsub hmem) (P.notMem_zones_of_depth_lt h1)
  · exact fun hin => disjoint_left.1 hd hmem (subset_closure hin)

/-- **A ribbon of the drawn network which stays inside** is in the outer half of the collar or in
one ring. -/
theorem kept_cases {ρ : Fin K₁.graph.ribbons} (hT : K₁.outsideTimes (P.inside ε) ρ = ∅) :
    (∀ s ∈ Icc (0 : ℝ) 1, P.depth (K₁.strand ρ s).1 < 1 / 2) ∨
      ∃ b, ∀ s ∈ Icc (0 : ℝ) 1,
        (K₁.strand ρ s).1 ∈ P.ring b (Iic ((P.zone b).radius + ε)) := by
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, (K₁.strand ρ s).1 ∈ P.inside ε := fun s hs => by
    by_contra h
    exact (eq_empty_iff_forall_notMem.1 hT) s ⟨hs, h⟩
  rcases hf.inside_cases (isPreconnected_Icc.image _ (K₁.continuousOn_fst_strand ρ))
    (by rintro _ ⟨s, hs, rfl⟩; exact hin s hs) with h | ⟨b, h⟩
  · refine Or.inl fun s hs => lt_of_not_ge fun hge => ?_
    have hlt : P.depth (K₁.strand ρ s).1 < 1 := by
      linarith [h _ (mem_image_of_mem _ hs), hf.small, hf.pos]
    obtain ⟨b, hb, -⟩ := hP.strand_leg hs hge hlt
    exact hf.leg_out hP hb (hin 1 (right_mem_Icc.2 zero_le_one))
  · exact Or.inr ⟨b, fun s hs => P.ring_mono Iio_subset_Iic_self (h (mem_image_of_mem _ hs))⟩

end IsFringe

namespace IsOuterPart

/-- The ends at coupons of an outer part are outside. -/
theorem end_out (hK : IsOuterPart P G V E disc t ε K₁ K) {c : Fin K.graph.coupons} {top e : Bool}
    {r : Fin K.graph.ribbons} (h : (r, e) ∈ K.graph.legs c top) :
    (K.strand r (RibbonGraphB.level e)).1 ∉ P.inside ε := by
  obtain ⟨x, hx, hp⟩ := K.leg_point h
  rw [hp]
  exact fun hin => disjoint_left.1 (hK.coupon c).1
    (mem_image_of_mem _ (Network.mk_level_mem_unitSquare hx top)) (subset_closure hin)

end IsOuterPart

end DefectTQFT.FRS

end
