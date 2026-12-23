/-
Fillings carrying splices along fringes.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carry
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Spliced
import Canon.Lemmas.DefectTQFT.FRS.Realisation.InRegion

/-!
# Fillings carrying splices along fringes

A network spliced along the fringe from a carried network in the region and an outer part is in
the region and carried: away from the enlarged fixed part it lies in the slice, with the vertical
framing.

## Main results

* `DefectTQFT.FRS.IsFringeSplice.isInRegion`, `DefectTQFT.FRS.IsFringeSplice.exists_isCarried`.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

namespace IsFringeSplice

variable {P : Model D} {G₁ V₁ E₁ G V E : Set X.carrier}
  {disc₁ disc : X.carrier → Net.Disc X.carrier} {t : X.Bulk → ℝ → ℝ} {ε : ℝ} {K₁ K H : Network X}
  (S : IsFringeSplice P G₁ V₁ E₁ disc₁ G V E disc t ε K₁ K H)
include S

/-- An outer part lies beyond depth `1 / 2`, so off the fixed part it is in the slice, with the
vertical framing. -/
theorem outer_vertical {r : Fin K.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hout : (K.strand r s).1 ∉ P.inside ε ∨ (K.strand r s).1 ∈ P.fringe ε) :
    (K.strand r s).2 = 0 ∧ K.framing r s = (0, 1) := by
  rcases hout with hout | hin
  swap
  · exact S.outer.spliceable.band r s hs hin
  rw [Model.inside, mem_union, not_or] at hout
  have hd : 1 / 2 + ε ≤ P.depth (K.strand r s).1 := not_lt.1 hout.1
  have hoff : (K.strand r s).1 ∉ ⋃ b, (P.zone b).openPart := fun h => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 h
    refine hout.2 (mem_iUnion.2 ⟨b, ?_⟩)
    rw [P.openPart_eq_ring] at hb
    exact P.ring_mono (Iio_subset_Iio (by linarith [S.fringe.pos])) hb
  have hreach : (K.strand r s).1 ∈ P.reach (⋃ b, (P.zone b).openPart)ᶜ := by
    rcases le_or_gt 1 (P.depth (K.strand r s).1) with h1 | h1
    · have hr : (K.strand r s).1 ∈ range P.push := by rw [P.range_push]; exact h1
      obtain ⟨y, hy⟩ := hr
      refine Or.inl ⟨y, fun hz => hoff ?_, hy⟩
      obtain ⟨b, hb⟩ := mem_iUnion.1 hz
      rw [← hy, P.push_zone b y ((P.zone b).openPart_subset_carrier hb)]
      exact mem_iUnion.2 ⟨b, hb⟩
    · refine Or.inr ⟨by linarith [S.fringe.pos], h1, fun hz => ?_⟩
      obtain ⟨b, hb⟩ := mem_iUnion.1 hz
      have hbd := P.proj_mem_boundary h1.le
      rw [← ModelWithCorners.compl_interior] at hbd
      exact hbd (P.zone_interior b ((P.zone b).openPart_subset_carrier hb))
  exact ⟨S.outer.planar.slice r s hs hreach, S.outer.planar.framing r s hs hreach⟩

/-- Off the fixed part an outer part is inside the region. -/
theorem outer_lt {r : Fin K.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hout : (K.strand r s).1 ∉ P.inside ε) :
    (K.strand r s).2 ^ 2 < D.height (K.strand r s).1 := by
  rw [(S.outer_vertical hs (Or.inl hout)).1, zero_pow two_ne_zero]
  refine (D.isBoundaryDefining.nonneg _).lt_of_ne fun h0 => hout (Or.inl ?_)
  show P.depth _ < 1 / 2 + ε
  rw [(P.isCollar.1.eq_zero_iff _).2 ((D.isBoundaryDefining.eq_zero_iff _).1 h0.symm)]
  linarith [S.fringe.pos]

/-- **Splices along fringes lie in the region.** -/
theorem isInRegion (hK₁ : K₁.IsInRegion D) : H.IsInRegion D := by
  refine ⟨fun r τ hτ => ?_, fun b hb => ?_⟩
  · have hI := Ioo_subset_Icc_self hτ
    by_cases hout : (H.strand r τ).1 ∈ P.inside ε
    · rcases S.splice.ribbon r with ⟨ρ, -, e1, -, -⟩ | ⟨r', a, b, σ, -, hsp⟩
      · rw [e1]
        exact hK₁.inner ρ τ hτ
      · have h := hsp.outside τ hI
        have hab : τ ∉ Icc a b := fun hm => h.2 hm hout
        rcases not_and_or.1 hab with h1 | h1 <;> rw [not_le] at h1
        · obtain ⟨ρ, π, -, hπm, -, hπ0, hπa, -, hπs⟩ := hsp.entry (hτ.1.trans h1)
          have ha : a ∈ Icc 0 a := right_mem_Icc.2 (hτ.1.trans h1).le
          rw [(hπs τ ⟨hτ.1.le, h1.le⟩).1]
          exact hK₁.inner ρ _ ⟨hπ0 ▸ hπm ⟨le_rfl, ha.1⟩ ⟨hτ.1.le, h1.le⟩ hτ.1,
            (hπm ⟨hτ.1.le, h1.le⟩ ha h1).trans_le hπa.1.2⟩
        · obtain ⟨ρ, π, -, hπm, -, hπ1, hπb, -, hπs⟩ := hsp.exit (h1.trans hτ.2)
          have hb' : b ∈ Icc b 1 := left_mem_Icc.2 hsp.le_one
          rw [(hπs τ ⟨h1.le, hτ.2.le⟩).1]
          exact hK₁.inner ρ _ ⟨hπb.1.1.trans_lt (hπm hb' ⟨h1.le, hτ.2.le⟩ h1),
            hπ1 ▸ hπm ⟨h1.le, hτ.2.le⟩ (right_mem_Icc.2 hsp.le_one) hτ.2⟩
    · obtain ⟨r', s, hs, -, hsame⟩ := S.splice.exists_source_out r hI hout
      rw [hsame.1] at hout ⊢
      exact S.outer_lt hs hout
  · rcases S.splice.isFree_source S.fringe.spliceable S.outer.spliceable hb with
      ⟨-, ρ, hf, e⟩ | ⟨hout, ρ, hf, e⟩
    · rw [e]
      exact hK₁.free_end (ρ, b.2) hf
    · exact absurd (e ▸ S.outer.free_end (ρ, b.2) hf) hout

/-- **A filling carries a splice along a fringe** when one carries the inner network. -/
theorem exists_isCarried (hK₁ : K₁.IsInRegion D)
    {M : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D K₁ M) :
    ∃ N, IsCarried D H N := by
  have hε := S.fringe.pos
  have hH := S.isInRegion hK₁
  have hfree : ∀ b, H.graph.IsFree b → (H.strand b.1 (level b.2)).1 ∈ P.inside ε := by
    intro b hb
    rcases S.splice.isFree_source S.fringe.spliceable S.outer.spliceable hb with
      ⟨hin, -⟩ | ⟨hout, ρ, hf, e⟩
    · exact hin
    · exact absurd (e ▸ S.outer.free_end (ρ, b.2) hf) hout
  refine exists_isCarried_of_agreeOn hM (P.isOpen_inside ε).isClosed_compl ?_
    (fun r s hs => hH.le hs) (fun r s hs hne => hH.lt hs hne)
    (fun b hb => ⟨fun h => h (hfree b hb), hH.free_end b hb⟩) (fun m hm hmem => hmem ?_)
    fun r s hs hmem => ?_
  · rw [compl_compl]
    exact S.splice.agreeOn_in S.fringe.spliceable.coupon
  · rcases D.marks_over m hm with ⟨b, hb⟩ | ⟨b, hb⟩
    · refine Or.inr (mem_iUnion.2 ⟨b, ?_⟩)
      rw [← hb, ← P.zone_centre b]
      exact P.ring_mono (Iio_subset_Iio (by linarith))
        (P.openPart_eq_ring ▸ (P.zone b).centrePt_mem_openPart)
    · refine Or.inl ?_
      show P.depth _ < 1 / 2 + ε
      rw [← hb, (P.isCollar.1.eq_zero_iff _).2 (X.bdryPt_boundary b)]
      linarith
  · -- near such a time the framing is vertical
    set U : Set X.carrier := (closure (P.inside ε))ᶜ ∪ P.fringe ε with hU
    have hxU : (H.strand r s).1 ∈ U := by
      by_cases hcl : (H.strand r s).1 ∈ closure (P.inside ε)
      · refine Or.inr (P.frontier_inside_subset_fringe hε S.fringe.target_half ?_)
        rw [(P.isOpen_inside ε).frontier_eq]
        exact ⟨hcl, hmem⟩
      · exact Or.inl hcl
    have hUo : IsOpen U := isClosed_closure.isOpen_compl.union (P.isOpen_fringe ε)
    obtain ⟨T, hT, hTsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      ((((continuous_fst.comp_continuousOn (H.strand_contMDiffOn r).continuousOn) s hs)
        |>.preimage_mem_nhdsWithin (hUo.mem_nhds hxU)))
    refine HasSmoothFramingAt.of_vertical hT fun u hu => ?_
    have huU : (H.strand r u).1 ∈ U := hTsub hu
    by_cases hin : (H.strand r u).1 ∈ P.inside ε
    · obtain ⟨ρ, s', hs', -, hsame⟩ := S.splice.exists_source_in r hu.2 hin
      have hf : (H.strand r u).1 ∈ P.fringe ε :=
        huU.resolve_left fun h => h (subset_closure hin)
      rw [hsame.2.1]
      exact (S.fringe.spliceable.band ρ s' hs' (hsame.1 ▸ hf)).2
    · obtain ⟨r', s', hs', -, hsame⟩ := S.splice.exists_source_out r hu.2 hin
      rw [hsame.2.1]
      exact (S.outer_vertical hs' (Or.inl (hsame.1 ▸ hin))).2

end IsFringeSplice

end DefectTQFT.FRS

end
