import Canon.AlgebraicTopology.TQFT.OpenClosed.Basic.Widening.PantsGenus

/-!
The closed disc has genus zero: it is the sphere minus one open disc.
-/

open Set Topology Function

noncomputable section

universe u

namespace OpenClosedDisc

open OpenClosedPants (sph radD norm_radD isClosedEmbedding_sph_radD exists_radD eq_of_sph_eq
  isClosedEmbedding_sph_comp)

/-- The closed unit disc of the complex plane. -/
abbrev Disk : Set ℂ := {z | ‖z‖ ≤ 1}

theorem isClosed_disk : IsClosed Disk := isClosed_le continuous_norm continuous_const

instance : CompactSpace Disk := by
  refine isCompact_iff_compactSpace.1 ((Metric.isBounded_iff_subset_closedBall (0 : ℂ)).2
    ⟨1, fun z hz => mem_closedBall_zero_iff.2 hz⟩ |>.isCompact_closure.of_isClosed_subset
    isClosed_disk subset_closure)

/-- The sphere minus one disc: the disc `‖w‖ > 1/2` about the collapsed boundary. -/
def discB : Canon.Skein.BorderedSurface where
  genus := 0
  holes := 1
  hole _ := sph ∘ radD (1 / 2) ⟨by norm_num, by norm_num⟩
  isEmbedding_hole _ := (isClosedEmbedding_sph_radD ⟨by norm_num, by norm_num⟩).isEmbedding
  pairwise_disjoint_hole i j h := absurd (Subsingleton.elim i j) h

/-- The point `z / 2` of the unit disc, for `z` in the disc. -/
def discPt (p : Disk) : Canon.Skein.Disc :=
  ⟨(p : ℂ) / 2, by
    rw [mem_closedBall_zero_iff, norm_div]
    have : ‖(p : ℂ)‖ ≤ 1 := p.2
    norm_num
    linarith⟩

theorem norm_discPt (p : Disk) : ‖(discPt p : ℂ)‖ = ‖(p : ℂ)‖ / 2 := by
  show ‖(p : ℂ) / 2‖ = _
  rw [norm_div]
  norm_num

theorem isClosedEmbedding_discMap : IsClosedEmbedding (sph ∘ discPt) := by
  refine isClosedEmbedding_sph_comp ((continuous_subtype_val.div_const _).subtype_mk _)
    (fun p q h => ?_) fun p => ?_
  · have h' : (p : ℂ) / 2 = (q : ℂ) / 2 := congrArg Subtype.val h
    exact Subtype.ext ((div_left_inj' (by norm_num : (2 : ℂ) ≠ 0)).1 h')
  · rw [norm_discPt]
    have : ‖(p : ℂ)‖ ≤ 1 := p.2
    linarith

theorem range_discMap :
    range (sph ∘ discPt) =
      {x | ∀ (i : Fin 1) (z : Canon.Skein.Disc), ‖(z : ℂ)‖ < 1 → discB.hole i z ≠ x} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩ i z hz h
    have hp : ‖(p : ℂ)‖ ≤ 1 := p.2
    change sph (radD (1 / 2) ⟨by norm_num, by norm_num⟩ z) = sph (discPt p) at h
    have hin : ‖(discPt p : ℂ)‖ < 1 := by rw [norm_discPt]; linarith
    have e := congrArg (fun u : Canon.Skein.Disc => ‖(u : ℂ)‖) (eq_of_sph_eq hin h.symm)
    simp only [norm_radD, norm_discPt] at e
    linarith
  · intro hx
    induction x using Quotient.inductionOn with | h w =>
    have hw := mem_closedBall_zero_iff.1 w.2
    by_cases hw2 : 1 / 2 < ‖(w : ℂ)‖
    · exfalso
      obtain ⟨z, hzn, hz⟩ := exists_radD (c := 1 / 2) ⟨by norm_num, by norm_num⟩ w
        (by linarith)
      refine hx 0 z ?_ hz
      rw [hzn, div_lt_one (by norm_num)]
      linarith
    push Not at hw2
    have h2 : ‖2 * (w : ℂ)‖ = 2 * ‖(w : ℂ)‖ := by rw [norm_mul]; norm_num
    refine ⟨⟨2 * (w : ℂ), show ‖2 * (w : ℂ)‖ ≤ 1 by linarith⟩, ?_⟩
    show sph (discPt _) = sph w
    congr 1
    apply Subtype.ext
    show 2 * (w : ℂ) / 2 = w
    ring

/-- The closed disc has genus zero: it is the sphere minus one open disc. -/
theorem hasGenus_disk : Surface.HasGenus Disk 0 :=
  ⟨discB, rfl, ⟨isClosedEmbedding_discMap.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_discMap)⟩⟩

end OpenClosedDisc
