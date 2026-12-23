/-
Links with strands put into a box, after Habiro, Claspers and finite type invariants of links,
§5.3.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.PkPrimeTransitivity

/-!
# Links with strands put into a box

## Main results

* `Clasper.BraidBall.image_relinkLink_inter`: the link with strands put into a box meets the box
  in them.
* `Clasper.BraidBall.isIsotopic_relinkLink_of_components`: a link that meets the box in the
  strands and has the components of the straight link outside is isotopic to it.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper.BraidBall

open Canon.BraidWord (SeesBraidIn IsStrands box componentSet relink strand componentSet_subset_image
  exists_componentSet eq_of_mem_componentSet isClosed_componentSet subset_componentSet
  circle_mem_image arc_mem_image)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a n : ℕ}
  {e : (EuclideanSpace ℝ (Fin 3)) → M} {L L' : Canon.ProperLink J M c a} {P : Fin n → ℝ →
      (EuclideanSpace ℝ (Fin 3))}

/-- Putting strands in changes no point that is, or goes to a point, outside the box. -/
theorem relink_eq_self (h : SeesBraidIn e ([] : Canon.BraidWord n) L) (hP : IsStrands P) {x : M}
    (hx : x ∈ L.image)
    (hout : x ∉ e '' box n ∨ relink e (strand ([] : Canon.BraidWord n)) P x ∉ e '' box n) :
    relink e (strand ([] : Canon.BraidWord n)) P x = x := by
  rcases h.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hb
  · rw [h.relink_strand P p hz] at hout ⊢
    rcases hout with h' | h'
    · exact absurd (mem_image_of_mem e (Canon.BraidWord.strand_mem _ p hz)) h'
    · exact absurd (mem_image_of_mem e (hP.mem p z hz)) h'
  · exact SeesBraidIn.relink_of_notMem P hb

/-- The link with strands put into the box meets the box in these strands. -/
theorem image_relinkLink_inter (h : SeesBraidIn e ([] : Canon.BraidWord n) L) (hP : IsStrands P) :
    (h.relinkLink hP).image ∩ e '' box n = e '' ⋃ p, P p '' Icc 0 1 := by
  have himg : (h.relinkLink hP).image =
      relink e (strand ([] : Canon.BraidWord n)) P '' L.image := by
    simp only [Canon.ProperLink.image, SeesBraidIn.relinkLink, image_union, image_iUnion,
      range_comp', image_image]
  rw [himg]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, hx, rfl⟩, hb⟩
    rcases h.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hout
    · rw [h.relink_strand P p hz]
      exact mem_image_of_mem e (mem_iUnion.2 ⟨p, z, hz, rfl⟩)
    · rw [SeesBraidIn.relink_of_notMem P hout] at hb
      exact absurd hb hout
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hv
    refine ⟨⟨e (strand ([] : Canon.BraidWord n) p z), ?_, h.relink_strand P p hz⟩,
      mem_image_of_mem e (hP.mem p z hz)⟩
    exact (h.inter_box.symm.subset ⟨_, mem_iUnion.2 ⟨p, z, hz, rfl⟩, rfl⟩).1

/-- A link that meets the box in given strands and outside has the components of a link with
straight strands in the box, the circles in the same direction, is isotopic to the latter with
the strands put in. -/
theorem isIsotopic_relinkLink_of_components (h : SeesBraidIn e ([] : Canon.BraidWord n) L)
    (hP : IsStrands P) (hin : L'.image ∩ e '' box n = e '' ⋃ p, P p '' Icc 0 1)
    (hcomp : ∀ i, componentSet L i \ e '' box n = componentSet L' i \ e '' box n)
    (hdir : ∀ j t, L'.circle j t ∉ e '' box n → ∃ s, L.circle j s = L'.circle j t ∧
      SameRay ℝ (Canon.curveVelocity J (L.circle j) s : (EuclideanSpace ℝ (Fin 3)))
        (Canon.curveVelocity J (L'.circle j) t))
    (hends : ∀ i, L.arc i 0 = L'.arc i 0 ∧ L.arc i 1 = L'.arc i 1) :
    (h.relinkLink hP).IsIsotopic L' := by
  set S₀ := strand ([] : Canon.BraidWord n)
  set R := relink e S₀ P
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hconn : ∀ (Q : Fin n → ℝ → (EuclideanSpace ℝ (Fin 3))), (∀ p, ContDiff ℝ ∞ (Q p)) → ∀ p,
      IsPreconnected (e '' (Q p '' Icc 0 1)) := fun Q hQ p =>
    (isPreconnected_Icc.image _ (hQ p).continuous.continuousOn).image _
      h.isOpenEmbedding.continuous.continuousOn
  have hsub₀ : ∀ p, e '' (S₀ p '' Icc 0 1) ⊆ L.image := fun p x hx =>
    (h.inter_box.symm.subset (image_mono (subset_iUnion (fun q => S₀ q '' Icc (0 : ℝ) 1) p) hx)).1
  have hsub : ∀ p, e '' (P p '' Icc 0 1) ⊆ L'.image := fun p x hx =>
    (hin.symm.subset (image_mono (subset_iUnion (fun q => P q '' Icc (0 : ℝ) 1) p) hx)).1
  -- a strand and the strand put in its place lie in components with one index
  have hfwd : ∀ {i x}, x ∈ componentSet L i → R x ∈ componentSet L' i := by
    intro i x hx
    rcases h.inside_or_outside (componentSet_subset_image i hx) with ⟨p, z, hz, rfl⟩ | hb
    · rw [show R (e (S₀ p z)) = e (P p z) from h.relink_strand P p hz]
      have htop : e (S₀ p 1) ∈ componentSet L i :=
        subset_componentSet (hconn S₀ (fun q => Canon.BraidWord.contDiff_strand _ q) p) (hsub₀ p)
          ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hx ⟨_, ⟨1, hone, rfl⟩, rfl⟩
      have hP1 : e (P p 1) ∈ componentSet L' i := by
        rw [hP.straight p 1 (by simp)]
        have hc := h.top_mem_closure htop
        rw [hcomp i] at hc
        exact (isClosed_componentSet L' i).closure_subset_iff.2 sdiff_subset hc
      exact subset_componentSet (hconn P hP.contDiff p) (hsub p) ⟨_, ⟨1, hone, rfl⟩, rfl⟩ hP1
        ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · rw [show R x = x from SeesBraidIn.relink_of_notMem P hb]
      exact ((hcomp i).subset ⟨hx, hb⟩).1
  have heq : ∀ i, R '' componentSet L i = componentSet L' i := by
    intro i
    refine Subset.antisymm (image_subset_iff.2 fun x hx => hfwd hx) fun y hy => ?_
    by_cases hb : y ∈ e '' box n
    · obtain ⟨v, hv, rfl⟩ := hin.subset ⟨componentSet_subset_image i hy, hb⟩
      obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hv
      obtain ⟨i', hi'⟩ := exists_componentSet (hsub₀ p ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
      have hR : R (e (S₀ p z)) = e (P p z) := h.relink_strand P p hz
      obtain rfl : i' = i := eq_of_mem_componentSet (hR ▸ hfwd hi') hy
      exact ⟨_, hi', hR⟩
    · exact ⟨y, ((hcomp i).symm.subset ⟨hy, hb⟩).1, SeesBraidIn.relink_of_notMem P hb⟩
  refine Canon.ProperLink.isIsotopic_of_range_eq (fun j => ⟨?_, ?_⟩) fun i => ⟨?_, ?_, ?_⟩
  · have := heq (Sum.inl j)
    rw [componentSet, Sum.elim_inl, ← range_comp] at this
    exact this
  · -- some point of the circle is outside the box
    obtain ⟨x, hx, hxb⟩ : ∃ x, x ∈ componentSet L' (Sum.inl j) ∧ x ∉ e '' box n := by
      suffices (componentSet L (Sum.inl j) \ e '' box n).Nonempty by
        obtain ⟨x, hx⟩ := this
        exact ⟨x, (hcomp _).subset hx⟩
      rcases h.inside_or_outside (circle_mem_image L j 0) with ⟨p, z, hz, h0⟩ | h0
      · exact closure_nonempty_iff.1 ⟨_, h.top_mem_closure (subset_componentSet
          (hconn S₀ (fun q => Canon.BraidWord.contDiff_strand _ q) p) (hsub₀ p)
          ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          (show e (S₀ p z) ∈ componentSet L (Sum.inl j) from h0 ▸ mem_range_self 0)
          ⟨_, ⟨1, hone, rfl⟩, rfl⟩)⟩
      · exact ⟨_, mem_range_self 0, h0⟩
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨s, hst, hray⟩ := hdir j t hxb
    have hs : L.circle j s ∉ e '' box n := hst.symm ▸ hxb
    refine ⟨s, t, (SeesBraidIn.relink_of_notMem P hs).trans hst, ?_⟩
    have hev : (fun u => R (L.circle j u)) =ᶠ[𝓝 s] L.circle j :=
      ((L.isProperLinkFamily.circle_smooth j).continuous.continuousAt.eventually_mem
        (h.isClosed_image_box.isOpen_compl.mem_nhds hs)).mono fun u hu =>
          SeesBraidIn.relink_of_notMem P hu
    show SameRay ℝ (Canon.curveVelocity J (fun u => R (L.circle j u)) s : (EuclideanSpace ℝ (Fin
        3))) _
    rwa [show (Canon.curveVelocity J (fun u => R (L.circle j u)) s : (EuclideanSpace ℝ (Fin 3))) =
        Canon.curveVelocity J (L.circle j) s by
      simp only [Canon.curveVelocity, hev.mfderiv_eq]; rfl]
  · have := heq (Sum.inr i)
    rw [componentSet, Sum.elim_inr, image_image] at this
    exact this
  · exact (h.relink_of_isBoundaryPoint P ((L.isProperLinkFamily.arc_boundary i 0 (by simp)).2
      (Or.inl rfl))).trans (hends i).1
  · exact (h.relink_of_isBoundaryPoint P ((L.isProperLinkFamily.arc_boundary i 1 (by simp)).2
      (Or.inr rfl))).trans (hends i).2

end Clasper.BraidBall
