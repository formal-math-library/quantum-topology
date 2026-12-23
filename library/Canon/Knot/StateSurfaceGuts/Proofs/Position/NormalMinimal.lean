/-
Bands in minimal position at the rims.
-/
import Canon.Bridge.Proofs.Guts.Straight.Straighten
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.BallChambers
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalGaps
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalSideCurve
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalStretch

/-!
# Minimal position at the rims

A family of bands is made straight at the rims with its meetings with the parabolic part off the
middle discs.  Among these positions one has the fewest rim crossings.  There no side curve
crosses a disc back directly: the push of the bigon would leave a proper part of the crossings.

## Main results

* `SkeinStructure.Guts.IsBandFamily.exists_minimal_position`: the minimal position.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X} {k l : ℕ}
  {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)}

/-- The annuli of a family miss the parabolic part. -/
theorem IsBandFamily.annulus_notMem_parabolic (hX : IsPared P) (H : IsBandFamily P a q) (i : Fin k)
    (p : Circle × I) : a i p ∉ parabolic P := fun h => by
  have hcl : IsClosed (TopManifold.boundary 3 X) :=
    TopManifold.isClosed_boundary_of_forall_exists_chart fun x =>
      hX.isManifold.exists_halfSpace_chart x
  exact (H.annulus_end i ((H.annulus_boundary i p).1 (closure_minimal sdiff_subset hcl h))).2 h

variable {m : ℕ} {D : DiscSystem P m}

/-- The meetings of a moved set with the parabolic part stay off the middle discs when the rim
crossings do not grow. -/
private theorem disjoint_middle_parabolic (hX : IsPared P) {T T' : Set X}
    (hd : Disjoint (T ∩ D.middle) (parabolic P)) (hsub : D.rimCrossings T' ⊆ D.rimCrossings T) :
    Disjoint (T' ∩ D.middle) (parabolic P) := disjoint_left.2 fun x hx hp => by
  have hcl : IsClosed (TopManifold.boundary 3 X) :=
    TopManifold.isClosed_boundary_of_forall_exists_chart fun x =>
      hX.isManifold.exists_halfSpace_chart x
  exact disjoint_left.1 hd (hsub ⟨hx, closure_minimal sdiff_subset hcl hp⟩).1 hp

/-- A family of bands whose squares run across the annuli can be moved to meet the middle discs
straight at the rims and off the parabolic part. -/
theorem IsBandFamily.exists_rimStraight_off_parabolic (hX : IsPared P) (hD : D.IsPrime)
    (H : IsBandFamily P a q)
    (hq : ∀ j, ∀ e : I, e = 0 ∨ e = 1 →
      ¬ JoinedIn (P ∩ parabolic P) (q j (e, 0)) (q j (e, 1))) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧ D.IsRimStraight (h 1 '' bandUnion a q) ∧
      Disjoint (h 1 '' bandUnion a q ∩ D.middle) (parabolic P) := by
  have := hX.t2Space
  have hk : ∀ i, D.sides i ≠ 0 := fun i => by linarith [hD.two_le_sides i]
  obtain ⟨g, hg, hgv⟩ := H.exists_vertical_off_middle hX hD hq
  have H' := H.map hg 1
  set a' := fun i => (g 1 : C(X, X)).comp (a i)
  set q' := fun j => (g 1 : C(X, X)).comp (q j)
  set C := bandUnion a' q' ∩ parabolic P with hC
  have hCm : ∀ x ∈ C, x ∉ D.middle := by
    rintro x ⟨hx | hx, hp⟩ <;> obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hx
    · exact absurd hp (H'.annulus_notMem_parabolic hX j p)
    · exact hgv j p ((H'.mem_parabolic_iff hX j p).1 hp)
  have hCc : IsClosed C := (isClosed_bandUnion a' q').inter isClosed_closure
  choose ε hε hεC using fun i => exists_pos_of_disjoint
    (D.isOpenEmbedding_slab i).continuous hCc fun z h =>
      hCm _ h (mem_iUnion.2 ⟨i, (z, 0), rfl, rfl⟩)
  obtain ⟨d, hdε, hd⟩ : ∃ d, (∀ i, d ≤ ε i) ∧ 0 < d :=
    ((Filter.eventually_all.2 fun i =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hε i))).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨base, c, hc⟩ := H'.exists_isBandChart
  obtain ⟨f, hf, hfout, hfR⟩ := exists_keepsSet_isRimStraight hX D hk hc
    (H'.finite_inter_curves hX.subset_boundary) hd
  have himg : (fun t => (g t).trans (f t)) 1 '' bandUnion a q = f 1 '' bandUnion a' q' := by
    rw [show bandUnion a' q' = g 1 '' bandUnion a q from (image_bandUnion a q (g 1)).symm,
      image_image]
    rfl
  refine ⟨_, hg.trans hf, himg ▸ hfR, himg ▸ disjoint_left.2 ?_⟩
  rintro _ ⟨⟨y, hy, rfl⟩, hm⟩ hp
  rw [← image_parabolic_homeomorph (f 1) (hf.2.2 1), (f 1).injective.mem_set_image] at hp
  rw [hfout 1 y fun i ⟨⟨z, t⟩, ht, he⟩ => hεC i z t (lt_of_lt_of_le ht (hdε i))
    (show D.slab i (z, t) ∈ C from he.symm ▸ ⟨hy, hp⟩)] at hm
  exact hCm y ⟨hy, hp⟩ hm

/-- **Minimal position at the rims.** A family of bands whose squares run across the annuli is
moved to be straight at the rims with width one, off the middle discs on the parabolic part, so
that no side curve crosses a disc back directly. -/
theorem IsBandFamily.exists_minimal_position (hX : IsPared P) (hD : D.IsPrime)
    (H : IsBandFamily P a q)
    (hq : ∀ j, ∀ e : I, e = 0 ∨ e = 1 →
      ¬ JoinedIn (P ∩ parabolic P) (q j (e, 0)) (q j (e, 1))) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧ D.IsRimStraight (h 1 '' bandUnion a q) ∧
      Disjoint (h 1 '' bandUnion a q ∩ D.middle) (parabolic P) ∧
      (∀ (i : Fin m) (z : Metric.closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
        (D.slab i (z, t) ∈ h 1 '' bandUnion a q ↔ D.slab i (z, 0) ∈ h 1 '' bandUnion a q)) ∧
      D.HasNoBacktrack (h 1 '' bandUnion a q) := by
  classical
  have := hX.t2Space
  have := hX.compactSpace
  set T := bandUnion a q
  have hne : ∃ n, ∃ h : I → X ≃ₜ X, KeepsSet P h ∧ D.IsRimStraight (h 1 '' T) ∧
      Disjoint (h 1 '' T ∩ D.middle) (parabolic P) ∧ (D.rimCrossings (h 1 '' T)).ncard = n := by
    obtain ⟨h, hh, hR, hd⟩ := H.exists_rimStraight_off_parabolic hX hD hq
    exact ⟨_, h, hh, hR, hd, rfl⟩
  obtain ⟨h, hh, hR, hd, hn⟩ := Nat.find_spec hne
  obtain ⟨g, hg, hgR, -, hgc, hwid⟩ := hR.exists_stretch
  have himg : ∀ {f : I → X ≃ₜ X} {S : Set X},
      (fun t => (h t).trans (f t)) 1 '' S = f 1 '' (h 1 '' S) := fun {f S} => by
    rw [image_image]
    rfl
  have hgd := disjoint_middle_parabolic hX hd hgc.subset
  refine ⟨_, hh.trans hg, ?_⟩
  rw [himg]
  refine ⟨hgR, hgd, hwid, fun γ J hγ i z₁ z₂ d τ₁ τ₂ h₁ h₂ hlt => ?_⟩
  by_contra! hnone
  have hcl : IsClosed (g 1 '' (h 1 '' T)) :=
    (g 1).isClosed_image.2 ((h 1).isClosed_image.2 (isClosed_bandUnion a q))
  obtain ⟨f, hf, hfR, hfc⟩ := hγ.exists_reduce hX hD hcl hgR hwid h₁ h₂ hlt hnone
  have hlt' : (D.rimCrossings (f 1 '' (g 1 '' (h 1 '' T)))).ncard < Nat.find hne := by
    rw [← hn, ← hgc]
    exact ncard_lt_ncard hfc hgR.finite
  refine Nat.find_min hne hlt' ⟨_, (hh.trans hg).trans hf, ?_⟩
  rw [show (fun t => ((h t).trans (g t)).trans (f t)) 1 '' T = f 1 '' (g 1 '' (h 1 '' T)) by
    rw [image_image, image_image]; rfl]
  exact ⟨hfR, disjoint_middle_parabolic hX hgd hfc.subset, rfl⟩

end SkeinStructure.Guts

end
