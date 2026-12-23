/-
No arc of a straight essential annulus returns to its edge.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Thin
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalFibred.Crossings
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalReparam
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalSameEdge.Glue

/-!
# Arcs of annuli between different edges

When an essential annulus crosses a prime system straight, in spanning arcs only and with no
turning back, it is a spanning band for thinner slabs.  An arc with both ends on one edge would
make it parallel into `P`, so every arc runs between different edges.

## Main results

* `SkeinStructure.Guts.IsBandFamily.annulus_edges_ne`.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ}

/-- **The arcs of a straight essential annulus that spans and does not turn back join different
edges.** -/
theorem IsBandFamily.annulus_edges_ne (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (D : DiscSystem P m) (hD : D.IsPrime) {k l : ℕ} {a : Fin k → C(Circle × I, X)}
    {q : Fin l → C(I × I, X)} (H : IsBandFamily P a q) (hS : D.IsStraight (bandUnion a q))
    (hspanA : ∀ i (p : Circle × I), a i p ∈ D.middle → ∀ e : I, (e = 0 ∨ e = 1) →
      ∃ p' ∈ connectedComponentIn ((a i) ⁻¹' D.middle) p, p'.2 = e)
    (hwordA : ∀ i (u : Circle), a i (u, 0) ∉ D.middle → ∀ (x : X) (δ : Path x x),
      (∀ t : I, δ t = a i (u * Circle.exp (2 * Real.pi * (t : ℝ)), 0)) →
      (D.word δ).toWord.length = {w | a i (w, 0) ∈ D.middle}.ncard)
    (i : Fin k) (i' : Fin m) (z z' : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1)
    (hz' : ‖(z' : ℂ)‖ = 1) (hne : z ≠ z')
    (hmem : D.slab i' (z', 0) ∈
      connectedComponentIn (range (a i) ∩ D.middle) (D.slab i' (z, 0))) :
    z' ∉ connectedComponentIn (D.edges i') z := by
  intro hedge
  have := hX.compactSpace
  obtain ⟨R, hR, hd, hsub, hcov⟩ := H.exists_rest (.inl i)
  obtain ⟨e, Z, he0, he1, hZ, hmid, hcross, hword⟩ := exists_straight_annulus hS (a i)
    (H.annulus i).1 hR hd hsub hcov (H.annulus i).2.2 (H.annulus_boundary i) (hspanA i) (hwordA i)
  set c : C(Circle × I, X) := (a i).comp (e : C(Circle × I, Circle × I)) with hc
  have hrange : range c = range (a i) := e.surjective.range_comp _
  have hemb : IsEmbedding c := (H.annulus i).1.comp e.isEmbedding
  have hA : Manifold3.IsEssentialAnnulus P (range c) := hrange.symm ▸ (H.annulus i).2.1
  obtain ⟨η, K, hK⟩ := exists_crossings hZ hmid (fun j r => IsEmbedding r ∧
    (∀ u, ‖(r u : ℂ)‖ = 1 ↔ u = 0 ∨ u = 1) ∧ r 0 ∈ D.edges j ∧ r 1 ∈ D.edges j ∧
    ∀ u, D.slab j (r u, 0) ∈ bandUnion a q) hcross hword
  obtain ⟨ε, hε0, hε1, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 2 * ε ≤ η :=
    ⟨min η 1 / 2, by have := K.width_pos; positivity, by linarith [min_le_right η (1 : ℝ)],
      by linarith [min_le_left η (1 : ℝ)]⟩
  -- the annulus meets the middle
  have hz0 : D.slab i' (z, 0) ∈ range c ∩ D.middle := by
    rw [hrange]
    exact connectedComponentIn_nonempty_iff.1 ⟨_, hmem⟩
  obtain ⟨⟨⟨z₀, s₀⟩, hp₀⟩, hm₀⟩ := hz0
  have hne₀ : K.times.Nonempty := ⟨z₀, (K.mem_middle_iff _).1 (hp₀ ▸ hm₀)⟩
  choose θ hθ hθT hθn using fun w : K.times =>
    K.exists_first ⟨w, w.2⟩ (w : Circle) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  simp only [one_mul] at hθT hθn
  let K' := K.shrink hε0 (by linarith)
  let B : SpanningBand (D.thin hε0 hε1) c :=
    { times := K.times
      disc := K.disc
      chord := K.chord
      sign := K.sign
      width := ε
      gap := θ
      next := fun w => ⟨_, hθT w⟩
      finite := K.finite
      nonempty := hne₀
      isEmbedding := hemb
      mem_iff := fun p => ((H.annulus i).2.2 _).trans (or_congr (he0 p) (he1 p))
      width_pos := hε0
      sign_eq := K.sign_eq
      norm_chord := fun w => (hK w).2.1
      eq_slab := fun w t ht s => by
        rw [K.eq_slab w (ε * t) (by rw [abs_mul, abs_of_pos hε0]; nlinarith) s, mul_left_comm]
        rfl
      eq_of_slab := fun j y t ht p hp => by
        obtain ⟨w, h1, h2, h3⟩ :=
          K.eq_of_slab j y (ε * t) (by rw [abs_mul, abs_of_pos hε0]; nlinarith) p hp
        exact ⟨w, h1, h2, by rw [h3, mul_left_comm]⟩
      gap_le := fun w => (hθ w).2
      two_width_lt := fun w => K'.two_mul_width_lt hemb w (hθT w) (hθ w).1
      coe_next := fun w => rfl
      notMem_gap := hθn
      exists_between := fun y hy => by
        obtain ⟨w, φ, u, hφ, -, hw, hnone, hu, hu', hyu⟩ := K'.exists_between hne₀ (z := y)
          fun v t ht hv => hy v (t / ε) (by rwa [abs_div, abs_of_pos hε0, div_lt_one hε0])
            (by rwa [mul_div_cancel₀ _ hε0.ne'])
        have hφθ : φ = θ w := by
          rcases lt_trichotomy φ (θ w) with h | h | h
          · exact absurd hw (hθn w _ ⟨hφ, h⟩)
          · exact h
          · exact absurd (hθT w) (hnone _ ⟨(hθ w).1, h⟩)
        exact ⟨w, u, ⟨hu, hφθ ▸ hu'⟩, hyu⟩
      side_ne := fun w => K.side_ne w (hθT w) (hθ w).1 (hθ w).2 (hθn w) }
  -- the chord through the two points
  have hmidK : range c ∩ D.middle =
      ⋃ w : K.times, range fun s => D.slab (K.disc w) (K.chord w s, 0) := by
    ext y
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact mem_iUnion.2 ⟨⟨p.1, (K.mem_middle_iff p).1 hp⟩, p.2, K.slab_chord _ _⟩
    · intro hy
      obtain ⟨w, s, rfl⟩ := mem_iUnion.1 hy
      exact ⟨⟨_, (K.slab_chord w s).symm⟩, DiscSystem.slab_mem_middle_iff.2 rfl⟩
  have := K.finite.to_subtype
  have hy₀ : D.slab i' (z, 0) ∈ range c ∩ D.middle := ⟨⟨_, hp₀⟩, hm₀⟩
  rw [hmidK] at hy₀
  obtain ⟨w, s, hs⟩ := mem_iUnion.1 hy₀
  have hcomp : connectedComponentIn (range c ∩ D.middle) (D.slab i' (z, 0)) =
      range fun s => D.slab (K.disc w) (K.chord w s, 0) := by
    rw [hmidK]
    refine connectedComponentIn_iUnion_eq_of_pairwise_disjoint
      (K := fun v : K.times => range fun s => D.slab (K.disc v) (K.chord v s, 0))
      (fun v => isConnected_range ((D.isOpenEmbedding_slab _).continuous.comp (by fun_prop)))
      (fun v => (isCompact_range
        ((D.isOpenEmbedding_slab _).continuous.comp (by fun_prop))).isClosed) ?_ ⟨s, hs⟩
    intro v v' hvv
    refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    simp only [K.slab_chord] at ht'
    exact hvv (Subtype.ext (congrArg Prod.fst (hemb.injective ht')).symm)
  rw [← hrange, hcomp] at hmem
  obtain ⟨s', hs'⟩ := hmem
  have hi : K.disc w = i' := by
    by_contra hne'
    exact disjoint_left.1 (D.disjoint_range hne') ⟨_, hs⟩ (mem_range_self _)
  subst hi
  obtain rfl : K.chord w s = z := congrArg Prod.fst ((D.isOpenEmbedding_slab _).injective hs)
  obtain rfl : K.chord w s' = z' := congrArg Prod.fst ((D.isOpenEmbedding_slab _).injective hs')
  refine B.chord_notMem_component hX hP (hD.thin hε0 hε1) hA w ?_
  show K.chord w 1 ∈ connectedComponentIn (D.edges (K.disc w)) (K.chord w 0)
  rcases ((hK w).2.1 s).1 hz with rfl | rfl <;> rcases ((hK w).2.1 s').1 hz' with rfl | rfl
  · exact absurd rfl hne
  · exact hedge
  · rw [← connectedComponentIn_eq hedge]
    exact mem_connectedComponentIn (hK w).2.2.2.1
  · exact absurd rfl hne

end SkeinStructure.Guts

end
