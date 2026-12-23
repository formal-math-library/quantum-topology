/-
The strips of a prime system run between two faces, and each ends at a gap.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Alternating.Chains
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.GapPartner

/-!
# Strips and their pairs of faces

The parabolic part of the balls of a prime system consists of rectangles between gaps.  Two
rectangles meet only at a gap, so all rectangles of one strip have the same pair of faces: the
strip runs between two faces, those beside any of its gaps.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsPrime.exists_gap_stripFaces`
* `SkeinStructure.Guts.DiscSystem.IsPrime.exists_facial_stripFaces`
* `SkeinStructure.Guts.DiscSystem.IsPrime.joinedIn_strip`
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- **A strip runs between the two faces at one of its gaps.** -/
theorem IsPrime.exists_gap_stripFaces (hX : IsPared P) (hD : D.IsPrime) {u : X}
    (hu : u ∈ parabolic P ∩ D.cut) :
    ∃ i b j, D.sideGap i b j ⊆ connectedComponentIn (parabolic P ∩ D.cut) u ∧
      D.stripFaces u = D.gapFaces i b j := by
  have := hX.t2Space
  obtain ⟨n, R, hR, hU, hmeet⟩ := exists_gapRectangles hX hD
  let pair : Fin n → Set (Set X) := fun r => {D.face (R r (0, 0)), D.face (R r (0, 1))}
  obtain ⟨r₀, p₀, rfl⟩ := mem_iUnion.1 (hU.symm.subset hu)
  set Q := connectedComponentIn (parabolic P ∩ D.cut) (R r₀ p₀)
  -- rectangles that meet have one pair
  have heq : ∀ r r' p p', R r p = R r' p' → pair r = pair r' := by
    intro r r' p p' h
    rcases hmeet r r' p p' h with ⟨rfl, -⟩ | ⟨ha, ha'⟩
    · rfl
    obtain ⟨i, b, j, hr, hf, -⟩ := (hR r).2.2.2.2 p.1 ha
    obtain ⟨i', b', j', hr', hf', -⟩ := (hR r').2.2.2.2 p'.1 ha'
    have h₁ : R r p ∈ D.sideGap i b j := hr ▸ ⟨p.2, rfl⟩
    have h₂ : R r p ∈ D.sideGap i' b' j' := hr' ▸ ⟨p'.2, h.symm⟩
    obtain ⟨v, hv⟩ := h₁
    dsimp only at hv
    obtain ⟨e, e'⟩ := eq_of_sideGap_eq (hv ▸ h₂ : D.side i b (D.gapArc i j v) ∈ _)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain rfl : j' = j := eq_of_heq (Sigma.mk.inj_iff.1 e').2
    exact hf.symm.trans hf'
  -- a strip stays in the rectangles of one pair
  have hQ : Q ⊆ ⋃ r ∈ {r | pair r = pair r₀}, range (R r) := by
    have hcl : ∀ s : Set (Fin n), IsClosed (⋃ r ∈ s, range (R r)) := fun s =>
      s.toFinite.isClosed_biUnion fun r _ => (isCompact_range (R r).continuous).isClosed
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
      _ _ (hcl {r | pair r = pair r₀}) (hcl {r | pair r ≠ pair r₀}) (fun y hy => ?_) ?_
      ).resolve_right
      fun h => ?_
    · obtain ⟨r, hr⟩ := mem_iUnion.1 (hU.symm.subset (connectedComponentIn_subset _ _ hy))
      exact (em (pair r = pair r₀)).imp (fun e => mem_biUnion e hr) fun e => mem_biUnion e hr
    · refine eq_empty_of_forall_notMem fun y ⟨_, hy, hy'⟩ => ?_
      obtain ⟨r, hr, p, rfl⟩ := mem_iUnion₂.1 hy
      obtain ⟨r', hr', p', hp'⟩ := mem_iUnion₂.1 hy'
      exact hr' ((heq r' r p' p hp').trans hr)
    · obtain ⟨r', hr', p', hp'⟩ := mem_iUnion₂.1 (h (mem_connectedComponentIn hu))
      exact hr' (heq r' r₀ p' p₀ hp')
  have hR₀ : range (R r₀) ⊆ Q :=
    (isPreconnected_range (R r₀).continuous).subset_connectedComponentIn ⟨p₀, rfl⟩
      (hR r₀).2.1
  obtain ⟨i, b, j, hr, hf, -⟩ := (hR r₀).2.2.2.2 0 (Or.inl rfl)
  refine ⟨i, b, j, fun y hy => ?_, hf.symm ▸ Subset.antisymm ?_ ?_⟩
  · obtain ⟨v, rfl⟩ := hr.symm.subset hy
    exact hR₀ (mem_range_self _)
  · rintro _ ⟨y, ⟨hyQ, hyP⟩, rfl⟩
    obtain ⟨r, hr', p, rfl⟩ := mem_iUnion₂.1 (hQ hyQ)
    show _ ∈ pair r₀
    rw [← show pair r = pair r₀ from hr']
    have hp := ((hR r).2.2.1 p).1 hyP
    have hlong : D.face (R r p) = D.face (R r (0, p.2)) := by
      refine (connectedComponentIn_eq ?_).symm
      refine (isPreconnected_range (f := fun s : I => R r (s, p.2))
        (by fun_prop)).subset_connectedComponentIn ⟨0, rfl⟩ ?_ ⟨p.1, rfl⟩
      rintro _ ⟨s, rfl⟩
      exact ⟨((hR r).2.2.1 _).2 hp, ((hR r).2.1 (mem_range_self _)).2⟩
    rw [hlong]
    rcases hp with e | e <;> rw [e]
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro _ (rfl | rfl)
    exacts [⟨_, ⟨hR₀ (mem_range_self _), ((hR r₀).2.2.1 (0, 0)).2 (Or.inl rfl)⟩, rfl⟩,
      ⟨_, ⟨hR₀ (mem_range_self _), ((hR r₀).2.2.1 (0, 1)).2 (Or.inr rfl)⟩, rfl⟩]

/-- **Each strip has a chord between neighbouring edges for its faces**, so two faces at most. -/
theorem IsPrime.exists_facial_stripFaces (hX : IsPared P) (hD : D.IsPrime) {u : X}
    (hu : u ∈ parabolic P ∩ D.cut) :
    ∃ (c : D.Chord) (b : Bool), IsFacial c ∧
      D.stripFaces u = {D.edgeFace c.disc b c.fst, D.edgeFace c.disc b c.snd} := by
  obtain ⟨i, b, j, -, hf⟩ := hD.exists_gap_stripFaces hX hu
  refine ⟨⟨i, j, (D.nextSlot ⟨i, j⟩).2, fun h => ?_⟩, b, Or.inl rfl, hf⟩
  have h2 := hD.two_le_sides i
  have hv : (j : ℕ) = ((j : ℕ) + 1) % D.sides i := congrArg Fin.val h
  rcases (show (j : ℕ) + 1 ≤ D.sides i from j.isLt).lt_or_eq with q | q
  · rw [Nat.mod_eq_of_lt q] at hv; omega
  · rw [q, Nat.mod_self] at hv; omega

/-- A strip is joined by paths. -/
theorem IsPrime.joinedIn_strip (hX : IsPared P) (hD : D.IsPrime) {u v : X}
    (hu : u ∈ parabolic P ∩ D.cut) (hv : v ∈ connectedComponentIn (parabolic P ∩ D.cut) u) :
    JoinedIn (parabolic P ∩ D.cut) u v := by
  have := hX.t2Space
  obtain ⟨n, R, hR, hU, -⟩ := exists_gapRectangles hX hD
  let A : Set (Fin n) := {r | ∃ p, JoinedIn (parabolic P ∩ D.cut) u (R r p)}
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
  have hrect : ∀ r p p', JoinedIn (parabolic P ∩ D.cut) (R r p) (R r p') := fun r p p' =>
    ((isPathConnected_range (R r).continuous).joinedIn _ ⟨p, rfl⟩ _ ⟨p', rfl⟩).mono (hR r).2.1
  have hall : ∀ r ∈ A, ∀ p, JoinedIn (parabolic P ∩ D.cut) u (R r p) :=
    fun r ⟨p', hp'⟩ p => hp'.trans (hrect r p' p)
  have hcl : ∀ s : Set (Fin n), IsClosed (⋃ r ∈ s, range (R r)) := fun s =>
    s.toFinite.isClosed_biUnion fun r _ => (isCompact_range (R r).continuous).isClosed
  have hQ := (isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_connectedComponentIn : IsPreconnected
      (connectedComponentIn (parabolic P ∩ D.cut) u))
    _ _ (hcl A) (hcl Aᶜ) (fun y hy => ?_) ?_).resolve_right fun h => ?_
  · obtain ⟨r, hr, p, rfl⟩ := mem_iUnion₂.1 (hQ hv)
    exact hall r hr p
  · obtain ⟨r, hr⟩ := mem_iUnion.1 (hU.symm.subset (connectedComponentIn_subset _ _ hy))
    exact (em (r ∈ A)).imp (fun e => mem_biUnion e hr) fun e => mem_biUnion e hr
  · refine eq_empty_of_forall_notMem fun y ⟨_, hy, hy'⟩ => ?_
    obtain ⟨r, hr, p, rfl⟩ := mem_iUnion₂.1 hy
    obtain ⟨r', hr', p', hp'⟩ := mem_iUnion₂.1 hy'
    exact hr' ⟨p', hp' ▸ hall r hr p⟩
  · obtain ⟨r', hr', p', hp'⟩ := mem_iUnion₂.1 (h (mem_connectedComponentIn hu))
    exact hr' ⟨p', by rw [hp']; exact JoinedIn.refl hu⟩

end SkeinStructure.Guts.DiscSystem

end
