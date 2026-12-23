/-
The partners of a facial chord held by a section with three edges.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.SectionChords
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Rectangles

/-!
# Partners of held facial chords

A gap in a section with three edges or more carries its rectangle to the other side of the region,
so the facial chord continues there.  It has no other partner: on the sphere of the ball a third
side on its two faces would cross the connection through the rectangle, that side and a third
face of the two.

## Main results

* `SkeinStructure.Guts.DiscSystem.ThinPosition.partners_subsingleton_of_gap`.
-/

open Set Topology Metric Manifold3
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P C : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The middle points of the edges are evenly spaced. -/
private theorem rimPoint_eq_edgePoint {i : Fin m} (n : ℕ) {j : Fin (D.sides i)}
    (h : (j : ℕ) = n % D.sides i) :
    rimPoint (π * (2 * (n : ℝ) + 1 / 2) / D.sides i) = D.edgePoint i j := by
  have hk : (D.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  obtain ⟨q, e⟩ : ∃ q : ℕ, n = (j : ℕ) + q * D.sides i :=
    ⟨n / D.sides i, by rw [h, Nat.mul_comm]; exact (Nat.mod_add_div n (D.sides i)).symm⟩
  refine Subtype.ext ?_
  simp only [rimPoint, edgePoint]
  refine congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨(q : ℤ), ?_⟩)
  have e' : (n : ℝ) = (j : ℕ) + q * D.sides i := by exact_mod_cast e
  push_cast
  field_simp
  linear_combination 4 * e'

namespace ThinPosition

/-- **A held gap fixes the partner of its chord.**  The rectangle of a gap in a section with
three edges ends in the other section of the region, and no further side is on the two faces. -/
theorem partners_subsingleton_of_gap (T : D.ThinPosition C) (hX : IsPared P)
    (hP : IsIncompressiblePair P) (hm : 0 < m) (hD : D.IsPrime) (h2 : D.HasTwoSides)
    {c : D.Chord} {b : Bool} (hc : (c.snd : ℕ) = ((c.fst : ℕ) + 1) % D.sides c.disc)
    {z : closedBall (0 : ℂ) 1}
    (hgap : range (D.gapArc c.disc c.fst) ⊆ connectedComponentIn (D.middleTrace C c.disc) z)
    (h3 : 3 ≤ (D.meetingEdges C c.disc z).ncard) (w : Fin m × Bool)
    (honly : ∀ i' b' z', D.side i' b' z' ∈ D.region C (D.side c.disc b z) →
      (i', b') = (c.disc, b) ∨ (i', b') = w) :
    (DiscSystem.partners c b).Subsingleton ∧
      ∃ (d : D.Chord) (b' : Bool) (z' : closedBall (0 : ℂ) 1), (d.disc, b') = w ∧
        Partner c b d b' ∧ D.side d.disc b' z' ∈ D.region C (D.side c.disc b z) ∧
        ((d.snd : ℕ) = ((d.fst : ℕ) + 1) % D.sides d.disc ∧
          range (D.gapArc d.disc d.fst) ⊆ connectedComponentIn (D.middleTrace C d.disc) z' ∨
        (d.fst : ℕ) = ((d.snd : ℕ) + 1) % D.sides d.disc ∧
          range (D.gapArc d.disc d.snd) ⊆ connectedComponentIn (D.middleTrace C d.disc) z') := by
  have := hX.t2Space
  obtain ⟨i, j, j', hne⟩ := c
  simp only at hc hgap h3 honly ⊢
  have hk := hD.two_le_sides i
  have hj' : (D.nextSlot ⟨i, j⟩).2 = j' := Fin.ext hc.symm
  have hjj : D.edgeFace i b j ≠ D.edgeFace i b j' := fun h =>
    hne (hD.edgeFace_injective i b h)
  have hz : z ∈ D.middleTrace C i :=
    connectedComponentIn_nonempty_iff.1 ⟨_, hgap (mem_range_self 0)⟩
  obtain ⟨across, rev, R, hac, hR, -, -⟩ := exists_gapInvolution hX hP hD h2
  obtain ⟨-, hne', -, hfaces⟩ := hac (⟨i, j⟩, b)
  obtain ⟨-, hsub, hRP, hRside, hR0, hflip⟩ := hR (⟨i, j⟩, b)
  obtain ⟨-, -, -, -, hR0', -⟩ := hR (across (⟨i, j⟩, b))
  generalize across (⟨i, j⟩, b) = g' at hne' hfaces hflip hR0'
  obtain ⟨⟨i', l⟩, b'⟩ := g'
  set R₁ := R (⟨i, j⟩, b)
  set φ : I → I := fun u => if rev (⟨i, j⟩, b) then unitInterval.symm u else u with hφ
  simp only at hne' hfaces hR0 hR0' hflip
  -- the rectangle lies in the region
  have hoff : ∀ y ∈ range R₁, y ∉ frontier C := fun y hy hyf =>
    notMem_parabolic_of_mem_frontier hX T.isNormal.isFibred hyf (hsub hy).1
  have hpre : IsPreconnected (range R₁) := isPreconnected_range R₁.continuous
  have hg0 : D.side i b (D.gapArc i j 0) ∈ D.region C (D.side i b z) :=
    T.side_mem_region_of_mem_component hz (hgap (mem_range_self 0))
  have hCl : IsClosed C := T.isNormal.isFibred.1
  have hRC : range R₁ ⊆ C := fun y hy => interior_subset
    ((isPreconnected_iff_subset_of_disjoint.1 hpre _ _ isOpen_interior hCl.isOpen_compl
      (fun v hv => (em (v ∈ C)).imp (fun h => by_contra fun h' =>
        hoff v hv (hCl.frontier_eq.symm.subset ⟨h, h'⟩)) id)
      (eq_empty_of_forall_notMem fun v hv => hv.2.2 (interior_subset hv.2.1))).resolve_right
        (fun h => h ⟨_, hR0 0⟩ (connectedComponentIn_subset _ _ hg0).1) hy)
  have hRreg : range R₁ ⊆ D.region C (D.side i b z) := by
    rw [region, connectedComponentIn_eq hg0]
    exact hpre.subset_connectedComponentIn ⟨_, hR0 0⟩ fun y hy => ⟨hRC hy, (hsub hy).2⟩
  have hfar : ∀ u, D.side i' b' (D.gapArc i' l u) = R₁ (1, φ u) := fun u => by
    rw [← hR0' u, hflip, unitInterval.symm_zero]
  have hfarR : ∀ u, D.side i' b' (D.gapArc i' l u) ∈ D.region C (D.side i b z) := fun u =>
    hRreg ⟨_, (hfar u).symm⟩
  obtain rfl : (i', b') = w := (honly i' b' _ (hfarR 0)).resolve_left hne'
  refine ⟨?_, ?_⟩
  swap
  · -- the chord of the gap at the other end
    set l' := (D.nextSlot ⟨i', l⟩).2
    have hll : l ≠ l' := fun h => hjj <| by
      rw [hj', ← h, pair_eq_singleton] at hfaces
      exact (mem_singleton_iff.1 (hfaces.subset (mem_insert _ _))).trans
        (mem_singleton_iff.1 (hfaces.subset (mem_insert_of_mem _ rfl))).symm
    have hG : range (D.gapArc i' l) ⊆
        connectedComponentIn (D.middleTrace C i') (D.gapArc i' l 0) :=
      (isPreconnected_range (continuous_gapArc i' l)).subset_connectedComponentIn
        (mem_range_self 0) <| range_subset_iff.2 fun u =>
          (T.isNormal.side_mem_iff i' b' _).1 (connectedComponentIn_subset _ _ (hfarR u)).1
    rw [hj'] at hfaces
    rcases pair_eq_pair_iff.1 hfaces with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨⟨i', l, l', hll⟩, b', _, rfl, ⟨hne'.symm, h₁, h₂⟩, hfarR 0, Or.inl ⟨rfl, hG⟩⟩
    · exact ⟨⟨i', l', l, hll.symm⟩, b', _, rfl, ⟨hne'.symm, h₁, h₂⟩, hfarR 0, Or.inr ⟨rfl, hG⟩⟩
  suffices h : ∀ u ∈ DiscSystem.partners (⟨i, j, j', hne⟩ : D.Chord) b, u = (i', b') from
    fun u hu v hv => (h u hu).trans (h v hv).symm
  rintro ⟨id', bu⟩ ⟨⟨iu, p, q, hpq⟩, -, ⟨hu, hFp, hFq⟩, rfl⟩
  simp only at hu hFp hFq ⊢
  by_contra huw
  -- a third edge and its face on the other side
  obtain ⟨l₀, hl₀, hl₀j, hl₀j'⟩ : ∃ l₀ ∈ D.meetingEdges C i z, l₀ ≠ j ∧ l₀ ≠ j' := by
    by_contra! h
    have : (D.meetingEdges C i z).ncard ≤ ({j, j'} : Set (Fin (D.sides i))).ncard :=
      ncard_le_ncard fun x hx => (em (x = j)).imp id fun hxj => mem_singleton_iff.2 (h x hx hxj)
    have := ncard_insert_le j ({j'} : Set (Fin (D.sides i)))
    rw [ncard_singleton] at this
    omega
  obtain ⟨i₂, b₂, z₂, hs₂, hR₂, -, hfwd, -⟩ := T.exists_next_section hX hP hm hD h2 b h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((honly i₂ b₂ z₂ hR₂).resolve_left hs₂)
  obtain ⟨l₁, -, hl₁⟩ := hfwd l₀ hl₀
  -- the two connections on the sphere
  let half : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have hhalf : half ≠ 0 ∧ half ≠ 1 :=
    ⟨fun h => by simpa [half] using congrArg Subtype.val h,
      fun h => by simpa [half] using congrArg Subtype.val h⟩
  have hgP : ∀ (s : Fin m) (t : Bool) (e : Fin (D.sides s)),
      D.side s t (D.gapArc s e half) ∉ P := fun s t e h =>
    ((slab_gapArc_mem s e half (height t)).2.1 h).elim hhalf.1 hhalf.2
  set line := range fun s : I => R₁ (s, half)
  set seg := D.side i₂ b₂ '' chordSet (D.gapArc i₂ l half) (D.edgePoint i₂ l₁)
  set L := line ∪ seg ∪ D.edgeFace i₂ b₂ l₁
  set K := D.connect (iu, bu) p q
  have hlineP : ∀ y ∈ line, y ∉ P := by
    rintro _ ⟨s, rfl⟩ h
    exact ((hRP _).1 h).elim hhalf.1 hhalf.2
  have hend : R₁ (1, half) = D.side i₂ b₂ (D.gapArc i₂ l half) := by
    have hs : unitInterval.symm half = half := Subtype.ext (by norm_num [half])
    rw [hfar half, hφ]
    simp only
    split_ifs <;> simp [hs]
  have hline_side : ∀ y ∈ line, ∀ s t v, y = D.side s t v →
      (s, t) = (i, b) ∨ (s, t) = (i₂, b₂) := by
    rintro _ ⟨a, rfl⟩ s t v hy
    rcases hRside (a, half) ⟨s, t, v, hy⟩ with ha | ha <;>
      simp only [show a = _ from ha] at hy
    · exact Or.inl (side_inj (hy.symm.trans (hR0 half))).1
    · exact Or.inr (side_inj (hy.symm.trans hend)).1
  have hFl : D.edgeFace iu bu p ≠ D.edgeFace i₂ b₂ l₁ ∧
      D.edgeFace iu bu q ≠ D.edgeFace i₂ b₂ l₁ := by
    rw [← hFp, ← hFq, hl₁]
    exact ⟨fun h => hl₀j (hD.edgeFace_injective i b h).symm,
      fun h => hl₀j' (hD.edgeFace_injective i b h).symm⟩
  have hPK : ∀ y ∈ K, y ∈ P → y ∈ D.edgeFace iu bu p ∨ y ∈ D.edgeFace iu bu q := by
    rintro y ((hy | ⟨v, hv, rfl⟩) | hy) hyP
    · exact Or.inl hy
    · rcases eq_or_eq_of_mem_chordSet hv ((D.slab_mem_iff _ _).1 hyP).1 with rfl | rfl
      exacts [Or.inl (side_mem_edgeFace _ _ _), Or.inr (side_mem_edgeFace _ _ _)]
    · exact Or.inr hy
  have hKL : Disjoint K L := by
    refine disjoint_left.2 fun y hy hyL => ?_
    rcases hyL with (hl | ⟨v, hv, rfl⟩) | hl
    · rcases connect_subset _ _ _ hy with h | ⟨v, rfl⟩
      · exact hlineP y hl h.1
      · rcases hline_side _ hl _ _ v rfl with h | h
        exacts [hu h.symm, huw h]
    · rcases connect_subset _ _ _ hy with h | ⟨v', hv'⟩
      · rcases eq_or_eq_of_mem_chordSet hv ((D.slab_mem_iff _ _).1 h.1).1 with rfl | rfl
        · exact hgP i₂ b₂ l h.1
        · rcases hPK _ hy h.1 with h' | h'
          exacts [hFl.1 (edgeFace_eq_of_mem h' (side_mem_edgeFace _ _ _)),
            hFl.2 (edgeFace_eq_of_mem h' (side_mem_edgeFace _ _ _))]
      · exact huw (side_inj hv').1
    · rcases hPK y hy (connectedComponentIn_subset _ _ hl).1 with h' | h'
      exacts [hFl.1 (edgeFace_eq_of_mem h' hl), hFl.2 (edgeFace_eq_of_mem h' hl)]
  have hLp : IsPreconnected L :=
    IsPreconnected.union _ (Or.inr (mem_image_of_mem _ (right_mem_chordSet _ _)))
      (side_mem_edgeFace i₂ b₂ l₁)
      (IsPreconnected.union _ ⟨1, hend⟩ (mem_image_of_mem _ (left_mem_chordSet _ _))
        (isPreconnected_range (by fun_prop))
        ((isPreconnected_chordSet _ _).image _ (continuous_side _ _).continuousOn))
      isPreconnected_connectedComponentIn
  have hLc : IsClosed L :=
    ((isCompact_range (by fun_prop : Continuous fun s : I => R₁ (s, half))).isClosed.union
      ((isClosed_chordSet _ _).isCompact.image (continuous_side _ _)).isClosed).union
      (isClosed_edgeFace hX.isClosed _ _ _)
  have hparb : parabolic P ⊆ TopManifold.boundary 3 X :=
    closure_minimal sdiff_subset (TopManifold.isClosed_boundary_of_forall_exists_chart
      hX.isManifold.exists_halfSpace_chart)
  obtain ⟨ι, e, hι, hec, hei, he, hS⟩ := exists_boundarySphere_of_side (D := D) i b
  have hPb : P ∩ D.cut ⊆ TopManifold.boundary 3 X ∩ D.cut :=
    inter_subset_inter_left _ hX.subset_boundary
  have hKj : D.side i b (D.edgePoint i j) ∈ K := mem_connect (Or.inl hFp.symm)
  have hKj' : D.side i b (D.edgePoint i j') ∈ K := mem_connect (Or.inr hFq.symm)
  have hLg : D.side i b (D.gapArc i j half) ∈ L := Or.inl (Or.inl ⟨0, hR0 half⟩)
  have hLl : D.side i b (D.edgePoint i l₀) ∈ L :=
    Or.inr (hl₁.symm ▸ side_mem_edgeFace i b l₀)
  obtain ⟨hKι, hKoff⟩ := hS K (isPreconnected_connect _ _ _) (fun x hx =>
    (connect_subset _ _ _ hx).imp (fun h => hPb h) fun h => ⟨(iu, bu), hu.symm, h⟩) ⟨_, hKj⟩
  obtain ⟨hLι, hLoff⟩ := hS L hLp (by
    rintro x ((⟨s, rfl⟩ | ⟨v, -, rfl⟩) | hx)
    exacts [Or.inl ⟨hparb (hsub (mem_range_self _)).1, (hsub (mem_range_self _)).2⟩,
      Or.inr ⟨(i₂, b₂), hne', mem_range_self _⟩,
      Or.inl (hPb (connectedComponentIn_subset _ _ hx))]) ⟨_, hLg⟩
  -- their order round the rim
  obtain ⟨k, hkk⟩ : ∃ k, k = D.sides i := ⟨_, rfl⟩
  set s := ((l₀ : ℕ) + k - j) % k with hs
  have hjk := j.isLt.trans_eq hkk.symm
  have hlk := l₀.isLt.trans_eq hkk.symm
  have hsk : s < k := Nat.mod_lt _ (by omega)
  have hsl : ((j : ℕ) + s) % k = l₀ := by
    rw [hs, Nat.add_mod_mod, show (j : ℕ) + ((l₀ : ℕ) + k - j) = l₀ + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hlk]
  have hs2 : 2 ≤ s := by
    by_contra! h
    interval_cases s
    · exact hl₀j (Fin.ext (by rw [← hsl, Nat.add_zero, Nat.mod_eq_of_lt hjk]))
    · exact hl₀j' (Fin.ext (hsl.symm.trans (hkk ▸ hc.symm)))
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hsr : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hskr : (s : ℝ) + 1 ≤ k := by exact_mod_cast hsk
  have mono : ∀ {a c : ℝ}, a < c → π * a / k < π * c / k := fun h =>
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h Real.pi_pos) hk0
  subst hkk
  have e0 : rimPoint (π * (2 * ((j : ℕ) : ℝ) + 1 / 2) / D.sides i) = D.edgePoint i j := rfl
  have e2 : rimPoint (π * (2 * (((j : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) / D.sides i) = D.edgePoint i j' :=
    rimPoint_eq_edgePoint _ hc
  have e3 : rimPoint (π * (2 * (((j : ℕ) + s : ℕ) : ℝ) + 1 / 2) / D.sides i) = D.edgePoint i l₀ :=
    rimPoint_eq_edgePoint _ hsl.symm
  have e1 : rimPoint (π * (2 * ((j : ℕ) : ℝ) + 1 + 1 / 2) / D.sides i) = D.gapArc i j half := rfl
  push_cast at e2 e3
  have hpre' : ∀ {U : Set X}, IsPreconnected U → U ⊆ range ι → IsPreconnected (ι ⁻¹' U) :=
    fun {U} h h' => hι.isInducing.isPreconnected_image.1 (by rwa [image_preimage_eq_of_subset h'])
  refine false_of_crossing_spans hec hei
    (θ₀ := π * (2 * ((j : ℕ) : ℝ) + 1 / 2) / D.sides i)
    (θ₁ := π * (2 * ((j : ℕ) : ℝ) + 1 + 1 / 2) / D.sides i)
    (θ₂ := π * (2 * (((j : ℕ) : ℝ) + 1) + 1 / 2) / D.sides i)
    (θ₃ := π * (2 * (((j : ℕ) : ℝ) + s) + 1 / 2) / D.sides i)
    (mono (by linarith)) (mono (by linarith)) (mono (by linarith)) ?_
    (hpre' (isPreconnected_connect _ _ _) hKι)
    ((isClosed_connect hX.isClosed _ _ _).preimage hι.continuous) (hpre' hLp hLι)
    (hLc.preimage hι.continuous) (hKL.preimage ι)
    (fun v hv => by simp only [mem_preimage, he]; exact ⟨hKoff v hv, hLoff v hv⟩) ?_ ?_ ?_ ?_
  · rw [show π * (2 * ((j : ℕ) : ℝ) + 1 / 2) / D.sides i + 2 * π =
      π * (2 * ((j : ℕ) : ℝ) + 1 / 2 + 2 * D.sides i) / D.sides i by field_simp]
    exact mono (by linarith)
  all_goals rw [mem_preimage, he]
  exacts [e0.symm ▸ hKj, e2.symm ▸ hKj', e1.symm ▸ hLg, e3.symm ▸ hLl]

end ThinPosition

end SkeinStructure.Guts.DiscSystem

end
