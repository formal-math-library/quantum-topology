import Canon.Bridge.Proofs.ShadowStateSum.Picture.UsedLink
import Canon.Bridge.Proofs.ShadowStateSum.RowWord
import Canon.Bridge.Proofs.ShadowStateSum.Traced.Numbered
import Canon.Bridge.Proofs.ShadowStateSum.Traced.SubCaps
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.WordTraced

/-!
# The legs and pairs of the used link of a row

The link of the used strands runs along the generic strands of the legs, arches and meridians of
these, so it traces the sorting of their bundles and the caps of their pairs, and each of its
components crosses a meridian.

## Main definitions

* `Canon.ShadowRow.usedStrands`: the used strands at a side, from the left.

## Main results

* `Canon.ShadowRow.RowArcs.IsUsedLink.exists_isDoublePoint`;
* `Canon.ShadowRow.RowArcs.IsUsedLink.traced_usedCaps`.
-/

noncomputable section

namespace Canon.ShadowRow

open Set Real SlicedTangle Link
open CraneYetter (IsPairedRow rowStrand rowArch rowInterval rowRadius rowRadius_mem strandPlace
  contDiff_rowArch rowStrand_apply_one legStrand_eq_rowStrand isStrandPlacement_strandPlace)
open ChainMail (legStrand archStrand pairMeridian archHeight archRadius archRadius_mem stepStart
  twentyFive_le_stepStart contDiff_legStrand meridianPath meridianHeight meridianHeight_mem
  ringedPoint crossingAngle not_isSimplePoint_ringedPoint exists_eq_legStrand_of_mid)

attribute [local instance high] instBEqOfDecidableEq

universe v

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {σ : Type} [DecidableEq σ]

/-- The used strands at a side, from the left. -/
def usedStrands (used : σ → Finset (Fin 4)) (x : σ × Bool) : List (Fin 4) :=
  (List.finRange 4).filter (· ∈ sideUsed used x)

omit [DecidableEq σ] in
theorem mem_usedStrands {used : σ → Finset (Fin 4)} {x : σ × Bool} {m : Fin 4} :
    m ∈ usedStrands used x ↔ m ∈ sideUsed used x := by
  simp [usedStrands]

omit [DecidableEq σ] in
theorem pairwise_usedStrands (used : σ → Finset (Fin 4)) (x : σ × Bool) :
    (usedStrands used x).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange 4).sublist List.filter_sublist

omit [DecidableEq σ] in
theorem usedStrands_ne_nil_iff {used : σ → Finset (Fin 4)} (c : σ) :
    usedStrands used (c, true) ≠ [] ↔ (used c).Nonempty := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ h
    rw [mem_usedStrands, sideUsed_true] at hm
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    exact List.ne_nil_of_mem (mem_usedStrands.2 (by rwa [sideUsed_true]))

variable {L L' : List (σ × Bool)} {dir : σ → Fin 4 → Bool} {ι : Type*}
  {B : RowArcs L L' dir ι} {used : σ → Finset (Fin 4)} {K : Link}

namespace RowArcs.IsUsedLink

variable (hK : B.IsUsedLink used K)
include hK

/-- The link follows the generic strands of the used ones from the first step up to the arches. -/
theorem follows_legStrand {x : σ × Bool} {m : Fin 4} (hm : m ∈ sideUsed used x) :
    K.Follows (pairDir dir x m) (legStrand strandPlace L L' x m)
      (Ico 25 (archHeight L' - archRadius (L'.idxOf x) (strandPlace m).1)) :=
  ((hK.follows_leg hm).mono fun h hh =>
      show h ∈ rowInterval L' x m from ⟨by linarith [hh.1], hh.2⟩).congr
    (uniqueDiffOn_Ici 25) (fun _ hh => hh.1) (fun _ hh => legStrand_eq_rowStrand x m hh)
    fun h _ => ((contDiff_legStrand x m).differentiable (by simp)) h

variable (h : IsPairedRow L L')
include h

/-- Between the first and the last step the link is on used legs. -/
theorem exists_eq_usedLeg (q : E) (hq : q ∈ K.image) (h₀ : 25 ≤ (groundPoint q).2)
    (h₁ : (groundPoint q).2 ≤ stepStart L'.length) :
    ∃ a : (σ × Bool) × Fin 4, a.1 ∈ L ∧ a.2 ∈ usedStrands used a.1 ∧
      q = legStrand strandPlace L L' a.1 a.2 (groundPoint q).2 := by
  obtain ⟨x, m, hm, e⟩ := hK.exists_eq_rowStrand_of_mid hq
    (show 45 / 2 < q 1 by linarith [show (groundPoint q).2 = q 1 from rfl]) h₁
  exact ⟨(x, m), h.mem x, mem_usedStrands.2 hm, e.trans (legStrand_eq_rowStrand x m h₀).symm⟩

/-- Over the place of a leg there are only used legs. -/
theorem exists_eq_usedLeg_of_ground (a : (σ × Bool) × Fin 4) (_ : a.1 ∈ L) (u : ℝ)
    (hu : u ∈ Icc (25 : ℝ) (stepStart L'.length)) (q : E) (hq : q ∈ K.image)
    (e : groundPoint q = groundPoint (legStrand strandPlace L L' a.1 a.2 u)) :
    ∃ b : (σ × Bool) × Fin 4, b.1 ∈ L ∧ b.2 ∈ usedStrands used b.1 ∧
      q = legStrand strandPlace L L' b.1 b.2 u := by
  have h2 : (groundPoint q).2 = u := by rw [e, ChainMail.groundPoint_legStrand]
  obtain ⟨b, hb, hb', e'⟩ := hK.exists_eq_usedLeg h q hq (h2 ▸ hu.1) (h2 ▸ hu.2)
  exact ⟨b, hb, hb', h2 ▸ e'⟩

/-- Above the last step it is on the used arches and the meridians round used strands. -/
theorem exists_usedPair (q : E) (hq : q ∈ K.image)
    (h₁ : stepStart L'.length ≤ (groundPoint q).2) :
    ∃ x ∈ L', L'.idxOf x % 2 = 0 ∧
      ((∃ m ∈ usedStrands used x, ∃ t, q = archStrand strandPlace L' x m t) ∨
        (∃ θ, q = pairMeridian L' (L'.idxOf x) θ) ∧ usedStrands used x ≠ []) := by
  rcases hK.exists_eq_of_high h hq h₁ with ⟨c, m, hm, t, e⟩ | ⟨c, θ, hc, e⟩
  · exact ⟨(c, true), h.mem_cap _, h.even c,
      .inl ⟨m, mem_usedStrands.2 (by rwa [sideUsed_true]), t, e⟩⟩
  · exact ⟨(c, true), h.mem_cap _, h.even c, .inr ⟨⟨θ, e⟩, (usedStrands_ne_nil_iff c).2 hc⟩⟩

/-- **Every component has a double point**, at a meridian. -/
theorem exists_isDoublePoint (i : Fin K.numComponents) : ∃ u, K.IsDoublePoint (i, u) := by
  suffices ∃ q ∈ range (K.curve i), ¬K.IsSimplePoint q by
    obtain ⟨_, ⟨u, rfl⟩, hq⟩ := this
    refine ⟨u, by_contra fun hn => hq fun j w e hd => hn ?_⟩
    exact (Link.isDoublePoint_iff_of_curve_eq e).1 hd
  have hA := twentyFive_le_stepStart L'.length
  have crossed : ∀ c, ∀ m ∈ used c, meridianHeight L' (crossingAngle strandPlace m) ∈
        rowInterval L' (c, true) m ∧
      ¬K.IsSimplePoint (ringedPoint strandPlace L L' (c, true)
        (crossingAngle strandPlace m) m) ∧
      ¬K.IsSimplePoint (meridianPath L' (c, true) (-crossingAngle strandPlace m)) ∧
      ringedPoint strandPlace L L' (c, true) (crossingAngle strandPlace m) m =
        rowStrand L L' (c, true) m (meridianHeight L' (crossingAngle strandPlace m)) := by
    intro c m hm
    obtain ⟨b₀, b₁⟩ := meridianHeight_mem (L' := L') (crossingAngle strandPlace m)
    obtain ⟨-, r1⟩ := rowRadius_mem (L' := L') ((c, true) : σ × Bool) m
    have hI : meridianHeight L' (crossingAngle strandPlace m) ∈ rowInterval L' (c, true) m :=
      ⟨by linarith, by simp only [archHeight]; linarith⟩
    have e : ringedPoint strandPlace L L' (c, true) (crossingAngle strandPlace m) m =
        rowStrand L L' (c, true) m (meridianHeight L' (crossingAngle strandPlace m)) :=
      legStrand_eq_rowStrand _ _ (by linarith)
    obtain ⟨n₁, n₂⟩ := not_isSimplePoint_ringedPoint (m := m) isStrandPlacement_strandPlace h.perm
      (e ▸ (hK.follows_leg (x := (c, true)) (by rwa [sideUsed_true])).mem_image hI)
      ((hK.follows_meridian ⟨m, hm⟩).mem_image (mem_univ _))
    exact ⟨hI, n₁, n₂, e⟩
  have left : ∀ c, ∀ m ∈ used c, ∀ u ∈ rowInterval L' (c, true) m,
      rowStrand L L' (c, true) m u ∈ range (K.curve i) →
      ∃ q ∈ range (K.curve i), ¬K.IsSimplePoint q := fun c m hm u hu e => by
    obtain ⟨hI, n₁, -, e'⟩ := crossed c m hm
    exact ⟨_, e' ▸ (hK.follows_leg (x := (c, true)) (by rwa [sideUsed_true])).mem_range
      isPreconnected_Ioo hu hI e, n₁⟩
  have hjoin : ∀ c m, let r := rowRadius L' (c, true) m
      archHeight L' - 5 / 4 * r ∈ rowInterval L' (c, true) m ∧
      archHeight L' - 5 / 4 * r ∈ rowInterval L' (c, false) (Fin.rev m) ∧
      rowStrand L L' (c, true) m (archHeight L' - 5 / 4 * r) =
          rowArch L' (c, true) m (-(5 / 4)) ∧
        rowStrand L L' (c, false) (Fin.rev m) (archHeight L' - 5 / 4 * r) =
          rowArch L' (c, true) m (5 / 4) := by
    intro c m r
    obtain ⟨r0, r1⟩ := rowRadius_mem (L' := L') ((c, true) : σ × Bool) m
    have hH : archHeight L' = stepStart L'.length + 16 := rfl
    have hr : r = rowRadius L' (c, true) m := rfl
    obtain ⟨e₁, e₂⟩ := h.rowStrand_eq_rowArch c m (u := archHeight L' - 5 / 4 * r)
      (by linarith) (by linarith)
    have hdiv : (archHeight L' - (archHeight L' - 5 / 4 * r)) / rowRadius L' (c, true) m =
        5 / 4 := by
      rw [sub_sub_cancel, hr, mul_div_cancel_right₀ _ (by linarith)]
    rw [hdiv] at e₁ e₂
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, ?_⟩, e₁, e₂⟩
    rw [h.rowRadius_rev c m]
    linarith
  have arch : ∀ c, ∀ m ∈ used c, ∀ t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2),
      rowArch L' (c, true) m t ∈ range (K.curve i) →
      ∃ q ∈ range (K.curve i), ¬K.IsSimplePoint q := fun c m hm t ht e => by
    obtain ⟨hu, -, e₁, -⟩ := hjoin c m
    exact left c m hm _ hu
      (e₁ ▸ (hK.follows_arch hm).mem_range isPreconnected_Ioo ht ⟨by norm_num, by norm_num⟩ e)
  have leg : ∀ x, ∀ m ∈ sideUsed used x, ∀ u ∈ rowInterval L' x m,
      rowStrand L L' x m u ∈ range (K.curve i) →
      ∃ q ∈ range (K.curve i), ¬K.IsSimplePoint q := by
    rintro ⟨c, _ | _⟩ m hm u hu e
    · obtain ⟨-, hv, -, e₂⟩ := hjoin c m.rev
      rw [Fin.rev_rev] at hv e₂
      exact arch c m.rev (mem_sideUsed_false.1 hm) (5 / 4) ⟨by norm_num, by norm_num⟩
        (e₂ ▸ (hK.follows_leg hm).mem_range isPreconnected_Ioo hu hv e)
    · exact left c m (by simpa using hm) u hu e
  rcases hK.pieces (q := K.curve i 0) (mem_iUnion.2 ⟨i, 0, rfl⟩) with
    ⟨x, m, hm, u, hu, e⟩ | ⟨c, m, hm, t, ht, e⟩ | ⟨c, θ, ⟨m, hm⟩, e⟩ | ⟨a, ha, t, ht, e⟩
  · exact leg x m hm u hu ⟨0, e⟩
  · exact arch c m hm t ht ⟨0, e⟩
  · exact ⟨_, (hK.follows_meridian ⟨m, hm⟩).mem_range isPreconnected_univ (mem_univ θ)
      (mem_univ (- -crossingAngle strandPlace m)) ⟨0, e⟩, (crossed c m hm).2.2.1⟩
  · obtain ⟨-, r1⟩ := rowRadius_mem (L' := L') (B.left a).1 (B.left a).2
    refine leg (B.left a).1 (B.left a).2 ha (45 / 2 - -(1 / 2))
      ⟨by norm_num, by simp only [archHeight]; linarith⟩ ?_
    rw [← B.eq_left a (-(1 / 2)) ⟨by norm_num, by norm_num⟩]
    exact (hK.follows_arc ha).mem_range isPreconnected_Ioo ht ⟨by norm_num, by norm_num⟩ ⟨0, e⟩

variable {κ : Type v} {e : (σ × Bool) × Fin 4 → TangleEnd κ}
  (he : ∀ a, (e a).2 = pairDir dir a.1 a.2)
  (hflip : ∀ c m, e ((c, false), Fin.rev m) = (e ((c, true), m)).flip) (dc : σ → κ)
include he hflip

omit [DecidableEq σ] hK h he in
/-- The bundle at a side is that of its used strands. -/
theorem sideEnds_usedStrands (x : σ × Bool) :
    sideEnds (fun c => (usedStrands used (c, true)).map fun m => e ((c, true), m)) x =
      (usedStrands used x).map fun m => e (x, m) := by
  obtain ⟨c, _ | _⟩ := x
  · have hr : usedStrands used (c, false) = (usedStrands used (c, true)).reverse.map Fin.rev :=
      (map_rev_reverse (S := usedStrands used) (x := (c, true)) (y := (c, false))
        (pairwise_usedStrands used) fun m => by
          simp [mem_usedStrands, mem_sideUsed_false]).symm
    simp [sideEnds, dualEnds, hr, List.map_reverse, hflip, Function.comp_def]
  · rfl

omit hK h he hflip in
/-- Nested caps in the two ways of writing them. -/
theorem nestedCaps_append_singleton (a : TangleEnd κ) : ∀ r : List (TangleEnd κ),
    ChainMail.nestedCaps (r ++ [a]) =
      (ChainMail.nestedCaps r).map (Slice.whisker · [a] [a.flip]) ++ [⟨[], .cap a, []⟩]
  | [] => rfl
  | b :: r => by
    simp [ChainMail.nestedCaps, nestedCaps_append_singleton a r, Slice.whisker]

omit hK h he hflip in
theorem nestedCaps_reverse : ∀ s : List (TangleEnd κ),
    ChainMail.nestedCaps s.reverse = capsWord s
  | [] => rfl
  | a :: s => by
    rw [List.reverse_cons, nestedCaps_append_singleton, nestedCaps_reverse s, capsWord]

/-- **The meridians and caps of pairs with used strands are traced.** -/
theorem traced_usedCaps : ∀ cs : List σ, (∀ c ∈ cs, (used c).Nonempty) →
    Traced K (ShadowRow.caps (Coupon := NoCoupon κ)
        (fun c => (usedStrands used (c, true)).map fun m => e ((c, true), m)) dc cs).slices
      ((subRow (usedStrands used) (cs.flatMap jointSides)).map
        (subLinePoint (usedStrands used) strandPlace L L' L'.length)) []
      (cs.flatMap fun c => subPairCrossings (usedStrands used) strandPlace L L' (c, true))
  | [], _ => .nil _
  | c :: cs, hcs => by
    have hne := (usedStrands_ne_nil_iff c).2 (hcs c List.mem_cons_self)
    have hS := pairwise_usedStrands used
    have hpair := traced_subPair isStrandPlacement_strandPlace h.perm h.nodup hS
      (hK.exists_usedPair h) (hK.exists_eq_usedLeg_of_ground h) (x := (c, true)) (y := (c, false))
      (h.mem_cap _) (h.mem_cap _) (h.even c) (h.next c)
      (d := fun m => pairDir dir (c, true) m) (d' := fun m => pairDir dir (c, false) m)
      (fun m hm => hK.follows_legStrand (mem_usedStrands.1 hm))
      (fun m hm => hK.follows_legStrand (mem_usedStrands.1 hm))
      (fun m => by simp [pairDir])
      (fun m => by simp [mem_usedStrands, mem_sideUsed_false])
      (fun m hm => (hK.follows_arch (m := m)
        (by simpa [mem_usedStrands] using hm)).mono fun t ht => by rwa [neg_div] at ht)
      ((hK.follows_meridian (hcs c List.mem_cons_self)).comp_neg.mono fun _ _ => trivial)
      hne (e := fun m => e ((c, true), m)) (fun m _ => he _) (dc c)
    have hdual : dualEnds ((usedStrands used (c, true)).map fun m => e ((c, true), m)) =
        ((usedStrands used (c, true)).map fun m => e ((c, true), m)).reverse.map TangleEnd.flip := by
      simp [dualEnds, List.map_reverse]
    rw [nestedCaps_reverse, ← hdual] at hpair
    have hw := hpair.whisker (l := []) (Pl := [])
      (r := (cs.flatMap jointSides).flatMap (sideEnds fun c =>
        (usedStrands used (c, true)).map fun m => e ((c, true), m)))
      (Pr := (subRow (usedStrands used) (cs.flatMap jointSides)).map
        (subLinePoint (usedStrands used) strandPlace L L' L'.length)) rfl
      (by rw [← map_subRow (S := usedStrands used) (f := sideEnds fun c =>
          (usedStrands used (c, true)).map fun m => e ((c, true), m))
          (e := e) (fun y => sideEnds_usedStrands hflip y), List.length_map, List.length_map])
      (by simp) fun p hp' => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp'
        exact isSimplePoint_subLinePoint isStrandPlacement_strandPlace h.perm h.nodup
          (hK.exists_eq_usedLeg_of_ground h) le_rfl (h.mem _)
    have := hw.append (R := [])
      (by simpa using traced_usedCaps cs fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
    simpa [ShadowRow.caps, jointCaps, ShadowRow.nestedCaps, SlicedTangle.tensor, jointSides,
      subRow, SlicedTangle.copy, SlicedTangle.comp, SlicedTangle.whiskerRight,
      SlicedTangle.whiskerLeft] using this

end RowArcs.IsUsedLink

end Canon.ShadowRow

end
