import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.BigonEuler
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.CrossingWeights
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.BigonJoins

/-!
# The true degrees of the surfaces of a second move

Over a markless state, colour the points by their keys: only the sides of the bigon where the
resolution turns back, one strand and the side beside it where the strands pass through.  Then
the true regions of the surfaces into the two states of the move have equal degrees in all: a disc
on the small circle against two half discs, or a cylinder against a half cylinder and a half disc.

## Main results

* `ClarkMorrisonWalker.hasWeight_bigonSurface_turn`;
* `ClarkMorrisonWalker.hasWeight_bigonSurface_pass`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum Relation DisorientedSurface

/-- The classes that meet a set are counted by representatives that are pairwise apart. -/
theorem classCount_eq_card {α : Type*} [Fintype α] {s : Setoid α} {S R : Finset α}
    (hR : R ⊆ S) (hcover : ∀ z ∈ S, ∃ r ∈ R, s z r)
    (hapart : ∀ r ∈ R, ∀ r' ∈ R, s r r' → r = r') : classCount s S = R.card := by
  have hS : S.image (Quotient.mk s) = R.image (Quotient.mk s) := by
    refine Finset.Subset.antisymm (fun K hK => ?_) (Finset.image_subset_image hR)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hK
    obtain ⟨r, hr, hzr⟩ := hcover z hz
    exact Finset.mem_image.2 ⟨r, hr, (Quotient.sound hzr).symm⟩
  rw [classCount, hS, Finset.card_image_of_injOn fun r hr r' hr' e =>
    hapart r hr r' hr' (Quotient.exact e)]

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D') {B : Finset (Fin D.numCrossings)}
  {x : Fin D'.numCrossings} (hx : x = M.crossingA ∨ x = M.crossingB)

namespace BigonPoints

/-- The regions of the surface into the state with the `1`-smoothing at `x`. -/
abbrev regions (B : Finset (Fin D.numCrossings)) (x : Fin D'.numCrossings) :
    Setoid (EndPoint D D') :=
  regionPoints B (upperState M B x)
    (seamJoin (bigonMate M B (upperState M B x)) (bigonJoin M))

theorem curves_le_regions : curves M B x ≤ regions M B x :=
  curvePoints_le_regionPoints (isSeamPairing_bigonMate M B _)

include hx

/-- Points of one key lie on one region. -/
theorem regionKey_le_regions : Setoid.ker (regionKey M B) ≤ regions M B x :=
  (pieces_sup_join M B).ge.trans (sup_le ((pieces_le_curves M B hx).trans (curves_le_regions M))
    (Setoid.eqvGen_le fun z z' h =>
      .rel _ _ (.inr (.inr ⟨z, z', isEndAt_iff.2 rfl, isEndAt_iff.2 rfl, .inl h⟩))))

/-- The regions join only keys and oriented arcs at the new crossings. -/
theorem regions_le {t : Setoid (EndPoint D D')} (ht : Setoid.ker (regionKey M B) ≤ t)
    (harc : ∀ u : Fin D'.numCrossings × Fin 4, u.1 = M.crossingA ∨ u.1 = M.crossingB →
      ¬IsDisorientedAt D' (upperState M B x) u.1 → t (up u) (up (orientedPartner D' u))) :
    regions M B x ≤ t := by
  have hp : pieces M B ≤ t :=
    ((pieces_le_baseCurves M B).trans (baseCurves_le_regionKey M B)).trans ht
  have hb : baseCurves M B ≤ t := (baseCurves_le_regionKey M B).trans ht
  have hj : EqvGen.setoid (bigonJoin M) ≤ t :=
    (le_sup_right.trans (pieces_sup_join M B).le).trans ht
  refine regionPoints_le_iff.2 ⟨⟨fun y => hp (pieces_edge M B (inl y)),
    fun y hy => hp (pieces_lower M B (cutSetoid_orientedPartner hy))⟩,
    ⟨fun u => hp (pieces_edge M B (inr u)), fun u hu => ?_⟩, ?_⟩
  · rcases old_or_new M u with ⟨y, rfl⟩ | hn
    · rw [orientedPartner_old]
      exact hp (pieces_oldArc M B (mt (isDisorientedAt_bigonState_old M hx y.1).2 hu))
    · exact harc u hn hu
  · rintro z z' (h | ⟨s, rfl, rfl⟩)
    · exact hj (.rel _ _ h)
    have hslot : ∀ u : Fin 4, u - 1 = u + 3 ∧ u - 2 = u + 2 := by decide
    refine rel_bigonMate hx (fun c u => hj (.rel _ _ (.inl rfl))) ?_ ?_ ?_ ?_ s
    · exact M.edge_s ▸ hp (pieces_edge M B (inr (M.crossingA, M.s)))
    · exact M.edge_s_add_three ▸ hp (pieces_edge M B (inr (M.crossingA, M.s + 3)))
    · have h := hb (baseCurves_across M B (isEntrance_aSlot M (.inl rfl : (1 : Fin 4) = 1 ∨ _)).1)
      rwa [across_aSlot, (hslot M.t).1] at h
    · have h := hb (baseCurves_across M B (isEntrance_aSlot M (.inr rfl : (2 : Fin 4) = 1 ∨ _)).1)
      rwa [across_aSlot, (hslot M.t).2] at h

omit hx

/-- Keys with this value colour the old diagram. -/
theorem isColoured_lower (hB : ∀ c, ¬IsDisorientedAt D B c) {γ : EndPoint D D' → Bool}
    (hγ : Setoid.ker (regionKey M B) ≤ Setoid.ker γ) :
    IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) fun p => γ (inl p) := by
  have hp : pieces M B ≤ Setoid.ker γ :=
    ((pieces_le_baseCurves M B).trans (baseCurves_le_regionKey M B)).trans hγ
  exact ⟨fun y => (hp (pieces_edge M B (inl y))).symm,
    fun y => (hp (pieces_lower M B (cutSetoid_orientedPartner (hB y.1)))).symm⟩

/-- Keys with this value colour the new diagram, if the arcs at the new crossings keep it. -/
theorem isColoured_upper (hB : ∀ c, ¬IsDisorientedAt D B c) {γ : EndPoint D D' → Bool}
    (hγ : Setoid.ker (regionKey M B) ≤ Setoid.ker γ)
    (harc : ∀ u : Fin D'.numCrossings × Fin 4, u.1 = M.crossingA ∨ u.1 = M.crossingB →
      γ (up u) = γ (up (orientedPartner D' u))) :
    IsColoured D' (Finset.univ.filter fun c => D'.isPositive c = false) fun q => γ (inr q) := by
  have hp : pieces M B ≤ Setoid.ker γ :=
    ((pieces_le_baseCurves M B).trans (baseCurves_le_regionKey M B)).trans hγ
  refine ⟨fun u => (hp (pieces_edge M B (inr u))).symm, fun u => ?_⟩
  show γ (up (orientedPartner D' u)) = γ (up u)
  rcases old_or_new M u with ⟨y, rfl⟩ | hn
  · rw [orientedPartner_old]
    exact (hp (pieces_oldArc M B (hB y.1))).symm
  · exact (harc u hn).symm

/-- The two ends of a side lie on one piece. -/
theorem pieces_side {i : Fin 4} (hi : i = 0 ∨ i = 3) :
    pieces M B (up (aSlot M i)) (up (across M (aSlot M i))) := by
  have h := pieces_edge M B (inr (aSlot M i))
  simp only [Sum.map_inr, edge_aSlot M hi] at h
  exact h

/-- Opposite slots at the new crossings differ if they do at the start of a side. -/
theorem ne_at_new {γ : EndPoint D D' → Bool} (h₀ : γ (up (aSlot M 0)) ≠ γ (up (aSlot M 2)))
    (h₁ : γ (up (across M (aSlot M 0))) ≠ γ (up (across M (aSlot M 2))))
    {c : Fin D'.numCrossings} (hc : c = M.crossingA ∨ c = M.crossingB) :
    γ (inr (inl (c, 0))) ≠ γ (inr (inl (c, 2))) := by
  have hev : ∀ u : Fin 4, u = 0 ∨ u = 2 → u + 2 = 2 - u ∧ u - 2 = u + 2 := by decide
  have hs : M.s = 0 ∨ M.s = 2 := by
    have := M.s_even; revert this; generalize M.s = u; revert u; decide
  have ht : M.t = 0 ∨ M.t = 2 := by
    have := M.t_even; revert this; generalize M.t = u; revert u; decide
  rw [across_aSlot, across_aSlot, sub_zero, (hev _ ht).2] at h₁
  simp only [aSlot, add_zero] at h₀
  rcases hc with rfl | rfl
  · rcases hs with e | e <;> rw [e] at h₀
    exacts [h₀, Ne.symm h₀]
  · rcases ht with e | e <;> rw [e] at h₁
    exacts [h₁, Ne.symm h₁]

/-- Over a markless state the curves stay at their ends. -/
theorem curves_le_isLeft (hB : ∀ c, ¬IsDisorientedAt D B c) :
    curves M B x ≤ Setoid.ker (Sum.isLeft : EndPoint D D' → Bool) := by
  refine (curvePoints_le_iff (isSeamPairing_bigonMate M B _)).2
    ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, ⟨fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩, β⟩
  · exact absurd hc (hB c)
  obtain ⟨n, hn⟩ : ∃ n, bigonMate M B (upperState M B x) (inr (⟨c, hc⟩, t)) = inr n := by
    unfold bigonMate
    simp only [Sum.elim_inr]
    split_ifs with h₁ h₂ h₃
    · exact absurd h₂ (hB _)
    all_goals exact ⟨_, rfl⟩
  exact (congrArg (fun o => Sum.isLeft (sidePoint (o, β))) hn).symm

end BigonPoints

open BigonPoints

include hx in
/-- The weight of a surface of the move counts the classes of its true points. -/
theorem hasWeight_bigonSurface (hB : ∀ c, ¬IsDisorientedAt D B c) {γ : EndPoint D D' → Bool}
    (hγ : regions M B x ≤ Setoid.ker γ)
    (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) fun p => γ (inl p))
    (hk' : IsColoured D' (Finset.univ.filter fun c => D'.isPositive c = false) fun q => γ (inr q))
    (hne : ∀ c, c = M.crossingA ∨ c = M.crossingB →
      γ (inr (inl (c, 0))) ≠ γ (inr (inl (c, 2)))) :
    (stateSurface (isSeamPairing_bigonMate M B (upperState M B x)) (bigonJoin M)).HasWeight
      (stateColour (fun p => γ (inl p)) B) (stateColour (fun q => γ (inr q)) (upperState M B x)) 1
      (8 * (classCount (regions M B x) (Finset.univ.filter fun z => γ z = true) : ℤ) -
        4 * classCount (curves M B x) (Finset.univ.filter fun z => γ z = true) -
        ((Finset.univ.filter fun z => γ z = true).filter
          (IsCutPoint B (upperState M B x))).card) := by
  have h := isSeamPairing_bigonMate M B (upperState M B x)
  rw [← stateSurface_seamJoin h]
  obtain ⟨w, hw⟩ := exists_classWeight_eq (regions M B x) (regionDegree (mate := bigonMate M B _) _)
  have key := (isPointSurface_stateSurface_endPoint (join := seamJoin _ (bigonJoin M)) h
    regionPoints_seam hw).hasWeight hk hk'
    (fun c hc => absurd hc (hB c)) (fun c hc => ?_) γ hγ
    (fun e P he => ?_) fun e Q he => ?_
  · rw [← Finset.sum_filter, sum_weight_eq h hw fun u v huv hu =>
      Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hγ huv).symm.trans (Finset.mem_filter.1 hu).2⟩] at key
    exact key
  · rcases eq_old_or_new M c with ⟨d, rfl⟩ | hn
    · exact absurd ((isDisorientedAt_bigonState_old M hx d).1 hc) (hB d)
    · exact hne c hn
  · rcases e with e | e <;> simp [lowerEnd] at he
    subst he
    rfl
  · rcases e with e | e <;> simp [upperEnd] at he
    subst he
    rfl

/-- Only the sides of the bigon. -/
def turnColour (B : Finset (Fin D.numCrossings)) (z : EndPoint D D') : Bool :=
  (regionKey M B z).isRight

/-- The strand through the second entrance and the side beside it. -/
def passColour (B : Finset (Fin D.numCrossings)) (z : EndPoint D D') : Bool :=
  decide (regionKey M B z = inl (strandBelow M B (inl (aSlot M 2))) ∨
    regionKey M B z = inr false)

theorem ker_regionKey_le_turnColour :
    Setoid.ker (regionKey M B) ≤ Setoid.ker (turnColour M B) :=
  fun _ _ h => congrArg Sum.isRight h

theorem ker_regionKey_le_passColour :
    Setoid.ker (regionKey M B) ≤ Setoid.ker (passColour M B) := fun z z' h => by
  show passColour M B z = passColour M B z'
  simp only [passColour, show regionKey M B z = regionKey M B z' from h]

/-- The points on a side are its two ends. -/
theorem eq_side_of_regionKey {z : EndPoint D D'} {b : Bool} (h : regionKey M B z = inr b) :
    z = up (aSlot M (if b then 0 else 3)) ∨ z = up (across M (aSlot M (if b then 0 else 3))) := by
  rcases z with p | q
  · exact absurd h inl_ne_inr
  rw [regionKey] at h
  split_ifs at h with hin
  obtain ⟨v, rfl, hv⟩ := hin
  obtain ⟨i, rfl | rfl⟩ := exists_aSlot M (x := v) (by
    rcases hv with rfl | rfl | rfl | rfl <;> simp)
  · rcases (isInner_aSlot_iff M i).1 hv with rfl | rfl
    · obtain rfl : true = b := inr_injective ((regionKey_side M B (.inl rfl)).symm.trans
        ((if_pos ⟨_, rfl, hv⟩).trans h))
      exact .inl rfl
    · obtain rfl : false = b := inr_injective ((regionKey_side M B (.inr rfl)).symm.trans
        ((if_pos ⟨_, rfl, hv⟩).trans h))
      exact .inl rfl
  · have hi := (isInner_across_iff M i).1 hv
    have e := baseCurves_le_regionKey M B (pieces_le_baseCurves M B
      (pieces_side M hi))
    rcases hi with rfl | rfl
    · obtain rfl : true = b := inr_injective ((regionKey_side M B (.inl rfl)).symm.trans
        (e.trans ((if_pos ⟨_, rfl, hv⟩).trans h)))
      exact .inr rfl
    · obtain rfl : false = b := inr_injective ((regionKey_side M B (.inr rfl)).symm.trans
        (e.trans ((if_pos ⟨_, rfl, hv⟩).trans h)))
      exact .inr rfl

theorem regionKey_across_side {i : Fin 4} (hi : i = 0 ∨ i = 3) :
    regionKey M B (up (across M (aSlot M i))) = regionKey M B (up (aSlot M i)) :=
  (baseCurves_le_regionKey M B (pieces_le_baseCurves M B
    (pieces_side M hi))).symm

theorem regionKey_across_entrance {i : Fin 4} (hi : i = 1 ∨ i = 2) :
    regionKey M B (up (across M (aSlot M i))) = regionKey M B (up (aSlot M i)) :=
  (baseCurves_le_regionKey M B (baseCurves_across M B (isEntrance_aSlot M hi).1)).symm

theorem turnColour_aSlot (i : Fin 4) :
    turnColour M B (up (aSlot M i)) = decide (i = 0 ∨ i = 3) ∧
      turnColour M B (up (across M (aSlot M i))) = decide (i = 0 ∨ i = 3) := by
  by_cases hi : i = 0 ∨ i = 3
  · simp [turnColour, regionKey_across_side M hi, regionKey_side M B hi, hi]
  · have hi' : i = 1 ∨ i = 2 := by revert hi; revert i; decide
    simp [turnColour, regionKey_across_entrance M hi',
      regionKey_entrance M B (isEntrance_aSlot M hi').1, hi]

theorem turnColour_arc (hA : D'.isPositive M.crossingA = false)
    (u : Fin D'.numCrossings × Fin 4) (hu : u.1 = M.crossingA ∨ u.1 = M.crossingB) :
    turnColour M B (up u) = turnColour M B (up (orientedPartner D' u)) := by
  have h3 : ∀ i : Fin 4, decide (i = 0 ∨ i = 3) = decide (3 - i = 0 ∨ 3 - i = 3) := by decide
  obtain ⟨i, rfl | rfl⟩ := exists_aSlot M hu
  · rw [(orientedPartner_aSlot M hA i).1, (turnColour_aSlot M i).1, (turnColour_aSlot M _).1, h3]
  · rw [(orientedPartner_aSlot M hA i).2, (turnColour_aSlot M i).2, (turnColour_aSlot M _).2, h3]

theorem passColour_aSlot (hK : strandBelow M B (inl (aSlot M 1)) ≠
      strandBelow M B (inl (aSlot M 2))) (i : Fin 4) :
    passColour M B (up (aSlot M i)) = decide (i = 2 ∨ i = 3) ∧
      passColour M B (up (across M (aSlot M i))) = decide (i = 2 ∨ i = 3) := by
  by_cases hi : i = 0 ∨ i = 3
  · rcases hi with rfl | rfl <;>
      simp [passColour, regionKey_across_side M, regionKey_side M B]
  · have hi' : i = 1 ∨ i = 2 := by revert hi; revert i; decide
    rcases hi' with rfl | rfl <;>
      simp [passColour, regionKey_across_entrance M, isEntrance_aSlot M,
        regionKey_entrance M B, hK]

theorem passColour_arc (hA : D'.isPositive M.crossingA = true)
    (hK : strandBelow M B (inl (aSlot M 1)) ≠ strandBelow M B (inl (aSlot M 2)))
    (u : Fin D'.numCrossings × Fin 4) (hu : u.1 = M.crossingA ∨ u.1 = M.crossingB) :
    passColour M B (up u) = passColour M B (up (orientedPartner D' u)) := by
  have h1 : ∀ i : Fin 4, decide (i = 2 ∨ i = 3) = decide (1 - i = 2 ∨ 1 - i = 3) := by decide
  rw [orientedPartner_eq_runStep M hA hu]
  obtain ⟨i, rfl | rfl⟩ := exists_aSlot M hu
  · rw [(runStep_aSlot M i).1, (passColour_aSlot M hK i).1, (passColour_aSlot M hK _).1, h1]
  · rw [(runStep_aSlot M i).2, (passColour_aSlot M hK i).2, (passColour_aSlot M hK _).2, h1]

section turn

variable (hA : D'.isPositive M.crossingA = false) (hB : ∀ c, ¬IsDisorientedAt D B c)
include hA hB hx

/-- **Where the resolution turns back** the sides have true degree four, in a disc or in two half
discs. -/
theorem hasWeight_bigonSurface_turn :
    (stateSurface (isSeamPairing_bigonMate M B (upperState M B x)) (bigonJoin M)).HasWeight
      (stateColour (fun p => turnColour M B (inl p)) B)
      (stateColour (fun q => turnColour M B (inr q)) (upperState M B x)) 1 4 := by
  have hle := regions_le M hx (ker_regionKey_le_turnColour M (B := B))
    fun u hu _ => turnColour_arc M hA u hu
  have key := hasWeight_bigonSurface M hx hB hle
    (isColoured_lower M hB (ker_regionKey_le_turnColour M))
    (isColoured_upper M hB (ker_regionKey_le_turnColour M) (turnColour_arc M hA))
    (fun c hc => ne_at_new M (by simp [(turnColour_aSlot M _).1])
      (by simp [(turnColour_aSlot M _).2]) hc)
  set S := Finset.univ.filter fun z => turnColour M B z = true
  set a₀ : EndPoint D D' := up (aSlot M 0)
  set a₃ : EndPoint D D' := up (aSlot M 3)
  set b₀ : EndPoint D D' := up (across M (aSlot M 0))
  set b₃ : EndPoint D D' := up (across M (aSlot M 3))
  have hS : ∀ z, z ∈ S ↔ z = a₀ ∨ z = b₀ ∨ z = a₃ ∨ z = b₃ := by
    intro z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rcases hz : regionKey M B z with K | b
      · simp [turnColour, hz] at h
      · rcases eq_side_of_regionKey M hz with e | e <;> cases b <;> simp_all [a₀, a₃, b₀, b₃]
    · rintro (rfl | rfl | rfl | rfl) <;>
        simp [a₀, a₃, b₀, b₃, (turnColour_aSlot M _).1, (turnColour_aSlot M _).2]
  have hp := pieces_le_curves M B hx
  have e₀ : curves M B x b₀ a₀ := Setoid.symm' _ (hp (pieces_side M (.inl rfl)))
  have e₃ : curves M B x b₃ a₃ := Setoid.symm' _ (hp (pieces_side M (.inr rfl)))
  cases hpx : D'.isPositive x
  · -- a disc on the small circle
    have hdis : ∀ {c}, c = M.crossingA ∨ c = M.crossingB →
        ¬IsDisorientedAt D' (upperState M B x) c :=
      fun hc h => by simp [isDisorientedAt_bigonState_new M hx hc, hpx] at h
    have h30 : curves M B x a₃ a₀ := by
      have h := curve_upper M B (x := x)
        (cutSetoid_orientedPartner (x := aSlot M 3) (hdis (.inl rfl)))
      rwa [(orientedPartner_aSlot M hA 3).1, show (3 : Fin 4) - 3 = 0 from rfl] at h
    have hc : ∀ z ∈ S, ∃ r ∈ ({a₀} : Finset _), curves M B x z r := by
      intro z hz
      refine ⟨a₀, Finset.mem_singleton_self _, ?_⟩
      rcases (hS z).1 hz with rfl | rfl | rfl | rfl
      exacts [Setoid.refl' _ _, e₀, h30, Setoid.trans' _ e₃ h30]
    have hR : ({a₀} : Finset _) ⊆ S := Finset.singleton_subset_iff.2 ((hS _).2 (.inl rfl))
    rw [classCount_eq_card hR (fun z hz => (hc z hz).imp fun _ h =>
        ⟨h.1, curves_le_regions M h.2⟩) (by simp),
      classCount_eq_card hR hc (by simp), Finset.filter_eq_empty_iff.2 fun z hz => ?_] at key
    · simpa using key
    rcases (hS z).1 hz with rfl | rfl | rfl | rfl
    exacts [hdis (.inl rfl), hdis (across_new M (.inl rfl)), hdis (.inl rfl),
      hdis (across_new M (.inl rfl))]
  · -- two half discs
    have hdis : ∀ {c}, c = M.crossingA ∨ c = M.crossingB →
        IsDisorientedAt D' (upperState M B x) c :=
      fun hc => (isDisorientedAt_bigonState_new M hx hc).2 hpx
    have hk : regions M B x ≤ Setoid.ker (regionKey M B) :=
      regions_le M hx le_rfl fun u hu h => absurd (hdis hu) h
    have hc : ∀ z ∈ S, ∃ r ∈ ({a₀, a₃} : Finset _), curves M B x z r := by
      intro z hz
      rcases (hS z).1 hz with rfl | rfl | rfl | rfl
      exacts [⟨_, by simp, Setoid.refl' _ _⟩, ⟨a₀, by simp, e₀⟩, ⟨_, by simp, Setoid.refl' _ _⟩,
        ⟨a₃, by simp, e₃⟩]
    have hne : a₀ ≠ a₃ := by simp [a₀, a₃, aSlot]
    have hapart : ∀ r ∈ ({a₀, a₃} : Finset _), ∀ r' ∈ ({a₀, a₃} : Finset _),
        regions M B x r r' → r = r' := by
      intro r hr r' hr' h
      have h' : regionKey M B r = regionKey M B r' := hk h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hr'
      rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;>
        simp [a₀, a₃, regionKey_side M B] at h' ⊢
    have hR : ({a₀, a₃} : Finset _) ⊆ S := by
      simp [Finset.insert_subset_iff, hS]
    rw [classCount_eq_card hR (fun z hz => (hc z hz).imp fun _ h =>
        ⟨h.1, curves_le_regions M h.2⟩) hapart,
      classCount_eq_card hR hc fun r hr r' hr' h => hapart r hr r' hr' (curves_le_regions M h),
      Finset.card_pair hne, show (S.filter (IsCutPoint B (upperState M B x))) =
        ({a₀, b₀, a₃, b₃} : Finset _) from ?_] at key
    · have h4 : ({a₀, b₀, a₃, b₃} : Finset (EndPoint D D')).card = 4 := by
        have h3 : ∀ u : Fin 4, u ≠ u + 3 ∧ u ≠ u - 3 := by decide
        simp only [a₀, a₃, b₀, b₃]
        rw [across_aSlot, across_aSlot]
        simp [aSlot, M.crossingA_ne_crossingB, M.crossingA_ne_crossingB.symm, h3]
      simpa [h4] using key
    refine Finset.ext fun z => ?_
    simp only [Finset.mem_filter, hS, Finset.mem_insert, Finset.mem_singleton]
    refine and_iff_left_of_imp ?_
    rintro (rfl | rfl | rfl | rfl)
    exacts [hdis (.inl rfl), hdis (across_new M (.inl rfl)), hdis (.inl rfl),
      hdis (across_new M (.inl rfl))]

end turn

section pass

variable (hA : D'.isPositive M.crossingA = true) (hB : ∀ c, ¬IsDisorientedAt D B c)
  (hK : strandBelow M B (inl (aSlot M 1)) ≠ strandBelow M B (inl (aSlot M 2)))
include hA hB hx hK

/-- **Where the strands pass through** one strand and the side beside it have true degree zero, in
a cylinder or in a half cylinder and a half disc. -/
theorem hasWeight_bigonSurface_pass :
    (stateSurface (isSeamPairing_bigonMate M B (upperState M B x)) (bigonJoin M)).HasWeight
      (stateColour (fun p => passColour M B (inl p)) B)
      (stateColour (fun q => passColour M B (inr q)) (upperState M B x)) 1 0 := by
  have hle := regions_le M hx (ker_regionKey_le_passColour M (B := B))
    fun u hu _ => passColour_arc M hA hK u hu
  have key := hasWeight_bigonSurface M hx hB hle
    (isColoured_lower M hB (ker_regionKey_le_passColour M))
    (isColoured_upper M hB (ker_regionKey_le_passColour M) (passColour_arc M hA hK))
    (fun c hc => ne_at_new M (by simp [(passColour_aSlot M hK _).1])
      (by simp [(passColour_aSlot M hK _).2]) hc)
  set S := Finset.univ.filter fun z => passColour M B z = true
  set K := strandBelow M B (inl (aSlot M 2))
  set p : EndPoint D D' := inl K.out
  set q : EndPoint D D' := up (aSlot M 2)
  set r : EndPoint D D' := up (aSlot M 3)
  set q' : EndPoint D D' := up (across M (aSlot M 2))
  set r' : EndPoint D D' := up (across M (aSlot M 3))
  have hent := isEntrance_aSlot M (.inr rfl : (2 : Fin 4) = 1 ∨ _)
  have kp : regionKey M B p = inl K := congrArg inl K.out_eq
  have kq : regionKey M B q = inl K := regionKey_entrance M B hent.1
  have kr : regionKey M B r = inr false := by simp [r, regionKey_side M B]
  have hpS : ∀ z, z ∈ S ↔ regionKey M B z = inl K ∨ regionKey M B z = inr false := fun z => by
    simp [S, passColour, K]
  have hq'q : curves M B x q q' := by
    cases hpx : D'.isPositive x
    · have hrun : ∀ {u}, u.1 = M.crossingA ∨ u.1 = M.crossingB →
          curves M B x (up u) (up (M.runStep u)) := fun {u} hu =>
        orientedPartner_eq_runStep M hA hu ▸ curve_upper M B (cutSetoid_orientedPartner
          fun h => by simp [isDisorientedAt_bigonState_new M hx hu, hpx] at h)
      have e₁ := hrun (u := aSlot M 2) (.inl rfl)
      have e₂ := hrun (u := across M (aSlot M 3)) (across_new M (.inl rfl))
      rw [(runStep_aSlot M 2).1] at e₁
      rw [(runStep_aSlot M 3).2] at e₂
      exact Setoid.trans' _ e₁ (Setoid.trans' _ (pieces_le_curves M B hx
        (pieces_side M (.inr rfl))) e₂)
    · have hdis : ∀ {c}, c = M.crossingA ∨ c = M.crossingB →
          IsDisorientedAt D' (upperState M B x) c :=
        fun hc => (isDisorientedAt_bigonState_new M hx hc).2 hpx
      obtain ⟨⟨⟨⟨c, hc⟩, t⟩, β⟩, hm⟩ := exists_markSlot (x := aSlot M 2) (hdis (.inl rfl))
      obtain rfl : c = M.crossingA := congrArg Prod.fst hm
      have h' : IsDisorientedAt D' (upperState M B x)
          (Equiv.swap M.crossingA M.crossingB M.crossingA) :=
        hdis (.inr (Equiv.swap_apply_left _ _))
      simp only [q, q']
      rw [← hm, ← markSlot_swap M hc (.inl rfl) h']
      exact .rel _ _ (.inr ⟨_, _, β,
        (bigonMate_inr_new hc (.inl rfl) t).trans (dif_pos h'), rfl, rfl⟩)
  have hbase : baseCurves M B ≤ curves M B x ⊔ pairSetoid (up (aSlot M 1))
      (up (across M (aSlot M 1))) := by
    refine sup_le (sup_le ((pieces_le_curves M B hx).trans le_sup_left) le_sup_right) ?_
    exact pairSetoid_le_iff.2 ((le_sup_left : curves M B x ≤ _) hq'q)
  have hcover : ∀ z ∈ S, curves M B x z p ∨ curves M B x z q ∨ curves M B x z r := by
    intro z hz
    rcases (hpS z).1 hz with h | h
    swap
    · refine .inr (.inr ?_)
      rcases eq_side_of_regionKey M h with rfl | rfl
      · exact Setoid.refl' _ _
      · exact Setoid.symm' _ (pieces_le_curves M B hx
          (pieces_side M (.inr rfl)))
    rcases z with P | Q
    · exact .inl (pieces_le_curves M B hx (pieces_lower M B
        (Quotient.exact ((inl_injective h).trans K.out_eq.symm))))
    refine .inr (.inl ?_)
    have hin : ¬M.IsInnerPoint Q := fun hin => by
      rw [regionKey, if_pos hin] at h
      exact inr_ne_inl h
    rw [regionKey, if_neg hin] at h
    have hb : baseCurves M B (inr Q) q := (baseCurves_eq M B).ge
      (curveKey_up M B hin (mt (isInnerPoint_inl M).1 hent.1.2) (inl_injective h))
    rcases sup_pairSetoid_iff.1 (hbase hb) with hh | ⟨hh, -⟩ | ⟨hh, -⟩
    · exact hh
    all_goals
      have e : passColour M B (inr Q) = _ := hle (curves_le_regions M hh)
      rw [(Finset.mem_filter.1 hz).2] at e
      first
        | exact absurd (e.trans (passColour_aSlot M hK 1).1) (by decide)
        | exact absurd (e.trans (passColour_aSlot M hK 1).2) (by decide)
  have hpR : p ∈ S := (hpS _).2 (.inl kp)
  have hqR : q ∈ S := (hpS _).2 (.inl kq)
  have hrR : r ∈ S := (hpS _).2 (.inr kr)
  have hleft : ∀ {u v}, curves M B x u v → u.isLeft = v.isLeft := fun h =>
    curves_le_isLeft M hB h
  have hpq : regions M B x p q := regionKey_le_regions M hx (kp.trans kq.symm)
  cases hpx : D'.isPositive x
  · -- a cylinder
    have hdis : ∀ {c}, c = M.crossingA ∨ c = M.crossingB →
        ¬IsDisorientedAt D' (upperState M B x) c :=
      fun hc h => by simp [isDisorientedAt_bigonState_new M hx hc, hpx] at h
    have hrq : curves M B x r q := by
      have h := curve_upper M B (x := x)
        (cutSetoid_orientedPartner (x := aSlot M 3) (hdis (.inl rfl)))
      rw [orientedPartner_eq_runStep M hA (.inl rfl), (runStep_aSlot M 3).1] at h
      exact h
    have hc : ∀ z ∈ S, ∃ w ∈ ({p, q} : Finset _), curves M B x z w := by
      intro z hz
      rcases hcover z hz with h | h | h
      exacts [⟨p, by simp, h⟩, ⟨q, by simp, h⟩, ⟨q, by simp, Setoid.trans' _ h hrq⟩]
    have hj : ∀ z ∈ S, ∃ w ∈ ({q} : Finset _), regions M B x z w := by
      intro z hz
      obtain ⟨w, hw, h⟩ := hc z hz
      refine ⟨q, Finset.mem_singleton_self _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      exacts [Setoid.trans' _ (curves_le_regions M h) hpq, curves_le_regions M h]
    rw [classCount_eq_card (Finset.singleton_subset_iff.2 hqR) hj (by simp),
      classCount_eq_card (by simp [Finset.insert_subset_iff, hpR, hqR]) hc (by
        intro u hu v hv huv
        have h' := hleft huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [p, q] at h' ⊢),
      Finset.card_pair (by simp [p, q]), Finset.filter_eq_empty_iff.2 fun z _ => ?_] at key
    · simpa using key
    rcases z with (y | i) | (u | i) <;> simp only [IsCutPoint, Sum.elim_inl, Sum.elim_inr]
    · exact hB _
    · exact id
    · rcases eq_old_or_new M u.1 with ⟨d, hd⟩ | hn
      · exact hd ▸ mt (isDisorientedAt_bigonState_old M hx d).1 (hB d)
      · exact hdis hn
    · exact id
  · -- a half cylinder and a half disc
    have hdis : ∀ {c}, c = M.crossingA ∨ c = M.crossingB →
        IsDisorientedAt D' (upperState M B x) c :=
      fun hc => (isDisorientedAt_bigonState_new M hx hc).2 hpx
    have hk : regions M B x ≤ Setoid.ker (regionKey M B) :=
      regions_le M hx le_rfl fun u hu h => absurd (hdis hu) h
    have hc : ∀ z ∈ S, ∃ w ∈ ({p, q, r} : Finset _), curves M B x z w := by
      intro z hz
      rcases hcover z hz with h | h | h
      exacts [⟨p, by simp, h⟩, ⟨q, by simp, h⟩, ⟨r, by simp, h⟩]
    have hj : ∀ z ∈ S, ∃ w ∈ ({q, r} : Finset _), regions M B x z w := by
      intro z hz
      obtain ⟨w, hw, h⟩ := hc z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [⟨q, by simp, Setoid.trans' _ (curves_le_regions M h) hpq⟩,
        ⟨q, by simp, curves_le_regions M h⟩, ⟨r, by simp, curves_le_regions M h⟩]
    have hqr : ¬regions M B x q r := fun h =>
      inl_ne_inr (kq.symm.trans ((hk h).trans kr))
    have hpr : ¬regions M B x p r := fun h =>
      inl_ne_inr (kp.symm.trans ((hk h).trans kr))
    have hne : q ≠ r ∧ p ≠ q ∧ p ≠ r := by simp [p, q, r, aSlot]
    rw [classCount_eq_card (by simp [Finset.insert_subset_iff, hqR, hrR]) hj (by
        intro u hu v hv huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        exacts [rfl, absurd huv hqr, absurd (Setoid.symm' _ huv) hqr, rfl]),
      classCount_eq_card (by simp [Finset.insert_subset_iff, hpR, hqR, hrR]) hc (by
        intro u hu v hv huv
        have hl := hleft huv
        have h' := curves_le_regions M huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        all_goals first
          | rfl
          | exact absurd h' hqr | exact absurd (Setoid.symm' _ h') hqr
          | exact absurd h' hpr | exact absurd (Setoid.symm' _ h') hpr
          | simp [p, q] at hl),
      Finset.card_pair hne.1, show ({p, q, r} : Finset (EndPoint D D')).card = 3 by
        simp [hne.1, hne.2.1, hne.2.2],
      show S.filter (IsCutPoint B (upperState M B x)) = ({q, q', r, r'} : Finset _) from ?_] at key
    · have h4 : ({q, q', r, r'} : Finset (EndPoint D D')).card = 4 := by
        simp [q, q', r, r', across_aSlot, aSlot, M.crossingA_ne_crossingB,
          M.crossingA_ne_crossingB.symm]
      simpa [h4] using key
    refine Finset.ext fun z => ?_
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzS, hz⟩
      rcases z with (y | i) | (u | i) <;> simp only [IsCutPoint, Sum.elim_inl, Sum.elim_inr] at hz
      · exact absurd hz (hB _)
      · rcases eq_old_or_new M u.1 with ⟨d, hd⟩ | hn
        · exact absurd ((isDisorientedAt_bigonState_old M hx d).1 (hd ▸ hz)) (hB d)
        · have hzS' := (Finset.mem_filter.1 hzS).2
          obtain ⟨i, rfl | rfl⟩ := exists_aSlot M hn
          · rw [show (inr (inl (aSlot M i)) : EndPoint D D') = up (aSlot M i) from rfl,
              (passColour_aSlot M hK i).1] at hzS'
            rcases of_decide_eq_true hzS' with rfl | rfl <;> simp [q, r]
          · rw [show (inr (inl (across M (aSlot M i))) : EndPoint D D') =
              up (across M (aSlot M i)) from rfl, (passColour_aSlot M hK i).2] at hzS'
            rcases of_decide_eq_true hzS' with rfl | rfl <;> simp [q', r']
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨hqR, hdis (.inl rfl)⟩,
        ⟨(hpS _).2 (.inl ((regionKey_across_entrance M (.inr rfl)).trans kq)),
          hdis (across_new M (.inl rfl))⟩,
        ⟨hrR, hdis (.inl rfl)⟩,
        ⟨(hpS _).2 (.inr ((regionKey_across_side M (.inr rfl)).trans kr)),
          hdis (across_new M (.inl rfl))⟩]

end pass

end Canon.ClarkMorrisonWalker

end
