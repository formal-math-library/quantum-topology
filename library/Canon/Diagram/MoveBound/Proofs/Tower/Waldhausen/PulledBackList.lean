/-
The subdivision of a matched piece over a subdivided target.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CutRetriangulate
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FrontierConeCover
import Canon.Lemmas.LowDimensionalTopology.Tower.ModelList

/-!
# The pulled back subdivision

The cone sets of a matched piece over a subdivided target have affinely independent points that
meet in common faces and cover the piece.  Those of four points cover it already, as the piece is
the closure of its interior, and so they list a subdivision of the piece whose frontier is the
subdivision of the boundary of the target pulled back.

## Main results

* `LowDimensionalTopology.Tower.exists_pulledBackList`: the subdivision.
-/

open Set Function NormalSurfaces Manifold3
open Diagram (iteratedExp)
open NormalSurfaces.Conjugacy (faceSet mem_faceSet convex_faceSet)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s : ℕ} {dY dZ d : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)} {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {R : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ}

/-- Two combinations on cone sets with one point have the same weights. -/
theorem IsConeSet.weights_unique_of_point (hp : IsMatchedPiece s dY X g d P f π)
    (hR : IsSubdividedTarget s dY dZ R) {S T : Finset (Fin (d.1 + 1) → ℝ)}
    (h : IsConeSet dZ R d X g P S) (h' : IsConeSet dZ R d X g P T)
    {c c' : (Fin (d.1 + 1) → ℝ) → ℝ} (hc : ∀ a, 0 ≤ c a) (hc' : ∀ a, 0 ≤ c' a)
    (hS : ∀ a ∉ S, c a = 0) (hT : ∀ a ∉ T, c' a = 0)
    (htot : ∑ a ∈ S, c a = ∑ a ∈ T, c' a)
    (he : ∑ a ∈ S, c a • P a = ∑ a ∈ T, c' a • P a) : c = c' := by
  refine h.weights_unique hp hR h' hc hc' hS hT ?_
  by_cases hm : ∑ a ∈ S, c a = 0
  · rw [Finset.sum_eq_zero fun a ha => by
        rw [(Finset.sum_eq_zero_iff_of_nonneg fun b _ => hc b).1 hm a ha, zero_smul],
      Finset.sum_eq_zero fun a ha => by
        rw [(Finset.sum_eq_zero_iff_of_nonneg fun b _ => hc' b).1 (htot ▸ hm) a ha, zero_smul]]
  refine smul_right_injective _ (inv_ne_zero hm) (hp.injOn (h.scaled_mem hc hm) ?_ ?_)
  · have := h'.scaled_mem hc' (htot ▸ hm)
    rwa [← htot] at this
  · simp only [map_smul, map_sum, he]

/-- The points of a cone set are affinely independent. -/
theorem IsConeSet.affineIndependent (hp : IsMatchedPiece s dY X g d P f π)
    (hR : IsSubdividedTarget s dY dZ R) {S : Finset (Fin (d.1 + 1) → ℝ)}
    (h : IsConeSet dZ R d X g P S) :
    AffineIndependent ℝ (fun a : S => P (a : Fin (d.1 + 1) → ℝ)) := by
  classical
  refine affineIndependent_iff.2 fun t w hw0 hwv a ha => ?_
  let W : (Fin (d.1 + 1) → ℝ) → ℝ := fun b =>
    if hb : b ∈ S then if (⟨b, hb⟩ : S) ∈ t then w ⟨b, hb⟩ else 0 else 0
  have hW : ∀ b : S, W b = if b ∈ t then w b else 0 := fun b => by simp [W, b.2]
  have hsum : ∑ b ∈ S, W b = 0 := by
    rw [← Finset.sum_coe_sort S W, Finset.sum_congr rfl fun b _ => hW b, Finset.sum_ite_mem,
      Finset.univ_inter, hw0]
  have hvec : ∑ b ∈ S, W b • P b = 0 := by
    rw [← Finset.sum_coe_sort S fun b => W b • P b,
      Finset.sum_congr rfl fun b _ => by rw [hW b, ite_smul, zero_smul],
      Finset.sum_ite_mem, Finset.univ_inter, hwv]
  have hsplit : ∀ b, W b = max (W b) 0 - max (-W b) 0 := fun b =>
    (max_zero_sub_eq_self (W b)).symm
  have hout : ∀ b ∉ S, W b = 0 := fun b hb => by simp [W, hb]
  have := congrFun (h.weights_unique_of_point hp hR h (c := fun b => max (W b) 0)
    (c' := fun b => max (-W b) 0) (fun b => le_max_right _ _) (fun b => le_max_right _ _)
    (fun b hb => by simp [hout b hb]) (fun b hb => by simp [hout b hb])
    (sub_eq_zero.1 ((Finset.sum_sub_distrib _ _).symm.trans
      ((Finset.sum_congr rfl fun b _ => (hsplit b).symm).trans hsum)))
    (sub_eq_zero.1 ((Finset.sum_sub_distrib _ _).symm.trans
      ((Finset.sum_congr rfl fun b _ => by rw [← sub_smul, ← hsplit b]).trans hvec)))) (a : _)
  have h0 : W a = 0 := by
    rw [hsplit]
    exact sub_eq_zero.2 this
  rwa [hW a, if_pos ha] at h0

/-- The bound on the numbers of the pulled back subdivision. -/
theorem pulledBack_card_le {a b : ℕ} (ha : a ≤ s + 1) (hb : b ≤ 2 ^ (s + 1)) :
    4 * 2 ^ (a + b) ≤ iteratedExp 3 (s + 10) := by
  refine le_trans ?_ (LowDimensionalTopology.iteratedExp_le_iteratedExp (show 2 ≤ 3 by norm_num) le_rfl)
  rw [LowDimensionalTopology.iteratedExp_succ 1, LowDimensionalTopology.iteratedExp_succ 0,
    LowDimensionalTopology.iteratedExp_zero]
  calc 4 * 2 ^ (a + b) = 2 ^ (a + b + 2) := by rw [pow_add]; ring
    _ ≤ 2 ^ 2 ^ (s + 10) := Nat.pow_le_pow_right (by norm_num) ?_
  have h1 : 2 ^ (s + 10) = 512 * 2 ^ (s + 1) := by rw [pow_succ, pow_add]; ring
  have h2 := (Nat.lt_two_pow_self : s + 1 < 2 ^ (s + 1))
  omega

/-- The map of the piece is one to one on a cone set. -/
theorem IsConeSet.injOn_points (hp : IsMatchedPiece s dY X g d P f π)
    {S : Finset (Fin (d.1 + 1) → ℝ)} (h : IsConeSet dZ R d X g P S) :
    InjOn P (S : Set (Fin (d.1 + 1) → ℝ)) := by
  obtain ⟨l, hl, hSl⟩ := h.member
  exact hp.injOn.mono fun a ha => faceSet_member_subset hl (hSl a ha)

open scoped Classical in
/-- The weights of a point of the hull of a cone set. -/
theorem IsConeSet.exists_weights (hp : IsMatchedPiece s dY X g d P f π)
    {S : Finset (Fin (d.1 + 1) → ℝ)} (h : IsConeSet dZ R d X g P S)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ convexHull ℝ ((S.image P : Finset _) : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ c : (Fin (d.1 + 1) → ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ (∀ a ∉ S, c a = 0) ∧
      ∑ a ∈ S, c a = 1 ∧ ∑ a ∈ S, c a • P a = x := by
  obtain ⟨w, hw0, hw1, hw2⟩ := Finset.mem_convexHull'.1 hx
  rw [Finset.sum_image (h.injOn_points hp)] at hw1 hw2
  refine ⟨fun a => if a ∈ S then w (P a) else 0, fun a => ?_, fun a ha => if_neg ha, ?_, ?_⟩
  · by_cases ha : a ∈ S
    · simp [ha, hw0 _ (Finset.mem_image_of_mem P ha)]
    · simp [ha]
  · rw [← hw1]
    exact Finset.sum_congr rfl fun a ha => if_pos ha
  · rw [← hw2]
    exact Finset.sum_congr rfl fun a ha => by simp only [if_pos ha]

open scoped Classical in
/-- Cone sets meet in their common points. -/
theorem IsConeSet.hull_inter_subset (hp : IsMatchedPiece s dY X g d P f π)
    (hR : IsSubdividedTarget s dY dZ R) {S T : Finset (Fin (d.1 + 1) → ℝ)}
    (hS : IsConeSet dZ R d X g P S) (hT : IsConeSet dZ R d X g P T) :
    convexHull ℝ ((S.image P : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ ((T.image P : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        convexHull ℝ (((S.image P : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) ∩
          (T.image P : Finset _)) := by
  intro x ⟨hx, hx'⟩
  obtain ⟨c, hc, hcS, hc1, hcx⟩ := hS.exists_weights hp hx
  obtain ⟨c', hc', hcT, hc1', hcx'⟩ := hT.exists_weights hp hx'
  have heq := hS.weights_unique_of_point hp hR hT hc hc' hcS hcT (hc1.trans hc1'.symm)
    (hcx.trans hcx'.symm)
  rw [← hcx, ← Finset.sum_filter_of_ne (p := fun a => c a ≠ 0)
    (fun a _ ha h0 => ha (by rw [h0, zero_smul]))]
  refine (convex_convexHull ℝ _).sum_mem (fun a _ => hc a)
    (by rw [Finset.sum_filter_ne_zero, hc1]) fun a ha => subset_convexHull ℝ _ ?_
  obtain ⟨haS, hne⟩ := Finset.mem_filter.1 ha
  exact ⟨Finset.mem_image_of_mem P haS, Finset.mem_image_of_mem P
    (by_contra fun h => hne (by rw [heq]; exact hcT a h))⟩

open scoped Classical in
/-- The cone sets are boundedly many. -/
theorem exists_coneFamily (hp : IsMatchedPiece s dY X g d P f π)
    (hR : IsSubdividedTarget s dY dZ R) :
    ∃ C : Finset (Finset (Fin (d.1 + 1) → ℝ)),
      4 * C.card ≤ iteratedExp 3 (s + 10) ∧ ∀ S, S ∈ C ↔ IsConeSet dZ R d X g P S := by
  let pick : Fin (dZ.1 + 1) → Fin (d.1 + 1) → ℝ := fun z => Classical.epsilon fun a =>
    IsPulledVertex dZ R d X g P a ∧ g (P a) = R (Pi.single z 1)
  let Q : Finset (Fin (d.1 + 1) → ℝ) :=
    Finset.univ.image pick ∪ (Finset.univ : Finset (Finset (Fin (d.1 + 1)))).image supportCentre
  have hQ : ∀ {S}, IsConeSet dZ R d X g P S → S ⊆ Q := fun {S} hS a ha => by
    rcases hS.vertex a ha with hv | ⟨-, G, rfl⟩
    · obtain ⟨z, -, hz⟩ := hv.2.2
      have hsp := Classical.epsilon_spec (p := fun b =>
        IsPulledVertex dZ R d X g P b ∧ g (P b) = R (Pi.single z 1)) ⟨a, hv, hz⟩
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨z, Finset.mem_univ z,
        hp.injOn hsp.1.1 hv.1 (hp.bijOn.injOn hsp.1.2.1 hv.2.1 (hsp.2.trans hz.symm))⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ G))
  have hQcard : Q.card ≤ (dZ.1 + 1) + 2 ^ (d.1 + 1) :=
    (Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans (by simp))
      (Finset.card_image_le.trans (by simp)))
  refine ⟨Q.powerset.filter fun S => IsConeSet dZ R d X g P S, ?_, fun S => ?_⟩
  · refine le_trans (Nat.mul_le_mul_left 4 ?_) (pulledBack_card_le
      (Nat.succ_le_succ hR.card_label_le)
      (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hp.card_label_le)))
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) hQcard
  · simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hQ h, h⟩⟩

open scoped Classical in
/-- The sets of four points cover the piece. -/
theorem piece_subset_fourSets (hp : IsMatchedPiece s dY X g d P f π)
    (hR : IsSubdividedTarget s dY dZ R) {C : Finset (Finset (Fin (d.1 + 1) → ℝ))}
    (hC : ∀ S, S ∈ C ↔ IsConeSet dZ R d X g P S) :
    X ⊆ ⋃ t ∈ (C.filter fun S => S.card = 4).image (Finset.image P),
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) := by
  set U := ⋃ t ∈ (C.filter fun S => S.card = 4).image (Finset.image P),
    convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3)))
  have hU : IsClosed U := ((Finset.finite_toSet _).isCompact_biUnion fun t _ =>
    t.finite_toSet.isCompact_convexHull ℝ).isClosed
  refine hp.subset_closure_interior.trans (closure_minimal (fun x hx => ?_) hU)
  by_contra hxU
  refine not_mapsTo_low_simplices (O := interior X \ U) (φ := id)
    (isOpen_interior.sdiff hU) ⟨x, hx, hxU⟩ continuousOn_id (injOn_id _)
    ((C.filter fun S => S.card ≤ 3).image (Finset.image P)) (fun t ht => ?_) fun y hy => ?_
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.card_image_le.trans (Finset.mem_filter.1 hS).2
  obtain ⟨u, hu, rfl⟩ := hp.image_eq.superset (interior_subset hy.1)
  obtain ⟨l, hl, hul⟩ := mem_space_iff_faceSet.1 hu
  obtain ⟨S, c, hS, hc, -, -, hsum⟩ := exists_coneSet hp hR hl hul.1.1 (mem_faceSet.1 hul).2
  have hS4 : S.card ≤ 4 := by
    have := (hS.affineIndependent hp hR).card_le_finrank_succ.trans
      (Nat.succ_le_succ (Submodule.finrank_le _))
    simpa using this
  have hin : P u ∈ convexHull ℝ ((S.image P : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← hsum, map_sum]
    simp only [map_smul]
    refine (convex_convexHull ℝ _).sum_mem (fun a _ => hc a) ?_
      fun a ha => subset_convexHull ℝ _ (Finset.mem_image_of_mem P ha)
    have : ∑ i, (∑ a ∈ S, c a • a) i = ∑ i, u i := by rw [hsum]
    rwa [hS.sum_coord, hul.1.2] at this
  rcases hS4.lt_or_eq with hlt | heq
  · exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨(hC S).2 hS, Nat.lt_succ_iff.1 hlt⟩), hin⟩
  · exact absurd (mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨(hC S).2 hS, heq⟩), hin⟩) hy.2

open scoped Classical in
/-- **The pulled back subdivision.**  A matched piece has a subdivision of bounded size whose
frontier simplices lie over members of the subdivided target, vertices over vertices. -/
theorem exists_pulledBackList (hp : IsMatchedPiece s dY X g d P f π)
    (hR : IsSubdividedTarget s dY dZ R) :
    ∃ (d' : ℕ × List (List ℕ)) (R₁ : (Fin (d'.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ),
      IsSubdividedTarget (iteratedExp 3 (s + 10)) d d' R₁ ∧
      ∀ u ∈ tetrahedraSpace d', P (R₁ u) ∈ frontier X → ∃ L ∈ dZ.2, ∀ i, u i ≠ 0 →
        ∃ z : Fin (dZ.1 + 1), (z : ℕ) ∈ L ∧ g (P (R₁ (Pi.single i 1))) = R (Pi.single z 1) := by
  classical
  obtain ⟨C, hCcard, hC⟩ := exists_coneFamily hp hR
  let T := (C.filter fun S => S.card = 4).image (Finset.image P)
  have hT : ∀ t ∈ T, ∃ S, IsConeSet dZ R d X g P S ∧ S.card = 4 ∧ S.image P = t := fun t ht => by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hSC, h4⟩ := Finset.mem_filter.1 hS
    exact ⟨S, (hC S).1 hSC, h4, rfl⟩
  have h4 : ∀ t ∈ T, t.card = 4 := fun t ht => by
    obtain ⟨S, hS, h4, rfl⟩ := hT t ht
    rw [Finset.card_image_of_injOn (hS.injOn_points hp), h4]
  have hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin 3)) := fun t ht => by
    obtain ⟨S, hS, -, rfl⟩ := hT t ht
    exact (hS.affineIndependent hp hR).range.mono fun x hx => by
      obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 hx
      exact ⟨⟨a, ha⟩, hax⟩
  have hint : ∀ t ∈ T, ∀ t' ∈ T, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (t' : Set _) ⊆ convexHull ℝ ((t : Set _) ∩ t') := by
    intro t ht t' ht'
    obtain ⟨S, hS, -, rfl⟩ := hT t ht
    obtain ⟨S', hS', -, rfl⟩ := hT t' ht'
    exact hS.hull_inter_subset hp hR hS'
  obtain ⟨d', P', hlist, hd1, hd2, hinj, himg, hmem, hface⟩ :=
    exists_tetrahedronList T h4 hind hint
  have hcover : X = ⋃ t ∈ T, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine (piece_subset_fourSets hp hR hC).antisymm (iUnion₂_subset fun t ht x hx => ?_)
    obtain ⟨S, hS, -, rfl⟩ := hT t ht
    obtain ⟨c, hc, -, hc1, hcx⟩ := hS.exists_weights hp hx
    obtain ⟨l, hl, hSl⟩ := hS.member
    rw [← hp.image_eq, ← hcx]
    exact ⟨∑ a ∈ S, c a • a, faceSet_member_subset hl
      ((convex_faceSet d.1 l).sum_mem (fun a _ => hc a) hc1 hSl), by simp⟩
  -- the vertices of a member are the points of its set
  have hvert : ∀ m ∈ d'.2, ∃ S, IsConeSet dZ R d X g P S ∧
      ∀ i : Fin (d'.1 + 1), (i : ℕ) ∈ m → ∃ a ∈ S, P a = P' (Pi.single i 1) := by
    intro m hm
    obtain ⟨t, ht, -, hon⟩ := hmem m hm
    obtain ⟨S, hS, hS4, rfl⟩ := hT t ht
    refine ⟨S, hS, ?_⟩
    -- each point is the image of one of the labels
    have hone : ∀ a ∈ S, ∃ j : Fin (d'.1 + 1), (j : ℕ) ∈ m ∧ P' (Pi.single j 1) = P a := by
      intro a ha
      obtain ⟨v, hv, hva⟩ := hon (subset_convexHull ℝ _ (Finset.mem_image_of_mem P ha))
      obtain ⟨hvs, hv0⟩ := NormalSurfaces.Conjugacy.mem_faceSet.1 hv
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
        by_contra! h
        simpa [h] using hvs.2
      have hjm : (j : ℕ) ∈ m := not_not.1 fun h => hj (hv0 j h)
      have hvd : v ∈ tetrahedraSpace d' := mem_space_iff_faceSet.2 ⟨m, hm, mem_faceSet.2 ⟨hvs, hv0⟩⟩
      refine ⟨j, hjm, ?_⟩
      have hsingle := hface {P a} (fun t' ht' x hx => ?_) v hvd (Pi.single j 1)
        (faceSet_member_subset hm (single_mem_faceSet hjm))
        (fun i hi => Pi.single_eq_of_ne (M := fun _ => ℝ)
          (fun e : i = j => hj (by rw [← e]; exact hi)) _)
        (by rw [hva]; exact subset_convexHull ℝ _ (by simp))
      · simpa using hsingle
      obtain ⟨S', hS', -, rfl⟩ := hT t' ht'
      obtain ⟨hx₁, hx₂⟩ := hx
      rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx₂
      subst hx₂
      obtain ⟨c, hc, hcS, hc1, hcx⟩ := hS'.exists_weights hp hx₁
      have heq := hS'.weights_unique_of_point hp hR (hS.subset (T := {a}) (by simpa using ha)) hc
        (c' := fun b => if b = a then 1 else 0) (fun b => by split_ifs <;> norm_num)
        hcS (fun b hb => if_neg (by simpa using hb)) (by simpa using hc1) (by simpa using hcx)
      refine subset_convexHull ℝ _ ⟨Finset.mem_image_of_mem P (by_contra fun h => ?_), by simp⟩
      simpa [hcS a h] using congrFun heq a
    choose! j hjm hja using hone
    intro i hi
    have hjinj : InjOn j (S : Set (Fin (d.1 + 1) → ℝ)) := fun a ha b hb e =>
      hS.injOn_points hp ha hb (by rw [← hja a ha, ← hja b hb, e])
    obtain ⟨hlen, hnd, -⟩ := hlist m hm
    have hsub : S.image (fun a => (j a : ℕ)) ⊆ m.toFinset := fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact List.mem_toFinset.2 (hjm a ha)
    have hfull := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injOn (fun a ha b hb e => hjinj ha hb (Fin.ext e)), hS4,
        List.toFinset_card_of_nodup hnd, hlen])
    obtain ⟨a, ha, hai⟩ := Finset.mem_image.1 (hfull.symm.subset (List.mem_toFinset.2 hi))
    exact ⟨a, ha, by rw [← hja a ha, Fin.ext hai]⟩
  -- the linear map of weights
  let q : Fin (d'.1 + 1) → Fin (d.1 + 1) → ℝ := fun i =>
    invFunOn P (tetrahedraSpace d) (P' (Pi.single i 1))
  let R₁ : (Fin (d'.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ :=
    ∑ i, (LinearMap.proj i : (Fin (d'.1 + 1) → ℝ) →ₗ[ℝ] ℝ).smulRight (q i)
  have hR₁ : ∀ i, R₁ (Pi.single i 1) = q i := fun i => by simp [R₁, Pi.single_apply]
  have hq : ∀ m ∈ d'.2, ∃ S, IsConeSet dZ R d X g P S ∧
      ∀ i : Fin (d'.1 + 1), (i : ℕ) ∈ m → q i ∈ S ∧ P (q i) = P' (Pi.single i 1) := by
    intro m hm
    obtain ⟨S, hS, hSm⟩ := hvert m hm
    obtain ⟨l, hl, hSl⟩ := hS.member
    refine ⟨S, hS, fun i hi => ?_⟩
    obtain ⟨a, ha, hai⟩ := hSm i hi
    have : q i = a := by
      simp only [q, ← hai]
      exact hp.injOn.leftInvOn_invFunOn (faceSet_member_subset hl (hSl a ha))
    exact ⟨this ▸ ha, by rw [this, hai]⟩
  have hval : ∀ u ∈ tetrahedraSpace d', R₁ u ∈ tetrahedraSpace d ∧ P (R₁ u) = P' u := by
    intro u hu
    obtain ⟨m, hm, hum⟩ := mem_space_iff_faceSet.1 hu
    obtain ⟨S, hS, hSm⟩ := hq m hm
    obtain ⟨l, hl, hSl⟩ := hS.member
    refine ⟨faceSet_member_subset hl ?_, ?_⟩
    · rw [linearMap_eq_sum R₁ u, ← Finset.sum_filter_of_ne (p := fun i => u i ≠ 0)
        (fun i _ h h0 => h (by rw [h0, zero_smul]))]
      refine (convex_faceSet d.1 l).sum_mem (fun i _ => hum.1.1 i)
        (by rw [Finset.sum_filter_ne_zero]; exact hum.1.2) fun i hi => ?_
      rw [hR₁]
      exact hSl _ (hSm i (mem_of_mem_faceSet hum (Finset.mem_filter.1 hi).2)).1
    · rw [linearMap_eq_sum R₁ u, map_sum, linearMap_eq_sum P' u]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : u i = 0
      · simp [hi]
      · rw [map_smul, hR₁, (hSm i (mem_of_mem_faceSet hum hi)).2]
  have hTcard : 4 * T.card ≤ iteratedExp 3 (s + 10) :=
    (Nat.mul_le_mul_left 4 (Finset.card_image_le.trans (Finset.card_filter_le _ _))).trans hCcard
  refine ⟨d', R₁, ⟨hlist, ?_, hd1.trans hTcard, fun u hu v hv e => ?_, subset_antisymm ?_ ?_⟩, ?_⟩
  · exact ((length_tetraList_le d').trans hd2.le).trans (le_trans (by omega) hTcard)
  · exact hinj hu hv (by rw [← (hval u hu).2, ← (hval v hv).2, e])
  · rintro _ ⟨u, hu, rfl⟩
    exact (hval u hu).1
  · intro w hw
    have : P w ∈ P' '' tetrahedraSpace d' := by
      rw [himg, ← hcover, ← hp.image_eq]
      exact mem_image_of_mem P hw
    obtain ⟨u, hu, hue⟩ := this
    exact ⟨u, hu, hp.injOn (hval u hu).1 hw ((hval u hu).2.trans hue)⟩
  -- frontier simplices have pulled vertices only
  intro u hu hfr
  obtain ⟨m, hm, hum⟩ := mem_space_iff_faceSet.1 hu
  obtain ⟨S, hS, hSm⟩ := hq m hm
  obtain ⟨l, hl, hSl⟩ := hS.member
  have hpulled : ∀ i, u i ≠ 0 → q i ∈ S ∧ IsPulledVertex dZ R d X g P (q i) := by
    intro i hi
    have hiS := (hSm i (mem_of_mem_faceSet hum hi)).1
    refine ⟨hiS, (hS.vertex _ hiS).resolve_right fun hcore => hcore.1 (hp.frontier_faces _
      (hval u hu).1 _ (faceSet_member_subset hl (hSl _ hiS)) (fun k hk => ?_) hfr)⟩
    rw [linearMap_eq_sum R₁ u, Finset.sum_apply] at hk
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ?_).1 hk i (Finset.mem_univ i)
    · simpa [hR₁, hi] using h0
    · simp only [Pi.smul_apply, smul_eq_mul, hR₁]
      by_cases hj : u j = 0
      · simp [hj]
      · exact mul_nonneg (hum.1.1 j) ((hSl _ (hSm j (mem_of_mem_faceSet hum hj)).1).1.1 k)
  obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    simpa [h] using hum.1.2
  obtain ⟨L, hL, hLS⟩ := hS.over_member _ (hpulled i₀ hi₀).1 (hpulled i₀ hi₀).2
  refine ⟨L, hL, fun i hi => ?_⟩
  rw [hR₁]
  exact hLS _ (hpulled i hi).1 (hpulled i hi).2

end LowDimensionalTopology.Tower
