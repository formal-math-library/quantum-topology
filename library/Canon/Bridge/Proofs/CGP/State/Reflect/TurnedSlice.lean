import Canon.Bridge.Proofs.CGP.State.Reflect.Picture
import Canon.Bridge.Proofs.CGP.State.Reflect.Turn
import Canon.Bridge.Proofs.CGP.State.Reflect.Turnable
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTurn

/-!
# Pictures in space turned over

A picture in space is turned over by turning it around and reflecting space in the origin. Then
every point has its old vectors at the opposite place, so slices become the slices turned over, in
the opposite order.

## Main definitions

* `Canon.Skein.RibbonPicture.turned`.

## Main results

* `Canon.Skein.IsElementary.turned`, `Canon.Skein.IsSlice.turned`, `Canon.Skein.IsTurnable.turned`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open EmbeddedRibbonGraph (squareTurn)
open SlicedTangle (Slice Generator)
open RibbonTangle (IsEnd HasEnds)

variable {r : ℕ} [r.AtLeastTwo]

/-- The opposite place with the same vector. -/
def oppositePoint (v : TangentBundle (𝓡 3) Space) : TangentBundle (𝓡 3) Space := ⟨-v.proj, v.2⟩

/-- The reflection in the origin takes an opposite vector to the vector at the opposite place. -/
lemma tangentMap_neg_negVector (v : TangentBundle (𝓡 3) Space) :
    tangentMap (𝓡 3) (𝓡 3) (fun z : Space ↦ -z) (negVector (𝓡 3) v) = oppositePoint v := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 3) (fun z : Space ↦ -z) v.proj (-v.2) = v.2
  rw [mfderiv_eq_fderiv]
  show fderiv ℝ (fun z : Space ↦ -z) v.proj (-v.2 : Space) = (v.2 : Space)
  rw [fderiv_fun_neg, fderiv_fun_id]
  exact neg_neg (v.2 : Space)

namespace RibbonPicture

variable (P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))

/-- A picture in space turned over: turned around and reflected in the origin. -/
def turned : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  P.turnAround.map fun z : Space ↦ -z

lemma ribbons_turned : P.turned.ribbons =
    (fun d ↦ (oppositePoint d.framed, oppositePoint d.direction, d.colour)) '' P.ribbons := by
  simp only [turned, turnAround, map, ribbons, image_image]
  exact image_congr fun d _ ↦
    Prod.ext (tangentMap_neg_negVector _) (Prod.ext (tangentMap_neg_negVector _) rfl)

lemma coupons_turned : P.turned.coupons =
    (fun c ↦ (fun p ↦ -c.1 (squareTurn p), turnedLabel c.2)) '' P.coupons := by
  simp only [turned, turnAround, map, coupons, image_image]
  rfl

lemma ribbonSet_turned : P.turned.ribbonSet = (fun z : Space ↦ -z) '' P.ribbonSet := by
  simp only [ribbonSet, ribbons_turned, image_image]
  rfl

lemma points_turned : P.turned.points = (fun z : Space ↦ -z) '' P.points := by
  rw [turned, points_map, points_turnAround]

lemma restrict_turned (U : Set Space) :
    P.turned.restrict U = (P.restrict ((fun z : Space ↦ -z) ⁻¹' U)).turned := by
  rw [turned, restrict_map, restrict_turnAround]
  rfl

end RibbonPicture

variable {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
  {a b : ℝ}

/-- Strands turned over, numbered in any way. -/
lemma IsStrands.turned {n m : ℕ} {e : Fin n → TangleEnd (UnrolledWeightModule r)}
    {lo hi : Fin n → ℝ} {γ : Fin n → ℝ → Space} (h : IsStrands P e lo hi γ) (σ : Fin m ≃ Fin n)
    {e' : Fin m → TangleEnd (UnrolledWeightModule r)} (he : ∀ j, e' j = e (σ j))
    {lo' hi' : Fin m → ℝ} (hlo : ∀ j, lo' j = -hi (σ j)) (hhi : ∀ j, hi' j = -lo (σ j)) :
    IsStrands P.turned e' lo' hi' fun j y ↦ -γ (σ j) (-y) := by
  obtain ⟨hcont, hheight, hset, hd⟩ := h
  have hI : ∀ j y, y ∈ Icc (lo' j) (hi' j) ↔ -y ∈ Icc (lo (σ j)) (hi (σ j)) := fun j y ↦ by
    rw [hlo, hhi, mem_Icc, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨fun j ↦ ((hcont (σ j)).comp continuous_neg.continuousOn fun y hy ↦ (hI j y).1 hy).neg,
    fun j y hy ↦ by simp [hheight (σ j) (-y) ((hI j y).1 hy)], ?_, ?_⟩
  · rw [P.ribbonSet_turned, hset, image_iUnion, ← σ.surjective.iUnion_comp]
    refine iUnion_congr fun j ↦ Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨-y, (hI j _).2 (by rwa [neg_neg]), by simp only [neg_neg]⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, ⟨-y, (hI j y).1 hy, rfl⟩, rfl⟩
  · rw [P.ribbons_turned]
    rintro _ ⟨d, hdm, rfl⟩
    obtain ⟨hfr, hi''⟩ := hd d hdm
    refine ⟨hfr, fun j y hy he' ↦ ?_⟩
    have hy' : -y ∈ Ioo (lo (σ j)) (hi (σ j)) := by
      rw [hlo, hhi] at hy
      constructor <;> linarith [hy.1, hy.2]
    rw [he]
    exact hi'' (σ j) (-y) hy' (neg_injective (he' :))

/-- Vertical strands turned over are vertical strands, read from the right. -/
lemma IsVertical.turned {s : List (TangleEnd (UnrolledWeightModule r))}
    (h : IsVertical P s a b) : IsVertical P.turned s.reverse (-b) (-a) := by
  obtain ⟨hQ, γ, hγ, hlt⟩ := h
  have hn : s.reverse.length = s.length := List.length_reverse
  refine ⟨by rw [P.coupons_turned, hQ, image_empty], _,
    hγ.turned ((finCongr hn).trans Fin.revPerm) (e' := s.reverse.get) (fun j ↦ ?_) (fun _ ↦ rfl)
      (fun _ ↦ rfl), fun i j hij y hy ↦ ?_⟩
  · simp only [List.get_eq_getElem, List.getElem_reverse, Equiv.trans_apply, Fin.revPerm_apply]
    congr 1
    simp [Fin.val_rev]
    omega
  · have hrev : ((finCongr hn).trans Fin.revPerm) j < ((finCongr hn).trans Fin.revPerm) i := by
      simp only [Equiv.trans_apply, Fin.revPerm_apply]
      exact Fin.rev_lt_rev.2 hij
    simpa using hlt _ _ hrev (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩

/-- An elementary tangle turned over. -/
lemma IsElementary.turned
    {g : Generator (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (h : IsElementary P a b g) : IsElementary P.turned (-b) (-a) g.turnedOver := by
  have hm' : ∀ {m}, m ∈ Ioo a b → -m ∈ Ioo (-b) (-a) := fun hm ↦
    ⟨neg_lt_neg hm.2, neg_lt_neg hm.1⟩
  cases g with
  | crossing x y o =>
    obtain ⟨hQ, γ, m, hm, hγ, hlo, hhi, heq, hdepth⟩ := h
    refine ⟨by rw [P.coupons_turned, hQ, image_empty], _, -m, hm' hm,
      hγ.turned (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), fun t ht ↦ ?_,
      fun t ht ↦ ?_, ?_, ?_⟩
    · simpa using hhi (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · simpa using hlo (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · simp [heq]
    · cases o <;> simpa using hdepth
  | cup x =>
    obtain ⟨hQ, γ, m, hm, hγ, heq, hlt⟩ := h
    refine ⟨by rw [P.coupons_turned, hQ, image_empty], _, -m, hm' hm,
      hγ.turned (Equiv.swap 0 1) (Fin.forall_fin_two.2 ⟨by simp, by simp⟩) (fun _ ↦ rfl)
        (fun _ ↦ rfl), by simp [heq], fun t ht ↦ ?_⟩
    simpa using hlt (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  | cap x =>
    obtain ⟨hQ, γ, m, hm, hγ, heq, hlt⟩ := h
    refine ⟨by rw [P.coupons_turned, hQ, image_empty], _, -m, hm' hm,
      hγ.turned (Equiv.swap 0 1) (Fin.forall_fin_two.2 ⟨by simp, by simp⟩) (fun _ ↦ rfl)
        (fun _ ↦ rfl), by simp [heq], fun t ht ↦ ?_⟩
    simpa using hlt (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  | @coupon s t box =>
    obtain ⟨c, w, k, γ, hw, hk, hac, hcb, hQ, hγ, hbot, htop, hs, ht⟩ := h
    set L : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
      ⟨s, t, box⟩
    have hb : (turnedLabel L).bottom.length = t.length := by
      rw [bottom_turnedLabel, List.length_reverse]
    have htl : (turnedLabel L).top.length = s.length := by
      rw [top_turnedLabel, List.length_reverse]
    have hLb : L.bottom.length = s.length := rfl
    have hLt : L.top.length = t.length := rfl
    set c' : Space :=
      -c - w • EuclideanSpace.single 0 1 - k • EuclideanSpace.single 1 1 with hc'
    have hc1 : c' 1 = -(c 1) - k := by simp [hc']
    have hflat : ∀ q : ℝ × ℝ, flatCoupon c' w k (rectTurn q) = -flatCoupon c w k q := fun q ↦ by
      simp only [flatCoupon, rectTurn, hc']
      module
    -- the places are those turned
    set σ : Fin ((turnedLabel L).bottom.length + (turnedLabel L).top.length) ≃
        Fin (s.length + t.length) :=
      finSumFinEquiv.symm.trans ((turnedPlace L).symm.trans finSumFinEquiv) with hσ
    have hl : ∀ i, σ (Fin.castAdd _ i) = Fin.natAdd _ (Fin.cast hb i).rev := fun i ↦ by
      have e : turnedPlace L (.inr (Fin.cast hb i).rev) = .inl i := by
        simp [turnedPlace, finCongr]
      rw [hσ]
      simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, ← e,
        Equiv.symm_apply_apply, finSumFinEquiv_apply_right]
      rfl
    have hr : ∀ j, σ (Fin.natAdd _ j) = Fin.castAdd _ (Fin.cast htl j).rev := fun j ↦ by
      have e : turnedPlace L (.inl (Fin.cast htl j).rev) = .inr j := by
        simp [turnedPlace, finCongr]
      rw [hσ]
      simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, ← e,
        Equiv.symm_apply_apply, finSumFinEquiv_apply_left]
      rfl
    have hpoint : ∀ x, flatCoupon c' w k ((turnedLabel L).portPoint (turnedPlace L x)) =
        -flatCoupon c w k (L.portPoint x) := fun x ↦ by
      rw [← (turnedPlace_spec L x).2.1, ← hflat, rectTurn_rectTurn]
    refine ⟨c', w, k, fun i y ↦ -γ (σ i) (-y), hw, hk, ?_, ?_, ?_, hγ.turned σ ?_ ?_ ?_, ?_, ?_,
      ?_, ?_⟩
    · rw [hc1]; linarith
    · rw [hc1]; linarith
    · rw [P.coupons_turned, hQ, image_singleton]
      refine congrArg (fun c ↦ ({c} : Set _)) (Prod.ext (funext fun p ↦ ?_) rfl)
      show -flatCoupon c w k (rectTurn p) = flatCoupon c' w k p
      rw [← hflat, rectTurn_rectTurn]
    · refine Fin.addCases (fun i ↦ ?_) fun j ↦ ?_
      · rw [hl, Fin.append_left, Fin.append_right, List.get_eq_getElem, List.get_eq_getElem,
          List.getElem_of_eq (bottom_turnedLabel L), List.getElem_reverse]
        congr 1
        simp [Fin.val_rev]
        omega
      · rw [hr, Fin.append_right, Fin.append_left, List.get_eq_getElem, List.get_eq_getElem,
          List.getElem_of_eq (top_turnedLabel L), List.getElem_reverse]
        congr 1
        simp [Fin.val_rev]
        omega
    · refine Fin.addCases (fun i ↦ ?_) fun j ↦ ?_
      · rw [hl, Fin.append_left, Fin.append_right]
      · rw [hr, Fin.append_right, Fin.append_left, hc1]
        ring
    · refine Fin.addCases (fun i ↦ ?_) fun j ↦ ?_
      · rw [hl, Fin.append_left, Fin.append_right, hc1]
        ring
      · rw [hr, Fin.append_right, Fin.append_left]
    · intro i
      show -γ (σ (Fin.castAdd _ i)) (-c' 1) = _
      rw [hl, hc1, show -(-c 1 - k) = c 1 + k by ring, htop, ← hpoint]
      congr 2
      simp [turnedPlace, finCongr]
    · intro j
      show -γ (σ (Fin.natAdd _ j)) (-(c' 1 + k)) = _
      rw [hr, hc1, show -(-c 1 - k + k) = c 1 by ring, hbot, ← hpoint]
      congr 2
      simp [turnedPlace, finCongr]
    · intro i i' hii y hy
      show (-γ (σ (Fin.castAdd _ i)) (-y)) 0 < (-γ (σ (Fin.castAdd _ i')) (-y)) 0
      rw [hc1] at hy
      simpa [hl] using ht (Fin.cast hb i').rev (Fin.cast hb i).rev (Fin.rev_lt_rev.2 hii) (-y)
        ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · intro j j' hjj y hy
      show (-γ (σ (Fin.natAdd _ j)) (-y)) 0 < (-γ (σ (Fin.natAdd _ j')) (-y)) 0
      rw [hc1] at hy
      simpa [hr] using hs (Fin.cast htl j').rev (Fin.cast htl j).rev (Fin.rev_lt_rev.2 hjj) (-y)
        ⟨by linarith [hy.2], by linarith [hy.1]⟩

/-- A slice turned over. -/
lemma IsSlice.turned
    {x : Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (h : IsSlice P x a b) : IsSlice P.turned x.turnedOver (-b) (-a) := by
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hm, hr⟩ := h
  have hI : ∀ {y}, y ∈ Icc (-b) (-a) ↔ -y ∈ Icc a b := fun {y} ↦ by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨fun y ↦ -q (-y), fun y ↦ -p (-y),
    (hq.comp continuous_neg.continuousOn fun y hy ↦ hI.1 hy).neg,
    (hp.comp continuous_neg.continuousOn fun y hy ↦ hI.1 hy).neg,
    fun y hy ↦ neg_lt_neg (hpq _ (hI.1 hy)), fun z hz' hy ↦ ?_, ?_, ?_, ?_⟩
  · rw [P.points_turned] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    have hw1 : w 1 ∈ Icc a b := by simpa using hI.1 hy
    obtain ⟨h1, h2⟩ := hz w hw hw1
    exact ⟨by simpa using h2, by simpa using h1⟩
  all_goals rw [P.restrict_turned]
  · convert hr.turned using 3
    · ext z
      simp [and_comm, le_neg, neg_le, lt_neg]
    · rfl
  · convert hm.turned using 3
    · ext z
      simp [and_comm, le_neg, neg_le, lt_neg, neg_lt]
    · rfl
  · convert hl.turned using 3
    · ext z
      simp [and_comm, le_neg, neg_le, neg_lt]
    · rfl

/-- A picture that can be turned over is one after it is turned. -/
theorem IsTurnable.turned (h : IsTurnable P) : IsTurnable P.turned := by
  obtain ⟨n, e, lo, hi, γ, hγ, hne⟩ := h
  exact ⟨n, e, fun i ↦ -hi i, fun i ↦ -lo i, _,
    hγ.turned (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl),
    fun i j hij ↦ hne j i (neg_injective hij).symm⟩

/-- A straight row turned over is one, read from the right. -/
theorem IsStraightRow.turned {s : List (TangleEnd (UnrolledWeightModule r))}
    {x : Fin s.length → ℝ} (h : IsStraightRow P s x a b) :
    IsStraightRow P.turned s.reverse
      (fun j ↦ -x (Fin.cast List.length_reverse j).rev) (-b) (-a) := by
  have hbox : (fun z : Space ↦ -z) ⁻¹' columnBox (-b) (-a) = columnBox a b := by
    ext z
    simp [columnBox, and_comm, le_neg, neg_le]
  refine ⟨fun i j hij ↦ neg_lt_neg (h.strictMono (Fin.rev_lt_rev.2 hij)),
    fun j ↦ by simpa using h.abs_lt _, ?_, fun j y hy ↦ ?_, fun d hd hm ↦ ?_⟩
  · rw [P.restrict_turned, hbox, RibbonPicture.coupons_turned, h.coupons, image_empty]
  · rw [P.ribbonSet_turned]
    refine ⟨_, h.covered (Fin.cast List.length_reverse j).rev (-y)
      ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
    ext k
    fin_cases k <;> simp
  · rw [P.ribbons_turned] at hd
    obtain ⟨d, hd, rfl⟩ := hd
    obtain ⟨j, h0, h2, hf, he, hv0, hv2⟩ := h.straight d hd (hbox.subset hm)
    have hj : (List.get s.reverse (Fin.cast List.length_reverse.symm j.rev)) = s.get j := by
      simp only [List.get_eq_getElem, List.getElem_reverse]
      congr 1
      simp [Fin.val_rev]
      omega
    refine ⟨Fin.cast List.length_reverse.symm j.rev, ?_, ?_, hf, ?_, hv0, hv2⟩
    · show (-d.framed.proj) 0 = _
      simp [h0]
    · show (-d.framed.proj) 2 = 0
      simp [h2]
    · rw [hj]
      exact he

end Canon.Skein

end
