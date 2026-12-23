import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.PassMatrix
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Flips
import Canon.Lemmas.FockGoncharov.HoleRescaling

/-!
# Horocycle lengths and sums around the holes under a flip

The horocycle length of a hole is the same function of the coordinates before and after a flip,
and the sum of the coordinates of an `X`-point around a hole is the same in the two charts.
-/

namespace ConjectureProofs.FGDuality.IXFlip

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E) {K : Type*} [Field K]

/-- The term of the corner after the oriented edge `d` in the horocycle length. -/
def cornerWeight (a : E → K) (d : E × Bool) : K :=
  a (Γ.right d).1 / (a d.1 * a (Γ.left d).1)

/-- The corner after an oriented edge `d` off a flipped edge, together with the next corner when
the face path continues along that edge, has the same term before and after the flip. -/
theorem cornerWeight_flip (h : ¬ Γ.IsLoop k) (a : E → K) (ha : ∀ e, a e ≠ 0)
    (hk : aFlip Γ k a k ≠ 0) (d : E × Bool) (hd : d.1 ≠ k) :
    cornerWeight Γ a d + (if (Γ.left d).1 = k then cornerWeight Γ a (Γ.left d) else 0) =
      cornerWeight (Γ.flip k) (aFlip Γ k a) d +
        if ((Γ.flip k).left d).1 = k then
          cornerWeight (Γ.flip k) (aFlip Γ k a) ((Γ.flip k).left d) else 0 := by
  have hA := fun b : E × Bool => aFlip_fst_of_ne Γ k a b
  have ho : ∀ b : E × Bool, (otherEnd b).1 = b.1 := fun _ => rfl
  by_cases hy : IsAtFlip Γ k (otherEnd d)
  · obtain ⟨u, hu, hc⟩ : ∃ u : E × Bool, u.1 = k ∧
        (otherEnd d = Γ.rot u ∨ otherEnd d = Γ.rot (Γ.rot u)) := by
      rcases hy with e | e | e | e
      exacts [⟨_, rfl, Or.inl e⟩, ⟨_, rfl, Or.inl e⟩, ⟨_, rfl, Or.inr e⟩, ⟨_, rfl, Or.inr e⟩]
    obtain ⟨⟨f1, f2, f3⟩, f4, f5, f6⟩ := flip_vertices Γ k hu h
    obtain ⟨-, kp, kq, kr, kt⟩ := ends_ne Γ k hu h
    have t1 := turns_of_rot Γ (rfl : Γ.rot u = _) (rfl : Γ.rot (Γ.rot u) = _)
    have t2 := turns_of_rot Γ (rfl : Γ.rot (Γ.rot u) = _) (Γ.rot_rot_rot u)
    have t3 := turns_of_rot Γ (Γ.rot_rot_rot (otherEnd u)) (rfl : Γ.rot (otherEnd u) = _)
    rw [otherEnd_otherEnd_eq] at t3
    have s1 := turns_of_rot (Γ.flip k) f5 f6
    have s2 := turns_of_rot (Γ.flip k) f1 f2
    have s3 := turns_of_rot (Γ.flip k) f6 f4
    rw [otherEnd_otherEnd_eq] at s3
    obtain ⟨m1, -, -, m4, -⟩ := turn_products (ha (Γ.rot u).1) (ha (Γ.rot (Γ.rot u)).1)
      (ha (Γ.rot (otherEnd u)).1) (ha (Γ.rot (Γ.rot (otherEnd u))).1) (ha k) hk
      (aFlip_ptolemy Γ k a hu h (ha k))
    rcases hc with hc | hc
    · obtain rfl : d = otherEnd (Γ.rot u) := by rw [← hc, otherEnd_otherEnd_eq]
      have e := congrFun (congrFun m1 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at e
      simpa [cornerWeight, t1, t3, s1, ho, hu, kt, hA _ kp, hA _ kt] using e
    · obtain rfl : d = otherEnd (Γ.rot (Γ.rot u)) := by rw [← hc, otherEnd_otherEnd_eq]
      have e := congrFun (congrFun m4 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at e
      simpa [cornerWeight, t2, s2, s3, ho, hu, kp, hA _ kp, hA _ kq, hA _ kr, hA _ kt] using e
  · obtain ⟨hl, hr, kl, kr⟩ := turns_away Γ k hd hy
    simp [cornerWeight, hl, hr, kl, hA _ hd, hA _ kl, hA _ kr]

variable [Fintype E]

/-- The horocycle length of a hole is the same function of the coordinates before and after a
flip. -/
theorem horocycleLength_flipHole (a : E → K) (ha : ∀ e, a e ≠ 0) (hk : aFlip Γ k a k ≠ 0)
    (P : Γ.Hole) :
    horocycleLength (Γ.flip k) (aFlip Γ k a) (flipHole Γ k P) = horocycleLength Γ a P := by
  by_cases h : Γ.IsLoop k
  · have e : ∀ d, (Γ.flip k).hole d = flipHole Γ k P ↔ Γ.hole d = P := fun d => by
      rw [← flipHole_hole_of_isLoop Γ k h d, (flipHole Γ k).apply_eq_iff_eq]
    simp only [horocycleLength, e]
    rw [FGDuality.flip_of_isLoop Γ k h, show aFlip Γ k a = a from if_pos h]
  · exact (sum_hole_flip Γ k h (cornerWeight Γ a) (cornerWeight (Γ.flip k) (aFlip Γ k a))
      (fun d hd => cornerWeight_flip Γ k h a ha hk d hd) P).symm

/-- The sum of the coordinates of an `X`-point around a hole is the same in the chart of the
flipped graph. -/
theorem holeSum_tropXFlip (x : E → ℤ) (P : Γ.Hole) :
    (XTropicalPoint.ofCoord (tropXFlip Γ k x) : XTropicalPoint (Γ.flip k)).holeSum
        (flipHole Γ k P) =
      (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum P := by
  show (∑ d : E × Bool, if (Γ.flip k).hole d = flipHole Γ k P then tropXFlip Γ k x d.1 else 0) =
    ∑ d : E × Bool, if Γ.hole d = P then x d.1 else 0
  by_cases h : Γ.IsLoop k
  · have e : ∀ d, (Γ.flip k).hole d = flipHole Γ k P ↔ Γ.hole d = P := fun d => by
      rw [← flipHole_hole_of_isLoop Γ k h d, (flipHole Γ k).apply_eq_iff_eq]
    simp only [e, show tropXFlip Γ k x = x from if_pos h]
  -- move the shift at the start of every edge to the start of the edge after it
  have shift : (∑ d : E × Bool, if (Γ.flip k).hole d = flipHole Γ k P then
        endShift Γ k x ((Γ.flip k).left d) else 0) =
      ∑ d : E × Bool, if (Γ.flip k).hole d = flipHole Γ k P then endShift Γ k x d else 0 :=
    Fintype.sum_equiv (Γ.flip k).left _ _ fun d => by rw [hole_left_eq]
  rw [sum_hole_flip Γ k h (fun d => x d.1)
      (fun d => tropXFlip Γ k x d.1 - endShift Γ k x d + endShift Γ k x ((Γ.flip k).left d))
      (fun d hd => ?_) P]
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [← sub_eq_zero.2 shift.symm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  rw [tropXFlip_fst Γ k h d hd]
  have off : ∀ u : E × Bool, u.1 = k → endShift Γ k x u = 0 := fun u hu => by
    refine endShift_away Γ k fun hb => ?_
    obtain ⟨kp, kq, kr, kt⟩ := (ends_ne Γ k (u := (k, false)) rfl h).2
    rcases hb with e | e | e | e <;> subst e
    exacts [kp hu, kr hu, kq hu, kt hu]
  by_cases hy : IsAtFlip Γ k (otherEnd d)
  · obtain ⟨u, hu, hc⟩ : ∃ u : E × Bool, u.1 = k ∧
        (otherEnd d = Γ.rot u ∨ otherEnd d = Γ.rot (Γ.rot u)) := by
      rcases hy with e | e | e | e
      exacts [⟨_, rfl, Or.inl e⟩, ⟨_, rfl, Or.inl e⟩, ⟨_, rfl, Or.inr e⟩, ⟨_, rfl, Or.inr e⟩]
    obtain ⟨-, kp, kq, kr, kt⟩ := ends_ne Γ k hu h
    obtain ⟨⟨f1, f2, -⟩, f4, f5, f6⟩ := flip_vertices Γ k hu h
    obtain ⟨sp, sq⟩ := endShift_at (x := x) Γ k hu h
    obtain ⟨-, st⟩ := endShift_at (x := x) Γ k (u := otherEnd u) hu h
    rcases hc with hc | hc
    · obtain rfl : d = otherEnd (Γ.rot u) := by rw [← hc, otherEnd_otherEnd_eq]
      have t1 := turns_of_rot Γ (rfl : Γ.rot u = _) (rfl : Γ.rot (Γ.rot u) = _)
      have s1 := turns_of_rot (Γ.flip k) f5 f6
      rw [otherEnd_otherEnd_eq, t1.1, s1.1, if_pos hu, hu, if_neg kt, sp, st]
      omega
    · obtain rfl : d = otherEnd (Γ.rot (Γ.rot u)) := by rw [← hc, otherEnd_otherEnd_eq]
      have t2 := turns_of_rot Γ (rfl : Γ.rot (Γ.rot u) = _) (Γ.rot_rot_rot u)
      have s2 := turns_of_rot (Γ.flip k) f1 f2
      have s3 := turns_of_rot (Γ.flip k) f6 f4
      rw [otherEnd_otherEnd_eq] at s3
      rw [otherEnd_otherEnd_eq, t2.1, s2.1, if_neg kp, if_pos hu, s3.1, sp, sq, off u hu,
        tropXFlip_self Γ k h u hu]
      omega
  · obtain ⟨hl, -, kl, -⟩ := turns_away Γ k hd hy
    rw [hl, if_neg kl, if_neg kl, endShift_away Γ k hy,
      endShift_away Γ k (y := Γ.left d) fun hb => ?_]
    · ring
    have e' := rot_left Γ d
    rcases hb with e | e | e | e <;> rw [e] at e'
    · exact hy (Or.inr (Or.inr (Or.inl e'.symm)))
    · exact hy (Or.inr (Or.inr (Or.inr e'.symm)))
    · exact hd (by rw [Γ.rot_rot_rot] at e'; exact (congrArg Prod.fst e').symm)
    · exact hd (by rw [Γ.rot_rot_rot] at e'; exact (congrArg Prod.fst e').symm)

end ConjectureProofs.FGDuality.IXFlip
