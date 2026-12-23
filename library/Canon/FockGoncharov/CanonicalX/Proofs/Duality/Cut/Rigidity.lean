import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Nonneg
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXStates.States
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Monogon
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical

/-!
# Rigidity in a chart of bands

In a chart of bands the edges that are neither loops nor edges of bands form trees, and a hole
meets one tree only. So an exponent difference with the sum zero around every hole that vanishes
on the bands and on all but one edge of each tree is zero.

## Main definitions

* `SameTree`: two edges off the loops and the bands joined by such edges.

## Main results

* `holeSum_stateShift`: the states do not change the sums around the holes.
* `eq_zero_of_isLoop`: the entry at a loop is the sum around the hole inside it.
* `sameTree_of_hole_eq`: a hole meets one tree only.
* `eq_zero_of_bands`: the rigidity.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*}

/-- The edge is neither a loop nor in `B`. -/
def IsTreeEdge (Γ : TrivalentRibbonGraph E) (B : Set E) (e : E) : Prop :=
  ¬ Γ.IsLoop e ∧ e ∉ B

/-- The edges are joined by turns between edges that are neither loops nor in `B`. -/
def SameTree (Γ : TrivalentRibbonGraph E) (B : Set E) : E → E → Prop :=
  Relation.ReflTransGen fun e e' => IsTreeEdge Γ B e' ∧
    ∃ d : E × Bool, d.1 = e ∧ ((Γ.left d).1 = e' ∨ (Γ.right d).1 = e')

variable [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- The states do not change the sums around the holes. -/
theorem holeSum_stateShift (Γ : TrivalentRibbonGraph E) (n : E → ℕ) (p : Γ.Hole) :
    (XTropicalPoint.ofCoord (IXStates.stateShift Γ n) : XTropicalPoint Γ).holeSum p = 0 := by
  classical
  set t : Γ.Hole → ℤ := fun q => if q = p then 1 else 0
  have h : pairing (fun e => t (Γ.hole (e, false)) + t (Γ.hole (e, true)))
      (IXStates.stateShift Γ n) = 0 := by
    rw [IXStates.pairing_stateShift, shear_holeLoops]
    simp
  rw [← h]
  show (∑ d : E × Bool, if Γ.hole d = p then IXStates.stateShift Γ n d.1 else 0) = _
  rw [Fintype.sum_prod_type, pairing]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, add_mul]
  simp only [t, ite_mul, one_mul, zero_mul]
  ring

/-- The entry at a loop is the sum around the hole inside it. -/
theorem eq_zero_of_isLoop {x : E → ℤ}
    (hx : ∀ p, (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p = 0) {e : E}
    (h : Γ.IsLoop e) : x e = 0 := by
  obtain ⟨y, hy⟩ : ∃ y : E × Bool, y.1 = e ∧ Γ.left y = y := by
    rcases h with h | h
    · exact ⟨(e, false), rfl, (left_eq_iff Γ _ _).2 (by simpa [otherEnd] using h)⟩
    · exact ⟨(e, true), rfl, (left_eq_iff Γ _ _).2 (by simpa [otherEnd] using h)⟩
  have hiff : ∀ d, Γ.hole d = Γ.hole y ↔ d = y := fun d => by
    refine ⟨fun hd => ?_, fun hd => hd ▸ rfl⟩
    obtain ⟨n, -, hn⟩ := (Quotient.exact hd : Γ.left.SameCycle d y).symm.exists_pow_eq'
    rw [← hn]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hy.2]
  have h := hx (Γ.hole y)
  simp only [XTropicalPoint.holeSum, hiff, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [← hy.1]
  exact h

omit [Fintype E] [DecidableEq E] in
/-- The face beside a band comes back to the leg after three left turns. -/
theorem left_left_left_of_isBand {d : E × Bool} (hb : IsBand Γ (Γ.left d).1 (Γ.right d).1) :
    (Γ.left (Γ.left d)).1 = (Γ.right d).1 ∧ Γ.left (Γ.left (Γ.left d)) = otherEnd d := by
  have hrot : Γ.rot (Γ.right d) = Γ.left d := by
    refine Γ.rot.injective ?_
    rw [rot_left, right_apply, Γ.rot_rot_rot]
  have hother : Γ.rot (otherEnd (Γ.right d)) = otherEnd (Γ.left d) := by
    refine Prod.ext ((hb.rot_fst _).trans rfl) (Bool.eq_not.2 fun h => ?_)
    exact otherEnd_ne (Γ.right d) (Γ.rot.injective ((Prod.ext (hb.rot_fst _) h).trans hrot.symm))
  have h2 : Γ.left (Γ.left d) = otherEnd (Γ.right d) := (left_eq_iff Γ _ _).2 hother
  refine ⟨by rw [h2]; rfl, ?_⟩
  rw [h2]
  exact (left_eq_iff Γ _ _).2 (by rw [otherEnd_otherEnd_eq, right_apply])

variable {B : Set E}
  (hturn : ∀ d : E × Bool, IsTreeEdge Γ B d.1 →
    IsTreeEdge Γ B (Γ.left d).1 ∨ Γ.IsLoop (Γ.left d).1 ∨
      ((Γ.left d).1 ∈ B ∧ (Γ.right d).1 ∈ B ∧ IsBand Γ (Γ.left d).1 (Γ.right d).1))

include hturn

omit [DecidableEq E] in
/-- **A hole meets one tree only.** -/
theorem sameTree_of_hole_eq {d d' : E × Bool} (hd : IsTreeEdge Γ B d.1)
    (hd' : IsTreeEdge Γ B d'.1) (h : Γ.hole d = Γ.hole d') : SameTree Γ B d.1 d'.1 := by
  obtain ⟨n, -, hn⟩ := (Quotient.exact h : Γ.left.SameCycle d d').exists_pow_eq'
  clear h
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
  rcases n with _ | n
  · rw [show d = d' from hn]
    exact Relation.ReflTransGen.refl
  rw [pow_succ, Equiv.Perm.mul_apply] at hn
  have back : ∀ m < n + 1, (Γ.left ^ m) (otherEnd d) = d' → SameTree Γ B d.1 d'.1 := fun m hm e =>
    (show (otherEnd d).1 = d.1 from rfl) ▸ ih m hm (d := otherEnd d) hd e
  rcases hturn d hd with ht | hl | ⟨hl, hr, hb⟩
  · exact Relation.ReflTransGen.head ⟨ht, d, rfl, Or.inl rfl⟩ (ih n (by omega) ht hn)
  · have h2 : Γ.left (Γ.left d) = otherEnd d := by
      rcases (Reversal.isLoop_iff_rot Γ (Γ.left d)).1 hl with e | e
      · exfalso
        have h3 : Γ.left d = d := otherEnd.injective (e.symm.trans (rot_left Γ d))
        exact hd.1 (h3 ▸ hl)
      · refine (left_eq_iff Γ _ _).2 ?_
        have h3 := Γ.rot_rot_rot (otherEnd (Γ.left d))
        rwa [e, rot_left] at h3
    rcases n with _ | n
    · exact absurd hl (by rw [show Γ.left d = d' from hn]; exact hd'.1)
    rw [pow_succ, Equiv.Perm.mul_apply, h2] at hn
    exact back n (by omega) hn
  · obtain ⟨h2, h3⟩ := left_left_left_of_isBand hb
    rcases n with _ | n
    · exact absurd hl (by rw [show Γ.left d = d' from hn]; exact hd'.2)
    rw [pow_succ, Equiv.Perm.mul_apply] at hn
    rcases n with _ | n
    · exact absurd hr (by rw [← h2, show Γ.left (Γ.left d) = d' from hn]; exact hd'.2)
    rw [pow_succ, Equiv.Perm.mul_apply, h3] at hn
    exact back n (by omega) hn

/-- **Rigidity.** An exponent with the sum zero around every hole is zero when it vanishes on `B`
and on the edges of the trees outside a set with at most one edge in each tree. -/
theorem eq_zero_of_bands {x : E → ℤ}
    (hx : ∀ p, (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p = 0)
    (hB : ∀ e ∈ B, x e = 0) (R : Set E) (hoff : ∀ e, IsTreeEdge Γ B e → e ∉ R → x e = 0)
    (hR : ∀ e ∈ R, ∀ e' ∈ R, SameTree Γ B e e' → e = e') : x = 0 := by
  classical
  funext e
  rw [Pi.zero_apply]
  by_contra hne
  have htree : ∀ e, x e ≠ 0 → e ∈ R ∧ IsTreeEdge Γ B e := fun e he => by
    have hl : IsTreeEdge Γ B e :=
      ⟨fun h => he (eq_zero_of_isLoop hx h), fun h => he (hB e h)⟩
    exact ⟨by_contra fun hr => he (hoff e hl hr), hl⟩
  obtain ⟨he, hl⟩ := htree e hne
  have h := hx (Γ.hole (e, false))
  have hsum : ∀ d : E × Bool, (if Γ.hole d = Γ.hole (e, false) then x d.1 else 0) =
      if Γ.hole d = Γ.hole (e, false) ∧ d.1 = e then x e else 0 := by
    intro d
    by_cases hh : Γ.hole d = Γ.hole (e, false)
    · by_cases hd : d.1 = e
      · simp [hh, hd]
      · by_cases hz : x d.1 = 0
        · simp [hh, hd, hz]
        · obtain ⟨hd', hl'⟩ := htree d.1 hz
          exact absurd (hR d.1 hd' e he (sameTree_of_hole_eq hturn hl' hl hh)) hd
    · simp [hh]
  simp only [XTropicalPoint.holeSum, XTropicalPoint.ofCoord, hsum, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at h
  rcases mul_eq_zero.1 h with h0 | h0
  · have hmem : ((e, false) : E × Bool) ∈ Finset.univ.filter
        (fun d : E × Bool => Γ.hole d = Γ.hole (e, false) ∧ d.1 = e) := by simp
    exact Finset.card_ne_zero_of_mem hmem (by exact_mod_cast h0)
  · exact hne h0

end ConjectureProofs.FGDuality.Cut
