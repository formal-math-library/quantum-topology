import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Nonneg
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Stable.Chain
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Stable.Ends

/-!
# Cutting a chart along its bands

The bands of a chart can be cut at once into loops, whichever way their ends are named. The cut
graph has the vertices of the chart off the bands, and its segment criterion gives that of the
chart.

## Main results

* `Stable.exists_cut_of_isBand`: the cut graph, its vertices and the lift of the criterion.
-/

namespace ConjectureProofs.FGDuality.Stable

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} {Γ : TrivalentRibbonGraph E} {L : List (E × E)}

/-- The bands of the list have no common edge. -/
def IsBands (Γ : TrivalentRibbonGraph E) (L : List (E × E)) : Prop :=
  L.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    ∀ p ∈ L, IsBand Γ p.1 p.2

/-- Two pairs of the list with a common edge are the same. -/
theorem IsBands.eq_of_mem (h : IsBands Γ L) {p q : E × E} (hp : p ∈ L) (hq : q ∈ L)
    (he : p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) : p = q := by
  by_contra hne
  have : Std.Symm fun p q : E × E => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 :=
    ⟨fun a b ⟨x, y, z, w⟩ => ⟨x.symm, z.symm, y.symm, w.symm⟩⟩
  obtain ⟨a, b, c, d⟩ := h.1.forall hp hq hne
  tauto

variable [DecidableEq E]

/-- The legs of a band lie on no band. -/
theorem IsBands.leg_isOffBands (h : IsBands Γ L) {p : E × E} (hp : p ∈ L) (i : Bool) :
    IsOffBands L (Γ.rot (p.1, i)).1 := by
  intro q hq
  have hb := h.2 p hp
  have hbq := h.2 q hq
  constructor <;> intro e
  · obtain ⟨j, hj⟩ := hbq.exists_rot_eq (Γ.rot (p.1, i)).2
    have hl : Γ.rot (q.2, j) = Γ.rot (p.1, i) := hj.trans (Prod.ext e.symm rfl)
    have e1 : q.2 = p.1 := congrArg Prod.fst (Γ.rot.injective hl)
    obtain rfl := h.eq_of_mem hp hq (Or.inr (Or.inl e1.symm))
    exact hb.ne e1.symm
  · obtain ⟨j, hj⟩ := hb.exists_rot_eq i
    have h2 : Γ.rot (Γ.rot (p.1, i)) = (p.2, j) := by rw [← hj, Γ.rot_rot_rot]
    have h3 : (Γ.rot (Γ.rot (p.1, i))).1 = q.1 := by
      rw [show Γ.rot (p.1, i) = (q.2, (Γ.rot (p.1, i)).2) from Prod.ext e rfl, hbq.rot_fst]
    rw [h2] at h3
    obtain rfl := h.eq_of_mem hp hq (Or.inr (Or.inr (Or.inl h3)))
    exact hb.ne h3.symm

/-- Bands can be aligned by exchanging ends on the bands. -/
theorem IsBands.exists_aligned (h : IsBands Γ L) :
    ∃ σ : Equiv.Perm (E × Bool), (∀ d, (σ d).1 = d.1) ∧ (∀ d, IsOffBands L d.1 → σ d = d) ∧
      IsAlignedBands (Γ.conj σ) L := by
  classical
  set C : E → Prop := fun e => ∃ p ∈ L, p.1 = e ∧ Γ.rot (p.2, false) ≠ (p.1, false)
  set f : E × Bool → E × Bool := fun d => if C d.1 then otherEnd d else d with hf
  have hinv : Function.Involutive f := fun d => by
    have hd : (otherEnd d).1 = d.1 := rfl
    by_cases hC : C d.1 <;> simp [hf, hC, hd, otherEnd_otherEnd_eq]
  refine ⟨hinv.toPerm f, fun d => ?_, fun d hd => ?_, h.1, fun p hp => ⟨(h.2 p hp).ne, fun i => ?_⟩⟩
  · show (f d).1 = d.1
    rw [hf]
    dsimp only
    split_ifs <;> rfl
  · exact if_neg fun ⟨p, hp, e, _⟩ => (hd p hp).1 e.symm
  · have hb := h.2 p hp
    have n2 : ¬ C p.2 := fun ⟨q, hq, e, _⟩ => by
      obtain rfl := h.eq_of_mem hp hq (Or.inr (Or.inr (Or.inl e.symm)))
      exact hb.ne e
    have hC : C p.1 ↔ Γ.rot (p.2, false) ≠ (p.1, false) := by
      refine ⟨fun ⟨q, hq, e, h'⟩ => ?_, fun h' => ⟨p, hp, rfl, h'⟩⟩
      obtain rfl := h.eq_of_mem hp hq (Or.inl e.symm)
      exact h'
    have e1 : hinv.toPerm f (p.2, i) = (p.2, i) := if_neg n2
    show (Γ.conj (hinv.toPerm f)).rot (p.2, i) = (p.1, i)
    conv_lhs => rw [← e1, conj_rot]
    show f (Γ.rot (p.2, i)) = (p.1, i)
    have e0 : Γ.rot (p.2, false) = (p.1, (Γ.rot (p.2, false)).2) := Prod.ext (hb.rot_fst _) rfl
    have et : Γ.rot (p.2, true) = (p.1, !(Γ.rot (p.2, false)).2) := by
      refine Prod.ext (hb.rot_fst _) (Bool.eq_not.2 fun e => ?_)
      have e' : Γ.rot (p.2, true) = Γ.rot (p.2, false) :=
        Prod.ext ((hb.rot_fst true).trans (hb.rot_fst false).symm) e
      have := Γ.rot.injective e'
      simp at this
    cases hbool : (Γ.rot (p.2, false)).2 <;> cases i <;> rw [hbool] at e0 et <;>
      simp [hf, e0, et, hC, otherEnd]

variable [Fintype E]

/-- **The cut along the bands.** It has the vertices off the bands, at each leg a loop with an
edge of the band, every edge of a band in such a loop, and its segment criterion gives that of
the graph. -/
theorem exists_cut_of_isBand (h : IsBands Γ L) :
    ∃ T : TrivalentRibbonGraph E,
      (∀ d : E × Bool, IsOffBands L d.1 → IsOffBands L (Γ.rot d).1 → T.rot d = Γ.rot d) ∧
      (∀ p ∈ L, ∀ i, ∃ y : E × Bool, (y.1 = p.1 ∨ y.1 = p.2) ∧ T.rot (Γ.rot (p.1, i)) = y ∧
        T.rot y = otherEnd y ∧ T.rot (otherEnd y) = Γ.rot (p.1, i)) ∧
      (∀ x : E × Bool, ¬ IsOffBands L x.1 → ∃ p ∈ L, ∃ i,
        T.rot (Γ.rot (p.1, i)) = x ∨ T.rot (T.rot (Γ.rot (p.1, i))) = x) ∧
      ∀ m W : E → ℤ, (∀ p ∈ L, 0 ≤ m p.1 + m p.2 ∧ m p.1 ≤ 0 ∧ ∀ j : ℕ,
        (j : ℤ) * (m p.1 + m p.2) ≤ 2 * (m p.1 + m p.2) - m p.1 →
          W p.1 + j * (W p.1 + W p.2) ≤ 0) →
        RightLeftNonpos T (cutSum L m) (cutSum L W) → RightLeftNonpos Γ m W := by
  obtain ⟨σ, hσ, hfix, hal⟩ := h.exists_aligned
  obtain ⟨T, hT, hoff, hon⟩ := exists_isCutAlong hal
  have leg : ∀ p ∈ L, ∀ i, ∃ j, (Γ.conj σ).rot (p.1, j) = Γ.rot (p.1, i) := fun p hp i => by
    refine ⟨(σ (p.1, i)).2, ?_⟩
    rw [show ((p.1, (σ (p.1, i)).2) : E × Bool) = σ (p.1, i) from Prod.ext (hσ (p.1, i)).symm rfl,
      conj_rot, hfix _ (h.leg_isOffBands hp i)]
  have legs : ∀ p ∈ L, ∀ j, ∃ i, (Γ.conj σ).rot (p.1, j) = Γ.rot (p.1, i) := fun p hp j => by
    refine ⟨(σ⁻¹ (p.1, j)).2, ?_⟩
    have e : σ⁻¹ (p.1, j) = (p.1, (σ⁻¹ (p.1, j)).2) :=
      Prod.ext (by have := hσ (σ⁻¹ (p.1, j)); simpa using this.symm) rfl
    conv_lhs => rw [← Equiv.apply_symm_apply σ (p.1, j), conj_rot]
    rw [show (Equiv.symm σ) (p.1, j) = σ⁻¹ (p.1, j) from rfl, e,
      hfix _ (h.leg_isOffBands hp _)]
  refine ⟨T, fun d hd hr => ?_, fun p hp i => ?_, fun x hx => ?_, fun m W hb hRL => ?_⟩
  · have e : (Γ.conj σ).rot d = Γ.rot d := by
      conv_lhs => rw [← hfix d hd, conj_rot]
      exact hfix _ hr
    rw [← e]
    exact hoff d hd (e ▸ hr)
  · obtain ⟨j, hj⟩ := leg p hp i
    obtain ⟨a, b, c⟩ := hon p hp j
    rw [hj] at a c
    exact ⟨(cond j p.2 p.1, true), by cases j <;> simp, a, by simpa [otherEnd] using b,
      by simpa [otherEnd] using c⟩
  · simp only [IsOffBands, not_forall, not_and_or, not_not] at hx
    obtain ⟨p, hp, hx⟩ := hx
    obtain ⟨j, hj⟩ : ∃ j : Bool, x.1 = cond j p.2 p.1 :=
      hx.elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
    obtain ⟨a, b, -⟩ := hon p hp j
    obtain ⟨i, hi⟩ := legs p hp j
    refine ⟨p, hp, i, ?_⟩
    rw [← hi, a, b]
    rcases x with ⟨e, c⟩
    dsimp only at hj
    subst hj
    cases c
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact SameUpToEnds.rightLeftNonpos ⟨σ, hσ, rfl⟩ (hT.rightLeftNonpos hb hRL)

end ConjectureProofs.FGDuality.Stable
