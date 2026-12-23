/-
Types of disoriented surfaces and data of open-closed surfaces.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Seams
import Canon.Lemmas.OpenClosedTFT.Data.Euler

/-!
# The datum of a type

The regions of a disoriented surface, cut open along the seams, make up an open-closed surface:
the circles without marks of the ends and the sides of the closed seams are its circles, the sides
of the other seams are its intervals, and its free boundary is made of the intervals of the ends.

## Main results

* `ClarkMorrisonWalker.natCard_boundaryCurveOf`: the boundary curves of a region.
-/

open Set Function Sum Equiv.Perm OpenClosedTFT

noncomputable section

namespace ClarkMorrisonWalker

variable {S T : DisorientedSmoothing}

/-- The intervals of the ends lead from seam side to seam side. -/
theorem intervalStep_iff {Z : Type} {seamOf : EndMark S T → Z} {p q : BoundaryPiece S T Z} :
    IntervalStep seamOf p q ↔ ∃ i : EndInterval S T,
      p = sidePiece seamOf i.start.1 i.start.2 ∧ q = sidePiece seamOf i.finish.1 i.finish.2 :=
  ⟨fun h => h.elim (fun ⟨x, h⟩ => ⟨inl x, h⟩) fun ⟨x, h⟩ => ⟨inr x, h⟩,
    fun ⟨i, h⟩ => i.rec (fun x h => .inl ⟨x, h⟩) (fun x h => .inr ⟨x, h⟩) h⟩

/-- An interval of an end leads from an entry to an exit or from an exit to an entry. -/
theorem EndInterval.isEntry_finish (i : EndInterval S T) :
    i.finish.1.isEntry = !i.start.1.isEntry := by
  rcases i with x | x <;> rfl

variable {Arc Loop Z R : Type}

/-- The pieces of boundary of the regions, if the seams are named by `Arc` and `Loop`. -/
def pieceEquiv (s : Arc ⊕ Loop ≃ Z) :
    (Loop × Bool ⊕ (S.Circle ⊕ T.Circle)) ⊕ Arc × Bool ≃ BoundaryPiece S T Z where
  toFun := Sum.elim (Sum.elim (fun l => inr (inr (s (inr l.1), l.2)))
    (Sum.elim inl fun c => inr (inl c))) fun a => inr (inr (s (inl a.1), a.2))
  invFun := Sum.elim (fun c => inl (inr (inl c))) (Sum.elim (fun c => inl (inr (inr c))) fun z =>
    Sum.elim (fun a => inr (a, z.2)) (fun l => inl (inl (l, z.2))) (s.symm z.1))
  left_inv := by rintro ((⟨l, b⟩ | c | c) | ⟨a, b⟩) <;> simp
  right_inv := by
    rintro (c | c | ⟨z, b⟩)
    · rfl
    · rfl
    · obtain ⟨a | l, rfl⟩ := s.surjective z <;> simp

section BoundaryCurve

variable {seamOf : EndMark S T → Z} {regionOf : BoundaryPiece S T Z → R}
  (d : SurfaceDatum.{0, 0, 0} (Loop × Bool ⊕ (S.Circle ⊕ T.Circle)) (Arc × Bool))
  (s : Arc ⊕ Loop ≃ Z) (r : d.Comp ≃ R) (arcAt : EndMark S T → Arc)
  (hm : ∀ m, seamOf m = s (inl (arcAt m)))
  (hr : ∀ x, regionOf (pieceEquiv s x) = r (Sum.elim d.circ d.intv x))
  (hexit : ∀ a, ∃ m : EndMark S T, m.isEntry = false ∧ arcAt m = a)
  (hsucc : ∀ k k' : EndMark S T × Bool, k.1.isEntry = false → k'.1.isEntry = true →
    (∃ i : EndInterval S T, i.start = k ∧ i.finish = k' ∨ i.finish = k ∧ i.start = k') →
      d.succ (arcAt k.1, k.2) = (arcAt k'.1, k'.2))

include hm hr hexit hsucc

/-- **The boundary curves of a region** are those of the component of the surface cut open, if it
has no windows. -/
theorem natCard_boundaryCurveOf [Finite Arc] [Finite Loop] (p : d.Comp) (hw : d.windows p = 0) :
    Nat.card (BoundaryCurveOf seamOf regionOf (r p)) = d.boundaryCount p := by
  have hside : ∀ m b, sidePiece seamOf m b = pieceEquiv s (inr (arcAt m, b)) := fun m b => by
    rw [sidePiece, hm]
    rfl
  have hstep : ∀ i : EndInterval S T,
      d.succ.SameCycle (arcAt i.start.1, i.start.2) (arcAt i.finish.1, i.finish.2) := fun i => by
    have h := i.isEntry_finish
    cases h' : i.start.1.isEntry
    · rw [← hsucc _ _ h' (by rw [h, h']; rfl) ⟨i, .inl ⟨rfl, rfl⟩⟩]
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    · rw [← hsucc _ _ (by rw [h, h']; rfl) h' ⟨i, .inr ⟨rfl, rfl⟩⟩]
      exact sameCycle_apply_left.2 (SameCycle.refl _ _)
  have hnext : ∀ a : Arc × Bool,
      IntervalStep seamOf (pieceEquiv s (inr a)) (pieceEquiv s (inr (d.succ a))) ∨
        IntervalStep seamOf (pieceEquiv s (inr (d.succ a))) (pieceEquiv s (inr a)) := by
    rintro ⟨a, b⟩
    obtain ⟨m, hm', rfl⟩ := hexit a
    obtain ⟨i, hi | hi⟩ := exists_start_or_finish m b
    · refine .inl (intervalStep_iff.2 ⟨i, ?_, ?_⟩)
      · rw [hside, hi]
      · rw [hside, hsucc (m, b) i.finish hm' (by rw [i.isEntry_finish, hi, hm']; rfl)
          ⟨i, .inl ⟨hi, rfl⟩⟩]
    · have h := i.isEntry_finish
      rw [hi, hm'] at h
      refine .inr (intervalStep_iff.2 ⟨i, ?_, ?_⟩)
      · rw [hside, hsucc (m, b) i.start hm' (by simpa using h.symm) ⟨i, .inr ⟨hi, rfl⟩⟩]
      · rw [hside, hi]
  let f : BoundaryCurveOf seamOf regionOf (r p) →
      (Loop × Bool ⊕ (S.Circle ⊕ T.Circle)) ⊕ Quotient (SameCycle.setoid d.succ) :=
    Quot.lift (fun q => Sum.map id (Quotient.mk _) ((pieceEquiv s).symm q.1)) fun q q' h => by
      obtain ⟨i, h, h'⟩ := intervalStep_iff.1 h
      rw [h, h', hside, hside, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact congrArg inr (Quotient.sound (hstep i))
  have hmem : ∀ x, regionOf (pieceEquiv s x) = r p ↔ Sum.elim d.circ d.intv x = p := fun x => by
    rw [hr, Equiv.apply_eq_iff_eq]
  have hf (x h) : f (Quot.mk _ ⟨pieceEquiv s x, h⟩) = Sum.map id (Quotient.mk _) x :=
    congrArg (Sum.map id (Quotient.mk _)) ((pieceEquiv s).symm_apply_apply x)
  have hinj : Injective f := by
    rintro ⟨q, hq⟩ ⟨q', hq'⟩ h
    obtain ⟨x, rfl⟩ := (pieceEquiv s).surjective q
    obtain ⟨x', rfl⟩ := (pieceEquiv s).surjective q'
    rw [hf, hf] at h
    rcases x with c | a <;> rcases x' with c' | a'
    · obtain rfl : c = c' := inl_injective h
      rfl
    · exact absurd h inl_ne_inr
    · exact absurd h inr_ne_inl
    · obtain ⟨n, rfl⟩ := (Quotient.exact (inr_injective h)).exists_nat_pow_eq
      clear h
      induction n with
      | zero => rfl
      | succ n ih =>
        revert hq'
        rw [pow_succ', mul_apply]
        intro hq'
        have h1 : regionOf (pieceEquiv s (inr ((d.succ ^ n) a))) = r p := by
          rw [hmem] at hq' ⊢
          exact (d.intv_succ _).symm.trans hq'
        refine (ih h1).trans ?_
        rcases hnext ((d.succ ^ n) a) with h | h
        · exact Quot.sound h
        · exact Eq.symm (Quot.sound h)
  have hrange : range f = inl '' (d.circ ⁻¹' {p}) ∪
      inr '' (Quotient.mk (SameCycle.setoid d.succ) '' (d.intv ⁻¹' {p})) := by
    ext y
    constructor
    · rintro ⟨⟨q, hq⟩, rfl⟩
      obtain ⟨x, rfl⟩ := (pieceEquiv s).surjective q
      rw [hf]
      rcases x with c | a
      · exact .inl ⟨c, (hmem _).1 hq, rfl⟩
      · exact .inr ⟨_, ⟨a, (hmem _).1 hq, rfl⟩, rfl⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨-, ⟨a, ha, rfl⟩, rfl⟩)
      · exact ⟨Quot.mk _ ⟨_, (hmem (inl c)).2 hc⟩, hf _ _⟩
      · exact ⟨Quot.mk _ ⟨_, (hmem (inr a)).2 ha⟩, hf _ _⟩
  rw [← Nat.card_range_of_injective hinj, Nat.card_coe_set_eq, hrange, ncard_union_eq,
    ncard_image_of_injective _ inl_injective, ncard_image_of_injective _ inr_injective,
    SurfaceDatum.boundaryCount, hw, add_zero, SurfaceDatum.cycleCount]
  exact disjoint_image_inl_image_inr

end BoundaryCurve

end ClarkMorrisonWalker
