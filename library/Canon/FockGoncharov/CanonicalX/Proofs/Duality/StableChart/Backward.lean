import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Period
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.MirrorCriteria

/-!
# A periodic point of the forced word satisfies both criteria

A point with one leg has one leg also on the mirror image, where the positive words run the
forced word backwards. So a point that never has a negative flipped coordinate along the forced
word and comes back after each period satisfies the second segment criterion.

## Main statements

* `OneLeg.mirror`: one leg on the mirror image.
* `OneLeg.rightLeftNonpos_of_periodic`.
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Function IXFlip

variable {E : Type*}

/-- The shear does not see an exchange of the ends of edges. -/
theorem shear_eq_of_sameUpToEnds {Γ Δ : TrivalentRibbonGraph E} (h : SameUpToEnds Γ Δ)
    (a : E → ℤ) : shear Δ a = shear Γ a := by
  funext e
  rcases h.ends e with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · simp only [shear, h1, h2, h3, h4]
  · simp only [shear, h1, h2, h3, h4]
    ring

variable [DecidableEq E]

/-- A free word in two parts. -/
theorem freeWord_append (v₁ : List E) : ∀ (Γ : TrivalentRibbonGraph E) (x : E → ℤ) (w : List E),
    FreeWord Γ x (v₁ ++ w) ↔
      FreeWord Γ x v₁ ∧ FreeWord (flips Γ v₁) (tropXChart Γ x v₁) w := by
  induction v₁ with
  | nil => exact fun _ _ _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons k v₁ ih =>
    intro Γ x w
    simp only [List.cons_append, FreeWord, ih, flips_cons, tropXChart, and_assoc]

omit [DecidableEq E] in
/-- The mirror image of a graph with the ends of an edge exchanged. -/
theorem sameUpToEnds_mirror {Γ Δ : TrivalentRibbonGraph E} (h : SameUpToEnds Γ Δ) :
    SameUpToEnds (Reversal.mirror Γ) (Reversal.mirror Δ) := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact ⟨σ, hσ, eq_of_rot_eq (by simp [Reversal.mirror, TrivalentRibbonGraph.conj, mul_assoc])⟩

variable [Fintype E] {Γ : TrivalentRibbonGraph E} {a v : E → ℤ} {u : E × Bool} {M : ℤ}

omit [Fintype E] in
/-- **One leg on the mirror image**: the leg is at the edge after the leg. -/
theorem OneLeg.mirror (h : OneLeg Γ a u M) :
    OneLeg (Reversal.mirror Γ) a (otherEnd (Γ.rot (otherEnd u))) M := by
  obtain ⟨-, -, -, kr, -⟩ := IXFlip.ends_ne Γ u.1 rfl h.not_isLoop
  refine ⟨fun hl => ?_, h.pos, fun e => ?_⟩
  · rw [Reversal.isLoop_mirror] at hl
    have h0 := shear_eq_zero_of_isLoop hl a
    rw [h.shear_eq, show (otherEnd (Γ.rot (otherEnd u))).1 = (Γ.rot (otherEnd u)).1 from rfl,
      if_neg kr, if_pos rfl] at h0
    exact h.pos.ne' (by omega)
  · rw [Reversal.shear_mirror, Pi.neg_apply, h.shear_eq, otherEnd_otherEnd_eq,
      Reversal.rot_mirror, Γ.rot_rot_rot]
    show _ = (if e = (Γ.rot (otherEnd u)).1 then M else 0) - if e = u.1 then M else 0
    ring

/-- The positive words of the mirror image run the forced word backwards, so they keep the
pairing with the negative of a point whose flipped coordinates are not negative. -/
theorem OneLeg.pairing_mirror_le (h : OneLeg Γ a u M)
    (hfree : ∀ n, FreeWord Γ v (legWord (legStart Γ u) n)) :
    ∀ (w : List E) (j : ℕ), w.length ≤ j → ∀ Δ,
      SameUpToEnds (Reversal.mirror (flips Γ (legWord (legStart Γ u) j))) Δ →
      PosWord Δ (tropAChart Γ a (legWord (legStart Γ u) j)) w →
      pairing (tropAChart Δ (tropAChart Γ a (legWord (legStart Γ u) j)) w)
          (tropXChart Δ (-tropXChart Γ v (legWord (legStart Γ u) j)) w) ≤
        pairing (tropAChart Γ a (legWord (legStart Γ u) j))
          (-tropXChart Γ v (legWord (legStart Γ u) j)) := by
  intro w
  induction w with
  | nil => exact fun _ _ _ _ _ => le_rfl
  | cons k w ih =>
    intro j hj Δ hΔ hw
    obtain ⟨-, hk, hw⟩ := hw
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by simp only [List.length_cons] at hj; omega⟩
    obtain ⟨-, hg, hone⟩ := h.legWord_spec i (s := legStart Γ u)
    simp only [show (legStart Γ u).1 = Γ from rfl] at hg hone
    have hf := hfree (i + 1)
    simp only [legWord_add, freeWord_append, flips_append, tropXChart_append,
      tropAChart_append] at hf hΔ hk hw ⊢
    rw [hg] at hf hΔ hk hw ⊢
    generalize hs : legStep^[i] (legStart Γ u) = s at hone hf hΔ hk hw ih ⊢
    set ai := tropAChart Γ a (legWord (legStart Γ u) i) with hai
    set vi := tropXChart Γ v (legWord (legStart Γ u) i) with hvi
    simp only [legWord, flips_cons, flips_nil, tropAChart, tropXChart] at hΔ hk hw ⊢
    obtain ⟨-, hvk, -⟩ := hf
    set k' := s.2.1.1 with hk'
    -- the positive edge of the mirror image is the edge flipped last
    rw [shear_eq_of_sameUpToEnds hΔ, Reversal.shear_mirror, Pi.neg_apply, hone.flip.shear_eq] at hk
    have hkk : k = k' := by
      by_contra hne
      have hback := legBack_legStep (Γ := s.1) (u := s.2.1) hone.not_isLoop
      unfold legBack at hback
      rw [hback, if_neg hne] at hk
      have := h.pos
      split_ifs at hk <;> omega
    subst hkk
    -- one step back
    have hflip : SameUpToEnds (Reversal.mirror s.1) (Δ.flip k') := by
      refine SameUpToEnds.trans ?_ (hΔ.flip k')
      refine SameUpToEnds.trans ?_ (Reversal.sameUpToEnds_mirror_flip _ k').symm
      refine sameUpToEnds_mirror ⟨Equiv.swap (k', false) (k', true), fun d => ?_, ?_⟩
      · rw [Equiv.swap_apply_def]
        split_ifs with h1 h2 <;> simp [*]
      · exact flip_flip s.1 k' hone.not_isLoop
    have hA : tropAFlip Δ k' (tropAFlip s.1 k' ai) = ai := by
      rw [hΔ.tropAFlip_eq k', Reversal.tropAFlip_mirror, tropAFlip_tropAFlip]
    have hX : tropXFlip Δ k' (-tropXFlip s.1 k' vi) = -vi := by
      rw [hΔ.tropXFlip_eq k', Reversal.tropXFlip_mirror, tropXFlip_tropXFlip]
    rw [hA] at hw ⊢
    rw [hX]
    rw [pairing_neg_right,
      pairing_flip_of_mul_nonneg s.1 k' hone.not_isLoop ai vi
        (Or.inl ⟨hvk, hone.shear_self.symm ▸ h.pos.le⟩), ← pairing_neg_right]
    refine ih i (by simp only [List.length_cons] at hj; omega) _ ?_ hw
    rw [hg, hs]
    exact hflip

/-- **A periodic point satisfies the second criterion.** -/
theorem OneLeg.rightLeftNonpos_of_periodic (h : OneLeg Γ a u M) {P : ℕ} (hP : 0 < P)
    (hper : legStep^[P] (legStart Γ u) = legStart Γ u)
    (hfree : ∀ n, FreeWord Γ v (legWord (legStart Γ u) n))
    (hv : ∀ n, tropXChart Γ v (legWord (legStart Γ u) (n * P)) = v)
    (ha : ∀ n, tropAChart Γ a (legWord (legStart Γ u) (n * P)) = a) :
    RightLeftNonpos Γ (shear Γ a) v := by
  rw [Reversal.rightLeftNonpos_iff_mirror, ← Reversal.shear_mirror]
  refine h.mirror.leftRightNonneg fun w hw => ?_
  have hg : flips Γ (legWord (legStart Γ u) (w.length * P)) = Γ := by
    refine (h.legWord_spec (w.length * P) (s := legStart Γ u)).2.1.trans ?_
    rw [show legStep^[w.length * P] (legStart Γ u) = legStart Γ u from
      IsPeriodicPt.const_mul (show IsPeriodicPt legStep P _ from hper) w.length]
    rfl
  have key := h.pairing_mirror_le hfree w (w.length * P) (Nat.le_mul_of_pos_right _ hP)
    (Reversal.mirror Γ) (by rw [hg]; exact SameUpToEnds.refl _) (by rw [ha]; exact hw)
  rwa [ha, hv] at key

end ConjectureProofs.FGDuality.StableChart
