import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Termination

/-!
# Moves that keep track of darts

A square map with some of its darts tracked. A finger or a slide sends a tracked dart to the old
dart in its place; pushing along a chain is a sequence of such fingers.

## Main definitions

* `Canon.Floer.Heegaard.SquareMap.TrackedStep`: one finger or slide with the tracked darts.

## Main results

* `Canon.Floer.Heegaard.SquareMap.IsPivot.reflTransGen_trackedStep_push`.
-/

open Function

noncomputable section

namespace Canon.Floer.Heegaard.SquareMap

/-- One finger or one slide of a beta edge at none of the tracked darts in `K`, up to an
isomorphism which takes the old dart in the place of each tracked one to its new name. -/
def TrackedStep {D : Type} (K : Set D) (P Q : Σ M : SquareMap, D → M.Dart) : Prop :=
  (∃ (t a : P.1.Dart) (h : P.1.CanFinger t a) (I : (P.1.finger t a h).Iso Q.1),
      (∀ y ∈ K, ¬ ∃ q, betaEnd t q = P.2 y) ∧ ∀ y, Q.2 y = I.toEquiv (.inl (P.2 y))) ∨
    ∃ (t e : P.1.Dart) (h : P.1.CanSlide t e) (I : (P.1.slide t e h).Iso Q.1),
      (∀ y ∈ K, ¬ ∃ q, betaEnd t q = P.2 y) ∧ ∀ y, Q.2 y = I.toEquiv (.inl (P.2 y))

/-- Tracked darts at the two ends of an edge were so before the move. -/
theorem TrackedStep.sB_eq {D : Type} {K : Set D} {P Q : Σ M : SquareMap, D → M.Dart}
    (h : TrackedStep K P Q) {y y' : D} (he : Q.1.sB (Q.2 y) = Q.2 y') :
    P.1.sB (P.2 y) = P.2 y' := by
  rcases h with ⟨t, a, h, I, -, hI⟩ | ⟨t, e, h, I, -, hI⟩ <;>
    rw [hI, hI] at he <;> replace he := I.toEquiv.injective ((I.map_sB _).trans he)
  · by_cases hy : ∃ q, betaEnd t q = P.2 y
    · obtain ⟨⟨b, k⟩, hy⟩ := hy
      rw [← hy] at he
      exact absurd ((push_sB_betaEnd h.canPush b k).symm.trans he) Sum.inr_ne_inl
    · exact Sum.inl_injective ((push_sB_inl h.canPush hy).symm.trans he)
  · by_cases hy : ∃ q, betaEnd t q = P.2 y
    · obtain ⟨⟨b, k⟩, hy⟩ := hy
      rw [← hy] at he
      exact absurd ((slide_sB_betaEnd (h := h) b k).symm.trans he) Sum.inr_ne_inl
    · exact Sum.inl_injective ((slide_sB_inl (h := h) hy).symm.trans he)

variable {M : SquareMap} {t : M.Dart} {D : Type} {j N m : ℕ}

/-- One more finger at the tip lengthens the push by one, the old darts staying old. -/
theorem IsPivot.trackedStep_push (ht : M.IsPivot t) (h : M.IsChain (M.dist t) (M.corner t j) N)
    (hm : m + 1 ≤ N) (ha : M.CanPush t (M.chainEdge (M.corner t j) m))
    (hb : M.CanPush t (M.chainEdge (M.corner t j) (m + 1))) (K : Set D) (lab : D → M.Dart) :
    TrackedStep K ⟨M.push t _ ha, fun y => .inl (lab y)⟩ ⟨M.push t _ hb, fun y => .inl (lab y)⟩ := by
  set p := M.corner t j
  set a := M.chainEdge p m
  set b := M.chainEdge p (m + 1)
  set P := M.push t a ha
  have hp : ¬ M.IsPassable (M.dist t) p := not_isPassable_corner ht.isBad j
  have hab : ∀ i e f, alphaEnd b (Fin.castSucc i, e, f) = alphaEnd a (i, e, f) := fun i e f => by
    cases e <;> cases f <;> rfl
  have hlast : b (Fin.last (m + 1)) = M.next (a (Fin.last m)) := iterate_succ_apply' M.next m p
  have hsq : M.IsPassable (M.dist t) (M.fA (a (Fin.last m))) := h.passable m (by omega)
  have hnb : ∀ x, M.SameFace (M.fA (a (Fin.last m))) x → ¬ ∃ q, betaEnd t q = x := by
    rintro x hx ⟨q, rfl⟩
    exact ht.not_isPassable_betaEnd q (hx.isPassable_iff.1 hsq)
  have hnew : ∀ e f, ¬ ∃ q, alphaEnd a q = alphaEnd b (Fin.last (m + 1), e, f) := by
    rintro e f ⟨⟨i, e', f'⟩, hq⟩
    rw [← hab] at hq
    exact (Fin.castSucc_lt_last i).ne (congrArg Prod.fst (hb.alphaEnd_injective hq))
  let u : P.Dart := .inr (Fin.last m, true, true, false)
  let v : P.Dart := .inl (b (Fin.last (m + 1)))
  have huv : P.SameFace u v := by
    have e₁ : P.sB u = .inr (Fin.last m, false, true, false) := push_sB_last ha _ _
    have e₂ : P.sA (P.sB u) = .inl (M.fA (a (Fin.last m))) := by rw [e₁]; rfl
    have e₃ : P.sB (P.sA (P.sB u)) = v := by
      rw [e₂, push_sB_inl ha (hnb _ (.refl _))]
      exact congrArg Sum.inl hlast.symm
    exact e₃ ▸ sameFace_sB_right.2 (sameFace_sA_right.2 (sameFace_sB u))
  have hu : ¬ P.marked u := hsq.1
  have hu' : ¬ P.SameFace u (P.fB u) := fun hs => by
    obtain ⟨e, he⟩ := hs.symm.mem_of_closed
      (T := {z : P.Dart | ∃ e, z = .inr (Fin.last m, e, true, true)})
      (by rintro - ⟨e, rfl⟩; exact ⟨⟨!e, rfl⟩, ⟨!e, push_sB_last ha e true⟩⟩) ⟨true, rfl⟩
    exact Bool.false_ne_true
      (congrArg (fun z : Fin _ × Bool × Bool × Bool => z.2.2.2) (Sum.inr_injective he))
  have hv' : ¬ P.SameFace u (P.fA v) := fun hs => by
    have hclosed := hs.mem_of_closed
      (T := {z : P.Dart | (∃ x, z = .inl x ∧ M.SameFace (M.fA (a (Fin.last m))) x) ∨
        ∃ e, z = .inr (Fin.last m, e, true, false)}) ?_ (Or.inr ⟨true, rfl⟩)
    · rcases hclosed with ⟨x, hx, hs'⟩ | ⟨e, he⟩
      · obtain rfl : x = M.fA (b (Fin.last (m + 1))) := (Sum.inl_injective hx).symm
        rcases (show m + 1 ≤ N from hm).lt_or_eq with hlt | rfl
        · refine h.not_sameFace hp (i := m + 1) (j := m + 2) (by omega) (by omega) ?_
          rw [iterate_succ_apply' M.next (m + 1), iterate_succ_apply' M.next m]
          rw [hlast] at hs'
          exact (sameFace_next _).symm.trans (hs'.trans (sameFace_next _))
        · exact h.stop (hs'.isPassable_iff.1 hsq)
      · exact absurd he Sum.inl_ne_inr
    · rintro z (⟨x, rfl, hx⟩ | ⟨e, rfl⟩)
      · refine ⟨?_, Or.inl ⟨_, push_sB_inl ha (hnb x hx), sameFace_sB_right.2 hx⟩⟩
        by_cases hr : ∃ q, alphaEnd a q = x
        swap
        · exact Or.inl ⟨_, push_sA_inl ha hr, sameFace_sA_right.2 hx⟩
        obtain ⟨⟨i, e, f⟩, rfl⟩ := hr
        have hs'' := hx.trans (sameFace_alphaEnd i e f).symm
        cases f
        · refine absurd ?_ (h.not_sameFace hp (i := (i : ℕ)) (j := m + 1) (by omega) hm)
          rw [iterate_succ_apply' M.next m]
          exact hs''.symm.trans (sameFace_next _)
        · cases i using Fin.lastCases with
          | last => exact Or.inr ⟨e, push_sA_alphaEnd ha _ _ _⟩
          | cast i =>
            refine absurd ?_ (h.not_sameFace hp (i := (i : ℕ) + 1) (j := m + 1) (by omega) hm)
            rw [iterate_succ_apply' M.next i, iterate_succ_apply' M.next m]
            exact (sameFace_next _).symm.trans (hs''.symm.trans (sameFace_next _))
      · refine ⟨Or.inl ⟨_, rfl, ?_⟩, Or.inr ⟨!e, push_sB_last ha e false⟩⟩
        simpa using sameFace_alphaEnd (a := a) (Fin.last m) e true
  have hpar : P.parity v = !P.parity u := by
    simp [P, u, v, push, hb.parity_eq]
  let hf : P.CanFinger u v := ⟨hpar, huv, hu, hu', hv'⟩
  refine Or.inl ⟨u, v, hf, ?_⟩
  have hA : ∀ e f, alphaEnd (fun _ : Fin 1 => v) (0, e, f) =
      (.inl (alphaEnd b (Fin.last (m + 1), e, f)) : P.Dart) := fun e f => by
    have hs : P.sA v = .inl (M.sA (b (Fin.last (m + 1)))) := push_sA_inl ha (hnew false false)
    cases e <;> cases f <;> simp only [alphaEnd, hs] <;> rfl
  have hB : ∀ e k, betaEnd u (e, k) = (.inr (Fin.last m, e, true, k) : P.Dart) := fun e k => by
    have hs : P.sB u = .inr (Fin.last m, false, true, false) := push_sB_last ha _ _
    cases e <;> cases k <;> simp only [betaEnd, hs] <;> rfl
  refine ⟨
    { toEquiv := tipEquiv M.Dart m
      map_sA := ?_
      map_sB := ?_
      map_fA := by rintro ((x | ⟨i, r⟩) | ⟨i, r⟩) <;> rfl
      map_fB := by rintro ((x | ⟨i, r⟩) | ⟨i, r⟩) <;> rfl
      map_marked := ?_ }, ?_, fun _ => rfl⟩
  rotate_left 3
  · rintro y - ⟨⟨e, k⟩, hq⟩
    exact Sum.inr_ne_inl ((hB e k).symm.trans hq)
  · rintro (z | ⟨i, e, f, k⟩)
    · by_cases hz : ∃ q, alphaEnd (fun _ : Fin 1 => v) q = z
      · obtain ⟨⟨i, e, f⟩, rfl⟩ := hz
        rw [Fin.fin_one_eq_zero i]
        refine (congrArg _ (push_sA_alphaEnd hf.canPush 0 e f)).trans ?_
        rw [hA]
        exact (push_sA_alphaEnd hb _ e f).symm
      · refine (congrArg _ (push_sA_inl hf.canPush hz)).trans ?_
        rcases z with x | ⟨i, e, f, _ | _⟩
        · by_cases hx : ∃ q, alphaEnd a q = x
          · obtain ⟨⟨i, e, f⟩, rfl⟩ := hx
            refine (congrArg (tipEquiv M.Dart m) (congrArg Sum.inl
              (push_sA_alphaEnd ha i e f))).trans ?_
            rw [← hab]
            exact (push_sA_alphaEnd hb _ e f).symm
          · have hx' : ¬ ∃ q, alphaEnd b q = x := by
              rintro ⟨⟨i, e, f⟩, rfl⟩
              cases i using Fin.lastCases with
              | last => exact hz ⟨(0, e, f), hA e f⟩
              | cast i => exact hx ⟨(i, e, f), (hab i e f).symm⟩
            exact (congrArg (tipEquiv M.Dart m) (congrArg Sum.inl (push_sA_inl ha hx))).trans
              (push_sA_inl hb hx').symm
        · exact congrArg Sum.inl (hab i e f).symm
        · rfl
    · rw [Fin.fin_one_eq_zero i]
      cases k
      · refine congrArg (tipEquiv M.Dart m) (congrArg Sum.inl (hA e f)) |>.trans ?_
        rfl
      · rfl
  · rintro (z | ⟨i, e, f, k⟩)
    · by_cases hz : ∃ q, betaEnd u q = z
      · obtain ⟨⟨e, k⟩, rfl⟩ := hz
        refine (congrArg _ (push_sB_betaEnd hf.canPush e k)).trans ?_
        rw [hB]
        exact (push_sB_castSucc hb (Fin.last m) e k).symm
      · refine (congrArg _ (push_sB_inl hf.canPush hz)).trans ?_
        rcases z with x | ⟨i, e, _ | _, k⟩
        · by_cases hx : ∃ q, betaEnd t q = x
          · obtain ⟨⟨e, k⟩, rfl⟩ := hx
            exact (congrArg (tipEquiv M.Dart m) (congrArg Sum.inl
              (push_sB_betaEnd ha e k))).trans (push_sB_betaEnd hb e k).symm
          · exact (congrArg (tipEquiv M.Dart m) (congrArg Sum.inl (push_sB_inl ha hx))).trans
              (push_sB_inl hb hx).symm
        · cases i using Fin.cases with
          | zero =>
            exact (congrArg (tipEquiv M.Dart m) (congrArg Sum.inl (push_sB_zero ha e k))).trans
              (push_sB_zero hb e k).symm
          | succ i =>
            exact (congrArg (tipEquiv M.Dart m) (congrArg Sum.inl (push_sB_succ ha i e k))).trans
              ((push_sB_succ hb i.castSucc e k).symm)
        · cases i using Fin.lastCases with
          | last => exact absurd ⟨(e, k), hB e k⟩ hz
          | cast i =>
            exact (congrArg (tipEquiv M.Dart m) (congrArg Sum.inl
              (push_sB_castSucc ha i e k))).trans (push_sB_castSucc hb i.castSucc e k).symm
    · rw [Fin.fin_one_eq_zero i]
      cases f
      · refine (congrArg _ (push_sB_zero hf.canPush e k)).trans ?_
        rw [hB]
        exact (push_sB_succ hb (Fin.last m) e k).symm
      · exact (congrArg _ (push_sB_last hf.canPush e k)).trans
          (push_sB_last hb e k).symm
  · rintro ((x | ⟨i, e, f, k⟩) | ⟨i, e, f, k⟩)
    · rfl
    · cases f <;> cases k
      · rfl
      · exact and_congr_left' Fin.castSucc_eq_zero_iff
      · rfl
      · rfl
    · rw [Fin.fin_one_eq_zero i]
      cases f <;> cases k
      · rfl
      · exact iff_of_false (fun h => (Fin.last_pos' (n := m + 1)).ne h.1.symm) fun h => h.2.elim
      · rfl
      · rfl

/-- Pushing along a chain is a sequence of fingers which keep the old darts. -/
theorem IsPivot.reflTransGen_trackedStep_push (ht : M.IsPivot t)
    (h : M.IsChain (M.dist t) (M.corner t j) N)
    (hne : ¬ M.SameFace t (M.fA (M.next^[N] (M.corner t j))))
    (ha : M.CanPush t (M.chainEdge (M.corner t j) N)) {K : Set D} (lab : D → M.Dart)
    (hK : ∀ y ∈ K, ¬ ∃ q, betaEnd t q = lab y) :
    Relation.ReflTransGen (TrackedStep K) ⟨M, lab⟩ ⟨M.push t _ ha, fun y => .inl (lab y)⟩ := by
  set p := M.corner t j
  have hp : ¬ M.IsPassable (M.dist t) p := not_isPassable_corner ht.isBad j
  have htp : M.SameFace t p := sameFace_corner t j
  have hpm : ¬ M.marked p := fun hm => ht.isBad.1 (htp.marked_iff.2 hm)
  have hcp : ∀ k ≤ N, M.CanPush t (M.chainEdge p k) := fun k hk =>
    h.canPush hp hk (parity_corner t j) hpm ht.isBad.1
  suffices key : ∀ k (hk : k ≤ N), Relation.ReflTransGen (TrackedStep K)
      (⟨M, lab⟩ : Σ L : SquareMap, D → L.Dart) ⟨M.push t _ (hcp k hk), fun y => .inl (lab y)⟩ from
    key N le_rfl
  intro k
  induction k with
  | zero =>
    intro hk
    have hbeta : ¬ M.SameFace t (M.fB t) := fun hs => ht.dist_fB_lt.ne hs.dist_eq
    have halpha : ¬ M.SameFace t (M.fA p) := by
      rcases hk.lt_or_eq with hlt | rfl
      · exact fun hs => ht.not_isPassable (hs.isPassable_iff.2 (h.passable 0 hlt))
      · exact hne
    let hf : M.CanFinger t p := ⟨parity_corner t j, htp, ht.isBad.1, hbeta, halpha⟩
    have he : (fun _ : Fin 1 => p) = M.chainEdge p 0 := funext fun i => by
      rw [Fin.fin_one_eq_zero i]; rfl
    refine .single (Or.inl ⟨t, p, hf, ?_⟩)
    unfold finger
    generalize hcp 0 hk = hc
    revert hc
    generalize hf.canPush = hc'
    revert hc'
    rw [he]
    exact fun _ _ => ⟨⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => .rfl⟩, hK, fun _ => rfl⟩
  | succ k ih =>
    intro hk
    exact (ih (by omega)).tail (ht.trackedStep_push h hk _ _ K lab)

end Canon.Floer.Heegaard.SquareMap

end
