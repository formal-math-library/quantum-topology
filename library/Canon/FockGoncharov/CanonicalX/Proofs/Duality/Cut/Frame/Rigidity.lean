import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Tie
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Rigidity
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Petal

/-!
# Rigidity on a frame

An exponent difference with the sum zero around every hole and the value zero at every class and
every tie of a frame is zero: it vanishes on the bands and, node by node, below the root of each
tree, and each tree or fixed component keeps the turns off the bands to itself.

## Main results

* `IsFrame.eq_zero_of_terms`: the rigidity.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable
open Reversal (eq_or_eq_otherEnd)

variable {E : Type*} {Γ : TrivalentRibbonGraph E} {L : List (E × E)}

/-- Both other edges at the vertex of an oriented edge are in `S`, or they are a band of the
list. -/
def TurnsIn (Γ : TrivalentRibbonGraph E) (L : List (E × E)) (S : Set E) (x : E × Bool) : Prop :=
  ((Γ.rot x).1 ∈ S ∧ (Γ.rot (Γ.rot x)).1 ∈ S) ∨ ((Γ.rot (Γ.rot x)).1, (Γ.rot x).1) ∈ L

/-- The turns in a branch with band leaves stay at its stems and at the edge above it. -/
theorem Branch.Hangs.turnsIn {t : Branch E} {d : E × Bool} (ht : t.Hangs Γ d) (hb : t.OnBands L)
    {S : Set E} (hd : d.1 ∈ S) (hS : ∀ e ∈ t.stems, e ∈ S) {x : E × Bool}
    (hx : x = otherEnd d ∨ x.1 ∈ t.stems) : TurnsIn Γ L S x := by
  induction t generalizing d with
  | loop l => exact hb.elim
  | band a b h =>
    obtain ⟨e1, e2, -, -, -⟩ := ht
    obtain rfl : x = otherEnd d := hx.resolve_right (by simp [Branch.stems])
    exact Or.inr (by rw [e1, e2]; exact hb)
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨⟨e1, e2, e3⟩, h1, h2⟩ := ht
    obtain ⟨-, b1, b2⟩ := hb
    simp only [Branch.stems, List.mem_cons, List.mem_append, forall_eq_or_imp] at hS hx
    obtain ⟨m1, m2, hS⟩ := hS
    have i1 := ih₁ h1 b1 m1 (fun e he => hS e (Or.inl he))
    have i2 := ih₂ h2 b2 m2 (fun e he => hS e (Or.inr he))
    rcases hx with rfl | hx | hx | hx | hx
    · exact Or.inl ⟨by rwa [e1], by rwa [e1, e2]⟩
    · rcases eq_or_eq_otherEnd hx with rfl | rfl
      · exact Or.inl ⟨by rwa [e2], by rw [e2, e3]; exact hd⟩
      · exact i1 (Or.inl rfl)
    · rcases eq_or_eq_otherEnd hx with rfl | rfl
      · exact Or.inl ⟨by rw [e3]; exact hd, by rwa [e3, e1]⟩
      · exact i2 (Or.inl rfl)
    · exact i1 (Or.inr hx)
    · exact i2 (Or.inr hx)

/-- The turns at a loop stay at the loop and at the edge at its foot. -/
theorem Branch.Hangs.turnsIn_loop {y d : E × Bool} (ht : (Branch.loop y).Hangs Γ d) {S : Set E}
    (hd : d.1 ∈ S) (hy : y.1 ∈ S) {x : E × Bool} (hx : x = otherEnd d ∨ x.1 = y.1) :
    TurnsIn Γ L S x := by
  obtain ⟨e1, e2, e3⟩ := ht
  refine Or.inl ?_
  rcases hx with rfl | hx
  · exact ⟨by rwa [e1], by rw [e1, e2]; exact hy⟩
  · rcases eq_or_eq_otherEnd hx with rfl | rfl
    · exact ⟨by rw [e2]; exact hy, by rw [e2, e3]; exact hd⟩
    · exact ⟨by rw [e3]; exact hd, by rwa [e3, e1]⟩

variable {T : List (Tree E)} [DecidableEq E] {N : (E → ℤ) → Prop}

/-- The turns from an edge of a tree stay in it. -/
theorem IsFrame.turnsIn_tree (hF : IsFrame Γ L T N) {c : Tree E} (hc : c ∈ T) {x : E × Bool}
    (hx : x.1 ∈ c.edges) : TurnsIn Γ L {e | e ∈ c.edges} x := by
  obtain ⟨-, hl, hr, hbl, hbr, -⟩ := hF.tree c hc
  have sl : ∀ e ∈ c.left.stems, e ∈ c.edges := fun e he => by simp [Tree.edges, he]
  have sr : ∀ e ∈ c.right.stems, e ∈ c.edges := fun e he => by simp [Tree.edges, he]
  have hroot : c.root.1 ∈ c.edges := by simp [Tree.edges]
  simp only [Tree.edges, List.mem_cons, List.mem_append] at hx
  rcases hx with hx | hx | hx
  · rcases eq_or_eq_otherEnd hx with rfl | rfl
    · exact hr.turnsIn hbr (d := otherEnd c.root) hroot sr (Or.inl (otherEnd_otherEnd_eq _).symm)
    · exact hl.turnsIn hbl hroot sl (Or.inl rfl)
  · exact hl.turnsIn hbl hroot sl (Or.inr hx)
  · exact hr.turnsIn hbr (d := otherEnd c.root) hroot sr (Or.inr hx)


variable [Fintype E]

/-- The exponent vanishes below a branch. -/
theorem Branch.eq_zero_of_nodes {t : Branch E} (hb : t.OnBands L) {x : E → ℤ}
    (hband : ∀ p ∈ L, x p.1 = 0 ∧ x p.2 = 0)
    (hn : ∀ q ∈ t.nodes, pairing q.vec x = 0 ∧ pairing (tie q) x = 0) :
    (∀ e ∈ t.stems, x e = 0) ∧ value x t = 0 := by
  induction t with
  | loop l => exact hb.elim
  | band a b h =>
    refine ⟨by simp [Branch.stems], ?_⟩
    obtain ⟨h1, h2⟩ := hband _ hb
    rw [value, h1, h2, add_zero]
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2⟩ := hn (.node p₁ p₂ t₁ t₂) (by simp [Branch.nodes])
    obtain ⟨z1, v1⟩ := ih₁ hb.2.1 fun q hq => hn q (by simp [Branch.nodes, hq])
    obtain ⟨z2, v2⟩ := ih₂ hb.2.2 fun q hq => hn q (by simp [Branch.nodes, hq])
    rw [Branch.pairing_vec] at h1
    have h3 : x p₂.1 - x p₁.1 = 0 := by
      rwa [Stable.tie, pairing_comm, pairing_sub_right, pairing_single, mul_one, pairing_single,
        mul_one] at h2
    refine ⟨?_, h1⟩
    rw [value, v1, v2] at h1
    simp only [Branch.stems, List.mem_cons, List.mem_append, forall_eq_or_imp]
    exact ⟨by omega, by omega, fun e he => he.elim (z1 e) (z2 e)⟩

/-- **Rigidity of a frame.** An exponent with the sum zero around every hole and the value zero
at every class and every tie is zero. -/
theorem IsFrame.eq_zero_of_terms (hF : IsFrame Γ L T N) {x : E → ℤ}
    (hx : ∀ p, (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p = 0)
    (h : ∀ u ∈ terms L T, pairing u.1 x = 0 ∧ pairing u.2 x = 0) : x = 0 := by
  classical
  have hband : ∀ p ∈ L, x p.1 = 0 ∧ x p.2 = 0 := fun p hp => by
    obtain ⟨h1, h2⟩ := h (bandClass p.1 p.2, Pi.single p.1 1 - Pi.single p.2 1)
      (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩))
    rw [bandClass, pairing_comm, pairing_add_right, pairing_single, mul_one, pairing_single,
      mul_one] at h1
    rw [pairing_comm, pairing_sub_right, pairing_single, mul_one, pairing_single, mul_one] at h2
    omega
  have hstem : ∀ c ∈ T, ∀ e ∈ c.edges, x e ≠ 0 → e = c.root.1 := by
    intro c hc e he hne
    obtain ⟨-, -, -, hbl, hbr, -⟩ := hF.tree c hc
    have hn : ∀ q ∈ c.left.nodes ++ c.right.nodes, pairing q.vec x = 0 ∧ pairing (tie q) x = 0 :=
      fun q hq => h (q.vec, tie q)
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨q, hq, rfl⟩⟩))
    simp only [Tree.edges, List.mem_cons, List.mem_append] at he
    rcases he with he | he | he
    · exact he
    · exact absurd ((Branch.eq_zero_of_nodes hbl hband fun q hq =>
        hn q (List.mem_append_left _ hq)).1 e he) hne
    · exact absurd ((Branch.eq_zero_of_nodes hbr hband fun q hq =>
        hn q (List.mem_append_right _ hq)).1 e he) hne
  set B : Set E := {e | ¬ IsOffBands L e}
  have comp : ∀ e, IsTreeEdge Γ B e → ∃ S : Set E, e ∈ S ∧ (∀ f ∈ S, IsOffBands L f) ∧
      (∀ y : E × Bool, y.1 ∈ S → TurnsIn Γ L S y) ∧
      ∃ r, ∀ f ∈ S, IsTreeEdge Γ B f → x f ≠ 0 → f = r := by
    intro e he
    rcases hF.cover e (not_not.1 he.2) with ⟨c, hc, hec⟩ | ⟨C, hC, heC⟩
    · obtain ⟨hro, -, -, hbl, hbr, -⟩ := hF.tree c hc
      refine ⟨{f | f ∈ c.edges}, hec, fun f hf => ?_, fun y hy => hF.turnsIn_tree hc hy,
        c.root.1, fun f hf _ hne => hstem c hc f hf hne⟩
      simp only [Tree.edges, Set.mem_ofPred_eq, List.mem_cons, List.mem_append] at hf
      rcases hf with rfl | hf | hf
      exacts [hro, Branch.OnBands.isOffBands hbl hf,
        Branch.OnBands.isOffBands hbr hf]
    · cases hC with
      | @hole d y a b k hd hy ht hL ht' hl hD =>
        refine ⟨{d.1, y.1}, heC, by simp [hd, hy], fun z hz => ?_, d.1, fun f hf hT _ => ?_⟩
        · have sy : ∀ {w}, (w = otherEnd (otherEnd d) ∨ w.1 = y.1) →
              TurnsIn Γ L {d.1, y.1} w := fun hw =>
            ht'.turnsIn_loop (Or.inl rfl) (Or.inr rfl) hw
          rcases hz with hz | hz
          · rcases eq_or_eq_otherEnd (show z.1 = d.1 from hz) with rfl | rfl
            · exact sy (Or.inl (otherEnd_otherEnd_eq _).symm)
            · exact ht.turnsIn hL (Or.inl rfl) (by simp [Branch.stems]) (Or.inl rfl)
          · exact sy (Or.inr hz)
        · rcases hf with rfl | rfl
          · rfl
          · exact absurd ((Reversal.isLoop_iff_rot Γ y).2 (Or.inl ht'.2.1)) hT.1
      | @pants d y y' hd hy hy' ht ht' hl hl' hD =>
        refine ⟨{d.1, y.1, y'.1}, heC, by simp [hd, hy, hy'], fun z hz => ?_, d.1,
          fun f hf hT _ => ?_⟩
        · have sy : ∀ {w}, (w = otherEnd d ∨ w.1 = y.1) → TurnsIn Γ L {d.1, y.1, y'.1} w :=
            fun hw => ht.turnsIn_loop (Or.inl rfl) (Or.inr (Or.inl rfl)) hw
          have sy' : ∀ {w}, (w = otherEnd (otherEnd d) ∨ w.1 = y'.1) →
              TurnsIn Γ L {d.1, y.1, y'.1} w :=
            fun hw => ht'.turnsIn_loop (Or.inl rfl) (Or.inr (Or.inr rfl)) hw
          rcases hz with hz | hz | hz
          · rcases eq_or_eq_otherEnd (show z.1 = d.1 from hz) with rfl | rfl
            · exact sy' (Or.inl (otherEnd_otherEnd_eq _).symm)
            · exact sy (Or.inl rfl)
          · exact sy (Or.inr hz)
          · exact sy' (Or.inr hz)
        · rcases hf with rfl | rfl | rfl
          · rfl
          · exact absurd ((Reversal.isLoop_iff_rot Γ y).2 (Or.inl ht.2.1)) hT.1
          · exact absurd ((Reversal.isLoop_iff_rot Γ y').2 (Or.inl ht'.2.1)) hT.1
  have hleft : ∀ d : E × Bool, Γ.rot (Γ.rot (otherEnd d)) = Γ.left d := fun d =>
    ((left_eq_iff Γ _ _).2 (Γ.rot_rot_rot _)).symm
  refine eq_zero_of_bands (B := B) (fun d hd => ?_) hx (fun e he => ?_)
    {e | IsTreeEdge Γ B e ∧ x e ≠ 0} (fun e he hR => not_not.1 fun hne => hR ⟨he, hne⟩)
    fun e he e' he' hp => ?_
  · obtain ⟨S, hdS, hoff, hturn, -⟩ := comp d.1 hd
    rcases hturn (otherEnd d) hdS with ⟨-, h2⟩ | hp
    · rw [hleft] at h2
      by_cases hl : Γ.IsLoop (Γ.left d).1
      · exact Or.inr (Or.inl hl)
      · exact Or.inl ⟨hl, not_not.2 (hoff _ h2)⟩
    · rw [hleft, ← right_apply] at hp
      exact Or.inr (Or.inr ⟨fun g => (g _ hp).1 rfl, fun g => (g _ hp).2 rfl,
        hF.bands.2 _ hp⟩)
  · simp only [B, IsOffBands, Set.mem_ofPred_eq, not_forall, not_and_or, not_not] at he
    obtain ⟨p, hp, rfl | rfl⟩ := he
    exacts [(hband p hp).1, (hband p hp).2]
  · obtain ⟨S, heS, -, hturn, r, hr⟩ := comp e he.1
    have hin : e' ∈ S := by
      clear he' hr
      induction hp with
      | refl => exact heS
      | @tail f f' _ step ih =>
        obtain ⟨hT, d, rfl, hd⟩ := step
        rcases hturn (otherEnd d) ih with ⟨h1, h2⟩ | hp
        · rw [hleft] at h2
          rw [← right_apply] at h1
          rcases hd with hd | hd <;> rw [← hd] <;> assumption
        · rw [hleft, ← right_apply] at hp
          rcases hd with hd | hd <;> subst hd
          · exact absurd (fun g => (g _ hp).1 rfl) hT.2
          · exact absurd (fun g => (g _ hp).2 rfl) hT.2
    exact (hr e heS he.1 he.2).trans (hr e' hin he'.1 he'.2).symm

end ConjectureProofs.FGDuality.Cut
