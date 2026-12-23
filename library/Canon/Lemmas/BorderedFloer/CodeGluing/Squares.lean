/-
The unmarked faces of a glued code.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Euler
import Canon.Lemmas.BorderedFloer.CodeGluing.Halves

/-!
# The faces of the glued code

An unmarked face of a glued code is a face of one piece away from its extra point or is made of a
triangle of each piece, and is then a square.  So the glued code of two nice codes is nice, and
its bigons are those of the pieces.

## Main statements

* `BorderedFloer.CodeGluing.IsGluedCode.hasBigonSquareFaces`: the glued code is nice.
* `BorderedFloer.CodeGluing.IsGluedCode.bigon_left_iff`: its bigons are those of the pieces.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer FloerAnalysis.CodeDarts

variable {m₁ m₂ n g₁ g₂ G : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)}

namespace IsGluedCode

variable (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)
  (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (h₂ : IsLoopCode p₂ edge₂ low₂ P₂)

include H h₁ h₂ in
/-- Where an unmarked corner of the first piece leads in two steps: there, or into the second
piece, the corner then being one of a triangle at the extra point. -/
theorem two_steps_left (p : {p // p ≠ p₁}) (k : ZMod 4) (hd : (e (Sum.inl p), k) ∉ P) :
    ((∃ (p' p'' : {p // p ≠ p₁}) (k' k'' : ZMod 4), faceNext edge₁ (p.1, k) = (p'.1, k') ∧
        faceNext edge₁ (p'.1, k') = (p''.1, k'') ∧
        faceNext edge (e (Sum.inl p), k) = (e (Sum.inl p'), k') ∧
        (faceNext edge)^[2] (e (Sum.inl p), k) = (e (Sum.inl p''), k'')) ∨
      ∃ (j i : ZMod 4) (q : {q // q ≠ p₂}), (p₁, j) ∈ faceOf edge₁ (p.1, k) ∧
        (faceNext edge)^[2] (e (Sum.inl p), k) = (e (Sum.inr q), i)) := by
  obtain ⟨hP₁, hmate⟩ := not_or.1 (mt (H.mem_left p k).2 hd)
  have hstep : ∀ i, (faceNext edge₁)^[i] (p.1, k) ∈ faceOf edge₁ (p.1, k) := fun i =>
    (mem_faceOf_iff h₁.edge_edge).2 ⟨i, rfl⟩
  obtain ⟨⟨r', k'⟩, hc⟩ : ∃ c, faceNext edge₁ (p.1, k) = c := ⟨_, rfl⟩
  obtain ⟨⟨r'', k''⟩, hc'⟩ : ∃ c, faceNext edge₁ (r', k') = c := ⟨_, rfl⟩
  have hmem1 : (r', k') ∈ faceOf edge₁ (p.1, k) := hc ▸ hstep 1
  have hmem2 : (r'', k'') ∈ faceOf edge₁ (p.1, k) := by
    rw [← hc', ← hc]
    exact hstep 2
  -- the triangle of the second piece beyond a corner at the extra point
  have hmateT : ∀ j, (p₁, j) ∈ faceOf edge₁ (p.1, k) → ∃ (q q' : {q // q ≠ p₂}) (i i' : ZMod 4),
      faceNext edge₂ (p₂, -j) = (q.1, i) ∧ faceNext edge₂ (q.1, i) = (q'.1, i') := fun j hj => by
    obtain ⟨hb, hb', -, -⟩ := h₂.triangle (j := -j) fun h => hmate ⟨j, hj, h⟩
    exact ⟨⟨_, hb⟩, ⟨_, hb'⟩, _, _, rfl, rfl⟩
  by_cases hr' : r' = p₁
  · subst hr'
    obtain ⟨q, q', i, i', hq, hq'⟩ := hmateT k' hmem1
    refine Or.inr ⟨k', i', q', hmem1, ?_⟩
    have h3 : faceNext edge (e (Sum.inr q), i) = (e (Sum.inr q'), i') :=
      H.symm.faceNext_left q q' hq'
    rw [iterate_succ_apply, iterate_one, H.faceNext_left_right p q hc hq, h3]
  by_cases hr'' : r'' = p₁
  · subst hr''
    obtain ⟨q, -, i, -, hq, -⟩ := hmateT k'' hmem2
    refine Or.inr ⟨k'', i, q, hmem2, ?_⟩
    rw [iterate_succ_apply, iterate_one, H.faceNext_left p ⟨r', hr'⟩ hc,
      H.faceNext_left_right ⟨r', hr'⟩ q hc' hq]
  refine Or.inl ⟨⟨r', hr'⟩, ⟨r'', hr''⟩, k', k'', hc, hc', H.faceNext_left p ⟨r', hr'⟩ hc, ?_⟩
  rw [iterate_succ_apply, iterate_one, H.faceNext_left p ⟨r', hr'⟩ hc,
    H.faceNext_left ⟨r', hr'⟩ ⟨r'', hr''⟩ hc']

include H h₁ h₂ in
/-- **The bigons of the glued code are those of the pieces.** -/
theorem bigon_left_iff (p : {p // p ≠ p₁}) (k : ZMod 4) (hd : (e (Sum.inl p), k) ∉ P) :
    faceNext edge (faceNext edge (e (Sum.inl p), k)) = (e (Sum.inl p), k) ↔
      faceNext edge₁ (faceNext edge₁ (p.1, k)) = (p.1, k) := by
  have hP₁ : (p.1, k) ∉ P₁ := (not_or.1 (mt (H.mem_left p k).2 hd)).1
  rcases H.two_steps_left h₁ h₂ p k hd with
    ⟨p', p'', k', k'', hc, hc', -, h2⟩ | ⟨j, i, q, hj, h2⟩
  · rw [show faceNext edge (faceNext edge (e (Sum.inl p), k)) = _ from h2, hc, hc']
    simp [Subtype.ext_iff]
  · rw [show faceNext edge (faceNext edge (e (Sum.inl p), k)) = _ from h2]
    refine iff_of_false (fun h => Sum.inr_ne_inl (e.injective (congrArg Prod.fst h))) fun h => ?_
    rcases (faceNext_faceNext_eq_iff h₁.edge_edge _).1 h with h' | h' <;>
      · rw [(h₁.faceOf_filter hP₁ hj).1] at h'
        omega

include H h₁ h₂ in
/-- An unmarked corner of the first piece lies on a circuit of two or four corners. -/
theorem card_faceOf_left (p : {p // p ≠ p₁}) (k : ZMod 4) (hd : (e (Sum.inl p), k) ∉ P) :
    (faceOf edge (e (Sum.inl p), k)).card = 2 ∨ (faceOf edge (e (Sum.inl p), k)).card = 4 := by
  have hP₁ : (p.1, k) ∉ P₁ := (not_or.1 (mt (H.mem_left p k).2 hd)).1
  have hnofix : ∀ {x : Fin m₁ × ZMod 4}, x ∉ P₁ → faceNext edge₁ x ≠ x := fun {x} hx hfix => by
    have h1 : (faceOf edge₁ x).card = 1 := by
      rw [card_faceOf h₁.edge_edge]
      exact minimalPeriod_eq_one_iff_isFixedPt.2 hfix
    have := h₁.hasSmallFaces x hx
    split_ifs at this <;> omega
  have hne : faceNext edge (e (Sum.inl p), k) ≠ (e (Sum.inl p), k) := fun h => by
    rcases H.two_steps_left h₁ h₂ p k hd with
      ⟨p', p'', k', k'', hc, -, h1, -⟩ | ⟨j, i, q, -, h2⟩
    · rw [h1] at h
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at h
      exact hnofix hP₁ (hc.trans (by rw [h.1, h.2]))
    · rw [iterate_succ_apply, iterate_one, h, h] at h2
      exact Sum.inl_ne_inr (e.injective (congrArg Prod.fst h2))
  have hfour : (faceNext edge)^[4] (e (Sum.inl p), k) = (e (Sum.inl p), k) := by
    by_cases hmeet : ∃ j, (p₁, j) ∈ faceOf edge₁ (p.1, k)
    · obtain ⟨j, hj⟩ := hmeet
      have hj₁ : (p₁, j) ∉ P₁ := fun h => hP₁ ((h₁.mem_iff_of_mem_faceOf hj).1 h)
      have hj₂ : (p₂, -j) ∉ P₂ := fun h =>
        (not_or.1 (mt (H.mem_left p k).2 hd)).2 ⟨j, hj, h⟩
      obtain ⟨ha, ha', ta, -⟩ := h₁.triangle hj₁
      obtain ⟨hb, hb', tb, -⟩ := h₂.triangle hj₂
      obtain ⟨⟨r₁, i₁⟩, hA⟩ : ∃ c, faceNext edge₁ (p₁, j) = c := ⟨_, rfl⟩
      obtain ⟨⟨r₂, i₂⟩, hA'⟩ : ∃ c, faceNext edge₁ (r₁, i₁) = c := ⟨_, rfl⟩
      obtain ⟨⟨s₁, l₁⟩, hB⟩ : ∃ c, faceNext edge₂ (p₂, -j) = c := ⟨_, rfl⟩
      obtain ⟨⟨s₂, l₂⟩, hB'⟩ : ∃ c, faceNext edge₂ (s₁, l₁) = c := ⟨_, rfl⟩
      simp only [hA, hA'] at ha ha' ta
      simp only [hB, hB'] at hb hb' tb
      have e1 := H.faceNext_left ⟨r₁, ha⟩ ⟨r₂, ha'⟩ hA'
      have e2 := H.faceNext_left_right ⟨r₂, ha'⟩ ⟨s₁, hb⟩ ta hB
      have e3 := H.symm.faceNext_left ⟨s₁, hb⟩ ⟨s₂, hb'⟩ hB'
      have e4 := H.symm.faceNext_left_right ⟨s₂, hb'⟩ ⟨r₁, ha⟩ tb (by rwa [neg_neg])
      simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr] at e3 e4
      obtain ⟨N, hN⟩ := (mem_faceOf_iff h₁.edge_edge).1 ((mem_faceOf_comm h₁.edge_edge).1 hj)
      have h3 : IsPeriodicPt (faceNext edge₁) 3 (p₁, j) := by
        show faceNext edge₁ (faceNext edge₁ (faceNext edge₁ (p₁, j))) = (p₁, j)
        rw [hA, hA', ta]
      rw [← h3.iterate_mod_apply] at hN
      have : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
      rcases this with h | h | h <;> rw [h] at hN
      · exact absurd (congrArg Prod.fst hN).symm p.2
      · obtain ⟨hp, hk⟩ := Prod.ext_iff.1 (hA.symm.trans hN)
        obtain rfl : (⟨r₁, ha⟩ : {p // p ≠ p₁}) = p := Subtype.ext hp
        obtain rfl : i₁ = k := hk
        simp only [iterate_succ_apply, iterate_zero, id]
        rw [e1, e2, e3, e4]
      · simp only [iterate_succ_apply, iterate_zero, id, hA, hA'] at hN
        obtain ⟨hp, hk⟩ := Prod.ext_iff.1 hN
        obtain rfl : (⟨r₂, ha'⟩ : {p // p ≠ p₁}) = p := Subtype.ext hp
        obtain rfl : i₂ = k := hk
        simp only [iterate_succ_apply, iterate_zero, id]
        rw [e2, e3, e4, e1]
    · have hord : ∀ i, ((faceNext edge₁)^[i] (p.1, k)).1 ≠ p₁ := fun i h => hmeet
        ⟨((faceNext edge₁)^[i] (p.1, k)).2,
          (mem_faceOf_iff h₁.edge_edge).2 ⟨i, Prod.ext h rfl⟩⟩
      have hlift : ∀ i, (faceNext edge)^[i] (e (Sum.inl p), k) =
          (e (Sum.inl ⟨_, hord i⟩), ((faceNext edge₁)^[i] (p.1, k)).2) := fun i => by
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [iterate_succ_apply', ih]
          exact H.faceNext_left ⟨_, hord i⟩ ⟨_, hord (i + 1)⟩
            (iterate_succ_apply' (faceNext edge₁) i (p.1, k)).symm
      have hsmall := h₁.hasSmallFaces (p.1, k) hP₁
      rw [if_neg (fun h => hmeet ?_), card_faceOf h₁.edge_edge] at hsmall
      · have hper : IsPeriodicPt (faceNext edge₁) 4 (p.1, k) := by
          rw [isPeriodicPt_iff_minimalPeriod_dvd]
          rcases hsmall with h | h <;> simp [h]
        rw [hlift 4]
        refine Prod.ext (congrArg (e ∘ Sum.inl) (Subtype.ext ?_)) ?_
        · exact congrArg Prod.fst hper.eq
        · show ((faceNext edge₁)^[4] (p.1, k)).2 = k
          rw [hper.eq]
      · obtain ⟨c, hc, hc'⟩ := Finset.mem_image.1 h
        exact ⟨c.2, by rwa [show (p₁, c.2) = c from Prod.ext hc'.symm rfl]⟩
  rw [card_faceOf H.edge_edge]
  have hdvd : minimalPeriod (faceNext edge) (e (Sum.inl p), k) ∣ 4 :=
    (show IsPeriodicPt (faceNext edge) 4 _ from hfour).minimalPeriod_dvd
  have hne1 : minimalPeriod (faceNext edge) (e (Sum.inl p), k) ≠ 1 := fun h =>
    hne (minimalPeriod_eq_one_iff_isFixedPt.1 h)
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (show _ ∣ 2 ^ 2 from hdvd)
  interval_cases i <;> simp_all

include H h₁ h₂ in
/-- **The glued code of two nice codes is nice.** -/
theorem hasBigonSquareFaces : HasBigonSquareFaces edge P := by
  rintro ⟨r, k⟩ hd
  obtain ⟨p | q, rfl⟩ := e.surjective r
  · exact H.card_faceOf_left h₁ h₂ p k hd
  · exact H.symm.card_faceOf_left h₂ h₁ q k hd

end IsGluedCode

end BorderedFloer.CodeGluing
