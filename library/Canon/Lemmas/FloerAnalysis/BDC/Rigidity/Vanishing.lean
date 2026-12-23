/-
Composites of a split and a merge at states with two circles.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.Axioms
import Mathlib.FieldTheory.Finiteness

/-!
# Interlacing split and merge

A split followed by a merge that returns to the number of circles one started with is zero for
one interlaced pair exactly when it is zero for another that shares a crossing.  At two circles it
is zero when the split leaves three merges of different pairs of circles: their kernels in degree
one are the three lines of a plane over the field of two elements, and the generator lands on
the line of the merge that undoes the split.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Proposition 6.2.

## Main results

* `FloerAnalysis.Rigidity.IsGradedCube.comp_eq_zero_swap`: the two orders of a square agree.
* `FloerAnalysis.Rigidity.IsGradedCube.comp_eq_zero_iff`: two partners of one crossing.
* `FloerAnalysis.Rigidity.IsNormal.comp_eq_zero_of_witness`: three merges after a split.
-/

namespace FloerAnalysis.Rigidity

open Diagram Diagram.PD Module

variable {E : PD} {V : E.State → Type} [∀ s, AddCommGroup (V s)] [∀ s, Module (ZMod 2) (V s)]
  {part : ∀ s, ℤ → Submodule (ZMod 2) (V s)} {F : ∀ s t, V s →ₗ[ZMod 2] V t}

/-- The count of circles beside a change. -/
private theorem circles_toggle (s : E.State) (c : E.Crossing) :
    (E.IsSelfMeet s c ∧ circles (toggle s c) = circles s + 1) ∨
      (¬ E.IsSelfMeet s c ∧ circles (toggle s c) + 1 = circles s) :=
  card_circle_toggle s c

/-- A degree of dimension zero is trivial. -/
private theorem part_eq_bot (h : IsGradedCube part F) (s : E.State) (j : ℤ)
    (hj : j < 0 ∨ circles s - 1 < j.toNat) : part s j = ⊥ := by
  have := h.finite s
  refine Submodule.finrank_eq_zero.1 ?_
  rw [h.finrank_part]
  rcases hj with hj | hj
  · exact if_neg (not_le.2 hj)
  · split_ifs
    exacts [Nat.choose_eq_zero_of_lt hj, rfl]

/-- The two orders of a square vanish together. -/
theorem IsGradedCube.comp_eq_zero_swap (h : IsGradedCube part F) {t : E.State} {a b : E.Crossing}
    (ha : t a = false) (hb : t b = false) (hab : a ≠ b) :
    F (toggle t a) (toggle (toggle t a) b) ∘ₗ F t (toggle t a) = 0 ↔
      F (toggle t b) (toggle (toggle t b) a) ∘ₗ F t (toggle t b) = 0 := by
  rw [h.comm t a b ha hb hab]
  exact Eq.to_iff (congrArg (fun u => F (toggle t b) u ∘ₗ F t (toggle t b) = 0) (toggle_comm t a b))

/-- **Transfer.**  If `a` interlaces the splits `b` and `c`, which do not interlace, the composite
of `a` and `b` vanishes exactly when that of `a` and `c` does. -/
theorem IsGradedCube.comp_eq_zero_iff (h : IsGradedCube part F) {t : E.State}
    {a b c : E.Crossing} (hb : t b = false) (hc : t c = false)
    (sa : E.IsSelfMeet t a) (sb : E.IsSelfMeet t b)
    (hab : Interlace t a b) (hac : Interlace t a c) (hbc : b ≠ c)
    (sbc : E.IsSelfMeet (toggle t b) c) :
    F (toggle t a) (toggle (toggle t a) b) ∘ₗ F t (toggle t a) = 0 ↔
      F (toggle t a) (toggle (toggle t a) c) ∘ₗ F t (toggle t a) = 0 := by
  set u := toggle t a with hu
  have hub : u b = false := (toggle_of_ne t hab.1.symm).trans hb
  have huc : u c = false := (toggle_of_ne t hac.1.symm).trans hc
  -- both remaining changes split
  have hs : E.IsSelfMeet (toggle u b) c ∧ E.IsSelfMeet (toggle u c) b := by
    have e1 := circles_toggle t a
    have e2 := circles_toggle t b
    have e4 := circles_toggle u b
    have e5 := circles_toggle u c
    have e6 := circles_toggle (toggle t b) c
    have e7 := circles_toggle (toggle u b) c
    have e8 := circles_toggle (toggle u c) b
    have e9 := circles_toggle (toggle (toggle t b) c) a
    have c2 : toggle (toggle u c) b = toggle (toggle u b) c := toggle_comm u c b
    have c3 : toggle (toggle (toggle t b) c) a = toggle (toggle u b) c := by
      rw [toggle_comm (toggle t b) c a, toggle_comm t b a]
    rw [c2] at e8
    rw [c3] at e9
    rw [← hu] at e1
    obtain ⟨-, e1⟩ := e1.resolve_right (fun p => p.1 sa)
    obtain ⟨-, e2⟩ := e2.resolve_right (fun p => p.1 sb)
    obtain ⟨-, e4⟩ := e4.resolve_left (fun p => hab.2 p.1)
    obtain ⟨-, e5⟩ := e5.resolve_left (fun p => hac.2 p.1)
    obtain ⟨-, e6⟩ := e6.resolve_right (fun p => p.1 sbc)
    rcases e7 with ⟨h7, e7⟩ | ⟨-, e7⟩ <;> rcases e8 with ⟨h8, e8⟩ | ⟨-, e8⟩ <;>
      rcases e9 with ⟨-, e9⟩ | ⟨-, e9⟩ <;> first | omega | exact ⟨h7, h8⟩
  have hj := h.injective (toggle u b) c ((toggle_of_ne u hbc.symm).trans huc) hs.1
  have hk := h.injective (toggle u c) b ((toggle_of_ne u hbc).trans hub) hs.2
  have he := h.comm u b c hub huc hbc
  rw [toggle_comm u c b] at hk
  simp only [LinearMap.ext_iff, LinearMap.comp_apply, LinearMap.zero_apply] at he ⊢
  refine forall_congr' fun x => ?_
  rw [← map_eq_zero_iff _ hj, he, map_eq_zero_iff _ hk]

/-- **Witness.**  If the split `b` of two circles leaves three merges of different pairs of
circles, two of which merge before it, then the third composed with the split is zero. -/
theorem IsNormal.comp_eq_zero_of_witness (hn : IsNormal part F) (h : IsGradedCube part F)
    {t : E.State} {a b r₁ r₂ : E.Crossing} (ht : circles t = 2) (hb : t b = false)
    (sb : E.IsSelfMeet t b) (ha : toggle t b a = false) (h₁ : toggle t b r₁ = false)
    (h₂ : toggle t b r₂ = false) (m₁ : ¬ E.IsSelfMeet t r₁) (m₂ : ¬ E.IsSelfMeet t r₂)
    (ma : ¬ E.IsSelfMeet (toggle t b) a) (n₁ : ¬ E.IsSelfMeet (toggle t b) r₁)
    (n₂ : ¬ E.IsSelfMeet (toggle t b) r₂) (h12 : r₁ ≠ r₂) (h1a : r₁ ≠ a) (h2a : r₂ ≠ a)
    (d12 : ¬ E.IsSelfMeet (toggle (toggle t b) r₁) r₂)
    (d1a : ¬ E.IsSelfMeet (toggle (toggle t b) r₁) a)
    (d2a : ¬ E.IsSelfMeet (toggle (toggle t b) r₂) a) :
    F (toggle t b) (toggle (toggle t b) a) ∘ₗ F t (toggle t b) = 0 := by
  set s := toggle t b with hs
  have := h.finite
  have hcs : circles s = 3 := by
    rcases circles_toggle t b with ⟨-, e⟩ | ⟨e, -⟩
    · rw [hs]; omega
    · exact absurd sb e
  have hcm : ∀ r, ¬ E.IsSelfMeet s r → circles (toggle s r) = 2 := fun r hr => by
    rcases circles_toggle s r with ⟨e, -⟩ | ⟨-, e⟩
    · exact absurd e hr
    · omega
  have hF : IsShift (F t s) (part t) (part s) 1 := hn.split t b hb sb
  -- the generator in degree zero
  obtain ⟨θ, hθ, hspan⟩ := finrank_eq_one_iff'.1
    (show finrank (ZMod 2) (part t 0) = 1 by rw [h.finrank_part, ht]; rfl)
  have hv : F t s θ ∈ part s 1 := by simpa using hF 0 (Submodule.mem_map_of_mem θ.2)
  -- each merge kills a line of degree one
  let K : E.Crossing → Submodule (ZMod 2) (V s) := fun r =>
    part s 1 ⊓ LinearMap.ker (F s (toggle s r))
  have hK : ∀ r, s r = false → ¬ E.IsSelfMeet s r → ∃ x ∈ K r, x ≠ 0 := fun r hr mr => by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun e => ?_
    let f : part s 1 →ₗ[ZMod 2] part (toggle s r) 1 :=
      (F s (toggle s r)).restrict fun x hx => by
        simpa using hn.merge s r hr mr 1 (Submodule.mem_map_of_mem hx)
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have : (x : V s) ∈ K r := ⟨x.2, congrArg Subtype.val hx⟩
      rw [e, Submodule.mem_bot] at this
      exact Subtype.ext this
    have := LinearMap.finrank_le_finrank_of_injective hf
    simp [h.finrank_part, hcs, hcm r mr] at this
  have hKK : ∀ r r', s r = false → s r' = false → r ≠ r' → ¬ E.IsSelfMeet s r →
      ¬ E.IsSelfMeet s r' → ¬ E.IsSelfMeet (toggle s r) r' → K r ⊓ K r' = ⊥ := by
    intro r r' hr hr' hne mr mr' md
    have top : ∀ q, s q = false → ¬ E.IsSelfMeet s q →
        part s 2 ≤ LinearMap.ker (F s (toggle s q)) := fun q hq mq x hx => by
      have := hn.merge s q hq mq 2 (Submodule.mem_map_of_mem hx)
      rwa [part_eq_bot h _ _ (Or.inr (by rw [hcm q mq]; decide)), Submodule.mem_bot] at this
    have e : part s 2 = LinearMap.ker (F s (toggle s r)) ⊓ LinearMap.ker (F s (toggle s r')) := by
      refine Submodule.eq_of_le_of_finrank_le (le_inf (top r hr mr) (top r' hr' mr')) ?_
      rw [h.finrank_ker_inf s r r' hr hr' hne mr mr' md, h.finrank_part, hcs]
      rfl
    refine le_bot_iff.1 fun x ⟨⟨hx, hk⟩, _, hk'⟩ => ?_
    have hx2 : x ∈ part s 2 := e ▸ ⟨hk, hk'⟩
    exact ((h.internal s).submodule_iSupIndep.pairwiseDisjoint (show (1 : ℤ) ≠ 2 by decide)).le_bot
      ⟨hx, hx2⟩
  obtain ⟨x₁, k₁, z₁⟩ := hK r₁ h₁ n₁
  obtain ⟨x₂, k₂, z₂⟩ := hK r₂ h₂ n₂
  obtain ⟨x₃, k₃, z₃⟩ := hK a ha ma
  have ne : ∀ {r r' : E.Crossing} {x y : V s}, K r ⊓ K r' = ⊥ → x ∈ K r → y ∈ K r' → x ≠ 0 →
      x ≠ y := by
    intro r r' x y e hx hy hx0 exy
    refine hx0 ((Submodule.mem_bot (ZMod 2)).1 ?_)
    exact e ▸ Submodule.mem_inf.2 ⟨hx, exy ▸ hy⟩
  -- the generator stays off the lines of the two outer merges
  have hoff : ∀ r, t r = false → r ≠ b → ¬ E.IsSelfMeet t r → F s (toggle s r) (F t s θ) ≠ 0 := by
    intro r hr hne mr
    have hcr : circles (toggle t r) = 1 := by
      rcases circles_toggle t r with ⟨e, -⟩ | ⟨-, e⟩
      · exact absurd e mr
      · omega
    have hsplit : E.IsSelfMeet (toggle t r) b := by
      refine by_contra fun hm => ?_
      rcases circles_toggle (toggle t r) b with ⟨e, -⟩ | ⟨-, e⟩
      · exact hm e
      · have hc : circles (toggle (toggle t r) b) = 0 := by omega
        rcases circles_toggle s r with ⟨-, e'⟩ | ⟨-, e'⟩ <;>
          rw [hs, toggle_comm t b r, hc, ← hs] at e' <;> omega
    have hnz : F t (toggle t r) θ ≠ 0 := fun e => by
      obtain ⟨y, hy⟩ : ∃ y : part (toggle t r) 0, y ≠ 0 := by
        obtain ⟨y, hy, -⟩ := finrank_eq_one_iff'.1
          (show finrank (ZMod 2) (part (toggle t r) 0) = 1 by rw [h.finrank_part, hcr]; rfl)
        exact ⟨y, hy⟩
      have hall : (⊤ : Submodule (ZMod 2) (V t)) ≤ LinearMap.ker (F t (toggle t r)) := by
        rw [← (h.internal t).submodule_iSup_eq_top, iSup_le_iff]
        intro j x hx
        rcases eq_or_ne j 0 with rfl | hj
        · obtain ⟨k, hk⟩ := hspan ⟨x, hx⟩
          rw [LinearMap.mem_ker, ← show k • (θ : V t) = x from congrArg Subtype.val hk,
            map_smul, e, smul_zero]
        · have := hn.merge t r hr mr j (Submodule.mem_map_of_mem hx)
          rwa [part_eq_bot h _ _ (by omega), Submodule.mem_bot] at this
      obtain ⟨x, hx⟩ := h.surjective t r hr mr y
      exact hy (Subtype.ext (hx ▸ hall Submodule.mem_top))
    have hi := h.injective (toggle t r) b ((toggle_of_ne t hne.symm).trans hb) hsplit
    have he := LinearMap.congr_fun (h.comm t b r hb hr hne.symm) θ
    rw [toggle_comm t r b] at hi
    simp only [LinearMap.comp_apply] at he
    exact fun e => hnz (hi ((he.symm.trans e).trans (map_zero _).symm))
  have back : ∀ r, s r = false → r ≠ b → t r = false := fun r hr hne =>
    (toggle_of_ne t hne).symm.trans hr
  have hb1 : r₁ ≠ b := fun e => m₁ (e ▸ sb)
  have hb2 : r₂ ≠ b := fun e => m₂ (e ▸ sb)
  have v₁ := hoff r₁ (back r₁ h₁ hb1) hb1 m₁
  have v₂ := hoff r₂ (back r₂ h₂ hb2) hb2 m₂
  -- a plane over two elements has only three lines
  have hva : F s (toggle s a) (F t s θ) = 0 := by
    by_contra v₃
    have hv0 : F t s θ ≠ 0 := fun e => v₁ (by rw [e, map_zero])
    have w₁ : x₁ ≠ F t s θ := fun e => v₁ (e ▸ k₁.2)
    have w₂ : x₂ ≠ F t s θ := fun e => v₂ (e ▸ k₂.2)
    have w₃ : x₃ ≠ F t s θ := fun e => v₃ (e ▸ k₃.2)
    have e₁ := ne (hKK r₁ r₂ h₁ h₂ h12 n₁ n₂ d12) k₁ k₂ z₁
    have e₂ := ne (hKK r₁ a h₁ ha h1a n₁ ma d1a) k₁ k₃ z₁
    have e₃ := ne (hKK r₂ a h₂ ha h2a n₂ ma d2a) k₂ k₃ z₂
    classical
    have : Finite (part s 1) := Module.finite_of_finite (ZMod 2)
    have := Fintype.ofFinite (part s 1)
    have hle := Finset.card_le_univ ({0, ⟨x₁, k₁.1⟩, ⟨x₂, k₂.1⟩, ⟨x₃, k₃.1⟩, ⟨F t s θ, hv⟩} :
      Finset (part s 1))
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), h.finrank_part,
      hcs, Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, z₁.symm, z₂.symm, z₃.symm,
        hv0.symm]), Finset.card_insert_of_notMem (by simp [e₁, e₂, w₁]),
      Finset.card_insert_of_notMem (by simp [e₃, w₂]),
      Finset.card_insert_of_notMem (by simp [w₃])] at hle
    simp at hle
  -- everything is in the kernel
  refine LinearMap.ker_eq_top.1 (top_unique ?_)
  rw [← (h.internal t).submodule_iSup_eq_top, iSup_le_iff]
  intro j x hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  rcases eq_or_ne j 0 with rfl | hj
  · obtain ⟨k, hk⟩ := hspan ⟨x, hx⟩
    rw [← show k • (θ : V t) = x from congrArg Subtype.val hk, map_smul, map_smul, hva, smul_zero]
  · rcases lt_or_gt_of_ne hj with hj | hj
    · rw [part_eq_bot h _ _ (Or.inl hj), Submodule.mem_bot] at hx
      rw [hx, map_zero, map_zero]
    · have := hn.merge s a ha ma (j + 1) (Submodule.mem_map_of_mem
        (hF j (Submodule.mem_map_of_mem hx)))
      rwa [part_eq_bot h _ _ (Or.inr (by rw [hcm a ma]; omega)), Submodule.mem_bot] at this

end FloerAnalysis.Rigidity
