/-
Labels of the moves on the sphere with five holes.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.FusionBack
import Canon.Lemmas.AdditionalLemmas.Lego.FourRelators
import Canon.Lemmas.AdditionalLemmas.Lego.Labels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.LetterFlips

/-!
# Labels on the sphere with five holes

Flat labels of the moves between the markings of the bracketings of four holes are the differences of
a function of the framed braid and the bracketing.

## Main results

* `AdditionalLemmas.Lego.exists_treePotential`: the pentagon.
* `AdditionalLemmas.Lego.exists_isPotential`
-/

open scoped Manifold ContDiff Topology
open Metric Set BordismPresentation BordismPresentation.GenusZero BordismPresentation.Markings
  BordismPresentation.FlagWalks Surface
open Bracketing (join)
open FreeGroup (of)

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {Ψ : ℂ → S} {t t' : Bracketing Unit} {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}

/-- Fusions can be made backwards. -/
theorem leads_fusion_symm {a b : StandardMarkingClass X} (h : (Letter.fwd .fusion).Leads a b) :
    (Letter.fwd .fusion).Leads b a := by
  obtain ⟨M, N, hM, hN, h⟩ := h
  obtain ⟨M', h', e⟩ := exists_isFusionMove_back h
  exact ⟨N, M', hN, e.trans hM, h'⟩

/-- **The pentagon.**  The labels of the rotations are the differences of a function. -/
theorem exists_treePotential (hθ : IsFlat θ) (hS : IsOfType S 0 5 0) (hΨ : IsParam X 4 Ψ)
    (hk : 2 ≤ 4) : ∃ f : Bracketing Unit → Γ, ∀ {t t'} (ht : size t = 4) (ht' : size t' = 4),
      t.Rotates t' → (f t)⁻¹ * f t' = θ (cls (treeStd hΨ hk ht)) (cls (treeStd hΨ hk ht')) := by
  have hT₁ : size (join (join pair dot) dot) = 4 := rfl
  have hT₂ : size (join (join dot pair) dot) = 4 := rfl
  have hT₃ : size (join dot (join pair dot)) = 4 := rfl
  have hT₄ : size (join dot (join dot pair)) = 4 := rfl
  have hT₅ : size (join pair pair) = 4 := rfl
  have h₁ : (join (join pair dot) dot).Rotates (join (join dot pair) dot) := .left _ (.root _ _ _)
  have h₂ : (join (join dot pair) dot).Rotates (join dot (join pair dot)) := .root _ _ _
  have h₃ : (join dot (join pair dot)).Rotates (join dot (join dot pair)) := .right _ (.root _ _ _)
  have h₄ : (join pair pair).Rotates (join dot (join dot pair)) := .root _ _ _
  have h₅ : (join (join pair dot) dot).Rotates (join pair pair) := .root _ _ _
  have l {t t'} (ht : size t = 4) (ht' : size t' = 4) (h : t.Rotates t') :=
    leads_of_rotates hΨ hk ht ht' h
  have key := hθ.relator (U := I.interior S) (M := treeStd hΨ hk hT₁)
    (L := [treeStd hΨ hk hT₂, treeStd hΨ hk hT₃, treeStd hΨ hk hT₄, treeStd hΨ hk hT₅,
      treeStd hΨ hk hT₁]) (g := 0) (b := 5) (hS.interior I X.finrank_eq_two) .pentagon
      (fun A _ B _ => agreeOutside_interior (isConnected_interior X hS) A.1 B.1)
      ⟨l _ _ h₁, l _ _ h₂, l _ _ h₃, leads_fusion_symm (l _ _ h₄), leads_fusion_symm (l _ _ h₅), trivial⟩
      rfl
  simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right,
    List.prod_cons, List.prod_nil, mul_one] at key
  let V {t} (ht : size t = 4) : StandardMarkingClass X := cls (treeStd hΨ hk ht)
  refine ⟨fun
    | .join (.join (.join _ _) _) _ => 1
    | .join (.join _ (.join _ _)) _ => θ (V hT₁) (V hT₂)
    | .join _ (.join (.join _ _) _) => θ (V hT₁) (V hT₂) * θ (V hT₂) (V hT₃)
    | .join _ (.join _ (.join _ _)) => θ (V hT₁) (V hT₂) * θ (V hT₂) (V hT₃) * θ (V hT₃) (V hT₄)
    | _ => θ (V hT₁) (V hT₅), fun ht ht' h => ?_⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := cases_of_rotates ht h
  · exact (congrArg (· * _) inv_one).trans (one_mul _)
  · exact inv_mul_cancel_left _ _
  · exact inv_mul_cancel_left _ _
  · exact (congrArg (· * _) inv_one).trans (one_mul _)
  · have : θ (V hT₁) (V hT₂) * θ (V hT₂) (V hT₃) * θ (V hT₃) (V hT₄) =
        θ (V hT₁) (V hT₅) * θ (V hT₅) (V hT₄) := by
      rw [← hθ.inv_eq (V hT₅) (V hT₁), ← hθ.inv_eq (V hT₄) (V hT₅), ← mul_inv_rev,
        ← mul_inv_eq_one, inv_inv]
      simpa only [mul_assoc] using key
    exact inv_mul_eq_iff_eq_mul.2 this

/-- Three neighbours of four letters form a node of two bracketings. -/
theorem exists_isFlip {s : ℕ} (hs : s + 3 ≤ 4) : ∃ t t', IsFlip 4 t t' s 1 1 1 := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · refine ⟨join (join pair dot) dot, join (join dot pair) dot, .left _ (.root _ _ _), rfl,
      ?_, ?_, ?_⟩
    · simp [pieces, size_join, size_leaf]
    · simp [pieces, size_join, size_leaf]
    · rintro ⟨a, b, c⟩
      simp [pieces, size_join, size_leaf]
      omega
  · refine ⟨join dot (join pair dot), join dot (join dot pair), .right _ (.root _ _ _), rfl,
      ?_, ?_, ?_⟩
    · simp [pieces, size_join, size_leaf]
    · simp [pieces, size_join, size_leaf]
    · rintro ⟨a, b, c⟩
      simp [pieces, size_join, size_leaf]
      omega

/-- The class of the marking of a bracketing in the parametrisation changed by a framed braid. -/
def braidClass {k : ℕ} (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (b : FramedBraidGroup k) (ht : size t = k) :
    StandardMarkingClass X :=
  cls (wordStd hΨ hk (Function.surjInv (framedBraid_surjective k) b) ht)

/-- It is the class for every word with this framed braid. -/
theorem cls_wordStd {k : ℕ} (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (v : FreeGroup (Fin (k - 1) ⊕ Fin k))
    (ht : size t = k) : cls (wordStd hΨ hk v ht) = braidClass hΨ hk (framedBraid k v) ht :=
  (cls_wordStd_eq_iff hΨ hk ht ht).2 ⟨(Function.surjInv_eq (framedBraid_surjective k) _).symm, rfl⟩

/-- Two holes share a half twist or a twist with neighbouring ones only. -/
theorem eq_or_of_blockLetter_eq {k i i' : ℕ} {hi : i + 2 ≤ k} {hi' : i' + 2 ≤ k}
    {a a' : Fin (2 - 1) ⊕ Fin 2} (h : blockLetter hi a = blockLetter hi' a') :
    i = i' ∨ i' = i + 1 ∨ i = i' + 1 := by
  rcases a with a | a <;> rcases a' with a' | a' <;>
    simp [blockLetter] at h <;> omega

/-- **The labels of the letters.** -/
theorem exists_letterLabel (hm : SimpleMoves) (hθ : IsFlat θ) (hS : IsOfType S 0 5 0)
    (hΨ : IsParam X 4 Ψ) (hk : 2 ≤ 4) :
    ∃ (f : FramedBraidGroup 4 → Bracketing Unit → Γ) (l : Fin (4 - 1) ⊕ Fin 4 → FramedBraidGroup 4 → Γ),
      (∀ b {t t'} (ht : size t = 4) (ht' : size t' = 4), t.Rotates t' →
        (f b t)⁻¹ * f b t' = θ (braidClass hΨ hk b ht) (braidClass hΨ hk b ht')) ∧
      ∀ b {t} (ht : size t = 4) {i} (hi : i + 2 ≤ 4), (i, 1, 1) ∈ pieces 0 t → ∀ a,
        (f b t)⁻¹ * l (blockLetter hi a) b * f (b * framedGen 4 (blockLetter hi a)) t =
          θ (braidClass hΨ hk b ht) (braidClass hΨ hk (b * framedGen 4 (blockLetter hi a)) ht) := by
  have hb (b : FramedBraidGroup 4) := hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk
    (Function.surjInv (framedBraid_surjective 4) b))
  choose f hf using fun b => exists_treePotential hθ hS (hb b) hk
  let g (b : FramedBraidGroup 4) (c) {t} (ht : size t = 4) : Γ :=
    f b t * θ (braidClass hΨ hk b ht) (braidClass hΨ hk (b * framedGen 4 c) ht) *
      (f (b * framedGen 4 c) t)⁻¹
  have hw (b : FramedBraidGroup 4) (c) {t} (ht : size t = 4) : cls (wordStd (hb b) hk (of c) ht) =
      braidClass hΨ hk (b * framedGen 4 c) ht := by
    rw [← wordStd_mul hΨ, cls_wordStd, map_mul,
      Function.surjInv_eq (framedBraid_surjective 4), framedBraid, FreeGroup.lift_apply_of]
  let P (c) (t : Bracketing Unit) : Prop :=
    ∃ (i : ℕ) (hi : i + 2 ≤ 4) (a : _), (i, 1, 1) ∈ pieces 0 t ∧ blockLetter hi a = c
  have step (b c) {t t'} (ht : size t = 4) (ht' : size t' = 4) (hr : t.Rotates t') (hP : P c t)
      (hP' : P c t') : g b c ht = g b c ht' := by
    obtain ⟨i, hi, a, hit, ha⟩ := hP
    obtain ⟨i', hi', a', hit', ha'⟩ := hP'
    obtain ⟨s, p, q, r, -, -, -, hA, hB, hx⟩ := exists_pieces_of_rotates hr 0
    have h : IsFlip 4 t t' s p q r := ⟨hr, ht, hA, hB, hx⟩
    have key := h.letter_comm hm hθ hS (hb b) hk hi hi' hit hit' (a := a) (a' := a') (w := of c)
      (by rw [← ha]; rfl) (by rw [← ha']; rfl)
    rw [hw, hw] at key
    have e : θ (braidClass hΨ hk b ht) (braidClass hΨ hk (b * framedGen 4 c) ht) *
        ((f (b * framedGen 4 c) t)⁻¹ * f (b * framedGen 4 c) t') = (f b t)⁻¹ * f b t' *
          θ (braidClass hΨ hk b ht') (braidClass hΨ hk (b * framedGen 4 c) ht') := by
      rw [hf b ht ht' hr, hf (b * framedGen 4 c) ht ht' hr]
      exact key
    have e' := congrArg (fun z => f b t * z * (f (b * framedGen 4 c) t')⁻¹) e
    simpa only [g, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using e'
  have same (b c) {t t'} (ht : size t = 4) (ht' : size t' = 4) {i} (hi : i + 2 ≤ 4) {a}
      (ha : blockLetter hi a = c) (hit : (i, 1, 1) ∈ pieces 0 t) (hit' : (i, 1, 1) ∈ pieces 0 t') :
      g b c ht = g b c ht' := by
    obtain rfl | hr | hr := rotates_of_mem_pieces ht ht' hit hit'
    · rfl
    · exact step b c ht ht' hr ⟨i, hi, a, hit, ha⟩ ⟨i, hi, a, hit', ha⟩
    · exact (step b c ht' ht hr ⟨i, hi, a, hit', ha⟩ ⟨i, hi, a, hit, ha⟩).symm
  have next (b c) {t t'} (ht : size t = 4) (ht' : size t' = 4) {i} (hi : i + 2 ≤ 4)
      (hi' : i + 1 + 2 ≤ 4) {a a'} (ha : blockLetter hi a = c) (ha' : blockLetter hi' a' = c)
      (hit : (i, 1, 1) ∈ pieces 0 t) (hit' : (i + 1, 1, 1) ∈ pieces 0 t') : g b c ht = g b c ht' := by
    obtain ⟨u, u', h⟩ := exists_isFlip hi'
    have hu := (h.mem_iff (i + 1, 1, 1)).2 (.inr (.inl rfl))
    rw [same b c ht h.size_eq hi ha hit h.lower, step b c h.size_eq h.size_eq' h.rotates
      ⟨i, hi, a, h.lower, ha⟩ ⟨i + 1, hi', a', hu, ha'⟩, same b c h.size_eq' ht' hi' ha' hu hit']
  have all (b c) {t t'} (ht : size t = 4) (ht' : size t' = 4) : P c t → P c t' →
      g b c ht = g b c ht' := by
    rintro ⟨i, hi, a, hit, ha⟩ ⟨i', hi', a', hit', ha'⟩
    obtain rfl | rfl | rfl := eq_or_of_blockLetter_eq (ha.trans ha'.symm)
    · exact same b c ht ht' hi ha hit hit'
    · exact next b c ht ht' hi hi' ha ha' hit hit'
    · exact (next b c ht' ht hi' hi ha' ha hit' hit).symm
  classical
  refine ⟨f, fun c b => if h : ∃ t : {t : Bracketing Unit // size t = 4}, P c t.1 then
    g b c h.choose.2 else 1, hf, fun b t ht i hi hit a => ?_⟩
  have hP : P (blockLetter hi a) t := ⟨i, hi, a, hit, rfl⟩
  have h : ∃ t : {t : Bracketing Unit // size t = 4}, P (blockLetter hi a) t.1 := ⟨⟨t, ht⟩, hP⟩
  beta_reduce
  rw [dif_pos h, all b _ h.choose.2 ht h.choose_spec hP]
  simp only [g, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

/-- **Labels on the sphere with five holes** are the differences of a function of the framed braid and
the bracketing. -/
theorem exists_isPotential (hm : SimpleMoves) (hθ : IsFlat θ) (hS : IsOfType S 0 5 0)
    (hΨ : IsParam X 4 Ψ) (hk : 2 ≤ 4) : ∃ F : FramedBraidGroup 4 → Bracketing Unit → Γ,
      IsPotential hΨ hk θ fun v t _ => F (framedBraid 4 v) t := by
  obtain ⟨f, l, hf, hl⟩ := exists_letterLabel hm hθ hS hΨ hk
  have pot (L : FreeGroup (Fin (4 - 1) ⊕ Fin 4) → Γ)
      (hL : ∀ v c, L (v * of c) = L v * l c (framedBraid 4 v)) :
      IsPotential hΨ hk θ fun v t _ => L v * f (framedBraid 4 v) t := by
    refine ⟨fun v t t' ht ht' h => ?_, fun v t ht i hi hit a => ?_⟩
    · rw [cls_wordStd, cls_wordStd, ← hf _ ht ht' h]
      group
    · have e : framedBraid 4 (v * blockWord hi (of a)) =
          framedBraid 4 v * framedGen 4 (blockLetter hi a) := by
        rw [map_mul, blockWord, FreeGroup.map.of, framedBraid, FreeGroup.lift_apply_of]
      rw [cls_wordStd, cls_wordStd, e, ← hl _ ht hi hit a, blockWord, FreeGroup.map.of, hL]
      group
  have hF := pot (fun v => label (framedGen 4) l v 1) fun v c => by
    rw [label_mul, label_of, one_mul]
    rfl
  have rel : ∀ r ∈ framedRelators 4, ∀ p, label (framedGen 4) l r p = 1 := by
    intro r hr p
    obtain ⟨v, rfl⟩ := framedBraid_surjective 4 p
    have rel (w w' : FreeGroup (Fin (4 - 1) ⊕ Fin 4)) (e : framedBraid 4 w = framedBraid 4 w') {t}
        (h : label (framedGen 4) l (v * w) 1 * f (framedBraid 4 (v * w)) t =
          label (framedGen 4) l (v * w') 1 * f (framedBraid 4 (v * w')) t) :
        label (framedGen 4) l (w * w'⁻¹) (framedBraid 4 v) = 1 := by
      rw [map_mul, map_mul, e, mul_left_inj, label_mul, label_mul, mul_right_inj, one_mul] at h
      rw [label_mul, label_inv, mul_inv_eq_one]
      refine h.trans (congrArg _ ?_)
      rw [show FreeGroup.lift (framedGen 4) w = FreeGroup.lift (framedGen 4) w' from e,
        mul_inv_cancel_right]
      rfl
    obtain ⟨s, hs, r', hr', rfl⟩ | ⟨a, b, h⟩ := cases_of_mem_framedRelators hr
    · obtain ⟨u, u', h⟩ := exists_isFlip hs
      have hv := hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk v)
      have h1 := hF.joins_block hm hθ hS h hs r' v
      have h2 := h.joins_relator hθ hv hk hs (framedBraid_eq_one_of_mem hr')
      rw [← wordStd_mul hΨ] at h2
      have e := h1.unique hm hθ hS (h.isMovePiece hv hk)
        (h1.agreeOutside hS (h.agreeOutside_treeStd hv hk).1) h2
      have := rel (blockWord hs r') 1 (framedBraid_eq_one_of_mem hr) (t := u) (by
        rw [mul_one]
        exact (inv_mul_eq_one.1 e).symm)
      rwa [inv_one, mul_one] at this
    · have e := hF.comm hm hθ hS (t := join pair pair) rfl (i := 0) (j := 2) le_rfl (by norm_num)
        (by norm_num) (by simp [pieces, size_join, size_leaf]) (by simp [pieces, size_join, size_leaf])
        (of a) (of b) v
      rw [mul_assoc, mul_assoc] at e
      have hb := framedBraid_eq_one_of_mem hr
      obtain rfl | rfl := h _ _ rfl rfl <;> rw [map_mul, map_inv, mul_inv_eq_one] at hb
      exacts [rel _ _ hb e, rel _ _ hb e.symm]
  obtain ⟨u, hu⟩ := exists_potential (framedBraid_surjective 4)
    (fun w hw => mem_normalClosure_of_framedBraid_eq_one hw)
    (fun r hr => framedBraid_eq_one_of_mem hr) rel
  refine ⟨fun b t => u b * f b t, pot (fun v => u (framedBraid 4 v)) fun v c => ?_⟩
  rw [map_mul, ← hu, framedBraid, FreeGroup.lift_apply_of]

end AdditionalLemmas.Lego
