/-
A cycle of the ends of a splice bounds.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.SelectionLabels
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Splice

/-!
# Regions of a splice

A weight mod 2 of the selected ends, alike at the two ends of each path and with even sum at each
end, is constant along the paths and so gives on both patterns steps that vanish off the
selection, with common jumps at the locus. Distributed over the tetrahedra these steps bound, as
both patterns are acyclic, and the bounding labels can be taken inside the selection, where they
fit along the pieces again. So the spliced pattern is acyclic.

## Main results

* `SmithConjecture.Exchange.Splice.exists_region`: such a weight is the frontier of labels of the
  ends in the tetrahedra that are alike along the paths.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

/-- A value at the ends, alike at the two ends of each path, extends to the walks. -/
theorem exists_walk_weight {ι M : Type*} [Finite ι] [Zero M] {α β : ι → ι}
    (hα : Function.Involutive α) (hne : ∀ x, α x ≠ x) (hβ : Function.Involutive β) (ζ : ι → M)
    (hζ : ∀ X, β X = X → ζ (otherEnd α β X) = ζ X) :
    ∃ W : ι → M, (∀ d, W (α d) = W d) ∧ (∀ d, W (β d) = W d) ∧ ∀ X, β X = X → W X = ζ X := by
  classical
  let On : ι → ι → Prop := fun X d => β X = X ∧ ∃ i, (β ∘ α)^[i] X = d
  have hinj := hβ.injective.comp hα.injective
  have same : ∀ {X X' d}, On X d → On X' d → ζ X = ζ X' := by
    rintro X X' d ⟨hX, i, rfl⟩ ⟨hX', j, e⟩
    obtain ⟨hp, -⟩ := period_end hα hne hβ hX'
    set p := Function.minimalPeriod (β ∘ α) X'
    have h1 : X' = (β ∘ α)^[(p - 1) * j + i] X := by
      rw [Function.iterate_add_apply, ← e, ← Function.iterate_add_apply,
        show (p - 1) * j + j = p * j by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp],
        ((Function.isPeriodicPt_minimalPeriod (β ∘ α) X').mul_const j).eq]
    rcases eq_or_eq_otherEnd hα hne hβ hX (h1 ▸ hX') with e' | e'
    · rw [h1, e']
    · rw [h1, e', hζ X hX]
  have closed : ∀ {X d}, On X d → On X (α d) ∧ On X (β d) := by
    rintro X d ⟨hX, i, rfl⟩
    obtain ⟨hp, -⟩ := period_end hα hne hβ hX
    set p := Function.minimalPeriod (β ∘ α) X
    have back : ∀ (k : ℕ) {y}, (β ∘ α)^[k] y = X → On X y := fun k y hy =>
      ⟨hX, (p - 1) * k, hinj.iterate k (by
        rw [hy, ← Function.iterate_add_apply, show k + (p - 1) * k = p * k by
          rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp],
          ((Function.isPeriodicPt_minimalPeriod (β ∘ α) X).mul_const k).eq])⟩
    exact ⟨back _ (iterate_turn hα hβ hX i).2, back _ (iterate_turn hα hβ hX i).1⟩
  let W : ι → M := fun d => if h : ∃ X, On X d then ζ h.choose else 0
  have inv : ∀ d d', (∀ X, On X d → On X d') → (∀ X, On X d' → On X d) → W d' = W d := by
    intro d d' h₁ h₂
    simp only [W]
    split_ifs with h h' h'
    · exact same h.choose_spec (h₁ _ h'.choose_spec)
    · exact absurd (h.imp fun X => h₂ X) h'
    · exact absurd (h'.imp fun X => h₁ X) h
    · rfl
  refine ⟨W, fun d => inv _ _ (fun X h => (closed h).1) (fun X h => hα d ▸ (closed h).1),
    fun d => inv _ _ (fun X h => (closed h).2) (fun X h => hβ d ▸ (closed h).2), fun X hX => ?_⟩
  have h : ∃ Y, On Y X := ⟨X, hX, 0, rfl⟩
  simp only [W, dif_pos h]
  exact same h.choose_spec ⟨hX, 0, rfl⟩

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {γ : Finset (ArcPair V)} {a b : Finset V × ℤ → ZMod 2}

variable {z : Finset V → End V → ZMod 2}

/-- A weight of the ends alike along the paths is carried to the darts. -/
theorem Splice.exists_dartWeight (h : Splice P t Q s γ a b)
    (hfar : ∀ F (hF : F ∈ K.triangles) e, e ∈ endsOf P a Q b → endEdge e ⊆ F →
      z F (h.farEnd hF e) = z F e) (F : Finset V) :
    ∃ W : Dart V → ZMod 2, ∀ hF : F ∈ K.triangles,
      (∀ d, W (h.piece hF d).1 = W d.1) ∧ (∀ d ∈ dartsIn P a Q b γ F, W (turn d) = W d) ∧
        ∀ e ∈ endsOf P a Q b, endEdge e ⊆ F → W (endDart e) = z F e := by
  classical
  by_cases hF : F ∈ K.triangles
  swap
  · exact ⟨fun _ => 0, fun h' => absurd h' hF⟩
  obtain ⟨hα, hne⟩ := h.piece_spec hF
  have hinj : Function.Injective (endDart (V := V)) :=
    Sum.inl_injective.sumMap Sum.inl_injective
  let ζ : {d // d ∈ dartsIn P a Q b γ F} → ZMod 2 := fun d =>
    if he : ∃ e, endDart e = d.1 then z F he.choose else 0
  have hζ : ∀ {e} (he : e ∈ endsOf P a Q b) (heF : endEdge e ⊆ F),
      ζ (endIn he heF) = z F e := fun {e} he heF => by
    have hex : ∃ e', endDart e' = (endIn (γ := γ) he heF).1 := ⟨e, rfl⟩
    simp only [ζ, dif_pos hex]
    rw [hinj hex.choose_spec]
  obtain ⟨W, hW₁, hW₂, hW₃⟩ := exists_walk_weight hα hne turnIn_turnIn ζ fun X hX => by
    obtain ⟨e, he⟩ := turn_eq_self.1 (congrArg Subtype.val hX)
    obtain ⟨he₁, he₂⟩ := endDart_mem.1 (he.symm ▸ X.2)
    obtain rfl : X = endIn he₁ he₂ := Subtype.ext he.symm
    obtain ⟨hmem, -, -⟩ := h.farEnd_spec hF he₁ he₂
    rw [hζ he₁ he₂, ← hfar F hF e he₁ he₂, ← hζ hmem.1 hmem.2]
    exact congrArg ζ (Subtype.ext (h.endDart_farEnd hF he₁ he₂).symm)
  refine ⟨fun d => if hd : d ∈ dartsIn P a Q b γ F then W ⟨d, hd⟩ else 0, fun _ => ⟨?_, ?_, ?_⟩⟩
  · intro d
    dsimp only
    rw [dif_pos (h.piece hF d).2, dif_pos d.2]
    exact hW₁ d
  · intro d hd
    dsimp only
    rw [dif_pos (turn_mem hd), dif_pos hd]
    exact hW₂ ⟨d, hd⟩
  · intro e he heF
    dsimp only
    rw [dif_pos (endDart_mem.2 ⟨he, heF⟩)]
    refine (hW₃ (endIn he heF) ?_).trans (hζ he heF)
    exact Subtype.ext (turn_eq_self.2 ⟨e, rfl⟩)

/-- **Cycles of a splice bound.** A weight of the selected ends, alike at both ends of each path
and with even sum at each end, is the frontier of labels alike along the paths. -/
theorem Splice.exists_region (h : Splice P t Q s γ a b)
    (hrim : (∀ c ∈ γ, ¬ K.IsBoundaryTriangle c.1) →
      (∀ F x, P.IsIncidence F x → K.IsBoundaryTriangle F → a x = 1) ∧
        ∀ F x, Q.IsIncidence F x → K.IsBoundaryTriangle F → b x = 0)
    (hQ : ∃ F x, Q.IsIncidence F x ∧ K.IsBoundaryTriangle F)
    (hoff : ∀ F e, ¬ (F ∈ K.triangles ∧ e ∈ endsOf P a Q b ∧ endEdge e ⊆ F) → z F e = 0)
    (hfar : ∀ F (hF : F ∈ K.triangles) e, e ∈ endsOf P a Q b → endEdge e ⊆ F →
      z F (h.farEnd hF e) = z F e)
    (hcyc : ∀ e ∈ endsOf P a Q b, ∑ F ∈ K.trianglesAt (endEdge e), z F e = 0) :
    ∃ X : Finset V → End V → ZMod 2,
      (∀ T e, ¬ (T ∈ K.tets ∧ e ∈ endsOf P a Q b ∧ endEdge e ⊆ T) → X T e = 0) ∧
      (∀ T ∈ K.tets, ∀ F (hF : F ∈ K.triangles), F ⊆ T → ∀ e ∈ endsOf P a Q b, endEdge e ⊆ F →
        X T (h.farEnd hF e) = X T e) ∧
      ∀ F e, F ∈ K.triangles → e ∈ endsOf P a Q b → endEdge e ⊆ F →
        ∑ T ∈ K.tetsAt F, X T e = z F e := by
  classical
  have hS := h.setting
  have hγ := h.locus
  have hS' := hS.symm
  have hγ' := hS.isLocus_flip hγ
  have two : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  have hmem : ∀ {c}, c ∈ γ.image flipPair ↔ flipPair c ∈ γ := fun {c} =>
    ⟨fun hc => by obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc; exact hd,
      fun hc => Finset.mem_image.2 ⟨_, hc, rfl⟩⟩
  choose W hW using h.exists_dartWeight hfar
  let ζ : ArcPair V → ZMod 2 := fun c => jumpOf γ c * W c.1 (Sum.inl (Sum.inr c))
  -- the two steps of the weight
  obtain ⟨hstepP, hzeroP⟩ := h.left.weight_facts hS hγ.isMateClosed.subset
    (W := fun F n => W F (Sum.inl n)) (z := fun F x => z F (Sum.inl x)) (ζ := ζ)
    (fun F hF n hn => (hW F hF).1 ⟨Sum.inl n, Finset.inl_mem_disjSum.2 hn⟩)
    (fun F x hx => by
      rcases two (a x) with e | e
      · rw [hoff F _ fun he => by simp [endsOf, e] at he, weightEnd, e, zero_mul]
      · rw [weightEnd, e, one_mul]
        exact ((hW F hx.1).2.2 (Sum.inl x)
          (Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨hx.2.1, e⟩)) hx.2.2).symm)
    fun c _ => rfl
  obtain ⟨hstepQ, hzeroQ⟩ := h.right.weight_facts hS' hγ'.isMateClosed.subset
    (W := fun F n => W F (Sum.inr n)) (z := fun F x => z F (Sum.inr x))
    (ζ := fun d => ζ (flipPair d))
    (fun F hF n hn => (hW F hF).1 ⟨Sum.inr n, Finset.inr_mem_disjSum.2 hn⟩)
    (fun F x hx => by
      rcases two (b x) with e | e
      · rw [hoff F _ fun he => by simp [endsOf, e] at he, weightEnd, e, zero_mul]
      · rw [weightEnd, e, one_mul]
        exact ((hW F hx.1).2.2 (Sum.inr x)
          (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨hx.2.1, e⟩)) hx.2.2).symm)
    fun d hd => by
      simp only [ζ, weightJump, jumpOf, hmem]
      split_ifs with hdγ
      · have e := (hW d.1 (mem_crossings.1 hd).1.1).2.1 (Sum.inl (Sum.inr (flipPair d)))
          (Finset.inl_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨hdγ, rfl⟩)))
        simp only [turn, flipPair_flipPair] at e
        rw [one_mul, one_mul, e]
        rfl
      · simp
  have hcycP : ∀ x ∈ P.pts, ∑ F ∈ K.trianglesAt x.1, z F (Sum.inl x) = 0 := fun x hx => by
    rcases two (a x) with e | e
    · exact Finset.sum_eq_zero fun F _ => hoff F _ fun he => by simp [endsOf, e] at he
    · exact hcyc (Sum.inl x) (Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨hx, e⟩))
  have hcycQ : ∀ x ∈ Q.pts, ∑ F ∈ K.trianglesAt x.1, z F (Sum.inr x) = 0 := fun x hx => by
    rcases two (b x) with e | e
    · exact Finset.sum_eq_zero fun F _ => hoff F _ fun he => by simp [endsOf, e] at he
    · exact hcyc (Sum.inr x) (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨hx, e⟩))
  have hoffP : ∀ F x, P.IsIncidence F x → z F (Sum.inl x) * (1 + a x) = 0 := fun F x _ => by
    rcases two (a x) with e | e
    · rw [hoff F _ fun he => by simp [endsOf, e] at he, zero_mul]
    · rw [e, CharTwo.add_self_eq_zero, mul_zero]
  have hoffQ : ∀ F x, Q.IsIncidence F x → z F (Sum.inr x) * (1 + b x) = 0 := fun F x _ => by
    rcases two (b x) with e | e
    · rw [hoff F _ fun he => by simp [endsOf, e] at he, zero_mul]
    · rw [e, CharTwo.add_self_eq_zero, mul_zero]
  -- the jumps in the tetrahedra
  have hζsum : ∑ c ∈ γ, ζ c = 0 := by
    rw [Finset.sum_subset hγ.isMateClosed.subset fun c _ hc => by simp [ζ, jumpOf, hc]]
    exact sum_jumps_eq_zero hstepP hcycP
  obtain ⟨M₀, hM₀, hM₀γ, hM₀ζ⟩ := hγ.exists_edges hS ζ hζsum
  have hMζ₀ : ∀ c ∈ crossings P t Q s, ∑ T ∈ K.tetsAt c.1, M₀ T c = ζ c := fun c _ => by
    by_cases hcγ : c ∈ γ
    · exact hM₀ζ c hcγ
    · simp [hM₀γ _ c hcγ, ζ, jumpOf, hcγ]
  -- the first pattern, shifted into the selection
  obtain ⟨M, X, hM, hMγ, hMζ, hX, hfr, hoffX⟩ :
      ∃ (M : Finset V → ArcPair V → ZMod 2) (X : Finset V → Finset V × ℤ → ZMod 2),
        (∀ T ∈ K.tets, ∀ c ∈ crossings P t Q s, c.1 ⊆ T → M T (mate P t Q s T c) = M T c) ∧
        (∀ T c, c ∉ γ → M T c = 0) ∧
        (∀ c ∈ crossings P t Q s, ∑ T ∈ K.tetsAt c.1, M T c = ζ c) ∧
        (∀ T ∈ K.tets, ∀ F y, (F, y) ∈ P.arcs → F ⊆ T →
          X T (P.partner F y) = X T y + ∑ d ∈ onChord P t Q s F y, M T d) ∧
        (∀ F x, P.IsIncidence F x → ∑ T ∈ K.tetsAt F, X T x = z F (Sum.inl x)) ∧
        ∀ T ∈ K.tets, (∀ x ∈ P.ptsIn T, X T x * (1 + a x) = 0) ∧
          ∀ c ∈ crossings P t Q s, c.1 ⊆ T →
            before P t Q s (X T) (M T) c * (1 + before P t Q s a (jumpOf γ) c) = 0 := by
    obtain ⟨X, hX, hfr⟩ := hS.exists_fill hM₀ hMζ₀ hstepP hcycP
    obtain ⟨κ, hκ, hκb⟩ := hS.exists_side_const hγ h.left hzeroP hM₀ hMζ₀ hX hfr
    have hsel := hS.eq_zero_off_selection hγ h.left hoffP hX hfr hM₀γ hκ
    refine ⟨fun T c => M₀ T c + κ * jumpOf γ c, fun T x => X T x + κ * (1 + a x),
      fun T hT c hc hcT => by
        simp only [hM₀ T hT c hc hcT, hS.jumpOf_mate hγ.isMateClosed hT hc hcT],
      fun T c hc => by simp [hM₀γ T c hc, jumpOf, hc], fun c hc => ?_, fun T hT F y hy hFT => ?_,
      fun F x hi => ?_, fun T hT => ⟨fun x hx => ?_, fun c hc hcT => ?_⟩⟩
    · rw [Finset.sum_add_distrib, hMζ₀ c hc, Finset.sum_const]
      by_cases hcγ : c ∈ γ
      swap
      · simp [jumpOf, hcγ]
      rcases two κ with e | e
      · simp [e]
      · rw [hS.isPseudoManifold.card_tetsAt_eq (mem_crossings.1 hc).1.1 (hκb e c hcγ), two_nsmul,
          CharTwo.add_self_eq_zero, add_zero]
    · simp only [hX T hT F y hy hFT, h.left F y hy, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · rw [Finset.sum_add_distrib, hfr F x hi, Finset.sum_const]
      rcases two κ with e | e
      · simp [e]
      by_cases hb : K.IsBoundaryTriangle F
      · simp [(hrim (hκb e)).1 F x hi hb, CharTwo.add_self_eq_zero]
      · rw [hS.isPseudoManifold.card_tetsAt_eq hi.1 hb, two_nsmul, CharTwo.add_self_eq_zero,
          add_zero]
    · have e := (hsel T hT).1 x hx
      have solve : ∀ p k q : ZMod 2, (p + k) * (1 + q) = 0 →
          (p + k * (1 + q)) * (1 + q) = 0 := by decide
      exact solve _ _ _ e
    · have e := (hsel T hT).2 c hc hcT
      have hlin : before P t Q s (fun x => X T x + κ * (1 + a x))
          (fun d => M₀ T d + κ * jumpOf γ d) c = before P t Q s (X T) (M₀ T) c +
            κ * (1 + before P t Q s a (jumpOf γ) c) := by
        simp only [before, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hlin]
      have solve : ∀ p k q : ZMod 2, (p + k) * (1 + q) = 0 →
          (p + k * (1 + q)) * (1 + q) = 0 := by decide
      exact solve _ _ _ e
  -- the second pattern follows
  let M' : Finset V → ArcPair V → ZMod 2 := fun T d => M T (flipPair d)
  have hM' : ∀ T ∈ K.tets, ∀ d ∈ crossings Q s P t, d.1 ⊆ T →
      M' T (mate Q s P t T d) = M' T d := by
    intro T hT d hd hdT
    have hc : flipPair d ∈ crossings P t Q s := hS'.flipPair_mem_crossings.2 hd
    have e := hS.mate_flip hT hc hdT
    rw [flipPair_flipPair] at e
    simp only [M', e, flipPair_flipPair]
    exact hM T hT _ hc hdT
  have hMγ' : ∀ T d, d ∉ γ.image flipPair → M' T d = 0 := fun T d hd =>
    hMγ T _ fun hc => hd (hmem.2 hc)
  have hMζ' : ∀ d ∈ crossings Q s P t, ∑ T ∈ K.tetsAt d.1, M' T d = ζ (flipPair d) :=
    fun d hd => hMζ (flipPair d) (hS'.flipPair_mem_crossings.2 hd)
  obtain ⟨Y, hY, hfrY⟩ := hS'.exists_fill hM' hMζ' hstepQ hcycQ
  obtain ⟨κ, hκ, hκb⟩ := hS'.exists_side_const hγ' h.right hzeroQ hM' hMζ' hY hfrY
  have hsel := hS'.eq_zero_off_selection hγ' h.right hoffQ hY hfrY hMγ' hκ
  obtain rfl : κ = 0 := (two κ).resolve_right fun e => by
    have hnb : ∀ c ∈ γ, ¬ K.IsBoundaryTriangle c.1 := fun c hc =>
      hκb e (flipPair c) (Finset.mem_image_of_mem _ hc)
    obtain ⟨F, x, hi, hb⟩ := hQ
    obtain ⟨T, hT⟩ := Finset.card_eq_one.1 hb.2
    obtain ⟨hT', hFT⟩ := Finset.mem_filter.1 (show T ∈ K.tetsAt F by simp [hT])
    have e₁ := (hsel T hT').1 x (Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFT⟩)
    have e₂ := hfrY F x hi
    rw [hT, Finset.sum_singleton] at e₂
    have e₃ := hoffQ F x hi
    rw [(hrim hnb).2 F x hi hb, add_zero, mul_one] at e₁ e₃
    rw [e₂, e₃, e, zero_add] at e₁
    exact one_ne_zero e₁
  simp only [add_zero] at hsel
  refine ⟨fun T e => if T ∈ K.tets ∧ e ∈ endsOf P a Q b ∧ endEdge e ⊆ T then
      Sum.elim (X T) (Y T) e else 0, fun T e he => if_neg he, fun T hT F hF hFT e he heF => ?_,
    fun F e hF he heF => ?_⟩
  · obtain ⟨hmem', -, -⟩ := h.farEnd_spec hF he heF
    dsimp only
    rw [if_pos ⟨hT, hmem'.1, hmem'.2.trans hFT⟩, if_pos ⟨hT, he, heF.trans hFT⟩]
    let U : Dart V → ZMod 2 := Sum.elim (Sum.elim (X T) (M T)) (Sum.elim (Y T) (M' T))
    have hU : ∀ v : End V, U (endDart v) = Sum.elim (X T) (Y T) v := by rintro (v | v) <;> rfl
    rw [← hU, ← hU]
    refine h.walk_invariant hF U ?_ ?_ he heF
    · rintro ⟨n | n, hd⟩
      · exact h.left.label_pieceEnd hS hγ.isMateClosed.subset hF hFT (hX T hT) (hMγ T)
          (hoffX T hT) (Finset.inl_mem_disjSum.1 hd)
      · exact h.right.label_pieceEnd hS' hγ'.isMateClosed.subset hF hFT (hY T hT) (hMγ' T)
          (hsel T hT) (Finset.inr_mem_disjSum.1 hd)
    · rintro ((x | c) | (x | c)) - <;> rfl
  · rw [Finset.sum_congr rfl fun T hT => if_pos ⟨(Finset.mem_filter.1 hT).1, he,
      heF.trans (Finset.mem_filter.1 hT).2⟩]
    rcases e with x | x
    · exact hfr F x ⟨hF, (Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 he)).1, heF⟩
    · exact hfrY F x ⟨hF, (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 he)).1, heF⟩

end SmithConjecture.Exchange
