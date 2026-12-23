/-
A picture of the stairs with the upper layer pushed outward.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Stripped.Marks
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Stripped.PushOut

/-!
# The upper layer pushed outward

A push across cut off to the depths of the upper layer and to some times carries a picture of the
stairs in a diagram to one in a diagram of the same value, in which the lines of the upper layer at
these times are beyond given places.

## Main results

* `FurtherProofs.Orbifold.exists_pushedStairs`: the pushed picture.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {g : ℕ} {T : C}
  {sl : Fin g → C} {coupon : RegionIndex g → Bool → Arrow C}

/-- **The upper layer is pushed outward over the times `Z`**, beyond `v₁` and `u₁`; nothing moves
off the times `W` and between `L'` and `L`, nor does the lower layer. -/
theorem exists_pushedStairs {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {A : Boundary C}
    (hA : A.IsCentred) (E : Diagram A A) {F : Figure C} (hE : E.figure = F)
    (P : StairPicture F T sl coupon) {L' L u₀ v₀ u₁ v₁ : ℝ}
    (hrange : ∀ s, L' ≤ P.place s - P.gap ∧ P.place s + P.gap ≤ L) (hv : 0 < v₁) (hv' : v₁ ≤ v₀)
    (hL' : v₀ < L') (hLL : L' ≤ L) (hu : L < u₀) (hu' : u₀ ≤ u₁) (h1 : u₁ < 1)
    {W Z : Set ℝ} (hW : IsCompact W) (hW1 : W ⊆ Ioo 0 1) (hZ : IsClosed Z) (hZW : Z ⊆ interior W)
    (hapex : ∀ h, ∀ t ∈ Icc (0 : ℝ) 1, (P.apex h 1 t).2.2 ∈ Z ∨ (P.apex h 1 t).2.2 ∉ W) :
    ∃ E' : Diagram A A, E'.presentedVal hθ hA hA = E.presentedVal hθ hA hA ∧
      ∃ (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Fn : Fin 2 → ℝ → ℝ → ℝ) (_ : P.IsKeptBy G Fn L' L),
        E'.figure = F.map G ∧ (∀ y : ℝ × ℝ × ℝ, y.2.2 ∉ W → G y = y) ∧
        (∀ y : ℝ × ℝ × ℝ, y.2.1 ∈ Icc L' L → G y = y) ∧ (∀ y ∈ P.layerMarks 0, G y = y) ∧
        ∀ y ∈ P.layerMarks 1,
          (u₁ < y.2.1 ∨ (y.2.2 ∈ Z ∧ u₀ ≤ y.2.1) → u₁ < (G y).2.1) ∧
            (y.2.1 < v₁ ∨ (y.2.2 ∈ Z ∧ y.2.1 ≤ v₀) → (G y).2.1 < v₁) := by
  obtain ⟨f, hf, hf', hfid, hf0, hfu, hfv⟩ := exists_pushMap hv hv' hL' hLL hu hu' h1
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ := exists_contDiff_one_nhds_of_subset_interior hZ hZW
  obtain ⟨κ, hκ, hκ01, hκ1, hκ0⟩ := exists_contDiff_one_nhds_of_subset_interior
    (s := Icc (2 / 5 : ℝ) (15 / 32)) (t := Icc (3 / 8 : ℝ) (31 / 64)) isClosed_Icc
    (by rw [interior_Icc]; exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨G, K, hG, hKc, hK, hG0, hGid, hGinj, hGdet, hGh, hG1, hGd⟩ :=
    exists_pushMotion hf hf' hf0 hκ hκ01 (D := Icc (3 / 8 : ℝ) (31 / 64)) isCompact_Icc
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) hκ0 hχ hχ01 hW hW1 hχ0
  have hs : ContDiff ℝ ∞ (G 1) := hG.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨E', -, hfig, hval⟩ := exists_motionShape hθ hA hA E hG hKc hK hG0 hGid hGinj hGdet
    fun c q hq => by
      rw [fderiv_height hs (hGh 1)]
      exact E.plaque_upward c q hq
  have hmono : StrictMono f := strictMono_of_deriv_pos hf'
  -- the depth of a line, and its place
  have hdepth : ∀ i, ∀ y ∈ P.layerMarks i,
      layerSide i * (1 / 2 - y.1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∨ y.2.1 ∈ Ioo L' L := by
    intro i y hy
    simp only [StairPicture.layerMarks, mem_union, mem_iUnion, mem_image] at hy
    rcases hy with (⟨r, z, hz, rfl⟩ | ⟨h, m, hm, z, hz, rfl⟩) | (⟨h, x, rfl, k, t, ht, rfl⟩ |
      ⟨h, t, ht, rfl⟩)
    · exact .inl (P.side_depth i r z hz)
    · exact .inl ((P.runner_crosses h i m hm).2 z hz).1
    · obtain ⟨m, hm⟩ := StairPicture.exists_orderIndex x
      by_cases hg : P.gap ≤ |(P.corner h x k t).2.1 - P.place (.inl x)|
      · exact .inl (((P.corner_shape h x m hm).2.2.2.2 k t ht).2.2.2.1 hg)
      · obtain ⟨h₁, h₂⟩ := abs_lt.1 (not_le.1 hg)
        exact .inr ⟨by linarith [(hrange (.inl x)).1], by linarith [(hrange (.inl x)).2]⟩
    · exact .inl ((P.apex_shape h i).2.2.1 t ht).2.2.1
  have hrest : ∀ w ∈ Ioo L' L, f w = w ∧ deriv f w = 1 := fun w hw => by
    have : f =ᶠ[𝓝 w] id := by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with x hx using hfid x (Ioo_subset_Icc_self hx)
    exact ⟨this.eq_of_nhds, by rw [this.deriv_eq, deriv_id]⟩
  have hκ₁ : ∀ y ∈ P.layerMarks 1,
      (κ y.1 = 1 ∧ deriv κ y.1 = 0) ∨ y.2.1 ∈ Ioo L' L := fun y hy => by
    rcases hdepth 1 y hy with h | h
    · simp only [layerSide, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, mem_Icc] at h
      have hd : κ =ᶠ[𝓝 y.1] fun _ => 1 :=
        nhds_le_nhdsSet (show y.1 ∈ Icc (2 / 5 : ℝ) (15 / 32) from ⟨by linarith, by linarith⟩) hκ1
      exact .inl ⟨hd.eq_of_nhds, by rw [hd.deriv_eq, deriv_const]⟩
    · exact .inr h
  have hκ₀ : ∀ y ∈ P.layerMarks 0,
      (κ y.1 = 0 ∧ deriv κ y.1 = 0) ∨ y.2.1 ∈ Ioo L' L := fun y hy => by
    rcases hdepth 0 y hy with h | h
    · simp only [layerSide, Matrix.cons_val_zero, neg_mul, one_mul, mem_Icc] at h
      have hd : κ =ᶠ[𝓝 y.1] fun _ => 0 := eventually_of_mem
        (isClosed_Icc.isOpen_compl.mem_nhds fun h' : y.1 ∈ Icc (3 / 8 : ℝ) (31 / 64) => by
          linarith [h'.2]) hκ0
      exact .inl ⟨hd.eq_of_nhds, by rw [hd.deriv_eq, deriv_const]⟩
    · exact .inr h
  -- the derivative on the lines
  have hvanish : ∀ i, ∀ y ∈ P.layerMarks i, deriv κ y.1 * (f y.2.1 - y.2.1) = 0 := fun i y hy => by
    have : deriv κ y.1 = 0 ∨ f y.2.1 = y.2.1 := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact (hκ₀ y hy).imp (·.2) (fun h => (hrest _ h).1)
      · exact (hκ₁ y hy).imp (·.2) (fun h => (hrest _ h).1)
    rcases this with h | h <;> simp [h]
  have hpos : ∀ y : ℝ × ℝ × ℝ, 0 < 1 + κ y.1 * χ y.2.2 * (deriv f y.2.1 - 1) := fun y => by
    obtain ⟨h₁, h₂⟩ := hκ01 y.1
    obtain ⟨h₃, h₄⟩ := hχ01 y.2.2
    have := hf' y.2.1
    have hw : κ y.1 * χ y.2.2 ≤ 1 := mul_le_one₀ h₂ h₃ h₄
    rcases hw.eq_or_lt with h | h
    · rw [h]; linarith
    · nlinarith [mul_nonneg h₁ h₃]
  have hview : ∀ i, ∀ y ∈ P.layerMarks i, KeepsViewer (fderiv ℝ (G 1) y) := fun i y hy => by
    have hp := hpos y
    refine ⟨?_, ?_, (injective_iff_map_eq_zero _).2 fun v hv0 => ?_⟩
    · rw [hGd]
      refine Prod.ext ?_ rfl
      simp only [mul_zero, add_zero, zero_add, mul_one, Prod.fst_zero]
      rw [mul_right_comm, hvanish i y hy, zero_mul]
    · rw [hGd]
      exact one_pos
    · rw [hGd, Prod.mk_eq_zero, Prod.mk_eq_zero] at hv0
      obtain ⟨e₁, e₂, e₃⟩ := hv0
      rw [e₁, e₃] at e₂
      simp only [mul_zero, add_zero, zero_mul, mul_eq_zero, hp.ne', false_or] at e₂
      exact Prod.ext e₁ (Prod.ext e₂ e₃)
  set Fn : Fin 2 → ℝ → ℝ → ℝ := fun i z w => if i = 1 then w + χ z * (f w - w) else w with hFn
  have hmark : ∀ y ∈ P.layerMarks 1, (G 1 y).2.1 = y.2.1 + χ y.2.2 * (f y.2.1 - y.2.1) :=
    fun y hy => by
      rw [hG1]
      rcases hκ₁ y hy with ⟨h, -⟩ | h
      · simp [h]
      · simp [(hrest _ h).1]
  have hzero : ∀ y ∈ P.layerMarks 0, G 1 y = y := fun y hy => by
    rw [hG1]
    rcases hκ₀ y hy with ⟨h, -⟩ | h
    · simp [h]
    · simp [(hrest _ h).1]
  have hoff : ∀ y : ℝ × ℝ × ℝ, y.2.2 ∉ W → G 1 y = y := fun y hy => by simp [hG1, hχ0 _ hy]
  have hkept : P.IsKeptBy (G 1) Fn L' L :=
    { smooth := hs
      height := hGh 1
      mark := fun i y hy => by
        refine ⟨by rw [hG1], ?_, hview i y hy⟩
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · simp [Fn, hzero y hy]
        · simpa [Fn] using hmark y hy
      mono := fun i z => by
        by_cases hi : i = 1
        · refine strictMono_of_hasDerivAt_pos (f' := fun w => 1 + χ z * (deriv f w - 1))
            (fun w => by
              simp only [Fn, hi, if_true]
              exact (hasDerivAt_id' w).add
                ((((hf.differentiable (by simp)) w).hasDerivAt.sub
                  (hasDerivAt_id' w)).const_mul _)) fun w => ?_
          obtain ⟨h₁, h₂⟩ := hχ01 z
          rcases h₂.eq_or_lt with h | h
          · rw [h]; linarith [hf' w]
          · nlinarith [mul_nonneg h₁ (hf' w).le]
        · exact fun a b hab => by simpa [Fn, hi] using hab
      rests := fun i z w hw => by simp [Fn, hfid w hw]
      range := hrange
      fixed := fun y _ hy => by
        filter_upwards [(isOpen_Ioo.preimage continuous_snd.fst).mem_nhds hy] with x hx
        simp [hG1, (hrest _ hx).1]
      apex := fun h i t ht => by
        have hy : P.apex h i t ∈ P.layerMarks i := StairPicture.apex_mem_layerMarks ht
        have hp := mul_pos (hpos (P.apex h i t)) ((P.apex_shape h i).2.2.1 t ht).1
        rw [hGd]
        have e : κ (P.apex h i t).1 * deriv χ (P.apex h i t).2.2 * (f (P.apex h i t).2.1 -
            (P.apex h i t).2.1) = 0 := by
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · rcases hκ₀ _ hy with ⟨h', -⟩ | h'
            · simp [h']
            · simp [(hrest _ h').1]
          · have hd : deriv χ (P.apex h 1 t).2.2 = 0 := by
              rcases hapex h t ht with h' | h'
              · have he : χ =ᶠ[𝓝 (P.apex h 1 t).2.2] fun _ => 1 := nhds_le_nhdsSet h' hχ1
                rw [he.deriv_eq, deriv_const]
              · have he : χ =ᶠ[𝓝 (P.apex h 1 t).2.2] fun _ => 0 :=
                  eventually_of_mem (hW.isClosed.isOpen_compl.mem_nhds h') hχ0
                rw [he.deriv_eq, deriv_const]
            simp [hd]
        rw [show ∀ a b c d₁ d₂ u w : ℝ, (a * b * u + c * d₁ * w) * d₂ =
          b * u * (a * d₂) + w * (c * d₁ * d₂) from fun _ _ _ _ _ _ _ => by ring,
          hvanish i _ hy, e, mul_zero, mul_zero, add_zero, add_zero]
        exact hp }
  refine ⟨E', hval, G 1, Fn, hkept, hE ▸ hfig, hoff, fun y hy => ?_, hzero, fun y hy => ?_⟩
  · simp [hG1, hfid _ hy]
  · rw [hmark y hy]
    obtain ⟨h₁, h₂⟩ := hχ01 y.2.2
    constructor
    · rintro (h | ⟨hz, h⟩)
      · have := hmono.monotone (show u₀ ≤ y.2.1 by linarith)
        nlinarith [mul_nonneg h₁ (show (0 : ℝ) ≤ f y.2.1 - u₁ by linarith),
          mul_nonneg (sub_nonneg.2 h₂) (show (0 : ℝ) ≤ y.2.1 - u₁ by linarith)]
      · rw [hχ1.self_of_nhdsSet _ hz]
        linarith [hmono.monotone h]
    · rintro (h | ⟨hz, h⟩)
      · have := hmono.monotone (show y.2.1 ≤ v₀ by linarith)
        nlinarith [mul_nonneg h₁ (show (0 : ℝ) ≤ v₁ - f y.2.1 by linarith),
          mul_nonneg (sub_nonneg.2 h₂) (show (0 : ℝ) ≤ v₁ - y.2.1 by linarith)]
      · rw [hχ1.self_of_nhdsSet _ hz]
        linarith [hmono.monotone h]

end FurtherProofs.Orbifold

end
