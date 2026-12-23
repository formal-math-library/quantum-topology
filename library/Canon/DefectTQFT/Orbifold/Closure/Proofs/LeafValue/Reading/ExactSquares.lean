/-
A diagram of a leaf with prescribed parameters on some of its coupons.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BlockBoundary
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SeamInverse
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.Turned

/-!
# Prescribed squares on the coupons of a leaf

A figure of the slab that makes, with the lines over the slots, a diagram at the seam still does
so when some of its coupons get other parameters: smooth immersed squares that descend in time and
are the same coupons.

## Main definitions

* `FurtherProofs.Orbifold.exactSquares`: coupons with the prescribed parameters where these fit.

## Main results

* `FurtherProofs.Orbifold.exists_exactDiagram`: the diagram with these coupons.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] {ι : Type}

open Classical in
/-- A coupon with the parameters of the first of the squares `f` that is the same coupon. -/
def exactSquare (f : ι → ℝ × ℝ → ℝ × ℝ × ℝ) (w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C) :
    (unitSquare → ℝ × ℝ × ℝ) × Arrow C :=
  if h : ∃ i, IsSameCoupon (unitSquare.domRestrict (f i)) w.1 then
    (unitSquare.domRestrict (f h.choose), w.2) else w

/-- **Coupons with prescribed parameters** where these fit. -/
def exactSquares (f : ι → ℝ × ℝ → ℝ × ℝ × ℝ) (F : Figure C) : Figure C :=
  (F.1, exactSquare f '' F.2)

/-- An exact square is the same coupon. -/
theorem exactSquare_same (f : ι → ℝ × ℝ → ℝ × ℝ × ℝ) (w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C) :
    (exactSquare f w).2 = w.2 ∧ IsSameCoupon (exactSquare f w).1 w.1 := by
  by_cases h : ∃ i, IsSameCoupon (unitSquare.domRestrict (f i)) w.1
  · rw [exactSquare, dif_pos h]
    exact ⟨rfl, h.choose_spec⟩
  · rw [exactSquare, dif_neg h]
    exact ⟨rfl, IsSameCoupon.refl _⟩

/-- A coupon that is one of the squares, these being apart, gets exactly its parameters. -/
theorem exactSquare_eq {f : ι → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ i j, range (unitSquare.domRestrict (f i)) = range (unitSquare.domRestrict (f j)) →
      i = j)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} {i : ι}
    (hi : IsSameCoupon (unitSquare.domRestrict (f i)) w.1) :
    exactSquare f w = (unitSquare.domRestrict (f i), w.2) := by
  have h : ∃ i, IsSameCoupon (unitSquare.domRestrict (f i)) w.1 := ⟨i, hi⟩
  rw [exactSquare, dif_pos h,
    hf _ _ ((h.choose_spec.range_eq.symm.trans hi.range_eq) : _ = _)]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **The diagram with prescribed squares**: the squares are smooth, immersed and descending in
time. -/
theorem exists_exactDiagram {g : ℕ} {w₀ : List (Fin (g + 2 - 1) × Bool)} {s₀ : BookShears w₀}
    {slack : ℝ} {C₀ : BookChoices s₀ slack} (E₀ : BookScene C₀) {t₀ : ℝ} (ht₀ : t₀ < E₀.margin)
    {f : ι → ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hf' : ∀ i, ∀ q ∈ unitSquare,
      Function.Injective (fderiv ℝ (f i) q) ∧ (fderiv ℝ (f i) q (0, 1)).2.2 < 0)
    {X : C} {sl : Fin g → C} {F₀ : Figure C}
    (D₀ : Diagram (blockBoundary X sl) (blockBoundary X sl))
    (hD₀ : D₀.figure = F₀.map (seamBox E₀ t₀) ⊔ blockSlots sl) :
    ∃ D : Diagram (blockBoundary X sl) (blockBoundary X sl),
      D.figure = (exactSquares f F₀).map (seamBox E₀ t₀) ⊔ blockSlots sl := by
  classical
  obtain ⟨-, S, -, hS, -⟩ := exists_seamCoordinates E₀ ht₀
  set Ψ := seamBox E₀ t₀
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_seamBox E₀ t₀
  have hΨi : Function.Injective Ψ := fun p q e => by rw [← hS p, ← hS q, e]
  -- the coupons of the diagram
  have hslots : (blockSlots sl).2 = ∅ := by
    simp [blockSlots, Prod.snd_iSup, curveFigureOn, iSup_eq_iUnion]
  have hD₂ : (fun w => (Ψ ∘ w.1, w.2)) '' F₀.2 = range fun c =>
      (unitSquare.domRestrict (D₀.plaque c), Arrow.mk (D₀.colouring.coupon c)) := by
    have h := congrArg Prod.snd hD₀
    simp only [Prod.snd_sup, hslots, sup_eq_union, union_empty] at h
    exact h.symm
  have hc : ∀ c, ∃ w ∈ F₀.2,
      (Ψ ∘ w.1, w.2) = (unitSquare.domRestrict (D₀.plaque c), Arrow.mk (D₀.colouring.coupon c)) :=
    fun c => hD₂.symm.subset (mem_range_self c)
  choose wc hwc hwce using hc
  let κ : Fin D₀.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ := fun c =>
    if h : ∃ i, IsSameCoupon (unitSquare.domRestrict (f i)) (wc c).1 then fun q => Ψ (f h.choose q)
    else D₀.plaque c
  have hκe : ∀ c, unitSquare.domRestrict (κ c) = Ψ ∘ (exactSquare f (wc c)).1 := fun c => by
    by_cases h : ∃ i, IsSameCoupon (unitSquare.domRestrict (f i)) (wc c).1
    · simp only [κ, exactSquare, dif_pos h]
      rfl
    · simp only [κ, exactSquare, dif_neg h]
      exact (congrArg Prod.fst (hwce c)).symm
  have hκC : ∀ c, ContDiff ℝ ∞ (κ c) := fun c => by
    simp only [κ]
    split
    · exact hΨ.comp (hf _)
    · exact D₀.plaque_contDiff c
  have hκd : ∀ c, ∀ q ∈ unitSquare,
      Function.Injective (fderiv ℝ (κ c) q) ∧ 0 < (fderiv ℝ (κ c) q (0, 1)).2.2 := fun c q hq => by
    simp only [κ]
    split
    · rename_i h
      obtain ⟨hi, hn⟩ := hf' h.choose q hq
      have hd : HasFDerivAt (fun q => Ψ (f h.choose q))
          ((fderiv ℝ Ψ (f h.choose q)).comp (fderiv ℝ (f h.choose) q)) q :=
        (hΨ.differentiable (by simp) _).hasFDerivAt.comp q
          ((hf _).differentiable (by simp) q).hasFDerivAt
      rw [hd.fderiv]
      refine ⟨(DefectTQFT.TetraSystem.injective_of_det3_ne_zero _
        (det3_seamBox_neg E₀ ht₀ _).ne).comp hi, ?_⟩
      have ht : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (Ψ p).2.2)
          ((E₀.margin - t₀)⁻¹ • -((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (f h.choose q) := by
        simp only [Ψ, seamBox, div_eq_mul_inv]
        exact (hasFDerivAt_snd.snd.const_sub E₀.margin).mul_const _
      have e := (hΨ.differentiable (by simp) (f h.choose q)).hasFDerivAt.snd.snd.unique ht
      rw [ContinuousLinearMap.comp_apply]
      have e' := DFunLike.congr_fun e (fderiv ℝ (f h.choose) q (0, 1))
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        smul_apply, neg_apply, smul_eq_mul] at e'
      rw [e']
      exact mul_pos (inv_pos.2 (sub_pos.2 ht₀)) (neg_pos.2 hn)
    · exact ⟨D₀.plaque_immersion c q hq, D₀.plaque_upward c q hq⟩
  have hsame : ∀ c, IsSameCoupon (fun q : unitSquare => id (D₀.plaque c q))
      (fun q : unitSquare => κ c q) := fun c => by
    show IsSameCoupon (unitSquare.domRestrict (D₀.plaque c)) (unitSquare.domRestrict (κ c))
    rw [hκe, ← show Ψ ∘ (wc c).1 = unitSquare.domRestrict (D₀.plaque c) from
      congrArg Prod.fst (hwce c)]
    exact ((exactSquare_same f (wc c)).2.symm.comp_left Ψ)
  obtain ⟨D, hD⟩ := exists_diagram_turned_squares D₀ contDiff_id (fun _ _ _ _ e => e)
    (fun _ _ h => h) (fun p _ => by simp [fderiv_id, det3]) hκC (fun c q hq => (hκd c q hq).1)
    (fun c q hq => (hκd c q hq).2) hsame
    (fun top a ha => ⟨top, a, ha, rfl, by simp, rfl,
      Eventually.of_forall fun z => ⟨rfl, rfl, by simp [fderiv_id]⟩⟩)
    (fun top b hb => ⟨top, b, hb, rfl⟩)
  refine ⟨D, hD.trans (Prod.ext ?_ ?_)⟩
  · show (D₀.figure.map id).1 = _
    rw [show (D₀.figure.map id).1 = D₀.figure.1 by simp [Figure.map, fderiv_id], hD₀]
    rfl
  · simp only [Prod.snd_sup, hslots, sup_eq_union, union_empty, Figure.map, exactSquares,
      image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      refine ⟨wc c, hwc c, Prod.ext (hκe c).symm ?_⟩
      have e := hwce c
      exact (exactSquare_same f (wc c)).1.trans (congrArg Prod.snd e :)
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨c, hc⟩ := hD₂.subset (mem_image_of_mem _ hw)
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((hwce c).trans hc)
      obtain rfl : wc c = w := Prod.ext (funext fun a => hΨi (congrFun e₁ a)) e₂
      exact ⟨c, Prod.ext (hκe c) ((congrArg Prod.snd hc).trans (exactSquare_same f (wc c)).1.symm)⟩

end FurtherProofs.Orbifold

end
