/-
Figures of members at windows of the slots at the seam.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.PageBox
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.WindowValue

/-!
# Members at windows of the slots

The screen over the page of `g` slots lies affinely over the page of `n` slots, slot `j` over slot
`j + a`, with heights in a part of the interval.  A figure beside the slots of a member moves
there without a change of its operator, which then acts on the window.

## Main definitions

* `FieldTheoryResults.Orbifold.windowBox n g a α β`: the place of the cube of a member.
* `FieldTheoryResults.Orbifold.windowSlab g a t₀ w`: the same in straight coordinates and times.

## Main results

* `FieldTheoryResults.Orbifold.pageBox_comp_windowSlab`: their relation by the page box.
* `FieldTheoryResults.Orbifold.exists_slotWindow`: the value.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB RibbonGraphB.Diagram
open LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPlace straightScale straightScale_pos)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (straightPoint)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (mid)
open scoped ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ}

/-- A point of the screen of `g` slots, moved by `a` on the straight page. -/
def windowPoint (g a : ℕ) (q : ℝ × ℝ) : ℂ :=
  ⟨(pageInv g q).1 + a, (pageInv g q).2⟩

/-- **The cube of `g` slots at the window from `a`** of the screen of `n` slots, heights in the
interval from `α` of length `β`. -/
def windowBox (n g a : ℕ) (α β : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((pagePlace n (windowPoint g a (p.1, p.2.1))).1, (pagePlace n (windowPoint g a (p.1, p.2.1))).2,
    β * p.2.2 + α)

/-- The cube of `g` slots at the window from `a` in straight coordinates, the times going down
from `t₀` by `w`. -/
def windowSlab (g a : ℕ) (t₀ w : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((windowPoint g a (p.1, p.2.1)).re, (windowPoint g a (p.1, p.2.1)).im, t₀ - w * p.2.2)

/-- **The page box carries the slab to the window.** -/
theorem pageBox_comp_windowSlab (t₂ t₃ t₀ w : ℝ) :
    pageBox n t₂ t₃ ∘ windowSlab g a t₀ w =
      windowBox n g a ((t₃ - t₀) / (t₃ - t₂)) (w / (t₃ - t₂)) := by
  funext p
  simp only [comp_apply, pageBox, windowBox, windowSlab, straightPoint, Complex.eta]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ring

/-- The scale of the straight page times the number of its unit intervals. -/
theorem straightScale_mul (n : ℕ) : straightScale n * ((n : ℝ) + 1) = 1 / 8000 := by
  simp only [straightScale, Model.peak]
  field_simp
  ring

/-- The place at the window is a scaling and a shift. -/
theorem pagePlace_windowPoint (q : ℝ × ℝ) :
    pagePlace n (windowPoint g a q) = (straightScale n / straightScale g) • q +
      ((1 - straightScale n / straightScale g) / 2,
        (1 - straightScale n / straightScale g) / 2 +
          4 / 3 * (straightScale n * (mid g + a - mid n))) := by
  have := (straightScale_pos g).ne'
  refine Prod.ext ?_ ?_ <;> simp [pagePlace, windowPoint, pageInv] <;> field_simp <;> ring

/-- The window lies in the square. -/
theorem pagePlace_windowPoint_mem (h : g + a ≤ n) {q : ℝ × ℝ} (hq : q ∈ openSquare) :
    pagePlace n (windowPoint g a q) ∈ openSquare := by
  have hS := straightScale_pos n
  have hs := straightScale_pos g
  have hl : straightScale n / straightScale g = 8000 * (straightScale n * ((g : ℝ) + 1)) := by
    rw [div_eq_iff hs.ne']
    linear_combination (-8000 * straightScale n) * straightScale_mul g
  have hn := straightScale_mul n
  have hg : 0 < straightScale n * ((g : ℝ) + 1) := by positivity
  have h₁ : 0 ≤ straightScale n * ((n : ℝ) - g - a) :=
    mul_nonneg hS.le (by have : (g : ℝ) + a ≤ n := by exact_mod_cast h
                         linarith)
  have h₂ : 0 ≤ straightScale n * (a : ℝ) := by positivity
  have hx₀ := mul_pos hg hq.1.1
  have hx₁ := mul_pos hg (sub_pos.2 hq.1.2)
  have hy₀ := mul_pos hg hq.2.1
  have hy₁ := mul_pos hg (sub_pos.2 hq.2.2)
  rw [pagePlace_windowPoint, hl]
  simp only [mid, openSquare, mem_prod, mem_Ioo, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, mul_add, mul_sub, add_mul, mul_one] at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The window is the end of a path of scalings and shifts. -/
theorem isPlanePath_window (h : g + a ≤ n) :
    IsPlanePath openSquare fun (t : ℝ) q => (1 - t) • q + t • pagePlace n (windowPoint g a q) := by
  let l := straightScale n / straightScale g
  let c : ℝ × ℝ := ((1 - l) / 2, (1 - l) / 2 + 4 / 3 * (straightScale n * (mid g + a - mid n)))
  have hl : 0 < l := div_pos (straightScale_pos n) (straightScale_pos g)
  have hP : ∀ (t : ℝ) (q : ℝ × ℝ),
      (1 - t) • q + t • pagePlace n (windowPoint g a q) = (1 - t + t * l) • q + t • c := by
    intro t q
    rw [pagePlace_windowPoint, smul_add, smul_smul, add_smul, add_assoc]
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t + t * l := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · norm_num
    · linarith [mul_pos h0 hl, ht.2]
  simp only [hP]
  exact
    { isOpen := isOpen_Ioo.prod isOpen_Ioo
      smooth := by fun_prop
      zero := fun q _ => by simp
      mem := fun t ht q hq => by
        rw [← hP]
        exact ((convex_Ioo 0 1).prod (convex_Ioo 0 1)) hq (pagePlace_windowPoint_mem h hq)
          (sub_nonneg.2 ht.2) ht.1 (by ring)
      injOn := fun t ht q _ q' _ e =>
        smul_right_injective _ (hpos t ht).ne' (add_right_cancel e)
      det_pos := fun t ht q _ => by
        have hd : HasFDerivAt (fun q : ℝ × ℝ => (1 - t + t * l) • q + t • c)
            ((1 - t + t * l) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
          ((hasFDerivAt_id q).const_smul (1 - t + t * l)).add_const _
        rw [hd.fderiv, det_eq_det₂]
        simp only [det₂, smul_apply, ContinuousLinearMap.id_apply, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
        nlinarith [hpos t ht] }

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

include hθ in
/-- **A figure of a member at its window.**  A figure beside the slots of a member, over the
straight places between `X₀` and `X₁`, gives at the window from `a`, in a part of the heights,
the operator of the member on the window. -/
theorem exists_slotWindow (a g m : ℕ) {n : ℕ} (h : m + g + a = n) (col : Fin n → C)
    {X₀ X₁ : ℝ} (hX₀ : -1 < X₀) (hX₁ : X₁ < g) (hX₀₁ : X₀ < X₁)
    (hslot : ∀ j : Fin g, (j : ℝ) ∈ Ioo X₀ X₁)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β ≤ 1)
    {T : Figure C} {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKo : K ⊆ openCube)
    (hKoff : ∀ p ∈ K, (p.1, p.2.1) ∉ range fun j : Fin g => seamPlace g (.inr j))
    (hKX : ∀ p ∈ K, (pageInv g (p.1, p.2.1)).1 ∈ Ioo X₀ X₁) (hT : LiesIn T K)
    (E : Diagram (slotBoundary fun j : Fin g => col ⟨j + a, by omega⟩)
      (slotBoundary fun j : Fin g => col ⟨j + a, by omega⟩))
    (hE : E.figure = T ⊔ (slotBoundary fun j : Fin g => col ⟨j + a, by omega⟩).cylinder) :
    ∃ D : Diagram (slotBoundary col) (slotBoundary col),
      D.figure = T.map (windowBox n g a α β) ⊔ (slotBoundary col).cylinder ∧
      (slotBoundaryIso col).inv ≫
          D.presentedVal hθ (slotBoundary_isCentred _) (slotBoundary_isCentred _) ≫
          (slotBoundaryIso col).hom =
        windowOp a g m h (fun k => ((col k)ᘁ : C))
          ((slotBoundaryIso fun j : Fin g => col ⟨j + a, by omega⟩).inv ≫
            E.presentedVal hθ (slotBoundary_isCentred _) (slotBoundary_isCentred _) ≫
            (slotBoundaryIso fun j : Fin g => col ⟨j + a, by omega⟩).hom) := by
  let colw : Fin g → C := fun j => col ⟨j + a, by omega⟩
  have hga : g + a ≤ n := by omega
  -- the heights
  obtain ⟨D₁, hD₁, hv₁⟩ :=
    exists_heightMoved hθ (slotBoundary_isCentred colw) E hK hKo hT hE hα hβ hαβ
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := heightMap fun t => β * t + α
  have hfc : Differentiable ℝ f := by unfold f heightMap; fun_prop
  have hK₁o : f '' K ⊆ openCube := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hxy, h0, h1⟩ := hKo hp
    have := mul_pos hβ h0
    have := mul_lt_mul_of_pos_left h1 hβ
    exact ⟨hxy, by simp only [f, heightMap]; linarith, by simp only [f, heightMap]; linarith⟩
  -- the place of the window
  let p : Fin n → ℝ := fun k => (pagePlace n (k.val : ℂ)).2
  let pw : Fin g → ℝ := fun j => p ⟨j + a, by omega⟩
  have hpw : StrictMono pw := fun i j hij =>
    strictMono_snd_pagePlace (Fin.lt_def.2 (Nat.add_lt_add_right hij a))
  obtain ⟨Xw, hXw⟩ := exists_isRowAt hpw (fun j => by
    have := ((slotBoundary col).mem_openSquare _ ⟨⟨j + a, by omega⟩, rfl⟩).2
    simpa [pw, p, seamPlace_slot] using this) colw
  have hslotA : ∀ j : Fin g, pagePlace n (windowPoint g a (seamPlace g (.inr j))) =
      pagePlace n ((j.val + a : ℕ) : ℂ) := fun j => by
    rw [seamPlace_slot, windowPoint, pageInv_pagePlace]
    congr 1
    exact Complex.ext (by simp) (by simp)
  let P := fun (t : ℝ) q => (1 - t) • q + t • pagePlace n (windowPoint g a q)
  have hP₁ : ∀ q, P 1 q = pagePlace n (windowPoint g a q) := fun q => by simp [P]
  have hA : IsRowAt (fun j : Fin g => (pagePlace g (j.val : ℂ)).2) colw (slotBoundary colw) :=
    isRowAt_slotBoundary colw
  obtain ⟨D₂, hD₂, hv₂⟩ := exists_movedBesideLines hθ (slotBoundary_isCentred colw)
    hXw.isCentred (isPlanePath_window hga)
    (fun x hx => ⟨(slotBoundary colw).mem_openSquare x hx, fun t _ => by
      obtain ⟨j, rfl⟩ := hx
      show ((1 - t) • seamPlace g (.inr j) +
        t • pagePlace n (windowPoint g a (seamPlace g (.inr j)))).1 = _
      rw [hslotA, seamPlace_slot]
      simp [pagePlace]
      ring⟩)
    (by
      rw [hXw]
      refine (congrArg range (funext fun j => ?_)).trans (range_comp _ _)
      refine Prod.ext ?_ rfl
      show _ = P 1 (seamPlace g (.inr j))
      rw [hP₁, hslotA]
      exact Prod.ext (by simp [pagePlace]) rfl)
    ((hA.map_ptObj strictMono_snd_pagePlace).trans (hXw.map_ptObj hpw).symm) D₁
    (hK.image hfc.continuous)
    (by
      rintro _ ⟨q, hq, rfl⟩ x ⟨j, rfl⟩ e
      exact hKoff q hq ⟨j, e.symm⟩)
    (fun q hq => (hK₁o hq).1) (hT.map f) hD₁
  -- the strip of the window
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := planeLift (P 1)
  let Y : ℝ → ℝ := fun x => 4 / 3 * (straightScale n * (x - mid n)) + 1 / 2
  have hY : StrictMono Y := fun x y hxy => by
    have := mul_lt_mul_of_pos_left hxy (straightScale_pos n)
    simp only [Y, mul_sub]
    linarith
  have hY0 : 0 < Y (a + X₀) := by
    have := straightScale_mul n
    have := mul_lt_mul_of_pos_left
      (show -1 < (a : ℝ) + X₀ by linarith [(a.cast_nonneg : (0 : ℝ) ≤ a)]) (straightScale_pos n)
    simp only [Y, mid]
    linarith
  have hY1 : Y (a + X₁) < 1 := by
    have := straightScale_mul n
    have := mul_lt_mul_of_pos_left (show (a : ℝ) + X₁ < n by
      linarith [(by exact_mod_cast hga : (g : ℝ) + a ≤ n)]) (straightScale_pos n)
    simp only [Y, mid]
    linarith
  have hFc : Differentiable ℝ F := by
    have hP1 : Differentiable ℝ (P 1) := by
      rw [show P 1 = fun q => (straightScale n / straightScale g) • q + _ from
        funext fun q => (hP₁ q).trans (pagePlace_windowPoint q)]
      fun_prop
    have h : Differentiable ℝ fun q : ℝ × ℝ × ℝ => P 1 (q.1, q.2.1) := hP1.comp (by fun_prop)
    exact h.fst.prodMk (h.snd.prodMk (by fun_prop))
  have hFy : ∀ q ∈ f '' K, (F q).2.1 ∈ Ioo (Y (a + X₀)) (Y (a + X₁)) := by
    rintro _ ⟨q, hq, rfl⟩
    show (P 1 (q.1, q.2.1)).2 ∈ _
    rw [hP₁]
    exact ⟨hY (by simp only [windowPoint]; linarith [(hKX q hq).1]),
      hY (by simp only [windowPoint]; linarith [(hKX q hq).2])⟩
  have hpk : ∀ k : Fin n, (k.val < a → Y k < Y (a + X₀)) ∧
      (a ≤ k.val → k.val < a + g → Y k ∈ Ioo (Y (a + X₀)) (Y (a + X₁))) ∧
      (a + g ≤ k.val → Y (a + X₁) < Y k) := fun k => by
    refine ⟨fun hk => hY ?_, fun h₁ h₂ => ?_, fun hk => hY ?_⟩
    · have : (k.val : ℝ) + 1 ≤ a := by exact_mod_cast hk
      linarith
    · have hj := hslot ⟨k.val - a, by omega⟩
      simp only [Nat.cast_sub h₁] at hj
      exact ⟨hY (by linarith [hj.1]), hY (by linarith [hj.2])⟩
    · have : (a : ℝ) + g ≤ k.val := by exact_mod_cast hk
      linarith
  obtain ⟨D, hD, hv⟩ := exists_windowValue hθ a g m h strictMono_snd_pagePlace
    (fun k => by
      have := ((slotBoundary col).mem_openSquare _ ⟨k, rfl⟩).2
      simpa [seamPlace_slot] using this)
    (isRowAt_slotBoundary col) hXw hY0 hY1 (hY (by linarith)) hpk
    ((hK.image hfc.continuous).image hFc.continuous)
    (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨(isPlanePath_window hga).mem 1 (right_mem_Icc.2 zero_le_one) _ (hK₁o hq).1,
        (hK₁o hq).2⟩)
    (by rintro _ ⟨q, hq, rfl⟩; exact hFy q hq)
    (by
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rw [hXw.image_fst]
      rintro ⟨j, e⟩
      refine hKoff q hq ⟨j, ((isPlanePath_window hga).injOn 1 (right_mem_Icc.2 zero_le_one)
        (hKo hq).1 ((slotBoundary colw).mem_openSquare _ ⟨j, rfl⟩) ?_).symm⟩
      show P 1 (q.1, q.2.1) = P 1 (seamPlace g (.inr j))
      rw [hP₁ (seamPlace _ _), hslotA]
      exact e.symm.trans (Prod.ext (by simp [pagePlace]) rfl))
    ((hT.map f).map F) D₂ hD₂
  refine ⟨D, ?_, ?_⟩
  · rw [hD, Figure.map_map hfc hFc]
    congr 1
    refine congrArg (T.map ·) (funext fun q => ?_)
    simp [F, f, planeLift, heightMap, windowBox, hP₁]
  rw [slotBoundaryIso_eq col, hv]
  refine congrArg (windowOp a g m h _) ?_
  rw [slotBoundaryIso_eq colw, ← hv₁]
  have key : ∀ {L L' M : List C} {Z : C} (eA : L = M) (eB : L' = M) (hw : L = L')
      (l : RibbonGraphB.tensorList M ≅ Z)
      (u : RibbonGraphB.tensorList L ⟶ RibbonGraphB.tensorList L)
      (u' : RibbonGraphB.tensorList L' ⟶ RibbonGraphB.tensorList L'),
      u ≫ eqToHom (congrArg RibbonGraphB.tensorList hw) =
        eqToHom (congrArg RibbonGraphB.tensorList hw) ≫ u' →
      (eqToIso (congrArg RibbonGraphB.tensorList eB) ≪≫ l).inv ≫ u' ≫
          (eqToIso (congrArg RibbonGraphB.tensorList eB) ≪≫ l).hom =
        (eqToIso (congrArg RibbonGraphB.tensorList eA) ≪≫ l).inv ≫ u ≫
          (eqToIso (congrArg RibbonGraphB.tensorList eA) ≪≫ l).hom := by
    intro L L' M Z eA eB hw l u u' hu
    subst eA hw
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hu
    rw [hu]
  exact key (hA.map_ptObj strictMono_snd_pagePlace) (hXw.map_ptObj hpw)
    ((hA.map_ptObj strictMono_snd_pagePlace).trans (hXw.map_ptObj hpw).symm) _ _ _ hv₂

end FieldTheoryResults.Orbifold

end
