/-
Figures in the slab read on the straight page.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.EventWindow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BesideLines
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SeamPath

/-!
# Figures in the slab read on the page

The screen of the seam and the straight page are joined by a path of embeddings of the hexagon
that keeps the slots.  So a figure in the slab off the slits is shown beside the slots with one
value, whether its straight points are read on the page or on the screen.

## Main definitions

* `FieldTheoryResults.Orbifold.pageBox n t₂ t₃`: the box of the slab on the straight page.

## Main results

* `FieldTheoryResults.Orbifold.exists_seamMoved`: the figure on the screen, with the value on the page.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint
  straightDomain)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (openHexagon seamPlace straightScale
  straightScale_pos)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (mid)
open scoped ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- The straight point read at a place of the page. -/
def pageInv (n : ℕ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (mid n + 3 / (4 * straightScale n) * (q.2 - 1 / 2), (straightScale n)⁻¹ * (1 / 2 - q.1))

/-- It is read at its place. -/
theorem pagePlace_pageInv (q : ℝ × ℝ) :
    pagePlace n ⟨(pageInv n q).1, (pageInv n q).2⟩ = q := by
  have hs := (straightScale_pos n).ne'
  simp [pagePlace, pageInv]
  ext <;> field_simp <;> ring

/-- The place of a straight point reads it. -/
theorem pageInv_pagePlace (z : ℂ) : pageInv n (pagePlace n z) = (z.re, z.im) := by
  have hs := (straightScale_pos n).ne'
  simp [pagePlace, pageInv]
  constructor <;> field_simp <;> ring

/-- The reading is smooth. -/
theorem contDiff_pageInv : ContDiff ℝ ∞ (pageInv n) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_snd.sub contDiff_const))).prodMk
    (contDiff_const.mul (contDiff_const.sub contDiff_fst))

/-- The derivative of the reading. -/
theorem fderiv_pageInv (q v : ℝ × ℝ) : fderiv ℝ (pageInv n) q v =
    (3 / (4 * straightScale n) * v.2, -((straightScale n)⁻¹ * v.1)) := by
  have h := ((((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)) : HasFDerivAt Prod.snd _ q).sub_const
    (1 / 2 : ℝ)).const_mul (3 / (4 * straightScale n))).const_add (mid n)
  have h' := (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)) : HasFDerivAt Prod.fst _ q).const_sub
    (1 / 2 : ℝ)).const_mul (straightScale n)⁻¹
  rw [(show HasFDerivAt (pageInv n) _ q from h.prodMk h').fderiv]
  simp

/-- The box of the slab between the times `t₂` and `t₃` on the straight page. -/
def pageBox (n : ℕ) (t₂ t₃ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((pagePlace n (straightPoint p)).1, (pagePlace n (straightPoint p)).2,
    (t₃ - p.2.2) / (t₃ - t₂))

/-- The box is smooth. -/
theorem contDiff_pageBox (n : ℕ) (t₂ t₃ : ℝ) : ContDiff ℝ ∞ (pageBox n t₂ t₃) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => pagePlace n (straightPoint p) := by
    simp only [pagePlace, straightPoint]
    exact (contDiff_const.sub (contDiff_const.mul contDiff_snd.fst)).prodMk
      ((contDiff_const.mul (contDiff_const.mul (contDiff_fst.sub contDiff_const))).add
        contDiff_const)
  exact h.fst.prodMk (h.snd.prodMk ((contDiff_const.sub contDiff_snd.snd).div_const _))

variable {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {Ch : BookChoices s slack} (E : BookScene Ch)

/-- **The path from the page to the screen**: the seam path at the proportions `t`. -/
theorem isPlanePath_seamPath :
    IsPlanePath {q | (⟨(pageInv n q).1, (pageInv n q).2⟩ : ℂ) ∈ openHexagon n}
      fun t q => seamPath E t t t ⟨(pageInv n q).1, (pageInv n q).2⟩ where
  isOpen := (Coordinates.isOpen_openHexagon n).preimage
    (Complex.equivRealProdCLM.symm.continuous.comp contDiff_pageInv.continuous)
  smooth := ((contDiff_seamPath E).comp
    ((contDiff_fst.prodMk (contDiff_fst.prodMk contDiff_fst)).prodMk
      (contDiff_pageInv.comp contDiff_snd))).contDiffOn
  zero q _ := (seamPath_zero E _).trans (pagePlace_pageInv q)
  mem t ht q hq := seamPath_mem_openSquare E ht ht ht hq
  injOn t ht q _ q' _ e := by
    have h := congrArg (pagePlace n) (seamPath_injective E ht t t e)
    rwa [pagePlace_pageInv, pagePlace_pageInv] at h
  det_pos t ht q _ := by
    have hF : DifferentiableAt ℝ (fun q : ℝ × ℝ => seamPath E t t t ⟨q.1, q.2⟩) (pageInv n q) :=
      (((contDiff_seamPath E).comp
        ((contDiff_const (c := (t, t, t))).prodMk contDiff_id)).differentiable (by simp)) _
    rw [det_eq_det₂, show (fun q => seamPath E t t t ⟨(pageInv n q).1, (pageInv n q).2⟩) =
        (fun q : ℝ × ℝ => seamPath E t t t ⟨q.1, q.2⟩) ∘ pageInv n from rfl,
      fderiv_comp q hF (contDiff_pageInv.differentiable (by simp) q)]
    have e₁ : fderiv ℝ (pageInv n) q (1, 0) = (-(straightScale n)⁻¹) • ((0 : ℝ), (1 : ℝ)) := by
      simp [fderiv_pageInv]
    have e₂ : fderiv ℝ (pageInv n) q (0, 1) =
        (3 / (4 * straightScale n)) • ((1 : ℝ), (0 : ℝ)) := by
      simp [fderiv_pageInv]
    simp only [ContinuousLinearMap.comp_apply, e₁, e₂, map_smul]
    have := area_seamPath_pos E ht t t (pageInv n q)
    have hs := straightScale_pos n
    simp only [det₂, CGP.GluingExists.area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    have := mul_pos (mul_pos (inv_pos.2 hs) (div_pos three_pos (mul_pos four_pos hs))) this
    linarith

variable {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]
  [Preadditive Cat] [MonoidalPreadditive Cat] [BraidedCategory Cat] {θ : 𝟭 Cat ≅ 𝟭 Cat}
  (hθ : TensorCat.IsRibbon θ)

include hθ in
/-- **Figures in the slab read on the page.**  A diagram that shows a figure of straight points
in the slab, off the slits, on the page beside the slots gives one that shows it on the screen,
with the same value. -/
theorem exists_seamMoved (t₂ : ℝ) (a : Fin n → Cat) {F₀ : Figure Cat} {Z : Set ℂ}
    (hZ : IsCompact Z) (hZd : Z ⊆ straightDomain (slots n))
    (hF₀ : ∀ q : ℝ × ℝ × ℝ, (∃ z ∈ F₀.1, z.1 = q) ∨ (∃ r ∈ F₀.2, ∃ u, r.1 u = q) →
      q.2.2 ∈ Icc t₂ E.margin ∧ straightPoint q ∈ Z)
    (D : Diagram (slotBoundary a) (slotBoundary a))
    (hD : D.figure = F₀.map (pageBox n t₂ E.margin) ⊔ (slotBoundary a).cylinder) :
    ∃ D' : Diagram (slotBoundary a) (slotBoundary a),
      D'.figure = F₀.map (seamBox E t₂) ⊔ (slotBoundary a).cylinder ∧
      D'.presentedVal hθ (slotBoundary_isCentred a) (slotBoundary_isCentred a) =
        D.presentedVal hθ (slotBoundary_isCentred a) (slotBoundary_isCentred a) := by
  let K := pageBox n t₂ E.margin ''
    ((fun p : ℂ × ℝ => ((p.1.re, p.1.im, p.2) : ℝ × ℝ × ℝ)) '' (Z ×ˢ Icc t₂ E.margin))
  have hK : IsCompact K := ((hZ.prod isCompact_Icc).image (by fun_prop)).image
    (contDiff_pageBox n t₂ E.margin).continuous
  have hpK : ∀ q : ℝ × ℝ × ℝ, q.2.2 ∈ Icc t₂ E.margin → straightPoint q ∈ Z →
      pageBox n t₂ E.margin q ∈ K := fun q ht hz =>
    mem_image_of_mem _ ⟨(straightPoint q, q.2.2), ⟨hz, ht⟩, rfl⟩
  have hT : LiesIn (F₀.map (pageBox n t₂ E.margin)) K := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hpK _ (hF₀ _ (Or.inl ⟨z, hz, rfl⟩)).1 (hF₀ _ (Or.inl ⟨z, hz, rfl⟩)).2
    · rintro _ ⟨r, hr, rfl⟩ u
      exact hpK _ (hF₀ _ (Or.inr ⟨r, hr, u, rfl⟩)).1 (hF₀ _ (Or.inr ⟨r, hr, u, rfl⟩)).2
  have hKz : ∀ p ∈ K, ∃ z ∈ Z, ((p.1, p.2.1) : ℝ × ℝ) = pagePlace n z := by
    rintro _ ⟨_, ⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  let P := fun t (q : ℝ × ℝ) => seamPath E t t t ⟨(pageInv n q).1, (pageInv n q).2⟩
  have hslot : ∀ (t : ℝ) (k : Fin n), P t (seamPlace n (.inr k)) = seamPlace n (.inr k) :=
    fun t k => by
      rw [show P t (seamPlace n (.inr k)) = seamPath E t t t (k.val : ℂ) by
        simp only [P, seamPlace_slot, pageInv_pagePlace, Complex.eta], seamPath_slot]
  obtain ⟨D', hD', hv⟩ := exists_movedBesideLines hθ (slotBoundary_isCentred a)
    (slotBoundary_isCentred a) (isPlanePath_seamPath E)
    (by
      rintro _ ⟨k, rfl⟩
      refine ⟨?_, fun t _ => ?_⟩
      · show (⟨_, _⟩ : ℂ) ∈ openHexagon n
        simp only [seamPlace_slot, pageInv_pagePlace, Complex.eta]
        exact Coordinates.mem_openHexagon_of_near Stages.isCentres_slots (k := k)
          (by simp [slots])
      · exact (congrArg Prod.fst (hslot t k)).trans ((slotBoundary_isCentred a) _ ⟨k, rfl⟩).1)
    (by
      refine ((image_congr fun x hx => ?_).trans (image_id' _)).symm
      obtain ⟨k, rfl⟩ := hx
      exact Prod.ext (hslot 1 k) rfl)
    rfl D hK
    (fun p hp x hx e => by
      obtain ⟨z, hz, e'⟩ := hKz p hp
      obtain ⟨k, rfl⟩ := hx
      rw [e'] at e
      replace e : pagePlace n z = pagePlace n (k.val : ℂ) := e.trans (seamPlace_slot k)
      refine (hZd hz).2 k ?_
      rw [pagePlace_injective e, Cell.mem_slit_iff]
      simp [slots, Model.frame])
    (fun p hp => by
      obtain ⟨z, hz, e⟩ := hKz p hp
      show (⟨_, _⟩ : ℂ) ∈ openHexagon n
      rw [e, pageInv_pagePlace]
      exact (hZd hz).1)
    hT hD
  refine ⟨D', ?_, by simpa using hv.symm⟩
  rw [hD', Figure.map_map ((contDiff_pageBox n t₂ E.margin).differentiable (by simp)) ?_]
  · congr 1
    refine congrArg (F₀.map ·) (funext fun p => ?_)
    simp [planeLift, pageBox, seamBox, straightPoint, pageInv_pagePlace, seamPath_one]
  · have hπ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ) :=
      contDiff_fst.prodMk contDiff_snd.fst
    have hP : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => P 1 (p.1, p.2.1) :=
      (contDiff_seamPath E).comp
        ((contDiff_const (c := ((1 : ℝ), (1 : ℝ), (1 : ℝ)))).prodMk (contDiff_pageInv.comp hπ))
    exact (hP.fst.prodMk (hP.snd.prodMk contDiff_snd.snd)).differentiable (by simp)

end FieldTheoryResults.Orbifold

end
