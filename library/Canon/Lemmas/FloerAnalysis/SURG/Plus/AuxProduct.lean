/-
The vanishing product of the tops from paths whose lenses are counted oddly.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPairs

/-!
# The product in the auxiliary quadruple

For paths whose lenses are counted oddly the auxiliary quadruple has every property of the pairs
that the vanishing of the product of the standard tops needs.  So it vanishes once the weighted
ends hold and the labels next to the base have the tops.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.triangleSum_tops_eq_zero`: the product vanishes.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Matrix
open FloerAnalysis.Degeneration (Gen Disc)
open FloerAnalysis.Weighted

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hε20 : ε < 1 / 20)
  (hr : ε ≤ F.radius) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
  {Λ : Type*} [CommRing Λ] [Algebra (ZMod 2) Λ] (U : Λ)
  (J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
  (K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
  (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)

open scoped Classical in
/-- **The product of the standard tops vanishes** in the auxiliary quadruple. -/
theorem triangleSum_tops_eq_zero
    [Fintype (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1))]
    [Fintype (Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2))]
    [Fintype (Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3))]
    [Fintype (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2))]
    [Fintype (Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3))]
    [Fintype (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3))]
    (θη : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1))
    (θ : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2))
    (θ' : Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3))
    (θN : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3))
    (θW : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)) (k₀ l₀ : ℤ)
    (hlens : ∀ a b (h : a < b), F.IsAuxLensPath hε hε' (hε20.trans (by norm_num)) hr hS hconn U
      a b h.ne (J a b))
    (hθη : θη.1 = F.auxTopFirst ε) (hθ : θ.1 = F.topFirst ε) (hθ' : θ'.1 = F.topSecond ε)
    (hθN : θN.1 = F.topThird) (hθW : θW.1 = F.auxTopThird ε)
    (ends_βδ : DiscEnds (auxValues t U) (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3)
      (F.auxPoints ε) (J 1 3))
    (ends_ηδ : DiscEnds (auxValues t U) (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)
      (F.auxPoints ε) (J 0 3))
    (ends_ηγ : DiscEnds (auxValues t U) (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2)
      (F.auxPoints ε) (J 0 2))
    (ends_ηβδ : TriangleEnds (auxValues t U) (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 3) (F.auxPoints ε) (J 0 1) (J 1 3) (J 0 3) K₄)
    (ends_ηγδ : TriangleEnds (auxValues t U) (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2)
      (F.auxFamilies hε hε' 3) (F.auxPoints ε) (J 0 2) (J 2 3) (J 0 3) K₂)
    (ends : RectangleEnds (auxValues t U) (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3) (F.auxPoints ε) (J 0 1) (J 1 2) (J 2 3)
      (J 0 3) K₁ K₂ K₃ K₄ Jr)
    (product_base : ∀ k, k = k₀ ∨ k = k₀ + 1 → ∀ q,
      (labelledTriangles (auxValues t U) (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)
        (F.auxFamilies hε hε' 3) (F.auxPoints ε) K₃ (auxSteps t) θ θ' q).coeff (k, 0) =
          if q = θN then 1 else 0)
    (map_base : ∀ j, j = l₀ ∨ j = l₀ + 1 →
      ∀ p : Submodule Λ (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) → Λ),
      (fun v => (labelledTriangles (auxValues t U) (F.auxFamilies hε hε' 0)
        (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3) (F.auxPoints ε) K₄ (auxSteps t)
        θη θN v).coeff (0, j)) ∈ p →
      (∀ (i : Fin t) (v : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) → Λ), v ∈ p →
        v ᵥ* loopOperator (auxValues t U) (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)
          (F.auxPoints ε) (J 0 3) (auxLoopValues false i) ∈ p) →
      p = ⊤)
    (q : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3)) :
    triangleSum (auxValues t U) (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)
      (F.auxFamilies hε hε' 3) (F.auxPoints ε) K₃ θ θ' q = 0 := by
  have hε8 : ε < 1 / 8 := by linarith
  have hε4 : ε < 1 / 4 := by linarith
  have hε2 : ε < 1 / 2 := by linarith
  have hc := F.isCurveFamily_auxFamilies hε hε' hε2 hr
  have hX : ∀ {i j : Fin 4}, i ≠ j → Crosses (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j) :=
    F.crosses_auxFamilies hε hε2 hr
  have hoff := F.auxPoints_notMem hε hε' hε8 hr
  have hm := F.sum_auxSteps ε
  have hmeet : ∀ {a b : Fin 4}, a < b → ∀ p : S, p = F.squeezedTorus ε (auxMeetCoord a b) →
      p ∈ F.auxMeets hε hε' a b := fun hab p hp =>
    (F.mem_auxMeets_iff hε hε' hε4 hr hab).2 (Or.inl hp)
  have hlow : F.lowCrossing ε ∈ F.auxMeets hε hε' 0 2 :=
    (F.mem_auxMeets_iff hε hε' hε4 hr (by decide)).2 (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩)
  set xe : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2) :=
    ⟨_, F.auxTuple_mem hε hε' (fun _ => true) hlow⟩
  set xo : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2) :=
    ⟨_, F.auxTuple_mem hε hε' (a := 0) (b := 2) (fun _ => true) (hmeet (by decide) _ rfl)⟩
  have h01 := hlens 0 1 (by decide)
  have h02 := hlens 0 2 (by decide)
  have h03 := hlens 0 3 (by decide)
  have h12 := hlens 1 2 (by decide)
  have h13 := hlens 1 3 (by decide)
  have h23 := hlens 2 3 (by decide)
  have key : Plus.IsAuxiliaryProduct (auxValues t U) (auxSteps t) (auxLoopValues false)
      (auxLoopValues true) (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3) (F.auxPoints ε) (J 0 1) (J 1 2) (J 2 3)
      (J 0 2) (J 1 3) (J 0 3) K₁ K₂ K₃ K₄ Jr θη θ θ' θN θW xe xo
      (fun _ => 0) (fun p => F.sectorLabel ε p.1) k₀ l₀ :=
    { curves_η := hc 0
      curves_β := hc 1
      curves_γ := hc 2
      curves_δ := hc 3
      crosses_ηβ := hX (by decide)
      crosses_βγ := hX (by decide)
      crosses_γδ := hX (by decide)
      crosses_ηγ := hX (by decide)
      crosses_βδ := hX (by decide)
      crosses_ηδ := hX (by decide)
      ends_βδ := ends_βδ
      ends_ηδ := ends_ηδ
      ends_ηγ := ends_ηγ
      ends_ηβδ := ends_ηβδ
      ends_ηγδ := ends_ηγδ
      ends := ends
      label_ηβ := h01.label_eq_zero (by decide)
      label_βγ := h12.label_eq_zero (by decide)
      label_γδ := h23.label_eq_zero (by decide)
      label_ηγ := h02.label_eq_zero (by decide)
      label_βδ := h13.label_eq_zero (by decide)
      label_ηδ := h03.label_eq_zero (by decide)
      cycle_ηβ := h01.discSum_eq_zero (hmeet (by decide) _ rfl) hθη
      cycle_βγ := h12.discSum_eq_zero (hmeet (by decide) _ rfl)
        (hθ.trans (F.topFirst_eq_auxTuple ε))
      cycle_γδ := h23.discSum_eq_zero (hmeet (by decide) _ rfl)
        (hθ'.trans (F.topSecond_eq_auxTuple ε))
      cycle_βδ := h13.discSum_eq_zero (hmeet (by decide) _ rfl)
        (hθN.trans (F.topThird_eq_auxTuple ε))
      cycle_ηδ := h03.discSum_eq_zero (hmeet (by decide) _ rfl) hθW
      cycle_ηγ := fun x hx => by
        rcases hx with rfl | rfl
        exacts [h02.discSum_eq_zero hlow rfl, h02.discSum_eq_zero (hmeet (by decide) _ rfl) rfl]
      loop_ηβ := fun i y => by
        rw [h01.loopOperator_eq_zero (third := true) (by decide) (by decide)]
        rfl
      loop_γδ := fun i y => by
        rw [h23.loopOperator_eq_zero (third := false) (by decide) (by decide)]
        rfl
      loop_ηδ := fun i => F.loopOperator_auxLoop_three_eq hε hε' hε8 hr U h03.nonneg i
      generates_βδ := h13.generates_univ hε20 (by decide) (by decide) (third := true)
        (Or.inr rfl) (hmeet (by decide) _ rfl) (hθN.trans (F.topThird_eq_auxTuple ε))
      generates_ηδ := h03.generates_univ hε20 (by decide) (by decide) (third := false)
        (Or.inl rfl) (hmeet (by decide) _ rfl) hθW
      generates_even := h02.generates_even hε20 rfl
      generates_odd := h02.generates_odd hε20 rfl
      line₁ := fun p d _ => F.sum_triangleExponent_longitude hm hε hε' hε2 hr hoff d.1.1
        ((ends.triangles₁ θη θ p).2 d)
      line₂ := fun p v d _ => F.sum_triangleExponent_meridian hm hε hε' hε4 hr hoff d.1.1
        ((ends.triangles₂ p θ' v).2 d)
      line₃ := fun r d _ => F.sum_triangleExponent_upper hm hε hε' hε2 hr hoff d.1.1
        ((ends.triangles₃ θ θ' r).2 d)
      line₄ := fun r v d _ => F.sum_triangleExponent_middle hm hε hε' hε2 hr hoff d.1.1
        ((ends.triangles₄ θη r v).2 d)
      product_base := product_base
      map_base := map_base
      card_eq := F.natCard_gen_eq hε hε' hε20 hr }
  exact key.triangleSum_eq_zero
    (fun i p p' hne => ⟨rfl, sectorLabel_eq_of_loopOperator_ne_zero hε4 hne hr⟩) q

end FloerAnalysis.Surgery.TriangleFrame

end
