import Canon.Lemmas.DefectTQFT.VectorTheory.Coupons

/-!
# The networks of drawings

A diagram whose figure is put together from those of two diagrams has the network that is put
together from theirs.  The contraction of the coupons is the same for all drawings of a ribbon
graph.

## Main results

* `RibbonGraphB.Diagram.network_eq_of_figure_eq`: the network is determined by the figure.
* `RibbonGraphB.Diagram.coupons_network_eq_union`: the coupons of a composed diagram.
* `RibbonGraphB.Diagram.IsDeformableTo.contraction_eq`: deformations keep the contraction.

This file contains auxiliary lemmas only.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

universe u

noncomputable section

namespace RibbonGraphB.Diagram

open RibbonDiagramB.VectorSpaces

variable {k : Type u} [Field k] {A B A' B' A'' B'' : Boundary (FGModuleCat.{u} k)}
  {D : Diagram A B} {D' : Diagram A' B'} {D'' : Diagram A'' B''} {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {T : Figure (FGModuleCat.{u} k)}

/-- If a part of a diagram is the image of a diagram and the rest lies apart, then a coupon of the
one that is carried onto a coupon of the other has the same entries. -/
theorem couponAt_eq_of_map (hh : Differentiable ℝ h) (hinj : Function.Injective h)
    (hD : D'.figure = D.figure.map h ⊔ T) (hT : ∀ z ∈ T.1, ∀ p ∈ openCube, h p ≠ z.1)
    {c : Fin D.graph.coupons} {c' : Fin D'.graph.coupons}
    (hc : (h ∘ unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) =
      (unitSquare.domRestrict (D'.plaque c'), Arrow.mk (D'.colouring.coupon c'))) :
    (h '' (D.couponAt c).1, fun l : ℝ × ℝ × ℝ → ℕ => (D.couponAt c).2 (l ∘ h)) =
      D'.couponAt c' := by
  have hcube := D.plaque_mem_openCube c
  have hpl : ∀ q ∈ unitSquare, h (D.plaque c q) = D'.plaque c' q := fun q hq =>
    congrFun (congrArg Prod.fst hc) ⟨q, hq⟩
  have key := map_ends_eq_of_isSameCoupon (D := D) (D' := D') (ψ := h) (ψ' := id) (N := openCube)
    (N' := univ) (c := c) (c' := c')
    (by
      rw [show h ∘ unitSquare.domRestrict (D.plaque c) = _ from congrArg Prod.fst hc]
      exact IsSameCoupon.refl _) hcube hinj.injOn (fun _ _ => mem_univ _)
    Function.injective_id.injOn (fun z hz _ _ => by
      have : (h z.1, fderiv ℝ h z.1 z.2.1, fderiv ℝ h z.1 z.2.2.1, z.2.2.2) ∈ D'.figure.1 :=
        hD ▸ .inl ⟨z, hz, rfl⟩
      exact ⟨_, this, mem_univ _, rfl⟩)
    fun z' hz' _ ⟨q, hq, e⟩ => by
      rw [hD] at hz'
      obtain ⟨z, hz, rfl⟩ | hz' := hz'
      · exact ⟨z, hz, hinj e ▸ hcube q hq, rfl⟩
      · exact (hT z' hz' _ (hcube q hq) e).elim
  refine Prod.ext ?_ (funext fun l => ?_)
  · rw [couponAt, couponAt, image_image]
    exact image_congr hpl
  · have key' : ∀ top, ((D'.graph.legs c' top).map fun b => l (D'.strand b.1 (level b.2))) =
        (D.graph.legs c top).map fun b => (l ∘ h) (D.strand b.1 (level b.2)) := fun top => by
      have := congrArg (List.map l) (key top)
      rw [List.map_map, List.map_map] at this
      exact this
    simp only [couponAt, key', couponRow_eq_of_map hh hinj hD hT hc]

/-- The coupons of a diagram that is put together from two diagrams. -/
theorem coupons_network_eq_union {h₁ h₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh₁ : Differentiable ℝ h₁)
    (hi₁ : Function.Injective h₁) (hh₂ : Differentiable ℝ h₂) (hi₂ : Function.Injective h₂)
    (hD : D''.figure = D.figure.map h₁ ⊔ D'.figure.map h₂)
    (h₁₂ : ∀ z ∈ (D'.figure.map h₂).1, ∀ p ∈ openCube, h₁ p ≠ z.1)
    (h₂₁ : ∀ z ∈ (D.figure.map h₁).1, ∀ p ∈ openCube, h₂ p ≠ z.1) :
    D''.network.coupons = (D.network.map h₁).coupons ∪ (D'.network.map h₂).coupons := by
  have hD' := hD.trans (sup_comm _ _)
  refine subset_antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨c, rfl⟩
    obtain ⟨_, ⟨c', rfl⟩, e⟩ | ⟨_, ⟨c', rfl⟩, e⟩ : (unitSquare.domRestrict (D''.plaque c),
        Arrow.mk (D''.colouring.coupon c)) ∈ (D.figure.map h₁ ⊔ D'.figure.map h₂).2 := hD ▸ ⟨c, rfl⟩
    · exact .inl ⟨_, ⟨c', rfl⟩, couponAt_eq_of_map hh₁ hi₁ hD h₁₂ e⟩
    · exact .inr ⟨_, ⟨c', rfl⟩, couponAt_eq_of_map hh₂ hi₂ hD' h₂₁ e⟩
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    obtain ⟨c', e⟩ : (h₁ ∘ unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) ∈
        D''.figure.2 := hD ▸ .inl ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c', (couponAt_eq_of_map hh₁ hi₁ hD h₁₂ e.symm).symm⟩
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    obtain ⟨c', e⟩ : (h₂ ∘ unitSquare.domRestrict (D'.plaque c),
        Arrow.mk (D'.colouring.coupon c)) ∈ D''.figure.2 := hD ▸ .inr ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c', (couponAt_eq_of_map hh₂ hi₂ hD' h₂₁ e.symm).symm⟩

/-- The curves of a diagram that is put together from two diagrams. -/
theorem points_network_eq_union {h₁ h₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hD : D''.figure = D.figure.map h₁ ⊔ D'.figure.map h₂) :
    D''.network.points = Prod.map h₁ id '' D.network.points ∪
      Prod.map h₂ id '' D'.network.points := by
  simp only [network, hD, Figure.map, Prod.fst_sup, sup_eq_union, image_union, image_image]
  rfl

/-- **The network of a diagram is determined by the figure.** -/
theorem network_eq_of_figure_eq (h : D.figure = D'.figure) : D.network = D'.network := by
  have hD : D'.figure = D.figure.map id ⊔ ⊥ := by rw [Figure.map_id, sup_bot_eq, h]
  have hD' : D.figure = D'.figure.map id ⊔ ⊥ := by rw [Figure.map_id, sup_bot_eq, h]
  refine DefectTQFT.Network.ext ?_ (subset_antisymm ?_ ?_)
  · rw [network, network, h]
  · rintro _ ⟨c, rfl⟩
    obtain ⟨c', e⟩ : (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) ∈
      D'.figure.2 := h ▸ ⟨c, rfl⟩
    refine ⟨c', (couponAt_eq_of_map differentiable_id Function.injective_id hD
      (fun _ h => (notMem_empty _ h).elim) e.symm).symm.trans ?_⟩
    exact Prod.ext (image_id _) rfl
  · rintro _ ⟨c, rfl⟩
    obtain ⟨c', e⟩ : (unitSquare.domRestrict (D'.plaque c), Arrow.mk (D'.colouring.coupon c)) ∈
      D.figure.2 := h ▸ ⟨c, rfl⟩
    refine ⟨c', (couponAt_eq_of_map differentiable_id Function.injective_id hD'
      (fun _ h => (notMem_empty _ h).elim) e.symm).symm.trans ?_⟩
    exact Prod.ext (image_id _) rfl

/-- **Deformations keep the contraction of the coupons.** -/
theorem IsDeformableTo.contraction_eq {D D' : Diagram A B} (h : D.IsDeformableTo D') :
    D.contraction = D'.contraction := by
  induction h with
  | rel E E' h =>
    obtain h | ⟨γ, ν, κ, -, -, -, -, -, h⟩ := h
    · rw [← value_network, ← value_network, network_eq_of_figure_eq h]
    let R : (Σ Γ : RibbonGraphB, Γ.Colouring (FGModuleCat k) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
        (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) → k := fun p =>
      ∑ l : ∀ r, Fin (Module.finrank k (p.2.1.ribbon r)), ∏ q, couponEntry
        ((p.1.legs q false).map fun b => (p.2.1.ribbon b.1, p.1.upward b true),
          (p.1.legs q true).map fun b => (p.2.1.ribbon b.1, p.1.upward b false),
          Arrow.mk (p.2.1.coupon q))
        ((p.1.legs q false).map fun b => (l b.1 : ℕ)) ((p.1.legs q true).map fun b => (l b.1 : ℕ))
    exact (congrArg R h).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end RibbonGraphB.Diagram

end
