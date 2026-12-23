/-
Systems turned inside the tetrahedra of the layers and carried along the collars.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteUnion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerPieces
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.JoinFigure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.TetrahedraChange

/-!
# The moved system of the layers

A regular oriented system whose tetrahedra outside a part are smooth at their inner points stays
regular when each of these is changed by a diffeomorphism of the model with compact support inside
it, and then when the bordism is moved by a diffeomorphism that follows both collars.  The part is
not changed, and the figure of the moved system is the moved figure.

## Main results

* `FieldTheoryResults.Orbifold.isRegular_map_bordismEquiv`: moved along the collars.
* `FieldTheoryResults.Orbifold.innerFigure_map_bordismEquiv`: its figure.
* `FieldTheoryResults.Orbifold.exists_turnedOutside`: changed outside a part.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory RibbonGraphB DGGPR DefectTQFT
open DefectTQFT.TetraSystem DefectTQFT.DualModel
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- A system carried in two steps is carried by the composite. -/
theorem system_map_map (e f : V.carrier ≃ₜ V.carrier)
    (he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    (hf : f '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    (hef : e.trans f '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier) :
    (T.map e he).map f hf = T.map (e.trans f) hef := rfl

variable {ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier} (hψ : CGP.IsBordismEquiv V V ψ)
  {hB : ψ.toHomeomorph '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}

include hψ in
/-- **A diffeomorphism that follows the collars keeps systems regular.** -/
theorem isRegular_map_bordismEquiv (hT : T.IsRegular) : (T.map ψ.toHomeomorph hB).IsRegular where
  chart_regular t p hp := by
    obtain ⟨hl, ho⟩ := hT.chart_regular t p hp
    have he : (T.map ψ.toHomeomorph hB).chart t = ψ ∘ T.chart t :=
      funext fun q => T.chart_map _ _ t q
    rw [he]
    exact ⟨hl.comp _ _ (ψ.isLocalDiffeomorph _),
      (hψ.1 _).comp ho (ψ.mdifferentiable (by simp) _) (hl.mdifferentiableAt (by simp))⟩
  sew_regular a b hab := by
    have he : (T.map ψ.toHomeomorph hB).sew a b = ψ ∘ T.sew a b :=
      funext fun q => T.sew_map _ _ a b q
    rw [he]
    exact (hT.sew_regular a b hab).comp _ _ (ψ.isLocalDiffeomorph _)
  collar_regular a ha := by
    obtain ⟨δ, hδ, h⟩ := collar_regular_comp hT (k := ψ) (V := V)
      (iP := id) (iQ := id) (Diffeomorph.refl (𝓡 2) P.carrier ∞).isLocalDiffeomorph
      (Diffeomorph.refl (𝓡 2) Q.carrier ∞).isLocalDiffeomorph hψ.2.1 hψ.2.2 ha
    have hc : (T.map ψ.toHomeomorph hB).chart a.1 = ψ ∘ T.chart a.1 :=
      funext fun q => T.chart_map _ _ a.1 q
    rw [hc]
    exact ⟨δ, hδ, h⟩

section Figure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {hB' : ψ.toHomeomorph '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}

/-- **The figure of a system moved by a diffeomorphism** is the moved figure. -/
theorem innerFigure_map_bordismEquiv (hT : T.IsRegular) (d : T.DualData C) :
    (d.map ψ.toHomeomorph hB').innerFigure = d.innerFigure.map ψ := by
  rw [innerFigure_map_dualData hT (fun x _ => ψ.mdifferentiable (by simp) x) d]
  simp only [DualData.innerFigure]
  refine congrArg₂ (· ⊔ ·) (iSup_congr fun t => ?_)
    (iSup_congr fun a => iSup_congr fun b => iSup_congr fun _ => ?_)
  · rw [show (T.map ψ.toHomeomorph hB').chart t = ψ ∘ T.chart t from
      funext fun q => T.chart_map _ _ t q]
    rfl
  · rw [show (T.map ψ.toHomeomorph hB').sew a b = ψ ∘ T.sew a b from
      funext fun q => T.sew_map _ _ a b q]
    rfl

end Figure

/-- **A system changed outside a part.**  The change fixes the part and the boundary; followed by
the map that made the system regular it keeps it regular. -/
theorem exists_turnedOutside (core : Set (Fin T.card)) {e k : V.carrier ≃ₜ V.carrier}
    {he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    (hreg : (T.map e he).IsRegular) (hor : (T.map e he).IsOriented V.orientation)
    (heq : ∀ y ∉ cellPart T core, e y = k y)
    (hsmooth : ∀ t ∉ core, ∀ p ∈ openTetrahedron,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (k ∘ T.chart t) p)
    (H : Fin T.card → (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKo : K ⊆ openTetrahedron)
    (hH : ∀ t, ∀ p ∉ K, H t p = p) (hcore : ∀ t ∈ core, ∀ p, H t p = p)
    (hdet : ∀ t x, 0 < (fderiv ℝ (H t) x).det) :
    ∃ (h : V.carrier ≃ₜ V.carrier)
      (hhe : h.trans e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier),
      (∀ y ∈ (𝓡∂ (2 + 1)).boundary V.carrier, h y = y) ∧
      (∀ t p, bary p ∈ stdSimplex ℝ (Fin 4) → h (T.chart t p) = T.chart t (H t p)) ∧
      (∀ y ∈ cellPart T core, h y = y) ∧
      (∀ y ∉ cellPart T core, h.trans e y = h.trans k y) ∧
      (T.map (h.trans e) hhe).IsRegular := by
  obtain ⟨h, hhB, hfix, hform⟩ :=
    Rigidity.exists_tetrahedraChange T (fun t => (H t).toHomeomorph) hK hKo hH
  have hpart : ∀ y ∈ cellPart T core, h y = y := fun y hy => by
    obtain ⟨t, ht, w, rfl⟩ := mem_iUnion₂.1 hy
    have hw : bary (∑ i, w i • vertex i) = ⇑w := bary_combination _ w.2.2
    have hm : bary (∑ i, w i • vertex i) ∈ stdSimplex ℝ (Fin 4) := hw.symm ▸ w.2
    have hc : T.chart t (∑ i, w i • vertex i) = T.cell t w :=
      (T.chart_of_mem hm).trans (congrArg (T.cell t) (Subtype.ext hw))
    have := hform t _ hm
    rw [show (H t).toHomeomorph (∑ i, w i • vertex i) = ∑ i, w i • vertex i from hcore t ht _,
      hc] at this
    exact this
  have hout : ∀ y ∉ cellPart T core, h y ∉ cellPart T core := fun y hy hm =>
    hy (by rwa [← h.injective (hpart _ hm)])
  have hhe : h.trans e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier := by
    show (fun y => e (h y)) '' _ = _
    rw [← image_image (g := e) (f := h), hhB, he]
  refine ⟨h, hhe, hfix, hform, hpart, fun y hy => heq _ (hout y hy), ?_⟩
  -- the change of the regular system
  set h₁ := e.symm.trans (h.trans e)
  have hB₁ : h₁ '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier := by
    show (fun y => h.trans e (e.symm y)) '' _ = _
    rw [← image_image (g := h.trans e) (f := e.symm)]
    refine (congrArg _ ?_).trans hhe
    conv_lhs => rw [← he]
    rw [image_image]
    simp
  have hform₁ : ∀ (t : Fin T.card) p, bary p ∈ stdSimplex ℝ (Fin 4) →
      h₁ ((T.map e he).chart t p) = (T.map e he).chart t (H t p) := fun t p hp => by
    refine (congrArg h₁ (T.chart_map e he t p)).trans (Eq.trans ?_ (T.chart_map e he t _).symm)
    show e (h (e.symm (e _))) = _
    rw [e.symm_apply_apply, hform t p hp]
    rfl
  have hopen : ∀ t p, p ∈ openTetrahedron → H t p ∈ openTetrahedron := fun t p hp => by
    by_cases hk : H t p ∈ K
    · exact hKo hk
    · rwa [← (H t).injective (hH t _ hk)] at hp
  have hchart : ∀ t ∉ core, ∀ q ∈ openTetrahedron,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ ((T.map e he).chart t) q :=
    fun t ht q hq => (hsmooth t ht q hq).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_openTetrahedron.mem_nhds hq] with r hr
      exact (T.chart_map e he t r).trans
        (heq _ fun hm => ht (mem_of_chart_mem_cellPart T hr hm))
  have h₂ : ((T.map e he).map h₁ hB₁).IsRegular :=
    Rigidity.isRegular_map_of_change (T := T.map e he) hform₁ hK hKo hH hdet
      (fun t p hp => by
        by_cases ht : t ∈ core
        · rw [hcore t ht]
          exact hreg.chart_regular t p hp
        · have hq := hopen t p (Rigidity.regularSet_subset_openTetrahedron hp)
          exact ⟨hchart t ht _ hq, hor.preservesAt t hq (hchart t ht _ hq)⟩)
      hreg.sew_regular hreg.collar_regular
  have htr : e.trans h₁ = h.trans e := Homeomorph.ext fun y => by
    show e (h (e.symm (e y))) = _
    rw [e.symm_apply_apply]
    rfl
  have key : ∀ (f : V.carrier ≃ₜ V.carrier) (hf : f '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier),
      e.trans h₁ = f → (T.map f hf).IsRegular := by
    rintro f hf rfl
    exact system_map_map e h₁ he hB₁ hf ▸ h₂
  exact key _ hhe htr

end FieldTheoryResults.Orbifold

end
