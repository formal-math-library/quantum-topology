/-
Shifts of identity 2-cells.
-/
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Vertical

/-!
# Shifts of identity 2-cells

A 2-cell of a componentwise-signature bordism bicategory over the class of a cylinder is the
identity shifted by a function of the components of the surface, and composing with it shifts a
2-cell at an end.  So these shifts add, and they slide through a 2-cell wherever the two functions
agree on its components.

## Main results

* `BordismPresentation.Signature.exists_seamShiftCell`, `exists_isSeamShift`: realisation, and
  every cell over a cylinder class.
* `BordismPresentation.Signature.IsSeamShift.unique`, `IsSeamShift.comp`: shifts add.
* `BordismPresentation.Signature.IsSeamShift.hom₂_comp_left`, `hom₂_comp_right`, `comp_comm`.
-/

open scoped Manifold ContDiff
open CategoryTheory Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

/-- Pushing functions of components is functorial. -/
theorem pushComponents_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : Y → Z} (hf : Continuous f) (hg : Continuous g)
    (s : ConnectedComponents X →₀ ℤ) :
    pushComponents hg (pushComponents hf s) = pushComponents (hg.comp hf) s := by
  simp only [pushComponents, ← Finsupp.mapDomain_comp]
  refine Finsupp.mapDomain_congr fun c _ => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

/-- Maps which send every point into one component push functions of components alike. -/
theorem pushComponents_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : X → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ∈ connectedComponent (g x)) (s : ConnectedComponents X →₀ ℤ) :
    pushComponents hf s = pushComponents hg s := by
  refine Finsupp.mapDomain_congr fun c _ => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact ConnectedComponents.coe_eq_coe'.2 (h x)

variable {B : Bordism.ComponentwiseSignatureBordismBicategory} {a b : B.toSymMonBicat.carrier}
  {f g : a ⟶ b}

/-- The identity 2-cell is a representative of weight zero over the class of a cylinder. -/
theorem exists_id_rep (f : a ⟶ b) : ∃ e : TwoHom (B.hom f) (B.hom f),
    TwoClass.mk e = B.hom₂ (𝟙 f) ∧ e.bounding.HasZeroSignature ∧
      TwoBordism.Class.mk e.bordism = TwoBordism.Class.id (B.hom f).bordism := by
  obtain ⟨e, he, h0⟩ := B.bicategoryCells.hom₂_id f
  exact ⟨e, he, h0, (congrArg TwoClass.bordismClass he).trans (B.cells.hom₂_id f)⟩

/-- The identity is the shift by zero. -/
theorem isSeamShift_id (f : a ⟶ b) : IsSeamShift (B.hom₂ (𝟙 f)) 0 := by
  obtain ⟨e, he, h0, hcl⟩ := exists_id_rep f
  exact ⟨e, e, _, he, h0, hcl, (ShiftsBy.refl e).congr fun U _ => by
    simp [pushComponents]⟩

/-- A shift of the identity lies over the class of the cylinder. -/
theorem IsSeamShift.bordismClass {κ : f ⟶ f}
    {u : ConnectedComponents (B.hom f).bordism.carrier →₀ ℤ}
    (h : IsSeamShift (B.hom₂ κ) u) :
    (B.hom₂ κ).bordismClass = (B.hom₂ (𝟙 f)).bordismClass := by
  obtain ⟨e, k, ψ, hk, -, hcl, hψ⟩ := h
  rw [← hk, B.cells.hom₂_id f, ← hcl]
  exact (TwoBordism.Class.mk_eq_mk_iff.2 ⟨ψ, hψ.1⟩).symm

/-- Every function of the components of a surface is the shift of a 2-cell. -/
theorem exists_seamShiftCell (hall : ∀ A A', HasAllShifts A A') (f : a ⟶ b)
    (u : ConnectedComponents (B.hom f).bordism.carrier →₀ ℤ) :
    ∃ κ : f ⟶ f, IsSeamShift (B.hom₂ κ) u := by
  obtain ⟨e, -, h0, hcl⟩ := exists_id_rep f
  obtain ⟨k, ψ, hψ⟩ := hall _ _ e (pushComponents (continuous_sourcePoint e) u)
  exact ⟨B.hom₂.symm (TwoClass.mk k), e, k, ψ, (B.hom₂.apply_symm_apply _).symm, h0, hcl, hψ⟩

/-- Every 2-cell over the class of a cylinder is a shift of the identity. -/
theorem exists_isSeamShift {κ : f ⟶ f}
    (hκ : (B.hom₂ κ).bordismClass = (B.hom₂ (𝟙 f)).bordismClass) :
    ∃ u, IsSeamShift (B.hom₂ κ) u := by
  obtain ⟨e, he, h0, hcl⟩ := exists_id_rep f
  obtain ⟨k, hk⟩ := Quot.exists_rep (B.hom₂ κ)
  obtain ⟨ψ, hψ⟩ := TwoBordism.Class.mk_eq_mk_iff.1 (show
    TwoBordism.Class.mk e.bordism = TwoBordism.Class.mk k.bordism from
      (congrArg TwoClass.bordismClass he).trans (hκ.symm.trans
        (congrArg TwoClass.bordismClass hk).symm))
  obtain ⟨s, hs⟩ := exists_shiftsBy e k ψ hψ
  obtain ⟨u, rfl⟩ := Finsupp.mapDomain_surjective
    (f := (continuous_sourcePoint e).connectedComponentsMap) (fun c => by
      obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
      have hr : IsReached e.bordism := TwoBordism.Equiv.isReached
        (TwoBordism.Class.mk_eq_mk_iff.1 hcl.symm) (isReached_cylinder _)
      obtain ⟨q, hq, hqw⟩ := (TwoBordism.isReached_iff _).1 hr w
      rcases hq with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨p, ConnectedComponents.coe_eq_coe'.2 hqw⟩
      · refine ⟨p, ConnectedComponents.coe_eq_coe'.2 ?_⟩
        have h := targetPoint_mem_of_class_eq_id hcl p
        rw [connectedComponent_eq hqw]
        exact connectedComponent_eq h ▸ mem_connectedComponent) s
  exact ⟨u, e, k, ψ, hk, h0, hcl, hs⟩

variable (hdet : ∀ A A', WeightsDetermine A A') (hloc : ∀ A A', GluingLocality A A')
include hdet hloc

/-- Composing with a shift of the identity at the source shifts there. -/
theorem IsSeamShift.hom₂_comp_left {κ : f ⟶ f}
    {u : ConnectedComponents (B.hom f).bordism.carrier →₀ ℤ} (hκ : IsSeamShift (B.hom₂ κ) u)
    {η : f ⟶ g} {x x' : TwoHom (B.hom f) (B.hom g)} (hx : TwoClass.mk x = B.hom₂ η)
    {ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      x'.bordism.carrier} (hs : ShiftsBy ψ (pushComponents (continuous_sourcePoint x) u)) :
    B.hom₂ (κ ≫ η) = TwoClass.mk x' :=
  eq_of_isVComp_seamShift_left (hdet _ _) (hloc _ _) hκ (fun e he hcl => by
    rw [mk_eq_hom₂_id hdet _ he hcl, hx]
    simpa using B.bicategoryCells.isVComp (𝟙 f) η) hs
    (hx.symm ▸ B.bicategoryCells.isVComp κ η)

/-- Composing with a shift of the identity at the target shifts there. -/
theorem IsSeamShift.hom₂_comp_right {κ : g ⟶ g}
    {u : ConnectedComponents (B.hom g).bordism.carrier →₀ ℤ} (hκ : IsSeamShift (B.hom₂ κ) u)
    {η : f ⟶ g} {x x' : TwoHom (B.hom f) (B.hom g)} (hx : TwoClass.mk x = B.hom₂ η)
    {ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      x'.bordism.carrier} (hs : ShiftsBy ψ (pushComponents (continuous_targetPoint x) u)) :
    B.hom₂ (η ≫ κ) = TwoClass.mk x' :=
  eq_of_isVComp_seamShift_right (hdet _ _) (hloc _ _) hκ (fun e he hcl => by
    rw [mk_eq_hom₂_id hdet _ he hcl, hx]
    simpa using B.bicategoryCells.isVComp η (𝟙 g)) hs
    (hx.symm ▸ B.bicategoryCells.isVComp η κ)

/-- Shifts slide through a 2-cell when they agree on its components. -/
theorem IsSeamShift.comp_comm (hall : ∀ A A', HasAllShifts A A') {κ : f ⟶ f} {κ' : g ⟶ g}
    {u : ConnectedComponents (B.hom f).bordism.carrier →₀ ℤ}
    {u' : ConnectedComponents (B.hom g).bordism.carrier →₀ ℤ}
    (hκ : IsSeamShift (B.hom₂ κ) u) (hκ' : IsSeamShift (B.hom₂ κ') u') {η : f ⟶ g}
    {x : TwoHom (B.hom f) (B.hom g)} (hx : TwoClass.mk x = B.hom₂ η)
    (he : pushComponents (continuous_sourcePoint x) u =
      pushComponents (continuous_targetPoint x) u') :
    κ ≫ η = η ≫ κ' := by
  obtain ⟨x', ψ, hψ⟩ := hall _ _ x (pushComponents (continuous_sourcePoint x) u)
  refine B.hom₂.injective ((hκ.hom₂_comp_left hdet hloc hx hψ).trans ?_)
  exact (hκ'.hom₂_comp_right hdet hloc hx (he ▸ hψ)).symm

/-- The shift determines the 2-cell. -/
theorem IsSeamShift.unique (hall : ∀ A A', HasAllShifts A A') {κ κ' : f ⟶ f}
    {u : ConnectedComponents (B.hom f).bordism.carrier →₀ ℤ}
    (hκ : IsSeamShift (B.hom₂ κ) u) (hκ' : IsSeamShift (B.hom₂ κ') u) : κ = κ' := by
  obtain ⟨e, he, -, hcl⟩ := exists_id_rep f
  simpa using hκ.comp_comm hdet hloc hall hκ' he
    (pushComponents_congr _ _ (fun p => by
      have := targetPoint_mem_of_class_eq_id hcl p
      exact connectedComponent_eq this ▸ mem_connectedComponent) u)

/-- Shifts add. -/
theorem IsSeamShift.comp {κ κ' : f ⟶ f}
    {u u' : ConnectedComponents (B.hom f).bordism.carrier →₀ ℤ}
    (hall : ∀ A A', HasAllShifts A A')
    (hκ : IsSeamShift (B.hom₂ κ) u) (hκ' : IsSeamShift (B.hom₂ κ') u') :
    IsSeamShift (B.hom₂ (κ ≫ κ')) (u + u') := by
  obtain ⟨e, k, ψ, hk, h0, hcl, hψ⟩ := id hκ
  obtain ⟨k', ρ, hρ⟩ := hall _ _ k (pushComponents (continuous_targetPoint k) u')
  refine ⟨e, k', _, (hκ'.hom₂_comp_right hdet hloc hk hρ).symm, h0, hcl,
    (hψ.trans hρ).congr fun U _ => ?_⟩
  congr 1
  rw [pushComponents_comp, pushComponents, pushComponents, pushComponents,
    Finsupp.mapDomain_add]
  congr 1
  refine pushComponents_congr _ _ (fun p => ?_) u'
  show sourcePoint e p ∈ connectedComponent (ψ.symm (targetPoint k p))
  rw [← hψ.1.apply_endPoints.2 p, ψ.symm_apply_apply]
  exact connectedComponent_eq (targetPoint_mem_of_class_eq_id hcl p) ▸ mem_connectedComponent

end BordismPresentation.Signature
