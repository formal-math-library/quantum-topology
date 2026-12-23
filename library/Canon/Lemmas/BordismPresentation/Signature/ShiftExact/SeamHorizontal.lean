/-
Shifts of identity 2-cells through horizontal composition and the unitors.
-/
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Loops
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Seam
import Canon.Lemmas.BordismPresentation.Signature.ShiftedHGluing

/-!
# Shifts, horizontal composition and loops

The horizontal composite of two shifts of identities is the shift by the images of the two
functions, and conjugation by a 2-cell over a mapping cylinder moves the function by the
diffeomorphism.  So a loop of an identity 1-cell, at either end of a 1-cell, shifts the surface at
the circles of that end.

## Main results

* `BordismPresentation.Signature.IsSeamShift.hcomp`.
* `BordismPresentation.Signature.IsSeamShift.conj`.
* `BordismPresentation.Signature.isSeamShift_inLoop`, `isSeamShift_outLoop`.
-/

open CategoryTheory Bicategory Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism Planar

/-- Pushing the zero function. -/
theorem pushComponents_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) : pushComponents hf 0 = 0 :=
  Finsupp.mapDomain_zero

/-- Pushing a sum. -/
theorem pushComponents_add {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (s t : ConnectedComponents X →₀ ℤ) :
    pushComponents hf (s + t) = pushComponents hf s + pushComponents hf t :=
  Finsupp.mapDomain_add

section MappingCylinder

open scoped Manifold

variable {A A' : Obj} {F G : CSig.Hom A A'}

/-- In a bordism of the class of a mapping cylinder a point of the source and its image in the
target share a component. -/
theorem targetPoint_mem_of_isMappingCylinder {x : TwoHom F G}
    {Θ : F.bordism.carrier → G.bordism.carrier}
    (h : (TwoBordism.Class.mk x.bordism).IsMappingCylinder Θ) (p : F.bordism.carrier) :
    targetPoint x (Θ p) ∈ connectedComponent (sourcePoint x p) := by
  obtain ⟨Ψ, _, _, _, hΨ, hc⟩ := h
  obtain ⟨θ, -, r, hr, hs, ht, -, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hc
  have h0 : (Manifold.halfLineMk 0).1 0 < r :=
    ((halfLine_coord_eq_zero_iff _).2 rfl).trans_lt hr
  have hsp : (θ (sourcePoint x p) : Icc (0 : ℝ) 1 × F.bordism.carrier).2 = p :=
    congrArg Prod.snd (hs (_, p) h0)
  have htp : (θ (targetPoint x (Θ p)) : Icc (0 : ℝ) 1 × F.bordism.carrier).2 = p := by
    refine (congrArg Prod.snd (ht (_, Θ p) h0)).trans ?_
    rw [← hΨ p]
    exact Ψ.symm_apply_apply p
  have hc' : Continuous fun v : Icc (0 : ℝ) 1 =>
      θ.symm ((v, p) : Icc (0 : ℝ) 1 × F.bordism.carrier) :=
    θ.symm.continuous.comp (continuous_id.prodMk continuous_const)
  refine (isPreconnected_range hc').subset_connectedComponent
    ⟨(θ (sourcePoint x p) : Icc (0 : ℝ) 1 × F.bordism.carrier).1, ?_⟩
    ⟨(θ (targetPoint x (Θ p)) : Icc (0 : ℝ) 1 × F.bordism.carrier).1, ?_⟩
  · refine Eq.trans ?_ (θ.symm_apply_apply (sourcePoint x p))
    exact congrArg θ.symm (Prod.ext rfl hsp.symm)
  · refine Eq.trans ?_ (θ.symm_apply_apply (targetPoint x (Θ p)))
    exact congrArg θ.symm (Prod.ext rfl htp.symm)

end MappingCylinder

variable {B : Bordism.ComponentwiseSignatureBordismBicategory}
  {a b c : B.toSymMonBicat.carrier} (hdet : ∀ A A', WeightsDetermine A A')

/-- The surface of a first factor includes continuously in that of a composite. -/
theorem continuous_cells_inl (f : a ⟶ b) (g : b ⟶ c) : Continuous (B.cells.inl f g) :=
  (B.cells.isGluing f g).1.1

/-- The surface of a second factor includes continuously in that of a composite. -/
theorem continuous_cells_inr (f : a ⟶ b) (g : b ⟶ c) : Continuous (B.cells.inr f g) :=
  (B.cells.isGluing f g).1.2

include hdet

/-- **Horizontal composites of shifts.** -/
theorem IsSeamShift.hcomp (hh : ∀ A A' A'', HorizontalGluingLocality A A' A'') {f : a ⟶ b}
    {g : b ⟶ c} {κ : f ⟶ f} {κ' : g ⟶ g}
    {u : ConnectedComponents (B.hom f).bordism.carrier →₀ ℤ}
    {v : ConnectedComponents (B.hom g).bordism.carrier →₀ ℤ}
    (hκ : IsSeamShift (B.hom₂ κ) u) (hκ' : IsSeamShift (B.hom₂ κ') v) :
    IsSeamShift (B.hom₂ (κ ▷ g ≫ f ◁ κ'))
      (pushComponents (continuous_cells_inl f g) u +
        pushComponents (continuous_cells_inr f g) v) := by
  obtain ⟨e, k, ρ, hk, he0, hecl, hρ⟩ := hκ
  obtain ⟨e', k', ρ', hk', he0', hecl', hρ'⟩ := hκ'
  obtain ⟨x, y, z, hx, hy, hz, hg⟩ := B.bicategoryCells.isHComp κ κ'
  obtain ⟨x₀, y₀, z₀, hx₀, hy₀, hz₀, hg₀⟩ := B.bicategoryCells.isHComp (𝟙 f) (𝟙 g)
  obtain ⟨j, j', i, i', G⟩ := exists_isHGluedBy hg
  obtain ⟨j₀, j₀', i₀, i₀', G₀⟩ := exists_isHGluedBy hg₀
  obtain ⟨σ₁, hσ₁⟩ := (isRelated_of_mk_eq_mk
    (hx₀.trans (mk_eq_hom₂_id hdet f he0 hecl).symm)).exists_shiftsBy
  obtain ⟨σ₂, hσ₂⟩ := (isRelated_of_mk_eq_mk (hk.trans hx.symm)).exists_shiftsBy
  obtain ⟨τ₁, hτ₁⟩ := (isRelated_of_mk_eq_mk
    (hy₀.trans (mk_eq_hom₂_id hdet g he0' hecl').symm)).exists_shiftsBy
  obtain ⟨τ₂, hτ₂⟩ := (isRelated_of_mk_eq_mk (hk'.trans hy.symm)).exists_shiftsBy
  obtain ⟨Φ, hΦ, -, -⟩ := G₀.exists_shiftsBy (hh _ _ _) G ((hσ₁.trans hρ).trans hσ₂)
    ((hτ₁.trans hρ').trans hτ₂)
  obtain ⟨e'', he'', he0'', hecl''⟩ := exists_id_rep (f ≫ g)
  obtain ⟨ω, hω⟩ := (isRelated_of_mk_eq_mk (show TwoClass.mk e'' = TwoClass.mk z₀ by
    rw [he'', hz₀]; simp)).exists_shiftsBy
  refine ⟨e'', z, _, hz, he0'', hecl'', (hω.trans hΦ).congr fun U _ => ?_⟩
  congr 1
  obtain ⟨-, -, -, -, -, ⟨r, hr, hsrc⟩, -⟩ := G₀.1
  have h0 := ((halfLine_coord_eq_zero_iff (Manifold.halfLineMk 0)).2 rfl).trans_lt hr
  have key : ∀ q, ω (sourcePoint e'' q) = sourcePoint z₀ q := hω.1.apply_endPoints.1
  simp only [pushComponents_add, pushComponents_zero, zero_add, add_zero, pushComponents_comp]
  congr 1
  · refine pushComponents_congr _ _ (fun p => ?_) u
    simp only [Function.comp_apply]
    rw [← hσ₁.1.apply_endPoints.1 p, σ₁.symm_apply_apply]
    rw [show j₀ (sourcePoint x₀ p) = sourcePoint z₀ (B.cells.inl f g p) from (hsrc _ h0).1 p,
      ← key, ω.symm_apply_apply]
    exact mem_connectedComponent
  · refine pushComponents_congr _ _ (fun p => ?_) v
    simp only [Function.comp_apply]
    rw [← hτ₁.1.apply_endPoints.1 p, τ₁.symm_apply_apply]
    rw [show j₀' (sourcePoint y₀ p) = sourcePoint z₀ (B.cells.inr f g p) from (hsrc _ h0).2 p,
      ← key, ω.symm_apply_apply]
    exact mem_connectedComponent

variable (hloc : ∀ A A', GluingLocality A A') (hall : ∀ A A', HasAllShifts A A')
include hloc hall

/-- **Conjugation by a 2-cell over a mapping cylinder.** -/
theorem IsSeamShift.conj {f g : a ⟶ b} {κ : f ⟶ f}
    {u : ConnectedComponents (B.hom f).bordism.carrier →₀ ℤ} (hκ : IsSeamShift (B.hom₂ κ) u)
    (e : f ≅ g) {Θ : (B.hom f).bordism.carrier → (B.hom g).bordism.carrier}
    (hΘ : (B.hom₂ e.hom).bordismClass.IsMappingCylinder Θ) (hc : Continuous Θ) :
    IsSeamShift (B.hom₂ (e.inv ≫ κ ≫ e.hom)) (pushComponents hc u) := by
  obtain ⟨κ', hκ'⟩ := exists_seamShiftCell hall g (pushComponents hc u)
  obtain ⟨x, hx⟩ := Quot.exists_rep (B.hom₂ e.hom)
  have h : κ ≫ e.hom = e.hom ≫ κ' := hκ.comp_comm hdet hloc hall hκ' (x := x) hx (by
    rw [pushComponents_comp]
    refine pushComponents_congr _ _ (fun p => ?_) u
    have hm := targetPoint_mem_of_isMappingCylinder (x := x) (Θ := Θ)
      (show (TwoBordism.Class.mk x.bordism).IsMappingCylinder Θ by
        rw [show TwoBordism.Class.mk x.bordism = (B.hom₂ e.hom).bordismClass from
          congrArg TwoClass.bordismClass hx]
        exact hΘ) p
    exact connectedComponent_eq hm ▸ mem_connectedComponent)
  rwa [h, e.inv_hom_id_assoc]

variable (hh : ∀ A A' A'', HorizontalGluingLocality A A' A'')
include hh

omit hall hloc hdet hh in
/-- Two points of the collar of an end over one circle point share a component. -/
theorem mem_connectedComponent_collar {Y Q : Type*} [TopologicalSpace Y] [TopologicalSpace Q]
    {col : EuclideanHalfSpace 1 × Q → Y} (hc : Continuous col) (t t' : EuclideanHalfSpace 1)
    (q : Q) : col (t, q) ∈ connectedComponent (col (t', q)) :=
  (isPreconnected_range (hc.comp (Continuous.prodMk_left q))).subset_connectedComponent
    ⟨t', rfl⟩ ⟨t, rfl⟩

/-- **A loop at the target** shifts the surface at the circles of its outgoing end. -/
theorem isSeamShift_outLoop (g : a ⟶ b) {κ : 𝟙 b ⟶ 𝟙 b}
    {v : ConnectedComponents (B.obj b).manifold.carrier →₀ ℤ}
    (hκ : IsSeamShift (B.hom₂ κ) (pushComponents (continuous_inPoint (B.hom (𝟙 b))) v)) :
    IsSeamShift (B.hom₂ (outLoop g κ))
      (pushComponents (continuous_outPoint (B.hom g)) v) := by
  obtain ⟨Θ, hΘ, -, hline⟩ := B.cells.rightUnitor g
  have hΘc : Continuous Θ := by
    obtain ⟨Ψ, _, _, _, hΨ, -⟩ := hΘ
    rw [← show (⇑Ψ : _ → _) = Θ from funext hΨ]
    exact Ψ.continuous
  have hh' := (isSeamShift_id g).hcomp hdet hh hκ
  rw [show 𝟙 g ▷ 𝟙 b ≫ g ◁ κ = g ◁ κ by simp] at hh'
  have hcj := hh'.conj hdet hloc hall (ρ_ g) hΘ hΘc
  rw [show pushComponents (continuous_outPoint (B.hom g)) v = pushComponents hΘc
      (pushComponents (continuous_cells_inl g (𝟙 b)) 0 +
        pushComponents (continuous_cells_inr g (𝟙 b))
          (pushComponents (continuous_inPoint (B.hom (𝟙 b))) v)) from ?_]
  · exact hcj
  simp only [pushComponents_zero, zero_add, pushComponents_comp]
  refine pushComponents_congr _ _ (fun y => ?_) v
  obtain ⟨-, ⟨t', ht'⟩, -⟩ := hline (Manifold.halfLineMk 0) y
  simp only [Function.comp_apply]
  rw [show Θ (B.cells.inr g (𝟙 b) (inPoint (B.hom (𝟙 b)) y)) = _ from ht']
  exact mem_connectedComponent_collar
    (B.hom g).bordism.isLocalDiffeomorph_outCollar.contMDiff.continuous _ t' y

/-- **A loop at the source** shifts the surface at the circles of its incoming end. -/
theorem isSeamShift_inLoop (f : a ⟶ b) {κ : 𝟙 a ⟶ 𝟙 a}
    {v : ConnectedComponents (B.obj a).manifold.carrier →₀ ℤ}
    (hκ : IsSeamShift (B.hom₂ κ) (pushComponents (continuous_inPoint (B.hom (𝟙 a))) v)) :
    IsSeamShift (B.hom₂ (inLoop κ f))
      (pushComponents (continuous_inPoint (B.hom f)) v) := by
  obtain ⟨Θ, hΘ, -, hline⟩ := B.cells.leftUnitor f
  have hΘc : Continuous Θ := by
    obtain ⟨Ψ, _, _, _, hΨ, -⟩ := hΘ
    rw [← show (⇑Ψ : _ → _) = Θ from funext hΨ]
    exact Ψ.continuous
  have hh' := hκ.hcomp hdet hh (isSeamShift_id f)
  rw [show κ ▷ f ≫ 𝟙 a ◁ 𝟙 f = κ ▷ f by simp] at hh'
  have hcj := hh'.conj hdet hloc hall (λ_ f) hΘ hΘc
  rw [show pushComponents (continuous_inPoint (B.hom f)) v = pushComponents hΘc
      (pushComponents (continuous_cells_inl (𝟙 a) f)
          (pushComponents (continuous_inPoint (B.hom (𝟙 a))) v) +
        pushComponents (continuous_cells_inr (𝟙 a) f) 0) from ?_]
  · exact hcj
  simp only [pushComponents_zero, add_zero, pushComponents_comp]
  refine pushComponents_congr _ _ (fun y => ?_) v
  obtain ⟨⟨t', ht'⟩, -, -⟩ := hline (Manifold.halfLineMk 0) y
  simp only [Function.comp_apply]
  rw [show Θ (B.cells.inl (𝟙 a) f (inPoint (B.hom (𝟙 a)) y)) = _ from ht']
  exact mem_connectedComponent_collar
    (B.hom f).bordism.isLocalDiffeomorph_inCollar.contMDiff.continuous _ t' y

end BordismPresentation.Signature
