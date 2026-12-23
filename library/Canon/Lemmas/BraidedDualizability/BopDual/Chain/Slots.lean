/-
A monoidal isomorphism between two legs is crossed when it is crossed on the factors.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Chain.Crossing
import Canon.Lemmas.BraidedDualizability.BopDual.Frame

/-!
# Crossings on the factors of a product

A monoidal isomorphism between two legs out of a product of three monoidal categories is crossed
as soon as it crosses at the objects of each factor
(`BraidedDualizability.Chain.isCrossed_of_slots₃`): crossings are multiplicative.
-/

namespace BraidedDualizability.Chain

open CategoryTheory MonoidalCategory PrTensor BrDual

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

attribute [local instance] sectLMonoidal sectRMonoidal sectLCompMonoidal sectRCompMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
  (F : C × D ⥤ E) [F.Monoidal]

/-- Two unit isomorphisms past an object, one after the other, make the unit isomorphism. -/
theorem tensorCross_unit (p : C) :
    CrossesSquare (λ_ (𝟙_ C)).hom (𝟙 p)
      (tensorCross ((λ_ p).hom ≫ (ρ_ p).inv) ((λ_ p).hom ≫ (ρ_ p).inv))
      ((λ_ p).hom ≫ (ρ_ p).inv) := by
  unfold CrossesSquare
  simp only [tensorCross]
  monoidal

/-- Crossings through the first leg are multiplicative. -/
theorem crossesSquare_crossFirst_tensor {Z Z' Z'' : Center C} (φ : Z ⊗ Z' ⟶ Z'') (p : C × D) :
    CrossesSquare (μ (Prod.sectL C (𝟙_ D) ⋙ F) Z.1 Z'.1 ≫
        (Prod.sectL C (𝟙_ D) ⋙ F).map φ.f) (𝟙 (F.obj p))
      (tensorCross (crossFirst F Z p) (crossFirst F Z' p)) (crossFirst F Z'' p) := by
  let f : ∀ W : Center C, (W.1, 𝟙_ D) ⊗ p ⟶ p ⊗ (W.1, 𝟙_ D) := fun W =>
    Prod.mkHom (W.2.β p.1).hom ((λ_ p.2).hom ≫ (ρ_ p.2).inv)
  have h₁ := conjMap_tensorCross F (f Z) (f Z')
  have h₂ : CrossesSquare (z := (Z.1, 𝟙_ D) ⊗ (Z'.1, 𝟙_ D)) (z' := (Z''.1, 𝟙_ D))
      (Prod.mkHom φ.f (λ_ (𝟙_ D)).hom) (𝟙 p) (tensorCross (f Z) (f Z')) (f Z'') := by
    refine Prod.ext ?_ (tensorCross_unit p.2)
    have := crossesSquare_halfBraiding φ p.1
    rw [← tensorCross_halfBraiding] at this
    exact this
  have h₃ := h₂.map F
  rw [F.map_id] at h₃
  have h₄ := h₁.comp h₃
  rw [Category.comp_id] at h₄
  have he : μ (Prod.sectL C (𝟙_ D) ⋙ F) Z.1 Z'.1 ≫ (Prod.sectL C (𝟙_ D) ⋙ F).map φ.f =
      μ F (Z.1, 𝟙_ D) (Z'.1, 𝟙_ D) ≫ F.map (Prod.mkHom φ.f (λ_ (𝟙_ D)).hom) := by
    change (μ F (Z.1, 𝟙_ D) (Z'.1, 𝟙_ D) ≫
      F.map (Prod.mkHom (𝟙 (Z.1 ⊗ Z'.1)) (λ_ (𝟙_ D)).hom)) ≫
        F.map (Prod.mkHom φ.f (𝟙 (𝟙_ D))) = _
    rw [Category.assoc, ← F.map_comp]
    exact congrArg (fun t => μ F (Z.1, 𝟙_ D) (Z'.1, 𝟙_ D) ≫ F.map t)
      (Prod.ext (Category.id_comp _) (Category.comp_id _))
  rw [he]
  exact h₄

/-- Crossings through the second leg are multiplicative. -/
theorem crossesSquare_crossSecond_tensor {Z Z' Z'' : Center D} (φ : Z ⊗ Z' ⟶ Z'') (p : C × D) :
    CrossesSquare (μ (Prod.sectR (𝟙_ C) D ⋙ F) Z.1 Z'.1 ≫
        (Prod.sectR (𝟙_ C) D ⋙ F).map φ.f) (𝟙 (F.obj p))
      (tensorCross (crossSecond F Z p) (crossSecond F Z' p)) (crossSecond F Z'' p) := by
  let f : ∀ W : Center D, (𝟙_ C, W.1) ⊗ p ⟶ p ⊗ (𝟙_ C, W.1) := fun W =>
    Prod.mkHom ((λ_ p.1).hom ≫ (ρ_ p.1).inv) (W.2.β p.2).hom
  have h₁ := conjMap_tensorCross F (f Z) (f Z')
  have h₂ : CrossesSquare (z := (𝟙_ C, Z.1) ⊗ (𝟙_ C, Z'.1)) (z' := (𝟙_ C, Z''.1))
      (Prod.mkHom (λ_ (𝟙_ C)).hom φ.f) (𝟙 p) (tensorCross (f Z) (f Z')) (f Z'') := by
    refine Prod.ext (tensorCross_unit p.1) ?_
    have := crossesSquare_halfBraiding φ p.2
    rw [← tensorCross_halfBraiding] at this
    exact this
  have h₃ := h₂.map F
  rw [F.map_id] at h₃
  have h₄ := h₁.comp h₃
  rw [Category.comp_id] at h₄
  have he : μ (Prod.sectR (𝟙_ C) D ⋙ F) Z.1 Z'.1 ≫ (Prod.sectR (𝟙_ C) D ⋙ F).map φ.f =
      μ F (𝟙_ C, Z.1) (𝟙_ C, Z'.1) ≫ F.map (Prod.mkHom (λ_ (𝟙_ C)).hom φ.f) := by
    change (μ F (𝟙_ C, Z.1) (𝟙_ C, Z'.1) ≫
      F.map (Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (Z.1 ⊗ Z'.1)))) ≫
        F.map (Prod.mkHom (𝟙 (𝟙_ C)) φ.f) = _
    rw [Category.assoc, ← F.map_comp]
    exact congrArg (fun t => μ F (𝟙_ C, Z.1) (𝟙_ C, Z'.1) ≫ F.map t)
      (Prod.ext (Category.comp_id _) (Category.id_comp _))
  rw [he]
  exact h₄

variable {V : Type u₄} [Category.{v₄} V] [MonoidalCategory V]
  {R : V ⥤ Center C} {L : V ⥤ Center D} [R.Monoidal] [L.Monoidal]
  (σ : firstLeg R F ≅ secondLeg L F)

omit [MonoidalCategory V] [R.Monoidal] [L.Monoidal] in
/-- A crossed object has crossed isomorphic objects. -/
theorem crossesSquare_of_iso {v v' : V} (i : v ≅ v') (p : C × D)
    (h : CrossesSquare (σ.hom.app v) (𝟙 (F.obj p)) (crossFirst F (R.obj v) p)
      (crossSecond F (L.obj v) p)) :
    CrossesSquare (σ.hom.app v') (𝟙 (F.obj p)) (crossFirst F (R.obj v') p)
      (crossSecond F (L.obj v') p) := by
  have hR : CrossesSquare ((firstLeg R F).map i.inv) (𝟙 (F.obj p))
      (crossFirst F (R.obj v') p) (crossFirst F (R.obj v) p) := by
    have := (CrossesSquare.map F (z := ((R.obj v').1, 𝟙_ D)) (z' := ((R.obj v).1, 𝟙_ D))
      (p := p) (p' := p) (e := Prod.mkHom (R.map i.inv).f (𝟙 _)) (d := 𝟙 p)
      (f := Prod.mkHom ((R.obj v').2.β p.1).hom ((λ_ p.2).hom ≫ (ρ_ p.2).inv))
      (g := Prod.mkHom ((R.obj v).2.β p.1).hom ((λ_ p.2).hom ≫ (ρ_ p.2).inv))
      (Prod.ext (crossesSquare_halfBraiding (R.map i.inv) p.1) (CrossesSquare.refl _)))
    rw [F.map_id] at this
    exact this
  have hL : CrossesSquare ((secondLeg L F).map i.hom) (𝟙 (F.obj p))
      (crossSecond F (L.obj v) p) (crossSecond F (L.obj v') p) := by
    have := (CrossesSquare.map F (z := (𝟙_ C, (L.obj v).1)) (z' := (𝟙_ C, (L.obj v').1))
      (p := p) (p' := p) (e := Prod.mkHom (𝟙 _) (L.map i.hom).f) (d := 𝟙 p)
      (f := Prod.mkHom ((λ_ p.1).hom ≫ (ρ_ p.1).inv) ((L.obj v).2.β p.2).hom)
      (g := Prod.mkHom ((λ_ p.1).hom ≫ (ρ_ p.1).inv) ((L.obj v').2.β p.2).hom)
      (Prod.ext (CrossesSquare.refl _) (crossesSquare_halfBraiding (L.map i.hom) p.2)))
    rw [F.map_id] at this
    exact this
  have h' := (hR.comp h).comp hL
  have he : ((firstLeg R F).map i.inv ≫ σ.hom.app v) ≫ (secondLeg L F).map i.hom =
      σ.hom.app v' := by
    rw [Category.assoc, ← σ.hom.naturality i.hom, ← Functor.map_comp_assoc, i.inv_hom_id,
      (firstLeg R F).map_id, Category.id_comp]
  rw [Category.comp_id, Category.comp_id] at h'
  exact he ▸ h'

/-- A tensor product of crossed objects is crossed. -/
theorem crossesSquare_of_tensor [NatTrans.IsMonoidal σ.hom] {v v' : V} (p : C × D)
    (h : CrossesSquare (σ.hom.app v) (𝟙 (F.obj p)) (crossFirst F (R.obj v) p)
      (crossSecond F (L.obj v) p))
    (h' : CrossesSquare (σ.hom.app v') (𝟙 (F.obj p)) (crossFirst F (R.obj v') p)
      (crossSecond F (L.obj v') p)) :
    CrossesSquare (σ.hom.app (v ⊗ v')) (𝟙 (F.obj p)) (crossFirst F (R.obj (v ⊗ v')) p)
      (crossSecond F (L.obj (v ⊗ v')) p) := by
  have hR : μ (firstLeg R F) v v' = μ (Prod.sectL C (𝟙_ D) ⋙ F) (R.obj v).1 (R.obj v').1 ≫
      (Prod.sectL C (𝟙_ D) ⋙ F).map (μ R v v').f := by
    change _ ≫ (Prod.sectL C (𝟙_ D) ⋙ F).map (_ ≫ _) = _
    exact congrArg (fun t => μ (Prod.sectL C (𝟙_ D) ⋙ F) (R.obj v).1 (R.obj v').1 ≫
      (Prod.sectL C (𝟙_ D) ⋙ F).map t) (Category.id_comp _)
  have hL : μ (secondLeg L F) v v' = μ (Prod.sectR (𝟙_ C) D ⋙ F) (L.obj v).1 (L.obj v').1 ≫
      (Prod.sectR (𝟙_ C) D ⋙ F).map (μ L v v').f := by
    change _ ≫ (Prod.sectR (𝟙_ C) D ⋙ F).map (_ ≫ _) = _
    exact congrArg (fun t => μ (Prod.sectR (𝟙_ C) D ⋙ F) (L.obj v).1 (L.obj v').1 ≫
      (Prod.sectR (𝟙_ C) D ⋙ F).map t) (Category.id_comp _)
  have hμ₁ := crossesSquare_crossFirst_tensor F (μ R v v') p
  have hμ₂ := crossesSquare_crossSecond_tensor F (μ L v v') p
  rw [← hR] at hμ₁
  rw [← hL] at hμ₂
  exact CrossesSquare.of_tensor hμ₁ hμ₂ h h' (NatTrans.IsMonoidal.tensor (τ := σ.hom) v v')

variable {V₁ : Type u₄} [Category.{v₄} V₁] [MonoidalCategory V₁]
  {V₂ : Type u₅} [Category.{v₅} V₂] [MonoidalCategory V₂]
  {V₃ : Type u₆} [Category.{v₆} V₃] [MonoidalCategory V₃]
  {R₃ : V₁ × (V₂ × V₃) ⥤ Center C} {L₃ : V₁ × (V₂ × V₃) ⥤ Center D} [R₃.Monoidal] [L₃.Monoidal]

/-- A monoidal isomorphism of legs out of a product of three categories is crossed when it
crosses at the objects of each factor. -/
theorem isCrossed_of_slots₃ (τ : firstLeg R₃ F ≅ secondLeg L₃ F) [NatTrans.IsMonoidal τ.hom]
    (h₁ : ∀ a p, CrossesSquare (τ.hom.app (a, (𝟙_ V₂, 𝟙_ V₃))) (𝟙 (F.obj p))
      (crossFirst F (R₃.obj (a, (𝟙_ V₂, 𝟙_ V₃))) p)
      (crossSecond F (L₃.obj (a, (𝟙_ V₂, 𝟙_ V₃))) p))
    (h₂ : ∀ b p, CrossesSquare (τ.hom.app (𝟙_ V₁, (b, 𝟙_ V₃))) (𝟙 (F.obj p))
      (crossFirst F (R₃.obj (𝟙_ V₁, (b, 𝟙_ V₃))) p)
      (crossSecond F (L₃.obj (𝟙_ V₁, (b, 𝟙_ V₃))) p))
    (h₃ : ∀ c p, CrossesSquare (τ.hom.app (𝟙_ V₁, (𝟙_ V₂, c))) (𝟙 (F.obj p))
      (crossFirst F (R₃.obj (𝟙_ V₁, (𝟙_ V₂, c))) p)
      (crossSecond F (L₃.obj (𝟙_ V₁, (𝟙_ V₂, c))) p)) :
    IsCrossed F τ where
  isMonoidal := inferInstance
  cross := by
    rintro ⟨a, b, c⟩ p
    have h := crossesSquare_of_iso F τ
      (Iso.prod (ρ_ a ≪≫ Iso.refl a) (Iso.prod (λ_ b) (λ_ c)) :
        (a ⊗ 𝟙_ V₁, (𝟙_ V₂ ⊗ b, 𝟙_ V₃ ⊗ c)) ≅ (a, (b, c))) p
      (crossesSquare_of_tensor F τ (v := (a, (𝟙_ V₂, 𝟙_ V₃))) (v' := (𝟙_ V₁, (b, c))) p (h₁ a p)
        (crossesSquare_of_iso F τ
          (Iso.prod (λ_ (𝟙_ V₁)) (Iso.prod (ρ_ b) (λ_ c)) :
            (𝟙_ V₁ ⊗ 𝟙_ V₁, (b ⊗ 𝟙_ V₂, 𝟙_ V₃ ⊗ c)) ≅ (𝟙_ V₁, (b, c))) p
          (crossesSquare_of_tensor F τ (v := (𝟙_ V₁, (b, 𝟙_ V₃)))
            (v' := (𝟙_ V₁, (𝟙_ V₂, c))) p (h₂ b p) (h₃ c p))))
    unfold CrossesSquare at h
    rw [id_tensorHom, tensorHom_id] at h
    exact h.symm

end BraidedDualizability.Chain
