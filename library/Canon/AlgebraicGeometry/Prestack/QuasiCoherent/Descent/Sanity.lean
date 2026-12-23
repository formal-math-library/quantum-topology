import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Descent
import Mathlib.CategoryTheory.Sites.Descent.DescentData
import Mathlib.Tactic.DefEqTransformations

section

universe u₁ v₁ u₂ v₂ w v u

open CategoryTheory Limits Opposite Pseudofunctor.LocallyDiscreteOpToCat

namespace CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type u₁} [Category.{v₁} C] {G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₂, u₂}}

set_option backward.isDefEq.respectTransparency false in
/-- `g^*` of a composite of gluing maps is the composite of their pullbacks. -/
theorem pullHom_comp_pullHom {X₁ X₂ X₃ : C} {M₁ : G.obj (.mk (op X₁))} {M₂ : G.obj (.mk (op X₂))}
    {M₃ : G.obj (.mk (op X₃))} {Y : C} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {f₃ : Y ⟶ X₃}
    (a : (G.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (G.map f₂.op.toLoc).toFunctor.obj M₂)
    (b : (G.map f₂.op.toLoc).toFunctor.obj M₂ ⟶ (G.map f₃.op.toLoc).toFunctor.obj M₃)
    {Y' : C} (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (gf₃ : Y' ⟶ X₃)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) (h₃ : g ≫ f₃ = gf₃) :
    pullHom (a ≫ b) g gf₁ gf₃ h₁ h₃ = pullHom a g gf₁ gf₂ h₁ h₂ ≫ pullHom b g gf₂ gf₃ h₂ h₃ := by
  simp only [pullHom, Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.map_comp, Category.assoc,
    Cat.Hom.inv_hom_id_toNatTrans_app_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- `g^*` of an identity is an identity. -/
theorem pullHom_id_eq {X : C} {M : G.obj (.mk (op X))} {Y : C} {f₁ : Y ⟶ X} {Y' : C}
    (g : Y' ⟶ Y) (gf : Y' ⟶ X) (h : g ≫ f₁ = gf) :
    pullHom (𝟙 ((G.map f₁.op.toLoc).toFunctor.obj M)) g gf gf h h = 𝟙 _ := by
  simp only [pullHom, Cat.Hom.comp_toFunctor, Functor.comp_obj, CategoryTheory.Functor.map_id,
    Category.id_comp, Cat.Hom.hom_inv_id_toNatTrans_app]

/-- `pullHom` only depends on the map `g` (transport along `g = g'`). -/
theorem pullHom_congr_map {X₁ X₂ : C} {M₁ : G.obj (.mk (op X₁))} {M₂ : G.obj (.mk (op X₂))}
    {Y : C} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (G.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (G.map f₂.op.toLoc).toFunctor.obj M₂)
    {Y' : C} {g g' : Y' ⟶ Y} (e : g = g') (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) :
    pullHom φ g gf₁ gf₂ h₁ h₂ = pullHom φ g' gf₁ gf₂ (e ▸ h₁) (e ▸ h₂) := by
  subst e
  rfl

end CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace AlgebraicGeometry.AffineCoverDescentData

variable {F : Pseudofunctor (LocallyDiscrete AffineScheme.{u}ᵒᵖ) Cat.{v, w}} {S S' : Scheme.{u}}
  {f : S' ⟶ S} [IsAffine S'] [IsAffineHom f] [Flat f] [Surjective f]

variable (f) in
/-- The swap `(a, b) ↦ (b, a)` of `S' ×_S S'`. -/
noncomputable def swapS : pullback f f ⟶ pullback f f :=
  pullback.lift (pullback.snd f f) (pullback.fst f f) pullback.condition.symm

variable (f) in
/-- `(a, b) ↦ (a, b, a)`, `S' ×_S S' → S' ×_S S' ×_S S'`. -/
noncomputable def sigmaS : pullback f f ⟶ pullback (pullback.snd f f) (pullback.fst f f) :=
  pullback.lift (𝟙 _) (swapS f) (by simp only [Category.id_comp, swapS, pullback.lift_fst])

variable (f) in
/-- `(a, b) ↦ (b, a, b)`, `S' ×_S S' → S' ×_S S' ×_S S'`. -/
noncomputable def sigmaS' : pullback f f ⟶ pullback (pullback.snd f f) (pullback.fst f f) :=
  pullback.lift (swapS f) (𝟙 _) (by simp only [swapS, pullback.lift_snd, Category.id_comp])

/-- The gluing map `φ` of a descent datum has left inverse `swap^* φ`: `swap^* φ ∘ φ = id`
(pull the cocycle back along `(a, b) ↦ (a, b, a)` and use `Δ^* φ = id`). -/
theorem hom_comp_pullHom_swap (D : AffineCoverDescentData F f) :
    D.hom ≫ pullHom D.hom (AffineScheme.ofHom (swapS f)) (snd f) (fst f)
      (congrArg (AffineScheme.ofHom (X := pullback f f) (Y := S'))
        (pullback.lift_fst (pullback.snd f f) (pullback.fst f f) _))
      (congrArg (AffineScheme.ofHom (X := pullback f f) (Y := S'))
        (pullback.lift_snd (pullback.snd f f) (pullback.fst f f) _)) = 𝟙 _ := by
  have e₁₂ : AffineScheme.ofHom (sigmaS f) ≫ p₁₂ f = 𝟙 _ :=
    congrArg (AffineScheme.ofHom (X := pullback f f) (Y := pullback f f))
      (pullback.lift_fst (𝟙 _) (swapS f) _)
  have e₂₃ : AffineScheme.ofHom (sigmaS f) ≫ p₂₃ f = AffineScheme.ofHom (swapS f) :=
    congrArg (AffineScheme.ofHom (X := pullback f f) (Y := pullback f f))
      (pullback.lift_snd (𝟙 _) (swapS f) _)
  have e₁₃ : AffineScheme.ofHom (sigmaS f) ≫ p₁₃ f =
      fst f ≫ AffineScheme.ofHom (pullback.diagonal f) := by
    show AffineScheme.ofHom (sigmaS f ≫ pullback.lift (pullback.fst _ _ ≫ pullback.fst f f)
      (pullback.snd _ _ ≫ pullback.snd f f) _) =
        AffineScheme.ofHom (pullback.fst f f ≫ pullback.diagonal f)
    congr 1
    apply pullback.hom_ext <;>
      simp only [sigmaS, swapS, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.diagonal_fst,
        pullback.diagonal_snd, Category.id_comp, Category.comp_id]
  have h₁ : AffineScheme.ofHom (sigmaS f) ≫ (p₁₂ f ≫ fst f) = fst f := by
    rw [← Category.assoc, e₁₂, Category.id_comp]
  have h₂ : AffineScheme.ofHom (sigmaS f) ≫ (p₁₂ f ≫ snd f) = snd f := by
    rw [← Category.assoc, e₁₂, Category.id_comp]
  have h₃ : AffineScheme.ofHom (sigmaS f) ≫ (p₂₃ f ≫ snd f) = fst f := by
    rw [← Category.assoc, e₂₃]
    exact congrArg (AffineScheme.ofHom (X := pullback f f) (Y := S'))
      (pullback.lift_snd (pullback.snd f f) (pullback.fst f f) _)
  have hc := congrArg (fun ψ : (F.map (p₁₂ f ≫ fst f).op.toLoc).toFunctor.obj D.obj ⟶
      (F.map (p₂₃ f ≫ snd f).op.toLoc).toFunctor.obj D.obj =>
    pullHom ψ (AffineScheme.ofHom (sigmaS f)) (fst f) (fst f) h₁ h₃) D.cocycle
  have hcond : p₂₃ f ≫ fst f = p₁₂ f ≫ snd f :=
    (congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f)) (Y := S'))
      (pullback.condition (f := pullback.snd f f) (g := pullback.fst f f))).symm
  have h13a : p₁₃ f ≫ fst f = p₁₂ f ≫ fst f :=
    congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f)) (Y := S'))
      (pullback.lift_fst (pullback.fst _ _ ≫ pullback.fst f f)
        (pullback.snd _ _ ≫ pullback.snd f f) _)
  have h13b : p₁₃ f ≫ snd f = p₂₃ f ≫ snd f :=
    congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f)) (Y := S'))
      (pullback.lift_snd (pullback.fst _ _ ≫ pullback.fst f f)
        (pullback.snd _ _ ≫ pullback.snd f f) _)
  have hΔ₁ : AffineScheme.ofHom (pullback.diagonal f) ≫ fst f = 𝟙 _ :=
    congrArg AffineScheme.ofHom (pullback.diagonal_fst f)
  have hΔ₂ : AffineScheme.ofHom (pullback.diagonal f) ≫ snd f = 𝟙 _ :=
    congrArg AffineScheme.ofHom (pullback.diagonal_snd f)
  beta_reduce at hc
  have kA := (pullHom_pullHom D.hom (p₁₂ f) (p₁₂ f ≫ fst f) (p₁₂ f ≫ snd f)
    (AffineScheme.ofHom (sigmaS f)) (fst f) (snd f) rfl rfl h₁ h₂).trans
      ((pullHom_congr_map D.hom e₁₂ (fst f) (snd f) _ _).trans (pullHom_id D.hom))
  have kB := (pullHom_pullHom D.hom (p₂₃ f) (p₁₂ f ≫ snd f) (p₂₃ f ≫ snd f)
    (AffineScheme.ofHom (sigmaS f)) (snd f) (fst f) hcond rfl h₂ h₃).trans
      (pullHom_congr_map D.hom e₂₃ (snd f) (fst f) _ _)
  have kC := (pullHom_pullHom D.hom (p₁₃ f) (p₁₂ f ≫ fst f) (p₂₃ f ≫ snd f)
    (AffineScheme.ofHom (sigmaS f)) (fst f) (fst f) h13a h13b h₁ h₃).trans
      ((pullHom_congr_map D.hom e₁₃ (fst f) (fst f) _ _).trans
        ((pullHom_pullHom D.hom (AffineScheme.ofHom (pullback.diagonal f)) (𝟙 _) (𝟙 _)
          (fst f) (fst f) (fst f) hΔ₁ hΔ₂ (Category.comp_id _) (Category.comp_id _)).symm.trans
          ((congrArg (fun ψ : (F.map (𝟙 (AffineScheme.of S')).op.toLoc).toFunctor.obj D.obj ⟶
              (F.map (𝟙 (AffineScheme.of S')).op.toLoc).toFunctor.obj D.obj =>
            pullHom ψ (fst f) (fst f) (fst f) (Category.comp_id _) (Category.comp_id _))
              D.pullHom_diagonal).trans (pullHom_id_eq (fst f) (fst f) (Category.comp_id _)))))
  exact (congrArg₂ (· ≫ ·) kA kB).symm.trans ((pullHom_comp_pullHom _ _
    (AffineScheme.ofHom (sigmaS f)) (fst f) (snd f) (fst f) h₁ h₂ h₃).symm.trans (hc.trans kC))

/-- The gluing map `φ` of a descent datum has right inverse `swap^* φ`: `φ ∘ swap^* φ = id`
(pull the cocycle back along `(a, b) ↦ (b, a, b)`); with `hom_comp_pullHom_swap`, `φ` is an
isomorphism, as descent data require. -/
theorem pullHom_swap_comp_hom (D : AffineCoverDescentData F f) :
    pullHom D.hom (AffineScheme.ofHom (swapS f)) (snd f) (fst f)
      (congrArg (AffineScheme.ofHom (X := pullback f f) (Y := S'))
        (pullback.lift_fst (pullback.snd f f) (pullback.fst f f) _))
      (congrArg (AffineScheme.ofHom (X := pullback f f) (Y := S'))
        (pullback.lift_snd (pullback.snd f f) (pullback.fst f f) _)) ≫ D.hom = 𝟙 _ := by
  have e₁₂ : AffineScheme.ofHom (sigmaS' f) ≫ p₁₂ f = AffineScheme.ofHom (swapS f) :=
    congrArg (AffineScheme.ofHom (X := pullback f f) (Y := pullback f f))
      (pullback.lift_fst (swapS f) (𝟙 _) _)
  have e₂₃ : AffineScheme.ofHom (sigmaS' f) ≫ p₂₃ f = 𝟙 _ :=
    congrArg (AffineScheme.ofHom (X := pullback f f) (Y := pullback f f))
      (pullback.lift_snd (swapS f) (𝟙 _) _)
  have e₁₃ : AffineScheme.ofHom (sigmaS' f) ≫ p₁₃ f =
      snd f ≫ AffineScheme.ofHom (pullback.diagonal f) := by
    show AffineScheme.ofHom (sigmaS' f ≫ pullback.lift (pullback.fst _ _ ≫ pullback.fst f f)
      (pullback.snd _ _ ≫ pullback.snd f f) _) =
        AffineScheme.ofHom (pullback.snd f f ≫ pullback.diagonal f)
    congr 1
    apply pullback.hom_ext <;>
      simp only [sigmaS', swapS, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.diagonal_fst,
        pullback.diagonal_snd, Category.id_comp, Category.comp_id]
  have h₁ : AffineScheme.ofHom (sigmaS' f) ≫ (p₁₂ f ≫ fst f) = snd f := by
    rw [← Category.assoc, e₁₂]
    exact congrArg (AffineScheme.ofHom (X := pullback f f) (Y := S'))
      (pullback.lift_fst (pullback.snd f f) (pullback.fst f f) _)
  have h₂ : AffineScheme.ofHom (sigmaS' f) ≫ (p₁₂ f ≫ snd f) = fst f := by
    rw [← Category.assoc, e₁₂]
    exact congrArg (AffineScheme.ofHom (X := pullback f f) (Y := S'))
      (pullback.lift_snd (pullback.snd f f) (pullback.fst f f) _)
  have h₃ : AffineScheme.ofHom (sigmaS' f) ≫ (p₂₃ f ≫ snd f) = snd f := by
    rw [← Category.assoc, e₂₃, Category.id_comp]
  have hc := congrArg (fun ψ : (F.map (p₁₂ f ≫ fst f).op.toLoc).toFunctor.obj D.obj ⟶
      (F.map (p₂₃ f ≫ snd f).op.toLoc).toFunctor.obj D.obj =>
    pullHom ψ (AffineScheme.ofHom (sigmaS' f)) (snd f) (snd f) h₁ h₃) D.cocycle
  have hcond : p₂₃ f ≫ fst f = p₁₂ f ≫ snd f :=
    (congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f)) (Y := S'))
      (pullback.condition (f := pullback.snd f f) (g := pullback.fst f f))).symm
  have h13a : p₁₃ f ≫ fst f = p₁₂ f ≫ fst f :=
    congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f)) (Y := S'))
      (pullback.lift_fst (pullback.fst _ _ ≫ pullback.fst f f)
        (pullback.snd _ _ ≫ pullback.snd f f) _)
  have h13b : p₁₃ f ≫ snd f = p₂₃ f ≫ snd f :=
    congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f)) (Y := S'))
      (pullback.lift_snd (pullback.fst _ _ ≫ pullback.fst f f)
        (pullback.snd _ _ ≫ pullback.snd f f) _)
  have hΔ₁ : AffineScheme.ofHom (pullback.diagonal f) ≫ fst f = 𝟙 _ :=
    congrArg AffineScheme.ofHom (pullback.diagonal_fst f)
  have hΔ₂ : AffineScheme.ofHom (pullback.diagonal f) ≫ snd f = 𝟙 _ :=
    congrArg AffineScheme.ofHom (pullback.diagonal_snd f)
  beta_reduce at hc
  have kA := (pullHom_pullHom D.hom (p₁₂ f) (p₁₂ f ≫ fst f) (p₁₂ f ≫ snd f)
    (AffineScheme.ofHom (sigmaS' f)) (snd f) (fst f) rfl rfl h₁ h₂).trans
      (pullHom_congr_map D.hom e₁₂ (snd f) (fst f) _ _)
  have kB := (pullHom_pullHom D.hom (p₂₃ f) (p₁₂ f ≫ snd f) (p₂₃ f ≫ snd f)
    (AffineScheme.ofHom (sigmaS' f)) (fst f) (snd f) hcond rfl h₂ h₃).trans
      ((pullHom_congr_map D.hom e₂₃ (fst f) (snd f) _ _).trans (pullHom_id D.hom))
  have kC := (pullHom_pullHom D.hom (p₁₃ f) (p₁₂ f ≫ fst f) (p₂₃ f ≫ snd f)
    (AffineScheme.ofHom (sigmaS' f)) (snd f) (snd f) h13a h13b h₁ h₃).trans
      ((pullHom_congr_map D.hom e₁₃ (snd f) (snd f) _ _).trans
        ((pullHom_pullHom D.hom (AffineScheme.ofHom (pullback.diagonal f)) (𝟙 _) (𝟙 _)
          (snd f) (snd f) (snd f) hΔ₁ hΔ₂ (Category.comp_id _) (Category.comp_id _)).symm.trans
          ((congrArg (fun ψ : (F.map (𝟙 (AffineScheme.of S')).op.toLoc).toFunctor.obj D.obj ⟶
              (F.map (𝟙 (AffineScheme.of S')).op.toLoc).toFunctor.obj D.obj =>
            pullHom ψ (snd f) (snd f) (snd f) (Category.comp_id _) (Category.comp_id _))
              D.pullHom_diagonal).trans (pullHom_id_eq (snd f) (snd f) (Category.comp_id _)))))
  exact (congrArg₂ (· ≫ ·) kA kB).symm.trans ((pullHom_comp_pullHom _ _
    (AffineScheme.ofHom (sigmaS' f)) (snd f) (fst f) (snd f) h₁ h₂ h₃).symm.trans (hc.trans kC))

/-- The two maps `S' ×_S S' → S' → S` agree. -/
theorem snd_ofHom_eq {S S' : Scheme.{u}} (f : S' ⟶ S) [IsAffine S] [IsAffine S']
    [IsAffineHom f] :
    snd f ≫ AffineScheme.ofHom f = fst f ≫ AffineScheme.ofHom f :=
  (congrArg (AffineScheme.ofHom (X := pullback f f) (Y := S)) pullback.condition).symm

/-- For `S` affine, a Mathlib descent datum along the one-element family
`AffineScheme.ofHom f`, read as an `AffineCoverDescentData` (the gluing map over `S' ×_S S'`). -/
noncomputable def ofDescentData [IsAffine S]
    (D : F.DescentData (fun _ : Unit => AffineScheme.ofHom f)) :
    AffineCoverDescentData F f where
  obj := D.obj ()
  hom := D.hom (fst f ≫ AffineScheme.ofHom f) (fst f) (snd f) rfl (snd_ofHom_eq f)
  pullHom_diagonal := by
    have hΔ₁ : AffineScheme.ofHom (pullback.diagonal f) ≫ fst f = 𝟙 _ :=
      congrArg AffineScheme.ofHom (pullback.diagonal_fst f)
    have hΔ₂ : AffineScheme.ofHom (pullback.diagonal f) ≫ snd f = 𝟙 _ :=
      congrArg AffineScheme.ofHom (pullback.diagonal_snd f)
    rw [D.pullHom_hom (AffineScheme.ofHom (pullback.diagonal f)) _ (AffineScheme.ofHom f)
      (by rw [← Category.assoc, hΔ₁, Category.id_comp]) _ _ rfl (snd_ofHom_eq f) _ _ hΔ₁ hΔ₂]
    exact D.hom_self _ _ (Category.id_comp _)
  cocycle := by
    have hq := snd_ofHom_eq f
    have hcond : p₂₃ f ≫ fst f = p₁₂ f ≫ snd f :=
      (congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f))
        (Y := S')) (pullback.condition (f := pullback.snd f f) (g := pullback.fst f f))).symm
    have h13a : p₁₃ f ≫ fst f = p₁₂ f ≫ fst f :=
      congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f))
        (Y := S')) (pullback.lift_fst (pullback.fst _ _ ≫ pullback.fst f f)
          (pullback.snd _ _ ≫ pullback.snd f f) _)
    have h13b : p₁₃ f ≫ snd f = p₂₃ f ≫ snd f :=
      congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f))
        (Y := S')) (pullback.lift_snd (pullback.fst _ _ ≫ pullback.fst f f)
          (pullback.snd _ _ ≫ pullback.snd f f) _)
    set q₃ := p₁₂ f ≫ fst f ≫ AffineScheme.ofHom f with hq₃
    have e₁ : (p₁₂ f ≫ fst f) ≫ AffineScheme.ofHom f = q₃ := Category.assoc _ _ _
    have e₂ : (p₁₂ f ≫ snd f) ≫ AffineScheme.ofHom f = q₃ := by rw [Category.assoc, hq]
    have e₃ : (p₂₃ f ≫ snd f) ≫ AffineScheme.ofHom f = q₃ := by
      rw [Category.assoc, hq, ← Category.assoc, hcond, Category.assoc, hq]
    rw [D.pullHom_hom (p₁₂ f) _ q₃ rfl _ _ rfl hq _ _ rfl rfl,
      D.pullHom_hom (p₂₃ f) _ q₃
        (by rw [← Category.assoc, hcond, Category.assoc, hq]) _ _ rfl hq _ _ hcond rfl,
      D.pullHom_hom (p₁₃ f) _ q₃
        (by rw [← Category.assoc, h13a, Category.assoc]) _ _ rfl hq _ _ h13a h13b]
    exact D.hom_comp q₃ _ _ _ e₁ e₂ e₃

/-- Degenerate case, `S` affine: every `X ∈ F(S)` gives a descent datum with object `f^* X` and
gluing map the canonical comparison `p₁^* f^* X ≅ (f p₁)^* X = (f p₂)^* X ≅ p₂^* f^* X`
(the normalisation and the cocycle condition hold for it). -/
theorem ofDescentData_ofObj [IsAffine S] (X : F.obj (.mk (op (AffineScheme.of S)))) :
    (ofDescentData (f := f) (.ofObj X)).obj =
        (F.map (AffineScheme.ofHom f).op.toLoc).toFunctor.obj X ∧
      (ofDescentData (f := f) (.ofObj X)).hom =
        (F.mapComp' (AffineScheme.ofHom f).op.toLoc (fst f).op.toLoc
          (fst f ≫ AffineScheme.ofHom f).op.toLoc (by grind)).inv.toNatTrans.app X ≫
        (F.mapComp' (AffineScheme.ofHom f).op.toLoc (snd f).op.toLoc
          (fst f ≫ AffineScheme.ofHom f).op.toLoc
          (by rw [← snd_ofHom_eq f]; grind)).hom.toNatTrans.app X :=
  ⟨rfl, rfl⟩

end AlgebraicGeometry.AffineCoverDescentData

end
