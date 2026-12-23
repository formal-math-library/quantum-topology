/-
The pentagon equation of the circle.
-/
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Model.CircleReflection
import Canon.Lemmas.BordismPresentation.Model.ReflectedPastings
import Canon.Lemmas.BordismPresentation.Model.AxialRigidity

/-!
# The pentagon equation of the circle

In an axial model the isomorphisms which keep the points with real value have the class of the
cylinder.  So two cells which carry a reflection alike are equal when the source has an axial
model whose points with real value are the fixed points of the reflection.  The source of the
pentagon equation is, up to structure cells, the tree of three pairs of pants, which has such a
model, and both sides carry its reflection alike.

## Main results

* `BordismPresentation.Model.eq_of_isReflectedCell_of_fixed`: reflected cells are unique.
* `BordismPresentation.Model.pentagonLaw_of_isReflectedCell`: the pentagon equation of a standard
  pair of pants with an associator which commutes with the reflections.
* `BordismPresentation.Model.BuildInput.IsCircleInput.pentagon`: the law of the circle.
-/

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismB (mapGlue)
open scoped Manifold ContDiff ComplexConjugate CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Model

/-- Cells which carry a reflection alike are equal, if the source has an axial model in which
the points with real value are the fixed points of the reflection. -/
theorem eq_of_isReflectedCell_of_fixed {X : CobBicat 1} {f g : X ⟶ CobBicat.of circle}
    {η θ : f ⟶ g} {ρ : X.as.carrier → X.as.carrier} {ρ' : Circle → Circle}
    {τ : BordismB.carrier f → BordismB.carrier f} {τ' : BordismB.carrier g → BordismB.carrier g}
    {ι : BordismB.carrier f → ℂ} {cen : X.as.carrier → ℂ} {dir : X.as.carrier → Circle} {r : ℝ}
    (h : IsAxialModel (M := X.as) f ι cen dir r) (hfix : ∀ x, (ι x).im = 0 ↔ τ x = x)
    (hη : IsReflectedCell η ρ ρ' τ τ') (hθ : IsReflectedCell θ ρ ρ' τ τ') : η = θ := by
  obtain ⟨p, rfl, hp⟩ := hη.exists_mapCyl
  obtain ⟨q, rfl, hq⟩ := hθ.exists_mapCyl
  have e := ofDiffeo_eq_id_of_real h (q.trans p.symm) fun x hx => by
    rw [hfix] at hx ⊢
    rw [CollarDiffeo.trans_apply]
    refine p.toDiffeomorph.injective ?_
    show p (τ (p.symm (q x))) = p (p.symm (q x))
    rw [hp, p.apply_symm_apply, ← hq, hx]
  show Class.ofDiffeo p = Class.ofDiffeo q
  have hq' : q = (q.trans p.symm).trans p := CollarDiffeo.ext fun x => by simp
  conv_rhs => rw [hq', ← Class.vcomp_ofDiffeo, e, Class.id_vcomp]

section Tree

variable {mul : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier mul → ℂ} {σ : BordismB.carrier mul → BordismB.carrier mul}
  (hs : IsStandardPants mul ι) (hσ : ∀ p, ι (σ p) = conj (ι p))
  (hm : IsReflection mul (Sum.map circleConj circleConj) circleConj σ)

include hs hσ hm

/-- **Reflected cells out of the tree of three pairs of pants are equal.** -/
theorem eq_of_isReflectedCell_leftTree₃
    {g : (((CobBicat.of circle).sum (CobBicat.of circle)).sum (CobBicat.of circle)).sum
      (CobBicat.of circle) ⟶ CobBicat.of circle}
    {η θ : homSum (homSum mul (𝟙 _) ≫ mul) (𝟙 _) ≫ mul ⟶ g}
    {τ' : BordismB.carrier g → BordismB.carrier g}
    (hη : IsReflectedCell η
      (Sum.map (Sum.map (Sum.map circleConj circleConj) circleConj) circleConj) circleConj
      (mapGlue (Sum.map (mapGlue (Sum.map σ (cylinderReflection circle circleConj)) σ)
        (cylinderReflection circle circleConj)) σ) τ')
    (hθ : IsReflectedCell θ
      (Sum.map (Sum.map (Sum.map circleConj circleConj) circleConj) circleConj) circleConj
      (mapGlue (Sum.map (mapGlue (Sum.map σ (cylinderReflection circle circleConj)) σ)
        (cylinderReflection circle circleConj)) σ) τ') : η = θ := by
  have hid : IsReflection (𝟙 (CobBicat.of circle)) circleConj circleConj
      (cylinderReflection (CobBicat.of circle).as circleConj) :=
    isReflection_id involutive_circleConj
  obtain ⟨κ₁, hκ₁, hc₁, ho₁⟩ := exists_conjModel_ring (ρ₀ := 1 / 12) (by norm_num) (by norm_num)
  obtain ⟨κ₂, hκ₂, hc₂, ho₂⟩ :=
    exists_conjModel_ring (ρ₀ := 1 / 12 / 12) (by norm_num) (by norm_num)
  obtain ⟨κT, cT, dT, hT, hcT, hoT⟩ := exists_conjModel_legs hs hσ hm hid hs.isAxialModel hκ₁ hσ
    hc₁ (fun p _ => hs.outCollar_eq_polar p) ho₁
  obtain ⟨κ, cen, dir, hκ, hc, -⟩ :=
    exists_conjModel_legs hs hσ ((hm.sum hid).comp hm) hid hT hκ₂ hcT hc₂ hoT ho₂
  exact eq_of_isReflectedCell_of_fixed hκ (fun x =>
    ⟨fun hx => hκ.isPlanarEmbedding.1 ((hc x).trans (Complex.conj_eq_iff_im.2 hx)),
      fun hx => Complex.conj_eq_iff_im.1 ((hc x).symm.trans (congrArg κ hx))⟩) hη hθ

/-- **The pentagon equation**, as soon as the associator carries reflection to reflection. -/
theorem pentagonLaw_of_isReflectedCell
    {α : (tensorAssociator 1).tensorHom mul (𝟙 (CobBicat.of circle)) ≫ mul ≅
      (tensorAssociator 1).assocApp (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle) ≫
        (tensorAssociator 1).tensorHom (𝟙 (CobBicat.of circle)) mul ≫ mul}
    (hα : IsReflectedCell α.hom (Sum.map (Sum.map circleConj circleConj) circleConj) circleConj
      (mapGlue (Sum.map σ (cylinderReflection circle circleConj)) σ)
      (mapGlue (cylinderReflection ((tensorAssociator 1).tensorObj
          ((tensorAssociator 1).tensorObj (CobBicat.of circle) (CobBicat.of circle))
          (CobBicat.of circle)).as
          (Sum.map (Sum.map circleConj circleConj) circleConj))
        (mapGlue (Sum.map (cylinderReflection circle circleConj) σ) σ))) :
    Pseudomonoid.PentagonLaw (pentagonator 1) mul α := by
  refine pentagonLaw_of_reflectedCell_unique hm hα fun {g η θ τ'} hη hθ => ?_
  have hid : IsReflection (𝟙 (CobBicat.of circle)) circleConj circleConj
      (cylinderReflection circle circleConj) := isReflection_id involutive_circleConj
  have h₁ := hm.sum hid
  have h₃ := h₁.sum hid
  let A : CobBicat 1 := CobBicat.of circle
  let e : (tensorAssociator 1).tensorHom ((tensorAssociator 1).tensorHom mul (𝟙 A)) (𝟙 A) ≫
        (tensorAssociator 1).tensorHom mul (𝟙 A) ≫ mul ≅
      (tensorAssociator 1).tensorHom ((tensorAssociator 1).tensorHom mul (𝟙 A) ≫ mul) (𝟙 A) ≫ mul :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (tensorator (tensorAssociator 1).tensor _ mul (𝟙 A) (𝟙 A) ≪≫
      (tensorAssociator 1).tensorHomIso (Iso.refl _) (λ_ (𝟙 A))) mul
  have he := (isReflectedCell_associator h₃ h₁ hm).inv.comp
    (isReflectedCell_whiskerRight hm (IsReflectedCell.trans
      (isReflectedCell_tensorator h₁ hm hid hid)
      (isReflectedCell_tensorHomIso (e := Iso.refl _) (e' := λ_ (𝟙 A))
        (isReflectedCell_id (h₁.comp hm)) (isReflectedCell_leftUnitor hid))))
  refine (cancel_epi e.inv).1 ?_
  exact eq_of_isReflectedCell_leftTree₃ hs hσ hm
    ((IsReflectedCell.inv (e := e) he).comp hη) ((IsReflectedCell.inv (e := e) he).comp hθ)

end Tree

/-- **The built data satisfy the pentagon equation.** -/
theorem BuildInput.IsCircleInput.pentagon {I : BuildInput} (hI : I.IsCircleInput) :
    Pseudomonoid.PentagonLaw (BordismBicat 1).monoidal.pentagonator I.mul I.assoc := by
  obtain ⟨ι, κ, ⟨-, -, W, ι₀, hW, hWW, hιι⟩, -, σ, δ, hσ, -, hα, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  exact pentagonLaw_of_isReflectedCell hW hσ (isReflection_pants hW hσ)
    (isReflectedCell_of_isAssociatorClass hW hσ hα)

end BordismPresentation.Model
