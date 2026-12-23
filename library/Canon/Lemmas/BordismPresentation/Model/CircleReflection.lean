/-
The reflections of the surfaces of the circle and the associator as a reflected cell.
-/
import Canon.Lemmas.Bordism.CircleCellsTwist
import Canon.Lemmas.Bordism.CircleWitnesses
import Canon.Lemmas.Bordism.ProductLines
import Canon.Lemmas.BordismPresentation.Model.ReflectedPastings

/-!
# The reflections of the circle

The reflection of the circle is inversion, complex conjugation on the unit circle.  Complex
conjugation in a standard model is a reflection of a pair of pants over it, and the maps which the
definition of an associator class names are the canonical reflections of the glued surfaces, so
this class is a reflected cell.  A surface glued into the legs of a pair of pants has an axial
model in which its canonical reflection is conjugation.

## Main results

* `BordismPresentation.Model.isReflection_pants`: the model.
* `isReflectedCell_of_isAssociatorClass`: the cell.
* `exists_conjModel_ring`, `exists_conjModel_legs`: axial models with conjugation.
-/

open CategoryTheory Bicategory
open Function
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open Manifold (halfLineMk halfLineCoord)
open PlanarDomain (polar)
open scoped Manifold ContDiff ComplexConjugate CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Model

/-- The reflection of the circle: inversion, which is complex conjugation on the unit circle. -/
def circleConj : (CobBicat.of circle).as.carrier → (CobBicat.of circle).as.carrier :=
  (Inv.inv : Circle → Circle)

/-- The reflection of the circle is an involution. -/
theorem involutive_circleConj : Involutive circleConj :=
  inv_inv (G := Circle)

variable {m : (tensorAssociator 1).tensorObj (CobBicat.of circle) (CobBicat.of circle) ⟶
    CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ}
  {σ : BordismB.carrier m → BordismB.carrier m}

/-- Complex conjugation in a standard model is a reflection of a pair of pants. -/
theorem isReflection_pants (hs : IsStandardPants m ι) (hσ : ∀ p, ι (σ p) = conj (ι p)) :
    IsReflection m (Sum.map circleConj circleConj) circleConj σ where
  involutive p := hs.1.1 (by rw [hσ, hσ, Complex.conj_conj])
  inCollar_eq t y := hs.1.1 (by
    rcases y with w | w
    · refine (hσ _).trans (((congrArg conj (hs.2.2.1 (t, w))).trans ?_).trans
        (hs.2.2.1 (t, (Inv.inv : Circle → Circle) w)).symm)
      rw [map_add, map_mul, Complex.conj_ofReal]
      exact congrArg₂ (· + ·) (by simp [Complex.conj_ofNat])
        (congrArg (_ * ·) (Circle.coe_inv_eq_conj w).symm)
    · refine (hσ _).trans (((congrArg conj (hs.2.2.2.1 (t, w))).trans ?_).trans
        (hs.2.2.2.1 (t, (Inv.inv : Circle → Circle) w)).symm)
      rw [map_add, map_mul, Complex.conj_ofReal]
      exact congrArg₂ (· + ·) (by simp [Complex.conj_ofNat])
        (congrArg (_ * ·) (Circle.coe_inv_eq_conj w).symm))
  outCollar_eq t w := hs.1.1 (by
    refine (hσ _).trans (((congrArg conj (hs.2.2.2.2 (t, w))).trans ?_).trans
      (hs.2.2.2.2 (t, (Inv.inv : Circle → Circle) w)).symm)
    rw [map_mul, Complex.conj_ofReal]
    exact congrArg (_ * ·) (Circle.coe_inv_eq_conj w).symm)

/-- The reflection of the circle is continuous. -/
theorem continuous_circleConj : Continuous circleConj :=
  (continuous_inv : Continuous (Inv.inv : Circle → Circle))

/-- The reflection of the circle fixes no nonempty open set pointwise. -/
theorem dense_circleConj_ne : Dense {x | circleConj x ≠ x} :=
  isCircleSystem_id.dense_reflection_ne (ρ := circleConj) fun _ => ⟨rfl, rfl⟩

/-- Two maps which fix no nonempty open set pointwise make one on a disjoint union. -/
theorem dense_sumMap_ne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → X}
    {g : Y → Y} (hf : Dense {x | f x ≠ x}) (hg : Dense {y | g y ≠ y}) :
    Dense {p | Sum.map f g p ≠ p} := by
  rintro (x | y)
  · exact closure_mono (by rintro _ ⟨a, ha, rfl⟩; simpa using ha)
      (mem_closure_image continuous_inl.continuousAt (hf x))
  · exact closure_mono (by rintro _ ⟨a, ha, rfl⟩; simpa using ha)
      (mem_closure_image continuous_inr.continuousAt (hg y))

/-- The reflection of the cylinder of a diffeomorphism is a reflection of a product. -/
theorem isFibrewise_cylinderReflection {k : ℕ} {X Y : CobBicat k} (φ : Tight X Y)
    {ρ : X.as.carrier → X.as.carrier} (hc : Continuous ρ) (hi : Involutive ρ)
    (hd : Dense {x | ρ x ≠ x}) :
    IsFibrewise (S := companion φ) (cylinderReflection X.as ρ) :=
  ⟨φ.1, (cylinderDiffeomorph X.as).symm, ρ, isProduct_ofDiffeoChart φ.1 φ.2, hc, hi, hd, fun u x =>
    congrArg (fun q : Set.Icc (0 : ℝ) 1 × X.as.carrier =>
      (cylinderDiffeomorph X.as).symm (q.1, ρ q.2))
      ((cylinderDiffeomorph X.as).apply_symm_apply (u, x))⟩

/-- A map of a glued surface with the values of the canonical reflection on both pieces. -/
theorem isPiecewiseMap_mapGlue {k : ℕ} {X Y Z : CobBicat k} {f : X ⟶ Y} {g : Y ⟶ Z}
    {ρ₀ : X.as.carrier → X.as.carrier} {ρ : Y.as.carrier → Y.as.carrier}
    {ρ₁ : Z.as.carrier → Z.as.carrier} {τ : BordismB.carrier f → BordismB.carrier f}
    {υ : BordismB.carrier g → BordismB.carrier g}
    {R : (BordismB.carrier f → BordismB.carrier f) → Prop}
    {R' : (BordismB.carrier g → BordismB.carrier g) → Prop}
    (hf : IsReflection f ρ₀ ρ τ) (hg : IsReflection g ρ ρ₁ υ) (hR : R τ) (hR' : R' υ) :
    IsPiecewiseMap (glueL f g) (glueR f g) R R' (mapGlue τ υ) :=
  ⟨τ, υ, hR, hR', mapGlue_glueL τ υ, mapGlue_glueR hf hg⟩

/-- **An associator class of the circle is a reflected cell** for the canonical reflections of
its two surfaces. -/
theorem isReflectedCell_of_isAssociatorClass (hs : IsStandardPants m ι)
    (hσ : ∀ p, ι (σ p) = conj (ι p))
    {α : (tensorAssociator 1).tensorHom m (𝟙 (CobBicat.of circle)) ≫ m ⟶
      (tensorAssociator 1).assocApp (CobBicat.of circle) (CobBicat.of circle)
          (CobBicat.of circle) ≫
        (tensorAssociator 1).tensorHom (𝟙 (CobBicat.of circle)) m ≫ m}
    (h : Class.IsAssociatorClass (W := m) (C := 𝟙 (CobBicat.of circle))
      (R := (tensorAssociator 1).assocApp (CobBicat.of circle) (CobBicat.of circle)
        (CobBicat.of circle))
      (Y := glue (homSum (𝟙 (CobBicat.of circle)) m) m) α σ
      (glueL (homSum m (𝟙 (CobBicat.of circle))) m) (glueR (homSum m (𝟙 (CobBicat.of circle))) m)
      Sum.inl Sum.inr
      (glueL ((tensorAssociator 1).assocApp (CobBicat.of circle) (CobBicat.of circle)
        (CobBicat.of circle)) (glue (homSum (𝟙 (CobBicat.of circle)) m) m))
      (glueR ((tensorAssociator 1).assocApp (CobBicat.of circle) (CobBicat.of circle)
        (CobBicat.of circle)) (glue (homSum (𝟙 (CobBicat.of circle)) m) m))
      (glueL (homSum (𝟙 (CobBicat.of circle)) m) m) (glueR (homSum (𝟙 (CobBicat.of circle)) m) m)
      Sum.inl Sum.inr) :
    IsReflectedCell α (Sum.map (Sum.map circleConj circleConj) circleConj) circleConj
      (mapGlue (Sum.map σ (cylinderReflection (CobBicat.of circle).as circleConj)) σ)
      (mapGlue (cylinderReflection ((tensorAssociator 1).tensorObj ((tensorAssociator 1).tensorObj
          (CobBicat.of circle) (CobBicat.of circle)) (CobBicat.of circle)).as
          (Sum.map (Sum.map circleConj circleConj) circleConj))
        (mapGlue (Sum.map (cylinderReflection (CobBicat.of circle).as circleConj) σ) σ)) := by
  have hm := isReflection_pants hs hσ
  have hc := isReflection_id (X := (CobBicat.of circle)) involutive_circleConj
  have hC : IsFibrewise (S := 𝟙 (CobBicat.of circle))
      (cylinderReflection (CobBicat.of circle).as circleConj) :=
    isFibrewise_cylinderReflection (Tight.refl (CobBicat.of circle)) continuous_circleConj
      involutive_circleConj dense_circleConj_ne
  have ha := isReflection_assocApp (X := CobBicat.of circle) (Y := CobBicat.of circle)
    (Z := CobBicat.of circle) involutive_circleConj involutive_circleConj involutive_circleConj
  have hT := (hc.sum hm).comp hm
  obtain ⟨τ, τ', he, hτ, hτ'⟩ := h
  have e := hτ.eq_associator_source (isGluing_glueL_glueR (homSum m (𝟙 (CobBicat.of circle))) m)
    (isPiecewiseMap_mapGlue (hm.sum hc) hm ⟨σ, _, rfl, hC, fun _ => rfl, fun _ => rfl⟩ rfl)
  have e' := hτ'.eq_associator_target (isGluing_glueL_glueR (homSum (𝟙 (CobBicat.of circle)) m) m)
    (isGluing_glueL_glueR ((tensorAssociator 1).assocApp (CobBicat.of circle) (CobBicat.of circle)
      (CobBicat.of circle)) (glue (homSum (𝟙 (CobBicat.of circle)) m) m))
    (isPiecewiseMap_mapGlue ha hT
      (isFibrewise_cylinderReflection
        (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))
        ((continuous_circleConj.sumMap continuous_circleConj).sumMap continuous_circleConj)
        (involutive_sumMap (involutive_sumMap involutive_circleConj involutive_circleConj)
          involutive_circleConj)
        (dense_sumMap_ne (dense_sumMap_ne dense_circleConj_ne dense_circleConj_ne)
          dense_circleConj_ne))
      (isPiecewiseMap_mapGlue (hc.sum hm) hm
        ⟨_, σ, hC, rfl, fun _ => rfl, fun _ => rfl⟩ rfl))
  exact ⟨(hm.sum hc).comp hm, ha.comp hT, e ▸ e' ▸ he⟩

/-- A ring has an axial model in which the reflection of the cylinder is conjugation. -/
theorem exists_conjModel_ring {ρ₀ : ℝ} (h0 : 0 < ρ₀) (h1 : ρ₀ ≤ 1 / 6) :
    ∃ κ : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ,
      IsAxialModel (𝟙 (CobBicat.of circle)) κ (fun _ => 0) id ρ₀ ∧
      (∀ c, κ (cylinderReflection (CobBicat.of circle).as circleConj c) = conj (κ c)) ∧
      ∀ p : EuclideanHalfSpace 1 × Circle, halfLineCoord p.1 ≤ 1 / 2 →
        κ ((BordismB.cylinder circle).outCollar p) = polar 0 1 (-halfLineCoord p.1, p.2) := by
  obtain ⟨κ, g, hκ, hv, ho⟩ :=
    (isProduct_cylinderChart circle).exists_isAxialModel isCircleSystem_id surjective_id h0 h1
  refine ⟨κ, hκ, fun c => ?_, ho⟩
  obtain ⟨⟨v, x⟩, rfl⟩ := (cylinderDiffeomorph circle).symm.surjective c
  refine ((congrArg κ (congrArg (fun q : Set.Icc (0 : ℝ) 1 × Circle =>
      (cylinderDiffeomorph circle).symm (q.1, circleConj q.2))
      ((cylinderDiffeomorph circle).apply_symm_apply (v, x)))).trans (hv v (circleConj x))).trans ?_
  refine Eq.trans ?_ (congrArg conj (hv v x)).symm
  rw [map_mul, Complex.conj_ofReal]
  exact congrArg (_ * ·) (Circle.coe_inv_eq_conj x)

/-- **A surface glued into the legs of a pair of pants has an axial model** in which its canonical
reflection is conjugation, if the two pieces have such models. -/
theorem exists_conjModel_legs (hs : IsStandardPants m ι) (hσ : ∀ p, ι (σ p) = conj (ι p))
    {X₁ X₂ : CobBicat 1} {f₁ : X₁ ⟶ (CobBicat.of circle)} {f₂ : X₂ ⟶ (CobBicat.of circle)}
    {ρ₁ : X₁.as.carrier → X₁.as.carrier} {ρ₂ : X₂.as.carrier → X₂.as.carrier}
    {τ₁ : BordismB.carrier f₁ → BordismB.carrier f₁}
    {τ₂ : BordismB.carrier f₂ → BordismB.carrier f₂}
    (ht₁ : IsReflection f₁ ρ₁ circleConj τ₁) (ht₂ : IsReflection f₂ ρ₂ circleConj τ₂)
    {κ₁ : BordismB.carrier f₁ → ℂ} {κ₂ : BordismB.carrier f₂ → ℂ}
    {cen₁ : X₁.as.carrier → ℂ} {dir₁ : X₁.as.carrier → Circle}
    {cen₂ : X₂.as.carrier → ℂ} {dir₂ : X₂.as.carrier → Circle} {r : ℝ}
    (h₁ : IsAxialModel f₁ κ₁ cen₁ dir₁ r) (h₂ : IsAxialModel f₂ κ₂ cen₂ dir₂ r)
    (hc₁ : ∀ w, κ₁ (τ₁ w) = conj (κ₁ w)) (hc₂ : ∀ w, κ₂ (τ₂ w) = conj (κ₂ w))
    (ho₁ : ∀ p : EuclideanHalfSpace 1 × Circle, halfLineCoord p.1 ≤ 1 / 2 →
      κ₁ (f₁.outCollar p) = polar 0 1 (-halfLineCoord p.1, p.2))
    (ho₂ : ∀ p : EuclideanHalfSpace 1 × Circle, halfLineCoord p.1 ≤ 1 / 2 →
      κ₂ (f₂.outCollar p) = polar 0 1 (-halfLineCoord p.1, p.2)) :
    ∃ (κ : BordismB.carrier ((tensorAssociator 1).tensorHom f₁ f₂ ≫ m) → ℂ)
      (cen : ((tensorAssociator 1).tensorObj X₁ X₂).as.carrier → ℂ)
      (dir : ((tensorAssociator 1).tensorObj X₁ X₂).as.carrier → Circle),
      IsAxialModel ((tensorAssociator 1).tensorHom f₁ f₂ ≫ m) κ cen dir (r / 12) ∧
      (∀ x, κ (mapGlue (Sum.map τ₁ τ₂) σ x) = conj (κ x)) ∧
      ∀ p : EuclideanHalfSpace 1 × Circle, halfLineCoord p.1 ≤ 1 / 2 →
        κ (((tensorAssociator 1).tensorHom f₁ f₂ ≫ m).outCollar p) =
          polar 0 1 (-halfLineCoord p.1, p.2) := by
  obtain ⟨κ, hκ, e₁, e₂, e₃⟩ := (isGluing_glueL_glueR (homSum f₁ f₂) m).exists_isAxialModel_legs
    hs h₁ h₂ ho₁ ho₂
  refine ⟨κ, _, _, hκ, fun x => ?_,
    fun p _ => (e₃ (m.outCollar p)).trans (hs.outCollar_eq_polar p)⟩
  rcases glue_cases (homSum f₁ f₂) m x with ⟨w, rfl⟩ | ⟨v, rfl⟩
  · refine (congrArg κ (mapGlue_glueL _ _ w)).trans ?_
    rcases w with w | w
    · refine (e₁ (τ₁ w)).trans ((?_ : _ = _).trans (congrArg conj (e₁ w)).symm)
      rw [hc₁]
      simp [map_add, map_div₀, Complex.conj_ofNat]
    · refine (e₂ (τ₂ w)).trans ((?_ : _ = _).trans (congrArg conj (e₂ w)).symm)
      rw [hc₂]
      simp [map_add, map_div₀, Complex.conj_ofNat]
  · exact (congrArg κ (mapGlue_glueR (ht₁.sum ht₂) (isReflection_pants hs hσ) v)).trans
      ((e₃ _).trans ((hσ v).trans (congrArg conj (e₃ v)).symm))

end BordismPresentation.Model
