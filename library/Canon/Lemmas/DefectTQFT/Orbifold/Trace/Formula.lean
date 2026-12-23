/-
Traces in `C_A` as traces in `C`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.PairBend
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.SymmetricAlgebra

/-!
# The trace formula of `C_A`

A closed loop of an object of `C_A` in the region of `A`, drawn with the caps and cups of the
duality, has value `tr (f ω²) / tr ψ⁴` when it is a scalar.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.weightSq`: the weight `ω²`.
* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.loopValue_counit`: the loop under the counit.
* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.smul_ribbonTrace_psi`: the formula.
-/

universe w v u

noncomputable section

namespace DefectTQFT.SpecialOrbifoldDatum

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

variable (D) in
/-- The fourth power of `ψ`. -/
theorem isCentralEnd_psi_four :
    IsCentralEnd (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) :=
  D.isCentralEnd_psi.comp (D.isCentralEnd_psi.comp (D.isCentralEnd_psi.comp D.isCentralEnd_psi))

variable (D) in
/-- The trace of `ψ⁴` is its value under the counit. -/
theorem ribbonTrace_psi_four :
    TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
      η[D.A] ≫ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) ≫ ε[D.A] :=
  ribbonTrace_centralEnd D.isRibbon D.symmetric D.comul_mul D.isCentralEnd_psi_four

namespace CrossingObject

variable (X : D.CrossingObject)

/-- The square of the weight `ω` of the regions beside an object. -/
def weightSq : X.X ⟶ X.X :=
  actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ≫
    actRightBy X.bimodule.actRight (D.psi.hom ≫ D.psi.hom)

/-- The weight commutes with morphisms of `C_A`. -/
theorem weightSq_naturality {Y : D.CrossingObject} (f : X ⟶ Y) :
    f.1 ≫ Y.weightSq = X.weightSq ≫ f.1 := by
  simp only [weightSq, Category.assoc]
  rw [← reassoc_of% actLeftBy_naturality f.2.1, ← actRightBy_naturality f.2.2.1]

variable {X}

/-- The cup read at the unit. -/
theorem one_cupLeft : η[D.A] ≫ X.cupLeft =
    η_ X.X (X.Xᘁ : C) ≫ (actLeftBy X.bimodule.actLeft D.psi.inv ≫
      actRightBy X.bimodule.actRight D.psi.hom) ▷ (X.Xᘁ : C) := by
  unfold cupLeft
  generalize hu : η[D.A] ≫ D.psi.inv = u
  rw [reassoc_of% hu]
  calc
    _ = 𝟙 _ ⊗≫ (u ▷ 𝟙_ C ≫ D.A ◁ η_ X.X (X.Xᘁ : C)) ⊗≫ (X.bimodule.actLeft ≫
        actRightBy X.bimodule.actRight D.psi.hom) ▷ (X.Xᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ η_ X.X (X.Xᘁ : C) ⊗≫ ((λ_ X.X).inv ≫ u ▷ X.X ≫ X.bimodule.actLeft ≫
        actRightBy X.bimodule.actRight D.psi.hom) ▷ (X.Xᘁ : C) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by subst hu; simp [actLeftBy, monoidalComp]

/-- An element moved through the copairing onto the counit. -/
theorem copairing_counit {g : D.A ⟶ D.A} (hg : IsCentralEnd g) :
    (η[D.A] ≫ Δ[D.A]) ≫ (g ≫ ε[D.A]) ▷ D.A ≫ (λ_ D.A).hom = η[D.A] ≫ g := by
  have h : g ≫ ε[D.A] = (λ_ D.A).inv ≫ (η[D.A] ≫ g) ▷ D.A ≫ μ[D.A] ≫ ε[D.A] := by
    rw [comp_whiskerRight_assoc, ← reassoc_of% hg.mul_right, MonObj.one_mul_assoc,
      Iso.inv_hom_id_assoc]
  rw [h]
  generalize η[D.A] ≫ g = u
  generalize hc : η[D.A] ≫ Δ[D.A] = c
  generalize he : μ[D.A] ≫ ε[D.A] = e
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ c ≫ u ▷ (D.A ⊗ D.A)) ⊗≫ e ▷ D.A ⊗≫ 𝟙 _ := by monoidal
    _ = u ≫ (ρ_ D.A).inv ≫ D.A ◁ c ≫ (α_ D.A D.A D.A).inv ≫ e ▷ D.A ≫ (λ_ D.A).hom := by
      rw [whisker_exchange]; monoidal
    _ = _ := by subst hc; subst he; rw [copairing_form_left, Category.comp_id]

/-- The cap read at the counit after `ψ⁴`. -/
theorem capRight_counit :
    X.capRight ≫ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) ≫ ε[D.A] =
      (actRightBy X.bimodule.actRight D.psi.hom ≫
        actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) ▷ (X.Xᘁ : C) ≫
        evaluationTwisted θ X.X := by
  let y := D.psi.hom ≫ D.psi.hom ≫ D.psi.hom
  have hy : IsCentralEnd y :=
    D.isCentralEnd_psi.comp (D.isCentralEnd_psi.comp D.isCentralEnd_psi)
  unfold capRight
  simp only [Category.assoc, monoidalComp, Iso.inv_hom_id_assoc]
  rw [show D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ ε[D.A] = y ≫ ε[D.A] by simp [y]]
  generalize hR : actRightBy X.bimodule.actRight D.psi.hom = R
  generalize hq : y ≫ ε[D.A] = q
  generalize hc : η[D.A] ≫ Δ[D.A] = c
  generalize hv : evaluationTwisted θ X.X = v
  calc
    _ = 𝟙 _ ⊗≫ c ▷ (X.X ⊗ (X.Xᘁ : C)) ⊗≫ D.A ◁ (D.A ◁ R ≫ X.bimodule.actLeft) ▷ (X.Xᘁ : C) ⊗≫
        (D.A ◁ v ≫ q ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ c ▷ (X.X ⊗ (X.Xᘁ : C)) ⊗≫ (D.A ◁ (D.A ◁ R ≫ X.bimodule.actLeft) ≫
        q ▷ X.X) ▷ (X.Xᘁ : C) ⊗≫ v := by
      rw [whisker_exchange]; monoidal
    _ = ((λ_ X.X).inv ≫ (c ≫ q ▷ D.A ≫ (λ_ D.A).hom) ▷ X.X ≫
        D.A ◁ R ≫ X.bimodule.actLeft) ▷ (X.Xᘁ : C) ≫ v := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      subst hc; subst hq; subst hR
      rw [copairing_counit hy, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
      simp [actLeftBy, y]

/-- The loop of an endomorphism under the counit after `ψ⁴` is a trace in `C`. -/
theorem loopValue_counit (f : X ⟶ X) :
    η[D.A] ≫ (X.cupLeft ≫ f.1 ▷ (X.Xᘁ : C) ≫ X.capRight) ≫
        (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) ≫ ε[D.A] =
      TensorCat.ribbonTrace θ (f.1 ≫ X.weightSq) := by
  simp only [Category.assoc]
  rw [reassoc_of% one_cupLeft]
  have hc := capRight_counit (X := X)
  simp only [Category.assoc] at hc
  rw [hc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    TensorCat.ribbonTrace_eq_braiding_comp_evaluation, evaluationTwisted,
    ← comp_whiskerRight_assoc]
  refine congrArg (fun t => η_ X.X (X.Xᘁ : C) ≫ (t ≫ θ.hom.app X.X) ▷ (X.Xᘁ : C) ≫ _) ?_
  let L := fun g : D.A ⟶ D.A => actLeftBy X.bimodule.actLeft g
  let R := actRightBy X.bimodule.actRight D.psi.hom
  have hfR : R ≫ f.1 = f.1 ≫ R := actRightBy_naturality f.2.2.1 _
  have hfL : ∀ g, L g ≫ f.1 = f.1 ≫ L g := fun g => actLeftBy_naturality f.2.1 g
  have hRL : ∀ g, R ≫ L g = L g ≫ R := fun g => X.psi_comm_left g
  have hy : IsCentralEnd (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) :=
    D.isCentralEnd_psi.comp (D.isCentralEnd_psi.comp D.isCentralEnd_psi)
  have hLL : L D.psi.inv ≫ L (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
      L (D.psi.hom ≫ D.psi.hom) := by
    simp only [L]
    rw [actLeftBy_comp X.bimodule.mul_actLeft _ hy.mul_right, Iso.inv_hom_id_assoc]
  change ((L D.psi.inv ≫ R) ≫ f.1) ≫ R ≫ L _ = f.1 ≫ L _ ≫ actRightBy _ _
  rw [Category.assoc, Category.assoc, reassoc_of% hfR, reassoc_of% (hfL D.psi.inv),
    hRL, reassoc_of% (hRL (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)), reassoc_of% hLL, ← psi_psi]

/-- **The trace formula**: a scalar loop times the trace of `ψ⁴` is the trace with the weight. -/
theorem smul_ribbonTrace_psi {f : X ⟶ X} {c : k}
    (h : X.cupLeft ≫ f.1 ▷ (X.Xᘁ : C) ≫ X.capRight = c • 𝟙 D.A) :
    c • TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
      TensorCat.ribbonTrace θ (f.1 ≫ X.weightSq) := by
  rw [← loopValue_counit, h, D.ribbonTrace_psi_four, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul]

end CrossingObject

end DefectTQFT.SpecialOrbifoldDatum

end
