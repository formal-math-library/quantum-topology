/-
The two walls around an element of the unit of `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.UnitEnd
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Transparent.PipeTrace

/-!
# The walls around the unit

For a simple datum the two walls send an element `q` of `A` to a multiple of `η ψ²`: the
averages of maps `A ⟶ A` are scalars, read by the weighted trace.

## Main results

* `FieldTheoryResults.Orbifold.smul_comp_innerLoop_comp_outerLoop_unit`: the value of the walls.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} [IsAlgClosed k] [TensorCat.IsFusion k C]

omit [IsAlgClosed k] [TensorCat.IsFusion k C] in
/-- The weight of the unit is `ψ⁴`. -/
theorem weightSq_unitObject : D.unitObject.weightSq =
    D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom := by
  change actLeftBy μ[D.A] (D.psi.hom ≫ D.psi.hom) ≫ actRightBy μ[D.A] _ = _
  rw [actLeftBy_mul (D.isCentralEnd_psi.comp D.isCentralEnd_psi),
    actRightBy_mul (D.isCentralEnd_psi.comp D.isCentralEnd_psi)]
  simp

omit [IsAlgClosed k] [TensorCat.IsFusion k C] in
/-- The trace of the right multiplication by an element, weighted, is its value. -/
theorem ribbonTrace_rightMul_psi (x : 𝟙_ C ⟶ D.A) :
    TensorCat.ribbonTrace θ (((ρ_ D.A).inv ≫ D.A ◁ x ≫ μ[D.A]) ≫
        D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
      x ≫ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) ≫ ε[D.A] := by
  let f : D.A ⟶ D.A := (ρ_ D.A).inv ≫ D.A ◁ x ≫ μ[D.A]
  let g := D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom
  have hg : IsCentralEnd g := D.isCentralEnd_psi_four
  have hl : μ[D.A] ≫ (f ≫ g) = D.A ◁ (f ≫ g) ≫ μ[D.A] := by
    have hfl : D.A ◁ f ≫ μ[D.A] = μ[D.A] ≫ f := by
      simp only [f]
      rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, Category.assoc]
      calc
        _ = 𝟙 _ ⊗≫ D.A ◁ D.A ◁ x ⊗≫ ((α_ D.A D.A D.A).hom ≫ D.A ◁ μ[D.A] ≫ μ[D.A]) := by
          monoidal
        _ = 𝟙 _ ⊗≫ ((D.A ⊗ D.A) ◁ x ≫ μ[D.A] ▷ D.A) ⊗≫ μ[D.A] := by
          rw [← MonObj.mul_assoc]; monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc (D.A ◁ f), ← hg.mul_left,
      reassoc_of% hfl]
  refine (ribbonTrace_of_leftLinear hl).trans ?_
  simp only [f, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  simp [unitors_equal, MonObj.one_mul_assoc, g]

set_option backward.isDefEq.respectTransparency false in
/-- The average of a functional followed by the unit is a scalar, its weighted value over
`tr ψ⁴`. -/
theorem exists_averageMap_unit (hD : D.IsSimple) (h : D.A ⟶ 𝟙_ C) :
    ∃ s : k, (averageMap (X := D.unitObject) (Y := D.unitObject) (h ≫ η[D.A])).1 = s • 𝟙 D.A ∧
      s • TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
        (η[D.A] ≫ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) ≫ h : 𝟙_ C ⟶ 𝟙_ C) := by
  let g := D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom
  have hg : IsCentralEnd g := D.isCentralEnd_psi_four
  have hsq : D.unitObject.weightSq = g := weightSq_unitObject
  let f' : D.A ⟶ D.A := h ≫ η[D.A]
  obtain ⟨s, hs⟩ := hD.bijective_algebraMap_unitObject.2
    (averageMap (X := D.unitObject) (Y := D.unitObject) f')
  have hav : (averageMap (X := D.unitObject) (Y := D.unitObject) f').1 = s • 𝟙 D.A := by
    rw [← hs, Algebra.algebraMap_eq_smul_one]
    rfl
  refine ⟨s, hav, ?_⟩
  have e₁ : TensorCat.ribbonTrace θ
      ((averageMap (X := D.unitObject) (Y := D.unitObject) f').1 ≫ g) =
      s • TensorCat.ribbonTrace θ g := by
    rw [hav, Linear.smul_comp, TensorCat.ribbonTrace_smul]
    erw [Category.id_comp]
  rw [← e₁]
  change TensorCat.ribbonTrace θ (enclose (X := D.unitObject) (Y := D.unitObject) 0
    (enclose 1 (averageActLeft f')) ≫ g) = _
  rw [← hsq, ribbonTrace_enclose, ribbonTrace_enclose, hsq]
  let K : D.A ⟶ D.A := averageActLeft (X := D.unitObject) (Y := D.unitObject) f'
  have hK : D.A ◁ K ≫ μ[D.A] = μ[D.A] ≫ K :=
    averageActLeft_left (X := D.unitObject) (Y := D.unitObject) f'
  have hl : μ[D.A] ≫ (K ≫ g) = D.A ◁ (K ≫ g) ≫ μ[D.A] := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hg.mul_left, reassoc_of% hK]
  refine (ribbonTrace_of_leftLinear hl).trans ?_
  have ha : K ≫ g = g ≫ K := by
    have a := actLeftBy_naturality hK g
    rw [actLeftBy_mul hg] at a
    exact a.symm
  rw [ha, Category.assoc]
  exact congrArg (fun z => η[D.A] ≫ g ≫ z) (averageActLeft_counit D.unitObject h)

set_option backward.isDefEq.respectTransparency false in
/-- **The walls around the unit**: against any functional `h` they give `φ⁻⁴` times the values
of the two sides, over `tr ψ⁴`. -/
theorem smul_comp_innerLoop_comp_outerLoop_unit (hD : D.IsSimple) (q : 𝟙_ C ⟶ D.A) :
    (((D.phi ^ 4 : kˣ) : k) * TensorCat.endScalar k
        (TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) •
      ((q : 𝟙_ C ⟶ D.unitObject.X) ≫ innerLoop D.unitObject ≫ outerLoop D.unitObject) =
      TensorCat.endScalar k (q ≫ (D.psi.hom ≫ D.psi.hom) ≫ ε[D.A]) •
        (η[D.A] ≫ D.psi.hom ≫ D.psi.hom) := by
  let g := D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom
  let c := D.psi.hom ≫ D.psi.hom
  let d := D.psi.inv ≫ D.psi.inv
  let p : k := ((D.phi ^ 2 : kˣ) : k)
  have hg : IsCentralEnd g := D.isCentralEnd_psi_four
  have hc : IsCentralEnd c := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  have hd : IsCentralEnd d := D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  have one : ∀ z : 𝟙_ C ⟶ 𝟙_ C, TensorCat.endScalar k z • 𝟙 (𝟙_ C) = z :=
    TensorCat.endScalar_smul_id_eq TensorCat.IsTensor.unit_end
  have htr : ∀ z : 𝟙_ C ⟶ 𝟙_ C, TensorCat.ribbonTrace θ z = z := fun z => by
    rw [← one z, TensorCat.ribbonTrace_smul]
    congr 1
    exact TensorCat.ribbonDim_unit θ D.isRibbon.1.app_unit
  have hsq : D.unitObject.weightSq = g := weightSq_unitObject
  have hdc : d ≫ g = c := by simp [d, g, c]
  -- against a functional after the walls
  refine SpecialOrbifoldDatum.eq_of_ribbonTrace_comp (k := k) θ fun h' => ?_
  let h : D.A ⟶ 𝟙_ C := d ≫ h'
  let f : D.A ⟶ D.A := (ρ_ D.A).inv ≫ D.A ◁ (q ≫ d) ≫ μ[D.A]
  let f' : D.A ⟶ D.A := h ≫ η[D.A]
  obtain ⟨s, hav, hsval⟩ := exists_averageMap_unit hD h
  have hf := ribbonTrace_rightMul_psi (D := D) (q ≫ d)
  have hrings := smul_ribbonTrace_lineLoop_lineLoop (X := D.unitObject) f f'
  rw [hsq, hav] at hrings
  let L₀ : D.A ⟶ D.A := lineLoop (X := D.unitObject) (Y := D.unitObject) 0 f
  let L₁ : D.A ⟶ D.A := lineLoop (X := D.unitObject) (Y := D.unitObject) 1 f'
  have hZ : p • TensorCat.ribbonTrace θ
      (averageActRight (X := D.unitObject) (Y := D.unitObject) L₀ ≫ g) =
      TensorCat.ribbonTrace θ (f ≫ g) := by
    rw [← TensorCat.ribbonTrace_smul, ← Linear.smul_comp, ← hsq]
    exact ribbonTrace_enclose (X := D.unitObject) 0 f
  -- the walls are the rings
  have key : TensorCat.ribbonTrace θ
      ((q : 𝟙_ C ⟶ D.unitObject.X) ≫ innerLoop D.unitObject ≫ outerLoop D.unitObject ≫ h') =
      TensorCat.ribbonTrace θ (L₀ ≫ L₁ ≫ g) := by
    have e := comp_innerLoop_comp_outerLoop D.unitObject q
    have hcd : c ≫ h = h' := by simp [c, d, h]
    have hr : actRightBy D.unitObject.bimodule.actRight c = c := actRightBy_mul hc
    have hl : actLeftBy D.unitObject.bimodule.actLeft d = d := actLeftBy_mul hd
    rw [show actRightBy D.unitObject.bimodule.actRight (D.psi.hom ≫ D.psi.hom) = c from hr,
      show actLeftBy D.unitObject.bimodule.actLeft (D.psi.inv ≫ D.psi.inv) = d from hl] at e
    have e' := congrArg (fun z => TensorCat.ribbonTrace θ (z ≫ h)) e
    simp only [Category.assoc] at e'
    rw [hcd, ribbonTrace_innerWall_outerWall D.unitObject (q ≫ d) h] at e'
    rw [e']
    have hl' : μ[D.A] ≫ (L₀ ≫ L₁ ≫ g) =
        D.A ◁ (L₀ ≫ L₁ ≫ g) ≫ μ[D.A] := by
      have a1 := lineLoop_left (X := D.unitObject) (Y := D.unitObject) 0 f
      have a2 := lineLoop_left (X := D.unitObject) (Y := D.unitObject) 1 f'
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← hg.mul_left]
      erw [reassoc_of% a2, reassoc_of% a1]
      rfl
    rw [htr]
    rw [ribbonTrace_of_leftLinear hl']
    simp only [g, Category.assoc]
    rfl
  have hp : ((D.phi ^ 4 : kˣ) : k) = p * p := by
    simp only [p, ← Units.val_mul, ← pow_add]
  simp only [Linear.smul_comp, TensorCat.ribbonTrace_smul, Category.assoc]
  rw [key, hp, mul_comm (p * p), mul_smul, mul_smul, hrings]
  simp only [Linear.smul_comp, Linear.comp_smul, TensorCat.ribbonTrace_smul]
  erw [Category.id_comp]
  have hgh : g ≫ h = c ≫ h' := by simp [g, c, d, h]
  have hq : (q ≫ d) ≫ g ≫ ε[D.A] = TensorCat.endScalar k (q ≫ c ≫ ε[D.A]) • 𝟙 (𝟙_ C) := by
    rw [one, Category.assoc, reassoc_of% hdc]
  have hv : TensorCat.ribbonTrace θ (η[D.A] ≫ c ≫ h') =
      s • TensorCat.ribbonTrace θ g := by
    rw [htr, ← hgh]
    exact hsval.symm
  rw [smul_comm p s, hZ, hf, show (D.psi.hom ≫ D.psi.hom) = c from rfl]
  rw [show η[D.A] ≫ D.psi.hom ≫ D.psi.hom ≫ h' = η[D.A] ≫ c ≫ h' by simp [c],
    show q ≫ D.psi.hom ≫ D.psi.hom ≫ ε[D.A] = q ≫ c ≫ ε[D.A] by simp [c],
    hq, hv]
  conv_rhs => arg 2; arg 2; rw [← one (TensorCat.ribbonTrace θ g)]
  simp only [smul_smul, g]
  congr 1
  ring

end FieldTheoryResults.Orbifold

end
