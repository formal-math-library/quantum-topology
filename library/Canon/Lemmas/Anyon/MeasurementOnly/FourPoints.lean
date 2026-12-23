import Canon.Anyon.MeasurementOnly.Layout.Row
import Canon.Lemmas.Anyon.ChargeProjection
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Canon.Lemmas.Anyon.MeasurementOnly.NonScalarBraiding
import Canon.Lemmas.Anyon.UnitaryDual
import Canon.Lemmas.TensorCat.Measurement.Reach

/-!
# A vacuum pair between two anyons

In the row `a, ā, a, a` let the second and the third anyon be a vacuum pair. Along the curve behind
the third anyon the vacuum projection of the second and the fourth is that on the pair whose `a` has
crossed behind the last anyon. If the braiding of `a` with itself is no scalar, the crossing moves
the pair, which is then not sure to be in the vacuum there.

## Main results

* `Anyon.adjacentProj_eq`: the vacuum projection of the second and the third anyon.
* `Anyon.frontPair_comp_dagger_middlePair`: its overlap with the pair in front of both anyons.
* `Anyon.braidMor_last`: the crossings of the last two anyons.
* `Anyon.curveProj_eq_crossedPair`: the vacuum projection along the curve behind the third anyon.
* `Anyon.middlePair_comp_curveProj_ne`: the pair is not in the vacuum of that curve.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

open Measurement (atFirst pairFirst)
open Braid (BraidGroup)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- A pairwise measurement along a curve of a braid that keeps the charges. -/
theorem curveProj_of_fix {N : ℕ} (c : SimpleClass C) (g : BraidGroup N) (j : Fin (N - 1))
    (x : Fin N → C) (h : ∀ i, x (BraidGroup.toPerm N g i) = x i)
    (h' : ∀ i, x (BraidGroup.toPerm N g⁻¹ i) = x i) :
    curveProj c (g, j) x = braidMor g⁻¹ x x h' ≫ adjacentProj c j.val (List.ofFn x) ≫
      braidMor g x x h := by
  have key : ∀ (y : Fin N → C) (hy : y = x)
      (h₁ : ∀ i, y (BraidGroup.toPerm N g⁻¹ i) = x i)
      (h₂ : ∀ i, x (BraidGroup.toPerm N g i) = y i),
      braidMor g⁻¹ x y h₁ ≫ adjacentProj c j.val (List.ofFn y) ≫ braidMor g y x h₂ =
        braidMor g⁻¹ x x h' ≫ adjacentProj c j.val (List.ofFn x) ≫ braidMor g x x h := by
    rintro _ rfl _ _
    rfl
  exact key _ (funext h) _ _

omit [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] [IsCStarFusion C] in
/-- A projector seen through a unitary. -/
theorem conj_proj {X Y Z : C} {A : Y ⟶ Y} {g : Y ⟶ Z} {g' : Z ⟶ Y} {f : X ⟶ Y}
    (hA : A = dagger f ≫ f) (hg : dagger g = g') :
    g' ≫ A ≫ g = dagger (f ≫ g) ≫ f ≫ g := by
  subst hA hg
  simp only [dagger_comp, Category.assoc]

omit [BraidedCategory C] in
/-- The vacuum projector of the middle two anyons is the projector on the pair created there. -/
theorem adjacentProj_eq (p : UnitaryDual a) :
    adjacentProj (SimpleClass.unit ℂ C) 1 (List.ofFn (rowCharges p)) =
      (dagger (a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C)) ≫ a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C) :
        chargeObj (rowCharges p) ⟶ chargeObj (rowCharges p)) := by
  have hdual : Simple p.dual :=
    letI := p.exactPairing
    IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
  let q : ExactPairing p.dual a :=
    letI := p.exactPairing
    daggerExactPairing a p.dual
  refine Eq.trans (congrArg (a ◁ ·) (Eq.trans ?_
    (dagger_pairFirst_comp p.unitPair' (a ⊗ 𝟙_ C)).symm)) ?_
  · exact congrArg (atFirst · (a ⊗ 𝟙_ C)) (chargeProj_unit_eq q p.unitPair'_isometry)
  · exact (MonoidalCategory.whiskerLeft_comp _ _ _).trans
      (congrArg (· ≫ _) (IsUnitaryFusion.dagger_whiskerLeft _ _).symm)

omit [BraidedCategory C] in
/-- The pair is in the vacuum of the middle two anyons. -/
theorem middlePair_comp_adjacentProj (p : UnitaryDual a) :
    (a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C) :
        chargeObj (fun _ : Fin 2 => a) ⟶ chargeObj (rowCharges p)) ≫
      adjacentProj (SimpleClass.unit ℂ C) 1 (List.ofFn (rowCharges p)) =
      a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C) := by
  have h : (a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C)) ≫
      dagger (a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C)) = 𝟙 _ :=
    Measurement.whiskerLeft_comp_dagger (Measurement.pairFirst_comp_dagger p.unitPair'_isometry _)
  rw [adjacentProj_eq]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))

omit [BraidedCategory C] in
/-- The pair in front of the two anyons and the pair between them overlap by `1/d`. -/
theorem frontPair_comp_dagger_middlePair (p : UnitaryDual a) :
    pairFirst p.unitPair (a ⊗ (a ⊗ 𝟙_ C)) ≫ dagger (a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C)) =
      ((p.dim⁻¹ : ℝ) : ℂ) • 𝟙 (a ⊗ (a ⊗ 𝟙_ C)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  rw [Measurement.pairFirst_eq_blockFirst, Measurement.whiskerLeft_pairFirst_eq_blockFirst,
    Measurement.blockFirst_comp_dagger_blockFirst, pairFirst_comp_dagger_pairBehind,
    p.unitPair_snake, MonoidalLinear.smul_whiskerRight, id_whiskerRight]

/-- The last generator acts by the crossing of the last two anyons, and its inverse by the inverse
crossing. -/
theorem braidMor_last (p : UnitaryDual a)
    (h : ∀ i, rowCharges p (BraidGroup.toPerm 4 (BraidGroup.σ (2 : Fin 3)) i) = rowCharges p i)
    (h' : ∀ i, rowCharges p (BraidGroup.toPerm 4 (BraidGroup.σ (2 : Fin 3))⁻¹ i) =
      rowCharges p i) :
    braidMor (BraidGroup.σ (2 : Fin 3)) (rowCharges p) (rowCharges p) h =
        a ◁ p.dual ◁ atFirst (β_ a a).hom (𝟙_ C) ∧
      braidMor (BraidGroup.σ (2 : Fin 3))⁻¹ (rowCharges p) (rowCharges p) h' =
        a ◁ p.dual ◁ atFirst (β_ a a).inv (𝟙_ C) := by
  have hσ : Acts (BraidGroup.σ (2 : Fin 3))
      (⟨[a, p.dual, a, a], rfl⟩ : {l : List C // l.length = 4}) ⟨[a, p.dual, a, a], rfl⟩
      (crossAt 2 [a, p.dual, a, a]).hom := acts_σ (N := 4) 2 ⟨[a, p.dual, a, a], rfl⟩
  obtain ⟨_, e⟩ := Acts.braidMor (x := rowCharges p) (y := rowCharges p) hσ
  obtain ⟨_, e'⟩ := Acts.braidMor (x := rowCharges p) (y := rowCharges p) hσ.inv
  exact ⟨e, e'.trans (congrArg (fun f => a ◁ p.dual ◁ f) (Category.assoc _ _ _))⟩

variable [IsUnitaryBraidedFusion C]

/-- The vacuum projection of the second and the fourth anyon along the curve behind the third is the
projection on the crossed pair. -/
theorem curveProj_eq_crossedPair (p : UnitaryDual a) :
    curveProj (SimpleClass.unit ℂ C) (((BraidGroup.σ (2 : Fin 3))⁻¹, (1 : Fin 3)) : PairCurve 4)
        (rowCharges p) =
      (dagger (a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C) ≫ a ◁ p.dual ◁ atFirst (β_ a a).inv (𝟙_ C)) ≫
        a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C) ≫ a ◁ p.dual ◁ atFirst (β_ a a).inv (𝟙_ C) :
      chargeObj (rowCharges p) ⟶ chargeObj (rowCharges p)) := by
  have h : ∀ i, rowCharges p (BraidGroup.toPerm 4 (BraidGroup.σ (2 : Fin 3)) i) =
      rowCharges p i := fun i => by
    rw [BraidGroup.toPerm_σ_eq_swap]; fin_cases i <;> rfl
  have h' : ∀ i, rowCharges p (BraidGroup.toPerm 4 (BraidGroup.σ (2 : Fin 3))⁻¹ i) =
      rowCharges p i := fun i => by
    rw [map_inv, BraidGroup.toPerm_σ_eq_swap, Equiv.swap_inv]; fin_cases i <;> rfl
  have h'' : ∀ i, rowCharges p (BraidGroup.toPerm 4 (BraidGroup.σ (2 : Fin 3))⁻¹⁻¹ i) =
      rowCharges p i := fun i => by rw [inv_inv]; exact h i
  refine (curveProj_of_fix _ _ _ _ h' h'').trans ((conj_proj (adjacentProj_eq p)
    (dagger_braidMor _ _ _ h' h'')).trans ?_)
  exact congrArg (fun f => dagger (a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C) ≫ f) ≫
    a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C) ≫ f) (braidMor_last p h h').2

/-- The pair is not sure to be in the vacuum of that curve, if the braiding of `a` with itself is no
scalar. -/
theorem middlePair_comp_curveProj_ne (hβ : ∀ z : ℂ, (β_ a a).hom ≠ z • 𝟙 _) (p : UnitaryDual a) :
    (a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C) :
        chargeObj (fun _ : Fin 2 => a) ⟶ chargeObj (rowCharges p)) ≫
      curveProj (SimpleClass.unit ℂ C)
        (((BraidGroup.σ (2 : Fin 3))⁻¹, (1 : Fin 3)) : PairCurve 4) (rowCharges p) ≠
      a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C) := by
  intro h
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨τ, hτ, hov⟩ := Measurement.exists_overlap_first p.exactPairing p.unitPair'_isometry
  let F : a ⊗ (a ⊗ 𝟙_ C) ⟶ a ⊗ (p.dual ⊗ (a ⊗ (a ⊗ 𝟙_ C))) :=
    a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C)
  let S := a ◁ p.dual ◁ atFirst (β_ a a).inv (𝟙_ C)
  have hFS : F ≫ dagger (F ≫ S) = τ • 𝟙 _ := by
    have h1 : (F ≫ S) ≫ dagger F = starRingEnd ℂ τ • 𝟙 _ := by
      simp only [F, S, IsUnitaryFusion.dagger_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp,
        Category.assoc]
      rw [hov, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
    have h2 := congrArg dagger h1
    rwa [dagger_comp, dagger_dagger, dagger_smul, dagger_id, Complex.conj_conj] at h2
  have hE : τ • (F ≫ S) = F := by
    refine Eq.trans ?_ ((congrArg (F ≫ ·) (curveProj_eq_crossedPair p)).symm.trans h)
    exact ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg _ (Category.id_comp _))).symm.trans
      ((congrArg (· ≫ F ≫ S) hFS.symm).trans (Category.assoc _ _ _))
  refine Measurement.pairFirst_crossing_ne_smul p.exactPairing p.unitPair'_isometry hβ τ⁻¹
    (Measurement.eq_of_whiskerLeft_eq p.unitPair'_isometry ?_)
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalLinear.whiskerLeft_smul]
  exact (inv_smul_smul₀ hτ _).symm.trans (congrArg (τ⁻¹ • ·) hE)

end Anyon
