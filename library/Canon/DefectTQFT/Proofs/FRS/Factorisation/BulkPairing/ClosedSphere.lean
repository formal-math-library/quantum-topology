/-
The closed drawing of the two-point sphere and its value.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.Chart
import Canon.DefectTQFT.Proofs.FRS.SphereParts
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Value
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.PremodularTrace

/-!
# The closed drawing of the two-point sphere

The sketch of the two-point sphere, with its levels stretched over the unit interval, has nothing
on its two faces, so through the screen it is a closed decorated three-sphere.  Its number is the
value of the sketch times the number of the sphere without ribbons.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.screenDiagram`: the diagram.
* `DefectTQFT.FRS.SphereSketch.closedSphere`: the closed drawing.

## Main results

* `DefectTQFT.FRS.SphereSketch.closedValue_closedSphere`: its number.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj Set RibbonGraphB DGGPR
  BordismB
open LatticeConjectures.Skein (IsSpaceChart)
open DefectTQFT.FrobeniusNetwork (bareField)
open DefectTQFT.HandlebodyModel (figure_eq_image)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

section Drawing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A] {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
  (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false)

/-- The sketch over the levels of the screen. -/
def screenSketch : GraphSketch C :=
  (sketch A φ a c).precomp climb contDiff_climb

omit [RightRigidCategory C] in
/-- All its events lie over the unit interval. -/
theorem isWindow_screenSketch : (screenSketch A φ a c).IsWindow 0 1 :=
  (sketch A φ a c).isWindow_precomp (by
    rw [climb_apply, climb_apply, show (-6 : ℝ) + 79 / 10 * 0 = -6 by norm_num,
      show (-6 : ℝ) + 79 / 10 * 1 = 19 / 10 by norm_num]
    exact isWindow_sketch A φ a c (by simp [levels]) (by simp [levels]) (by norm_num))

omit [RightRigidCategory C] in
/-- No ribbon reaches the first or the last level. -/
theorem row_screenSketch_eq_empty {t : ℝ} (ht : t = 0 ∨ t = 1)
    (h : (screenSketch A φ a c).IsCut t) : ((screenSketch A φ a c).row t h).pts = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨q, h₁, h₂⟩, rfl⟩
  have e₁ : q.ends.1 < climb t := climb.symm_apply_lt.1 h₁
  have e₂ : climb t < q.ends.2 := climb.lt_symm_apply.1 h₂
  rcases ht with rfl | rfl <;> rw [climb_apply] at e₁ e₂ <;>
    rcases q with ⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    norm_num [Ribbon.ends, poleLevel, scale] at e₁ <;>
    norm_num [Ribbon.ends, poleLevel, scale] at e₂

/-- **The diagram of the two-point sphere on the screen.** -/
def screenDiagram : Diagram ((screenSketch A φ a c).row 0 (isWindow_screenSketch A φ a c).low)
    ((screenSketch A φ a c).row 1 (isWindow_screenSketch A φ a c).high) :=
  (screenSketch A φ a c).diagram (isWindow_screenSketch A φ a c)

/-- **The closed drawing of the two-point sphere.** -/
def closedSphere :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty where
  toBordismB := BordismB.sphere 2
  graph :=
    { bottom := (screenSketch A φ a c).row 0 (isWindow_screenSketch A φ a c).low
      top := (screenSketch A φ a c).row 1 (isWindow_screenSketch A φ a c).high
      diagram := screenDiagram A φ a c
      nhd := univ
      chart := fun _ => screenChart
      isOpen_nhd := isOpen_univ
      support_subset_nhd := subset_univ _
      contMDiffOn_chart := fun _ => isSpaceChart_screenChart.contMDiffOn
      injOn_chart := fun _ => isSpaceChart_screenChart.injOn
      preservesAt_chart := fun _ _ hp => isSpaceChart_screenChart.preservesAt _ hp
      bottom_end := fun _ hx => absurd hx
        ((row_screenSketch_eq_empty A φ a c (Or.inl rfl) _).symm ▸ notMem_empty _)
      marks_bottom := fun _ hp => False.elim hp
      top_end := fun _ hx => absurd hx
        ((row_screenSketch_eq_empty A φ a c (Or.inr rfl) _).symm ▸ notMem_empty _)
      marks_top := fun _ hp => False.elim hp }
  weight := 0

/-- The squares stand upright in the plane of the centres. -/
theorem upright_screenDiagram (n : Fin (screenDiagram A φ a c).graph.coupons) (q : ℝ × ℝ) :
    ((screenDiagram A φ a c).plaque n q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((screenDiagram A φ a c).plaque n) q (0, 1) = (0, 0, s) := by
  set S := screenSketch A φ a c
  set x := ((S.couponNo 0 1).symm n).1
  refine ⟨rfl, _, div_pos (sub_pos.2 (S.bot_lt_top x)) (sub_pos.2 zero_lt_one), ?_⟩
  show fderiv ℝ (S.cubeSquare 0 1 x) q (0, 1) = _
  rw [GraphSketch.fderiv_cubeSquare]
  simp

end Drawing

/-- Between empty rows an endomorphism of the unit read as a value is its multiple of the empty
identification. -/
theorem eq_smul_of_planarValue {k : Type*} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] {X Y : Boundary C}
    (hX : X.pts = ∅) (hY : Y.pts = ∅) (e : X.colWord = []) (e' : Y.colWord = [])
    {p : X.evalObj ⟶ Y.evalObj} {ψ : 𝟙_ C ⟶ 𝟙_ C} {s : k} (hψ : ψ = s • 𝟙 (𝟙_ C))
    (h : X.evalObjIso.inv ≫ p ≫ Y.evalObjIso.hom =
      (Autonomous.castIso TangleB.RibbonCat.signedObj e).hom ≫ ψ ≫
        (Autonomous.castIso TangleB.RibbonCat.signedObj e').inv)
    (eX : X.evalObj = Y.evalObj) : p = s • eqToHom eX := by
  obtain rfl : X = Y := by
    cases X; cases Y; cases hX; cases hY; rfl
  subst hψ
  rw [eqToHom_refl]
  have h1 : p = X.evalObjIso.hom ≫
      ((Autonomous.castIso TangleB.RibbonCat.signedObj e).hom ≫ (s • 𝟙 (𝟙_ C)) ≫
        (Autonomous.castIso TangleB.RibbonCat.signedObj e').inv) ≫ X.evalObjIso.inv := by
    rw [← h]
    simp
  rw [h1]
  erw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} {A : C} [FrobeniusObj A]

/-- **The number of the closed drawing**: the value of the two fields through the two copairings
times the number of the sphere without ribbons. -/
theorem closedValue_closedSphere (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))
    (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false) :
    closedValue Z.map Z.unit (closedSphere A φ a c) =
      TensorCat.endScalar k (fieldCopairing a c ≫
          (bareField A (φ true) ⊗ₘ bareField A (φ false)) ≫ μ[A] ≫ ε[A]) *
        closedValue Z.map Z.unit
          (DecoratedCobordism.plain (S := (DecoratedSurface.empty : DecoratedSurface C))
            (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) 0) := by
  have := hθ.1.1
  set S := screenSketch A φ a c
  set h := isWindow_screenSketch A φ a c
  set X := S.row 0 h.low
  set Y := S.row 1 h.high
  set ψ := fieldCopairing a c ≫ (bareField A (φ true) ⊗ₘ bareField A (φ false)) ≫ μ[A] ≫ ε[A]
  set s := TensorCat.endScalar k ψ
  have hX : X.pts = ∅ := row_screenSketch_eq_empty A φ a c (Or.inl rfl) _
  have hY : Y.pts = ∅ := row_screenSketch_eq_empty A φ a c (Or.inr rfl) _
  have hcX : X.IsCentred := S.isCentred_row 0 h.low
  have hcY : Y.IsCentred := S.isCentred_row 1 h.high
  have eX : X.evalObj = Y.evalObj := by
    cases hXd : X
    cases hYd : Y
    rw [hXd] at hX
    rw [hYd] at hY
    cases hX
    cases hY
    rfl
  obtain ⟨_, e₀, e₁, hval⟩ := readsAs_sketch hθ.1.2 hμΔ φ hφ a c climb contDiff_climb
    (t₀ := 0) (t₁ := 1) (by rw [climb_apply]; norm_num) (by rw [climb_apply]; norm_num)
  exact Z.closedValue_of_drawing hθ hD hX hY hcX hcY (screenDiagram A φ a c)
    (fun n q _ => upright_screenDiagram A φ a c n q) eX
    (eq_smul_of_planarValue hX hY e₀ e₁
      (TensorCat.endScalar_smul_id_eq TensorCat.IsTensor.unit_end ψ).symm hval eX)
    (V := closedSphere A φ a c) isSpaceChart_screenChart (subset_univ _)
    (Diffeomorph.refl (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier ∞) (CGP.isBordismEquiv_refl _)
    ((BordismFigure.map_id_eq (X := (BordismB.sphere 2).carrier) _).trans
      (figure_eq_image (closedSphere A φ a c).graph hX hY fun _ => rfl))

end DefectTQFT.FRS.SphereSketch

end
