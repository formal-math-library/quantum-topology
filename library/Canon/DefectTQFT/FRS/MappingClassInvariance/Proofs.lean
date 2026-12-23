/-
Invariance of correlators under mapping classes: the proof.
-/
import Canon.DefectTQFT.FRS.Correlator.Proofs
import Canon.DefectTQFT.FRS.MappingClassInvariance.Statements
import Canon.DefectTQFT.Proofs.FRS.Existence
import Canon.DefectTQFT.Proofs.FRS.MappingClassInvariance
import Canon.DefectTQFT.Proofs.FRS.Rescaling

/-!
# Invariance of correlators under mapping classes: the proof

The operator of a lifted isomorphism, the value of a mapping cylinder, carries the vector of one
construction to that of another.  For a special algebra a multiple of a correlator is the correlator
of a normalised algebra, which is unique, so the operator of an isomorphism of a world sheet with
itself fixes it.

## Main results

* `DefectTQFT.FRS.correlator_map_eq_proved`: the theorem.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj AlgebraicTopology TensorCat
open scoped ContDiff Manifold

namespace DefectTQFT.FRS

/-- **Invariance of correlators under mapping classes.**

Route: the independence of the triangulation, cited as a proposition, is
`DefectTQFT.FRS.Model.IsNormalModel.existsUnique_isCorrelator`, for the model of
`DefectTQFT.FRS.exists_normalModel_of_wideLoops` and `DefectTQFT.FRS.hasWideLoops`; the source's
computation with a transported triangulation and the functoriality without anomaly are
`DefectTQFT.FRS.isCorrelator_of_isCylinderOperator`, with `DefectTQFT.FRS.Double.map_lagrangian` for
the footnote on Lagrangian subspaces and `DefectTQFT.FRS.isCylinderOperator_comp` for the
representation.  The theory itself, which the source takes from Turaev, exists by
`DefectTQFT.RT.exists_rtTheory`.  Departure: the source normalises the comultiplication beforehand;
here a correlator of a special algebra is carried to one of the algebra with `Δ ≫ μ = 𝟙` by
`DefectTQFT.FRS.exists_smul_isCorrelator_rescale`. -/
theorem correlator_map_eq_proved {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModularTensorCategory ℂ θ) {D : ℂ}
    (hD : D ^ 2 = premodularDim ℂ θ) {A : C} [FrobeniusObj A]
    (hA : IsSpecialSymmetricFrobenius ℂ θ A) :
    Nonempty (RTTheory ℂ θ D) ∧
    ∀ Z : RTTheory ℂ θ D,
    (∀ X : WorldSheet ℂ A, Nonempty (Double X) ∧
      ∀ Xd : Double X, (∃ x, IsCorrelator Z Xd x) ∧
        (Δ[A] ≫ μ[A] = 𝟙 A → ∃! x, IsCorrelator Z Xd x)) ∧
    (∀ (X Y : WorldSheet ℂ A) (Xd : Double X) (Yd : Double Y) (f : WorldSheet.Iso X Y),
      (∃! g : Xd.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Yd.surface.surface.carrier,
        Xd.IsLift Yd f g) ∧
      (∀ g, Xd.IsLift Yd f g → Yd.surface.lagrangian.map
        (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) = Xd.surface.lagrangian) ∧
      (∃ (f₁ : WorldSheet.Iso X Y) (g : _) (φ : Z.obj Xd.surface ⟶ Z.obj Yd.surface),
        f.IsIsotopic f₁ ∧ Xd.IsLift Yd f₁ g ∧ IsCylinderOperator Z.map g φ) ∧
      (∀ (W : WorldSheet ℂ A) (Wd : Double W) (f' : WorldSheet.Iso Y W) g g'
          (φ : Z.obj Xd.surface ⟶ Z.obj Yd.surface) (φ' : Z.obj Yd.surface ⟶ Z.obj Wd.surface),
        Xd.IsLift Yd f g → Yd.IsLift Wd f' g' → IsCylinderOperator Z.map g φ →
          IsCylinderOperator Z.map g' φ' → IsCylinderOperator Z.map (g.trans g') (φ ≫ φ')) ∧
      ∀ g (φ : Z.obj Xd.surface ⟶ Z.obj Yd.surface), Xd.IsLift Yd f g →
        IsCylinderOperator Z.map g φ → ∀ x, IsCorrelator Z Xd x →
          IsCorrelator Z Yd (φ x)) ∧
    ∀ (X : WorldSheet ℂ A) (Xd : Double X) (f : WorldSheet.Iso X X) g
      (φ : Z.obj Xd.surface ⟶ Z.obj Xd.surface), Xd.IsLift Xd f g →
        IsCylinderOperator Z.map g φ → ∀ x, IsCorrelator Z Xd x → φ x = x := by
  have hθ' : TensorCat.IsModular ℂ θ := by
    classical
    obtain ⟨hP, hfin, hS⟩ := hθ
    exact ⟨hP, Finite.of_fintype _, Matrix.nondegenerate_iff_det_ne_zero.2
      ((Matrix.isUnit_iff_isUnit_det _).1 hS).ne_zero⟩
  obtain ⟨Z₀, -⟩ := RT.exists_rtTheory hθ' hD
  refine ⟨⟨Z₀⟩, fun Z => ⟨fun X => ⟨Double.nonempty X, fun Xd => ⟨?_, fun h => ?_⟩⟩,
    fun X Y Xd Yd f => ?_, fun X Xd f g φ hg hφ x hx => ?_⟩⟩
  · obtain ⟨M, hM⟩ := exists_isFRSCobordism Xd
    exact ⟨_, M, hM, rfl⟩
  · obtain ⟨P, hP⟩ := exists_normalModel_of_wideLoops Z hθ' hD Xd fun F m a h₀ b =>
      hasWideLoops Z hθ' hD h h₀ b
    exact hP.existsUnique_isCorrelator Z hθ' hD hA.symmetric h
  · obtain ⟨F, g₁, φ₁, h0, hF, hg₁, hφ₁⟩ := exists_isCylinderOperator Xd Yd f
    exact ⟨Double.existsUnique_isLift Xd Yd f, fun g hg => Double.map_lagrangian hg,
      ⟨F 1, g₁, φ₁, ⟨F, h0, rfl, hF⟩, hg₁, hφ₁⟩,
      fun W Wd f' g g' φ φ' hg hg' hφ hφ' =>
        isCylinderOperator_comp Z.isGraphTQFT.1 hg' hφ hφ',
      fun g φ hg hφ x hx => isCorrelator_of_isCylinderOperator Z.isGraphTQFT.1 hg hφ hx⟩
  · obtain ⟨b, hb, hm⟩ := hA.comul_mul
    have hεsym := hA.symmetric
    obtain ⟨s, hs, hsx⟩ := exists_smul_isCorrelator_rescale Z (Units.mk0 b hb) hx
    -- the operator fixes the only correlator of the normalised algebra
    let := rescaleFrobenius (k := ℂ) ‹FrobeniusObj A› (Units.mk0 b hb)
    have hsym : IsSymmetricAlgebra A θ ε[A] := isSymmetricAlgebra_smul hεsym b
    have hm' : Δ[A] ≫ μ[A] = 𝟙 A := by
      refine (Linear.smul_comp _ _ _ _ _ _).trans ?_
      rw [hm, smul_smul]
      simp [hb]
    obtain ⟨P, hP⟩ := exists_normalModel_of_wideLoops Z hθ' hD Xd fun F m a h₀ b =>
      hasWideLoops Z hθ' hD hm' h₀ b
    have hu := hP.existsUnique_isCorrelator Z hθ' hD hsym hm'
    have := hu.unique (isCorrelator_of_isCylinderOperator Z.isGraphTQFT.1 hg hφ hsx) hsx
    rw [map_smul] at this
    exact smul_right_injective _ hs this

end DefectTQFT.FRS
