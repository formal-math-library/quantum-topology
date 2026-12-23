import Canon.BraidRep.AtFactor
import Canon.BraidRep.AtPair
import Canon.DefectTQFT.Proofs.RT.Handlebody.Model
import Canon.DGGPR.Proofs.StateSpace.Cylinder.JoiningCurves
import Canon.DGGPR.StateSpace.Proofs.Presentation.Model
import Canon.DGGPR.StateSpace.Proofs.Presentation.Theory
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Monodromy
import Canon.Lemmas.TensorCat.FactorizableIntegral
import Canon.StatementNotions.LyubashenkoRepresentation.Proofs.HandleCopairing

/-!
# Models of the fillings and the algebra of the state spaces

Lyubashenko's operators exist for every non-zero integral, the constant that normalises it being
a square root of the inverse of the product of the twist values.  A handle model is a model of the
fillings of the standard surface on which the twists about the handle curves act as these operators.

## Main definitions

* `FieldTheoryResults.DGGPR.SiteModel.TwistActs`, `FieldTheoryResults.DGGPR.HasHandleModel`.

## Main results

* `FieldTheoryResults.DGGPR.exists_handleAlgebra`: the algebra of the statement.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB DGGPR DGGPR.Spanning DGGPR.Universal
  DGGPR.StateSpace Canon
open Canon.StandardSurface (arcCurve rimCircle gapOval isHandleCurves_arcCurve)
open DefectTQFT.HandlebodyModel (handleSurface)
open StatementNotions.DGGPR (exists_contraction innerPairing_eq isTwoSidedIntegral_smul
  leg_innerPairing_twist)

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] {L : CobordismLaws C}

/-- There are twists about the curve `γ`, and each of them has a mapping cylinder that acts on
the coupons of the model as `A`. -/
def SiteModel.TwistActs {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k} {S : DecoratedSurface C}
    {P : SitePair S} {X : C} (M : SiteModel τ P X) (γ : Set S.surface.carrier) (A : X ≅ X) :
    Prop :=
  (∃ s, Surface.IsDehnTwist S.surface.orientation ∅ γ s) ∧
    ∀ s, Surface.IsDehnTwist S.surface.orientation ∅ γ s →
      ∃ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
        (hf : f.toHomeomorph ∈
          Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
        (N : DecoratedCobordism S S) (h : N.IsAdmissible),
        s = QuotientGroup.mk ⟨f.toHomeomorph, hf⟩ ∧ N.IsMappingCylinder f ∧
          M.ActsAs (Cob.homMk (S := (⟨S⟩ : Cob L)) (T := ⟨S⟩) N h) A.hom

/-- The standard surface of genus `g + 1` has a pair of sites with a model of coupons into
`F^{⊗(g+1)}`, on which the twists about the arcs across the holes, the circles round them and the
ovals over the gaps act as Lyubashenko's operators. -/
def HasHandleModel (τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k) {F : C} (TL SL : F ≅ F)
    (J : F ⊗ F ≅ F ⊗ F) (g : ℕ) : Prop :=
  ∃ (P : SitePair (handleSurface (C := C) g))
    (M : SiteModel τ P (BraidRep.tensorPow F (g + 1))),
    (∀ j : Fin (g + 1),
      M.TwistActs (arcCurve (g + 1) true j.2).range (BraidRep.atFactor TL (g + 1) j) ∧
        M.TwistActs (rimCircle (g + 1) j)
          (BraidRep.atFactor (SL ≪≫ TL ≪≫ SL.symm) (g + 1) j)) ∧
      ∀ j : Fin g, M.TwistActs (gapOval (g + 1) (j + 1)) (BraidRep.atPair J g j)

variable [IsAlgClosed k] (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i)
  {w : F ⊗ F ⟶ 𝟙_ C} (hw : TensorCat.IsLeftCoendPairing F i w)
  (hnd : TensorCat.IsNondegeneratePairing w)

include hC h1 hθ hF hw hnd in
/-- **The algebra of the state spaces.** The category is unimodular, the coend has a non-zero
integral, and each gives Lyubashenko's operators after a normalisation. -/
theorem exists_handleAlgebra :
    ∃ (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) (Δ : F ⟶ F ⊗ F),
      (TensorCat.IsDistinguishedInvertible (𝟙_ C) ∧ TensorCat.IsDualCoendMul (𝟭 C) hF m ∧
        TensorCat.IsCoendCounit (𝟭 C) F i ε ∧ TensorCat.IsCoendComul (𝟭 C) F i Δ ∧
        ∃ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ) ∧
      ∀ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ →
        ∃ (c : k) (TL SL : F ≅ F) (J : F ⊗ F ≅ F ⊗ F),
          Lyubashenko.IsHandleOperators θ i w Δ (c • Λ) TL SL J := by
  have hu : TensorCat.IsDistinguishedInvertible (𝟙_ C) := by
    have := Lyubashenko.isTensor hC h1
    have := hC.2
    obtain ⟨a, ha⟩ := hC.2.abelian
    subst ha
    exact TensorCat.isDistinguishedInvertible_unit_of_isNondegeneratePairing k hθ hF hw.2 hnd
  obtain ⟨m, hm, ε, -, N, N', hε, -, hN, hN', hex, -, hval⟩ :=
    Lyubashenko.exists_coendIntegralData hC h1 hθ hF hw hnd
  obtain ⟨Δ, hΔ⟩ := hF.exists_coendComul
  obtain ⟨T, hT, hT'⟩ := hF.exists_twistAuto θ
  obtain rfl : N = T.hom := hF.hom_ext fun X => (hN X).trans (hT X).symm
  obtain rfl : N' = T.inv := hF.hom_ext fun X => (hN' X).trans (hT' X).symm
  obtain ⟨Ω, hΩ⟩ := StatementNotions.exists_coendMonodromyIso hF
  have hΔ' : TensorCat.IsCoendComul (𝟭 C) F i Δ := ⟨hF, fun X => by simp [hΔ X]⟩
  refine ⟨m, ε, Δ, ⟨hu, hm, hε, hΔ', hex⟩, fun Λ ⟨hΛ0, hΛ⟩ => ?_⟩
  obtain ⟨dp, dm, hdp, hdm, hp, hq, c, hc, hcd⟩ := hval Λ hΛ0 hΛ
  have hdp' : (c • Λ) ≫ T.hom ≫ ε = (c * dp) • 𝟙 (𝟙_ C) := by
    rw [Linear.smul_comp, hdp, smul_smul]
  have hdm' : (c • Λ) ≫ T.inv ≫ ε = (c * dm) • 𝟙 (𝟙_ C) := by
    rw [Linear.smul_comp, hdm, smul_smul]
  have hcΛ := isTwoSidedIntegral_smul hΛ c
  obtain ⟨S, -, -, -, -, hS, -⟩ := exists_contraction hθ hF hw.2 hnd hΔ hT hm
    (fun X => by simpa using hε.2 X) hcΛ (mul_ne_zero hc hp) (mul_ne_zero hc hq) hdp' hdm'
  refine ⟨c, T, S, Ω ≪≫ (T ⊗ᵢ T), hθ, hw, hnd, hΔ', ⟨m, ε, hm, hε, hcΛ, ?_⟩, hT, hS, fun X Y => ?_⟩
  · rw [hdp', hdm', Linear.smul_comp, Linear.comp_smul, smul_smul, hcd, one_smul, Category.id_comp]
  · rw [Iso.trans_hom, ← innerPairing_eq hF hw.2 hΔ hΩ]
    exact leg_innerPairing_twist hθ hF hw.2 hΔ hT X Y

end FieldTheoryResults.DGGPR

end
