import Canon.DGGPR.Proofs.StateSpace.Cylinder.JoiningCurves
import Canon.DGGPR.StateSpace.Proofs.Lyubashenko.NestedPairs
import Canon.DGGPR.StateSpace.Proofs.Lyubashenko.PrefixCurve
import Canon.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.StatementNotions.LyubashenkoRepresentation.Proofs.HandleCopairing

/-!
# Lyubashenko's operators on the forms

On the forms of the tensor power of the coend, Lyubashenko's operators in the factors are the
meridians, loops and joining curves of twists along the handles of a closed surface.  So a
projective representation of the mapping class group of the standard surface by these operators
takes the twist about the lower curve across a hole to the twist of the prefix.

## Main results

* `StatementNotions.DGGPR.exists_formHandles`: the twists along the handles.
* `StatementNotions.DGGPR.map_prefixTwist`: the value at the curves of the prefixes.
-/

open CategoryTheory MonoidalCategory TensorCat
open Lyubashenko.MappingClass (HandleData atFactorHom tower prefixAt hasStrandTwists_of_isDualCoend)
open Canon.StandardSurface (arcCurve rimCircle gapOval)
open scoped Manifold ContDiff

noncomputable section

universe v

namespace StatementNotions.DGGPR

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C} {Δ : F ⟶ F ⊗ F} {Λ : 𝟙_ C ⟶ F}
  {T S : F ≅ F} {J : F ⊗ F ≅ F ⊗ F}

/-- **Lyubashenko's operators are twists along the handles** of a closed surface. -/
theorem exists_formHandles (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hF : IsDualCoend (𝟭 C) F i) (hop : Lyubashenko.IsHandleOperators θ i w Δ Λ T S J) (g : ℕ) :
    ∃ D : HandleData (LinearEquiv.ProjGenLinGroup k (BraidRep.tensorPow F (g + 1) ⟶ 𝟙_ C)),
      D.IsClosedHandleTwists (g + 1) ∧
      (∀ j : Fin (g + 1),
        D.d (j + 1) = QuotientGroup.mk
          (Linear.homCongr k (BraidRep.atFactor T (g + 1) j) (Iso.refl (𝟙_ C))) ∧
        D.b (j + 1) = QuotientGroup.mk
          (Linear.homCongr k (BraidRep.atFactor (S ≪≫ T ≪≫ S.symm) (g + 1) j)
            (Iso.refl (𝟙_ C)))) ∧
      (∀ j : Fin g, D.a (j + 1) =
        QuotientGroup.mk (Linear.homCongr k (BraidRep.atPair J g j) (Iso.refl (𝟙_ C)))) ∧
      ∀ j, D.e j = atFactorHom k F (g + 1)
        (tower (prefixAt (hasStrandTwists_of_isDualCoend hF θ)) j (g + 1)) := by
  obtain ⟨m, ε, Λ', c, M, ⟨hm, he, hΛ, hd, hdp, hM⟩, hMS, -⟩ := exists_loop hC h1 hop
  have hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X) := fun X => by
    simpa using hop.isCoendComul.2 X
  obtain ⟨γ, hγ⟩ := hF.exists_isDualCoendAntipode
  obtain ⟨N, hN, hN'⟩ := hF.exists_twistAuto θ
  obtain rfl : T = N := Iso.ext (hF.hom_ext fun X => (hop.comp_T X).trans (hN X).symm)
  obtain rfl : S ≪≫ T ≪≫ S.symm = M := Iso.ext (by
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq, hMS])
  have H := hasStrandTwists_of_isDualCoend hF θ
  have h := Lyubashenko.MappingClass.projHandles_isClosedHandleTwists H hop.isRibbon hN hN'
    hm.isLegMul he hΛ hd hM k hop.isLeftCoendPairing.2 hop.isNondegenerate hΔ hγ.2 hdp g.succ_pos
  let D := Lyubashenko.MappingClass.coendHandles H T (S ≪≫ T ≪≫ S.symm) (g + 1)
  let φ := atFactorHom k F (g + 1)
  refine ⟨⟨fun j => φ (D.d j), fun j => φ (D.b j), fun j => φ (D.e j), fun j => φ (D.a j),
    fun j => φ (D.z j), fun j => φ (D.zL j), fun j => φ (D.s j), fun j => φ (D.γ j)⟩,
    ⟨Lyubashenko.MappingClass.coendHandles_isHandleTwists H hN hop.isRibbon hN' hm.isLegMul he hΛ
      hd hM (g + 1) φ _ rfl fun {j} hj hj' => Lyubashenko.MappingClass.atFactorHom_congr k ?_,
    Lyubashenko.MappingClass.atFactorHom_congr k h.e_last,
    (Lyubashenko.MappingClass.atFactorHom_congr k (y := 1) ?_).trans (map_one φ)⟩,
    fun j => ⟨Lyubashenko.MappingClass.atFactorHom_meridian T k j,
      Lyubashenko.MappingClass.atFactorHom_meridian _ k j⟩, fun j => ?_, fun _ => rfl⟩
  · rw [map_pow, map_mul]
    exact h.pow_six hj hj'
  · exact h.z_last.trans (map_one _).symm
  · rw [← atFactorHom_lastPair,
      ← joiningAt_eq H hop.comp_J]
    rfl

/-- **The twists about the curves of the prefixes.**  A projective representation of the mapping
class group of the standard surface by Lyubashenko's operators on the forms takes the twist about
the first upper curve, or a later lower one, to the twist of the prefix. -/
theorem map_prefixTwist (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hF : IsDualCoend (𝟭 C) F i) (hop : Lyubashenko.IsHandleOperators θ i w Δ Λ T S J) {g : ℕ}
    {o : Manifold.Orientation (𝓡 2) (Canon.HandlebodyProfile.Surface (g + 1))}
    (ρ : Surface.Mod o (∅ : Set (Canon.HandlebodyProfile.Surface (g + 1))) →*
      LinearEquiv.ProjGenLinGroup k (BraidRep.tensorPow F (g + 1) ⟶ 𝟙_ C))
    (hd : ∀ (j : Fin (g + 1)) s, Surface.IsDehnTwist o ∅ (arcCurve (g + 1) true j.2).range s →
      ρ s = QuotientGroup.mk
        (Linear.homCongr k (BraidRep.atFactor T (g + 1) j) (Iso.refl (𝟙_ C))))
    (hb : ∀ (j : Fin (g + 1)) s, Surface.IsDehnTwist o ∅ (rimCircle (g + 1) j) s →
      ρ s = QuotientGroup.mk
        (Linear.homCongr k (BraidRep.atFactor (S ≪≫ T ≪≫ S.symm) (g + 1) j) (Iso.refl (𝟙_ C))))
    (ha : ∀ (j : Fin g) s, Surface.IsDehnTwist o ∅ (gapOval (g + 1) (j + 1)) s →
      ρ s = QuotientGroup.mk (Linear.homCongr k (BraidRep.atPair J g j) (Iso.refl (𝟙_ C))))
    (j : Fin (g + 1)) :
    (∃ s, Surface.IsDehnTwist o ∅ (arcCurve (g + 1) (decide ((j : ℕ) = 0)) j.2).range s) ∧
      ∀ s, Surface.IsDehnTwist o ∅ (arcCurve (g + 1) (decide ((j : ℕ) = 0)) j.2).range s →
        ρ s = atFactorHom k F (g + 1)
          (tower (prefixAt (hasStrandTwists_of_isDualCoend hF θ)) (j + 1) (g + 1)) := by
  obtain ⟨D, hD, hdb, hDa, hDe⟩ := exists_formHandles hC h1 hF hop g
  obtain ⟨h, h'⟩ := Canon.StandardSurface.exists_isDehnTwist_handleCurves o
  refine ⟨Canon.StandardSurface.exists_isDehnTwist_range o _, fun s hs => ?_⟩
  rw [← hDe]
  refine map_prefixCurve ρ hD.toIsHandleTwists (fun l hl => ?_)
    (fun l hl => ?_) (fun l hl => ?_) j.2 hs
  · obtain ⟨t, ht⟩ := (h ⟨l, hl⟩).1
    exact ⟨t, ht, (hd ⟨l, hl⟩ t ht).trans (hdb ⟨l, hl⟩).1.symm⟩
  · obtain ⟨t, ht⟩ := (h ⟨l, hl⟩).2
    exact ⟨t, ht, (hb ⟨l, hl⟩ t ht).trans (hdb ⟨l, hl⟩).2.symm⟩
  · obtain ⟨t, ht⟩ := h' ⟨l, by omega⟩
    exact ⟨t, ht, (ha ⟨l, by omega⟩ t ht).trans (hDa ⟨l, by omega⟩).symm⟩

end StatementNotions.DGGPR

end
