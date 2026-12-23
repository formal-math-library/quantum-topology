import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.FibreColimits
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.Middle
import Canon.Lemmas.ComplementaryLemmas.Spectral.CoproductPowersNerve
import Canon.Lemmas.InfinityCat.LeftModuleFamily.UnderlyingComparison
import Canon.Lemmas.InfinityCat.RelativeColimitTransports

/-!
# The value of bimodules over one object

Over an object of `Δᵐ`, the value of a bimodule at the identity of the interval is conservative and
preserves sifted colimits.

## Main results

* `Checks.MoritaMapping.isConservative_fibreMap_bimoduleValue`
* `Checks.MoritaMapping.hasColimits_and_preserves_bimoduleValue`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat InfinityCat InfinityCat.relativeCones

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C L : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}

/-- **The value of bimodules is conservative.** -/
theorem isConservative_fibreMap_bimoduleValue (hp : IsDeltaMonoidal (m + 1) p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B)
    (J : (NDelta.{u} m) _⦋0⦌) :
    IsConservative (fibreMap (bimoduleValue p A B) bimoduleValue_proj J) := by
  intro x y e he
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} (m + 1)) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_of_innerFibration p
  have := innerFibration_proj (p := p) hA.1 hB.1
  have hb : (deltaBimodules.proj p A B).app _ e.edge.1 = (NDelta.{u} m).σ 0 J :=
    (congrArg (fun φ => φ.app _ e.edge) (fibre_ι_comp (deltaBimodules.proj p A B) J)).trans
      (InfinityCat.const_app_one J e.edge)
  obtain ⟨I₁⟩ := ((he.map (fibre _ J).ι).map (pullback.fst p (middleBase.{u} m))).nonempty_invStruct
  have hv : edgeValue e.edge.1 middle =
      (bimoduleValue p A B ≫ pullback.fst p (middleBase.{u} m)).app _ e.edge.1 := by
    have h := bimoduleValue_fst (𝟙 (deltaBimodules p A B : SSet.{u}))
    refine (edgeValue_app (𝟙 _) e.edge.1 middle).trans
      (Eq.trans ?_ (congrArg (fun φ => φ.app _ e.edge.1) h).symm)
    exact congrArg (fun y => (family (𝟙 (deltaBimodules p A B : SSet.{u}))).app _ (y, e.edge.1))
      (InfinityCat.const_app_one middle e.edge.1).symm
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre e
    (isCoCartesianEdge_proj_of_middle hp hA hB e.edge.1 (hb ▸ isInertEdge_degenerate _ _) (by
      rw [hv]
      exact isCoCartesianEdge_of_invStruct p ⟨I₁.ofEq rfl⟩))
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- **The value of bimodules preserves sifted colimits**, which exist. -/
theorem hasColimits_and_preserves_bimoduleValue (hp : IsCoCartesianFibration p) (hA : A ≫ p = 𝟙 _)
    (hB : B ≫ p = 𝟙 _) (hL : IsSifted L) (hcol : ∀ s, HasColimitsOfShape L (fibre p s : SSet.{u}))
    (hF : ∀ {s t : (NDelta.{u} (m + 1)) _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor p f F ∧
      PreservesColimitsOfShape L F) (J : (NDelta.{u} m) _⦋0⦌) :
    HasColimitsOfShape L (fibre (deltaBimodules.proj p A B) J : SSet.{u}) ∧
      PreservesColimitsOfShape L (fibreMap (bimoduleValue p A B) bimoduleValue_proj J) := by
  have : Quasicategory (NDelta.{u} m) := inferInstanceAs (Quasicategory (nerve _))
  have key (d : L ⟶ (fibre (deltaBimodules.proj p A B) J : SSet.{u})) :
      ∃ (h : L ⊗ Δ[1] ⟶ (fibre (deltaBimodules.proj p A B) J : SSet.{u})) (x : _), ι₀ ≫ h = d ∧
        IsColimitCocone h x ∧ IsColimitCocone
          (h ≫ fibreMap (bimoduleValue p A B) bimoduleValue_proj J)
          ((fibreMap (bimoduleValue p A B) bimoduleValue_proj J).app _ x) := by
    obtain ⟨D, hD, hDs⟩ := relativeDiagrams.exists_hom (p := deltaBimodules.proj p A B) (T := Δ[0])
      (fst L Δ[0] ≫ d ≫ (fibre _ J).ι) (SSet.const J)
      (by rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const, comp_const])
    obtain ⟨z, hz, hi, hzc⟩ := exists_isInitialOver_proj hp hA hB hL hcol hF
      (D.app _ (stdSimplex.obj₀Equiv.symm 0))
    obtain ⟨h, x, hh, hx⟩ := exists_eq_coneAt z
      ((app_apexAt D hz).trans (by rw [hDs, SSet.const_app_vertex]))
    refine ⟨h, x, (cancel_mono (fibre _ J).ι).1
      (by rw [Category.assoc, hh, ι₀_coneAt D hz, hD, lift_fst_assoc, Category.id_comp]),
      IsColimitInFibre.of_isInitialOver hi J h x hh hx, ?_⟩
    let φ := fibreIsoOfIsPullback (IsPullback.of_hasPullback p (middleBase.{u} m)) J
    let G := fibreMap (bimoduleValue p A B) bimoduleValue_proj J
    have hG : G ≫ φ.hom ≫ (fibre p _).ι =
        (fibre _ J).ι ≫ bimoduleValue p A B ≫ pullback.fst _ _ := by
      rw [fibreIsoOfIsPullback_hom_ι]
      rfl
    have h₁ : IsColimitCocone (h ≫ G ≫ φ.hom) ((G ≫ φ.hom).app _ x) := by
      refine hzc middle _ _ _ ?_ ?_
      · refine Eq.trans ?_ (coneAt_app (coneFamily (𝟙 _)) (middle, z)).symm
        rw [Category.assoc, Category.assoc, hG, reassoc_of% hh, bimoduleValue_fst, cone_coneFamily,
          coneAt, family_precomp]
        rfl
      · have h₂ := congrArg (fun φ => φ.app _ (middle, z)) (apex_coneFamily (𝟙 (relativeCones
          (deltaBimodules.proj p A B) L)))
        refine (congrArg (fun φ => φ.app _ x) hG).trans (Eq.trans ?_ h₂.symm)
        have h₃ := bimoduleValue_fst (𝟙 (deltaBimodules p A B : SSet.{u}))
        have h₄ := family_precomp (apex (𝟙 (relativeCones (deltaBimodules.proj p A B) L)))
          (𝟙 (deltaBimodules p A B : SSet.{u}))
        rw [Category.comp_id] at h₄
        refine (congrArg (fun φ => φ.app _ x.1) h₃).trans
          (Eq.trans ?_ (congrArg (fun φ => φ.app _ (middle, z)) h₄).symm)
        exact congrArg
          (fun y => (family (𝟙 (deltaBimodules p A B : SSet.{u}))).app _ (middle, y)) hx
    have h₂ := ComplementaryLemmas.isColimitCocone_comp_of_isIso φ.inv h₁
    rw [Category.assoc, Category.assoc, φ.hom_inv_id, Category.comp_id] at h₂
    exact (congrArg (IsColimitCocone (h ≫ G)) (congrArg (fun ψ => ψ.app _ (G.app _ x))
      φ.hom_inv_id)).mp h₂
  refine ⟨fun d => ?_, ?_⟩
  · obtain ⟨h, x, hd, hh, -⟩ := key d
    exact ⟨h, x, hd, hh⟩
  · have := (isCoCartesianFibration_middlePart hp).1
    have := quasicategory_fibre (middlePart.proj p) J
    exact preservesColimitsOfShape_of_exists _ key

end Checks.MoritaMapping

end
