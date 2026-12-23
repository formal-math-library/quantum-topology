/-
Rigidity of a pair is carried along a column without critical points at either end.
-/
import Canon.FoamCategories.Ball.Proofs.RigidDescending

/-!
# Carrying along a column

A fine column without critical points has local equivalences, which between adapted drawings are
tangle maps, balanced and inverse to each other up to homotopy.  Composed with them tangle maps
to or from one drawing are tangle maps to or from the other, so rigidity passes from a pair with
the one to the pair with the other.

## Main results

* `FloerLinks.LocalMaps.exists_columnEquiv`: the tangle maps of a column.
* `FloerLinks.LocalMaps.isRigidAt_of_column_right`: **carrying at the target.**
* `FloerLinks.LocalMaps.isRigidAt_of_column_left`: **carrying at the source.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {X₀ X : Canon.DrawnDiagram} {T : Canon.LinkCobordism X₀.link X.link}
  {c : ℝ × ℝ} {r : ℝ} {K : T.ColumnCut c r 0 1 X₀.drawing X.drawing} {A₀ : Drawn X₀.link}
  {A : Drawn X.link} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ} {d : ℤ}

/-- **A column without critical points gives balanced tangle maps between adapted drawings, inverse
up to homotopy.** -/
theorem exists_columnEquiv (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hM : HasMoveEquivs N) (hfine : T.IsFine) (hreg : ∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p)
    (hcol : T.IsColumn c r 0 1) (hAd : SectionsAdapted K 0 1 A₀ A o ρ m) :
    ∃ (p q : ℤ) (f : GradedChainMap N A₀.diagram A.diagram 0)
      (g : GradedChainMap N A.diagram A₀.diagram 0),
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f ∧
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m g ∧
      TangleMaps.IsRootBalanced p f ∧ TangleMaps.IsRootBalanced q g ∧
      FoamKom.homMk (X := A₀.kom N) (Y := A.kom N) f ≫ FoamKom.homMk g = 𝟙 _ ∧
      FoamKom.homMk (X := A.kom N) (Y := A₀.kom N) g ≫ FoamKom.homMk f = 𝟙 _ := by
  obtain ⟨δ, hδ, hloc⟩ := exists_isLocalEquiv_of_isColumn hC hL hA hT hR hfine hcol T.slice_zero
    T.slice_one K
  obtain ⟨φ, hφ⟩ := hasSmallValues_equivTheory hC hL (isLawfulData hC hL hA hasCarriers hR) hM
    hfine hreg δ 0 hδ 0 1 X₀ X zero_le_one (fun _ => le_rfl) T.slice_zero T.slice_one
  obtain ⟨hφ', ψ, hψ, hφψ, hψφ⟩ := hloc φ hφ
  obtain ⟨f, α, β, hf, ⟨p, -, -, hp⟩, hα, hβ, ef⟩ := hφ' A₀ A o ρ m hAd
  obtain ⟨g, β', α', hg, ⟨q, -, -, hq⟩, hβ', hα', eg⟩ :=
    hψ A A₀ o ρ m (SectionsAdapted.symm hAd)
  obtain rfl := hC.unique X₀.drawing.generic hα hα'
  obtain rfl := hC.unique X.drawing.generic hβ hβ'
  obtain ⟨f₀, hf₀, hfh⟩ := exists_isTangleMap_of_eq (mul_zero _) hf
  obtain ⟨g₀, hg₀, hgh⟩ := exists_isTangleMap_of_eq (mul_zero _) hg
  have hα₀ : IsIso α := by
    rw [hC.unique X₀.drawing.generic hα
      (isComparison_comparisonIso hC X₀.drawing.generic (drawn X₀) A₀)]
    infer_instance
  have hβ₀ : IsIso β := by
    rw [hC.unique X.drawing.generic hβ
      (isComparison_comparisonIso hC X.drawing.generic (drawn X) A)]
    infer_instance
  refine ⟨p, q, f₀, g₀, hf₀, hg₀, TangleMaps.IsRootBalanced.of_isHomotopic_of_eq hfh (hp rfl),
    TangleMaps.IsRootBalanced.of_isHomotopic_of_eq hgh (hq rfl), ?_, ?_⟩
  · rw [(FoamKom.homMk_eq_iff (X := A₀.kom N) (Y := A.kom N)).2 hfh,
      (FoamKom.homMk_eq_iff (X := A.kom N) (Y := A₀.kom N)).2 hgh, ← cancel_epi α, ← Category.assoc,
      ← ef, Category.assoc, ← eg, reassoc_of% hφψ, Category.comp_id]
  · rw [(FoamKom.homMk_eq_iff (X := A₀.kom N) (Y := A.kom N)).2 hfh,
      (FoamKom.homMk_eq_iff (X := A.kom N) (Y := A₀.kom N)).2 hgh, ← cancel_epi β, ← Category.assoc,
      ← eg, Category.assoc, ← ef, reassoc_of% hψφ, Category.comp_id]

/-- **Rigidity passes along a column at the target.** -/
theorem isRigidAt_of_column_right (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hM : HasMoveEquivs N) (hfine : T.IsFine) (hreg : ∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p)
    (hcol : T.IsColumn c r 0 1) (hAd : SectionsAdapted K 0 1 A₀ A o ρ m)
    {E : GlFoam.DrawnDiagram}
    (h : TangleMaps.IsRigidAt N E A₀.diagram (Canon.roundDisc o ρ) m d) :
    TangleMaps.IsRigidAt N E A.diagram (Canon.roundDisc o ρ) m d := by
  obtain ⟨-, q, f, g, -, hg, -, hgb, -, hgf⟩ :=
    exists_columnEquiv hC hL hA hT hR hM hfine hreg hcol hAd
  intro s u v hu
  refine TangleMaps.Carries.isRigidAt hu.1.2.2.2.1 A.uncoloured A₀.uncoloured
    ⟨0, q, FoamKom.identity N E, g, ?_, SplitMono.mono ⟨FoamKom.homMk f, hgf⟩,
      TangleMaps.isRootBalanced_identity E, hgb, fun k hk => ?_⟩ h s u v hu
  · rw [FoamKom.homMk_identity ⟨E⟩]
    infer_instance
  obtain ⟨k', hk', hkh⟩ := exists_isTangleMap_of_eq (show d + 0 = d by ring)
    (hT.compose hAd.rim' hk hg)
  exact ⟨k', hk', hkh.trans (FoamKom.isHomotopic_of_eq (by ring) fun i => by
    simp only [FoamKom.compose, FoamKom.identity, LinearMap.comp_id])⟩

/-- **Rigidity passes along a column at the source.** -/
theorem isRigidAt_of_column_left (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hM : HasMoveEquivs N) (hfine : T.IsFine) (hreg : ∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p)
    (hcol : T.IsColumn c r 0 1) (hAd : SectionsAdapted K 0 1 A₀ A o ρ m)
    {B : GlFoam.DrawnDiagram}
    (h : TangleMaps.IsRigidAt N A₀.diagram B (Canon.roundDisc o ρ) m d) :
    TangleMaps.IsRigidAt N A.diagram B (Canon.roundDisc o ρ) m d := by
  obtain ⟨p, -, f, g, hf, -, hfb, -, -, hgf⟩ :=
    exists_columnEquiv hC hL hA hT hR hM hfine hreg hcol hAd
  intro s u v hu
  refine TangleMaps.Carries.isRigidAt A.uncoloured hu.1.2.2.2.2.1 hu.1.2.2.2.2.1
    ⟨p, 0, f, FoamKom.identity N B, SplitEpi.epi ⟨FoamKom.homMk g, hgf⟩, ?_,
      hfb, TangleMaps.isRootBalanced_identity B, fun k hk => ?_⟩ h s u v hu
  · rw [FoamKom.homMk_identity ⟨B⟩]
    infer_instance
  obtain ⟨k', hk', hkh⟩ := exists_isTangleMap_of_eq (show 0 + d = d by ring)
    (hT.compose hAd.rim' hf hk)
  exact ⟨k', hk', hkh.trans (FoamKom.isHomotopic_of_eq (by ring) fun i =>
    (LinearMap.id_comp _).symm)⟩

end FloerLinks.LocalMaps

end
