import Canon.Lemmas.ComplementaryLemmas.GridSpectra.Shift
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.InfinityCat.Stable.LoopCriterion

/-!
# Spectrum objects on the grid form a stable ∞-category

For an ∞-category with a zero object and pullbacks the spectrum objects `SSet.stabilization` have a
zero object, pullbacks and invertible loops, so they form a stable ∞-category (Lurie, *Higher
algebra*, Corollary 1.4.2.17).  In particular spectra do.

## Main results

* `ComplementaryLemmas.isStableCategory_stabilization`
* `ComplementaryLemmas.isStableCategory_infinityCategoryOfSpectra`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open MonoidalClosed (curry)

noncomputable section

namespace ComplementaryLemmas

variable {X : SSet.{u}} [Quasicategory X]

/-- The square of a spectrum object that begins with it is a loop square. -/
theorem curry_corners_mem_loopDiagrams (h₀ : ∃ z, IsZeroVertex X z)
    (F : (stabilization X : SSet.{u}) _⦋0⦌) :
    (curry (stabilizationFamily (gridCorners_comp_mem_stabilization h₀))).app _ F ∈
      (loopDiagrams (stabilization X : SSet.{u})).obj (op ⦋0⦌) := by
  have : Quasicategory (stabilization X : SSet.{u}) := fullSubcomplex_isQuasicategory _
  let φ := stabilizationFamily (gridCorners_comp_mem_stabilization (X := X) h₀)
  have hcurry : homOfVertex ((curry φ).app _ F) = lift (𝟙 _) (const F) ≫ φ := by
    rw [← InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex,
      homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  have hcell := stabilizationFamily_value (gridCorners_comp_mem_stabilization (X := X) h₀) F
  have hz : ∀ {i j : Fin 2}, i ≠ j → IsZeroVertex (stabilization X : SSet.{u})
      ((lift (𝟙 _) (const F) ≫ φ).app _ (unitSquareVertex i j)) := fun {i j} hij => by
    refine isZeroVertex_stabilization fun p => ?_
    rw [← evalAt_app_eq_homOfVertex_app]
    refine (congrArg (IsZeroVertex X) (congrArg (fun f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X =>
      f.app _ (unitSquareVertex i j)) (hcell p))).mpr ?_
    exact (congrArg (fun x => IsZeroVertex X ((homOfVertex F.1).app _ x)) (eq_gridVertex _)).mpr
      (isZeroVertex_value h₀ F (cornerPoint_ne (Or.inr hij)))
  rw [mem_loopDiagrams_iff, hcurry]
  refine ⟨⟨hz (by decide), ?_⟩, hz (by decide)⟩
  rw [isPullbackSquare_iff_isFinalCone]
  refine IsFinalCone.of_isFullInclusion (i := (stabilization X).ι)
    (SSet.isFullInclusion_fullSubcomplex _) (isFinalCone_of_evalAt fun p => ?_)
  have hpb : IsPullbackSquare
      ((unitSquareTriangle 0 1).map ((lift (𝟙 _) (const F) ≫ φ) ≫ (stabilization X).ι ≫ evalAt X p))
      ((unitSquareTriangle 1 0).map
        ((lift (𝟙 _) (const F) ≫ φ) ≫ (stabilization X).ι ≫ evalAt X p)) := by
    rw [hcell p, eq_gridVertex p]
    generalize ((p : ComposableArrows _ 0).obj 0).down = q
    obtain ⟨k, l⟩ := q
    by_cases hp : k = l
    · rw [← hp, lift_const_gridCorners_diag]
      exact ((mem_stabilization_iff _).1 F.2).2 k
    · refine isPullbackSquare_map_of_isHomTerminal _ fun i j => ?_
      exact (congrArg (fun x => IsHomTerminal X ((homOfVertex F.1).app _ x)) (eq_gridVertex _)).mpr
        (isZeroVertex_value h₀ F (cornerPoint_ne (p := (k, l)) (Or.inl hp))).2
  have h := (isPullbackSquare_iff_isFinalCone _).1 hpb
  simp only [Category.assoc] at h ⊢
  exact h

/-- **Loops of spectrum objects are invertible.** -/
theorem isEquivalence_loopFirstCorner_stabilization
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y) (h₀ : ∃ z, IsZeroVertex X z) :
    IsEquivalence ((loopDiagrams (stabilization X : SSet.{u})).ι ≫
      evalAt (stabilization X : SSet.{u}) (unitSquareVertex 0 0)) := by
  have : Quasicategory (stabilization X : SSet.{u}) := fullSubcomplex_isQuasicategory _
  have : Quasicategory (loopDiagrams (stabilization X : SSet.{u}) : SSet.{u}) :=
    fullSubcomplex_isQuasicategory _
  let φ := stabilizationFamily (gridCorners_comp_mem_stabilization (X := X) h₀)
  let Φ : (stabilization X : SSet.{u}) ⟶ (loopDiagrams (stabilization X : SSet.{u}) : SSet.{u}) :=
    Subcomplex.lift (curry φ) (by
      rw [loopDiagrams, sset_fullSubcomplex_eq]
      exact range_le_fullSubcomplex _ fun F => (SSet.vertex_mem_fullSubcomplex_iff_pred _ _).1
        (curry_corners_mem_loopDiagrams h₀ F))
  have hΦ : ∀ v, Φ ≫ (loopDiagrams (stabilization X : SSet.{u})).ι ≫ evalAt _ v =
      lift (const v) (𝟙 _) ≫ φ := fun v => by
    rw [Subcomplex.lift_ι_assoc, comp_evalAt, MonoidalClosed.uncurry_curry]
  have hfirst : Φ ≫ (loopDiagrams (stabilization X : SSet.{u})).ι ≫
      evalAt _ (unitSquareVertex 0 0) = 𝟙 _ := by
    rw [hΦ, ← cancel_mono (stabilization X).ι, lift_const_stabilizationFamily,
      lift_const_gridCorners_zero, MonoidalClosed.pre_id, Category.id_comp]
    exact Category.comp_id _
  have hlast := isEquivalence_of_trivialFibration _ (hasLiftingProperty_loopLastCorner
    (InfinityFoundations.exists_loopSquare (exists_isZeroVertex_stabilization h₀)
      (exists_isFinalCone_stabilization hX (h₀.imp fun _ h => h.2))))
  have := isIso_translateSpectrum (X := X) 1
  have hφ := (isEquivalence_of_isIso (translateSpectrum X 1)).of_areNaturallyEquivalent
    (areNaturallyEquivalent_lastCorner h₀)
  exact (IsEquivalence.of_comp_right hlast ((hΦ _).symm ▸ hφ)).of_comp_left
    (hfirst.symm ▸ isEquivalence_of_isIso (𝟙 _))

/-- **Spectrum objects form a stable ∞-category.** -/
theorem isStableCategory_stabilization
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y) (h₀ : ∃ z, IsZeroVertex X z) :
    IsStableCategory (stabilization X : SSet.{u}) :=
  have : Quasicategory (stabilization X : SSet.{u}) := fullSubcomplex_isQuasicategory _
  isStableCategory_of_loop (exists_isZeroVertex_stabilization h₀)
    (exists_fibreSquare_of_isFinalCone (exists_isFinalCone_stabilization hX (h₀.imp fun _ h => h.2))
      (exists_isZeroVertex_stabilization h₀))
    (isEquivalence_loopFirstCorner_stabilization hX h₀)

/-- **Spectra form a stable ∞-category.** -/
theorem isStableCategory_infinityCategoryOfSpectra :
    IsStableCategory infinityCategoryOfSpectra.{u} := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory infinityCategoryOfPointedSpaces.{u} := fullSubcomplex_isQuasicategory _
  exact isStableCategory_stabilization (exists_isFinalCone_pointedObject
    FoundationalLemmas.SigmaInfinity.exists_isFinalCone_spaces_cospan.{u} ⟨_, isHomTerminal_pt⟩)
    ⟨_, isZeroVertex_constPointedObject isHomTerminal_pt⟩

end ComplementaryLemmas
