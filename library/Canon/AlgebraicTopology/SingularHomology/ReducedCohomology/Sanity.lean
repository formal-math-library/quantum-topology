import Canon.AlgebraicTopology.SingularHomology.Coefficients
import Canon.AlgebraicTopology.SingularHomology.ReducedCohomology
import Canon.Lemmas.SingularHomology.DualAugmented

/-!
# Tests for the reduced cohomology groups in all integer degrees

The groups `H̃ⁿ(X; M)` vanish for `n < -1`, and for a nonempty space also for `n = -1`.  For the
empty space `H̃⁻¹(∅; M) ≅ M` and the other groups vanish.  In the degrees `n ≥ 1` they are the
cohomology groups of the singular cochain complex.  The group `H̃⁰` of a one-point space is zero and the
group `H̃⁰(S⁰; ℤ)` of the two-point discrete space is not; with coefficients in the zero module
all groups vanish.
-/

namespace TopCat

universe u

open CategoryTheory Limits HomologicalComplex

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- The reduced cohomology groups vanish in the degrees `n < -1`, where the dual of the augmented
chain complex has no term. -/
theorem isZero_reducedCohomology_of_lt (X : TopCat.{u}) {n : ℤ} (hn : n < -1) :
    IsZero (reducedCohomology R M X n) :=
  (extend_exactAt _ _ n
    ((ComplexShape.notMem_range_embeddingUpIntGE_iff (-1) n).2 hn)).isZero_homology

/-- For a nonempty space `H̃⁻¹(X; M) = 0`: the map `Hom(R, M) → Hom(C₀(X), M)` is injective. -/
theorem isZero_reducedCohomology_neg_one (X : TopCat.{u}) [Nonempty X] :
    IsZero (reducedCohomology R M X (-1)) :=
  ((extend_exactAt_iff _ _ (j := 0) rfl).2 (exactAt_zero_dualAugmented R M X)).isZero_homology

/-- The group `H̃⁰` of a space with exactly one point is zero, whatever the coefficients. The
unreduced group `H⁰(pt; M) = M` is not. -/
theorem isZero_reducedCohomology_zero_of_unique (X : TopCat.{u}) [Unique X] :
    IsZero (reducedCohomology R M X 0) :=
  ((extend_exactAt_iff _ _ (j := 1) rfl).2
    (exactAt_one_dualAugmented_of_unique R M X)).isZero_homology

/-- The group `H̃⁰(S⁰; ℤ)` of the two-point discrete space is not zero. -/
theorem not_isZero_reducedCohomology_bool_zero :
    ¬ IsZero (reducedCohomology ℤ (ModuleCat.of ℤ ℤ) (TopCat.of Bool) 0) := fun h =>
  not_exactAt_one_dualAugmented_of_totallyDisconnectedSpace ℤ (TopCat.of Bool)
    ((extend_exactAt_iff _ _ (j := 1) rfl).1 ((exactAt_iff_isZero_homology _ _).2 h))

/-- In the degrees `n ≥ 1` the reduced cohomology groups are the cohomology groups
`Hⁿ(X; M)` of the singular cochain complex `Hom_R(C_*(X), M)`. -/
theorem nonempty_reducedCohomology_succ_iso (X : TopCat.{u}) (n : ℕ) :
    Nonempty (reducedCohomology R M X (n + 1) ≅
      (singularCochainComplex R M X).homology (n + 1)) := by
  let K := (((linearYoneda R (ModuleCat.{u} R)).obj M).mapHomologicalComplex _).obj
    (augmentedSingularChainComplex R X).op
  let D := singularCochainComplex R M X
  have e₁ : reducedCohomology R M X (n + 1) ≅ K.homology (n + 2) :=
    extendHomologyIso _ _ (j := n + 2) (by simp; ring)
  have e₂ : K.homology (n + 2) ≅ (K.sc' (n + 1) (n + 2) (n + 3)).homology :=
    K.homologyIsoSc' _ _ _ (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)
  have e₃ : D.homology (n + 1) ≅ (D.sc' n (n + 1) (n + 2)).homology :=
    D.homologyIsoSc' _ _ _ (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)
  have e₄ : K.sc' (n + 1) (n + 2) (n + 3) ≅ D.sc' n (n + 1) (n + 2) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact ⟨e₁ ≪≫ e₂ ≪≫ ShortComplex.homologyMapIso e₄ ≪≫ e₃.symm⟩

/-- With coefficients in the zero module all reduced cohomology groups vanish. -/
theorem isZero_reducedCohomology_of_isZero (hM : IsZero M) (X : TopCat.{u}) (n : ℤ) :
    IsZero (reducedCohomology R M X n) := by
  let K := (((linearYoneda R (ModuleCat.{u} R)).obj M).mapHomologicalComplex _).obj
    (augmentedSingularChainComplex R X).op
  have hK (k : ℕ) : IsZero (K.X k) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun f g => hM.eq_of_tgt f g⟩
  refine (ExactAt.of_isZero (K := K.extend (ComplexShape.embeddingUpIntGE (-1))) (i := n)
    ?_).isZero_homology
  by_cases h : ∃ k, (ComplexShape.embeddingUpIntGE (-1)).f k = n
  · obtain ⟨k, hk⟩ := h
    exact (hK k).of_iso (K.extendXIso _ hk)
  · exact K.isZero_extend_X _ n fun k hk => h ⟨k, hk⟩

/-- For the empty space, which the source excludes, the group `H̃⁻¹(∅; M)` is isomorphic to
`M`: it is the module `Hom(R, M)`, the next term `Hom(C₀(∅), M)` being zero. -/
theorem nonempty_reducedCohomology_neg_one_iso_of_isEmpty (X : TopCat.{u}) [IsEmpty X] :
    Nonempty (reducedCohomology R M X (-1) ≅ M) := by
  let K := (((linearYoneda R (ModuleCat.{u} R)).obj M).mapHomologicalComplex _).obj
    (augmentedSingularChainComplex R X).op
  have h1 : IsZero (K.X 1) := ((linearYoneda R (ModuleCat.{u} R)).obj M).map_isZero
    (isZero_chainComplex_X_of_isEmpty R X 0).op
  have e₁ : reducedCohomology R M X (-1) ≅ K.homology 0 := extendHomologyIso _ _ (j := 0) rfl
  have e₂ : K.homology 0 ≅ (K.sc' 0 0 1).homology :=
    K.homologyIsoSc' _ _ _ (ComplexShape.prev_eq_self' _ _ fun i h => Nat.succ_ne_zero i h)
      (ComplexShape.next_eq' _ rfl)
  have e₃ : (K.sc' 0 0 1).homology ≅ K.X 0 :=
    (ShortComplex.HomologyData.ofZeros (K.sc' 0 0 1)
      (K.shape _ _ fun h => Nat.succ_ne_zero 0 h) (h1.eq_of_tgt _ _)).left.homologyIso
  have e₄ : K.X 0 ≅ M :=
    (ModuleCat.homLinearEquiv (S := R) ≪≫ₗ LinearMap.ringLmapEquivSelf R R M).toModuleIso
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄⟩

/-- For the empty space the reduced cohomology groups vanish in every degree other than `-1`. -/
theorem isZero_reducedCohomology_of_isEmpty (X : TopCat.{u}) [IsEmpty X] {n : ℤ} (hn : n ≠ -1) :
    IsZero (reducedCohomology R M X n) := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact isZero_reducedCohomology_of_lt R M X h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -1 + ((k + 1 : ℕ) : ℤ) := ⟨n.toNat, by push_cast; omega⟩
    exact ((extend_exactAt_iff _ _ (j := k + 1) rfl).2 (ExactAt.of_isZero
      (((linearYoneda R (ModuleCat.{u} R)).obj M).map_isZero
        (isZero_chainComplex_X_of_isEmpty R X k).op))).isZero_homology

end TopCat
