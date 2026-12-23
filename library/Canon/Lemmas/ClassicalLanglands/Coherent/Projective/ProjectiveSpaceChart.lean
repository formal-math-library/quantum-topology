/-
The standard chart data of projective space.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Chow.ProjectiveSpace
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ChartData

/-!
# The standard charts of projective space

On `D₊(X j)` the ratio of the coordinate `k` to the coordinate `j` is the fraction `X k / X j`;
these are projective chart data on `projectiveSpaceRing n A` over `Spec A`.
-/

open CategoryTheory HomogeneousLocalization MvPolynomial TopologicalSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

variable (n : ℕ) (A : Type u) [CommRing A]

/-- The grading by degree of the coordinate ring of projective `n`-space. -/
noncomputable abbrev grading : ℕ → Submodule A (MvPolynomial (Fin (n + 1)) A) :=
  homogeneousSubmodule (Fin (n + 1)) A

/-- A coordinate has degree one. -/
theorem coordinate_mem (j : Fin (n + 1)) : (X j : MvPolynomial (Fin (n + 1)) A) ∈ grading n A 1 :=
  isHomogeneous_X A j

/-- The fraction `X k / X j` in the degree-zero part of the localization at `X j`. -/
noncomputable def coordinateFraction (j k : Fin (n + 1)) : Away (grading n A) (X j) :=
  Away.isLocalizationElem (coordinate_mem n A j) (coordinate_mem n A k)

/-- The value of `X k / X j` in the localization. -/
theorem val_coordinateFraction (j k : Fin (n + 1)) :
    (coordinateFraction n A j k).val =
      Localization.mk (X k) ⟨X j, Submonoid.mem_powers _⟩ := by
  simp [coordinateFraction, Away.isLocalizationElem, Away.val_mk]

/-- The fractions generate the degree-zero part of the localization at a coordinate over the base
ring. -/
theorem closure_coordinateFraction (j : Fin (n + 1)) :
    Subring.closure (Set.range ((fromZeroRingHom (grading n A) (.powers (X j))).comp
        (algebraMap A (grading n A 0))) ∪
      Set.range (coordinateFraction n A j)) = ⊤ := by
  let c : A →+* Away (grading n A) (X j) :=
    (fromZeroRingHom (grading n A) _).comp (algebraMap A (grading n A 0))
  let ψ : MvPolynomial (Fin (n + 1)) A →+* Away (grading n A) (X j) :=
    eval₂Hom c (coordinateFraction n A j)
  let ω : MvPolynomial (Fin (n + 1)) A →+* Localization.Away (X j : MvPolynomial (Fin (n + 1)) A) :=
    (algebraMap (Away (grading n A) (X j)) _).comp ψ
  let v : Localization.Away (X j : MvPolynomial (Fin (n + 1)) A) :=
    Localization.mk 1 ⟨X j, Submonoid.mem_powers _⟩
  have hmono (e : Fin (n + 1) →₀ ℕ) (r : A) :
      ω (monomial e r) = algebraMap _ _ (monomial e r) * v ^ e.degree := by
    induction e using Finsupp.induction with
    | zero =>
      rw [monomial_zero', map_zero, pow_zero, mul_one, RingHom.comp_apply,
        show ψ (C r) = c r from eval₂Hom_C _ _ r, HomogeneousLocalization.algebraMap_apply,
        ← Localization.mk_one_eq_algebraMap]
      rfl
    | single_add i m f _ _ ih =>
      rw [monomial_single_add, map_mul, map_pow, ih, map_mul, map_pow]
      have hX : ω (X i) = algebraMap (MvPolynomial (Fin (n + 1)) A) _ (X i) * v := by
        rw [RingHom.comp_apply, show ψ (X i) = coordinateFraction n A j i from eval₂Hom_X' _ _ i,
          HomogeneousLocalization.algebraMap_apply, val_coordinateFraction]
        simp [v, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
      rw [hX, map_add, Finsupp.degree_single, mul_pow, pow_add]
      ring
  have hhom (m : ℕ) (p : MvPolynomial (Fin (n + 1)) A) (hp : p.IsHomogeneous m) :
      ω p = algebraMap _ _ p * v ^ m := by
    rw [p.as_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hmono, show e.degree = m from by
      rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp he)]
  have hmem (p : MvPolynomial (Fin (n + 1)) A) :
      ψ p ∈ Subring.closure (Set.range c ∪ Set.range (coordinateFraction n A j)) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show ψ (C a) = c a from eval₂Hom_C _ _ a]
      exact Subring.subset_closure (.inl ⟨a, rfl⟩)
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, show ψ (X i) = coordinateFraction n A j i from eval₂Hom_X' _ _ i]
      exact mul_mem hp (Subring.subset_closure (.inr ⟨i, rfl⟩))
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨m, p, hp, rfl⟩ := Away.mk_surjective _ (coordinate_mem n A j) z
  convert hmem p using 1
  refine HomogeneousLocalization.val_injective _ ?_
  rw [Away.val_mk, ← HomogeneousLocalization.algebraMap_apply]
  refine Eq.trans ?_ (hhom m p (by simpa using hp)).symm
  simp [v, ← Localization.mk_one_eq_algebraMap, Localization.mk_pow, Localization.mk_mul]

/-- The function `X k / X j` on the chart `D₊(X j)`. -/
noncomputable def coordinateRatio (j k : Fin (n + 1)) :
    Γ(projectiveSpaceRing n A, Proj.basicOpen (grading n A) (X j)) :=
  Proj.awayToSection (grading n A) (X j) (coordinateFraction n A j k)

/-- The base ring maps to a chart through the degree-zero part of the localization. -/
theorem baseHom_projectiveSpaceToBase (j : Fin (n + 1)) (a : A) :
    baseHom (projectiveSpaceToBase n A) (Proj.basicOpen (grading n A) (X j)) a =
      Proj.awayToSection (grading n A) (X j)
        (fromZeroRingHom (grading n A) _ (algebraMap A (grading n A 0) a)) := by
  let U : (projectiveSpaceRing n A).Opens := Proj.basicOpen (grading n A) (X j)
  let φ : CommRingCat.of A ⟶ Γ(projectiveSpaceRing n A, U) :=
    CommRingCat.ofHom (algebraMap A (grading n A 0)) ≫
      CommRingCat.ofHom (fromZeroRingHom (grading n A) (.powers (X j))) ≫
        Proj.awayToSection (grading n A) (X j)
  have h : U.ι ≫ projectiveSpaceToBase n A = U.toSpecΓ ≫ Spec.map φ := by
    simp -implicitDefEqProofs only [φ, Spec.map_comp, ← Category.assoc, projectiveSpaceToBase]
    congr 1
    rw [Category.assoc, ← Category.assoc U.toSpecΓ]
    exact (Iso.inv_comp_eq _).mp ((Category.assoc _ _ _).symm.trans
      (Proj.awayι_toSpecZero (grading n A) (X j) (coordinate_mem n A j) one_pos))
  have h' := congrArg
    (fun f => (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop ≫ U.topIso.hom) h
  simp -implicitDefEqProofs only [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop,
    Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc, Scheme.Opens.ι_appTop] at h'
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h') a

/-- Two charts meet where the ratio of their coordinates is invertible. -/
theorem basicOpen_coordinateRatio (j k : Fin (n + 1)) :
    (projectiveSpaceRing n A).basicOpen (coordinateRatio n A j k) =
      Proj.basicOpen (grading n A) (X j) ⊓ Proj.basicOpen (grading n A) (X k) := by
  let U : (projectiveSpaceRing n A).Opens := Proj.basicOpen (grading n A) (X j)
  have h := Proj.awayι_preimage_basicOpen (grading n A) (coordinate_mem n A j) one_pos
    (coordinate_mem n A k) one_pos
  replace h := congrArg
    (fun W => Proj.basicOpenToSpec (grading n A) (X j) ⁻¹ᵁ W) h
  simp only [← Scheme.Hom.comp_preimage] at h
  have hι : Proj.basicOpenToSpec (grading n A) (X j) ≫
      Proj.awayι (grading n A) (X j) (coordinate_mem n A j) one_pos = U.ι := by
    rw [← Proj.basicOpenIsoSpec_hom (grading n A) (X j) (coordinate_mem n A j) one_pos, Proj.awayι,
      Iso.hom_inv_id_assoc]
  rw [hι] at h
  have h' := congrArg (fun W => U.ι ''ᵁ W) h
  simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at h'
  refine Eq.trans ?_ h'.symm
  let z : CommRingCat.of (Away (grading n A) (X j)) :=
    coordinateFraction n A j k
  show _ = U.ι ''ᵁ Proj.basicOpenToSpec _ (X j) ⁻¹ᵁ PrimeSpectrum.basicOpen z
  have hz : (Spec _).basicOpen ((Scheme.ΓSpecIso _).inv z) = PrimeSpectrum.basicOpen z :=
    basicOpen_eq_of_affine z
  erw [← hz, Scheme.preimage_basicOpen, Proj.basicOpenToSpec_app_top,
    Scheme.Opens.ι_image_basicOpen_topIso_inv]
  exact congrArg _ (congrArg _ (Iso.inv_hom_id_apply (Scheme.ΓSpecIso _) z).symm)

/-- Ratios of coordinates multiply on overlaps. -/
theorem coordinateRatio_mul (j k l : Fin (n + 1)) :
    (projectiveSpaceRing n A).presheaf.map
          (homOfLE (inf_le_left : Proj.basicOpen (grading n A) (X j) ⊓
            Proj.basicOpen (grading n A) (X k) ≤ _)).op
          (coordinateRatio n A j k) *
        (projectiveSpaceRing n A).presheaf.map
          (homOfLE (inf_le_right : Proj.basicOpen (grading n A) (X j) ⊓
            Proj.basicOpen (grading n A) (X k) ≤ _)).op
          (coordinateRatio n A k l) =
      (projectiveSpaceRing n A).presheaf.map
          (homOfLE (inf_le_left : Proj.basicOpen (grading n A) (X j) ⊓
            Proj.basicOpen (grading n A) (X k) ≤ _)).op
          (coordinateRatio n A j l) := by
  refine Subtype.ext <| funext fun p => HomogeneousLocalization.val_injective _ ?_
  refine (HomogeneousLocalization.val_mul _ _).trans ?_
  have hval (i m : Fin (n + 1)) (x) :
      ((ProjectiveSpectrum.Proj.awayToSection (grading n A) (X i)
        (coordinateFraction n A i m)).1 x).val =
        Localization.mk (X m) ⟨X i, x.2⟩ := by
    refine (ProjectiveSpectrum.Proj.awayToSection_apply (grading n A) (X i) _ x).trans ?_
    rw [val_coordinateFraction, Localization.mk_eq_mk', IsLocalization.map_mk',
      Localization.mk_eq_mk']
    rfl
  refine Eq.trans (congrArg₂ (· * ·) (hval j k ⟨p.1, p.2.1⟩) (hval k l ⟨p.1, p.2.2⟩)) ?_
  refine Eq.trans ?_ (hval j l ⟨p.1, p.2.1⟩).symm
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

/-- The standard chart data of projective space. -/
noncomputable def projectiveSpaceChartData :
    ProjectiveChartData (projectiveSpaceToBase n A) where
  index := Fin (n + 1)
  chart j := Proj.basicOpen (grading n A) (X j)
  isAffineOpen_chart j :=
    Proj.isAffineOpen_basicOpen (grading n A) (X j) (coordinate_mem n A j) one_pos
  iSup_chart := by
    refine Proj.iSup_basicOpen_eq_top' (grading n A) _ (fun j => ⟨1, coordinate_mem n A j⟩) ?_
    refine eq_top_iff.mpr fun p _ => ?_
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact Subalgebra.algebraMap_mem _ (⟨C a, isHomogeneous_C _ a⟩ : grading n A 0)
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
    | mul_X p i hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)
  ratio := coordinateRatio n A
  ratio_self j := by
    have : coordinateFraction n A j j = 1 := HomogeneousLocalization.val_injective _ (by
      rw [val_coordinateFraction, HomogeneousLocalization.val_one]
      exact Localization.mk_self ⟨X j, Submonoid.mem_powers _⟩)
    rw [coordinateRatio, this, map_one]
  basicOpen_ratio := basicOpen_coordinateRatio n A
  ratio_mul := coordinateRatio_mul n A
  closure_eq_top j := by
    refine Subring.closure_eq_top_of_surjective
      (Proj.awayToSection (grading n A) (X j)).hom
      ((Proj.basicOpenIsoAway (grading n A) (X j)
        (coordinate_mem n A j) one_pos).commRingCatIsoToRingEquiv.surjective)
      (closure_coordinateFraction n A j) ?_
    rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
    refine Set.union_subset_union ?_ subset_rfl
    rintro _ ⟨a, rfl⟩
    exact ⟨a, baseHom_projectiveSpaceToBase n A j a⟩

end AlgebraicGeometry
