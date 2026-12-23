import Canon.CategoryTheory.Triangulated.Recollement
import Canon.Lemmas.GeometricCanonicalBasis.ConstantEnd
import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLineIntegral
import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLinePoints
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex

/-!
# The recollement of complexes on a closed subscheme and its open complement

For a closed immersion `i : Z ⟶ X` into a locally Noetherian scheme and the inclusion `j : U ⟶ X` of
the open complement, the functors `i^*`, `i_*`, `i^!`, `j_!`, `j^*` and `R j_*` between the
complexes of sheaves of `ℚ̄_ℓ`-modules form a recollement of triangulated categories. If `X` is
connected and `Z` and `U` are nonempty, then the extension by zero and the direct image of the
constant sheaf on `U` differ. This is so for the projective line over a field, with its point at
infinity and the affine line.

## Main results

* `adicRecollement`: the recollement.
* `isEmpty_extendByZero_iso_pushforward`: `j_!` and `R j_*` of the constant sheaf differ.
* `projectiveLineRecollement`, `isEmpty_iso_projectiveLine`: the projective line.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ComparisonTheorems.GeometricCanonicalBasis

namespace ComplementaryLemmas

section General

variable {DF D DU : Type*} [Category* DF] [Category* D] [Category* DU] [Preadditive DF]
  [Preadditive D] [Preadditive DU] [HasZeroObject DF] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DF ℤ] [HasShift D ℤ] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DF n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated D] [Pretriangulated DU]

/-- Let `C` be an object of a recollement whose nonzero endomorphisms are isomorphisms. If its
restrictions to the open and to the closed part do not vanish, then the extension by zero and the
direct image of its restriction to the open part are not isomorphic. -/
theorem isEmpty_jLowerShriek_iso_jLowerStar (R : Triangulated.Recollement DF D DU) {C : D}
    (hC : ∀ f : C ⟶ C, f ≠ 0 → IsIso f) (hi : ¬ IsZero (R.iUpperStar.obj C))
    (hj : ¬ IsZero (R.jUpperStar.obj C)) :
    IsEmpty (R.jLowerShriek.obj (R.jUpperStar.obj C) ≅ R.jLowerStar.obj (R.jUpperStar.obj C)) := by
  refine ⟨fun e ↦ ?_⟩
  let φ : C ⟶ C := R.adjJ.unit.app C ≫ e.inv ≫ R.adjJShriek.counit.app C
  have h₁ : IsIso (R.jUpperStar.map φ) := by
    have := R.adjJ.fullyFaithfulROfIsIsoCounit.full
    have := R.adjJ.fullyFaithfulROfIsIsoCounit.faithful
    have := R.adjJShriek.fullyFaithfulLOfIsIsoUnit.full
    have := R.adjJShriek.fullyFaithfulLOfIsIsoUnit.faithful
    simp only [φ, Functor.map_comp]
    infer_instance
  have h₂ : R.iUpperStar.map φ = 0 := by
    have : IsZero (R.iUpperStar.obj (R.jLowerShriek.obj (R.jUpperStar.obj C))) :=
      (IsZero.iff_id_eq_zero _).2 ((R.adjI.homEquiv _ _).injective
        ((R.adjJShriek.homEquiv _ _).injective
          ((R.isZero_jUpperStar_iLowerStar _).eq_of_tgt _ _)))
    simp only [φ, Functor.map_comp, this.eq_of_src (R.iUpperStar.map (R.adjJShriek.counit.app C)) 0,
      comp_zero]
  have : IsIso φ := hC φ fun h ↦ by
    rw [h, Functor.map_zero, isIsoZero_iff_source_target_isZero] at h₁
    exact hj h₁.1
  have h₃ : IsIso (R.iUpperStar.map φ) := inferInstance
  rw [h₂, isIsoZero_iff_source_target_isZero] at h₃
  exact hi h₃.1

end General

attribute [local instance] HasDerivedCategory.standard

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Z U : Scheme.{u}} [IsLocallyNoetherian X] {i : Z ⟶ X}
  {j : U ⟶ X} [IsClosedImmersion i] [IsOpenImmersion j]

/-- The recollement of the complexes on a locally Noetherian scheme by those on a closed subscheme
and those on its open complement. -/
noncomputable def adicRecollement (h : IsCompl (Set.range i) (Set.range j)) :
    Triangulated.Recollement (AdicComplex ℓ Z) (AdicComplex ℓ X) (AdicComplex ℓ U) where
  iUpperStar := AdicComplex.pullback ℓ i
  iLowerStar := AdicComplex.pushforward ℓ i
  iUpperShriek := AdicComplex.upperShriek ℓ i
  jLowerShriek := AdicComplex.extendByZero ℓ j
  jUpperStar := AdicComplex.pullback ℓ j
  jLowerStar := AdicComplex.pushforward ℓ j
  adjI := AdicComplex.pullbackPushforwardAdjunction ℓ i
  adjIShriek := AdicComplex.upperShriekAdjunction ℓ i
  adjJShriek := AdicComplex.extendByZeroAdjunction ℓ j
  adjJ := AdicComplex.pullbackPushforwardAdjunction ℓ j
  isZero_jUpperStar_iLowerStar := (isRecollement h).isZero_obj
  exists_triangleJ := AdicComplex.exists_triangle_extendByZero h
  exists_triangleI K := AdicComplex.exists_triangle_upperShriek h K

/-- Let `X` be a connected scheme with a nonempty closed subscheme and nonempty open complement `U`.
Then no shift of the constant sheaf on `U` has the same extension by zero and direct image. -/
theorem isEmpty_extendByZero_iso_pushforward [PreconnectedSpace X] [Nonempty Z] [Nonempty U]
    (h : IsCompl (Set.range i) (Set.range j)) (n : ℤ) :
    IsEmpty ((AdicComplex.extendByZero ℓ j).obj ((AdicComplex.constant ℓ U)⟦n⟧) ≅
      (AdicComplex.pushforward ℓ j).obj ((AdicComplex.constant ℓ U)⟦n⟧)) := by
  have ne (Y : Scheme.{u}) [Nonempty Y] : ¬ IsZero (AdicComplex.constant ℓ Y) := fun hY ↦
    not_isZero_unit ((Functor.map_isZero (DerivedCategory.Plus.homologyFunctor _ 0) hY).of_iso
      (homologySingleIso _ 0).symm)
  have key := isEmpty_jLowerShriek_iso_jLowerStar (adicRecollement ℓ h)
    (C := AdicComplex.constant ℓ X) (fun f hf ↦ ?_)
    (fun hZ ↦ ne Z (hZ.of_iso (AdicComplex.pullbackConstantIso ℓ i).symm))
    (fun hU ↦ ne U (hU.of_iso (AdicComplex.pullbackConstantIso ℓ j).symm))
  · refine ⟨fun e ↦ key.false ?_⟩
    let e' : (AdicComplex.extendByZero ℓ j).obj (AdicComplex.constant ℓ U) ≅
        (AdicComplex.pushforward ℓ j).obj (AdicComplex.constant ℓ U) :=
      (shiftFunctor _ n).preimageIso (((AdicComplex.extendByZero ℓ j).commShiftIso n).symm.app _ ≪≫
        e ≪≫ ((AdicComplex.pushforward ℓ j).commShiftIso n).app _)
    exact (AdicComplex.extendByZero ℓ j).mapIso (AdicComplex.pullbackConstantIso ℓ j) ≪≫ e' ≪≫
      (AdicComplex.pushforward ℓ j).mapIso (AdicComplex.pullbackConstantIso ℓ j).symm
  · have : (DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ X) 0).Full :=
      .of_comp_faithful_iso (DerivedCategory.Plus.singleFunctorιIso _ 0)
    obtain ⟨g, rfl⟩ := (DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ X) 0).map_surjective f
    have := isIso_of_ne_zero (f := g) fun hg ↦
      hf ((congrArg _ hg).trans (Functor.map_zero _ _ _))
    exact Functor.map_isIso (DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ X) 0) g

section Line

variable {k : Type u} [Field k] {P : Scheme.{u}} {f : P ⟶ Spec (.of k)} (L : ProjectiveLine f)

include L in
/-- The projective line over a field is locally Noetherian. -/
theorem isLocallyNoetherian_projectiveLine : IsLocallyNoetherian P := by
  have := L.isProper
  exact LocallyOfFiniteType.isLocallyNoetherian f

/-- The flag variety of `SL₂`, a projective line over a field, with its two Bruhat cells, the point
at infinity and the affine line: the recollement of the complexes on it. -/
noncomputable def projectiveLineRecollement :
    Triangulated.Recollement (AdicComplex ℓ (Spec (.of k))) (AdicComplex ℓ P)
      (AdicComplex ℓ 𝔸(PUnit.{u + 1}; Spec (.of k))) :=
  have := isLocallyNoetherian_projectiveLine L
  have := L.isClosedImmersion_infty
  adicRecollement ℓ L.isCompl_range

/-- On the projective line the extension by zero and the direct image of a shift of the constant
sheaf on the big cell are not isomorphic. -/
theorem isEmpty_iso_projectiveLine (n : ℤ) :
    IsEmpty ((projectiveLineRecollement ℓ L).jLowerShriek.obj ((AdicComplex.constant ℓ _)⟦n⟧) ≅
      (projectiveLineRecollement ℓ L).jLowerStar.obj ((AdicComplex.constant ℓ _)⟦n⟧)) := by
  have := isLocallyNoetherian_projectiveLine L
  have := L.isClosedImmersion_infty
  have := L.isIntegral
  exact isEmpty_extendByZero_iso_pushforward ℓ L.isCompl_range n

end Line

end ComplementaryLemmas
