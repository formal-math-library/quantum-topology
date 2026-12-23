import Canon.Lemmas.ComplementaryLemmas.RelativeExt.RightDerived
import Canon.Lemmas.EtaleDuality.Engine.HomologySum
import Canon.Lemmas.GeometricCanonicalBasis.Duality.Boundary
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedSingle

/-!
# Direct images with cohomology in degrees zero and one

Let `L ⊣ F` be an adjunction of abelian categories with `L` exact, such as inverse and direct image,
and let `E` be a natural extension of the identity functor by itself. We give a criterion for the
derived functor of `F` at `L N` to be the direct sum of `N` and `N⟦-1⟧`, where the second summand is
given by `E`.
-/

open CategoryTheory Limits DerivedCategory Pretriangulated ComparisonTheorems.GeometricCanonicalBasis
open ComplementaryLemmas.CohomologicalFunctor

namespace EtaleDuality

/-- The decomposition of `R (L N)` does not change if `N` is replaced by an isomorphic object. -/
instance {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
    [HasBinaryBiproducts C] (κ : 𝟭 D ⟶ shiftFunctor D (1 : ℤ)) {L : C ⥤ D} {R : D ⥤ C}
    [R.CommShift ℤ] (adj : L ⊣ R) : (unitSumLocus κ adj).IsClosedUnderIsomorphisms where
  of_iso {N N'} e h := by
    have h₁ := isDirectSum_comp (e.inv⟦(1 : ℤ)⟧' ) e.inv
      ((isDirectSum_iff_comp _ _ ((R.map (L.map e.hom))⟦(1 : ℤ)⟧' )).2 h)
    have h₂ : e.inv⟦(1 : ℤ)⟧' ≫ (adj.unit.app N)⟦(1 : ℤ)⟧' ≫ (R.map (L.map e.hom))⟦(1 : ℤ)⟧' =
        (adj.unit.app N')⟦(1 : ℤ)⟧' := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      refine congrArg (shiftFunctor C (1 : ℤ)).map ((Iso.inv_comp_eq e).2 ?_)
      exact (adj.unit.naturality e.hom).symm
    have h₃ : e.inv ≫ (unitShift κ adj).app N ≫ (R.map (L.map e.hom))⟦(1 : ℤ)⟧' =
        (unitShift κ adj).app N' :=
      (Iso.inv_comp_eq e).2 ((unitShift κ adj).naturality e.hom).symm
    rwa [h₂, h₃] at h₁

attribute [local instance] commShiftRightDerivedFunctorPlus isTriangulated_rightDerivedFunctorPlus

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D] [EnoughInjectives D] {L : C ⥤ D} {F : D ⥤ C} [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] [F.Additive] [PreservesFiniteLimits F]
  (adj : L ⊣ F) (E : SelfExtension D) {N : C} {M : D}

include adj in
/-- Let `M` be isomorphic to `L N`, and `N` to `F M`. Suppose that the second derived functor of `F`
and the later ones vanish at `M`, and that every monomorphism from `F M` to the first derived
functor is an isomorphism. Then `E` describes the derived functor of `F` at `L N` as the direct sum
of `N` and `N⟦-1⟧`, if the extension of `M` does not give new sections of `F M`. -/
theorem unitSumLocus_single (u : N ⟶ F.obj M) [IsIso u] (hu : IsIso ((adj.homEquiv N M).symm u))
    (h₁ : F.map (E.π.app M) = 0) (h₂ : ∀ n : ℤ, 2 ≤ n → IsZero ((derivedFunctor F n).obj M))
    (h₃ : ∀ φ : F.obj M ⟶ (derivedFunctor F 1).obj M, Mono φ → IsIso φ) :
    unitSumLocus E.actionPlus adj.derivedPlus ((Plus.singleFunctor C 0).obj N) := by
  let R := F.rightDerivedFunctorPlus
  let K := (Plus.singleFunctor D 0).obj M
  let φ : L.mapDerivedPlus.obj ((Plus.singleFunctor C 0).obj N) ⟶ K :=
    (mapDerivedPlusSingleIso L 0).hom.app N ≫
      (Plus.singleFunctor D 0).map ((adj.homEquiv N M).symm u)
  have hφ : IsIso φ := inferInstance
  let η : (Plus.singleFunctor C 0).obj N ⟶ R.obj K :=
    (Plus.singleFunctor C 0).map u ≫ F.toRightDerivedPlusSingle.app M
  let δ : R.obj K ⟶ (R.obj K)⟦(1 : ℤ)⟧ :=
    ShiftedHom.map (E.actionPlus.app K : ShiftedHom K K (1 : ℤ)) R
  have hη : adj.derivedPlus.unit.app _ ≫ R.map φ = η := by
    refine (adj.derivedPlus.homEquiv_unit _ _ _).symm.trans ((Equiv.eq_symm_apply _).1 ?_)
    refine Eq.trans ?_ (derivedPlus_homEquiv_symm_toRightDerivedPlusSingle adj u).symm
    exact (congrArg (· ≫ _) (mapDerivedPlusSingleIso_hom_app L N)).trans (Category.assoc _ _ _)
  have hR : (R.obj K).IsGE 0 := inferInstance
  refine (isDirectSum_shiftedHom_iff E.actionPlus (𝟙 R) φ (η' := η) ?_).2
    (isDirectSum_of_isIso_homology η δ (fun n h₀ h₁ ↦ ?_) ?_ ?_)
  · rw [NatTrans.id_app, Category.id_comp]
    exact hη
  · obtain h | h := h₀.lt_or_gt
    · exact Plus.isZero_homology_of_isGE _ 0 n h
    · exact h₂ n (by omega)
  · have := F.isIso_homology_map_toRightDerivedPlusSingle M
    rw [Functor.map_comp]
    infer_instance
  · have hT := R.map_distinguished _ (E.single_distinguished M)
    let H := Plus.homologyFunctor C 0
    have h₄ : (derivedFunctor F 0).map (E.π.app M) = 0 := by
      have h := (derivedFunctorZeroIso F).hom.naturality (E.π.app M)
      rw [h₁, comp_zero] at h
      exact (cancel_mono ((derivedFunctorZeroIso F).hom.app _)).1 (h.trans zero_comp.symm)
    have h₅ : Mono (H.map δ) := (H.map_distinguished_exact _ (rot_of_distTriang _ hT)).mono_g h₄
    let α : (derivedFunctor F 0).obj M ≅ F.obj M := (derivedFunctorZeroIso F).app M
    let β : H.obj ((R.obj K)⟦(1 : ℤ)⟧) ≅ (derivedFunctor F 1).obj M :=
      (H.shiftIso (1 : ℤ) 0 1 rfl).app (R.obj K)
    have h₆ : IsIso (α.inv ≫ H.map δ ≫ β.hom) := h₃ _ inferInstance
    exact (isIso_comp_right_iff _ β.hom).1 ((isIso_comp_left_iff α.inv _).1 h₆)

end EtaleDuality
