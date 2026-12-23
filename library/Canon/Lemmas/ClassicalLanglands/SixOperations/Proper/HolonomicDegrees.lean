import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicLine
import Canon.Lemmas.CategoryTheory.Triangulated.UnitPairing
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced

/-!
# The degrees of holonomic complexes

Truncations keep the cohomology in a class of modules that is closed under kernels, cokernels and
extensions, so the holonomic complexes have the t-structure of the derived category.  On the point
the functions lie in its heart, and a complex without maps from them has no maps to them.

## Main results

* `DerivedCategory.hasInducedTStructure_homologyIn`: truncations keep the cohomology in a class.
* `ClassicalLanglands.ProperComparison.eq_zero_of_forall_holUnit`: maps to the functions of the
  point.
-/

universe v w u

open CategoryTheory Limits Pretriangulated DerivedCategory AlgebraicGeometry DerivedGeometry

noncomputable section

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- **Truncations keep the cohomology in a class.** -/
theorem hasInducedTStructure_homologyIn (S : ObjectProperty C) [S.IsClosedUnderIsomorphisms]
    [S.ContainsZero] [S.IsClosedUnderKernels] [S.IsClosedUnderCokernels]
    [S.IsClosedUnderExtensions] : (homologyIn S).HasInducedTStructure TStructure.t := by
  refine ⟨fun A hA => ?_⟩
  obtain ⟨X, Y, hX, hY, f, g, δ, hT⟩ := TStructure.t.exists_triangle A 0 1 rfl
  have hX' : X.IsLE 0 := ⟨hX⟩
  have hY' : Y.IsGE 1 := ⟨hY⟩
  refine ⟨X, Y, hX', hY', f, g, δ, hT, ObjectProperty.le_isoClosure _ _ fun i => ?_,
    ObjectProperty.le_isoClosure _ _ fun i => ?_⟩
  · rcases lt_or_ge 0 i with hi | hi
    · exact S.prop_of_isZero (isZero_of_isLE X 0 i hi)
    have : Mono ((homologyFunctor C i).map f) :=
      (HomologySequence.mono_homologyMap_mor₁_iff _ hT (i - 1) i).2
        ((isZero_of_isGE Y 1 (i - 1) (by omega)).eq_of_src _ _)
    have : Epi ((homologyFunctor C i).map f) :=
      (HomologySequence.epi_homologyMap_mor₁_iff _ hT i).2
        ((isZero_of_isGE Y 1 i (by omega)).eq_of_tgt _ _)
    have := isIso_of_mono_of_epi ((homologyFunctor C i).map f)
    exact S.prop_of_iso (asIso ((homologyFunctor C i).map f)).symm (hA i)
  · rcases lt_or_ge i 1 with hi | hi
    · exact S.prop_of_isZero (isZero_of_isGE Y 1 i hi)
    have : Mono ((homologyFunctor C i).map g) :=
      (HomologySequence.mono_homologyMap_mor₂_iff _ hT i).2
        ((isZero_of_isLE X 0 i (by omega)).eq_of_src _ _)
    have : Epi ((homologyFunctor C i).map g) :=
      (HomologySequence.epi_homologyMap_mor₂_iff _ hT i (i + 1)).2
        ((isZero_of_isLE X 0 (i + 1) (by omega)).eq_of_tgt _ _)
    have := isIso_of_mono_of_epi ((homologyFunctor C i).map g)
    exact S.prop_of_iso (asIso ((homologyFunctor C i).map g)) (hA i)

end DerivedCategory

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] [CharZero k]

instance (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    (holonomicComplexes X).HasInducedTStructure TStructure.t :=
  have := hasInducedTStructure_homologyIn (IsHolonomicDModule (X := X))
  inferInstanceAs ((TStructure.t.bounded ⊓
    homologyIn (IsHolonomicDModule (X := X))).HasInducedTStructure TStructure.t)

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The functions of the point have no cohomology in negative degrees. -/
theorem isGE_holUnit :
    ((holonomicComplexes (point (k := k)).obj).tStructure TStructure.t).IsGE holUnit.{w} 0 := by
  rw [ObjectProperty.tStructure_isGE_iff]
  exact inferInstanceAs (TStructure.t.IsGE ((singleFunctor _ 0).obj _) 0)

/-- The functions of the point have no cohomology in positive degrees. -/
theorem isLE_holUnit :
    ((holonomicComplexes (point (k := k)).obj).tStructure TStructure.t).IsLE holUnit.{w} 0 := by
  rw [ObjectProperty.tStructure_isLE_iff]
  exact inferInstanceAs (TStructure.t.IsLE ((singleFunctor _ 0).obj _) 0)

omit [CharZero k] in
/-- The endomorphisms of the functions of the point are the scalars. -/
theorem exists_eq_smul_id_single_of_eq {X : Over (Spec (CommRingCat.of k))} (hX : X = Point.point k)
    (f : (singleFunctor _ 0).obj (structureModule X) ⟶
      (singleFunctor _ 0).obj (structureModule X)) : ∃ c : k, f = c • 𝟙 _ := by
  subst hX
  exact Point.exists_eq_smul_id_single f

/-- An object of the point without maps from the unit has no maps to it. -/
theorem eq_zero_of_forall_holUnit {V : Hol.{w} (point (k := k))} (h : ∀ f : holUnit ⟶ V, f = 0)
    (g : V ⟶ holUnit) : g = 0 := by
  let U : Hol.{w} (point (k := k)) := holUnit
  have hend : ∀ f : U ⟶ U, ∃ c : k, f = c • 𝟙 U := fun f => by
    obtain ⟨c, hc⟩ := exists_eq_smul_id_single_of_eq (obj_point (k := k)) f.hom
    exact ⟨c, ObjectProperty.hom_ext _ hc⟩
  let s : k →ₗ[k] (U ⟶ U) := LinearMap.toSpanSingleton k _ (𝟙 U)
  have h0 : 𝟙 U ≠ 0 := fun h => not_isZero_holUnit ((IsZero.iff_id_eq_zero _).2 h)
  let ρ := LinearEquiv.ofBijective s
    ⟨fun a b h => smul_left_injective k h0 h,
      fun f => ⟨(hend f).choose, (hend f).choose_spec.symm⟩⟩
  have hperf := bijective_homPairing_of_generated (ρ.symm : Module.Dual k (U ⟶ U))
    (fun Q _ _ hQ N => prop_holUnit_generates Q hQ N)
    (bijective_homPairing_shift _ (ρ.symm_apply_eq.2 (one_smul k _).symm) hend fun m hm =>
      ⟨fun a b => (eq_zero_holUnit_shift hm a).trans (eq_zero_holUnit_shift hm b).symm⟩) V
  refine (Module.forall_dual_apply_eq_zero_iff k g).1 fun φ => ?_
  obtain ⟨x, rfl⟩ := hperf.2 φ
  rw [h x, map_zero, LinearMap.zero_apply]

end ClassicalLanglands.ProperComparison
