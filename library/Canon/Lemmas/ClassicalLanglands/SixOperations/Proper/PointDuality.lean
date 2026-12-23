import Canon.Lemmas.CategoryTheory.Triangulated.UnitPairing
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProperComparison
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Duality on a proper smooth scheme

For a proper map `p` to the point, `f_! ≅ f_*` turns the two adjunctions into a natural perfect
pairing of the maps `p^* 1 ⟶ M` with the maps `M ⟶ p^! 1`: Poincaré duality in the form that
de Rham cohomology consumes.

## Main results

* `ClassicalLanglands.ProperComparison.Operations.exists_natBijective_of_isProper`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison.Operations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  [∀ X, Linear k (H X)]

/-- **Duality over the point.** For `p : X ⟶ point` proper whose extraordinary inverse image
carries scalar endomorphisms of the unit object to scalars, the maps `p^* 1 ⟶ M` are, naturally in
`M`, the functionals on the maps `M ⟶ p^! 1`, provided the unit object has only scalar
endomorphisms and no maps into its other shifts. -/
theorem exists_natBijective_of_isProper
    (hline : ∀ Y : SmoothVariety k, Nonempty
      (O.bang (pullbackSnd (toPoint lineVariety) (toPoint Y)) ≅
        O.push (pullbackSnd (toPoint lineVariety) (toPoint Y))))
    (hend : ∀ f : O.unitObject ⟶ O.unitObject, ∃ c : k, f = c • 𝟙 O.unitObject)
    (hne : 𝟙 O.unitObject ≠ 0)
    (hzero : ∀ m : ℤ, m ≠ 0 → Subsingleton (O.unitObject ⟶ O.unitObject⟦m⟧))
    (X : SmoothVariety k) [IsProper (toSchemeHom (toPoint X))]
    (hpull : ∀ r : k, (O.pull (toPoint X)).map (r • 𝟙 O.unitObject) = r • 𝟙 _) :
    ∃ Φ : ∀ M, ((O.star (toPoint X)).obj O.unitObject ⟶ M) →
        Module.Dual k (M ⟶ (O.pull (toPoint X)).obj O.unitObject),
      (∀ M, Function.Bijective (Φ M)) ∧
        ∀ ⦃M M'⦄ (x : (O.star (toPoint X)).obj O.unitObject ⟶ M) (f : M ⟶ M')
          (y : M' ⟶ (O.pull (toPoint X)).obj O.unitObject), Φ M' (x ≫ f) y = Φ M x (f ≫ y) := by
  obtain ⟨c⟩ := O.nonempty_bangIsoPush_of_isProper hline (toPoint X)
  set p := toPoint X
  have := (O.bangAdj p).left_adjoint_additive
  let U := O.unitObject
  -- the coordinate of an endomorphism of the unit
  let s : k →ₗ[k] (U ⟶ U) := LinearMap.toSpanSingleton k _ (𝟙 U)
  have hs : Function.Bijective s :=
    ⟨fun a b h => smul_left_injective k hne h,
      fun f => ⟨(hend f).choose, (hend f).choose_spec.symm⟩⟩
  let e := LinearEquiv.ofBijective s hs
  let ρ : Module.Dual k (U ⟶ U) := e.symm.toLinearMap
  have hρ : ρ (𝟙 U) = 1 := e.symm_apply_eq.2 (one_smul k _).symm
  have hperf := fun V => bijective_homPairing_of_generated (k := k) ρ O.prop_point
    (bijective_homPairing_shift ρ hρ hend hzero) V
  -- the maps out of `M` as maps out of its direct image
  let β : ∀ M, (M ⟶ (O.pull p).obj U) ≃ₗ[k] ((O.push p).obj M ⟶ U) := fun M =>
    LinearEquiv.symm
    { toEquiv := ((c.app M).homCongr (Iso.refl U)).symm.trans ((O.bangAdj p).homEquiv M U)
      map_add' := fun z z' => by
        simp [Adjunction.homEquiv_unit]
      map_smul' := fun r z => by
        have h : c.hom.app M ≫ (r • z) = (c.hom.app M ≫ z) ≫ (r • 𝟙 U) := by simp
        simp only [Adjunction.homEquiv_unit, Equiv.trans_apply, Iso.homCongr_symm,
          Iso.homCongr_apply, Iso.symm_inv, Iso.app_hom, Iso.refl_symm,
          Iso.refl_hom, Category.comp_id, RingHom.id_apply, Equiv.toFun_as_coe]
        rw [h, Functor.map_comp, hpull, ← Category.assoc, Linear.comp_smul, Category.comp_id] }
  refine ⟨fun M x => (homPairing ρ _ ((O.starAdj p).homEquiv U M x)).comp (β M).toLinearMap,
    fun M => ?_, fun M M' x f y => ?_⟩
  · exact ((β M).dualMap.bijective.comp (hperf _)).comp
      ((O.starAdj p).homEquiv U M).bijective
  · simp [β, Adjunction.homEquiv_counit, Adjunction.homEquiv_naturality_right,
      c.inv.naturality_assoc]

end ClassicalLanglands.ProperComparison.Operations
