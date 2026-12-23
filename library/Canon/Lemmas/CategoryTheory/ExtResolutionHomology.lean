import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Ext groups as subquotients of the maps into an injective resolution

For an injective resolution `R` of `Y` in a `k`-linear abelian category, `extMk` identifies the
homology of the complex `Hom(X, R)` with `Ext^n(X, Y)`, linearly over `k`.

## Main results

* `CategoryTheory.InjectiveResolution.homologyExtEquiv`: the identification.
* `CategoryTheory.InjectiveResolution.finite_ext_of_finite_homology`.
* `CategoryTheory.InjectiveResolution.subsingleton_ext_of_isZero_homology`.
-/

universe w v u

open CategoryTheory Category Limits Opposite Abelian

noncomputable section

namespace CategoryTheory.InjectiveResolution

variable (k : Type v) [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {X Y : C} (R : InjectiveResolution Y) (n : ℕ)

variable (X) in
/-- The complex of maps from `X` into the resolution. -/
abbrev homComplex : CochainComplex (ModuleCat.{v} k) ℕ :=
  (((linearCoyoneda k C).obj (op X)).mapHomologicalComplex _).obj R.cocomplex

/-- The cocycles of degree `n` give extension classes, linearly. -/
def extMkLinearMap :
    LinearMap.ker (Linear.rightComp k X (R.cocomplex.d n (n + 1))) →ₗ[k] Ext X Y n where
  toFun f := R.extMk f.1 (n + 1) rfl f.2
  map_add' f g := (R.add_extMk f.1 g.1 (n + 1) rfl f.2 g.2).symm
  map_smul' c f := by
    have h := R.mk₀_comp_extMk f.1 (n + 1) rfl f.2 (c • 𝟙 X)
    simp only [Linear.smul_comp, id_comp, Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp] at h
    exact h.symm

theorem surjective_extMkLinearMap : Function.Surjective (R.extMkLinearMap k (X := X) n) :=
  fun α => by
    obtain ⟨f, hf, h⟩ := R.extMk_surjective α (n + 1) rfl
    exact ⟨⟨f, hf⟩, h⟩

/-- In degree zero a cocycle is determined by its class. -/
theorem eq_zero_of_extMk_zero (f : X ⟶ R.cocomplex.X 0) (hf : f ≫ R.cocomplex.d 0 (0 + 1) = 0)
    (h : R.extMk f (0 + 1) rfl hf = 0) : f = 0 := by
  rw [← R.extEquivCohomologyClass.apply_eq_iff_eq, extEquivCohomologyClass_extMk,
    extEquivCohomologyClass_zero, CochainComplex.HomComplex.CohomologyClass.mk_eq_zero_iff,
    CochainComplex.HomComplex.Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (-1) (by lia)] at h
  obtain ⟨g, hg⟩ := h
  rw [(R.cochainComplex.isZero_of_isStrictlyGE 0 (-1) (by lia)).eq_of_tgt g 0, zero_comp] at hg
  exact (cancel_mono (R.cochainComplexXIso 0 0 rfl).inv).1 (hg.symm.trans zero_comp.symm)

/-- The cocycles with class zero are the coboundaries. -/
theorem exists_homologyExtEquiv :
    ∃ φ : (R.homComplex k X).homology n →ₗ[k] Ext X Y n, Function.Bijective φ := by
  obtain ⟨i, hi⟩ : ∃ i, (ComplexShape.up ℕ).prev n = i := ⟨_, rfl⟩
  let S := (R.homComplex k X).sc' i n (n + 1)
  let g : LinearMap.ker S.g.hom →ₗ[k] Ext X Y n := R.extMkLinearMap k n
  have hle : LinearMap.range S.moduleCatToCycles = LinearMap.ker g := by
    refine le_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨(p : X ⟶ R.cocomplex.X i), rfl⟩
      change R.extMk (p ≫ R.cocomplex.d i n) (n + 1) rfl
        (by rw [assoc, R.cocomplex.d_comp_d, comp_zero]) = 0
      obtain rfl | ⟨m, rfl⟩ : n = 0 ∨ ∃ m, n = m + 1 := by cases n <;> simp
      · obtain rfl : i = 0 := by rw [← hi, CochainComplex.prev_nat_zero]
        simp
      · obtain rfl : i = m := by rw [← hi, CochainComplex.prev_nat_succ]
        exact (R.extMk_eq_zero_iff _ _ _ _ i rfl).2 ⟨p, rfl⟩
    · obtain rfl | ⟨m, rfl⟩ : n = 0 ∨ ∃ m, n = m + 1 := by cases n <;> simp
      · rw [show z = 0 from Subtype.ext (R.eq_zero_of_extMk_zero z.1 z.2 hz)]
        exact zero_mem _
      · obtain rfl : i = m := by rw [← hi, CochainComplex.prev_nat_succ]
        obtain ⟨p, hp⟩ := (R.extMk_eq_zero_iff z.1 (i + 1 + 1) rfl z.2 i rfl).1 hz
        exact ⟨p, Subtype.ext hp⟩
  let e := ((R.homComplex k X).homologyIsoSc' i n (n + 1) hi (by simp) ≪≫
    S.moduleCatHomologyIso).toLinearEquiv
  let φ := (LinearMap.range S.moduleCatToCycles).liftQ g hle.le
  have hφ : Function.Injective φ := LinearMap.ker_eq_bot.1 <| by
    rw [Submodule.ker_liftQ, ← hle, Submodule.mkQ_map_self]
  refine ⟨φ ∘ₗ e.toLinearMap, Function.Injective.comp (g := φ) hφ e.injective, fun α => ?_⟩
  obtain ⟨f, hf⟩ := R.surjective_extMkLinearMap k n α
  exact ⟨e.symm (Submodule.Quotient.mk f), (congrArg _ (e.apply_symm_apply _)).trans hf⟩

/-- The homology of the complex of maps into an injective resolution is `Ext`. -/
def homologyExtEquiv : (R.homComplex k X).homology n ≃ₗ[k] Ext X Y n :=
  LinearEquiv.ofBijective _ (R.exists_homologyExtEquiv k n).choose_spec

/-- The extensions are finite over `k` when the homology of the complex of maps is. -/
theorem finite_ext_of_finite_homology [Module.Finite k ((R.homComplex k X).homology n)] :
    Module.Finite k (Ext X Y n) :=
  Module.Finite.equiv (R.homologyExtEquiv k n)

variable (X) in
include R in
/-- The extensions vanish when the homology of the complex of maps does. -/
theorem subsingleton_ext_of_isZero_homology (h : IsZero ((R.homComplex k X).homology n)) :
    Subsingleton (Ext X Y n) :=
  have := ModuleCat.subsingleton_of_isZero h
  (R.homologyExtEquiv k n).symm.injective.subsingleton

end CategoryTheory.InjectiveResolution
