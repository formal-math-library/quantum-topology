import Canon.Lemmas.ClassicalLanglands.DModule.DualityChartComplex
import Canon.Lemmas.ClassicalLanglands.DModule.ExtVanishing
import Canon.Lemmas.ClassicalLanglands.DModule.Inequality
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechResolution
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# The dual of a holonomic D-module is concentrated in degree zero

In a chart with `m` coordinates a cocycle of degree `n` of the complex computing the dual of a
coherent module `M` is a map from `M` to `D_X ⊗ ω⁻¹[m]` in the derived category, hence an
extension of degree `m + n` of `M` by `D_X`. For holonomic `M` these vanish unless `n = 0`.

## Main results

* `ClassicalLanglands.subsingleton_hom_dualityResolution`
* `ClassicalLanglands.exactAt_dualComplex_single`
* `ClassicalLanglands.isZero_homology_duality_single`
-/

universe w w' u v

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry Opposite
  LanglandsStatement SheafOfModules Abelian

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Maps between modules placed in degrees `n` and `-m` vanish with the extensions of degree
`m + n`. -/
theorem subsingleton_hom_single [HasExt.{w'} C] (A B : C) (m n : ℤ)
    (h : ∀ i : ℕ, (i : ℤ) = m + n → Subsingleton (Ext.{w'} A B i)) :
    Subsingleton ((singleFunctor C n).obj A ⟶ (singleFunctor C (-m)).obj B) := by
  have key : Subsingleton ((singleFunctor C 0).obj A ⟶ ((singleFunctor C 0).obj B)⟦m + n⟧) := by
    rcases lt_or_ge (m + n) 0 with hlt | hge
    · let e : ((singleFunctor C 0).obj B)⟦m + n⟧ ≅ (singleFunctor C (-(m + n))).obj B :=
        ((singleFunctors C).shiftIso (m + n) (-(m + n)) 0 (by omega)).app B
      refine subsingleton_of_forall_eq 0 fun f => ?_
      rw [← cancel_mono e.hom, zero_comp]
      exact TStructure.t.zero_of_isLE_of_isGE _ 0 (-(m + n)) (by omega) inferInstance inferInstance
    · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hge
      rw [hi]
      have := h i hi.symm
      exact (Ext.homEquiv (X := A) (Y := B)).symm.subsingleton
  let e₁ : ((singleFunctor C n).obj A)⟦n⟧ ≅ (singleFunctor C 0).obj A :=
    ((singleFunctors C).shiftIso n 0 n (by omega)).app A
  let e₂ : ((singleFunctor C (-m)).obj B)⟦n⟧ ≅ ((singleFunctor C 0).obj B)⟦m + n⟧ :=
    (shiftFunctor _ n).mapIso (((singleFunctors C).shiftIso m (-m) 0 (by omega)).app B).symm ≪≫
      ((shiftFunctorAdd' _ m n (m + n) rfl).symm.app _)
  refine ⟨fun f g => (shiftFunctor _ n).map_injective ?_⟩
  rw [← cancel_epi e₁.inv, ← cancel_mono e₂.hom]
  exact Subsingleton.elim _ _

/-- A cocycle out of a module into a K-injective complex is a coboundary when it is zero in the
derived category. -/
theorem exists_comp_d_eq {N : C} {J : CochainComplex C ℤ} [J.IsKInjective] {p n : ℤ}
    (hpn : p + 1 = n) (f : N ⟶ J.X n) (hf : f ≫ J.d n (n + 1) = 0)
    (h : Subsingleton ((singleFunctor C n).obj N ⟶ Q.obj J)) :
    ∃ a : N ⟶ J.X p, a ≫ J.d p n = f := by
  let K := (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj N
  let g : K ⟶ J := HomologicalComplex.mkHomFromSingle f fun q hq => by
    obtain rfl : n + 1 = q := hq
    exact hf
  have hQ : Q.map g = 0 := by
    let e : (singleFunctor C n).obj N ≅ Q.obj K := (singleFunctorIsoCompQ C n).app N
    rw [← cancel_epi e.hom]
    exact Subsingleton.elim _ _
  have hq : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map g =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map 0 := by
    refine (CochainComplex.IsKInjective.Qh_map_bijective _ J).1 ?_
    rw [Functor.map_zero, Functor.map_zero]
    have e := (quotientCompQhIso C).hom.naturality g
    rw [hQ, comp_zero] at e
    exact (cancel_mono ((quotientCompQhIso C).hom.app J)).1 (e.trans zero_comp.symm)
  let H := HomotopyCategory.homotopyOfEq _ _ hq
  refine ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n N).inv ≫ H.hom n p, ?_⟩
  have hc := H.comm n
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel p n from hpn)] at hc
  have hd : K.d n (n + 1) = 0 := HomologicalComplex.single_obj_d _ _ _ _ _
  rw [hd, zero_comp, zero_add, HomologicalComplex.zero_f, add_zero] at hc
  rw [Category.assoc, ← hc]
  exact (congrArg (_ ≫ ·) (HomologicalComplex.mkHomFromSingle_f _ _)).trans
    (Iso.inv_hom_id_assoc _ _)

end DerivedCategory

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The resolution of `D_X ⊗ ω⁻¹[dim]` with the first action. -/
abbrev firstDualityResolution (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] :
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  ((SheafOfModules.restrictScalars (firstFactor X)).mapHomologicalComplex _).obj
    (dualityResolution X)

/-- **Maps to `D_X ⊗ ω⁻¹[dim]` out of a holonomic module in a chart live in degree zero.** -/
theorem subsingleton_hom_dualityResolution {U : X.left.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin m))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsCoherentDModule M)
    (hdim : (differentialFrameOn X hU c).HasCharDimLE (dSections M U) m) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((DerivedCategory.singleFunctor _ n).obj (sectionsSupportedIn M U) ⟶
      DerivedCategory.Q.obj (firstDualityResolution X)) := by
  let R := differentialOperatorSheaf X
  have := SheafOfModules.isGrothendieckAbelian R
  have : HasExt.{u} (SheafOfModules.{u} R) := hasExt_of_enoughInjectives.{u} _
  let G := sectionsSupportedInFunctor (R := R) U
  let A := (DerivedCategory.singleFunctor _ n).obj (sectionsSupportedIn M U)
  have := isIso_sectionsSupportedInι_self U M (le_refl U)
  have := isIso_derivedSupportedι_single U (sectionsSupportedIn M U) n
  have bij := fun K => bijective_comp_derivedSupportedι U (A := A) K
  let η := ((SheafOfModules.restrictScalars (firstFactor X)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (dualityResolutionι X)
  have : QuasiIso η := SheafHomComplex.quasiIso_restrictScalars (ψ := firstFactor X) _ _
  have := smooth_sections (k := k) (X := X) hU
  obtain ⟨e⟩ := nonempty_supported_dualityComplex_iso hU c
    (le_dimensionLocus_of_coordinateSystem hU c)
  let B := (CochainComplex.singleFunctor _ (-(m : ℤ))).obj (SheafOfModules.unit R)
  let e' : G.mapDerivedCategory.obj (DerivedCategory.Q.obj (firstDualityResolution X)) ≅
      G.mapDerivedCategory.obj (DerivedCategory.Q.obj B) :=
    G.mapDerivedCategory.mapIso (asIso (DerivedCategory.Q.map η)).symm ≪≫
      G.mapDerivedCategoryFactors.app _ ≪≫ DerivedCategory.Q.mapIso e ≪≫
        (G.mapDerivedCategoryFactors.app _).symm
  have hext : ∀ i : ℕ, (i : ℤ) = (m : ℤ) + n →
      Subsingleton (Ext.{u} (sectionsSupportedIn M U) (SheafOfModules.unit R) i) := fun i hi => by
    have := hasExt_of_enoughInjectives.{u}
      (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))
    have := subsingleton_ext_extendByZero hU c isQuasicoherentDModule_unit (Iso.refl _) hM hdim
      (i := i) (by omega)
    let ε := extendByZeroIsoSectionsSupportedIn U M
    refine Function.Injective.subsingleton
      (f := fun a => (Ext.mk₀ ε.hom).comp a (zero_add i)) fun a b h => ?_
    have h' := congrArg (fun a => (Ext.mk₀ ε.inv).comp a (zero_add i)) h
    simpa using h'
  have := DerivedCategory.subsingleton_hom_single _ _ _ _ hext
  refine ⟨fun f g => ?_⟩
  obtain ⟨f, rfl⟩ := (bij _).2 f
  obtain ⟨g, rfl⟩ := (bij _).2 g
  refine congrArg (· ≫ _) ((cancel_mono e'.hom).1 ((bij _).1 ?_))
  refine (cancel_mono ((DerivedCategory.singleFunctorIsoCompQ _ (-(m : ℤ))).inv.app
    (SheafOfModules.unit R))).1 ?_
  exact Subsingleton.elim _ _

/-- **The complex computing the dual of a holonomic module is exact away from degree zero.** -/
theorem exactAt_dualComplex_single {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) {n : ℤ} (hn : n ≠ 0) :
    ((dualComplexFunctor X (dualityResolution X)).obj
      (op ((CochainComplex.singleFunctor _ 0).obj M))).ExactAt n := by
  let φ := firstFactor X
  let I := dualityResolution X
  let K := (CochainComplex.singleFunctor _ 0).obj M
  have := isKInjective_firstFactor X I
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  refine exact_of_locally_exact _ fun V s hs x hx => ?_
  obtain ⟨m, U, hUV, hxU, hU, ⟨c⟩⟩ := exists_coordinateChart (X := X) hx
  have hUV' : U ≤ V := hUV.trans inf_le_left
  let z : SheafHomComplex.Sections I K n φ U :=
    SheafHomComplex.restrictCochain I K n hUV' (show SheafHomComplex.Sections I K n φ V from s)
  have hz : CochainComplex.HomComplex.δ n (n + 1) z = 0 :=
    (SheafHomComplex.δ_restrictCochain I K n (n + 1) hUV' _).trans
      ((congrArg (SheafHomComplex.restrictCochain I K (n + 1) hUV') hs).trans (map_zero _))
  obtain ⟨g, hg⟩ :=
    CochainComplex.HomComplex.Cochain.fromSingleMk_surjective z n (zero_add n)
  rw [← hg, CochainComplex.HomComplex.Cochain.δ_fromSingleMk g (zero_add n) (n + 1) (n + 1)
    (zero_add (n + 1))] at hz
  have hgd := (CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk _
    (zero_add (n + 1))).symm.trans ((congrArg
      (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add (n + 1))) hz).trans
      (map_zero _))
  let adj := openDirectImageAdj (R := differentialOperatorSheaf X) U
  let J := firstDualityResolution X
  obtain ⟨a, ha⟩ := DerivedCategory.exists_comp_d_eq (J := J) (sub_add_cancel n 1)
    ((adj.homEquiv M (J.X n)).symm g)
    ((adj.homEquiv_naturality_right_symm g (J.d n (n + 1))).symm.trans
      ((congrArg (adj.homEquiv M (J.X (n + 1))).symm hgd).trans
        (map_zero (adj.homAddEquiv M (J.X (n + 1))).symm)))
    (subsingleton_hom_dualityResolution hU c hM.1 ((isHolonomicDModule_iff.1 hM).2 ⟨U, hU⟩ m c) hn)
  refine ⟨U, hUV', hxU, CochainComplex.HomComplex.Cochain.fromSingleMk
    (K := SheafHomComplex.target φ I U) (adj.homEquiv M (J.X (n - 1)) a) (zero_add (n - 1)), ?_⟩
  refine (CochainComplex.HomComplex.Cochain.δ_fromSingleMk
    (K := SheafHomComplex.target φ I U) (adj.homEquiv M (J.X (n - 1)) a)
    (zero_add (n - 1)) n n (zero_add n)).trans ?_
  refine Eq.trans ?_ (hg : _ = z)
  exact congrArg (fun b => CochainComplex.HomComplex.Cochain.fromSingleMk
    (K := SheafHomComplex.target φ I U) b (zero_add n))
    ((adj.homEquiv_naturality_right a (J.d (n - 1) n)).symm.trans
      ((congrArg (adj.homEquiv M (J.X n)) ha).trans (Equiv.apply_symm_apply _ _)))

/-- **The dual of a holonomic module is concentrated in degree zero.** -/
theorem isZero_homology_duality_single {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) {n : ℤ} (hn : n ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)))) := by
  let e := (DerivedCategory.singleFunctorIsoCompQ _ 0).app M
  exact ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (exactAt_dualComplex_single hM hn)).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso
        ((duality X).mapIso e.op.symm ≪≫
          (dualityQIso X).app (op ((CochainComplex.singleFunctor _ 0).obj M))) ≪≫
        (DerivedCategory.homologyFunctorFactors _ n).app _)

end ClassicalLanglands

end
