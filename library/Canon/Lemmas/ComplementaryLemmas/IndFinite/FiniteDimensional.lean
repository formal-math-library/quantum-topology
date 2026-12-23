import Canon.Lemmas.Algebra.Homology.DerivedCategory.CompactHomology
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SmallHom
import Canon.Lemmas.Algebra.Homology.DerivedCategory.TorsionComplexes
import Canon.Lemmas.ComplementaryLemmas.IndFinite.Compact
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Complexes with finite-dimensional cohomology

Let `R` be a principal ideal domain over a field `k`. The bounded complexes of `R`-modules with
finite-dimensional cohomology form a thick subcategory of compact objects. If `R` has infinite
dimension over `k`, the complexes that they generate have torsion cohomology, so the free module is
none of them. For the Laurent polynomials over `ℂ` these are the complexes of local systems on the
punctured line with finite-dimensional fibres.

## Main definitions and results

* `DerivedCategory.torsionCohomology`: the complexes with torsion cohomology.
* `DerivedCategory.finiteDimensionalCohomology`: the bounded complexes of `R`-modules with
  finite-dimensional cohomology.
* `DerivedCategory.isHomCoproductCompact_of_finiteDimensionalCohomology`: they are compact.
* `DerivedCategory.not_localizingClosure_free`: they do not generate the free module.
-/

universe v u

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

noncomputable section

namespace DerivedCategory

section Torsion

variable (R : Type u) [CommRing R] [IsDomain R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]

/-- The complexes whose cohomology consists of torsion elements. -/
def torsionCohomology : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) := fun N =>
  ∀ (i : ℤ) (x : (homologyFunctor (ModuleCat.{u} R) i).obj N), ∃ r : R, r ≠ 0 ∧ r • x = 0

instance : (torsionCohomology R).IsClosedUnderIsomorphisms where
  of_iso {N N'} e hN i x := by
    obtain ⟨r, hr, h⟩ := hN i ((homologyFunctor (ModuleCat.{u} R) i).map e.inv x)
    have h' : (homologyFunctor (ModuleCat.{u} R) i).map e.hom
        ((homologyFunctor (ModuleCat.{u} R) i).map e.inv x) = x :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (((homologyFunctor (ModuleCat.{u} R) i).mapIso e).inv_hom_id)) x
    exact ⟨r, hr, by rw [← h', ← map_smul, h, map_zero]⟩

instance : (torsionCohomology R).IsLocalizing.{u} where
  exists_zero := ⟨0, isZero_zero _, fun i x => ⟨1, one_ne_zero, by
    have := ModuleCat.subsingleton_of_isZero ((homologyFunctor (ModuleCat.{u} R) i).map_isZero
      (isZero_zero _))
    exact Subsingleton.elim _ _⟩⟩
  isStableUnderShiftBy n :=
    { le_shift := fun N hN i x => by
        let e := (((homologyFunctor (ModuleCat.{u} R) 0).shiftIso n i (n + i) rfl).app
          N).toLinearEquiv
        obtain ⟨r, hr, h⟩ := hN (n + i) (e x)
        exact ⟨r, hr, e.injective ((map_smul e _ _).trans (h.trans (map_zero e).symm))⟩ }
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ i x => by
    obtain ⟨r, hr, h⟩ := h₃ i ((homologyFunctor (ModuleCat.{u} R) i).map T.mor₂ x)
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (HomologySequence.exact₂ T hT i)
      (r • x) ((map_smul _ _ _).trans h)
    obtain ⟨s, hs, h'⟩ := h₁ i y
    refine ⟨s * r, mul_ne_zero hs hr, ?_⟩
    rw [mul_smul, ← hy]
    exact (map_smul _ _ _).symm.trans ((congrArg _ h').trans (map_zero _))
  isClosedUnderCoproducts J := ⟨fun N ⟨p⟩ i x => by
    let H := homologyFunctor (ModuleCat.{u} R) i
    let S : Submodule R (H.obj N) := ⨆ j : Discrete J, LinearMap.range (H.map (p.ι.app j)).hom
    have hS : ModuleCat.ofHom S.mkQ = 0 :=
      (isColimitOfPreserves H p.isColimit).hom_ext fun j => by
        rw [comp_zero]
        exact ModuleCat.hom_ext (LinearMap.ext fun y => (Submodule.Quotient.mk_eq_zero _).2
          (Submodule.mem_iSup_of_mem j ⟨y, rfl⟩))
    have hx : x ∈ S := (Submodule.Quotient.mk_eq_zero S).1
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hS) x)
    refine Submodule.iSup_induction _ (motive := fun x => ∃ r : R, r ≠ 0 ∧ r • x = 0) hx ?_
      ⟨1, one_ne_zero, smul_zero _⟩ ?_
    · rintro j _ ⟨y, rfl⟩
      obtain ⟨r, hr, h⟩ := p.prop_diag_obj j i y
      exact ⟨r, hr, (map_smul _ _ _).symm.trans ((congrArg _ h).trans (map_zero _))⟩
    · rintro x y ⟨r, hr, h⟩ ⟨s, hs, h'⟩
      exact ⟨r * s, mul_ne_zero hr hs, by
        rw [smul_add, mul_smul _ _ y, h', smul_zero, add_zero, mul_comm, mul_smul, h, smul_zero]⟩⟩

end Torsion

section FiniteDimensional

variable (k R : Type u) [Field k] [CommRing R] [Algebra k R]
  [HasDerivedCategory.{u} (ModuleCat.{u} R)]

/-- The cohomology of a complex of `R`-modules as a vector space over `k`. -/
abbrev vectorCohomology (n : ℤ) : DerivedCategory (ModuleCat.{u} R) ⥤ ModuleCat.{u} k :=
  homologyFunctor (ModuleCat.{u} R) n ⋙ ModuleCat.restrictScalars (algebraMap k R)

/-- The bounded complexes of `R`-modules with finite-dimensional cohomology. -/
def finiteDimensionalCohomology : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) := fun K =>
  (∀ n, FiniteDimensional k ((vectorCohomology k R n).obj K)) ∧
    ∃ N : ℤ, ∀ n : ℤ, N < |n| → IsZero ((homologyFunctor (ModuleCat.{u} R) n).obj K)

instance : (finiteDimensionalCohomology k R).IsStableUnderRetracts where
  of_retract {X Y} h hY := by
    refine ⟨fun n => ?_, hY.2.imp fun N hN n hn => ?_⟩
    · have := hY.1 n
      have h' := h.map (vectorCohomology k R n)
      exact .of_surjective h'.r.hom fun x =>
        ⟨h'.i.hom x, DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h'.retract) x⟩
    · have h' := h.map (homologyFunctor (ModuleCat.{u} R) n)
      exact (IsZero.iff_id_eq_zero _).2 (h'.retract.symm.trans
        (by rw [(hN n hn).eq_of_tgt h'.i 0, zero_comp]))

instance : (finiteDimensionalCohomology k R).IsThick where
  exists_zero := ⟨0, isZero_zero _, fun n => by
    have := ModuleCat.subsingleton_of_isZero ((vectorCohomology k R n).map_isZero
      (isZero_zero _))
    infer_instance, 0, fun n _ => Functor.map_isZero _ (isZero_zero _)⟩
  isStableUnderShiftBy a := ⟨fun X h => by
    let e (n : ℤ) := ((homologyFunctor (ModuleCat.{u} R) 0).shiftIso a n (a + n) rfl).app X
    obtain ⟨N, hN⟩ := h.2
    refine ⟨fun n => ?_, N + |a|, fun n hn => (hN (a + n) ?_).of_iso (e n)⟩
    · have : FiniteDimensional k ((ModuleCat.restrictScalars (algebraMap k R)).obj
          (((homologyFunctor (ModuleCat.{u} R) 0).shift (a + n)).obj X)) := h.1 (a + n)
      exact .equiv ((ModuleCat.restrictScalars (algebraMap k R)).mapIso (e n)).symm.toLinearEquiv
    · have := abs_sub_abs_le_abs_sub n (-a)
      rw [abs_neg, sub_neg_eq_add, add_comm n a] at this
      omega⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ => by
    let S (n : ℤ) := (shortComplexOfDistTriangle T hT).map (homologyFunctor (ModuleCat.{u} R) n)
    have hS (n : ℤ) : (S n).Exact := (homologyFunctor _ n).map_distinguished_exact _ _
    obtain ⟨N₁, hN₁⟩ := h₁.2
    obtain ⟨N₃, hN₃⟩ := h₃.2
    refine ⟨fun n => ?_, max N₁ N₃, fun n hn => ?_⟩
    · let V := (S n).map (ModuleCat.restrictScalars (algebraMap k R))
      have : FiniteDimensional k V.X₁ := h₁.1 n
      have : FiniteDimensional k V.X₃ := h₃.1 n
      have : IsNoetherian k V.X₂ := isNoetherian_of_range_eq_ker V.f.hom V.g.hom
        ((hS n).map (ModuleCat.restrictScalars (algebraMap k R))).moduleCat_range_eq_ker
      exact inferInstanceAs (FiniteDimensional k V.X₂)
    · exact (hS n).isZero_of_both_zeros
        ((hN₁ n ((le_max_left _ _).trans_lt hn)).eq_of_src _ _)
        ((hN₃ n ((le_max_right _ _).trans_lt hn)).eq_of_tgt _ _)

variable {k R}

/-- A finite-dimensional module as a complex. -/
theorem finiteDimensionalCohomology_single {M : ModuleCat.{u} R}
    (hM : FiniteDimensional k ((ModuleCat.restrictScalars (algebraMap k R)).obj M)) :
    finiteDimensionalCohomology k R ((singleFunctor _ 0).obj M) := by
  have h₀ (n : ℤ) (hn : n ≠ 0) : IsZero ((homologyFunctor (ModuleCat.{u} R) n).obj
      ((singleFunctor _ 0).obj M)) := by
    rcases hn.lt_or_gt with h | h
    · exact isZero_of_isGE _ 0 n h
    · exact isZero_of_isLE _ 0 n h
  refine ⟨fun n => ?_, 0, fun n hn => h₀ n (abs_pos.1 hn)⟩
  by_cases hn : n = 0
  · subst hn
    exact .equiv ((ModuleCat.restrictScalars (algebraMap k R)).mapIso
      (singleHomologyIso M)).symm.toLinearEquiv
  · have : Subsingleton ((vectorCohomology k R n).obj ((singleFunctor _ 0).obj M)) :=
      ModuleCat.subsingleton_of_isZero
        ((ModuleCat.restrictScalars (algebraMap k R)).map_isZero (h₀ n hn))
    exact inferInstance

omit [HasDerivedCategory.{u} (ModuleCat.{u} R)] in
/-- Over a principal ideal domain finite modules have projective dimension at most one. -/
theorem hasProjectiveDimensionLT_two [IsDomain R] [IsPrincipalIdealRing R] (M : ModuleCat.{u} R)
    [Module.Finite R M] : HasProjectiveDimensionLT M 2 := by
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R M
  have hS := f.shortExact_shortComplexKer hf
  have : Projective (ModuleCat.of R (Fin r → R)) :=
    (IsProjective.iff_projective _).1 inferInstance
  have : Projective (ModuleCat.of R (LinearMap.ker f)) :=
    (IsProjective.iff_projective _).1 inferInstance
  exact hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance

/-- **Complexes with finite-dimensional cohomology are compact.** -/
theorem isHomCoproductCompact_of_finiteDimensionalCohomology [IsDomain R] [IsPrincipalIdealRing R]
    {K : DerivedCategory (ModuleCat.{u} R)} (hK : finiteDimensionalCohomology k R K) :
    IsHomCoproductCompact K := by
  refine isHomCoproductCompact_iff_factorsFiniteSums.2
    ((factorsFiniteSums_iff_noetherianHomology (d := 2) hasProjectiveDimensionLT_two).2
      ⟨fun n => ?_, hK.2⟩)
  let H := (homologyFunctor (ModuleCat.{u} R) n).obj K
  let : Module k H := Module.compHom H (algebraMap k R)
  have : IsScalarTower k R H := ⟨fun a b x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  have : Module.Finite k H := hK.1 n
  exact isNoetherian_of_tower k inferInstance

/-- Finite-dimensional modules over a domain of infinite dimension are torsion. -/
theorem torsionCohomology_of_finiteDimensionalCohomology [IsDomain R] (hR : ¬ FiniteDimensional k R)
    {K : DerivedCategory (ModuleCat.{u} R)} (hK : finiteDimensionalCohomology k R K) :
    torsionCohomology R K := fun n x => by
  by_contra! hx
  let H := (homologyFunctor (ModuleCat.{u} R) n).obj K
  let : Module k H := Module.compHom H (algebraMap k R)
  have : IsScalarTower k R H := ⟨fun a b x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  have : Module.Finite k H := hK.1 n
  exact hR (.of_injective ((LinearMap.toSpanSingleton R H x).restrictScalars k)
    ((injective_iff_map_eq_zero _).2 fun r hr => by_contra fun h => hx r h hr))

/-- **The free module of rank one is not built** from complexes with finite-dimensional
cohomology. -/
theorem not_localizingClosure_free [IsDomain R] (hR : ¬ FiniteDimensional k R) :
    ¬ (finiteDimensionalCohomology k R).localizingClosure.{u}
      ((singleFunctor _ 0).obj (ModuleCat.of R R)) := fun h => by
  let e := (singleHomologyIso (ModuleCat.of R R)).toLinearEquiv
  obtain ⟨r, hr, h⟩ := h (torsionCohomology R) inferInstance
    (fun K => torsionCohomology_of_finiteDimensionalCohomology hR) 0 (e.symm 1)
  rw [← map_smul, map_eq_zero_iff _ e.symm.injective] at h
  exact hr (by simpa using h)

end FiniteDimensional

end DerivedCategory
