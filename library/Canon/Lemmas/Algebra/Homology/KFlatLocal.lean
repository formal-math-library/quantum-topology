import Canon.GradedObject.ModuleCat
import Canon.Lemmas.Algebra.Homology.KFlatQuasiIso
import Canon.Lemmas.RingTheory.BaseChangeMapLocalization
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# K-flatness is local

If elements of a ring generate the unit ideal and the localisations of
a complex of modules at them are acyclic, so is the complex; the same holds for K-flatness, as
tensor products commute with localisation.

## Main results

* `CochainComplex.exactAt_of_forall_away`: exactness is local;
* `CochainComplex.IsKFlat.of_forall_away`: K-flatness is local.
-/

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace CochainComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type u} [CommRing R]

/-- The natural map from a complex to its extension of scalars, in one degree. -/
abbrev toExtend {S : Type u} [CommRing S] (φ : R →+* S)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    K.X n →+ (extend φ K).X n :=
  (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).unit.app (K.X n)).hom).toAddMonoidHom

/-- The natural map to the extension of scalars commutes with the differentials. -/
lemma toExtend_d {S : Type u} [CommRing S] (φ : R →+* S)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (i j : ℤ) (x : K.X i) :
    (extend φ K).d i j (toExtend φ K i x) = toExtend φ K j (K.d i j x) :=
  (congr($((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).unit.naturality (K.d i j)) x)).symm

variable {ι : Type*} (S : ι → Type u) [∀ i, CommRing (S i)] (φ : ∀ i, R →+* S i) (g : ι → R)
  (hloc : ∀ i, letI := (φ i).toAlgebra; IsLocalization.Away (g i) (S i))
  (hg : Ideal.span (Set.range g) = ⊤)

include hloc hg

/-- A complex is exact where all its localisations at generators of the unit ideal are. -/
theorem exactAt_of_forall_away (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    (h : ∀ i, (extend (φ i) K).ExactAt n) : K.ExactAt n := by
  rw [exactAt_iff' K (n - 1) n (n + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro (x : K.X n) (hx : K.d n (n + 1) x = 0)
  let I : Ideal R :=
    (LinearMap.range (K.d (n - 1) n).hom).colon {(x : K.X n)}
  suffices I = ⊤ by
    have h1 : (1 : R) ∈ I := this ▸ Submodule.mem_top
    obtain ⟨y, hy⟩ := Submodule.mem_colon_singleton.1 h1
    exact ⟨y, hy.trans (one_smul R x)⟩
  refine eq_top_iff.2 ?_
  have hpow : ∀ i, ∃ k : ℕ, g i ^ k ∈ I := fun i ↦ by
    let u (m : ℤ) : K.X m →+ (extend (φ i) K).X m := toExtend (φ i) K m
    have hu (m : ℤ) : (φ i).IsBaseChangeMap (u m) := ModuleCat.isBaseChangeMap_tmul (φ i) (K.X m)
    have key (m : ℤ) := (RingHom.isBaseChangeMap_iff_of_away (g i) (hloc i) (hu m).map_smul).1 (hu m)
    have hi := h i
    rw [exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at hi
    obtain ⟨w, hw⟩ := hi (u n x) ((toExtend_d (φ i) K n (n + 1) x).trans
      ((congrArg (u (n + 1)) hx).trans (map_zero _)))
    obtain ⟨k, y, hy⟩ := (key (n - 1)).1 w
    have hzero : u n (g i ^ k • x - K.d (n - 1) n y) = 0 := by
      rw [map_sub, (hu n).map_smul, map_pow, sub_eq_zero]
      refine Eq.trans ?_ (toExtend_d (φ i) K (n - 1) n y)
      change _ = (extend (φ i) K).d (n - 1) n (u (n - 1) y)
      rw [hy, map_smul]
      exact congrArg _ hw.symm
    obtain ⟨l, hl⟩ := (key n).2 _ hzero
    refine ⟨l + k, Submodule.mem_colon_singleton.2 ⟨g i ^ l • y, ?_⟩⟩
    rw [smul_sub, sub_eq_zero, ← mul_smul, ← pow_add] at hl
    rw [map_smul, hl]
  choose k hk using hpow
  refine (eq_top_iff.1 (Ideal.span_range_pow_eq_top (Set.range g) hg
    fun a ↦ k a.2.choose)).trans (Ideal.span_le.2 ?_)
  rintro _ ⟨a, rfl⟩
  have e : g a.2.choose ^ k a.2.choose = a.1 ^ k a.2.choose :=
    congrArg (· ^ k a.2.choose) a.2.choose_spec
  show a.1 ^ k a.2.choose ∈ I
  rw [← e]
  exact hk a.2.choose

/-- A complex is K-flat if its localisations at generators of the unit ideal are. -/
theorem IsKFlat.of_forall_away {C : CochainComplex (ModuleCat.{u} R) ℤ}
    (h : ∀ i, (extend (φ i) C).IsKFlat) : C.IsKFlat := by
  intro L _ hL n
  refine exactAt_of_forall_away S φ g hloc hg _ n fun i ↦ ?_
  let := (φ i).toAlgebra
  have hflat : (φ i).Flat := IsLocalization.flat (S i) (Submonoid.powers (g i))
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (φ i)) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  have hL' : (extend (φ i) L).Acyclic := fun m ↦ (hL m).map (ModuleCat.extendScalars (φ i))
  let rU := restrict (φ i) (tensorUnit (ModuleCat.{u} (S i)) (ComplexShape.up ℤ))
  let e (X : CochainComplex (ModuleCat.{u} R) ℤ) :
      restrict (φ i) (extend (φ i) X) ≅ HomologicalComplex.tensorObj rU X :=
    ((ModuleCat.restrictScalars (φ i)).mapHomologicalComplex _).mapIso
      (HomologicalComplex.leftUnitor (extend (φ i) X)).symm ≪≫ tensorExtendScalarsIso (φ i) _ X
  let e' : restrict (φ i) (extend (φ i) (HomologicalComplex.tensorObj C L)) ≅
      restrict (φ i) (HomologicalComplex.tensorObj (extend (φ i) C) (extend (φ i) L)) :=
    e (HomologicalComplex.tensorObj C L) ≪≫ (HomologicalComplex.associator rU C L).symm ≪≫
      HomologicalComplex₂.total.mapIso
        ((((curriedTensor (ModuleCat.{u} R)).mapBifunctorHomologicalComplex _ _).mapIso
          (e C).symm).app L) (ComplexShape.up ℤ) ≪≫
      (tensorExtendScalarsIso (φ i) (extend (φ i) C) L).symm
  have h₀ : (restrict (φ i)
      (HomologicalComplex.tensorObj (extend (φ i) C) (extend (φ i) L))).ExactAt n :=
    (h i _ hL' n).map (ModuleCat.restrictScalars (φ i))
  have h' : (restrict (φ i) (extend (φ i) (HomologicalComplex.tensorObj C L))).ExactAt n :=
    h₀.of_iso e'.symm
  exact (ShortComplex.exact_map_iff_of_faithful _ (ModuleCat.restrictScalars (φ i))).1 h'

end CochainComplex
