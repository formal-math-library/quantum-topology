import Canon.Lemmas.Comodule.Comonadic
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Components
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.HomologyElements
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite total cohomology, degree by degree

A complex of comodules has finite total cohomology exactly when the cochain complex of its pieces
has finitely many non-zero cohomology comodules, all of finite dimension.

## Main results

* `DerivedGeometry.ComoduleComplex.hasFiniteTotalCohomology_iff`.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  (M : ComoduleComplex k H)

/-- The projection to the piece of degree `n`. -/
def proj (n : ℤ) : M.toComod.carrier →ₗ[k] M.deg n :=
  DirectSum.component k ℤ (fun j => M.deg j) n ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.deg) M.isInternal).symm.toLinearMap

/-- The projection fixes the elements of its degree. -/
theorem proj_of_mem {n : ℤ} {x : M.toComod.carrier} (hx : x ∈ M.deg n) : (M.proj n x).1 = x :=
  congrArg Subtype.val (M.isInternal.ofBijective_coeLinearMap_same ⟨x, hx⟩)

/-- The projection kills the other degrees. -/
theorem proj_of_mem_ne {n m : ℤ} (h : n ≠ m) {x : M.toComod.carrier} (hx : x ∈ M.deg n) :
    M.proj m x = 0 :=
  M.isInternal.ofBijective_coeLinearMap_of_mem_ne h hx

/-- The projections commute with the differential. -/
theorem proj_diff (n m : ℤ) (h : m = n - 1) (x : M.toComod.carrier) :
    (M.proj m (M.diff x)).1 = M.diff (M.proj n x).1 := by
  subst h
  have hle : ∀ j, M.deg j ≤ LinearMap.eqLocus ((M.deg (n - 1)).subtype ∘ₗ M.proj (n - 1) ∘ₗ M.diff)
      (M.diff ∘ₗ (M.deg n).subtype ∘ₗ M.proj n) := fun j x hx => by
    change (M.proj (n - 1) (M.diff x)).1 = M.diff (M.proj n x).1
    by_cases hj : j = n
    · subst hj
      rw [M.proj_of_mem hx, M.proj_of_mem (M.d_mem hx)]
    · rw [M.proj_of_mem_ne hj hx, M.proj_of_mem_ne (by omega) (M.d_mem hx), ZeroMemClass.coe_zero,
        ZeroMemClass.coe_zero, map_zero]
  exact (iSup_le hle) ((M.isInternal.submodule_iSup_eq_top).ge (Submodule.mem_top (x := x)))

/-- The projection of a cycle is a cycle. -/
theorem diff_proj {x : M.toComod.carrier} (hx : M.diff x = 0) (n : ℤ) :
    M.diff (M.proj n x).1 = 0 := by
  rw [← M.proj_diff n _ rfl, hx, map_zero, ZeroMemClass.coe_zero]

/-- A cycle of pure degree is a boundary only of an element of pure degree. -/
theorem exists_diff_eq {n : ℤ} {x : M.toComod.carrier} (hx : x ∈ M.deg n)
    (h : x ∈ LinearMap.range M.diff) : ∃ y ∈ M.deg (n + 1), M.diff y = x := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨_, (M.proj (n + 1) y).2, (M.proj_diff (n + 1) n (by omega) y).symm.trans (M.proj_of_mem hx)⟩

/-- The total cohomology. -/
abbrev totalCohomology : Type u :=
  LinearMap.ker M.diff ⧸ (LinearMap.range M.diff).comap (LinearMap.ker M.diff).subtype

/-- The classes of the cycles of degree `n`. -/
def degreePart (n : ℤ) : Submodule k M.totalCohomology :=
  Submodule.map (Submodule.mkQ _) ((M.deg n).comap (LinearMap.ker M.diff).subtype)

/-- The classes of pure degree are independent. -/
theorem iSupIndep_degreePart : iSupIndep M.degreePart := by
  intro n
  let π : LinearMap.ker M.diff →ₗ[k] LinearMap.ker M.diff :=
    ((M.deg n).subtype ∘ₗ M.proj n ∘ₗ (LinearMap.ker M.diff).subtype).codRestrict _
      fun x => LinearMap.mem_ker.2 (M.diff_proj (LinearMap.mem_ker.1 x.2) n)
  let P : M.totalCohomology →ₗ[k] M.totalCohomology := Submodule.mapQ _ _ π fun x hx => by
    obtain ⟨y, hy⟩ := hx
    refine ⟨(M.proj (n + 1) y).1, ?_⟩
    rw [← M.proj_diff (n + 1) n (by omega), hy]
    rfl
  have hle : ⨆ (j : ℤ) (_ : j ≠ n), M.degreePart j ≤ LinearMap.ker P := iSup₂_le fun j hj => by
    rintro _ ⟨x, hx, rfl⟩
    refine LinearMap.mem_ker.2 ((Submodule.mapQ_apply _ _ π x).trans ?_)
    have h0 : π x = 0 := Subtype.ext (by
      change (M.proj n x.1).1 = 0
      rw [M.proj_of_mem_ne hj (show x.1 ∈ M.deg j from hx), ZeroMemClass.coe_zero])
    rw [h0]
    rfl
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, hx, rfl⟩ h
  have h0 := LinearMap.mem_ker.1 (hle h)
  have h1 : π x = x := Subtype.ext (M.proj_of_mem hx)
  exact ((Submodule.mapQ_apply _ _ π x).trans (congrArg Submodule.Quotient.mk h1)).symm.trans h0

/-- The classes of pure degree span. -/
theorem iSup_degreePart : ⨆ n, M.degreePart n = ⊤ := by
  classical
  refine eq_top_iff.2 fun t _ => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ t
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap M.deg) M.isInternal
  have hsum : x = ∑ n ∈ DFinsupp.support (e.symm x.1),
      (⟨(M.proj n x.1).1, LinearMap.mem_ker.2 (M.diff_proj (LinearMap.mem_ker.1 x.2) n)⟩ :
        LinearMap.ker M.diff) := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    exact (e.apply_symm_apply x.1).symm.trans (DirectSum.coeLinearMap_eq_dfinsuppSum _ _)
  rw [hsum, map_sum]
  exact Submodule.sum_mem _ fun n _ =>
    Submodule.mem_iSup_of_mem n ⟨_, (M.proj n x.1).2, rfl⟩

/-- The cohomology of the cochain complex of pieces in degree `i` is the part of degree `-i` of
the total cohomology. -/
theorem nonempty_homologyEquiv (i : ℤ) :
    Nonempty ((Comod.forget k H).obj (M.toCochain.homology i) ≃ₗ[k] M.degreePart (-i)) := by
  let F := ((Comod.forget k H).mapHomologicalComplex (ComplexShape.up ℤ)).obj M.toCochain
  let v : F.cycles i →ₗ[k] M.toComod.carrier :=
    (M.deg (-i)).subtype ∘ₗ ((F.iCycles i).hom : F.cycles i →ₗ[k] M.deg (-i))
  have hv : ∀ z, v z = M.toCochainVal i ((F.iCycles i).hom z) := fun _ => rfl
  let w : F.cycles i →ₗ[k] LinearMap.ker M.diff := v.codRestrict _ fun z => LinearMap.mem_ker.2 <| by
    exact (M.toCochainVal_d i _).symm.trans (congrArg (M.toCochainVal (i + 1))
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (F.iCycles_d i (i + 1))) z))
  let ρ : F.cycles i →ₗ[k] M.totalCohomology := Submodule.mkQ _ ∘ₗ w
  have hd : ∀ y : F.X (i - 1),
      v ((F.toCycles (i - 1) i).hom y) = M.diff (M.toCochainVal (i - 1) y) := by
    intro y
    rw [hv, show (F.iCycles i).hom ((F.toCycles (i - 1) i).hom y) = (F.d (i - 1) i).hom y from
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (F.toCycles_i (i - 1) i)) y]
    exact M.toCochainVal_d_pred i y
  have hinj : Function.Injective v :=
    Subtype.val_injective.comp ((ModuleCat.mono_iff_injective (F.iCycles i)).1 inferInstance)
  have hker : LinearMap.ker ρ = LinearMap.ker (F.homologyπ i).hom := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change v z ∈ LinearMap.range M.diff ↔ _
    constructor
    · intro h
      obtain ⟨y, hy, e⟩ := M.exists_diff_eq (n := -i) (Subtype.prop _) h
      let y' : F.X (i - 1) :=
        (⟨y, (congrArg M.deg (by omega : -(i - 1) = -i + 1)).ge hy⟩ : M.deg (-(i - 1)))
      rw [show z = (F.toCycles (i - 1) i).hom y' from hinj (e.symm.trans (hd y').symm)]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (F.toCycles_comp_homologyπ (i - 1) i)) y'
    · intro h
      obtain ⟨y, rfl⟩ := CochainComplex.exists_toCycles_eq i z h
      exact ⟨_, (hd y).symm⟩
  have hrange : LinearMap.range ρ = M.degreePart (-i) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨w z, show v z ∈ M.deg (-i) from Subtype.prop _, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ := CochainComplex.exists_iCycles_eq (K := F) i (⟨x.1, hx⟩ : M.deg (-i))
        (Subtype.ext ((M.toCochainVal_d i _).trans (LinearMap.mem_ker.1 x.2)))
      exact ⟨z, congrArg (Submodule.mkQ _) (Subtype.ext (congrArg (M.toCochainVal i) hz))⟩
  exact ⟨((((Comod.forget k H).mapHomologicalComplexHomologyIso i).app M.toCochain).symm).toLinearEquiv ≪≫ₗ
    (LinearMap.quotKerEquivOfSurjective _
      ((ModuleCat.epi_iff_surjective (F.homologyπ i)).1 inferInstance)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ ρ.quotKerEquivRange ≪≫ₗ
    LinearEquiv.ofEq _ _ hrange⟩

/-- A complex of comodules has finite total cohomology exactly when its cochain complex has
finitely many non-zero cohomology comodules, all of finite dimension. -/
theorem hasFiniteTotalCohomology_iff :
    M.HasFiniteTotalCohomology ↔
      {i | ¬ IsZero (M.toCochain.homology i)}.Finite ∧
        ∀ i, Module.Finite k ((Comod.forget k H).obj (M.toCochain.homology i)) := by
  have hzero : ∀ i, IsZero (M.toCochain.homology i) ↔ M.degreePart (-i) = ⊥ := fun i => by
    obtain ⟨e⟩ := M.nonempty_homologyEquiv i
    rw [← Submodule.subsingleton_iff_eq_bot, ← e.toEquiv.subsingleton_congr,
      ← ModuleCat.isZero_iff_subsingleton]
    exact ⟨fun h => (Comod.forget k H).map_isZero h, fun h => (IsZero.iff_id_eq_zero _).2
      ((Comod.forget k H).map_injective (h.eq_of_src _ _))⟩
  constructor
  · intro h
    have : Module.Finite k M.totalCohomology := h
    refine ⟨((Submodule.finite_ne_bot_of_iSupIndep M.iSupIndep_degreePart).preimage
      (neg_injective.injOn)).subset fun i hi => fun h0 => hi ((hzero i).2 h0), fun i => ?_⟩
    obtain ⟨e⟩ := M.nonempty_homologyEquiv i
    exact Module.Finite.equiv e.symm
  · rintro ⟨hfin, hdim⟩
    have htop : ⨆ n, M.degreePart n = ⨆ n ∈ hfin.toFinset.image Neg.neg, M.degreePart n := by
      refine le_antisymm (iSup_le fun n => ?_) (iSup₂_le fun n _ => le_iSup M.degreePart n)
      by_cases hn : M.degreePart n = ⊥
      · exact hn ▸ bot_le
      · refine le_iSup₂_of_le n (Finset.mem_image.2 ⟨-n, hfin.mem_toFinset.2 ?_, neg_neg n⟩) le_rfl
        exact fun h => hn (neg_neg n ▸ (hzero (-n)).1 h)
    have hfg : (⊤ : Submodule k M.totalCohomology).FG := by
      rw [← M.iSup_degreePart, htop]
      refine Submodule.fg_biSup _ _ fun n hn => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨e⟩ := M.nonempty_homologyEquiv i
      have := hdim i
      exact Module.Finite.iff_fg.1 (Module.Finite.equiv e)
    exact (⟨hfg⟩ : Module.Finite k M.totalCohomology)

end DerivedGeometry.ComoduleComplex
