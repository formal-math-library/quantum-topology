import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Spectrum.Maximal.Basic

/-!
# Finite dimensional modules and their localisations

A module over an algebra `D` which is finite dimensional over the base field is the product of its
localisations at the maximal ideals of `D`. The dimension of a module over a local algebra is its
length times the degree of the residue field.

## Main results

* `Module.finrank_eq_finsum_of_isLocalizedModule`.
* `Module.finrank_eq_length_mul_finrank_residueField`.
-/

open Module Function

variable {K : Type*} [Field K]

namespace Module

section Localization

variable {D : Type*} [CommRing D] [Algebra K D] {Q : Type*} [AddCommGroup Q] [Module D Q]
  [Module K Q]

variable (K D Q) in
include K in
/-- The support of a finite dimensional module is finite. -/
theorem finite_setOf_annihilator_le [IsScalarTower K D Q] [Module.Finite K Q] :
    {m : MaximalSpectrum D | annihilator D Q ≤ m.asIdeal}.Finite := by
  let act : D →ₗ[K] Module.End K Q := (Algebra.lsmul K K Q).toLinearMap
  let g : (D ⧸ annihilator D Q) →ₗ[K] Module.End K Q :=
    (((annihilator D Q).restrictScalars K).liftQ act fun a ha ↦
      LinearMap.ext fun x ↦ Module.mem_annihilator.1 ha x).comp
      (Submodule.Quotient.restrictScalarsEquiv K (annihilator D Q)).symm.toLinearMap
  have hg : Injective g := (injective_iff_map_eq_zero g).2 fun z hz ↦ by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Module.mem_annihilator.2 fun x ↦ LinearMap.congr_fun hz x)
  have : Module.Finite K (D ⧸ annihilator D Q) := Module.Finite.of_injective g hg
  have : IsArtinianRing (D ⧸ annihilator D Q) := IsArtinianRing.of_finite K _
  refine (((IsArtinianRing.setOfPred_isMaximal_finite (D ⧸ annihilator D Q)).image
    (Ideal.comap (Ideal.Quotient.mk _))).preimage
      fun m _ m' _ h ↦ MaximalSpectrum.ext h).subset fun m (hm : annihilator D Q ≤ m.asIdeal) ↦ ?_
  have hcomap : Ideal.comap (Ideal.Quotient.mk (annihilator D Q))
      (m.asIdeal.map (Ideal.Quotient.mk _)) = m.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 hm]
  refine ⟨_, (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    m.isMaximal).resolve_left fun h ↦ m.isMaximal.ne_top ?_, hcomap⟩
  rw [← hcomap, h, Ideal.comap_top]

variable [IsScalarTower K D Q] [Module.Finite K Q]

section One

variable (𝔪 : Ideal D) [𝔪.IsPrime] {P : Type*} [AddCommGroup P] [Module D P] [Module K P]
  [IsScalarTower K D P] (f : Q →ₗ[D] P) [IsLocalizedModule 𝔪.primeCompl f]

variable (K) in
include K f 𝔪 in
/-- A finite dimensional module maps onto its localisations. -/
theorem surjective_of_isLocalizedModule : Surjective f := fun y ↦ by
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj 𝔪.primeCompl f y
  have : Module.Finite K (LinearMap.range (f.restrictScalars K)) := inferInstance
  have hu := (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units f s)
  let T : LinearMap.range (f.restrictScalars K) →ₗ[K] LinearMap.range (f.restrictScalars K) :=
    (DistribSMul.toLinearMap K P (s : D)).restrict fun _ ⟨z, hz⟩ ↦
      ⟨(s : D) • z, by simpa using congrArg ((s : D) • ·) hz⟩
  have hT : Injective T := fun a b h ↦ Subtype.ext (hu.1 (congrArg Subtype.val h))
  obtain ⟨⟨z, w, rfl⟩, hz⟩ := LinearMap.injective_iff_surjective.1 hT ⟨f x, x, rfl⟩
  exact ⟨w, hu.1 ((congrArg Subtype.val hz).trans hs.symm)⟩

variable (K) in
include K f in
/-- The annihilator of the localisation at a maximal ideal lies in no other maximal ideal. -/
theorem eq_of_annihilator_le [𝔪.IsMaximal] {𝔫 : Ideal D} [𝔫.IsMaximal]
    (h : annihilator D P ≤ 𝔫) : 𝔫 = 𝔪 := by
  by_contra hne
  obtain ⟨s, hs, hsm⟩ := Set.not_subset.1 fun hle : 𝔫 ≤ 𝔪 ↦
    hne (Ideal.IsMaximal.eq_of_le ‹_› (Ideal.IsPrime.ne_top ‹_›) hle)
  have : Module.Finite D Q := Module.Finite.of_restrictScalars_finite K D Q
  have : Module.Finite D P :=
    Module.Finite.of_surjective f (surjective_of_isLocalizedModule K 𝔪 f)
  have hu := (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units f (⟨s, hsm⟩ : 𝔪.primeCompl))
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔫
    (⊤ : Submodule D P) Module.Finite.fg_top fun x _ ↦ by
      obtain ⟨y, rfl⟩ := hu.2 x
      exact Submodule.smul_mem_smul hs trivial
  have hrn : r ∈ 𝔫 := h (Module.mem_annihilator.2 fun x ↦ hr0 x trivial)
  exact (Ideal.IsPrime.ne_top (inferInstance : 𝔫.IsPrime))
    ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem hrn hr))

omit [Module K P] [IsScalarTower K D P] [Algebra K D] [Module K Q] [IsScalarTower K D Q]
  [Module.Finite K Q] in
include f in
/-- Outside the support the localisation vanishes. -/
theorem subsingleton_of_not_annihilator_le (h : ¬ annihilator D Q ≤ 𝔪) : Subsingleton P := by
  obtain ⟨r, hr, hrm⟩ := Set.not_subset.1 h
  have hu := (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units f (⟨r, hrm⟩ : 𝔪.primeCompl))
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj 𝔪.primeCompl f y
  refine ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units f s)).1 ?_
  refine Eq.trans ?_ (smul_zero (s : D)).symm
  refine hs.trans (hu.1 ?_)
  change r • f x = r • (0 : P)
  rw [← map_smul, Module.mem_annihilator.1 hr x, map_zero, smul_zero]

end One

variable {P : MaximalSpectrum D → Type*} [∀ m, AddCommGroup (P m)] [∀ m, Module D (P m)]
  [∀ m, Module K (P m)] [∀ m, IsScalarTower K D (P m)] (f : ∀ m, Q →ₗ[D] P m)
  [∀ m, IsLocalizedModule m.asIdeal.primeCompl (f m)]

include f in
omit [∀ m, IsScalarTower K D (P m)] in
/-- Only finitely many localisations of a finite dimensional module are non-zero. -/
theorem finite_support_finrank : (support fun m ↦ finrank K (P m)).Finite :=
  (finite_setOf_annihilator_le K D Q).subset fun m hm ↦ by
    by_contra h
    have := subsingleton_of_not_annihilator_le m.asIdeal (f m) h
    exact hm finrank_zero_of_subsingleton

include f in
/-- The dimension of a module is the sum of those of its localisations at maximal ideals. -/
theorem finrank_eq_finsum_of_isLocalizedModule : finrank K Q = ∑ᶠ m, finrank K (P m) := by
  classical
  set S := (finite_setOf_annihilator_le K D Q).toFinset with hS
  have hmem : ∀ {m}, m ∈ S ↔ annihilator D Q ≤ m.asIdeal := by simp [hS]
  have hfin : ∀ m, Module.Finite K (P m) := fun m ↦
    Module.Finite.of_surjective ((f m).restrictScalars K)
      (surjective_of_isLocalizedModule K m.asIdeal (f m))
  let F : Q →ₗ[K] ∀ i : S, P i := LinearMap.pi fun i ↦ (f i).restrictScalars K
  have hinj : Injective F := (injective_iff_map_eq_zero F).2 fun x hx ↦ by
    by_contra hx0
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal (LinearMap.ker (LinearMap.toSpanSingleton D Q x))
      fun htop ↦ hx0 (by simpa using htop.ge (Submodule.mem_top (x := (1 : D))))
    have hmS : (⟨𝔪, h𝔪⟩ : MaximalSpectrum D) ∈ S := hmem.2 fun a ha ↦
      hle (by simpa using Module.mem_annihilator.1 ha x)
    let m : MaximalSpectrum D := ⟨𝔪, h𝔪⟩
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff m.asIdeal.primeCompl (f m)).1
      (congrFun hx ⟨m, hmS⟩)
    exact c.2 (hle (by simpa [Submonoid.smul_def] using hc))
  have hcop : Pairwise (IsCoprime on fun i : S ↦ annihilator D (P i)) := fun i j hij ↦ by
    rw [onFun, Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    obtain ⟨𝔫, h𝔫, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hij (Subtype.ext (MaximalSpectrum.ext
      ((eq_of_annihilator_le K _ (f i) (le_sup_left.trans hle)).symm.trans
        (eq_of_annihilator_le K _ (f j) (le_sup_right.trans hle)))))
  have hsurj : Surjective F := fun y ↦ by
    choose z hz using fun i : S ↦ surjective_of_isLocalizedModule K i.1.asIdeal (f i) (y i)
    choose e he using fun j : S ↦ Ideal.exists_forall_sub_mem_ideal hcop
      fun i ↦ if i = j then (1 : D) else 0
    refine ⟨∑ j, e j • z j, funext fun i ↦ ?_⟩
    have h0 : ∀ j, e j • f i (z j) = if i = j then f i (z j) else 0 := fun j ↦ by
      have := Module.mem_annihilator.1 (he j i) (f i (z j))
      rw [sub_smul, sub_eq_zero] at this
      simpa [ite_smul] using this
    simp [F, h0, hz]
  rw [(LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).finrank_eq, finrank_pi_fintype,
    finsum_eq_sum_of_support_subset _ (s := S) fun m hm ↦ ?_]
  · exact Finset.sum_coe_sort S fun m ↦ finrank K (P m)
  · by_contra h
    have := subsingleton_of_not_annihilator_le m.asIdeal (f m) (mt hmem.2 h)
    exact hm finrank_zero_of_subsingleton

end Localization

/-- Over a local algebra the dimension is the length times the degree of the residue field. -/
theorem finrank_eq_length_mul_finrank_residueField {B : Type*} [CommRing B] [IsLocalRing B]
    [Algebra K B] (P : Type*) [AddCommGroup P] [Module B P] [Module K P] [IsScalarTower K B P]
    [Module.Finite K P] :
    finrank K P = (length B P).toNat * finrank K (IsLocalRing.ResidueField B) := by
  have : IsLocalHom (algebraMap K B) := ⟨fun a ha ↦ isUnit_iff_ne_zero.2 fun h ↦
    ha.ne_zero (by rw [h, map_zero])⟩
  have h := congrArg ENat.toNat (IsLocalRing.length_restrictScalars K B P)
  rw [ENat.toNat_mul, ← Module.length_eq_of_surjective (R := IsLocalRing.ResidueField K)
    (M := IsLocalRing.ResidueField B) (S := K) IsLocalRing.residue_surjective,
    Module.length_eq_finrank, ENat.toNat_natCast] at h
  refine h.trans (congrArg _ ?_)
  rw [Module.length_eq_rank, Module.finrank, Cardinal.toNat_toENat]

end Module
