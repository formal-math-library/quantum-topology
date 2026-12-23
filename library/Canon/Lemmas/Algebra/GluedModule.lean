import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Glued modules

Let `g` be a finite family of elements of a ring, and let `N J` be modules for the nonempty sets `J`
of indices, with restrictions to larger sets that are localizations at the product of the larger
set: a quasi-coherent module on the union of the basic open sets of `g`, given by its sections over
the intersections.  The families of elements of the `N {i}` that agree over the intersections of two
of the open sets form a module over the ring, the sections over the union.  Its localization at the
product of `J` is `N J` (`GluedModule.IsSystem.isLocalizedModule_toLocal`).

## Main definitions

* `GluedModule.IsSystem g ρ`: the restrictions compose and are localizations.
* `GluedModule.sections ρ`: the sections over the union.
-/

open Finset

variable {R : Type*} [CommRing R] {ι : Type*}

namespace GluedModule

/-- The intersections of basic open sets: the nonempty finite sets of indices. -/
abbrev Index (ι : Type*) : Type _ :=
  {J : Finset ι // J.Nonempty}

/-- One basic open set. -/
abbrev Index.single (i : ι) : Index ι :=
  ⟨{i}, singleton_nonempty i⟩

variable [DecidableEq ι]

/-- The intersection with one more basic open set. -/
abbrev Index.insert (J : Index ι) (i : ι) : Index ι :=
  ⟨Insert.insert i J.1, insert_nonempty i J.1⟩

variable {g : ι → R} {N : Index ι → Type*} [∀ J, AddCommGroup (N J)] [∀ J, Module R (N J)]
  {ρ : ∀ ⦃I J : Index ι⦄, I ≤ J → N I →ₗ[R] N J}

omit [DecidableEq ι] in
variable (g ρ) in
/-- The modules `N J` are the sections over the intersections of the basic open sets of `g`: the
restrictions compose and are localizations. -/
structure IsSystem : Prop where
  comp : ∀ {I J K : Index ι} (hIJ : I ≤ J) (hJK : J ≤ K) x, ρ hJK (ρ hIJ x) = ρ (hIJ.trans hJK) x
  isLocalizedModule : ∀ {I J : Index ι} (h : I ≤ J),
    IsLocalizedModule (Submonoid.powers (∏ j ∈ J.1, g j)) (ρ h)

variable (ρ) in
/-- The sections over the union: the families of sections over the basic open sets that agree over
the intersections of two. -/
def sections : Submodule R (∀ i, N (.single i)) where
  carrier := {x | ∀ i j (K : Index ι) (hi : .single i ≤ K) (hj : .single j ≤ K),
    ρ hi (x i) = ρ hj (x j)}
  add_mem' hx hy i j K hi hj := by
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add, hx i j K hi hj, hy i j K hi hj]
  zero_mem' i j K hi hj := by rw [Pi.zero_apply, Pi.zero_apply, map_zero, map_zero]
  smul_mem' c x hx i j K hi hj := by
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, hx i j K hi hj]

variable (ρ) in
/-- The restriction of the sections over the union to the intersection `J`, through the member `i`
of `J`. -/
def toLocal {i : ι} {J : Index ι} (hi : .single i ≤ J) : sections ρ →ₗ[R] N J :=
  ρ hi ∘ₗ LinearMap.proj i ∘ₗ (sections ρ).subtype

variable {N' : Index ι → Type*} [∀ J, AddCommGroup (N' J)] [∀ J, Module R (N' J)]
  {ρ' : ∀ ⦃I J : Index ι⦄, I ≤ J → N' I →ₗ[R] N' J}

/-- Maps of the sections over the intersections that commute with the restrictions give a map of the
sections over the union. -/
def map (f : ∀ J, N J →ₗ[R] N' J) (hf : ∀ ⦃I J⦄ (h : I ≤ J) x, f J (ρ h x) = ρ' h (f I x)) :
    sections ρ →ₗ[R] sections ρ' :=
  (LinearMap.pi fun i => f _ ∘ₗ LinearMap.proj i).restrict fun x hx i j K hi hj =>
    (hf hi (x i)).symm.trans ((congrArg (f K) (hx i j K hi hj)).trans (hf hj (x j)))

namespace IsSystem

variable (h : IsSystem g ρ) {I J : Index ι} {i : ι}
include h

omit [DecidableEq ι] in
/-- The products of members of `J` act bijectively on the sections over the intersection `J`. -/
theorem bijective_smul (hIJ : I ≤ J) (k : ℕ) :
    Function.Bijective fun x : N J => (∏ j ∈ I.1, g j) ^ k • x := by
  classical
  have := h.isLocalizedModule (le_refl J)
  have hu := IsLocalizedModule.map_units (ρ (le_refl J))
    (⟨∏ j ∈ J.1, g j, Submonoid.mem_powers _⟩ : Submonoid.powers (∏ j ∈ J.1, g j))
  rw [← prod_sdiff (show I.1 ⊆ J.1 from hIJ), map_mul] at hu
  have := ((Algebra.commute_algebraMap_left _ _).isUnit_mul_iff.1 hu).2.pow k
  rw [← map_pow] at this
  exact (Module.End.isUnit_iff _).1 this

omit [DecidableEq ι] in
/-- The restriction from an intersection to itself is the identity. -/
theorem restrict_self (x : N J) : ρ (le_refl J) x = x := by
  have := h.isLocalizedModule (le_refl J)
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers (∏ j ∈ J.1, g j))
    (h.comp (le_refl J) (le_refl J) x)
  exact IsLocalizedModule.smul_injective (ρ (le_refl J)) c hc

/-- A section over an intersection that vanishes over a further basic open set is killed by a power
of its function. -/
theorem exists_pow_smul_eq_zero {x : N J} (hJ : J ≤ J.insert i) (hx : ρ hJ x = 0) :
    ∃ k, g i ^ k • x = 0 := by
  have := h.isLocalizedModule hJ
  obtain ⟨⟨_, k, rfl⟩, hc⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers (∏ j ∈ insert i J.1, g j)) _).1 hx
  have hc : (∏ j ∈ insert i J.1, g j) ^ k • x = 0 := hc
  refine ⟨k, (h.bijective_smul (le_refl J) k).1 ?_⟩
  by_cases hi : i ∈ J.1
  · rw [insert_eq_of_mem hi] at hc
    simp only [smul_zero]
    rw [smul_comm, hc, smul_zero]
  · rw [prod_insert hi, mul_pow, mul_comm, mul_smul] at hc
    simpa using hc

/-- A section over a smaller intersection extends up to a power of the further function. -/
theorem exists_pow_smul_eq (hJ : J ≤ J.insert i) (x : N (J.insert i)) :
    ∃ k y, ρ hJ y = g i ^ k • x := by
  have := h.isLocalizedModule hJ
  obtain ⟨⟨y, _, k, rfl⟩, hy⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (∏ j ∈ insert i J.1, g j)) (ρ hJ) x
  have hy : (∏ j ∈ insert i J.1, g j) ^ k • x = ρ hJ y := hy
  obtain ⟨z, rfl⟩ := (h.bijective_smul (le_refl J) k).2 y
  have hP := h.bijective_smul hJ k
  by_cases hi : i ∈ J.1
  · refine ⟨0, z, hP.1 ?_⟩
    rw [prod_congr (insert_eq_of_mem hi) fun _ _ => rfl, map_smul] at hy
    exact hy.symm.trans (by rw [pow_zero, one_smul])
  · refine ⟨k, z, hP.1 ?_⟩
    rw [prod_insert hi, mul_pow, mul_comm, mul_smul, map_smul] at hy
    exact hy.symm

variable [Finite ι]

omit [DecidableEq ι] in
/-- A section over the union that vanishes on a basic open set is killed by a power of its
function. -/
theorem exists_pow_smul_eq_zero_of_apply {x : sections ρ} (hx : x.1 i = 0) :
    ∃ k, g i ^ k • x = 0 := by
  classical
  have := Fintype.ofFinite ι
  have hk : ∀ j, ∃ k, g i ^ k • x.1 j = 0 := fun j =>
    h.exists_pow_smul_eq_zero (subset_insert i {j}) (by
      rw [x.2 j i _ _ (singleton_subset_iff.2 (mem_insert_self i {j})), hx, map_zero])
  choose k hk using hk
  refine ⟨univ.sup k, Subtype.ext (funext fun j => ?_)⟩
  change g i ^ univ.sup k • x.1 j = 0
  rw [← Nat.sub_add_cancel (le_sup (f := k) (mem_univ j)), pow_add, mul_smul, hk, smul_zero]

omit [DecidableEq ι] in
/-- A section over a basic open set extends to the union up to a power of its function. -/
theorem exists_apply_eq_pow_smul (m : N (.single i)) :
    ∃ k, ∃ x : sections ρ, x.1 i = g i ^ k • m := by
  classical
  have := Fintype.ofFinite ι
  have hi : ∀ j, Index.single i ≤ (Index.single j).insert i := fun j =>
    singleton_subset_iff.2 (mem_insert_self i {j})
  have hj : ∀ j, Index.single j ≤ (Index.single j).insert i := fun j => subset_insert i {j}
  choose k y hy using fun j => h.exists_pow_smul_eq (hj j) (ρ (hi j) m)
  obtain ⟨c, z, hz⟩ : ∃ c, ∃ z : ∀ j, N (.single j),
      ∀ j, ρ (hj j) (z j) = g i ^ c • ρ (hi j) m :=
    ⟨univ.sup k, fun j => g i ^ (univ.sup k - k j) • y j, fun j => by
      rw [map_smul, hy, smul_smul, ← pow_add, Nat.sub_add_cancel (le_sup (f := k) (mem_univ j))]⟩
  have hz' : ∀ {j} {K : Index ι} (hjK : .single j ≤ K) (hiK : .single i ≤ K),
      ρ hjK (z j) = g i ^ c • ρ hiK m := fun {j K} hjK hiK => by
    have hK : (Index.single j).insert i ≤ K := insert_subset (singleton_subset_iff.1 hiK) hjK
    rw [← h.comp (hj j) hK, hz, map_smul, h.comp _ hK]
  have hl : ∀ p : ι × ι × Index ι, ∃ l, ∀ (h₁ : .single p.1 ≤ p.2.2) (h₂ : .single p.2.1 ≤ p.2.2),
      g i ^ l • (ρ h₁ (z p.1) - ρ h₂ (z p.2.1)) = 0 := fun p => by
    by_cases hp : Index.single p.1 ≤ p.2.2 ∧ Index.single p.2.1 ≤ p.2.2
    · obtain ⟨l, hl⟩ := h.exists_pow_smul_eq_zero (i := i) (subset_insert i p.2.2.1)
        (x := ρ hp.1 (z p.1) - ρ hp.2 (z p.2.1)) (by
          have := singleton_subset_iff.2 (mem_insert_self i p.2.2.1)
          rw [map_sub, h.comp, h.comp, hz' _ this, hz' _ this, sub_self])
      exact ⟨l, fun _ _ => hl⟩
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hp⟩
  choose l hl using hl
  have := Fintype.ofFinite (Index ι)
  refine ⟨univ.sup l + c, ⟨fun j => g i ^ univ.sup l • z j, fun j j' K h₁ h₂ => sub_eq_zero.1 ?_⟩,
    ?_⟩
  · rw [map_smul, map_smul, ← smul_sub,
      ← Nat.sub_add_cancel (le_sup (f := l) (mem_univ (j, j', K))), pow_add, mul_smul, hl,
      smul_zero]
  · rw [pow_add, mul_smul]
    refine congrArg _ ?_
    rw [← h.restrict_self (z i), hz' _ (le_refl _), h.restrict_self]

omit [DecidableEq ι] in
/-- **Gluing**: the localization of the sections over the union at the product of a nonempty set is
the module of sections over the intersection. -/
theorem isLocalizedModule_toLocal (hi : .single i ≤ J) :
    IsLocalizedModule (Submonoid.powers (∏ j ∈ J.1, g j)) (toLocal ρ hi) := by
  classical
  have := h.isLocalizedModule hi
  have hg : ∀ c, ∃ d, d * g i ^ c = (∏ j ∈ J.1, g j) ^ c := fun c =>
    ⟨(∏ j ∈ J.1.erase i, g j) ^ c, by
      rw [← mul_pow, prod_erase_mul _ _ (singleton_subset_iff.1 hi)]⟩
  refine ⟨IsLocalizedModule.map_units (ρ hi), fun y => ?_, fun {x y} hxy => ?_⟩
  · obtain ⟨⟨m, _, k, rfl⟩, hm⟩ :=
      IsLocalizedModule.surj (Submonoid.powers (∏ j ∈ J.1, g j)) (ρ hi) y
    obtain ⟨c, x, hx⟩ := h.exists_apply_eq_pow_smul m
    obtain ⟨d, hd⟩ := hg c
    refine ⟨⟨d • x, _, c + k, rfl⟩, ?_⟩
    have hm : (∏ j ∈ J.1, g j) ^ k • y = ρ hi m := hm
    change (∏ j ∈ J.1, g j) ^ (c + k) • y = ρ hi (d • x.1 i)
    rw [hx, smul_smul, hd, map_smul, ← hm, pow_add, mul_smul]
  · obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      IsLocalizedModule.exists_of_eq (S := Submonoid.powers (∏ j ∈ J.1, g j))
        (show ρ hi (x.1 i) = ρ hi (y.1 i) from hxy)
    have hk : (∏ j ∈ J.1, g j) ^ k • x.1 i = (∏ j ∈ J.1, g j) ^ k • y.1 i := hk
    obtain ⟨c, hc⟩ := h.exists_pow_smul_eq_zero_of_apply (i := i)
      (x := (∏ j ∈ J.1, g j) ^ k • (x - y)) ((smul_sub _ _ _).trans (sub_eq_zero.2 hk))
    obtain ⟨d, hd⟩ := hg c
    refine ⟨⟨_, c + k, rfl⟩, sub_eq_zero.1 ?_⟩
    refine (smul_sub ((∏ j ∈ J.1, g j) ^ (c + k)) x y).symm.trans ?_
    rw [pow_add, mul_smul, ← hd, mul_smul, hc, smul_zero]

end IsSystem

end GluedModule
