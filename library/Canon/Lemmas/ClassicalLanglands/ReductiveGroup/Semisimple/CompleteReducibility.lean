/-
Complete reducibility for connected reductive groups in characteristic zero.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Jordan
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.UnipotentRadical
import Canon.Lemmas.Lie.ReductiveDecomposition
import Mathlib.Algebra.Lie.LieTheorem

/-!
# Connected reductive groups are linearly reductive

Let `G` be a connected reductive group over an algebraically closed field of characteristic zero.
By Lie's theorem the radical of its Lie algebra acts by scalars on each simple comodule, so it is
central, as simple comodules are jointly faithful. For the same reason the nilpotent part of a
central element vanishes. Weyl's theorem for the derived algebra then gives every stable
subspace a stable complement.

## Main results

* `HopfAlgebra.IsReductive.radical_eq_center`: the Lie algebra is reductive.
* `HopfAlgebra.IsReductive.semisimplePart_eq_self`: the centre acts semisimply.
* `HopfAlgebra.IsReductive.isActSemisimple`: every comodule is semisimple.
-/

noncomputable section

open Coalgebra TensorProduct WithConv CategoryTheory

universe u v

namespace FDComod

open HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- A comodule as a module over the Lie algebra. -/
abbrev lieActionLieRingModule (M : FDComod k H) : LieRingModule (PointDerivation k H) M :=
  LieRingModule.compLieHom M (lieAction M)

/-- The action of the Lie algebra on a comodule is linear. -/
theorem lieActionLieModule (M : FDComod k H) :
    @LieModule k (PointDerivation k H) M _ _ _ _ _ (lieActionLieRingModule M) :=
  LieModule.compLieHom M (lieAction M)

end FDComod

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule
  FDComod.actModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type v} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- The radical of the Lie algebra acts by scalars on a simple comodule. -/
theorem exists_forall_lieAction_eq_smul (Z : FDComod k H) [Simple Z] :
    ∃ χ : LieAlgebra.radical k (PointDerivation k H) → k,
      ∀ r (z : Z), FDComod.lieAction Z r.1 z = χ r • z := by
  have : Nontrivial Z :=
    Module.nontrivial_of_finrank_pos (R := k) (Nat.pos_of_ne_zero (FDComod.finrank_ne_zero_of_simple Z))
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable k
    (LieAlgebra.radical k (PointDerivation k H)) Z
  let W : LieSubmodule k (PointDerivation k H) Z :=
    LieModule.weightSpaceOfIsLieTower k Z (χ : LieAlgebra.radical k (PointDerivation k H) → k)
  rcases FDComod.eq_bot_or_eq_top_of_simple Z W.toSubmodule (fun φ w hw ↦
    FDComod.act_mem_of_forall_lieAction (W := W.toSubmodule) (fun ξ x hx ↦ W.lie_mem (x := ξ) hx) φ hw)
    with h | h
  · obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (0 : LieModule.weightSpace Z
      (χ : LieAlgebra.radical k (PointDerivation k H) → k))
    refine absurd (Subtype.ext ?_) hne
    have hx' : x ∈ W.toSubmodule := hx
    rw [h, Submodule.mem_bot] at hx'
    exact hx'
  · refine ⟨χ, fun r z ↦ ?_⟩
    have hz : z ∈ W.toSubmodule := h ▸ trivial
    exact (LieModule.mem_weightSpace _ z).1 hz r

variable (hH : IsReductive k H)

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
include hH in
/-- An element of the Lie algebra that kills every simple comodule is zero. -/
theorem IsReductive.eq_zero_of_forall_simple {ξ : PointDerivation k H}
    (h : ∀ Z : FDComod k H, Simple Z → FDComod.lieAction Z ξ = 0) : ξ = 0 := by
  rw [← Submodule.mem_bot k, ← hH.simpleKer_eq_bot]
  exact mem_simpleKer.2 h

include hH in
/-- The Lie algebra of a connected reductive group is reductive: its radical is its centre. -/
theorem IsReductive.radical_eq_center :
    LieAlgebra.radical k (PointDerivation k H) = LieAlgebra.center k (PointDerivation k H) := by
  refine le_antisymm (fun r hr ↦ ?_) ((LieAlgebra.LieIdeal.solvable_iff_le_radical k _ _).1 inferInstance)
  refine (LieModule.mem_maxTrivSubmodule k _ _ r).2 fun x ↦ hH.eq_zero_of_forall_simple
    fun Z hZ ↦ ?_
  obtain ⟨χ, hχ⟩ := exists_forall_lieAction_eq_smul Z
  refine LinearMap.ext fun z ↦ ?_
  rw [LieHom.map_lie, Ring.lie_def]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, hχ ⟨r, hr⟩, map_smul, LinearMap.zero_apply,
    sub_self]

include hH in
/-- A central element acts on a simple comodule by a scalar. -/
theorem IsReductive.exists_lieAction_eq_smul_of_mem_center {c : PointDerivation k H}
    (hc : c ∈ LieAlgebra.center k (PointDerivation k H)) (Z : FDComod k H) [Simple Z] :
    ∃ a : k, ∀ z : Z, FDComod.lieAction Z c z = a • z := by
  obtain ⟨χ, hχ⟩ := exists_forall_lieAction_eq_smul Z
  exact ⟨χ ⟨c, hH.radical_eq_center ▸ hc⟩, fun z ↦ hχ ⟨c, hH.radical_eq_center ▸ hc⟩ z⟩

include hH in
/-- A central element of the Lie algebra is its own semisimple part. -/
theorem IsReductive.semisimplePart_eq_self {c : PointDerivation k H}
    (hc : c ∈ LieAlgebra.center k (PointDerivation k H)) : c.semisimplePart = c := by
  refine sub_eq_zero.1 (hH.eq_zero_of_forall_simple fun Z hZ ↦ ?_)
  obtain ⟨a, ha⟩ := hH.exists_lieAction_eq_smul_of_mem_center hc Z
  refine LinearMap.ext fun z ↦ ?_
  have hz : z ∈ Module.End.maxGenEigenspace (FDComod.lieAction Z c) a :=
    (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [ha]⟩
  rw [map_sub, LinearMap.sub_apply, FDComod.lieAction_semisimplePart_apply Z c hz, ha, sub_self,
    LinearMap.zero_apply]

include hH in
/-- A comodule on which the centre of the Lie algebra acts by scalars is semisimple. -/
theorem IsReductive.isActSemisimple_of_center (M : FDComod k H)
    (hM : ∀ c ∈ LieAlgebra.center k (PointDerivation k H), ∃ a : k,
      ∀ v : M, FDComod.lieAction M c v = a • v) : FDComod.IsActSemisimple M := by
  intro W hW
  let d := LieAlgebra.derivedSeries k (PointDerivation k H) 1
  have : LieAlgebra.HasTrivialRadical k d :=
    LieAlgebra.hasTrivialRadical_derivedSeries_of_radical_eq_center hH.radical_eq_center
  have hcompl := LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center hH.radical_eq_center
  let Wd : LieSubmodule k d M :=
    { W with lie_mem := fun {x v} hv ↦ hW (PointDerivation.toForm k H x.1) v hv }
  obtain ⟨W', hW'⟩ := LieAlgebra.IsKilling.exists_isCompl_lieSubmodule k d Wd
  refine ⟨W'.toSubmodule, (LieSubmodule.isCompl_toSubmodule).2 hW', fun φ w hw ↦
    FDComod.act_mem_of_forall_lieAction (M := M) (fun ξ v hv ↦ ?_) φ hw⟩
  obtain ⟨c, hc, x, hx, rfl⟩ := (LieSubmodule.mem_sup _ _ ξ).1
    (hcompl.sup_eq_top ▸ LieSubmodule.mem_top ξ)
  obtain ⟨a, ha⟩ := hM c hc
  rw [map_add, LinearMap.add_apply, ha]
  exact add_mem (W'.smul_mem a hv) (W'.lie_mem (x := ⟨x, hx⟩) hv)

include hH in
/-- **Complete reducibility.** Every finite-dimensional comodule over a connected reductive
group in characteristic zero is semisimple. -/
theorem IsReductive.isActSemisimple (M : FDComod k H) : FDComod.IsActSemisimple M := by
  induction hn : Module.finrank k M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases hM : ∀ c ∈ LieAlgebra.center k (PointDerivation k H), ∃ a : k,
        ∀ v : M, FDComod.lieAction M c v = a • v
    · exact hH.isActSemisimple_of_center M hM
    push Not at hM
    obtain ⟨c, hc, hne⟩ := hM
    have hss : ∀ a, ∀ v ∈ Module.End.maxGenEigenspace (FDComod.lieAction M c) a,
        FDComod.lieAction M c v = a • v := fun a v hv ↦ by
      have h := FDComod.lieAction_semisimplePart_apply M c hv
      rwa [hH.semisimplePart_eq_self hc] at h
    have hst : ∀ a (φ : H →ₗ[k] k), ∀ v ∈ Module.End.maxGenEigenspace (FDComod.lieAction M c) a,
        FDComod.act φ M v ∈ Module.End.maxGenEigenspace (FDComod.lieAction M c) a :=
      fun a φ v hv ↦ FDComod.act_mem_of_forall_lieAction (M := M) (fun ξ ↦
        Module.End.mapsTo_maxGenEigenspace_of_comm (commute_iff_lie_eq.2 (by
          rw [← LieHom.map_lie, ← lie_skew, (LieModule.mem_maxTrivSubmodule k _ _ c).1 hc ξ,
            neg_zero, map_zero])) a) φ hv
    rw [← FDComod.isSemisimpleModule_iff_isActSemisimple]
    let U : k → Submodule (FreeAlgebra k (H →ₗ[k] k)) M :=
      fun a ↦ FDComod.actSubmodule M _ (hst a)
    refine isSemisimpleModule_of_isSemisimpleModule_submodule' (p := U) (fun a ↦ ?_) ?_
    · have hlt : Module.finrank k
          (Module.End.maxGenEigenspace (FDComod.lieAction M c) a) < n := by
        rw [← hn]
        refine Submodule.finrank_lt (lt_top_iff_ne_top.2 fun htop ↦ ?_).ne
        obtain ⟨v, hv⟩ := hne a
        exact hv (hss a v (htop ▸ trivial))
      have h := (FDComod.isSemisimpleModule_iff_isActSemisimple _).2
        (ih _ hlt (FDComod.ofStable M _ (hst a)) rfl)
      let ι := FDComod.actLinearMapOfHom (FDComod.ofStableι M _ (hst a))
      have hr : LinearMap.range ι = U a := by
        ext v
        exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩
      rw [← hr]
      exact IsSemisimpleModule.range ι
    · refine (Submodule.restrictScalars_eq_top_iff k _ _).1 (eq_top_iff.2 ?_)
      rw [← Module.End.iSup_maxGenEigenspace_eq_top (FDComod.lieAction M c)]
      exact iSup_le fun a v hv ↦ (le_iSup U a : _) hv

end HopfAlgebra
