/-
Submodules of free modules over principal ideal domains are free.
-/
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Submodules of free modules over principal ideal domains

A submodule of a free module over a principal ideal domain is free, whatever the rank.  In a
well-ordered basis one chooses, for each index, an element of the submodule supported up to that
index whose last coefficient generates the ideal of all such coefficients; the nonzero ones form
a basis.

## Main results

* `Submodule.free_of_free_of_isPrincipalIdealRing`
* `LinearMap.exists_comp_subtype_eq_of_free`: a map on the kernel of a map into a free module
  extends to the whole module.
-/

open Finsupp

namespace Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

omit [IsPrincipalIdealRing R] in
/-- Vectors with nonzero entries at distinct indices and no entries above them are linearly
independent. -/
theorem linearIndependent_of_triangular {ι κ : Type*} [LinearOrder ι] (v : κ → ι →₀ R)
    (f : κ → ι) (hf : Function.Injective f) (hne : ∀ k, v k (f k) ≠ 0)
    (hzero : ∀ k l, f k < f l → v k (f l) = 0) : LinearIndependent R v := by
  classical
  refine linearIndependent_iff.2 fun l hl => ?_
  by_contra hl0
  obtain ⟨m, hm, hmax⟩ := l.support.exists_max_image f (support_nonempty_iff.2 hl0)
  have h := congrArg (fun w : ι →₀ R => w (f m)) hl
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_single m (fun k hk hkm => by
    rw [hzero k m (lt_of_le_of_ne (hmax k hk) fun e => hkm (hf e)), mul_zero])
    (fun h' => absurd hm h')] at h
  exact (mul_ne_zero (mem_support_iff.1 hm) (hne m)) h

/-- A submodule of the free module on a type is free. -/
theorem free_of_finsupp {ι : Type*} (N : Submodule R (ι →₀ R)) : Module.Free R N := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hwf : WellFounded ((· < ·) : ι → ι → Prop) := WellOrderingRel.isWellOrder.wf
  let I : ι → Ideal R := fun i => (N ⊓ supported R R (Set.Iic i)).map (lapply i)
  have hgen : ∀ i, ∃ y ∈ N ⊓ supported R R (Set.Iic i), y i = IsPrincipal.generator (I i) :=
    fun i => Submodule.mem_map.1 (IsPrincipal.generator_mem (I i))
  choose y hy hd using hgen
  let J := {i // IsPrincipal.generator (I i) ≠ 0}
  let b : J → N := fun j => ⟨y j, (hy j).1⟩
  have hzero : ∀ {i j}, i < j → y i j = 0 := fun {i j} hij => by
    by_contra h
    exact absurd ((mem_supported R _).1 (hy i).2 (mem_support_iff.2 h)) (not_le.2 hij)
  have hspan : ∀ i (z : ι →₀ R) (hz : z ∈ N), z ∈ supported R R (Set.Iic i) →
      (⟨z, hz⟩ : N) ∈ span R (Set.range b) := by
    intro i
    induction i using hwf.induction with
    | _ i ih =>
      intro z hz hzi
      obtain ⟨c, hc⟩ := (IsPrincipal.mem_iff_eq_smul_generator (I i)).1
        (Submodule.mem_map.2 ⟨z, ⟨hz, hzi⟩, rfl⟩)
      by_cases hw : z - c • y i = 0
      · rw [sub_eq_zero] at hw
        by_cases hi : IsPrincipal.generator (I i) = 0
        · by_cases hm : z = 0
          · subst hm
            exact Submodule.zero_mem _
          have hzi0 : z i = 0 := by
            rw [show z i = c • IsPrincipal.generator (I i) from hc, hi, smul_zero]
          have hmem := Finset.max'_mem z.support (support_nonempty_iff.2 hm)
          have hlt := lt_of_le_of_ne (Set.mem_Iic.1 ((mem_supported R z).1 hzi hmem)) fun h =>
            mem_support_iff.1 hmem ((congrArg z h).trans hzi0)
          exact ih _ hlt z hz ((mem_supported R z).2 fun k hk => Finset.le_max' _ k hk)
        · have : (⟨z, hz⟩ : N) = c • b ⟨i, hi⟩ := Subtype.ext hw
          rw [this]
          exact Submodule.smul_mem _ _ (subset_span ⟨_, rfl⟩)
      · set w := z - c • y i with hwdef
        have hwN : w ∈ N := N.sub_mem hz (N.smul_mem c (hy i).1)
        have hwi : w ∈ supported R R (Set.Iic i) :=
          Submodule.sub_mem _ hzi (Submodule.smul_mem _ c (hy i).2)
        have hw0 : w i = 0 := by
          rw [hwdef, Finsupp.sub_apply, Finsupp.smul_apply, hd, ← hc, lapply_apply, sub_self]
        have hmem := Finset.max'_mem w.support (support_nonempty_iff.2 hw)
        have hlt := lt_of_le_of_ne (Set.mem_Iic.1 ((mem_supported R w).1 hwi hmem)) fun h =>
          mem_support_iff.1 hmem ((congrArg w h).trans hw0)
        have h1 := ih _ hlt w hwN ((mem_supported R w).2 fun k hk => Finset.le_max' _ k hk)
        have h2 : (⟨z, hz⟩ : N) = ⟨w, hwN⟩ + c • ⟨y i, (hy i).1⟩ := Subtype.ext (by simp [hwdef])
        rw [h2]
        refine Submodule.add_mem _ h1 ?_
        by_cases hi : IsPrincipal.generator (I i) = 0
        · by_cases hy0 : y i = 0
          · rw [show (⟨y i, (hy i).1⟩ : N) = 0 from Subtype.ext hy0, smul_zero]
            exact Submodule.zero_mem _
          have hyi0 : y i i = 0 := (hd i).trans hi
          have hmem := Finset.max'_mem (y i).support (support_nonempty_iff.2 hy0)
          have hlt := lt_of_le_of_ne (Set.mem_Iic.1 ((mem_supported R _).1 (hy i).2 hmem)) fun h =>
            mem_support_iff.1 hmem ((congrArg (y i) h).trans hyi0)
          exact Submodule.smul_mem _ c
            (ih _ hlt _ (hy i).1 ((mem_supported R _).2 fun k hk => Finset.le_max' _ k hk))
        · exact Submodule.smul_mem _ c (subset_span ⟨⟨i, hi⟩, rfl⟩)
  refine Module.Free.of_basis (Module.Basis.mk (v := b) ?_ ?_)
  · refine LinearIndependent.of_comp N.subtype ?_
    exact linearIndependent_of_triangular (fun j : J => y j) (fun j => (j : ι))
      Subtype.val_injective (fun j => (hd j).symm ▸ j.2) fun j k h => hzero h
  · rintro ⟨z, hz⟩ -
    by_cases hz0 : z = 0
    · subst hz0
      exact Submodule.zero_mem _
    exact hspan (z.support.max' (support_nonempty_iff.2 hz0)) z hz
      ((mem_supported R z).2 fun k hk => Finset.le_max' _ k hk)

/-- **A submodule of a free module over a principal ideal domain is free.** -/
theorem free_of_free_of_isPrincipalIdealRing {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] (N : Submodule R M) : Module.Free R N :=
  have := free_of_finsupp (N.map (Module.Free.chooseBasis R M).repr.toLinearMap)
  Module.Free.of_equiv ((Module.Free.chooseBasis R M).repr.submoduleMap N).symm

end Submodule

/-- A linear map on the kernel of a map into a free module over a principal ideal domain extends
to the whole module. -/
theorem LinearMap.exists_comp_subtype_eq_of_free {R M F A : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [AddCommGroup F] [Module R F]
    [Module.Free R F] [AddCommGroup A] [Module R A] (g : M →ₗ[R] F)
    (l : LinearMap.ker g →ₗ[R] A) : ∃ e : M →ₗ[R] A, e ∘ₗ (LinearMap.ker g).subtype = l := by
  have := Submodule.free_of_free_of_isPrincipalIdealRing (LinearMap.range g)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g.rangeRestrict LinearMap.id
    g.surjective_rangeRestrict
  have hs' : ∀ p, g.rangeRestrict (s p) = p := fun p => LinearMap.congr_fun hs p
  let r : M →ₗ[R] LinearMap.ker g :=
    (LinearMap.id - s ∘ₗ g.rangeRestrict).codRestrict _ fun m => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        map_sub, sub_eq_zero]
      exact (congrArg Subtype.val (hs' (g.rangeRestrict m))).symm
  refine ⟨l ∘ₗ r, LinearMap.ext fun z => congrArg l (Subtype.ext ?_)⟩
  change (z : M) - s (g.rangeRestrict z) = z
  rw [show g.rangeRestrict z = 0 from Subtype.ext z.2, map_zero, sub_zero]
