/-
Homology classes of a directed union of open sets come from its members.
-/
import Canon.Lemmas.SingularHomology.CellComplement
import Canon.Lemmas.SingularHomology.CoefficientChain
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris

/-!
# Homology of a directed union of open sets

A singular chain has compact image, so a class of the union of a directed family of open sets
comes from a member; with `SingularHomology.exists_map_subspaceInclusion_eq_zero` this makes the
homology of the union the limit of the homology of the members.
-/

universe u v

open CategoryTheory AlgebraicTopology Simplicial Opposite

namespace CassonGordon

variable {R : Type v} [CommRing R] (M : ModuleCat.{0} R) {X : Type} [TopologicalSpace X]

/-- A class of the union of a directed family of open sets comes from a member. -/
theorem exists_subspaceHomologyIncl_eq {ι : Type u} [Nonempty ι] (U : ι → Set X)
    (hdir : Directed (· ⊆ ·) U) (hU : ∀ m, IsOpen (U m)) (i : ℕ)
    (α : SingularHomology.subspaceHomology M (⋃ m, U m) i) :
    ∃ (m : ι) (β : SingularHomology.subspaceHomology M (U m) i),
      SingularHomology.subspaceHomologyIncl M (Set.subset_iUnion U m) i β = α := by
  classical
  set T := TopCat.toSSet.obj (TopCat.of ↥(⋃ m, U m)) with hT
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (T.chainComplex M : ChainComplex (ModuleCat.{0} R) ℕ) i α
  set c := ((T.chainComplex M).iCycles i).hom z with hc
  have hK : IsCompact (⋃ σ ∈ (SingularHomology.chainLinearEquivFinsupp.{0, v, 0} M T i c).support,
      Set.range fun t => (TopCat.toSSetObjEquiv (TopCat.of ↥(⋃ m, U m)) (op ⦋i⦌) σ t : X)) :=
    (Finset.finite_toSet _).isCompact_biUnion fun σ _ => isCompact_range
      (continuous_subtype_val.comp (TopCat.toSSetObjEquiv _ _ σ).continuous)
  obtain ⟨m, hm⟩ := hK.elim_directed_cover U hU (by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨σ, -, t, rfl⟩ := hx
    exact (TopCat.toSSetObjEquiv (TopCat.of ↥(⋃ m, U m)) (op ⦋i⦌) σ t).2) hdir
  set k := TopCat.toSSet.map (SingularHomology.subspaceInclusion (Set.subset_iUnion U m)) with hk
  obtain ⟨b, hb⟩ := SingularHomology.exists_chainComplexMap_f_eq.{0, v, 0} M k i c fun σ hσ =>
    SingularHomology.exists_toSSet_map_subspaceInclusion_app_eq _ _ σ fun t =>
      hm (Set.mem_biUnion hσ ⟨t, rfl⟩)
  set j := (ComplexShape.down ℕ).next i
  have hd : (((TopCat.toSSet.obj (TopCat.of ↥(U m))).chainComplex M).d i j).hom b = 0 := by
    apply SingularHomology.chainComplexMap_f_injective.{0, v, 0} M k j
      (SingularHomology.injective_toSSet_map_app _
        (Set.inclusion_injective (Set.subset_iUnion U m)) _)
    have e := congrArg (fun φ => φ.hom b)
      ((SSet.chainComplexMap k M).comm i j)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
    rw [map_zero, ← e, hb, hc]
    exact congrArg (fun φ => φ.hom z) ((T.chainComplex M).iCycles_d i j)
  obtain ⟨w, hw⟩ := HomologicalComplex.exists_iCycles_eq_of_d_eq_zero
    (K := (TopCat.toSSet.obj (TopCat.of ↥(U m))).chainComplex M) i b hd
  refine ⟨m, (((TopCat.toSSet.obj (TopCat.of ↥(U m))).chainComplex M).homologyπ i).hom w, ?_⟩
  have hw' : (HomologicalComplex.cyclesMap (SSet.chainComplexMap k M) i).hom w = z := by
    apply (ModuleCat.mono_iff_injective ((T.chainComplex M).iCycles i)).1 inferInstance
    have e := congrArg (fun φ => φ.hom w)
      (HomologicalComplex.cyclesMap_i (SSet.chainComplexMap k M) i)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
    rw [e, hw, hb]
  rw [← hw']
  exact congrArg (fun φ => φ.hom w)
    (HomologicalComplex.homologyπ_naturality (SSet.chainComplexMap k M) i)

end CassonGordon
