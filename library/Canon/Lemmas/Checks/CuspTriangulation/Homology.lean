/-
The peripheral homology of an ideal triangulation as the singular homology of its boundary.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.TorusHomeomorph
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.SpineCalculus.Peripheral.Torus

/-!
# The homology of the cusp tori

For an ideal triangulation with torus cusps, sending a cycle of fluxes to the chain of paths from
the centres of the triangles to the midpoints of their sides gives an isomorphism of the peripheral
homology with the first singular homology of the boundary, the union of the cusp tori.  In
particular a cycle of fluxes is a sum of circles around vertices exactly when its chain bounds in
the boundary.

## Main results

* `Checks.CuspTriangulation.mem_peripheralBoundaries_iff`: the boundaries among the cycles.
* `Checks.CuspTriangulation.exists_addEquiv_homology`: the peripheral homology is `H₁(∂M; ℤ)`.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus AlgebraicTopology

universe u

namespace Checks.CuspTriangulation

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The chain of fluxes lies in the boundary. -/
theorem peripheralChain_mem (hI : ∀ t a, T.ideal t a) (φ : T.Tet → Fin 4 → Fin 4 → ℤ) :
    T.peripheralChain (ContinuousMap.id M) φ ∈ singularChainsIn M T.truncationSurface 1 := by
  refine Submodule.sum_mem _ fun t _ => Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun b _ => ?_
  split_ifs with hab
  · exact zero_mem _
  · refine single_mem_singularChainsIn_of_forall_mem _ (fun z => ?_) _
    exact ⟨t, a, ⟨centreToSide a b (stdSimplexHomeomorphUnitInterval z),
      centreToSide_mem _ a b hab _⟩, hI t a, by simp [centreToSide], rfl⟩

/-- The chain of a cycle of fluxes is a cycle. -/
theorem singularChainBoundary_peripheralChain (hI : ∀ t a, T.ideal t a) (φ : T.peripheralCycles) :
    singularChainBoundary M 1 (T.peripheralChain (ContinuousMap.id M) φ.1) = 0 := by
  rw [← classBoundary_chainClass T.truncationSurface, chainClass_peripheralChain hI]
  simp only [map_sum, map_smul, spoke, classBoundary_segmentClass]
  exact boundary_spokes_eq_zero φ

/-- **The boundaries among the cycles of fluxes** are those whose chain bounds in the boundary. -/
theorem mem_peripheralBoundaries_iff (hT : T.IsTorusCusped) (φ : T.peripheralCycles) :
    φ.1 ∈ T.peripheralBoundaries ↔ ∃ z ∈ singularChainsIn M T.truncationSurface 2,
      T.peripheralChain (ContinuousMap.id M) φ.1 = singularChainBoundary M 2 z := by
  have := t2Space T
  let k := Fintype.equivFin T.Cusp
  have e (h : T.Cusp) := (Peripheral.nonempty_homeomorph_cuspTorus hT h).some
  have hr (i) : Set.range (fun w => ((e (k.symm i)).symm w : M)) = T.cuspTorus (k.symm i) := by
    rw [Set.range_comp' Subtype.val, (e _).symm.range_coe, Set.image_univ, Subtype.range_coe]
  have hinj := fluxClass_injective hT rfl
    (fun i => Topology.IsEmbedding.subtypeVal.comp (e (k.symm i)).symm.isEmbedding)
    (fun i j hij => by
      simp only [Function.onFun, Function.comp_def, hr]
      exact Peripheral.pairwise_disjoint_cuspTorus hT.1.1 (k.symm.injective.ne hij))
    (by simp only [Function.comp_def, hr]
        exact (k.symm.surjective.iUnion_comp _).trans (Peripheral.iUnion_cuspTorus hT.1.1))
  rw [← AddSubgroup.mem_addSubgroupOf, ← QuotientAddGroup.eq_zero_iff, ← hinj.eq_iff, map_zero,
    fluxClass_mk, ← map_zero (chainClass T.truncationSurface), chainClass_eq_iff, sub_zero]

/-- **The peripheral homology is the singular homology of the boundary**: the class of a cycle of
fluxes goes to the class of its chain, read in the boundary. -/
theorem exists_addEquiv_homology (hT : T.IsTorusCusped) :
    ∃ e : T.PeripheralHomology ≃+ (singularChainComplexB ℤ T.truncationSurface).homology 1,
      ∀ (φ : T.peripheralCycles) (c : singularChain T.truncationSurface 1),
        singularChainPush 1 ((ContinuousMap.id M).restrict T.truncationSurface) c =
            T.peripheralChain (ContinuousMap.id M) φ.1 →
          e (QuotientAddGroup.mk φ) = cycleClass ℤ (singularChainComplexB ℤ T.truncationSurface) 1
            ((singularChainLinearEquivFinsupp ℤ T.truncationSurface 1).symm c) := by
  have := t2Space T
  set S := T.truncationSurface
  let ι : C(S, M) := (ContinuousMap.id M).restrict S
  have hι (n : ℕ) : Function.Injective (singularChainPush n ι) :=
    singularChainPush_injective n Subtype.val_injective
  let cls (c : singularChain S 1) : (singularChainComplexB ℤ S).homology 1 :=
    cycleClass ℤ (singularChainComplexB ℤ S) 1 ((singularChainLinearEquivFinsupp ℤ S 1).symm c)
  choose c hc using fun φ : T.peripheralCycles => peripheralChain_mem hT.1.1 φ.1
  change ∀ φ, singularChainPush 1 ι (c φ) = _ at hc
  have hd (φ) : singularChainBoundary S 1 (c φ) = 0 := hι 0 <| by
    rw [map_zero, ← singularChainBoundary_singularChainPush 1, hc,
      singularChainBoundary_peripheralChain hT.1.1]
  have hadd (φ ψ) : c (φ + ψ) = c φ + c ψ := hι 1 <| by
    rw [map_add, hc, hc, hc]
    exact peripheralChain_add' T _ _ _
  let F : T.peripheralCycles →+ (singularChainComplexB ℤ S).homology 1 :=
    AddMonoidHom.mk' (fun φ => cls (c φ)) fun φ ψ => by
      simp only [cls, hadd, map_add]
      exact cycleClass_add ℤ 1 _ _ (isCycle_singularChainLinearEquivFinsupp_symm _ (hd φ))
        (isCycle_singularChainLinearEquivFinsupp_symm _ (hd ψ))
  have hcls (c c' : singularChain S 1) (h : singularChainBoundary S 1 c = 0)
      (h' : singularChainBoundary S 1 c' = 0) : cls c = cls c' ↔
        ∃ z ∈ singularChainsIn M S 2,
          singularChainPush 1 ι c - singularChainPush 1 ι c' = singularChainBoundary M 2 z := by
    refine (cycleClass_symm_eq_iff c c' h h').trans ⟨fun ⟨a, ha⟩ => ⟨_, ⟨a, rfl⟩, ?_⟩, ?_⟩
    · rw [← map_sub, ← ha]
      exact (singularChainBoundary_singularChainPush 2 ι a).symm
    · rintro ⟨_, ⟨a, rfl⟩, ha⟩
      refine ⟨a, hι 1 ?_⟩
      rw [map_sub, ha]
      exact (singularChainBoundary_singularChainPush 2 ι a).symm
  have hker (φ) : F φ = 0 ↔ φ ∈ T.peripheralBoundaries.addSubgroupOf T.peripheralCycles := by
    have h0 : cls 0 = 0 := by simp only [cls, map_zero, cycleClass_zero]
    rw [AddSubgroup.mem_addSubgroupOf, mem_peripheralBoundaries_iff hT, ← h0]
    refine (hcls _ _ (hd φ) (map_zero _)).trans ?_
    rw [map_zero, sub_zero, hc]
  refine ⟨AddEquiv.ofBijective (QuotientAddGroup.lift _ F fun φ h => (hker φ).2 h) ⟨?_, ?_⟩, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (QuotientAddGroup.eq_zero_iff φ).2 ((hker φ).1 hx)
  · intro y
    obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ 1 y
    obtain ⟨c', rfl⟩ := (singularChainLinearEquivFinsupp ℤ S 1).symm.surjective x
    have h' : singularChainBoundary S 1 c' = 0 := by
      simpa using singularChainBoundary_eq_zero_of_isCycle _ hx
    obtain ⟨φ, hφ⟩ := exists_peripheralCycle_chainClass_eq hT.1.1
      (c := singularChainPush 1 ι c') ⟨c', rfl⟩
      ((singularChainBoundary_singularChainPush 1 ι c').trans (by rw [h', map_zero]))
    refine ⟨QuotientAddGroup.mk φ, (hcls _ _ (hd φ) h').2 ?_⟩
    rw [hc]
    exact chainClass_eq_iff.1 hφ
  · intro φ c' h
    exact congrArg cls (hι 1 ((hc φ).trans h.symm))

end Checks.CuspTriangulation

end
