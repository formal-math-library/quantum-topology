/-
Images of peripheral classes are images in the singular homology of the boundary.
-/
import Canon.Lemmas.ComparisonTheorems.OneCusped.Boundary
import Canon.Lemmas.Checks.CuspTriangulation.Homology
import Canon.Lemmas.TopManifold.Boundary

/-!
# Images of peripheral classes in singular homology

The peripheral homology of an ideal triangulation with torus cusps is the first singular homology of
the boundary.  Under these isomorphisms one peripheral class is the image of another under a
homeomorphism exactly if it is its image under the map of the boundaries.

## Main results

* `Checks.CuspTriangulation.exists_isImageClass_iff`
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra AlgebraicTopology

universe u

namespace Checks.CuspTriangulation

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra N}

/-- The chain of fluxes carried along a map is the image of the chain of fluxes. -/
theorem singularChainPush_peripheralChain (g : C(M, N)) (φ : T.Tet → Fin 4 → Fin 4 → ℤ) :
    singularChainPush 1 g (T.peripheralChain (ContinuousMap.id M) φ) = T.peripheralChain g φ := by
  simp only [peripheralChain, map_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · exact map_zero _
  · exact singularChainPush_single 1 g _ _

/-- **The image of a peripheral class is its image in the homology of the boundary.**  The
isomorphisms `e` and `e'` send the class of a cycle of fluxes to the class of its chain, read in the
boundary, and `g` is the homeomorphism `f` on the boundaries. -/
theorem exists_isImageClass_iff (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped) (f : M ≃ₜ N) :
    ∃ (e : T.PeripheralHomology ≃+ (singularChainComplexB ℤ T.truncationSurface).homology 1)
      (e' : T'.PeripheralHomology ≃+ (singularChainComplexB ℤ T'.truncationSurface).homology 1)
      (g : C(T.truncationSurface, T'.truncationSurface)),
      (∀ (φ : T.peripheralCycles) (c : singularChain T.truncationSurface 1),
        singularChainPush 1 ((ContinuousMap.id M).restrict T.truncationSurface) c =
            T.peripheralChain (ContinuousMap.id M) φ.1 →
          e (QuotientAddGroup.mk φ) = cycleClass ℤ (singularChainComplexB ℤ T.truncationSurface) 1
            ((singularChainLinearEquivFinsupp ℤ T.truncationSurface 1).symm c)) ∧
      (∀ (φ : T'.peripheralCycles) (c : singularChain T'.truncationSurface 1),
        singularChainPush 1 ((ContinuousMap.id N).restrict T'.truncationSurface) c =
            T'.peripheralChain (ContinuousMap.id N) φ.1 →
          e' (QuotientAddGroup.mk φ) = cycleClass ℤ (singularChainComplexB ℤ T'.truncationSurface) 1
            ((singularChainLinearEquivFinsupp ℤ T'.truncationSurface 1).symm c)) ∧
      (∀ y, (g y : N) = f y) ∧
      ∀ x x', T.IsImageClass f T' x x' ↔
        (HomologicalComplex.homologyMap (singularChainMap ℤ g) 1).hom (e x) = e' x' := by
  obtain ⟨e, he⟩ := exists_addEquiv_homology hT
  obtain ⟨e', he'⟩ := exists_addEquiv_homology hT'
  have hf (y : T.truncationSurface) : f y ∈ T'.truncationSurface := by
    rw [ComparisonTheorems.OneCusped.truncationSurface_eq_boundary hT'.1, ← TopManifold.image_boundary f,
      ← ComparisonTheorems.OneCusped.truncationSurface_eq_boundary hT.1]
    exact ⟨y, y.2, rfl⟩
  let g : C(T.truncationSurface, T'.truncationSurface) :=
    ⟨fun y => ⟨f y, hf y⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨e, e', g, he, he', fun _ => rfl, fun x x' => ?_⟩
  have key (φ : T.peripheralCycles) (φ' : T'.peripheralCycles) :
      (∃ z ∈ singularChainsIn N T'.truncationSurface 2,
        T'.peripheralChain (ContinuousMap.id N) φ'.1 - T.peripheralChain (f : C(M, N)) φ.1 =
          singularChainBoundary N 2 z) ↔
      (HomologicalComplex.homologyMap (singularChainMap ℤ g) 1).hom (e (QuotientAddGroup.mk φ)) =
        e' (QuotientAddGroup.mk φ') := by
    let i : C(T.truncationSurface, M) := (ContinuousMap.id M).restrict T.truncationSurface
    let j : C(T'.truncationSurface, N) := (ContinuousMap.id N).restrict T'.truncationSurface
    have hj (n : ℕ) : Function.Injective (singularChainPush n j) :=
      singularChainPush_injective n Subtype.val_injective
    obtain ⟨c, hc⟩ := peripheralChain_mem hT.1.1 φ.1
    obtain ⟨c', hc'⟩ := peripheralChain_mem hT'.1.1 φ'.1
    change singularChainPush 1 i c = _ at hc
    change singularChainPush 1 j c' = _ at hc'
    have hc0 : singularChainBoundary T.truncationSurface 1 c = 0 :=
      singularChainPush_injective 0 (f := i) Subtype.val_injective <| by
        rw [map_zero, ← singularChainBoundary_singularChainPush 1, hc,
          singularChainBoundary_peripheralChain hT.1.1]
    have hc0' : singularChainBoundary T'.truncationSurface 1 c' = 0 := hj 0 <| by
      rw [map_zero, ← singularChainBoundary_singularChainPush 1, hc',
        singularChainBoundary_peripheralChain hT'.1.1]
    have hg : singularChainPush 1 j (singularChainPush 1 g c) =
        T.peripheralChain (f : C(M, N)) φ.1 := by
      rw [← singularChainPush_peripheralChain, ← hc, ← singularChainPush_comp,
        ← singularChainPush_comp]
      rfl
    rw [he φ c hc, he' φ' c' hc', homologyMap_cycleClass_symm g c hc0, eq_comm,
      cycleClass_symm_eq_iff c' _ hc0' (by
        rw [singularChainBoundary_singularChainPush, hc0, map_zero])]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, hz⟩
      refine ⟨z, hj 1 ?_⟩
      rw [map_sub, hc', hg, hz]
      exact (singularChainBoundary_singularChainPush 2 j z).symm
    · rintro ⟨z, hz⟩
      refine ⟨_, ⟨z, rfl⟩, ?_⟩
      rw [← hc', ← hg, ← map_sub, ← hz]
      exact (singularChainBoundary_singularChainPush 2 j z).symm
  constructor
  · rintro ⟨φ, φ', rfl, rfl, h⟩
    exact (key φ φ').1 h
  · intro h
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨φ', rfl⟩ := QuotientAddGroup.mk_surjective x'
    exact ⟨φ, φ', rfl, rfl, (key φ φ').2 h⟩

end Checks.CuspTriangulation

end
