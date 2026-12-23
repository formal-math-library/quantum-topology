/-
Integral Poincaré duality by cap products on a closed topological 3-manifold.
-/
import Canon.AlgebraicTopology.CapProduct
import Canon.Bridge.Proofs.AlgebraicTopology.MapChain
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeChainOther
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.AlgebraicTopology.CapReversal
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityClosed
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapTheoryPoint

/-!
# Duality by capping on a closed 3-manifold

On a closed topological 3-manifold let `w` be a class of `H₃(X; ℤ)` whose image in the local
homology at every point is a generator.  Every class of `H²(X; ℤ)` has exactly one cap product
with `w`, and every class of `H₁(X; ℤ)` is the cap product of exactly one of them.  The proof
carries chains to maps of the standard simplex, where capping by front faces is known to be
acyclic, and returns to back faces by the reversal of vertices.

## Main results

* `AlgebraicTopology.existsUnique_isCapProduct_and_existsUnique_of_span_eq_top`.
-/

open CategoryTheory Simplicial Opposite Finsupp Set TopManifold

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The chain of a cycle of the singular chain complex is a cycle. -/
private theorem boundary_chain_iCycles (c : (singularChainComplexB ℤ X).cycles (n + 1)) :
    singularChainBoundary X (n + 1) (singularChainLinearEquivFinsupp ℤ X (n + 1)
      (((singularChainComplexB ℤ X).iCycles (n + 1)).hom c)) = 0 := by
  refine (LinearMap.congr_fun
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n) _).trans ?_
  refine (congrArg (singularChainLinearEquivFinsupp ℤ X n) ?_).trans (map_zero _)
  exact congrArg (fun f => f.hom c) ((singularChainComplexB ℤ X).iCycles_d (n + 1) n)

/-- The class of a cycle of the singular chain complex is that of its chain. -/
private theorem homologyπ_eq_cycleClass_chain (c : (singularChainComplexB ℤ X).cycles n) :
    ((singularChainComplexB ℤ X).homologyπ n).hom c = cycleClass ℤ (singularChainComplexB ℤ X) n
      ((singularChainLinearEquivFinsupp ℤ X n).symm (singularChainLinearEquivFinsupp ℤ X n
        (((singularChainComplexB ℤ X).iCycles n).hom c))) := by
  rw [LinearEquiv.symm_apply_apply, (cycleClass_iCycles _ n c).2]

/-- The relative chain modulo a set of a chain is that of its chain on maps. -/
private theorem toRelative_chain_eq (B : Set X) (z : singularChain X n) :
    ((toRelativeChainComplex ℤ (univ : Set X) B (subset_univ _)).f n).hom
      (((singularChainMap ℤ (⟨fun x => ⟨x, mem_univ x⟩, by fun_prop⟩ : C(X, (univ : Set X)))).f
        n).hom ((singularChainLinearEquivFinsupp ℤ X n).symm z)) =
      relativeChainOfOther ℤ B n (mapChain n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    obtain ⟨σ, rfl⟩ : ∃ σ, SingularSimplex.ofMap σ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    rw [mapChain_single, relativeChainOfOther_single, ← Finsupp.smul_single_one _ a, map_zsmul,
      map_zsmul, map_zsmul]
    refine Eq.trans (congrArg (fun c => a • ((toRelativeChainComplex ℤ (univ : Set X) B
      (subset_univ _)).f n).hom c) ?_) (int_smul_eq_zsmul _ a _).symm
    rw [show (singularChainLinearEquivFinsupp ℤ X n).symm (single (SingularSimplex.ofMap σ) 1) =
        singularChainComplexB.ofSimplex ℤ n σ from (LinearEquiv.symm_apply_eq _).2
          (singularChainLinearEquivFinsupp_ofSimplex ℤ n σ).symm,
      singularChainComplexB.map_ofSimplex]
    rfl

variable [T2Space X] [CompactSpace X]

omit [T2Space X] [CompactSpace X] in
/-- A chain whose class restricts to a generator at a point is a local generator there. -/
private theorem isLocalGenerator_mapChain (hX : Canon.IsTopologicalManifoldWithBoundary 3 X)
    (hB : Canon.manifoldBoundary 3 X = ∅) (c : (singularChainComplexB ℤ X).cycles 3) (x : X)
    (hgen : Submodule.span ℤ {(relativeHomology.fromAbsolute ℤ univ ({x}ᶜ : Set X)
      (subset_univ _) 3).hom ((HomologicalComplex.homologyMap (singularChainMap ℤ
        (⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩ : C(X, (univ : Set X)))) 3).hom
          (((singularChainComplexB ℤ X).homologyπ 3).hom c))} = ⊤) :
    Canon.IsLocalGenerator (Canon.manifoldBoundary 3 X) x (mapChain 3
      (singularChainLinearEquivFinsupp ℤ X 3 (((singularChainComplexB ℤ X).iCycles 3).hom c))) := by
  set μ := singularChainLinearEquivFinsupp ℤ X 3 (((singularChainComplexB ℤ X).iCycles 3).hom c)
  obtain ⟨hc, hcl⟩ := cycleClass_iCycles (singularChainComplexB ℤ X) 3 c
  have haway : ∀ j, Canon.awayChains ℤ (Canon.manifoldBoundary 3 X) {x} j =
      Canon.twistedWithin ℤ ({x}ᶜ : Set X) j := fun j => by
    rw [Canon.awayChains, hB, Canon.twistedWithin_empty, sup_bot_eq]
  have hbd : (Canon.EdgeTwist.trivial X ℤ).boundary 2 (mapChain 3 μ) = 0 := by
    rw [← mapChain_boundary, boundary_chain_iCycles, map_zero]
  have hrel : Canon.IsRelCycle (Canon.manifoldBoundary 3 X) {x} (mapChain 3 μ) := by
    show _ ∈ _
    rw [show Canon.chainBoundary X ℤ 2 (mapChain 3 μ) = 0 from hbd]
    exact zero_mem _
  have hμ : (Canon.EdgeTwist.trivial X ℤ).boundary 2 (mapChain 3 μ) ∈
      Canon.twistedWithin ℤ ({x}ᶜ : Set X) 2 := hbd ▸ zero_mem _
  have hsm : ∀ z, Canon.IsRelCycle (Canon.manifoldBoundary 3 X) {x} z →
      ∃ a : ℤ, Canon.IsRelNull (Canon.manifoldBoundary 3 X) {x} (z - a • mapChain 3 μ) := by
    intro z hz
    have hz' : (Canon.EdgeTwist.trivial X ℤ).boundary 2 z ∈
        Canon.twistedWithin ℤ ({x}ᶜ : Set X) 2 := haway 2 ▸ hz
    have hk := (isCycle_relativeChainOfOther_iff ℤ ({x}ᶜ : Set X) z).2 hz'
    have he : (relativeHomology.fromAbsolute ℤ univ ({x}ᶜ : Set X) (subset_univ _) 3).hom
        ((HomologicalComplex.homologyMap (singularChainMap ℤ
          (⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩ : C(X, (univ : Set X)))) 3).hom
            (((singularChainComplexB ℤ X).homologyπ 3).hom c)) =
        cycleClass ℤ (relativeChainComplex ℤ (univ : Set X) ({x}ᶜ : Set X) (subset_univ _)) 3
          (relativeChainOfOther ℤ ({x}ᶜ : Set X) 3 (mapChain 3 μ)) := by
      rw [← hcl, homologyMap_cycleClass _ _ _ _ hc]
      refine (homologyMap_cycleClass _ _ _ _ (isCycle_map _ _ _ _ hc)).trans ?_
      rw [← toRelative_chain_eq, LinearEquiv.symm_apply_apply]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hgen ▸ Submodule.mem_top : cycleClass ℤ
      (relativeChainComplex ℤ (univ : Set X) ({x}ᶜ : Set X) (subset_univ _)) 3
        (relativeChainOfOther ℤ ({x}ᶜ : Set X) 3 z) ∈ _)
    have hμc : IsCycle ℤ (relativeChainComplex ℤ (univ : Set X) ({x}ᶜ : Set X) (subset_univ _)) 3
        (relativeChainOfOther ℤ ({x}ᶜ : Set X) 3 (mapChain 3 μ)) :=
      (isCycle_relativeChainOfOther_iff ℤ _ _).2 hμ
    rw [he] at ha
    have e : relativeChainOfOther ℤ ({x}ᶜ : Set X) 3 (a • mapChain 3 μ) =
        a • relativeChainOfOther ℤ ({x}ᶜ : Set X) 3 (mapChain 3 μ) := map_zsmul _ _ _
    have hμa : IsCycle ℤ (relativeChainComplex ℤ (univ : Set X) ({x}ᶜ : Set X) (subset_univ _)) 3
        (relativeChainOfOther ℤ ({x}ᶜ : Set X) 3 (a • mapChain 3 μ)) :=
      (isCycle_relativeChainOfOther_iff ℤ _ _).2 (by
        rw [map_zsmul]; exact Submodule.smul_mem _ a hμ)
    replace ha := (cycleClass_relativeChainOfOther_eq_iff ℤ ({x}ᶜ : Set X) hk hμa).1
      (ha.symm.trans (((congrArg _ e).trans ((congrArg _ (int_smul_eq_zsmul _ a _).symm).trans
        (cycleClass_smul ℤ 3 a _ hμc))).symm))
    obtain ⟨w, hw⟩ := ha
    exact ⟨a, w, (haway 3).symm ▸ hw⟩
  refine ⟨hrel, hsm, fun a ha => ?_⟩
  obtain ⟨N, hN, g, -, hg⟩ := hX.exists_nhds_isLocalGenerator (m := 1) x
  replace hg := hg x (mem_of_mem_nhds hN)
  obtain ⟨b, hb⟩ := hg.exists_smul _ hrel
  obtain ⟨d, hd⟩ := hsm g hg.isRelCycle
  have hbd' : 1 - d * b = 0 := by
    refine hg.eq_zero _ ?_
    have h := hd.add (hb.smul d)
    rwa [smul_sub, smul_smul, sub_add_sub_cancel, ← one_smul ℤ g, smul_smul, mul_one, ← sub_smul]
      at h
  have h0 : a * b = 0 := by
    refine hg.eq_zero _ ?_
    have h := ha.add ((hb.smul a).smul (-1))
    rwa [neg_one_smul, ← sub_eq_add_neg, smul_sub, sub_sub_cancel, smul_smul] at h
  rcases mul_eq_zero.1 h0 with h | h
  · exact h
  · rw [h, mul_zero] at hbd'
    exact absurd hbd' (by norm_num)

/-- **Poincaré duality on a closed 3-manifold.** If the image of `w` in the local homology at
every point is a generator, capping with `w` is a bijection of `H²(X; ℤ)` with `H₁(X; ℤ)`. -/
theorem existsUnique_isCapProduct_and_existsUnique_of_span_eq_top
    (hX : IsTopologicalManifold 3 X) (hbX : boundary 3 X = ∅)
    (w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of X))
    (hgen : ∀ x : X, Submodule.span ℤ {(relativeHomology.fromAbsolute ℤ univ ({x}ᶜ : Set X)
      (subset_univ _) 3).hom ((HomologicalComplex.homologyMap (singularChainMap ℤ
        (⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩ : C(X, (univ : Set X)))) 3).hom w)} = ⊤) :
    (∀ m, ∃! y, IsCapProduct (p := 1) (q := 2) m w y) ∧
      ∀ y, ∃! m, IsCapProduct (p := 1) (q := 2) m w y := by
  have hX' := hX.toOther
  have hB : Canon.manifoldBoundary 3 X = ∅ := by rw [← hX.boundary_eq_other, hbX]
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((singularChainComplexB ℤ X).homologyπ (1 + 2))) w
  set μ : singularChain X 3 :=
    singularChainLinearEquivFinsupp ℤ X 3 (((singularChainComplexB ℤ X).iCycles 3).hom c)
  have hμ : singularChainBoundary X 3 μ = 0 := boundary_chain_iCycles c
  have hμ0 : (Canon.EdgeTwist.trivial X ℤ).boundary 2 (mapChain 3 μ) = 0 := by
    rw [← mapChain_boundary, hμ, map_zero]
  have hμW : (Canon.EdgeTwist.trivial X ℤ).boundary 2 (mapChain 3 μ) ∈
      Canon.twistedWithin ℤ (Canon.manifoldBoundary 3 X) 2 := hμ0 ▸ zero_mem _
  have hac := Canon.EdgeTwist.capTheory_isAcyclicOn_univ_of_isLocalGenerator
    (Canon.EdgeTwist.trivial (univ : Set X) ℤ) (m := 1) hX' isOpen_univ hμW
    fun x _ => isLocalGenerator_mapChain hX' hB c x (hgen x)
  have hcap : ∀ {γ y}, IsCapProduct (p := 1) (q := 2) γ
      (((singularChainComplexB ℤ X).homologyπ (1 + 2)).hom c) y ↔
      ∃ α : singularCocyclesB ℤ X ℤ 2, Submodule.Quotient.mk α = γ ∧
        y = cycleClass ℤ (singularChainComplexB ℤ X) 1 ((singularChainLinearEquivFinsupp ℤ X 1).symm
          (capChain 1 2 3 (α : singularCochain X ℤ 2) μ)) := by
    intro γ y
    refine ⟨?_, fun ⟨α, hα, hy⟩ => ⟨α, c, hα, rfl, hy⟩⟩
    rintro ⟨α, c', hα, hc', rfl⟩
    refine ⟨α, hα, cycleClass_capChain_eq (mem_singularCocycles.1 α.2)
      (mem_singularCocycles.1 α.2) (by rw [sub_self]; exact zero_mem _)
      (boundary_chain_iCycles c') hμ ?_⟩
    rw [homologyπ_eq_cycleClass_chain, homologyπ_eq_cycleClass_chain] at hc'
    exact (cycleClass_symm_eq_iff _ _ (boundary_chain_iCycles c') hμ).1 hc'
  -- a cocycle and the reversed cocycle on maps
  have hco : ∀ α : singularCocyclesB ℤ X ℤ 2, (Canon.EdgeTwist.trivial X ℤ).coboundary 2
      (fun σ => reversal 2 (α : singularCochain X ℤ 2) (SingularSimplex.ofMap σ)) = 0 := fun α => by
    rw [coboundary_comp_ofMap]
    exact funext fun σ =>
      congrFun (mem_singularCocycles_iff.1 (reversal_mem_singularCocycles α.2)) _
  -- the front cap product with the reversed cocycle is a cycle homologous to the cap product
  have hfront : ∀ α : singularCocyclesB ℤ X ℤ 2, ∃ v,
      (Canon.EdgeTwist.trivial X ℤ).boundary 1 v = mapChain 1 (capChain 1 2 3
          (α : singularCochain X ℤ 2) μ) - (Canon.EdgeTwist.trivial X ℤ).cap
        (show 2 + 1 = 3 from rfl) (fun σ => reversal 2 (α : singularCochain X ℤ 2)
          (SingularSimplex.ofMap σ)) (mapChain 3 μ) := by
    intro α
    have hf : singularChainBoundary X (0 + 1)
        (frontCapChain 2 (0 + 1) (2 + 1) (reversal 2 (α : singularCochain X ℤ 2)) μ) = 0 := by
      refine (mapChain 0).injective ?_
      rw [mapChain_boundary, mapChain_frontCapChain rfl, map_zero]
      have h := (Canon.EdgeTwist.trivial X ℤ).boundary_cap (k := 2) (m := 0)
        (fun σ => reversal 2 (α : singularCochain X ℤ 2) (SingularSimplex.ofMap σ)) (mapChain 3 μ)
      rw [Canon.EdgeTwist.trivial_inv, hco, map_zero, LinearMap.zero_apply, hμ0, map_zero,
        sub_zero, smul_zero] at h
      exact h
    obtain ⟨v, hv⟩ := exists_boundary_eq_capChain_sub_frontCap 0 2 2 rfl
      (mem_singularCocycles.1 α.2) hμ hf
    refine ⟨mapChain 2 v, ?_⟩
    rw [← mapChain_boundary, hv, map_sub, map_smul, mapChain_frontCapChain rfl]
    norm_num
  have hcapb : ∀ α : singularCocyclesB ℤ X ℤ 2,
      singularChainBoundary X 1 (capChain 1 2 3 (α : singularCochain X ℤ 2) μ) = 0 := fun α =>
    singularChainBoundary_capChain_eq_zero 1 2 3 rfl _ (mem_singularCocycles.1 α.2) μ hμ
  -- cohomology classes with the same cap product agree
  have hinj : ∀ α α' : singularCocyclesB ℤ X ℤ 2,
      (∃ a, singularChainBoundary X 2 a = capChain 1 2 3 (α : singularCochain X ℤ 2) μ -
        capChain 1 2 3 (α' : singularCochain X ℤ 2) μ) →
      @Eq (singularCohomologyB ℤ X ℤ 2) (Submodule.Quotient.mk α) (Submodule.Quotient.mk α') := by
    rintro α α' ⟨a, ha⟩
    obtain ⟨v, hv⟩ := hfront α
    obtain ⟨v', hv'⟩ := hfront α'
    set ψ := reversal 2 ((α - α' : singularCocyclesB ℤ X ℤ 2) : singularCochain X ℤ 2)
    have hψ : (fun σ => ψ (SingularSimplex.ofMap σ)) =
        (fun σ => reversal 2 (α : singularCochain X ℤ 2) (SingularSimplex.ofMap σ)) -
          fun σ => reversal 2 (α' : singularCochain X ℤ 2) (SingularSimplex.ofMap σ) := by
      funext σ
      simp [ψ, reversal, mul_sub]
    obtain ⟨g, hg⟩ := Canon.EdgeTwist.exists_coboundary_eq_of_cap_eq_boundary (k := 1) (j := 1)
      hμ0 hac (show 1 + 1 + 1 = 2 + 1 from rfl) (hco (α - α')) ⟨mapChain 2 a - v + v', by
        rw [hψ, map_sub, LinearMap.sub_apply, map_add, map_sub, ← mapChain_boundary, ha, map_sub,
          hv, hv']
        abel⟩
    have hcob : ψ ∈ singularCoboundariesB ℤ X ℤ 2 := by
      refine mem_singularCoboundaries_succ_iff.2 ⟨fun s => g (SingularSimplex.toMap s), ?_⟩
      funext s
      have h := congrFun (coboundary_comp_ofMap (R := ℤ)
        (fun s => g (SingularSimplex.toMap s))) (SingularSimplex.toMap s)
      simp only [SingularSimplex.toMap_ofMap, SingularSimplex.ofMap_toMap] at h
      rw [← h, hg]
      exact congrArg ψ (SingularSimplex.ofMap_toMap s)
    refine singularCohomologyB.mk_eq_mk_iff.2 ?_
    have h := Submodule.sub_mem _ hcob (reversal_sub_mem_singularCoboundaries (α - α').2)
    simpa [ψ] using h
  refine ⟨fun γ => ?_, fun y => ?_⟩
  · obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
    refine ⟨_, hcap.2 ⟨α, rfl, rfl⟩, fun y hy => ?_⟩
    obtain ⟨α', hα', rfl⟩ := hcap.1 hy
    exact cycleClass_capChain_eq (mem_singularCocycles.1 α'.2) (mem_singularCocycles.1 α.2)
      (singularCohomologyB.mk_eq_mk_iff.1 hα') hμ hμ ⟨0, by rw [map_zero, sub_self]⟩
  · obtain ⟨d, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
      (inferInstance : Epi ((singularChainComplexB ℤ X).homologyπ 1)) y
    set z := singularChainLinearEquivFinsupp ℤ X 1 (((singularChainComplexB ℤ X).iCycles 1).hom d)
    have hz : singularChainBoundary X 1 z = 0 := boundary_chain_iCycles d
    obtain ⟨φ, hφ, u, hu⟩ := Canon.EdgeTwist.exists_cap_sub_eq_boundary (k := 2) (j := 0) hμ0 hac
      (show 2 + (0 + 1) = 2 + 1 from rfl) hB (z := mapChain 1 z)
      (by rw [← mapChain_boundary, hz, map_zero])
    let α : singularCocyclesB ℤ X ℤ 2 := ⟨fun s => φ (SingularSimplex.toMap s), by
      refine mem_singularCocycles_iff.2 (funext fun s => ?_)
      have h := congrFun (coboundary_comp_ofMap (R := ℤ)
        (fun s => φ (SingularSimplex.toMap s))) (SingularSimplex.toMap s)
      simp only [SingularSimplex.toMap_ofMap, SingularSimplex.ofMap_toMap] at h
      rw [← h, hφ]
      rfl⟩
    obtain ⟨ψ, hψ⟩ :=
      mem_singularCoboundaries_succ_iff.1 (reversal_sub_mem_singularCoboundaries α.2)
    obtain ⟨v, hv⟩ := hfront α
    have hrev : (fun σ => reversal 2 (α : singularCochain X ℤ 2) (SingularSimplex.ofMap σ)) =
        φ + (Canon.EdgeTwist.trivial X ℤ).coboundary 1 fun σ => ψ (SingularSimplex.ofMap σ) := by
      rw [coboundary_comp_ofMap, hψ]
      funext σ
      simp [α]
    have hb := (Canon.EdgeTwist.trivial X ℤ).boundary_cap (k := 1) (m := 1)
      (fun σ => ψ (SingularSimplex.ofMap σ)) (mapChain 3 μ)
    rw [Canon.EdgeTwist.trivial_inv,
      show (Canon.EdgeTwist.trivial X ℤ).boundary (1 + 1) (mapChain 3 μ) = 0 from hμ0, map_zero,
      pow_one, zero_sub, neg_one_smul, neg_neg] at hb
    obtain ⟨A, hA⟩ : ∃ A, singularChainBoundary X 2 A =
        capChain 1 2 3 (α : singularCochain X ℤ 2) μ - z := by
      refine ⟨(mapChain 2).symm (v + u + (Canon.EdgeTwist.trivial X ℤ).cap
        (show 1 + (1 + 1) = 1 + 1 + 1 from rfl) (fun σ => ψ (SingularSimplex.ofMap σ))
          (mapChain 3 μ)), (mapChain 1).injective ?_⟩
      rw [mapChain_boundary, LinearEquiv.apply_symm_apply, map_sub, map_add, map_add, hv, hu, hb,
        hrev, map_add, LinearMap.add_apply]
      abel
    refine ⟨Submodule.Quotient.mk α, hcap.2 ⟨α, rfl, ?_⟩, fun γ hγ => ?_⟩
    · exact (homologyπ_eq_cycleClass_chain d).trans ((cycleClass_symm_eq_iff z _ hz (hcapb α)).2
        ⟨-A, by rw [map_neg, hA, neg_sub]⟩)
    · obtain ⟨α', rfl, hy⟩ := hcap.1 hγ
      refine hinj α' α ?_
      obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff _ z (hcapb α') hz).1
        (hy.symm.trans (homologyπ_eq_cycleClass_chain d))
      exact ⟨a - A, by rw [map_sub, ha, hA, sub_sub_sub_cancel_right]⟩

end AlgebraicTopology

end
