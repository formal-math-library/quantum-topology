/-
Cap products with a relative fundamental chain, on finitely supported singular chains.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeChainOther
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Bridge.Proofs.Manifold3.RelativeCapDuality
import Canon.Lemmas.AlgebraicTopology.CapReversal
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapTheoryPoint

/-!
# Relative duality on finitely supported chains

Let `j : M → X` be an embedding onto the boundary of a compact manifold `X` with boundary and
`μ` a chain which generates the local homology at every point and has boundary `j zM`.  Then
every cycle `c` of `M` whose image bounds in `X` is homologous in `M` to the cap product with
`zM` of the restriction of a cocycle of `X`.

## Main results

* `AlgebraicTopology.exists_cocycle_capChain_sub_eq_boundary`
-/

open CategoryTheory Simplicial Opposite SingularSimplex Finsupp

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- Finitely supported chains as chains on maps of the standard simplex. -/
private def mapChain (n : ℕ) : singularChain X n ≃ₗ[ℤ] Canon.TwistedChains X ℤ n :=
  Finsupp.domLCongr (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌))

/-- The chain on maps of a simplex given by a map. -/
private theorem mapChain_single (σ : Canon.SingularSimplex X n) (a : ℤ) :
    mapChain n (single (ofMap σ) a) = single σ a :=
  (Finsupp.domLCongr_single _ _ _).trans (congrArg (single · a) (Equiv.apply_symm_apply _ _))

/-- Chains on maps are integral chains read with scalars in `ℤ`. -/
private theorem mapChain_eq_scalarChain (z : singularChain X n) :
    mapChain n z = Canon.scalarChain ℤ n (otherChainEquiv X n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    obtain ⟨σ, rfl⟩ : ∃ σ, ofMap σ = s := ⟨_, ofMap_toMap s⟩
    rw [mapChain_single, otherChainEquiv_single_ofMap, map_zsmul, Canon.scalarChain_toChain,
      Finsupp.smul_single_one]

/-- Passing to chains on maps commutes with the boundaries. -/
private theorem mapChain_boundary (z : singularChain X (n + 1)) :
    mapChain n (singularChainBoundary X (n + 1) z) =
      (Canon.EdgeTwist.trivial X ℤ).boundary n (mapChain (n + 1) z) := by
  rw [mapChain_eq_scalarChain, mapChain_eq_scalarChain, otherChainEquiv_boundary,
    Canon.boundary_scalarChain]

/-- A chain is carried by a subset exactly when the chain on maps is. -/
private theorem mapChain_mem_within_iff {S : Set X} (z : singularChain X n) :
    mapChain n z ∈ Canon.twistedWithin ℤ S n ↔ z ∈ singularChainsIn X S n := by
  have hc : ∀ σ, mapChain n z σ = z (ofMap σ) := fun _ => rfl
  rw [mem_singularChainsIn_iff]
  constructor
  · intro h s hs t
    refine h (a := toMap s) ?_ ⟨t, rfl⟩
    rw [Finsupp.mem_support_iff] at hs
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hc, ofMap_toMap]
    exact hs
  · intro h σ hσ
    rintro _ ⟨t, rfl⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hc] at hσ
    have := h (ofMap σ) (Finsupp.mem_support_iff.2 hσ) t
    rwa [toMap_ofMap] at this

/-- Capping by front faces is the cap product on maps of the standard simplex. -/
private theorem mapChain_frontCapChain {q p : ℕ} (h : q + p = n) (α : singularCochain X ℤ q)
    (z : singularChain X n) :
    mapChain p (frontCapChain q p n α z) = (Canon.EdgeTwist.trivial X ℤ).cap h
      (fun σ => α (ofMap σ)) (mapChain n z) := by
  subst h
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    obtain ⟨τ, rfl⟩ : ∃ τ, ofMap τ = s := ⟨_, ofMap_toMap s⟩
    rw [mapChain_single, ← Finsupp.smul_single_one τ a, map_smul, Canon.EdgeTwist.cap_single,
      Canon.EdgeTwist.realize_single, Canon.trivial_height, Units.val_one, frontCapChain,
      linearCombination_single, map_smul]
    simp only [one_smul]
    have key : ∀ {k : ℕ} (f : ⦋k⦌ ⟶ ⦋q + p⦌) (g : Fin (k + 1) → Fin (q + p + 1)),
        (∀ i, ((f.toOrderHom i : Fin (q + p + 1)) : ℕ) = g i) →
        (TopCat.toSSet.obj (TopCat.of X)).map f.op (ofMap τ) =
          ofMap (τ.comp (Canon.affineSimplex (Canon.simplexVertex ∘ g))) :=
      fun f g hfg => ext_toMap fun t => by
        rw [toMap_ofMap]
        refine congrArg τ ?_
        rw [← funext fun i => Fin.ext (hfg i)]
        exact Canon.map_eq_affineSimplex _ t
    rw [key (frontFace q (q + p)) (Canon.frontIndex (k := q) (n := q + p) (by omega))
        (fun i => Nat.min_eq_left (by have := i.isLt; simp only [SimplexCategory.len_mk] at this; omega)),
      key (backFace p (q + p)) (Canon.backIndex (k := q) (m := p) rfl)
        (fun i => by
          have := i.isLt
          simp only [SimplexCategory.len_mk] at this
          change q + p - (p - (i : ℕ)) = q + (i : ℕ)
          omega), mapChain_single, Finsupp.smul_single_one]

/-- The cap product by front faces with a push-forward is the push-forward of the cap product
with the pull-back. -/
private theorem frontCapChain_singularChainPush {M : Type} [TopologicalSpace M] (q p n : ℕ)
    (f : C(M, X)) (α : singularCochain X ℤ q) (μ : singularChain M n) :
    frontCapChain q p n α (singularChainPush n f μ) =
      singularChainPush p f (frontCapChain q p n (singularCochainMap ℤ ℤ q f α) μ) := by
  refine LinearMap.congr_fun (f := (frontCapChain q p n α).comp (singularChainPush n f))
    (g := (singularChainPush p f).comp (frontCapChain q p n (singularCochainMap ℤ ℤ q f α)))
    ?_ μ
  refine Finsupp.lhom_ext fun s r => ?_
  simp only [LinearMap.comp_apply, singularChainPush_single, frontCapChain,
    Finsupp.linearCombination_single, map_zsmul]
  congr 1

/-- Reversing twice is the identity. -/
private theorem reversal_reversal (q : ℕ) (φ : singularCochain X ℤ q) :
    reversal q (reversal q φ) = φ := by
  funext s
  rw [reversal, reversal, smul_smul, revSign_mul_self, one_smul,
    pull_pull (f := rev q) (g := rev q) (fun k _ => Nat.sub_le q k),
    pull_of_forall_eq fun k hk => by simp only [Function.comp_apply, rev]; omega]

/-- Reversal commutes with pulling back. -/
private theorem singularCochainMap_reversal {M : Type} [TopologicalSpace M] (q : ℕ) (f : C(M, X))
    (φ : singularCochain X ℤ q) :
    singularCochainMap ℤ ℤ q f (reversal q φ) = reversal q (singularCochainMap ℤ ℤ q f φ) :=
  rfl

variable [T2Space X] [CompactSpace X] {M : Type} [TopologicalSpace M]

/-- **Classes that die in the interior are cap products.**  A cycle of the boundary whose image
bounds is homologous to the cap product of the restriction of a cocycle with the boundary of the
relative fundamental chain. -/
theorem exists_cocycle_capChain_sub_eq_boundary
    (hX : Canon.IsTopologicalManifoldWithBoundary 4 X) {j : C(M, X)} (hj : Topology.IsEmbedding j)
    (hr : Set.range j = Canon.manifoldBoundary 4 X) {μ : singularChain X 4}
    (hgen : ∀ x, Canon.IsLocalGenerator (Canon.manifoldBoundary 4 X) x
      (Canon.scalarChain ℤ 4 (otherChainEquiv X 4 μ)))
    {zM : singularChain M 3} (hzM : singularChainBoundary M 3 zM = 0)
    (hμ : singularChainBoundary X 4 μ = singularChainPush 3 j zM)
    {c : singularChain M 1} (hc : singularChainBoundary M 1 c = 0)
    {B : singularChain X 2} (hB : singularChainBoundary X 2 B = singularChainPush 1 j c) :
    ∃ η : singularCochain X ℤ 2, singularCoboundary ℤ X ℤ 2 η = 0 ∧
      ∃ a : singularChain M 2, singularChainBoundary M 2 a =
        capChain 1 2 3 (singularCochainMap ℤ ℤ 2 j η) zM - c := by
  have hbd : (Canon.EdgeTwist.trivial X ℤ).boundary 3 (mapChain 4 μ) ∈
      Canon.twistedWithin ℤ (Canon.manifoldBoundary 4 X) 3 := by
    rw [← mapChain_boundary, mapChain_mem_within_iff, hμ, ← hr]
    exact singularChainPush_mem_singularChainsIn_of_forall 3 j Set.mem_range_self zM
  have hac := Canon.EdgeTwist.capTheory_isAcyclicOn_univ_of_isLocalGenerator
    (Canon.EdgeTwist.trivial (Set.univ : Set X) ℤ) (m := 2) hX isOpen_univ hbd
    fun x _ => (mapChain_eq_scalarChain μ).symm ▸ hgen x
  have hBz : (Canon.EdgeTwist.trivial X ℤ).boundary 1 (mapChain 2 B) ∈
      Canon.twistedWithin ℤ (Canon.manifoldBoundary 4 X) 1 := by
    rw [← mapChain_boundary, mapChain_mem_within_iff, hB, ← hr]
    exact singularChainPush_mem_singularChainsIn_of_forall 1 j Set.mem_range_self c
  obtain ⟨φ, hφ, w, hw⟩ := Canon.EdgeTwist.exists_relCap_sub_eq_boundary (k := 2) (j := 1)
    hbd hac rfl hBz
  let φ' : singularCochain X ℤ 2 := fun s => φ (toMap s)
  have hφ'e : (fun σ => φ' (ofMap σ)) = φ := funext fun σ => congrArg φ (toMap_ofMap σ)
  have hφ' : singularCoboundary ℤ X ℤ 2 φ' = 0 := funext fun s => by
    have h := congrFun (coboundary_comp_ofMap (R := ℤ) φ') (toMap s)
    rw [hφ'e, hφ, ofMap_toMap] at h
    exact h.symm
  obtain ⟨w', rfl⟩ := (mapChain (X := X) 3).surjective w
  rw [← hφ'e, ← mapChain_frontCapChain, ← mapChain_boundary, ← map_sub, ← map_sub,
    mapChain_mem_within_iff, ← hr] at hw
  obtain ⟨v, hv⟩ := exists_singularChainPush_eq_of_isEmbedding hj hw
  -- the boundary of the relation
  have hfc : singularChainBoundary X 2 (frontCapChain 2 2 4 φ' μ) =
      singularChainPush 1 j (frontCapChain 2 1 3 (singularCochainMap ℤ ℤ 2 j φ') zM) := by
    refine (mapChain 1).injective ?_
    rw [mapChain_boundary, mapChain_frontCapChain (show 2 + 2 = 4 from rfl),
      (Canon.EdgeTwist.trivial X ℤ).boundary_cap (k := 2) (m := 1), Canon.EdgeTwist.trivial_inv,
      hφ'e, hφ, map_zero, LinearMap.zero_apply, sub_zero, ← frontCapChain_singularChainPush,
      mapChain_frontCapChain (show 2 + 1 = 3 from rfl), hφ'e, ← hμ, mapChain_boundary]
    norm_num
  have hv' : singularChainBoundary M 2 v =
      frontCapChain 2 1 3 (singularCochainMap ℤ ℤ 2 j φ') zM - c := by
    refine singularChainPush_injective 1 hj.injective ?_
    refine (singularChainBoundary_singularChainPush 2 j v).symm.trans ?_
    rw [hv, map_sub, map_sub, hfc, hB, map_sub,
      singularChainBoundary_singularChainBoundary 1 w', sub_zero]
  have hfz : singularChainBoundary M 1
      (frontCapChain 2 1 3 (singularCochainMap ℤ ℤ 2 j φ') zM) = 0 := by
    rw [← sub_add_cancel (frontCapChain 2 1 3 (singularCochainMap ℤ ℤ 2 j φ') zM) c, ← hv',
      map_add, singularChainBoundary_singularChainBoundary 0 v, hc, add_zero]
  refine ⟨reversal 2 φ', mem_singularCocycles.1
    (reversal_mem_singularCocycles (mem_singularCocycles.2 hφ')), ?_⟩
  rw [singularCochainMap_reversal]
  have hα : singularCoboundary ℤ M ℤ 2 (reversal 2 (singularCochainMap ℤ ℤ 2 j φ')) = 0 :=
    mem_singularCocycles.1 (reversal_mem_singularCocycles (mem_singularCocycles.2
      (by rw [← singularCochainMap_singularCoboundary, hφ', map_zero])))
  obtain ⟨u, hu⟩ := exists_boundary_eq_capChain_sub_frontCap 0 2 2 rfl hα hzM
    (by rw [reversal_reversal]; exact hfz)
  refine ⟨u + v, ?_⟩
  rw [map_add, hu, hv', reversal_reversal]
  norm_num

end AlgebraicTopology

end
