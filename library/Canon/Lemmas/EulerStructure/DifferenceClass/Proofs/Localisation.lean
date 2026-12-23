/-
Differences of Euler structures of fields which agree outside a compact part of an open set.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.ArcChain
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.Classification
import Canon.Lemmas.Manifold3.SurgeryTransfer
import Canon.Lemmas.Manifold3.SurgeryTransfer.Basic
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.EulerStructure.DifferenceClass.CapResidue

/-!
# Localisation of differences of Euler structures

Let a map to first homology send the structures of fields to classes whose differences are, up to
one invertible multiple, those of the cap products of the cochains of the fields.  If two fields
agree outside a closed part of an open set, the difference of their values is a class of that set,
and it only depends on the two fields on that set.

## Main results

* `AlgebraicTopology.capChain_sub_sub_mem_range`: differences of cap products are local.
* `AlgebraicTopology.exists_map_incl_eq_cycleClass`: cycles carried by a set.
* `SmoothEulerStructure.sub_mem_range_of_eqOn`: the difference is a class of the set.
* `SmoothEulerStructure.sub_eq_sub_of_eqOn`: it only depends on the fields there.
-/

universe u

open Set AlgebraicTopology SingularSimplex SingularHomology SpinorCocycle FloerAnalysis.SpinClass
open scoped Manifold ContDiff Simplicial

noncomputable section

/-- A subgroup of a finitely generated abelian group holds the preimages of its elements under
the multiplication by an integer which is onto. -/
theorem AddSubgroup.mem_of_zsmul_mem {A : Type*} [AddCommGroup A] [hA : AddGroup.FG A]
    (S : AddSubgroup A) {m : ℤ} (hm : Function.Surjective fun x : A => m • x) {x : A}
    (hx : m • x ∈ S) : x ∈ S := by
  have := Module.Finite.iff_addGroup_fg.2 hA
  set p := AddSubgroup.toIntSubmodule S
  have hs : Function.Surjective (m • (LinearMap.id : (A ⧸ p) →ₗ[ℤ] A ⧸ p)) := fun y => by
    obtain ⟨a, rfl⟩ := p.mkQ_surjective y
    obtain ⟨b, hb⟩ := hm a
    exact ⟨p.mkQ b, by rw [← hb]; exact (map_zsmul p.mkQ m b).symm⟩
  have h : p.mkQ x = 0 := OrzechProperty.injective_of_surjective_endomorphism _ hs (by
    rw [map_zero]
    show m • p.mkQ x = 0
    rw [← map_zsmul]
    exact (Submodule.Quotient.mk_eq_zero p).2 hx)
  exact (Submodule.Quotient.mk_eq_zero p).1 h

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- **The difference of two cap products is local.**  If two cochains agree off a closed part `K`
of an open set `W`, as do two others, and the first two agree with the others on `W`, then the
two differences of cap products with a cycle differ by a boundary. -/
theorem capChain_sub_sub_mem_range {W K : Set X} (hW : IsOpen W) (hK : IsClosed K) (hKW : K ⊆ W)
    {α β α' β' : singularCochain X ℤ 2} (hαβ : ∀ τ, (∀ t, toMap τ t ∉ K) → α τ = β τ)
    (hαβ' : ∀ τ, (∀ t, toMap τ t ∉ K) → α' τ = β' τ)
    (hαα' : ∀ τ, (∀ t, toMap τ t ∈ W) → α τ = α' τ)
    (hββ' : ∀ τ, (∀ t, toMap τ t ∈ W) → β τ = β' τ)
    (hα : singularCoboundary ℤ X ℤ 2 α = 0) (hβ : singularCoboundary ℤ X ℤ 2 β = 0)
    (hα' : singularCoboundary ℤ X ℤ 2 α' = 0) (hβ' : singularCoboundary ℤ X ℤ 2 β' = 0)
    {μ : singularChain X 3} (hμ : singularChainBoundary X 3 μ = 0) :
    capChain 1 2 3 α μ - capChain 1 2 3 β μ -
        (capChain 1 2 3 α' μ - capChain 1 2 3 β' μ) ∈
      LinearMap.range (singularChainBoundary X 2) := by
  set γ := α - β - (α' - β') with hγ
  rw [← capChain_sub_left 1 2 3, ← capChain_sub_left 1 2 3, ← capChain_sub_left 1 2 3, ← hγ]
  obtain ⟨μ', -, hs, w, hw⟩ := exists_isSmallFor hW hK.isOpen_compl
    (eq_univ_of_forall fun x => (em (x ∈ K)).imp (fun h => hKW h) id) hμ
  have hcl : singularCoboundary ℤ X ℤ 2 γ = 0 := by
    simp [hγ, map_sub, hα, hβ, hα', hβ']
  have h0 : capChain 1 2 3 γ μ' = 0 := by
    rw [capChain, Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    refine Eq.trans (congrArg _ ?_) (smul_zero _)
    rcases hs σ hσ with h | h
    · simp [hγ, hαα' _ (toMap_map_mem h _), hββ' _ (toMap_map_mem h _)]
    · simp [hγ, hαβ _ (toMap_map_mem h _), hαβ' _ (toMap_map_mem h _)]
  refine ⟨_, (capChain_singularChainBoundary 1 2 4 rfl γ hcl w).symm.trans ?_⟩
  rw [hw, map_sub, h0, sub_zero]

/-- A cycle carried by a set is the image of a class of the set. -/
theorem exists_map_incl_eq_cycleClass {W : Set X} {c : singularChain X 1}
    (hc : c ∈ singularChainsIn X W 1) (h0 : singularChainBoundary X 1 c = 0) :
    ∃ g : integralH1 W, integralH1.map ⟨Subtype.val, continuous_subtype_val⟩ g =
      cycleClass ℤ (singularChainComplexB ℤ X) 1
        ((singularChainLinearEquivFinsupp ℤ X 1).symm c) := by
  let i : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨c', rfl⟩ : ∃ c' : singularChain W 1, singularChainPush 1 i c' = c :=
    exists_singularChainPush_eq_of_isEmbedding Topology.IsEmbedding.subtypeVal (by
      rwa [show range i = W from Subtype.range_coe])
  have h0' : singularChainBoundary W 1 c' = 0 := singularChainPush_injective 0
    (f := i) Subtype.val_injective (by
      rw [map_zero, ← h0, singularChainBoundary_singularChainPush])
  exact ⟨_, homologyMap_cycleClass_symm i c' h0'⟩

end AlgebraicTopology

namespace SmoothEulerStructure

variable {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {M : Type u} [TopologicalSpace M] {Φ : N ≃ₜ M} {μ : singularChain N 3}
  (hμ : singularChainBoundary N 3 μ = 0)
  {D : SmoothEulerStructure (𝓡 3) N → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} {m : ℤ}
  (hm : Function.Bijective (fun h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) => m • h))
  (hD : ∀ (v v' : ∀ x : N, TangentSpace (𝓡 3) x) (hv : IsRelativeVectorField (𝓡 3) v)
    (hv' : IsRelativeVectorField (𝓡 3) v') (w : (singularChainComplexB ℤ M).cycles 1),
    ((singularChainComplexB ℤ M).iCycles 1).hom w = singularChainTransfer Φ 1
      (capChain 1 2 3 (cochain (fieldMap he v hv)) μ -
        capChain 1 2 3 (cochain (fieldMap he v' hv')) μ) →
    ((singularChainComplexB ℤ M).homologyπ 1).hom w = m • (D (mk v hv) - D (mk v' hv')))
  {W K : Set N} (hW : IsOpen W) (hK : IsClosed K) (hKW : K ⊆ W)
  {v v' : ∀ x : N, TangentSpace (𝓡 3) x} {hv : IsRelativeVectorField (𝓡 3) v}
  {hv' : IsRelativeVectorField (𝓡 3) v'} (heq : ∀ x ∉ K, v x = v' x)

include hμ hD in
/-- The class of a chain homologous to the difference of the cap products. -/
theorem zsmul_sub_eq_of_mem_range {c : singularChain N 1}
    (hc : capChain 1 2 3 (cochain (fieldMap he v hv)) μ -
      capChain 1 2 3 (cochain (fieldMap he v' hv')) μ - c ∈
        LinearMap.range (singularChainBoundary N 2)) :
    singularChainBoundary N 1 c = 0 ∧
      m • (D (mk v hv) - D (mk v' hv')) = singularHomologyCongr ℤ Φ 1
        (cycleClass ℤ (singularChainComplexB ℤ N) 1
          ((singularChainLinearEquivFinsupp ℤ N 1).symm c)) := by
  set d := capChain 1 2 3 (cochain (fieldMap he v hv)) μ -
    capChain 1 2 3 (cochain (fieldMap he v' hv')) μ
  have hcyc : ∀ (u : ∀ x : N, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u),
      singularChainBoundary N 1 (capChain 1 2 3 (cochain (fieldMap he u hu)) μ) = 0 :=
    fun u hu => singularChainBoundary_capChain_eq_zero 1 2 3 rfl (cochain (fieldMap he u hu))
      (singularCoboundary_cochain_fieldMap he hu) μ hμ
  have hd : singularChainBoundary N 1 d = 0 := by rw [map_sub, hcyc, hcyc, sub_zero]
  obtain ⟨a, ha⟩ := hc
  have h0 : singularChainBoundary N 1 c = 0 := by
    have e := congrArg (singularChainBoundary N 1) ha
    rw [singularChainBoundary_singularChainBoundary_succ 1 a, map_sub, hd, zero_sub] at e
    exact neg_eq_zero.1 e.symm
  refine ⟨h0, ?_⟩
  have hz := isCycle_singularChainLinearEquivFinsupp_symm d hd
  obtain ⟨w, hw⟩ := Torsion.exists_cycle_of_d_eq_zero (singularChainComplexB ℤ M) 0
    (singularChainTransfer Φ 1 d) (by rw [d_singularChainTransfer, hd, map_zero])
  rw [← hD v v' hv hv' w hw, ← (cycleClass_symm_eq_iff d c hd h0).2 ⟨a, ha⟩,
    cycleClass_of_isCycle ℤ 1 _ hz]
  refine (singularHomologyCongr_homologyπ Φ 1 _ w (hw.trans ?_)).symm
  exact congrArg (singularChainCongr ℤ Φ 1) (iCycles_moduleCatCyclesIso_inv ℤ 1 _ hz).symm

include hμ hm hD hW hK hKW heq in
/-- **The difference is a class of the set.** -/
theorem sub_mem_range_of_eqOn [AddGroup.FG
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))] :
    D (mk v hv) - D (mk v' hv') ∈ ((singularHomologyCongr ℤ Φ 1).toLinearMap.comp
      (integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ : C(W, N)))).toAddMonoidHom.range := by
  obtain ⟨_, hb, c, hc, hdc⟩ := Submodule.mem_sup.1 (capChain_sub_capChain_mem hW hK hKW
    (α := cochain (fieldMap he v hv)) (β := cochain (fieldMap he v' hv'))
    (fun τ hτ => cochain_congr fun t => congrArg (frameCoord he _) (heq _ (hτ t)))
    (singularCoboundary_cochain_fieldMap he hv) (singularCoboundary_cochain_fieldMap he hv') hμ)
  obtain ⟨h0, h⟩ := zsmul_sub_eq_of_mem_range hμ hD (c := c) (by
    rw [← hdc, add_sub_cancel_right]
    exact hb)
  obtain ⟨g, hg⟩ := exists_map_incl_eq_cycleClass hc h0
  exact AddSubgroup.mem_of_zsmul_mem _ hm.2
    ⟨g, (congrArg (singularHomologyCongr ℤ Φ 1) hg).trans h.symm⟩

include hμ hm hD hW hK hKW heq in
/-- **The difference only depends on the fields on the set.** -/
theorem sub_eq_sub_of_eqOn {y y' : ∀ x : N, TangentSpace (𝓡 3) x}
    {hy : IsRelativeVectorField (𝓡 3) y} {hy' : IsRelativeVectorField (𝓡 3) y'}
    (heq' : ∀ x ∉ K, y x = y' x) (hvy : EqOn v y W) (hvy' : EqOn v' y' W) :
    D (mk v hv) - D (mk v' hv') = D (mk y hy) - D (mk y' hy') := by
  have h := capChain_sub_sub_mem_range hW hK hKW
    (α := cochain (fieldMap he v hv)) (β := cochain (fieldMap he v' hv'))
    (α' := cochain (fieldMap he y hy)) (β' := cochain (fieldMap he y' hy'))
    (fun τ hτ => cochain_congr fun t => congrArg (frameCoord he _) (heq _ (hτ t)))
    (fun τ hτ => cochain_congr fun t => congrArg (frameCoord he _) (heq' _ (hτ t)))
    (fun τ hτ => cochain_congr fun t => congrArg (frameCoord he _) (hvy (hτ t)))
    (fun τ hτ => cochain_congr fun t => congrArg (frameCoord he _) (hvy' (hτ t)))
    (singularCoboundary_cochain_fieldMap he hv) (singularCoboundary_cochain_fieldMap he hv')
    (singularCoboundary_cochain_fieldMap he hy) (singularCoboundary_cochain_fieldMap he hy') hμ
  obtain ⟨-, h1⟩ := zsmul_sub_eq_of_mem_range hμ hD h
  obtain ⟨-, h2⟩ := zsmul_sub_eq_of_mem_range hμ hD (v := y) (v' := y') (hv := hy) (hv' := hy')
    (c := capChain 1 2 3 (cochain (fieldMap he y hy)) μ -
      capChain 1 2 3 (cochain (fieldMap he y' hy')) μ) (by rw [sub_self]; exact zero_mem _)
  exact hm.1 (h1.trans h2.symm)

end SmoothEulerStructure

end
