/-
Cocycles of an end which extend over an open part of the manifold.
-/
import Canon.Lemmas.Duality.CocycleExtension
import Canon.Lemmas.Duality.Oriented.EndLagrangian

/-!
# Extending the cocycles of an end inside an open set

Let `P` be an oriented manifold of dimension `n + 1` with an end `β : ℝ × V → P` and let `U` be
an open subset of `P` which meets the slices of the end in the open subset `S` of `V`.  A cocycle
`b` of `V` with compact support in `S` extends to a cocycle of `P` supported in a closed subset of
`U` exactly when it is orthogonal to the restrictions of the cocycles on `U` of the complementary
degree.  This is the duality of `U`, read through the coboundary of the spreading of `b`.

## Main results

* `AlgebraicTopology.End.exists_extension`: orthogonal cocycles extend.
* `AlgebraicTopology.End.cupPairing_eq_zero_of_extension`: cocycles which extend are orthogonal.
-/

open CategoryTheory Simplicial Opposite Set Topology

noncomputable section

namespace AlgebraicTopology

section Product

variable {X : Type} [TopologicalSpace X]

/-- A simplex in a set has its faces there. -/
theorem forall_toMap_map_mem {S : Set X} {k m : ℕ} (g : ⦋k⦌ ⟶ ⦋m⦌)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌} (hσ : ∀ t, SingularSimplex.toMap σ t ∈ S) :
    ∀ t, SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map g.op σ) t ∈ S := fun t => by
  rw [SingularSimplex.toMap_map_op_apply]
  exact hσ _

/-- A cocycle on an open set `S` which vanishes on the simplices off a closed subset `K` of `S`
agrees on the simplices in `S` with a cocycle of the whole space supported in `K`. -/
theorem exists_cocycle_extension {S K : Set X} (hS : IsOpen S) (hK : IsClosed K) (hKS : K ⊆ S)
    {m : ℕ} {φ : singularCochain X ℚ m} (hφ : φ ∈ cocyclesOn S m)
    (hφK : IsVanishingOn φ (S ∩ Kᶜ)) :
    ∃ γ ∈ singularCocyclesB ℚ X ℚ m, IsVanishingOn γ Kᶜ ∧ IsVanishingOn (γ - φ) S :=
  exists_singularCoboundary_eq_zero hS hK hKS (mem_cocyclesOn.1 hφ) hφK

/-- The cup product of a cocycle on an open set `S` with a cocycle supported in a closed subset
`K` of `S` agrees on the simplices in `S` with a cocycle of the whole space supported in `K`. -/
theorem exists_cocycle_eq_cochainCupAux {S K : Set X} (hS : IsOpen S) (hK : IsClosed K)
    (hKS : K ⊆ S) {p q : ℕ} {ξ : singularCochain X ℚ p} (hξ : ξ ∈ cocyclesOn S p)
    {b : singularCochain X ℚ q} (hb : singularCoboundary ℚ X ℚ q b = 0)
    (hbK : IsVanishingOn b Kᶜ) :
    ∃ γ ∈ singularCocyclesB ℚ X ℚ (p + q), IsVanishingOn γ Kᶜ ∧
      IsVanishingOn (γ - cochainCupAux (LinearMap.mul ℚ ℚ) p q (p + q) ξ b) S :=
  exists_cocycle_extension hS hK hKS
    (by
      rw [mem_cocyclesOn, singularCoboundary_cochainCupAux, hb, map_zero, smul_zero, add_zero]
      exact IsVanishingOn.cochainCupAux_left _ q _ b (mem_cocyclesOn.1 hξ))
    ((IsVanishingOn.cochainCupAux_right _ p _ ξ hbK).mono inter_subset_right)

/-- A cochain that vanishes on the simplices of two sets vanishes on a chain made of them. -/
theorem linearCombination_eq_zero_of_forall_support {k : ℕ} {φ : singularCochain X ℚ k}
    {c : singularChain X k} (h : ∀ σ ∈ c.support, φ σ = 0) :
    Finsupp.linearCombination ℤ φ c = 0 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun σ hσ => by rw [h σ hσ, smul_zero]

end Product

namespace End

variable {V P : Type} [TopologicalSpace V] [TopologicalSpace P] {β : C(ℝ × V, P)}
  (hβ : IsOpenEmbedding β) [T2Space P] [T2Space V] [CompactSpace V] {n p q : ℕ}
  {O : singularChain V n → V → Prop} {O' : singularChain P (n + 1) → P → Prop}
  {U : Set P} {S : Set V}

include hβ in
omit [T2Space P] [T2Space V] [CompactSpace V] in
/-- The part of the end of nonpositive height over a closed set is closed. -/
theorem isClosed_image_Iic_prod (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ)))
    {K : Set V} (hK : IsClosed K) (a : ℝ) : IsClosed (β '' (Iic a ×ˢ K)) := by
  have h : β '' (Iic a ×ˢ K) = β '' (Iic a ×ˢ univ) ∩ (β '' (univ ×ˢ Kᶜ))ᶜ := by
    ext x
    constructor
    · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      refine ⟨⟨(t, v), ⟨ht, mem_univ v⟩, rfl⟩, ?_⟩
      rintro ⟨⟨t', v'⟩, ⟨-, hv'⟩, he⟩
      exact hv' ((Prod.ext_iff.1 (hβ.injective he)).2 ▸ hv)
    · rintro ⟨⟨⟨t, v⟩, ⟨ht, -⟩, rfl⟩, hx⟩
      exact ⟨(t, v), ⟨ht, by_contra fun hv => hx ⟨(t, v), ⟨mem_univ t, hv⟩, rfl⟩⟩, rfl⟩
  rw [h]
  exact (hclosed a).inter (hβ.isOpenMap _ (isOpen_univ.prod hK.isOpen_compl)).isClosed_compl

omit [T2Space P] [T2Space V] [CompactSpace V] in
/-- A cocycle on an open set pulls back on the slice to a cocycle on the trace. -/
theorem singularCochainMap_slice_mem_cocyclesOn {j : ℕ}
    (hU : ∀ t v, β (t, v) ∈ U ↔ v ∈ S) {Ξ : singularCochain P ℚ j} (hΞ : Ξ ∈ cocyclesOn U j)
    (t : ℝ) : singularCochainMap ℚ ℚ j (slice β t) Ξ ∈ cocyclesOn S j := by
  rw [mem_cocyclesOn, ← singularCochainMap_singularCoboundary]
  exact (IsVanishingOn.singularCochainMap ℚ (slice β t) (mem_cocyclesOn.1 hΞ)).mono
    fun v hv => (hU t v).2 hv

omit [T2Space P] [T2Space V] [CompactSpace V] in
/-- Where the spreading of `b` is used, a cocycle on `U` may be replaced by the cocycle pulled
back from its slice. -/
theorem linearCombination_cup_negIncl (hU : ∀ t v, β (t, v) ∈ U ↔ v ∈ S) {p : ℕ}
    {Ξ : singularCochain P ℚ p} (hΞ : Ξ ∈ cocyclesOn U p) {b : singularCochain V ℚ q}
    (hb : singularCoboundary ℚ V ℚ q b = 0) {K : Set V} (hbK : IsVanishingOn b Kᶜ)
    {γ : singularCochain V ℚ (p + q)} (hγK : IsVanishingOn γ Kᶜ)
    (hγS : IsVanishingOn (γ - cochainCupAux (LinearMap.mul ℚ ℚ) p q (p + q)
      (singularCochainMap ℚ ℚ p (slice β (-1)) Ξ) b) S)
    {c : singularChain (NegPart V) (p + q)} (hc : singularChainBoundary (NegPart V) (p + q) c = 0)
    (hcsupp : ∀ σ ∈ c.support, (∀ t, (SingularSimplex.toMap σ t).1.2 ∈ S) ∨
      ∀ t, (SingularSimplex.toMap σ t).1.2 ∈ Kᶜ) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) p q (p + q)
        (singularCochainMap ℚ ℚ p (negIncl β) Ξ) (singularCochainMap ℚ ℚ q negProj b)) c =
      Finsupp.linearCombination ℤ γ (singularChainPush (p + q) negProj c) := by
  set T : Set (NegPart V) := negProj ⁻¹' S with hT
  set ξ := singularCochainMap ℚ ℚ p (slice β (-1)) Ξ with hξ
  set A := singularCochainMap ℚ ℚ p (negIncl β) Ξ
  set A' := singularCochainMap ℚ ℚ p negProj ξ
  set B := singularCochainMap ℚ ℚ q negProj b
  have hB : singularCoboundary ℚ (NegPart V) ℚ q B = 0 := by
    rw [← singularCochainMap_singularCoboundary, hb, map_zero]
  -- on `T` the two first factors differ by a coboundary
  have hcob : A - A' ∈ coboundariesOn T p := by
    refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun d hdT hd => ?_
    rw [linearCombination_sub_cochain, linearCombination_singularCochainMap_eq,
      linearCombination_singularCochainMap_eq, linearCombination_singularCochainMap_eq,
      ← singularChainPush_comp, sub_eq_zero]
    obtain ⟨d', hd'⟩ := exists_singularChainPush_eq_of_isEmbedding
      (f := subsetInclusion T) IsEmbedding.subtypeVal (c := d) (by
        rwa [show range (subsetInclusion T) = T from Subtype.range_coe])
    have hdd' : singularChainBoundary T p d' = 0 := by
      refine singularChainPush_injective _ (f := subsetInclusion T) Subtype.val_injective ?_
      rw [← singularChainBoundary_singularChainPush, hd', hd, map_zero]
    let H : C(unitInterval × T, P) := β.comp
      ⟨fun r => ((1 - (r.1 : ℝ)) * r.2.1.1.1 + (r.1 : ℝ) * (-1), r.2.1.1.2), by fun_prop⟩
    have h0 : homotopySlice H 0 = (negIncl β).comp (subsetInclusion T) :=
      ContinuousMap.ext fun r => by
        change β ((1 - ((0 : unitInterval) : ℝ)) * r.1.1.1 + ((0 : unitInterval) : ℝ) * (-1),
          r.1.1.2) = β r.1.1
        simp
    have h1 : homotopySlice H 1 = ((slice β (-1)).comp negProj).comp (subsetInclusion T) :=
      ContinuousMap.ext fun r => by
        change β ((1 - ((1 : unitInterval) : ℝ)) * r.1.1.1 + ((1 : unitInterval) : ℝ) * (-1),
          r.1.1.2) = β (-1, r.1.1.2)
        simp
    have h := linearCombination_singularChainPush_eq_of_homotopy H
      (fun r => (hU _ _).2 r.2.2) hΞ hdd'
    simp only [h0, h1, singularChainPush_comp, hd'] at h ⊢
    exact h.symm
  have hright : singularCochainMap ℚ ℚ (p + q) negProj γ =
      cochainCupAux (LinearMap.mul ℚ ℚ) p q (p + q) A' B +
        singularCochainMap ℚ ℚ (p + q) negProj
          (γ - cochainCupAux (LinearMap.mul ℚ ℚ) p q (p + q) ξ b) := by
    rw [map_sub, singularCochainMap_cochainCupAux]
    abel
  rw [← linearCombination_singularCochainMap_eq (R := ℚ), ← sub_eq_zero,
    ← linearCombination_sub_cochain]
  cases p with
  | zero =>
    refine linearCombination_eq_zero_of_forall_support fun σ hσ => ?_
    have hA := mem_coboundariesOn_zero.1 hcob
    rcases hcsupp σ hσ with hS | hK
    · have h1 := (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) q (0 + q) B hA) σ hS
      have h2 : singularCochainMap ℚ ℚ (0 + q) negProj
          (γ - cochainCupAux (LinearMap.mul ℚ ℚ) 0 q (0 + q) ξ b) σ = 0 :=
        hγS _ fun t => hS t
      simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply] at h1
      simp only [hright, Pi.sub_apply, Pi.add_apply, h2, add_zero]
      linarith
    · have h1 := (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) 0 (0 + q) A
        (IsVanishingOn.singularCochainMap ℚ negProj hbK)) σ hK
      have h2 : singularCochainMap ℚ ℚ (0 + q) negProj γ σ = 0 := hγK _ fun t => hK t
      simp only [Pi.sub_apply, h2, sub_zero]
      exact h1
  | succ i =>
    obtain ⟨h, hh⟩ := mem_coboundariesOn_succ.1 hcob
    -- the defect `d (h ∪ B)` vanishes on the cycle
    have hz : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) (i + 1) q (i + 1 + q)
        (singularCoboundary ℚ (NegPart V) ℚ i h) B) c = 0 := by
      have h1 := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
        (show i + 1 + q = i + q + 1 by omega) h B c
      rw [hB, map_zero, linearCombination_zero_cochain, smul_zero, add_zero, hc, map_zero] at h1
      exact h1.symm
    have key : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) (i + 1) q (i + 1 + q)
        A B - singularCochainMap ℚ ℚ (i + 1 + q) negProj γ -
        cochainCupAux (LinearMap.mul ℚ ℚ) (i + 1) q (i + 1 + q)
          (singularCoboundary ℚ (NegPart V) ℚ i h) B) c = 0 := ?_
    · rwa [linearCombination_sub_cochain, hz, sub_zero] at key
    refine linearCombination_eq_zero_of_forall_support fun σ hσ => ?_
    rcases hcsupp σ hσ with hS | hK
    · have h1 := (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) q (i + 1 + q) B hh) σ hS
      have h2 : singularCochainMap ℚ ℚ (i + 1 + q) negProj
          (γ - cochainCupAux (LinearMap.mul ℚ ℚ) (i + 1) q (i + 1 + q) ξ b) σ = 0 :=
        hγS _ fun t => hS t
      simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply] at h1
      simp only [hright, Pi.sub_apply, Pi.add_apply, h2, add_zero]
      linarith
    · have hBK : IsVanishingOn B (negProj ⁻¹' Kᶜ) :=
        IsVanishingOn.singularCochainMap ℚ negProj hbK
      have h1 := (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) (i + 1) (i + 1 + q) A hBK)
        σ hK
      have h3 := (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) (i + 1) (i + 1 + q)
        (singularCoboundary ℚ (NegPart V) ℚ i h) hBK) σ hK
      have h2 : singularCochainMap ℚ ℚ (i + 1 + q) negProj γ σ = 0 := hγK _ fun t => hK t
      simp only [Pi.sub_apply, h1, h2, h3, sub_zero]

/-- The pairing on an open subset of `V` as the value on the whole fundamental class. -/
theorem cupPairing_eq_linearCombination (hO : IsOrientation O) (hS : IsOpen S) (hpq : p + q = n)
    {ξ : singularCochain V ℚ p} (hξ : ξ ∈ cocyclesOn S p) {b : singularCochain V ℚ q}
    (hb : singularCoboundary ℚ V ℚ q b = 0) {K : Set V} (hK : IsCompact K) (hKS : K ⊆ S)
    (hbK : IsVanishingOn b Kᶜ) {γ : singularCochain V ℚ n}
    (hγ : γ ∈ singularCocyclesB ℚ V ℚ n) (hγK : IsVanishingOn γ Kᶜ)
    (hγS : IsVanishingOn (γ - cochainCupAux (LinearMap.mul ℚ ℚ) p q n ξ b) S)
    {z₀ : singularChain V n} (hz₀ : IsOrientedFundamentalChain O univ z₀) :
    Oriented.cupPairing O S ξ b = Finsupp.linearCombination ℤ γ z₀ := by
  obtain ⟨z, hz, hzsum⟩ := exists_isOrientedFundamentalChain_sum hO (isCompact_univ (X := V))
    (Finset.univ : Finset Bool) (W := fun r => cond r S Kᶜ)
    (fun r _ => by cases r <;> simp [hS, hK.isClosed.isOpen_compl])
    (fun x _ => by
      simp only [mem_iUnion, Finset.mem_univ, exists_const]
      exact (_root_.em (x ∈ K)).elim (fun h => ⟨true, hKS h⟩) fun h => ⟨false, h⟩)
  rw [Fintype.sum_bool] at hzsum
  have hzf : z false ∈ singularChainsIn V Kᶜ n := hz false
  have hzt : z true ∈ singularChainsIn V S n := hz true
  have hcomp : (univ : Set V)ᶜ ⊆ Kᶜ := by simp
  have hfund : IsOrientedFundamentalChain O K (z true) := by
    refine IsOrientedFundamentalChain.of_homologousRel hO (hzsum.mono (subset_univ K))
      ⟨0, -z false, Submodule.neg_mem _ hzf, ?_⟩
    rw [map_zero]
    abel
  rw [Oriented.cupPairing_eq hO hS hpq hξ hb hK hKS hbK hzt hfund]
  -- two fundamental chains of `V` give the same value
  obtain ⟨w, hw, u, hu, hwu⟩ := hzsum.exists_boundary_eq_of_mem hO isCompact_univ isOpen_univ
    subset_rfl hz₀ ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
    ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
  have hu0 : u = 0 := eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) hu hu
  have h := linearCombination_singularCoboundary_eq (R := ℚ) n γ w
  rw [LinearMap.mem_ker.1 hγ, linearCombination_zero_cochain, hwu, hu0, sub_zero, map_sub] at h
  rw [← sub_eq_zero.1 h.symm, map_add, hγK.linearCombination_eq_zero hzf, add_zero]
  exact ((sub_eq_zero.1 ((linearCombination_sub_cochain _ _ _).symm.trans
    (hγS.linearCombination_eq_zero hzt)))).symm

include hβ in
omit [T2Space V] [CompactSpace V] in
/-- A fundamental chain of the complement of the band with pieces in `U` and off a closed subset
`C` of `U`, and its boundary cycle. -/
theorem exists_split_chain (hO' : IsOrientation O') (hcpt : IsCompact (band β)ᶜ) (hUo : IsOpen U)
    {C : Set P} (hC : IsClosed C) (hCU : C ⊆ U) :
    ∃ (z₁ z₂ : singularChain P (n + 1)) (c : singularChain (NegPart V) n),
      z₁ ∈ singularChainsIn P U (n + 1) ∧ z₂ ∈ singularChainsIn P Cᶜ (n + 1) ∧
      IsOrientedFundamentalChain O' (band β)ᶜ (z₁ + z₂) ∧
      singularChainBoundary (NegPart V) n c = 0 ∧
      singularChainPush n (negIncl β) c = singularChainBoundary P (n + 1) (z₁ + z₂) ∧
      ∀ σ ∈ c.support, (∀ t, negIncl β (SingularSimplex.toMap σ t) ∈ U) ∨
        ∀ t, negIncl β (SingularSimplex.toMap σ t) ∈ Cᶜ := by
  classical
  obtain ⟨z, hz, hzsum⟩ := exists_isOrientedFundamentalChain_sum hO' hcpt
    (Finset.univ : Finset Bool) (W := fun r => cond r U Cᶜ)
    (fun r _ => by cases r <;> simp [hUo, hC.isOpen_compl])
    (fun x _ => by
      simp only [mem_iUnion, Finset.mem_univ, exists_const]
      exact (_root_.em (x ∈ C)).elim (fun h => ⟨true, hCU h⟩) fun h => ⟨false, h⟩)
  rw [Fintype.sum_bool] at hzsum
  obtain ⟨c, hc, hcz⟩ := exists_cycle hβ hzsum
  refine ⟨z true, z false, c, hz true, hz false, hzsum, hc, hcz, fun σ hσ => ?_⟩
  have hinj : Function.Injective (singularSimplexMap n (negIncl β)) :=
    singularSimplexMap_injective _ (hβ.injective.comp Subtype.val_injective)
  have hmem : singularSimplexMap n (negIncl β) σ ∈
      (singularChainBoundary P (n + 1) (z true + z false)).support := by
    rw [← hcz, singularChainPush, Finsupp.lmapDomain_apply, Finsupp.mem_support_iff,
      Finsupp.mapDomain_apply hinj]
    exact Finsupp.mem_support_iff.1 hσ
  rw [map_add] at hmem
  rcases Finset.mem_union.1 (Finsupp.support_add hmem) with h | h
  · exact Or.inl fun t =>
      (mem_singularChainsIn_iff _).1 (singularChainBoundary_mem_singularChainsIn (hz true)) _ h t
  · exact Or.inr fun t =>
      (mem_singularChainsIn_iff _).1 (singularChainBoundary_mem_singularChainsIn (hz false)) _ h t

omit [T2Space P] in
/-- On the boundary cycle of the band the product with a spreading of `b` is a multiple of the
pairing of `b` with the slice. -/
theorem exists_linearCombination_cup_eq_smul [PreconnectedSpace V] [Nonempty V]
    (hO : IsOrientation O) (hpq : p + q = n) (hS : IsOpen S) (hU : ∀ t v, β (t, v) ∈ U ↔ v ∈ S)
    {μ : V → ℚ} (hμ : IsLocallyConstant μ) {c : singularChain (NegPart V) n}
    (hkey : ∀ φ ∈ singularCocyclesB ℚ V ℚ n, ∀ z₀ : singularChain V n,
      IsOrientedFundamentalChain O univ z₀ →
        Finsupp.linearCombination ℤ φ (singularChainPush n negProj c) =
          Finsupp.linearCombination ℤ (scaleCochain μ φ) z₀)
    {Ξ : singularCochain P ℚ p} (hΞ : Ξ ∈ cocyclesOn U p) {Ψ : singularCochain P ℚ q}
    {b : singularCochain V ℚ q}
    (hneg : singularCochainMap ℚ ℚ q (negIncl β) Ψ = singularCochainMap ℚ ℚ q negProj b)
    (hb : singularCoboundary ℚ V ℚ q b = 0) {K : Set V} (hK : IsCompact K) (hKS : K ⊆ S)
    (hbK : IsVanishingOn b Kᶜ) (hc : singularChainBoundary (NegPart V) n c = 0)
    (hcsupp : ∀ σ ∈ c.support, (∀ t, (SingularSimplex.toMap σ t).1.2 ∈ S) ∨
      ∀ t, (SingularSimplex.toMap σ t).1.2 ∈ Kᶜ) :
    ∃ r : ℚ, Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) p q n Ξ Ψ)
        (singularChainPush n (negIncl β) c) =
      r * Oriented.cupPairing O S (singularCochainMap ℚ ℚ p (slice β (-1)) Ξ) b := by
  subst hpq
  obtain ⟨z₀, hz₀⟩ := exists_isOrientedFundamentalChain hO (isCompact_univ (X := V))
  have hξ := singularCochainMap_slice_mem_cocyclesOn hU hΞ (-1)
  obtain ⟨γ, hγ, hγK, hγS⟩ := exists_cocycle_eq_cochainCupAux hS hK.isClosed hKS hξ hb hbK
  refine ⟨μ (Classical.arbitrary V), ?_⟩
  have h1 := linearCombination_cup_negIncl hU hΞ hb hbK hγK hγS hc hcsupp
  have h5 : scaleCochain μ γ = μ (Classical.arbitrary V) • γ := funext fun σ => by
    rw [Pi.smul_apply, smul_eq_mul, scaleCochain,
      hμ.apply_eq_of_preconnectedSpace _ (Classical.arbitrary V)]
  rw [← linearCombination_singularCochainMap_eq (R := ℚ), singularCochainMap_cochainCupAux, hneg,
    h1, hkey γ hγ z₀ hz₀, h5, linearCombination_smul_cochain, smul_eq_mul,
    ← cupPairing_eq_linearCombination hO hS rfl hξ hb hK hKS hbK hγ hγK hγS hz₀]

include hβ in
/-- **Cocycles orthogonal to the restrictions extend.**  A cocycle `b` with compact support in
`S` which pairs to zero with the restrictions of the cocycles on `U` is, far down the end, the
restriction of a cocycle of `P` supported in a closed subset of `U`. -/
theorem exists_extension [PreconnectedSpace V] [Nonempty V] (hO : IsOrientation O)
    (hO' : IsOrientation O') (hn : n ≠ 0) (hpq : p + q = n)
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) (hcpt : IsCompact (band β)ᶜ)
    (hUo : IsOpen U) (hU : ∀ t v, β (t, v) ∈ U ↔ v ∈ S)
    {b : singularCochain V ℚ q} (hb : b ∈ compactSupportCocycles S q)
    (horth : ∀ Ξ ∈ cocyclesOn U p,
      Oriented.cupPairing O S (singularCochainMap ℚ ℚ p (slice β (-1)) Ξ) b = 0) :
    ∃ (ω : singularCochain P ℚ q) (C : Set P) (t₀ : ℝ), IsClosed C ∧ C ⊆ U ∧ t₀ ≤ 0 ∧
      singularCoboundary ℚ P ℚ q ω = 0 ∧ IsVanishingOn ω Cᶜ ∧
      ∀ σ, (∀ s, (SingularSimplex.toMap σ s).1.1 < t₀) →
        ω (singularSimplexMap q (negIncl β) σ) = b (singularSimplexMap q negProj σ) := by
  obtain ⟨⟨K, hK, hKS, hbK⟩, hbd⟩ := hb
  have hb' : b ∈ singularCocyclesB ℚ V ℚ q := hbd
  have hSo : IsOpen S := by
    have h : S = slice β (-1) ⁻¹' U := Set.ext fun v => (hU (-1) v).symm
    rw [h]
    exact hUo.preimage (slice β (-1)).continuous
  obtain ⟨χ, hχd, hχ, hχS⟩ := exists_spread hβ hb'
  set C : Set P := β '' (Iic 0 ×ˢ K) with hC
  have hCcl : IsClosed C := isClosed_image_Iic_prod hβ hclosed hK.isClosed 0
  have hCU : C ⊆ U := by
    rintro _ ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩
    exact (hU t v).2 (hKS hv)
  have hχC : IsVanishingOn χ Cᶜ := (hχS K hbK).mono (compl_subset_compl.2 (by
    rintro _ ⟨⟨⟨t, v⟩, ⟨ht, -⟩, rfl⟩, ⟨t', v'⟩, ⟨-, hv'⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hβ.injective he)
    exact ⟨(t', v'), ⟨le_of_lt (mem_Iio.1 ht), hv'⟩, rfl⟩))
  obtain ⟨Ψ, hΨd, hΨb, hΨC⟩ := exists_isVanishingOn_coboundary_union (R := ℚ) (isOpen_band hβ)
    hCcl.isOpen_compl χ hχd (hχC.singularCoboundary ℚ)
  have hΨC' : IsVanishingOn Ψ Cᶜ := by
    have h := hΨC.add hχC
    rwa [sub_add_cancel] at h
  have hneg : singularCochainMap ℚ ℚ q (negIncl β) Ψ = singularCochainMap ℚ ℚ q negProj b := by
    rw [← hχ, ← sub_eq_zero, ← map_sub]
    funext σ
    exact hΨb _ fun t => ⟨_, (SingularSimplex.toMap σ t).2, rfl⟩
  have hK₁ : IsVanishingOn (singularCoboundary ℚ P ℚ q Ψ) ((band β)ᶜ ∩ C)ᶜ := by
    rw [compl_inter, compl_compl]
    exact hΨd
  have hcs : singularCoboundary ℚ P ℚ q Ψ ∈ compactSupportCocycles U (q + 1) :=
    ⟨⟨(band β)ᶜ ∩ C, hcpt.inter_right hCcl, inter_subset_right.trans hCU, hK₁⟩,
      singularCoboundary_sq_apply ℚ P ℚ q Ψ⟩
  obtain ⟨z₁, z₂, c, hz₁, hz₂, hz, hc, hcz, hcsupp⟩ :=
    exists_split_chain hβ hO' hcpt hUo hCcl hCU
  obtain ⟨μ, hμ, -, hkey⟩ := exists_factor hβ hO hO' hn hclosed hcpt hz hc hcz
  obtain ⟨z₀, hz₀⟩ := exists_isOrientedFundamentalChain hO (isCompact_univ (X := V))
  have hpair : ∀ Ξ ∈ cocyclesOn U p,
      Oriented.cupPairing O' U Ξ (singularCoboundary ℚ P ℚ q Ψ) = 0 := by
    intro Ξ hΞ
    have hfund : IsOrientedFundamentalChain O' ((band β)ᶜ ∩ C) z₁ := by
      refine IsOrientedFundamentalChain.of_homologousRel hO' (hz.mono inter_subset_left)
        ⟨0, -z₂, Submodule.neg_mem _
          (singularChainsIn_mono (compl_subset_compl.2 inter_subset_right) _ hz₂), ?_⟩
      rw [map_zero]
      abel
    rw [Oriented.cupPairing_eq hO' hUo (show p + (q + 1) = n + 1 by omega) hΞ hcs.2
      (hcpt.inter_right hCcl) (inter_subset_right.trans hCU) hK₁ hz₁ hfund]
    have h := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
      (show n + 1 = p + q + 1 by omega) Ξ Ψ z₁
    rw [(IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) q (n + 1) Ψ
      (mem_cocyclesOn.1 hΞ)).linearCombination_eq_zero hz₁, zero_add] at h
    have h2 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) p q n Ξ Ψ)
        (singularChainBoundary P (n + 1) z₁) = 0 := by
      have h3 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) p q n Ξ Ψ)
          (singularChainBoundary P (n + 1) z₂) = 0 :=
        IsVanishingOn.linearCombination_eq_zero
          (φ := cochainCupAux (LinearMap.mul ℚ ℚ) p q n Ξ Ψ) (S := Cᶜ)
          (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) p n Ξ hΨC')
          (c := singularChainBoundary P (n + 1) z₂)
          (singularChainBoundary_mem_singularChainsIn (n := n + 1) hz₂)
      have h4 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) p q n Ξ Ψ)
          (singularChainBoundary P (n + 1) (z₁ + z₂)) = 0 := by
        obtain ⟨r, hr⟩ := exists_linearCombination_cup_eq_smul hO hpq hSo hU hμ hkey hΞ hneg
          hbd hK hKS hbK hc fun σ hσ => (hcsupp σ hσ).imp (fun h t => (hU _ _).1 (h t))
            fun h t hv => h t ⟨_, ⟨le_of_lt (mem_Iio.1 (SingularSimplex.toMap σ t).2.1), hv⟩, rfl⟩
        rw [← hcz, hr, horth Ξ hΞ, mul_zero]
      rw [map_add, map_add, h3, add_zero] at h4
      exact h4
    exact (smul_eq_zero.1 (h.symm.trans h2)).resolve_left (pow_ne_zero _ (by norm_num))
  have hcob : singularCoboundary ℚ P ℚ q Ψ ∈ compactSupportCoboundaries U (q + 1) := by
    by_contra hnot
    obtain ⟨l, hl, hlv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    obtain ⟨ψ, hψ, hψl⟩ :=
      (Oriented.isPoincareDualityOn_of_isOpen hO' (Nat.succ_ne_zero n) hUo).exists_cupPairing_eq
        (show p + (q + 1) = n + 1 by omega) l fun φ hφ => by
          rw [LinearMap.mem_ker, ← Submodule.mem_bot (R := ℚ), ← hlv]
          exact Submodule.mem_map_of_mem hφ
    exact hl ((hψl _ hcs).symm.trans (hpair ψ hψ))
  obtain ⟨η, ⟨L, hL, hLU, hηL⟩, hη⟩ := mem_compactSupportCoboundaries_succ.1 hcob
  -- a height below the support
  obtain ⟨t₀, ht₀, hlow⟩ : ∃ t₀ : ℝ, t₀ ≤ 0 ∧ ∀ t v, t < t₀ → β (t, v) ∉ L := by
    have hpre : IsCompact (β ⁻¹' (L ∩ β '' (Iic 0 ×ˢ univ))) :=
      hβ.isInducing.isCompact_preimage' (hL.inter_right (hclosed 0))
        (inter_subset_right.trans (image_subset_range _ _))
    obtain ⟨r, hr⟩ := (hpre.image continuous_fst).bddBelow
    refine ⟨min r 0, min_le_right _ _, fun t v ht hv => ?_⟩
    have ht0 : t ≤ 0 := (ht.trans_le (min_le_right _ _)).le
    have := hr ⟨(t, v), ⟨hv, ⟨(t, v), ⟨ht0, mem_univ v⟩, rfl⟩⟩, rfl⟩
    linarith [min_le_left r (0 : ℝ)]
  refine ⟨Ψ - η, C ∪ L, t₀, hCcl.union hL.isClosed, union_subset hCU hLU, ht₀,
    by rw [map_sub, hη, sub_self],
    (hΨC'.mono (compl_subset_compl.2 subset_union_left)).sub
      (hηL.mono (compl_subset_compl.2 subset_union_right)), fun σ hσ => ?_⟩
  rw [Pi.sub_apply, hηL (singularSimplexMap q (negIncl β) σ) fun s => hlow _ (SingularSimplex.toMap σ s).1.2 (hσ s), sub_zero]
  exact congrFun hneg σ

include hβ in
/-- **Cocycles which extend are orthogonal to the restrictions.** -/
theorem cupPairing_eq_zero_of_extension [PreconnectedSpace V] [Nonempty V] (hO : IsOrientation O)
    (hO' : IsOrientation O') (hn : n ≠ 0) (hpq : p + q = n)
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) (hcpt : IsCompact (band β)ᶜ)
    (hUo : IsOpen U) (hU : ∀ t v, β (t, v) ∈ U ↔ v ∈ S) {ω : singularCochain P ℚ q}
    (hω : singularCoboundary ℚ P ℚ q ω = 0) {C : Set P} (hC : IsClosed C) (hCU : C ⊆ U)
    (hωC : IsVanishingOn ω Cᶜ) {Ξ : singularCochain P ℚ p} (hΞ : Ξ ∈ cocyclesOn U p) :
    Oriented.cupPairing O S (singularCochainMap ℚ ℚ p (slice β (-1)) Ξ)
      (singularCochainMap ℚ ℚ q (slice β (-1)) ω) = 0 := by
  subst hpq
  have hSo : IsOpen S := by
    have h : S = slice β (-1) ⁻¹' U := Set.ext fun v => (hU (-1) v).symm
    rw [h]
    exact hUo.preimage (slice β (-1)).continuous
  obtain ⟨Γ, hΓ, hΓC, hΓU⟩ := exists_cocycle_eq_cochainCupAux hUo hC hCU hΞ hω hωC
  set i := slice β (-1)
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO' hcpt
  obtain ⟨c, hc, hcz⟩ := exists_cycle hβ hz
  obtain ⟨μ, hμ, hμ0, hkey⟩ := exists_factor hβ hO hO' hn hclosed hcpt hz hc hcz
  obtain ⟨z₀, hz₀⟩ := exists_isOrientedFundamentalChain hO (isCompact_univ (X := V))
  have hi : singularCochainMap ℚ ℚ (p + q) i Γ ∈ singularCocyclesB ℚ V ℚ (p + q) := by
    rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary,
      LinearMap.mem_ker.1 hΓ, map_zero]
  have hsub : i ⁻¹' C ⊆ S := fun v hv => (hU (-1) v).1 (hCU hv)
  rw [cupPairing_eq_linearCombination hO hSo rfl (singularCochainMap_slice_mem_cocyclesOn hU hΞ _)
    (by rw [← singularCochainMap_singularCoboundary, hω, map_zero])
    (hC.preimage i.continuous).isCompact hsub
    ((hωC.singularCochainMap ℚ i).mono fun v hv => hv) hi
    ((hΓC.singularCochainMap ℚ i).mono fun v hv => hv)
    (by
      have h := (hΓU.singularCochainMap ℚ i).mono fun v hv => (hU (-1) v).2 hv
      rwa [map_sub, singularCochainMap_cochainCupAux] at h) hz₀]
  have h0 : Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ (p + q) i Γ)
      (singularChainPush (p + q) negProj c) = 0 := by
    rw [linearCombination_singularCochainMap_eq, ← singularChainPush_comp,
      linearCombination_push_negIncl ?_ hc, hcz, ← linearCombination_singularCoboundary_eq (R := ℚ),
      LinearMap.mem_ker.1 hΓ, linearCombination_zero_cochain]
    rw [mem_cocyclesOn, LinearMap.mem_ker.1 hΓ]
    exact isVanishingOn_zero _ _
  rw [hkey _ hi z₀ hz₀] at h0
  have h5 : scaleCochain μ (singularCochainMap ℚ ℚ (p + q) i Γ) =
      μ (Classical.arbitrary V) • singularCochainMap ℚ ℚ (p + q) i Γ := funext fun σ => by
    rw [Pi.smul_apply, smul_eq_mul, scaleCochain,
      hμ.apply_eq_of_preconnectedSpace _ (Classical.arbitrary V)]
  rw [h5, linearCombination_smul_cochain, smul_eq_mul, mul_eq_zero] at h0
  exact h0.resolve_left (hμ0 _)

end End

end AlgebraicTopology
