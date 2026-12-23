/-
The classes of a compact manifold which extend over an open manifold having it as an end form a
Lagrangian subspace.
-/
import Canon.Lemmas.Duality.LocallyConstantFactor
import Canon.Lemmas.Duality.OrientationExistence
import Canon.Lemmas.Duality.Oriented.SelfPairing
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.Duality.Oriented.EndLagrangian.Basic

/-!
# The boundary of a manifold has a Lagrangian subspace

Let `V` be a compact oriented manifold of dimension `n = k + k`, `k` even, and `M` an oriented
manifold of dimension `n + 1` with an end `β : ℝ × V → M`: an open embedding such that the sets
`β ((-∞, a] × V)` are closed and the complements of the sets `β ((-∞, a) × V)` are compact.  Such
an `M` is the interior of a compact manifold with boundary `V`, the boundary at `t = -∞`.  If
every locally constant function on `V` extends to `M`, the image of `H^k(M; ℚ)` in `H^k(V; ℚ)`
is its own orthogonal for the intersection form of `V` (Thom's vanishing of the signature of a
boundary, in the form of Hatcher, Section 3.3, exercise).  The orientations of `V` and `M` are
not assumed to be related: the boundary of a fundamental chain of `M` represents `μ • [V]` for a
locally constant nowhere zero factor `μ`, and the subspace is closed under such factors.

## Main results

* `AlgebraicTopology.End.orthogonal_restrictionClasses`.
-/

open CategoryTheory Simplicial Opposite Set Topology

noncomputable section

namespace AlgebraicTopology

namespace End

variable {V M : Type} [TopologicalSpace V] [TopologicalSpace M]

variable {β : C(ℝ × V, M)} (hβ : IsOpenEmbedding β)

variable [T2Space M] [T2Space V] [CompactSpace V] {n k : ℕ}
  {O : singularChain V n → V → Prop} {O' : singularChain M (n + 1) → M → Prop}

omit [T2Space M] [T2Space V] [CompactSpace V] in
include hβ in
/-- A class of `V` whose spreading has a coboundary with the class zero in the cohomology with
compact support of `M` extends over `M`. -/
theorem mem_restrictionClasses_of_coboundary
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) {q : ℕ}
    {b : singularCochain V ℚ q} (hb : b ∈ singularCocyclesB ℚ V ℚ q) {χ η : singularCochain M ℚ q}
    (hχ : singularCochainMap ℚ ℚ q (negIncl β) χ = singularCochainMap ℚ ℚ q negProj b)
    (hη : η ∈ compactSupportCochains univ q)
    (hd : singularCoboundary ℚ M ℚ q (χ - η) = 0) :
    cocycleClass hb ∈ restrictionClasses β q := by
  obtain ⟨C, hC, -, hηC⟩ := hη
  -- a height below the support
  obtain ⟨t, ht, htC⟩ : ∃ t : ℝ, t < 0 ∧ ∀ v, β (t, v) ∉ C := by
    have hcpt : IsCompact (β ⁻¹' (C ∩ β '' (Iic (-1) ×ˢ univ))) :=
      hβ.isInducing.isCompact_preimage' (hC.inter_right (hclosed _))
        (inter_subset_right.trans (image_subset_range _ _))
    obtain ⟨r, hr⟩ := (hcpt.image continuous_fst).bddBelow
    refine ⟨min r (-1) - 1, by linarith [min_le_right r (-1 : ℝ)], fun v hv => ?_⟩
    have hle : min r (-1) - 1 ∈ Iic (-1 : ℝ) := by
      show min r (-1) - 1 ≤ -1
      linarith [min_le_right r (-1 : ℝ)]
    have hr' := hr ⟨(min r (-1) - 1, v), ⟨hv, ⟨(min r (-1) - 1, v), ⟨hle, mem_univ v⟩, rfl⟩⟩, rfl⟩
    linarith [min_le_left r (-1 : ℝ)]
  refine ⟨cocycleClass (φ := χ - η) hd, ?_⟩
  unfold cocycleClass
  rw [singularCohomologyB.map_mk]
  refine (Submodule.Quotient.eq _).2 ?_
  change singularCochainMap ℚ ℚ q (slice β (-1)) (χ - η) - b ∈ singularCoboundariesB ℚ V ℚ q
  rw [← coboundariesOn_univ]
  refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun c _ hc => ?_
  rw [linearCombination_sub_cochain, linearCombination_singularCochainMap_eq, sub_eq_zero]
  have hkey : singularCochainMap ℚ ℚ q (slice β t) (χ - η) = b := by
    rw [map_sub, singularCochainMap_slice_of_spread hχ ht, sub_eq_self]
    funext σ
    exact hηC _ fun s => htC _
  let H : C(unitInterval × V, M) := β.comp
    ⟨fun p => ((1 - (p.1 : ℝ)) * t + (p.1 : ℝ) * (-1), p.2), by fun_prop⟩
  have h0 : homotopySlice H 0 = slice β t := ContinuousMap.ext fun v => by
    change β ((1 - ((0 : unitInterval) : ℝ)) * t + ((0 : unitInterval) : ℝ) * (-1), v) = β (t, v)
    simp
  have h1 : homotopySlice H 1 = slice β (-1) := ContinuousMap.ext fun v => by
    change β ((1 - ((1 : unitInterval) : ℝ)) * t + ((1 : unitInterval) : ℝ) * (-1), v) = β (-1, v)
    simp
  have hd' : χ - η ∈ cocyclesOn (univ : Set M) q := by
    rw [mem_cocyclesOn, hd]
    exact isVanishingOn_zero _ _
  rw [← h1, linearCombination_singularChainPush_eq_of_homotopy H (fun p => mem_univ _) hd' hc, h0,
    ← linearCombination_singularCochainMap_eq (R := ℚ), hkey]

omit [T2Space M] [T2Space V] [CompactSpace V] in
/-- The value of a spread cochain times a cocycle of `M` on the coboundary side. -/
theorem linearCombination_cup_spread {p q : ℕ} (hpq : n = p + q) {a : singularCochain M ℚ p}
    (ha : singularCoboundary ℚ M ℚ p a = 0) {b : singularCochain V ℚ q}
    (hb : b ∈ singularCocyclesB ℚ V ℚ q) {χ : singularCochain M ℚ q}
    (hχ : singularCochainMap ℚ ℚ q (negIncl β) χ = singularCochainMap ℚ ℚ q negProj b)
    {c : singularChain (NegPart V) n} (hc : singularChainBoundary (NegPart V) n c = 0) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) p q n a χ)
        (singularChainPush n (negIncl β) c) =
      Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℚ ℚ) p q n (singularCochainMap ℚ ℚ p (slice β (-1)) a) b)
        (singularChainPush n negProj c) := by
  rw [← linearCombination_singularCochainMap_eq (R := ℚ), singularCochainMap_cochainCupAux, hχ,
    ← linearCombination_singularCochainMap_eq (R := ℚ) n negProj, singularCochainMap_cochainCupAux,
    ← sub_eq_zero, ← linearCombination_sub_cochain, ← LinearMap.sub_apply, ← map_sub]
  refine linearCombination_eq_zero_of_mem_coboundariesOn ?_
    ((mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _) hc
  rw [coboundariesOn_univ]
  refine cochainCupAux_mem_singularCoboundaries_left _ ?_ ?_ n hpq
  · rw [← coboundariesOn_univ]
    refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun d _ hd => ?_
    rw [linearCombination_sub_cochain, linearCombination_singularCochainMap_eq,
      linearCombination_singularCochainMap_eq, linearCombination_singularCochainMap_eq,
      ← singularChainPush_comp, sub_eq_zero]
    refine (linearCombination_push_negIncl ?_ hd).symm
    rw [mem_cocyclesOn, ha]
    exact isVanishingOn_zero _ _
  · rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary,
      LinearMap.mem_ker.1 hb, map_zero]

include hβ in
/-- **The classes which extend over a manifold bounded by `V` are Lagrangian.** -/
theorem orthogonal_restrictionClasses (hO : IsOrientation O) (hO' : IsOrientation O')
    (hn : n ≠ 0) (hk : k + k = n) (he : Even k)
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) (hcpt : IsCompact (band β)ᶜ)
    (hext : ∀ μ : V → ℚ, IsLocallyConstant μ →
      ∃ ν : M → ℚ, IsLocallyConstant ν ∧ ∀ v, ν (β (-1, v)) = μ v) :
    (Oriented.selfPairing hO hk).orthogonal (restrictionClasses β k) =
      restrictionClasses β k := by
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO' hcpt
  obtain ⟨c, hc, hcz⟩ := exists_cycle hβ hz
  obtain ⟨μ, hμ, hμ0, hkey⟩ := exists_factor hβ hO hO' hn hclosed hcpt hz hc hcz
  obtain ⟨z₀, hz₀⟩ := exists_isOrientedFundamentalChain hO (isCompact_univ (X := V))
  have hv : ∀ χ : singularCochain V ℚ k, IsVanishingOn χ (univ : Set V)ᶜ := fun χ => by
    rw [compl_univ]
    exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
  set i := slice β (-1) with hi
  have hres : ∀ {φ : singularCochain M ℚ k}, φ ∈ singularCocyclesB ℚ M ℚ k →
      singularCochainMap ℚ ℚ k i φ ∈ singularCocyclesB ℚ V ℚ k := fun hφ => by
    rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary,
      LinearMap.mem_ker.1 hφ, map_zero]
  -- the form twisted by the factor, computed on the boundary chain
  have htwist : ∀ {φ ψ : singularCochain V ℚ k} (hφ : φ ∈ singularCocyclesB ℚ V ℚ k)
      (hψ : ψ ∈ singularCocyclesB ℚ V ℚ k),
      Oriented.selfPairing hO hk (cocycleClass (scaleCochain_mem_singularCocycles hμ hφ))
          (cocycleClass hψ) =
        Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) k k n φ ψ)
          (singularChainPush n negProj c) := fun hφ hψ => by
    rw [Oriented.selfPairing_mk_eq hO hk _ hψ isCompact_univ (hv _) hz₀,
      cochainCupAux_scaleCochain hμ]
    refine (hkey _ ?_ z₀ hz₀).symm
    subst hk
    exact cochainCup_mem_singularCocycles (LinearMap.mul ℚ ℚ) hφ hψ
  -- the classes are closed under locally constant factors
  have hscale : ∀ (κ : V → ℚ) (hκ : IsLocallyConstant κ) {φ : singularCochain M ℚ k}
      (hφ : φ ∈ singularCocyclesB ℚ M ℚ k),
      cocycleClass (scaleCochain_mem_singularCocycles hκ (hres hφ)) ∈ restrictionClasses β k := by
    intro κ hκ φ hφ
    obtain ⟨ν, hν, hνκ⟩ := hext κ hκ
    refine ⟨cocycleClass (scaleCochain_mem_singularCocycles hν hφ), ?_⟩
    have : ν ∘ i = κ := funext hνκ
    simp only [← this]
    rfl
  refine le_antisymm (fun x hx => ?_) fun x hx y hy => ?_
  · -- an orthogonal class extends
    obtain ⟨b, hb, rfl⟩ := exists_cocycleClass_eq x
    obtain ⟨χ, hχd, hχ, -⟩ := exists_spread hβ hb
    have hcs : singularCoboundary ℚ M ℚ k χ ∈ compactSupportCocycles (univ : Set M) (k + 1) :=
      ⟨⟨(band β)ᶜ, hcpt, subset_univ _, by rwa [compl_compl]⟩,
        singularCoboundary_sq_apply ℚ M ℚ k χ⟩
    have hkn : k + (k + 1) = n + 1 := Nat.le_antisymm (Nat.succ_le_succ hk.le)
        (Nat.succ_le_succ hk.ge)
    have hpair : ∀ ψ ∈ cocyclesOn (univ : Set M) k,
        Oriented.cupPairing O' univ ψ (singularCoboundary ℚ M ℚ k χ) = 0 := by
      intro ψ hψ
      have hψ' : ψ ∈ singularCocyclesB ℚ M ℚ k := by rwa [← cocyclesOn_univ]
      rw [Oriented.cupPairing_eq hO' isOpen_univ hkn hψ hcs.2 hcpt (subset_univ _)
        (by rw [compl_compl]; exact hχd) ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz]
      have h := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
        (show n + 1 = k + k + 1 from Nat.le_antisymm (Nat.succ_le_succ hk.ge)
            (Nat.succ_le_succ hk.le)) ψ χ z
      rw [LinearMap.mem_ker.1 hψ', map_zero, LinearMap.zero_apply, linearCombination_zero_cochain,
        zero_add, he.neg_one_pow, one_smul] at h
      rw [← h, ← hcz]
      refine (linearCombination_cup_spread (show n = k + k from hk.symm)
        (LinearMap.mem_ker.1 hψ') hb hχ hc).trans ?_
      rw [← htwist (hres hψ') hb]
      exact hx _ (hscale μ hμ hψ')
    have hcob : singularCoboundary ℚ M ℚ k χ ∈ compactSupportCoboundaries univ (k + 1) := by
      by_contra hnot
      obtain ⟨l, hl, hlv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
      obtain ⟨ψ, hψ, hψl⟩ :=
        (Oriented.isPoincareDualityOn_univ hO' (Nat.succ_ne_zero n)).exists_cupPairing_eq hkn l
          fun φ hφ => by
            rw [LinearMap.mem_ker, ← Submodule.mem_bot (R := ℚ), ← hlv]
            exact Submodule.mem_map_of_mem hφ
      exact hl ((hψl _ hcs).symm.trans (hpair ψ hψ))
    obtain ⟨η, hη, hdη⟩ := mem_compactSupportCoboundaries_succ.1 hcob
    exact mem_restrictionClasses_of_coboundary hβ hclosed hb hχ hη
      (by rw [map_sub, hdη, sub_self])
  · -- two classes which extend are orthogonal
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨a', rfl⟩ := hy
    obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq a
    obtain ⟨φ', hφ', rfl⟩ := exists_cocycleClass_eq a'
    show Oriented.selfPairing hO hk (cocycleClass (hres hφ')) (cocycleClass (hres hφ)) = 0
    have hinv : IsLocallyConstant fun v => (μ v)⁻¹ := hμ.comp Inv.inv
    obtain ⟨ν, hν, hνμ⟩ := hext _ hinv
    have hφν := scaleCochain_mem_singularCocycles hν hφ'
    have hfix : scaleCochain μ (singularCochainMap ℚ ℚ k i (scaleCochain ν φ')) =
        singularCochainMap ℚ ℚ k i φ' := by
      rw [singularCochainMap_scaleCochain, scaleCochain_scaleCochain]
      funext σ
      show μ _ * ν (i _) * _ = _
      rw [show ν (i _) = (μ _)⁻¹ from hνμ _, mul_inv_cancel₀ (hμ0 _), one_mul]
    have e : cocycleClass (hres hφ') =
        cocycleClass (scaleCochain_mem_singularCocycles hμ (hres hφν)) := by
      simp only [hfix]
    rw [e, htwist (hres hφν), ← singularCochainMap_cochainCupAux,
      linearCombination_singularCochainMap_eq,
      ← singularChainPush_comp]
    have hcup : cochainCupAux (LinearMap.mul ℚ ℚ) k k n (scaleCochain ν φ') φ ∈
        singularCocyclesB ℚ M ℚ n := by
      subst hk
      exact cochainCup_mem_singularCocycles (LinearMap.mul ℚ ℚ) hφν hφ
    rw [linearCombination_push_negIncl ?_ hc, hcz, ← linearCombination_singularCoboundary_eq (R := ℚ),
      LinearMap.mem_ker.1 hcup, linearCombination_zero_cochain]
    rw [mem_cocyclesOn, LinearMap.mem_ker.1 hcup]
    exact isVanishingOn_zero _ _

end End

end AlgebraicTopology
