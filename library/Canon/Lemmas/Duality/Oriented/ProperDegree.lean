/-
The cup pairing of classes pulled back along a proper map.
-/
import Canon.Lemmas.Duality.Oriented.CupPairing
import Canon.Lemmas.Duality.OrientationPush
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.PairingCohomology
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CyclePairing

/-!
# The degree of a proper map

Let `f : M → N` be a map of oriented manifolds of one dimension, `N` connected, under which compact
sets have compact preimages.  The image of a fundamental chain of the preimage of a compact set
`K` is, relative to the complement of `K`, an integer multiple of a fundamental chain of `K`, and
the integer is found at one point: when `f` keeps the orientation at its finitely many preimages
it is their number.  So the cup pairing of pulled back cocycles is that multiple of their pairing.

## Main results

* `AlgebraicTopology.Oriented.exists_nhds_homologousRel_compl_zero`: in a manifold the local
  homology at the points of a small ball is that of the ball.
* `AlgebraicTopology.Oriented.homologousRel_push_zsmul`: the image of a fundamental chain.
* `AlgebraicTopology.Oriented.homologousRel_push_card`: the degree at one point.
* `AlgebraicTopology.Oriented.cupPairing_singularCochainMap_of_degree`: the pairing.
-/

open CategoryTheory Simplicial Opposite Set Topology Filter

noncomputable section

namespace AlgebraicTopology

namespace Oriented

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {n : ℕ}
  {O : singularChain M n → M → Prop} {O' : singularChain N n → N → Prop}

/-- **One point of a small ball decides.**  Every point has a compact neighbourhood such that a
chain whose boundary misses it, homologous to zero relative to the complement of one of its
points, is so relative to its complement. -/
theorem exists_nhds_homologousRel_compl_zero [T2Space N] (hO' : IsOrientation O') (y : N) :
    ∃ B ∈ 𝓝 y, IsCompact B ∧ ∀ c : singularChain N n,
      singularChainBoundary N n c ∈ singularChainsIn N Bᶜ (n - 1) →
        ∀ x ∈ B, HomologousRel {x}ᶜ c 0 → HomologousRel Bᶜ c 0 := by
  obtain ⟨U, hU, hyU, ⟨φ⟩⟩ := hO'.exists_homeomorph_euclideanSpace y
  let F : C(EuclideanSpace ℝ (Fin n), N) :=
    ⟨fun p => (φ.symm p : N), continuous_subtype_val.comp φ.symm.continuous⟩
  have hF : IsOpenEmbedding F := hU.isOpenEmbedding_subtypeVal.comp φ.symm.isOpenEmbedding
  set C := Metric.closedBall (φ ⟨y, hyU⟩) 1
  have hC : IsCompact C := isCompact_closedBall _ _
  have hy : F (φ ⟨y, hyU⟩) = y := by simp [F]
  refine ⟨F '' C, ?_, hC.image F.continuous, fun c hc x hx h0 => ?_⟩
  · have h := hF.isOpenMap.image_mem_nhds (Metric.closedBall_mem_nhds (φ ⟨y, hyU⟩) zero_lt_one)
    rwa [hy] at h
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨c', hc', hcc'⟩ :=
    exists_homologousRel_singularChainPush hF (hC.image F.continuous).isClosed c hc
  have hq0 : HomologousRel {q}ᶜ c' 0 := by
    refine homologousRel_compl_of_singularChainPush hF
      (by rw [image_singleton]; exact isClosed_singleton) ?_
    rw [image_singleton]
    have hsub : (F '' C)ᶜ ⊆ {F q}ᶜ :=
      compl_subset_compl.2 (singleton_subset_iff.2 (mem_image_of_mem F hq))
    exact (hcc'.mono hsub).symm.trans h0
  have h1 := (homologousRel_compl_zero_of_convex hC (convex_closedBall _ _) c' hc' hq
    hq0).singularChainPush_compl hF.injective
  rw [map_zero] at h1
  exact hcc'.trans h1

variable {f : C(M, N)} {m : ℤ}

/-- A homology relative to the complement of a preimage is pushed to one relative to the
complement of the set. -/
theorem homologousRel_push_preimage {S : Set N} {c c' : singularChain M n}
    (h : HomologousRel (f ⁻¹' S)ᶜ c c') :
    HomologousRel Sᶜ (singularChainPush n f c) (singularChainPush n f c') := by
  obtain ⟨w, u, hu, hw⟩ := h
  refine ⟨singularChainPush (n + 1) f w, singularChainPush n f u,
    singularChainPush_mem_singularChainsIn n f (fun x hx => hx) hu, ?_⟩
  rw [singularChainBoundary_singularChainPush]
  show singularChainPush n f (singularChainBoundary M (n + 1) w) = _
  rw [hw, map_sub, map_sub]

variable [T2Space M] [T2Space N] [PreconnectedSpace N]

/-- **The image of a fundamental chain.**  If at one point the image of a fundamental chain of
the preimage is `m` times the orientation, then for every compact `K` it is `m` times a
fundamental chain of `K` relative to the complement of `K`. -/
theorem homologousRel_push_zsmul (hO : IsOrientation O) (hO' : IsOrientation O')
    (hf : ∀ K, IsCompact K → IsCompact (f ⁻¹' K)) {y₀ : N} {z₀ : singularChain M n}
    {z₀' : singularChain N n} (hz₀ : IsOrientedFundamentalChain O (f ⁻¹' {y₀}) z₀)
    (hz₀' : O' z₀' y₀) (h₀ : HomologousRel {y₀}ᶜ (singularChainPush n f z₀) (m • z₀'))
    {K : Set N} (hK : IsCompact K) {z : singularChain M n}
    (hz : IsOrientedFundamentalChain O (f ⁻¹' K) z) {z' : singularChain N n}
    (hz' : IsOrientedFundamentalChain O' K z') :
    HomologousRel Kᶜ (singularChainPush n f z) (m • z') := by
  let P : N → Prop := fun y => ∀ z z', IsOrientedFundamentalChain O (f ⁻¹' {y}) z → O' z' y →
    HomologousRel {y}ᶜ (singularChainPush n f z) (m • z')
  -- the condition does not depend on the chains
  have hP : ∀ {y} {z z' : _}, IsOrientedFundamentalChain O (f ⁻¹' {y}) z → O' z' y →
      HomologousRel {y}ᶜ (singularChainPush n f z) (m • z') → P y :=
    fun {y z z'} hz hz' h z₁ z₁' hz₁ hz₁' =>
      ((homologousRel_push_preimage (hz₁.homologousRel hO (hf _ isCompact_singleton) hz)).trans
        h).trans ((hO'.homologousRel hz' hz₁').zsmul m)
  have hd : ∀ {L : Set N} {z : singularChain M n} {z' : singularChain N n},
      IsOrientedFundamentalChain O (f ⁻¹' L) z → IsOrientedFundamentalChain O' L z' →
      singularChainBoundary N n (m • z' - singularChainPush n f z) ∈
        singularChainsIn N Lᶜ (n - 1) := by
    intro L z z' hz hz'
    rw [map_sub, map_smul, singularChainBoundary_singularChainPush]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hz'.1)
      (singularChainPush_mem_singularChainsIn (n - 1) f (fun x hx => hx) hz.1)
  have hiff : ∀ {S : Set N} {c c' : singularChain N n},
      HomologousRel S c c' ↔ HomologousRel S (c' - c) 0 := by
    intro S c c'
    refine ⟨fun ⟨w, u, hu, hw⟩ => ⟨-w, -u, Submodule.neg_mem _ hu, ?_⟩, HomologousRel.of_sub⟩
    rw [map_neg, hw]
    abel
  have hloc : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq P).2 fun y => by
    obtain ⟨B, hB, hBc, hdet⟩ := exists_nhds_homologousRel_compl_zero hO' y
    obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO (hf B hBc)
    obtain ⟨z', hz'⟩ := exists_isOrientedFundamentalChain hO' hBc
    have key : ∀ x ∈ B, P x ↔ HomologousRel Bᶜ (m • z' - singularChainPush n f z) 0 := by
      intro x hx
      have hzx := hz.mono (preimage_mono (singleton_subset_iff.2 hx))
      refine ⟨fun h => hdet _ (hd hz hz') x hx (hiff.1 (h z z' hzx (hz'.2 x hx))),
        fun h => hP hzx (hz'.2 x hx) (hiff.2 (h.mono ?_))⟩
      exact compl_subset_compl.2 (singleton_subset_iff.2 hx)
    filter_upwards [hB] with x hx
    exact propext ((key x hx).trans (key y (mem_of_mem_nhds hB)).symm)
  have hall : ∀ y, P y := fun y =>
    (hloc.apply_eq_of_preconnectedSpace y y₀).mpr (hP hz₀ hz₀' h₀)
  exact hiff.2 ((hO'.isLocallyDetected hK).2 _ (hd hz hz') fun y hy =>
    hiff.1 (hall y z z' (hz.mono (preimage_mono (singleton_subset_iff.2 hy))) (hz'.2 y hy)))

omit [T2Space N] [PreconnectedSpace N] in
/-- **The degree at one point.**  If every preimage of `y₀` has a neighbourhood whose local
classes are sent to the orientation at `y₀`, the degree is the number of preimages. -/
theorem homologousRel_push_card (hO : IsOrientation O) (hO' : IsOrientation O') {y₀ : N}
    {s : Finset M} (hs : f ⁻¹' {y₀} = ↑s)
    (hloc : ∀ x ∈ s, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ singularChainsIn M U n,
      IsOrientedFundamentalChain O {x} z → O' (singularChainPush n f z) y₀)
    {z' : singularChain N n} (hz' : O' z' y₀) :
    ∃ z, IsOrientedFundamentalChain O (f ⁻¹' {y₀}) z ∧
      HomologousRel {y₀}ᶜ (singularChainPush n f z) ((s.card : ℤ) • z') := by
  classical
  choose U hU hxU hpush using hloc
  obtain ⟨V, hV, hdisj⟩ := (s.finite_toSet).t2_separation
  have hex : ∀ x : s, ∃ z ∈ singularChainsIn M (U x x.2 ∩ V x) n,
      IsOrientedFundamentalChain O {(x : M)} z := fun x =>
    exists_isOrientedFundamentalChain_mem hO isCompact_singleton ((hU x x.2).inter (hV x).2)
      (singleton_subset_iff.2 ⟨hxU x x.2, (hV x).1⟩)
  choose z hzmem hz using hex
  have hoff : ∀ (x : s) (y : M), y ∈ s → y ≠ x →
      z x ∈ singularChainsIn M {y}ᶜ n ∧
        singularChainBoundary M n (z x) ∈ singularChainsIn M {y}ᶜ (n - 1) := fun x y hy hne => by
    have hsub : U (x : M) x.2 ∩ V x ⊆ {y}ᶜ := fun a ha hay => by
      have hd : Disjoint (V y) (V (x : M)) :=
        hdisj (Finset.mem_coe.2 hy) (Finset.mem_coe.2 x.2) hne
      rw [mem_singleton_iff] at hay
      rw [hay] at ha
      exact disjoint_left.1 hd (hV y).1 ha.2
    have h : z x ∈ singularChainsIn M {y}ᶜ n := singularChainsIn_mono hsub n (hzmem x)
    exact ⟨h, singularChainBoundary_mem_singularChainsIn h⟩
  refine ⟨∑ x, z x, ⟨?_, fun y hy => ?_⟩, ?_⟩
  · rw [hs, map_sum]
    refine Submodule.sum_mem _ fun x _ => (mem_singularChainsIn_iff _).2 fun σ hσ p hp => ?_
    have hp' : SingularSimplex.toMap σ p ∈ s := hp
    by_cases hpx : SingularSimplex.toMap σ p = x
    · exact (mem_singularChainsIn_iff _).1 (hz x).1 σ hσ p hpx
    · exact (mem_singularChainsIn_iff _).1 (hoff x _ hp' hpx).2 σ hσ p rfl
  · rw [hs] at hy
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨y, hy⟩ : s))]
    exact ((hz ⟨y, hy⟩).add_of_mem hO (Submodule.sum_mem _ fun x hx =>
      (hoff x y hy fun h => (Finset.mem_erase.1 hx).1 (Subtype.ext h.symm)).1)).2 y rfl
  · have key : ∀ t : Finset s, HomologousRel {y₀}ᶜ (∑ x ∈ t, singularChainPush n f (z x))
        ((t.card : ℤ) • z') := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using HomologousRel.refl _ (0 : singularChain N n)
      | @insert x t hx ih =>
        rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Nat.cast_succ, add_comm,
          add_smul, one_smul]
        exact ih.add (hO'.homologousRel
          (hpush x x.2 _ (singularChainsIn_mono inter_subset_left n (hzmem x)) (hz x)) hz')
    simpa [map_sum] using key Finset.univ

/-- **The pairing of pulled back cocycles** is the degree times the pairing. -/
theorem cupPairing_singularCochainMap_of_degree (hO : IsOrientation O) (hO' : IsOrientation O')
    (hf : ∀ K, IsCompact K → IsCompact (f ⁻¹' K)) {y₀ : N} {z₀ : singularChain M n}
    {z₀' : singularChain N n} (hz₀ : IsOrientedFundamentalChain O (f ⁻¹' {y₀}) z₀)
    (hz₀' : O' z₀' y₀) (h₀ : HomologousRel {y₀}ᶜ (singularChainPush n f z₀) (m • z₀'))
    {j q : ℕ} (hjq : j + q = n) {ψ : singularCochain N ℚ j}
    (hψ : ψ ∈ singularCocyclesB ℚ N ℚ j) {φ : singularCochain N ℚ q}
    (hφ : φ ∈ compactSupportCocycles univ q) :
    cupPairing O univ (singularCochainMap ℚ ℚ j f ψ) (singularCochainMap ℚ ℚ q f φ) =
      (m : ℚ) * cupPairing O' univ ψ φ := by
  obtain ⟨⟨K, hK, -, hφK⟩, hδ⟩ := mem_compactSupportCocycles.1 hφ
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO (hf K hK)
  obtain ⟨z', hz'⟩ := exists_isOrientedFundamentalChain hO' hK
  have hmem : ∀ {X : Type} [TopologicalSpace X] (c : singularChain X n),
      c ∈ singularChainsIn X univ n := fun c =>
    (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _
  have hψ' : ψ ∈ cocyclesOn (univ : Set N) j := by rw [cocyclesOn_univ]; exact hψ
  rw [cupPairing_eq hO isOpen_univ hjq
      (by rw [cocyclesOn_univ]; exact (singularCocycleMap ℚ ℚ j f ⟨ψ, hψ⟩).2)
      (by rw [← singularCochainMap_singularCoboundary, hδ, map_zero]) (hf K hK) (subset_univ _)
      (IsVanishingOn.singularCochainMap ℚ f hφK) (hmem _) hz,
    cupPairing_eq hO' isOpen_univ hjq hψ' hδ hK (subset_univ K) hφK (hmem _) hz',
    ← singularCochainMap_cochainCupAux, linearCombination_singularCochainMap_eq,
    StableMappingClass.Moduli.linearCombination_cup_eq_of_homologousRel isOpen_univ hjq hψ' hδ hK
      (subset_univ K) hφK (hmem _) (hmem _)
      (homologousRel_push_zsmul hO hO' hf hz₀ hz₀' h₀ hK hz hz'),
    map_smul, zsmul_eq_mul]

end Oriented

end AlgebraicTopology
