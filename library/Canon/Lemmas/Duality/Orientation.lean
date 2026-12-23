/-
Orientations of a topological manifold, on integral singular chains.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionCompact
import Canon.Lemmas.Duality.OrientationCycle

/-!
# Orientations on chains

An orientation of a topological manifold `M` of dimension `n` is described here on integral
singular chains, without an atlas and without a map to `ℝⁿ`: it is a relation `O z x`, read
"the chain `z` represents the orientation at the point `x`", which near every point is the
relation `IsOrientationCycleAt` of a chart (`Canon.Lemmas.Duality.OrientationCycle`).  A space
which is étale over `ℝⁿ` carries the orientation pulled back from `ℝⁿ`; a manifold without such
a map, for instance a closed one, is oriented by a relation of this kind.

A *fundamental chain* of a subset `K` for the orientation `O` is a chain whose boundary misses `K`
and which represents the orientation at every point of `K`.  For `M` Hausdorff and `K` compact a
fundamental chain exists, and any two are homologous relative to the complement of `K` (Hatcher,
Lemma 3.27 (a)).

## Main definitions

* `AlgebraicTopology.IsOrientation O`: the relation `O` is an orientation.
* `AlgebraicTopology.IsOrientedFundamentalChain O K z`: the chain `z` is a fundamental chain of
  `K` for `O`.

## Main results

* `AlgebraicTopology.isOrientation_of_isLocalHomeomorph`: the orientation of a space étale over
  `ℝⁿ`.
* `AlgebraicTopology.IsOrientation.homologousRel`: two chains which represent the orientation at
  `x` are homologous relative to the complement of `x`.
* `AlgebraicTopology.IsOrientation.exists_nhds`: near every point one chain represents the
  orientation at all points.
* `AlgebraicTopology.IsOrientation.isLocallyDetected`: the homology relative to the complement of
  a compact set is detected at its points.
* `AlgebraicTopology.exists_isOrientedFundamentalChain`,
  `AlgebraicTopology.IsOrientedFundamentalChain.homologousRel`: existence and uniqueness of
  fundamental chains of compact sets.
-/

open CategoryTheory Simplicial Opposite Module
open scoped Topology

noncomputable section

namespace AlgebraicTopology

variable {M : Type} [TopologicalSpace M] {n : ℕ}

/-! ### Orientations -/

/-- The relation `O` between chains of degree `n` and points is an **orientation** of the
manifold `M` of dimension `n`: every point has a chart `e` with values in `ℝⁿ` such that, at
the points `y` of the source of `e`, the chains `z` with `O z y` are those which represent the
orientation pulled back along `e`.  One reads `O z y` as: the chain `z` represents the
orientation at `y`. -/
def IsOrientation (O : singularChain M n → M → Prop) : Prop :=
  ∀ x, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
    x ∈ e.source ∧ ∀ y ∈ e.source, ∀ z, O z y ↔ IsOrientationCycleAt (⇑e) z y

/-- **The orientation of a space étale over `ℝⁿ`.**  For a local homeomorphism `π` to `ℝⁿ`,
representing the orientation pulled back along `π` is an orientation. -/
theorem isOrientation_of_isLocalHomeomorph {π : M → EuclideanSpace ℝ (Fin n)}
    (hπ : IsLocalHomeomorph π) : IsOrientation (IsOrientationCycleAt π) := fun x => by
  obtain ⟨e, hx, he⟩ := exists_chart_of_isLocalHomeomorph hπ x
  exact ⟨e, hx, fun y hy z => isOrientationCycleAt_iff_of_eqOn hy he z⟩

namespace IsOrientation

variable {O : singularChain M n → M → Prop} {z z' : singularChain M n} {x : M}

/-- A chain which is homologous, relative to the complement of `x`, to a chain that represents
the orientation at `x` represents the orientation at `x`. -/
theorem of_homologousRel (hO : IsOrientation O) (hz : O z x) (h : HomologousRel {x}ᶜ z z') :
    O z' x := by
  obtain ⟨e, hx, he⟩ := hO x
  exact (he x hx z').2 (((he x hx z).1 hz).of_homologousRel h)

/-- **The local class is unique.**  Two chains which represent the orientation at `x` are
homologous relative to the complement of `x`. -/
theorem homologousRel (hO : IsOrientation O) (hz : O z x) (hz' : O z' x) :
    HomologousRel {x}ᶜ z z' := by
  obtain ⟨e, hx, he⟩ := hO x
  exact ((he x hx z).1 hz).homologousRel ((he x hx z').1 hz')

/-- **Local existence and constancy.**  Every point has a neighbourhood `N` and a chain whose
boundary misses `N` and which represents the orientation at every point of `N`. -/
theorem exists_nhds (hO : IsOrientation O) (x : M) :
    ∃ N ∈ 𝓝 x, ∃ z₀ : singularChain M n,
      singularChainBoundary M n z₀ ∈ singularChainsIn M Nᶜ (n - 1) ∧ ∀ y ∈ N, O z₀ y := by
  obtain ⟨e, hx, he⟩ := hO x
  obtain ⟨N, hN, hNe, z₀, hz₀, h⟩ :=
    exists_nhds_isOrientationCycleAt_of_eqOn (π := ⇑e) hx fun _ _ => rfl
  exact ⟨N, hN, z₀, hz₀, fun y hy => (he y (hNe hy) z₀).2 (h y hy).1⟩

/-- Every point of an oriented manifold of dimension `n` has an open neighbourhood homeomorphic
to `ℝⁿ`. -/
theorem exists_homeomorph_euclideanSpace (hO : IsOrientation O) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨e, hx, -⟩ := hO x
  exact exists_homeomorph_euclideanSpace_of_mem_source hx

/-- **Hatcher, Lemma 3.27 (b) and the uniqueness in (a).**  In a Hausdorff oriented manifold of
dimension `n`, the homology relative to the complement of a compact set vanishes above the
degree `n`, and is detected in degree `n` at the points of the set. -/
theorem isLocallyDetected [T2Space M] (hO : IsOrientation O) {K : Set M} (hK : IsCompact K) :
    IsLocallyDetected n K :=
  isLocallyDetected_of_isCompact hK fun x _ => hO.exists_homeomorph_euclideanSpace x

end IsOrientation

/-! ### Fundamental chains -/

/-- The chain `z` is a **fundamental chain of the subset `K`** for the orientation `O`: its
boundary is carried by the complement of `K`, and it represents the orientation at every point
of `K`. -/
def IsOrientedFundamentalChain (O : singularChain M n → M → Prop) (K : Set M)
    (z : singularChain M n) : Prop :=
  singularChainBoundary M n z ∈ singularChainsIn M Kᶜ (n - 1) ∧ ∀ x ∈ K, O z x

namespace IsOrientedFundamentalChain

variable {O : singularChain M n → M → Prop} {K K' : Set M} {z z' : singularChain M n}

/-- A fundamental chain of a set is a fundamental chain of every subset. -/
theorem mono (hz : IsOrientedFundamentalChain O K z) (h : K' ⊆ K) :
    IsOrientedFundamentalChain O K' z :=
  ⟨singularChainsIn_mono (Set.compl_subset_compl.2 h) _ hz.1, fun x hx => hz.2 x (h hx)⟩

/-- A chain which is homologous, relative to the complement of `K`, to a fundamental chain of `K`
is a fundamental chain of `K`, for every relation `O` which at each point is closed under
homology relative to the complement of the point. -/
theorem of_homologousRel_of_forall
    (hO : ∀ ⦃c c' : singularChain M n⦄ ⦃x : M⦄, O c x → HomologousRel {x}ᶜ c c' → O c' x)
    (hz : IsOrientedFundamentalChain O K z) (h : HomologousRel Kᶜ z z') :
    IsOrientedFundamentalChain O K z' := by
  refine ⟨?_, fun x hx => hO (hz.2 x hx)
    (h.mono (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx)))⟩
  obtain ⟨w, u, hu, hw⟩ := h
  have h0 : singularChainBoundary M n (singularChainBoundary M (n + 1) w) = 0 := by
    cases n with
    | zero => rfl
    | succ m => exact singularChainBoundary_singularChainBoundary m w
  rw [hw, map_sub, map_sub, sub_sub, sub_eq_zero] at h0
  rw [h0]
  exact Submodule.add_mem _ hz.1 (singularChainBoundary_mem_singularChainsIn hu)

/-- A chain which is homologous, relative to the complement of `K`, to a fundamental chain of `K`
is a fundamental chain of `K`. -/
theorem of_homologousRel (hO : IsOrientation O) (hz : IsOrientedFundamentalChain O K z)
    (h : HomologousRel Kᶜ z z') : IsOrientedFundamentalChain O K z' :=
  hz.of_homologousRel_of_forall (fun _ _ _ hc hcc => hO.of_homologousRel hc hcc) h

/-- Adding a chain carried by the complement of `K` to a fundamental chain of `K` gives a
fundamental chain of `K`. -/
theorem add_of_mem (hO : IsOrientation O) {c : singularChain M n}
    (hz : IsOrientedFundamentalChain O K z) (hc : c ∈ singularChainsIn M Kᶜ n) :
    IsOrientedFundamentalChain O K (z + c) :=
  hz.of_homologousRel hO ⟨0, c, hc, by rw [map_zero]; abel⟩

/-- **Uniqueness of fundamental chains** (Hatcher, Lemma 3.27 (a)).  Two fundamental chains of a
compact subset `K` of a Hausdorff oriented manifold are homologous relative to the complement of
`K`. -/
theorem homologousRel [T2Space M] (hO : IsOrientation O) (hK : IsCompact K)
    (hz : IsOrientedFundamentalChain O K z) (hz' : IsOrientedFundamentalChain O K z') :
    HomologousRel Kᶜ z z' := by
  refine HomologousRel.of_sub ((hO.isLocallyDetected hK).2 (z' - z) ?_ fun x hx => ?_)
  · rw [map_sub]
    exact Submodule.sub_mem _ hz'.1 hz.1
  · obtain ⟨w, u, hu, hw⟩ := hO.homologousRel (hz.2 x hx) (hz'.2 x hx)
    exact ⟨-w, -u, Submodule.neg_mem _ hu, by rw [map_neg, hw]; abel⟩

end IsOrientedFundamentalChain

variable {O : singularChain M n → M → Prop}

/-- **The union step of the existence of fundamental chains.**  Fundamental chains of two compact
sets give a fundamental chain of their union. -/
theorem exists_isOrientedFundamentalChain_union [T2Space M] (hO : IsOrientation O)
    {A B : Set M} (hA : IsCompact A) (hB : IsCompact B) {zA zB : singularChain M n}
    (hzA : IsOrientedFundamentalChain O A zA) (hzB : IsOrientedFundamentalChain O B zB) :
    ∃ z : singularChain M n, IsOrientedFundamentalChain O (A ∪ B) z := by
  have hdd : ∀ c : singularChain M (n + 1),
      singularChainBoundary M n (singularChainBoundary M (n + 1) c) = 0 := fun c => by
    cases n with
    | zero => rfl
    | succ m => exact singularChainBoundary_singularChainBoundary m c
  -- the difference of the two chains is locally zero on the intersection
  have hloc : ∀ x ∈ A ∩ B, HomologousRel {x}ᶜ (zA - zB) 0 := by
    rintro x ⟨hxA, hxB⟩
    obtain ⟨w, u, hu, hw⟩ := hO.homologousRel (hzA.2 x hxA) (hzB.2 x hxB)
    exact ⟨w, u, hu, by rw [hw]; abel⟩
  have hb : singularChainBoundary M n (zA - zB) ∈ singularChainsIn M (A ∩ B)ᶜ (n - 1) := by
    rw [map_sub]
    exact Submodule.sub_mem _
      (singularChainsIn_mono (Set.compl_subset_compl.2 Set.inter_subset_left) _ hzA.1)
      (singularChainsIn_mono (Set.compl_subset_compl.2 Set.inter_subset_right) _ hzB.1)
  -- hence zero relative to the complement of the intersection
  obtain ⟨e, u, hu, he⟩ := (hO.isLocallyDetected (hA.inter hB)).2 (zA - zB) hb hloc
  rw [Set.compl_inter] at hu
  -- the boundary of the error term splits
  have hdu : singularChainBoundary M n u ∈
      singularChainsIn M Aᶜ (n - 1) ⊔ singularChainsIn M Bᶜ (n - 1) := by
    have h1 := congrArg (singularChainBoundary M n) he
    rw [hdd, map_sub, map_sub, map_zero, map_sub] at h1
    have h2 : singularChainBoundary M n u =
        -singularChainBoundary M n zA + singularChainBoundary M n zB :=
      calc singularChainBoundary M n u
          = singularChainBoundary M n u + 0 := (add_zero _).symm
        _ = singularChainBoundary M n u + (0 - (singularChainBoundary M n zA -
              singularChainBoundary M n zB) - singularChainBoundary M n u) := by rw [← h1]
        _ = -singularChainBoundary M n zA + singularChainBoundary M n zB := by abel
    rw [h2]
    exact Submodule.add_mem_sup (Submodule.neg_mem _ hzA.1) hzB.1
  -- small simplices: the error term splits up to a boundary
  obtain ⟨e', -, uA, huA, uB, huB, he'⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hA.isClosed.isOpen_compl
      hB.isClosed.isOpen_compl hu hdu
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : singularChain M n, d₁ = singularChainBoundary M (n + 1) e :=
    ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d₂ : singularChain M n, d₂ = singularChainBoundary M (n + 1) e' :=
    ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : singularChain M n, d = singularChainBoundary M (n + 1) (e + e') :=
    ⟨_, rfl⟩
  have he₁ : d₁ = 0 - (zA - zB) - u := hd₁.trans he
  have he₂ : d₂ = u - uA - uB := hd₂.trans he'
  have hdd' : d = d₁ + d₂ := by
    rw [hd, hd₁, hd₂]
    exact map_add _ e e'
  have hd0 : singularChainBoundary M n d = 0 := by
    rw [hd]
    exact hdd _
  have hz : zA + uA = zB - uB - d := by
    rw [hdd', he₁, he₂]
    abel
  refine ⟨zA + uA, ?_, ?_⟩
  · rw [Set.compl_union]
    refine mem_singularChainsIn_inter ?_ ?_
    · rw [map_add]
      exact Submodule.add_mem _ hzA.1 (singularChainBoundary_mem_singularChainsIn huA)
    · rw [hz, map_sub, map_sub, hd0, sub_zero]
      exact Submodule.sub_mem _ hzB.1 (singularChainBoundary_mem_singularChainsIn huB)
  · rintro x (hx | hx)
    · refine hO.of_homologousRel (hzA.2 x hx) ⟨0, uA, singularChainsIn_mono
        (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx)) _ huA, ?_⟩
      rw [map_zero]
      abel
    · have h5 : singularChainBoundary M (n + 1) (-(e + e')) = -d :=
        (map_neg (singularChainBoundary M (n + 1)) (e + e')).trans (congrArg Neg.neg hd.symm)
      refine hO.of_homologousRel (hzB.2 x hx) ⟨-(e + e'), -uB, Submodule.neg_mem _
        (singularChainsIn_mono (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx)) _
          huB), h5.trans ?_⟩
      rw [hz]
      abel

/-- **Existence of fundamental chains** (Hatcher, Lemma 3.27 (a)).  Every compact subset of a
Hausdorff oriented manifold has a fundamental chain. -/
theorem exists_isOrientedFundamentalChain [T2Space M] (hO : IsOrientation O) {K : Set M}
    (hK : IsCompact K) : ∃ z : singularChain M n, IsOrientedFundamentalChain O K z := by
  classical
  -- every point has a neighbourhood on which one chain represents the orientation
  choose N hN z₀ hz₀ hz₀l using hO.exists_nhds
  -- finitely many of them cover `K`, and `K` is a union of compact sets inside them
  obtain ⟨t, -, hcover⟩ := hK.elim_nhds_subcover (fun x => interior (N x))
    fun x _ => interior_mem_nhds.2 (hN x)
  obtain ⟨C, hC, hCN, hKC⟩ := hK.finite_compact_cover t (fun x => interior (N x))
    (fun x _ => isOpen_interior) hcover
  -- the union step, along the finite cover
  have key : ∀ s : Finset M, ∃ z : singularChain M n,
      IsOrientedFundamentalChain O (⋃ x ∈ s, C x) z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨0, by rw [map_zero]; exact Submodule.zero_mem _, by simp⟩
    | insert a s _ ih =>
      obtain ⟨zB, hzB⟩ := ih
      have hCa : C a ⊆ N a := (hCN a).trans interior_subset
      have hzA : IsOrientedFundamentalChain O (C a) (z₀ a) :=
        ⟨singularChainsIn_mono (Set.compl_subset_compl.2 hCa) _ (hz₀ a),
          fun y hy => hz₀l a y (hCa hy)⟩
      rw [Finset.set_biUnion_insert]
      exact exists_isOrientedFundamentalChain_union hO (hC a)
        (s.isCompact_biUnion fun x _ => hC x) hzA hzB
  obtain ⟨z, hz⟩ := key t
  rw [← hKC] at hz
  exact ⟨z, hz⟩

end AlgebraicTopology
