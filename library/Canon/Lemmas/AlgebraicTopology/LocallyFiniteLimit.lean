/-
Limits of finite singular chains, and locally finite chains which are trivial at every point.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetection
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteChains
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Limits of finite chains

Let `K₀ ⊆ K₁ ⊆ …` be an exhaustion of a space by compact sets.  Finite chains `D₀, D₁, …` such that
`D_{N+1} - D_N` is, up to a boundary, a chain which misses `K_N`, have a limit after boundaries are
added to them: a locally finite chain which agrees with the `N`-th of them over `K_N`.

On a manifold a locally finite cycle whose degree is the dimension is determined by its classes at
the points, up to the boundary of a locally finite chain.  The same holds relative to an open set.

## Main results

* `AlgebraicTopology.exists_locallyFinite_limit`: the limit of finite chains.
* `AlgebraicTopology.exists_sub_locallyFiniteBoundary_mem`: chains with boundary in an open set that
  are trivial at every point outside it.
* `AlgebraicTopology.exists_locallyFiniteBoundary_eq`: cycles that are trivial at every point.
* `AlgebraicTopology.exists_locallyFiniteBoundary_eq_of_lt`: cycles above the dimension.
-/

open CategoryTheory Simplicial Opposite Set

universe u

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {k : ℕ}

/-- **The limit of finite chains.**  Finite chains whose successive differences are, up to members
of `R`, chains off the members of an exhaustion have a limit, after members of `R` are added. -/
theorem exists_locallyFinite_limit (K : CompactExhaustion X) (R : Submodule ℤ (singularChain X k))
    (D : ℕ → singularChain X k)
    (hD : ∀ N, D (N + 1) - D N ∈ R ⊔ singularChainsIn X (K N)ᶜ k) :
    ∃ c : locallyFiniteChains X k, ∀ N, ∃ r ∈ R, ∀ s, SimplexMeets s (K N) →
      (D N + r) s = c.1 s := by
  classical
  choose r hr w hw h using fun N => Submodule.mem_sup.1 (hD N)
  let D' : ℕ → singularChain X k := fun N => D N + -∑ j ∈ Finset.range N, r j
  have hD' (N : ℕ) : D' (N + 1) = D' N + w N := by
    simp only [D', Finset.sum_range_succ]
    rw [← sub_add_cancel (D (N + 1)) (D N), ← h N]
    abel
  have hex (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) : ∃ N, SimplexMeets s (K N) :=
    let ⟨N, hN⟩ := K.exists_mem (SingularSimplex.toMap s (stdSimplex.vertex 0))
    ⟨N, _, hN⟩
  have hc (N : ℕ) (s) (hs : SimplexMeets s (K N)) : D' N s = D' (Nat.find (hex s)) s := by
    have hN := Nat.find_min' (hex s) hs
    clear hs
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N hN ih =>
      rw [hD' N, Finsupp.add_apply, ih, add_eq_left]
      by_contra h0
      obtain ⟨t, ht⟩ := (Nat.find_spec (hex s)).mono (K.subset hN)
      exact (mem_singularChainsIn_iff _).1 (hw N) s (Finsupp.mem_support_iff.2 h0) t ht
  refine ⟨⟨fun s => D' (Nat.find (hex s)) s, fun L hL => ?_⟩, fun N =>
    ⟨_, R.neg_mem (R.sum_mem fun j _ => hr j), fun s hs => hc N s hs⟩⟩
  obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact hL
  refine (D' N).support.finite_toSet.subset fun s ⟨hs, hm⟩ => ?_
  exact Finsupp.mem_support_iff.2 fun h0 => hs ((hc N s (hm.mono hN)).symm.trans h0)

/-- The part at `x` of the locally finite chain `c`, the finite chain of its simplices through `x`,
is **homologous to the chain `z` relative to the complement of `x`**. -/
def HomologousAt (c : locallyFiniteChains X k) (z : singularChain X k) (x : X) : Prop :=
  ∃ z' : singularChain X k, (∀ s, SimplexMeets s {x} → z' s = c.1 s) ∧ HomologousRel {x}ᶜ z' z

/-- Chains which agree on the simplices that meet a set differ by a chain off the set. -/
theorem sub_mem_singularChainsIn_compl {K : Set X} {z z' : singularChain X k}
    (h : ∀ s, SimplexMeets s K → z s = z' s) : z - z' ∈ singularChainsIn X Kᶜ k :=
  (mem_singularChainsIn_iff _).2 fun s hs t ht => Finsupp.mem_support_iff.1 hs (by
    rw [Finsupp.sub_apply, h s ⟨t, ht⟩, sub_self])

/-- A finite chain that agrees with `c` over a set may serve for the part at a point of the set. -/
theorem HomologousAt.homologousRel {c : locallyFiniteChains X k} {z : singularChain X k} {x : X}
    (h : HomologousAt c z x) {K : Set X} (hx : x ∈ K) {z' : singularChain X k}
    (hz' : ∀ s, SimplexMeets s K → z' s = c.1 s) : HomologousRel {x}ᶜ z' z := by
  obtain ⟨z'', h1, h2⟩ := h
  refine HomologousRel.trans (.of_sub (.of_mem (sub_mem_singularChainsIn_compl fun s hs => ?_))) h2
  rw [h1 s hs, hz' s (hs.mono (singleton_subset_iff.2 hx))]

/-- The boundary of a locally finite chain over a set is that of a finite chain which agrees with it
there. -/
theorem locallyFiniteBoundary_apply_eq {K : Set X} {c : locallyFiniteChains X (k + 1)}
    {z : singularChain X (k + 1)} (hz : ∀ s, SimplexMeets s K → z s = c.1 s)
    {t : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌} (ht : SimplexMeets t K) :
    (locallyFiniteBoundary k c).1 t = succBoundary X k z t :=
  extendChainMap_apply_eq _ (fun s t hst ⟨p, hp⟩ => by
    obtain ⟨q, hq⟩ := (mem_singularChainsIn_iff _).1 (succBoundary_mem
      (single_mem_singularChainsIn_of_forall_mem s (fun t => mem_range_self t) 1)) t
      (Finsupp.mem_support_iff.2 hst) p
    exact ⟨q, hq.symm ▸ hp⟩) hz ht

/-- A chain carried by the complement of a set has no simplices that meet the set. -/
theorem apply_eq_zero_of_mem_compl {K : Set X} {z : singularChain X k}
    (hz : z ∈ singularChainsIn X Kᶜ k) {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌}
    (hs : SimplexMeets s K) : z s = 0 := by
  obtain ⟨t, ht⟩ := hs
  by_contra h
  exact (mem_singularChainsIn_iff _).1 hz s (Finsupp.mem_support_iff.2 h) t ht

/-- A chain is a sum of a chain in `U` and a chain off `K` if its simplices that meet `K` lie in
`U`. -/
theorem mem_sup_singularChainsIn_compl {U K : Set X} {z : singularChain X k}
    (h : ∀ s, z s ≠ 0 → SimplexMeets s K → ∀ t, SingularSimplex.toMap s t ∈ U) :
    z ∈ singularChainsIn X U k ⊔ singularChainsIn X Kᶜ k := by
  classical
  rw [← Finsupp.filter_add_filter_not z fun s => SimplexMeets s K]
  refine Submodule.add_mem_sup ((mem_singularChainsIn_iff _).2 fun s hs => ?_)
    ((mem_singularChainsIn_iff _).2 fun s hs t ht => ?_)
  · rw [Finsupp.support_filter, Finset.mem_filter] at hs
    exact h s (Finsupp.mem_support_iff.1 hs.1) hs.2
  · rw [Finsupp.support_filter, Finset.mem_filter] at hs
    exact hs.2 ⟨t, ht⟩

/-- The simplices that meet `K` of a sum of a chain in `U` and a chain off `K` lie in `U`. -/
theorem forall_mem_of_mem_sup_singularChainsIn_compl {U K : Set X} {z : singularChain X k}
    (hz : z ∈ singularChainsIn X U k ⊔ singularChainsIn X Kᶜ k)
    {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌} (hs : z s ≠ 0) (hK : SimplexMeets s K)
    (t : stdSimplex ℝ (Fin (k + 1))) : SingularSimplex.toMap s t ∈ U := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
  rw [Finsupp.add_apply, apply_eq_zero_of_mem_compl hb hK, add_zero] at hs
  exact (mem_singularChainsIn_iff _).1 ha s (Finsupp.mem_support_iff.2 hs) t

/-- A chain which is homologous to zero relative to the union of two open sets is, up to a boundary,
a sum of chains in the two sets if its boundary is one. -/
theorem mem_range_sup_of_homologousRel {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {z : singularChain X (k + 1)}
    (hz : succBoundary X k z ∈ singularChainsIn X U k ⊔ singularChainsIn X V k)
    (h : HomologousRel (U ∪ V) z 0) :
    z ∈ LinearMap.range (succBoundary X (k + 1)) ⊔
      (singularChainsIn X U (k + 1) ⊔ singularChainsIn X V (k + 1)) := by
  obtain ⟨w, u, hu, hw⟩ := h
  have hw' : succBoundary X (k + 1) w = 0 - z - u := hw
  have hu' : succBoundary X k u = -succBoundary X k z := by
    have h : succBoundary X k (succBoundary X (k + 1) w) = 0 :=
      singularChainBoundary_singularChainBoundary k w
    rw [hw', map_sub, map_sub, map_zero, zero_sub, sub_eq_zero] at h
    exact h.symm
  obtain ⟨e, -, a, ha, b, hb, he⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    (n := k + 1) hU hV hu (hu'.symm ▸ neg_mem hz)
  have he' : succBoundary X (k + 1) e = u - a - b := he
  refine Submodule.mem_sup.2 ⟨_, ⟨-w - e, rfl⟩, -a + -b,
    Submodule.add_mem_sup (neg_mem ha) (neg_mem hb), ?_⟩
  rw [map_sub, map_neg, hw', he']
  abel

/-- A locally finite chain with boundary in an open set `U` lies in `U` up to a boundary, if this is
so over every compact set outside `U`, also for the chains of the next degree. -/
theorem exists_sub_locallyFiniteBoundary_mem_of_forall [T2Space X] [SigmaCompactSpace X]
    [WeaklyLocallyCompactSpace X] {U : Set X} (hU : IsOpen U) {c : locallyFiniteChains X (k + 1)}
    (hc : locallyFiniteBoundary k c ∈ locallyFiniteChainsIn U k)
    (h1 : ∀ K : Set X, IsCompact K → Disjoint K U → ∀ z : singularChain X (k + 1),
      (∀ s, SimplexMeets s K → z s = c.1 s) →
        singularChainBoundary X (k + 1) z ∈ singularChainsIn X Kᶜ k → HomologousRel Kᶜ z 0)
    (h2 : ∀ K : Set X, IsCompact K → Disjoint K U → ∀ z : singularChain X (k + 2),
      singularChainBoundary X (k + 2) z ∈ singularChainsIn X Kᶜ (k + 1) → HomologousRel Kᶜ z 0) :
    ∃ D : locallyFiniteChains X (k + 2),
      c - locallyFiniteBoundary (k + 1) D ∈ locallyFiniteChainsIn U (k + 1) := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  have hK (N : ℕ) : IsOpen (K N)ᶜ := (K.isCompact N).isClosed.isOpen_compl
  have hKU (N : ℕ) : (K N \ U)ᶜ = U ∪ (K N)ᶜ := by
    rw [sdiff_eq, compl_inter, compl_compl, union_comm]
  have hS (N i : ℕ) : singularChainsIn X U i ⊔ singularChainsIn X (K N)ᶜ i ≤
      singularChainsIn X (K N \ U)ᶜ i := by
    rw [hKU]
    exact sup_le (singularChainsIn_mono subset_union_left i)
      (singularChainsIn_mono subset_union_right i)
  have hdS {N i : ℕ} {z : singularChain X (i + 1)}
      (hz : z ∈ singularChainsIn X U (i + 1) ⊔ singularChainsIn X (K N)ᶜ (i + 1)) :
      succBoundary X i z ∈ singularChainsIn X U i ⊔ singularChainsIn X (K N)ᶜ i := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    rw [map_add]
    exact Submodule.add_mem_sup (succBoundary_mem ha) (succBoundary_mem hb)
  have hmono (N i : ℕ) : singularChainsIn X U i ⊔ singularChainsIn X (K (N + 1))ᶜ i ≤
      singularChainsIn X U i ⊔ singularChainsIn X (K N)ᶜ i :=
    sup_le_sup_left (singularChainsIn_mono (compl_subset_compl.2 (K.subset_succ N)) i) _
  let z (N : ℕ) : singularChain X (k + 1) := partOver c (K.isCompact N)
  have hz (N : ℕ) (s) (hs : SimplexMeets s (K N)) : z N s = c.1 s := partOver_apply c _ hs
  have hzb (N : ℕ) : succBoundary X k (z N) ∈
      singularChainsIn X U k ⊔ singularChainsIn X (K N)ᶜ k :=
    mem_sup_singularChainsIn_compl fun t ht htK =>
      hc t (by rwa [locallyFiniteBoundary_apply_eq (hz N) htK])
  have hw (N : ℕ) : ∃ G : singularChain X (k + 2), z N - succBoundary X (k + 1) G ∈
      singularChainsIn X U (k + 1) ⊔ singularChainsIn X (K N)ᶜ (k + 1) := by
    obtain ⟨_, ⟨G, rfl⟩, u, hu, h⟩ := Submodule.mem_sup.1 (mem_range_sup_of_homologousRel hU (hK N)
      (hzb N) (hKU N ▸ h1 _ ((K.isCompact N).diff hU) disjoint_sdiff_left _
        (fun s hs => hz N s (hs.mono sdiff_subset)) (hS N k (hzb N))))
    exact ⟨G, by rwa [← h, add_sub_cancel_left]⟩
  choose G hG using hw
  have hzz (N : ℕ) : z (N + 1) - z N ∈ singularChainsIn X (K N)ᶜ (k + 1) :=
    sub_mem_singularChainsIn_compl fun s hs => by
      rw [hz N s hs, hz (N + 1) s (hs.mono (K.subset_succ N))]
  have hGG (N : ℕ) : G (N + 1) - G N ∈ (LinearMap.range (succBoundary X (k + 2)) ⊔
      singularChainsIn X U (k + 2)) ⊔ singularChainsIn X (K N)ᶜ (k + 2) := by
    have hb : succBoundary X (k + 1) (G (N + 1) - G N) ∈
        singularChainsIn X U (k + 1) ⊔ singularChainsIn X (K N)ᶜ (k + 1) := by
      have h := Submodule.add_mem _ (Submodule.sub_mem _ (hG N) (hmono N _ (hG (N + 1))))
        (Submodule.mem_sup_right (hzz N))
      convert h using 1
      rw [map_sub]
      abel
    rw [sup_assoc]
    exact mem_range_sup_of_homologousRel hU (hK N) hb
      (hKU N ▸ h2 _ ((K.isCompact N).diff hU) disjoint_sdiff_left _ (hS N _ hb))
  obtain ⟨D, hD⟩ := exists_locallyFinite_limit K _ G hGG
  refine ⟨D, fun t ht => ?_⟩
  obtain ⟨N, hN⟩ := K.exists_mem (SingularSimplex.toMap t (stdSimplex.vertex 0))
  have htN : SimplexMeets t (K N) := ⟨_, hN⟩
  obtain ⟨_, hr, hr'⟩ := hD N
  obtain ⟨_, ⟨e, rfl⟩, a, ha, rfl⟩ := Submodule.mem_sup.1 hr
  have h0 : succBoundary X (k + 1) (succBoundary X (k + 2) e) = 0 :=
    singularChainBoundary_singularChainBoundary (k + 1) e
  refine forall_mem_of_mem_sup_singularChainsIn_compl
    (sub_mem (hG N) (Submodule.mem_sup_left (succBoundary_mem ha))) ?_ htN
  have h : (c - locallyFiniteBoundary (k + 1) D).1 t =
      c.1 t - (locallyFiniteBoundary (k + 1) D).1 t := rfl
  rw [h, locallyFiniteBoundary_apply_eq hr' htN, ← hz N t htN, map_add, map_add, h0, zero_add,
    ← Finsupp.sub_apply, ← sub_sub] at ht
  exact ht

/-- **Locally finite chains are detected at the points**, in the dimension: a chain with boundary in
an open set `U` which is trivial at every point outside `U` lies in `U`, up to a boundary. -/
theorem exists_sub_locallyFiniteBoundary_mem [T2Space X] [SigmaCompactSpace X]
    [WeaklyLocallyCompactSpace X] {U : Set X} (hU : IsOpen U)
    (hX : ∀ K : Set X, IsCompact K → Disjoint K U → IsLocallyDetected (k + 1) K)
    {c : locallyFiniteChains X (k + 1)}
    (hc : locallyFiniteBoundary k c ∈ locallyFiniteChainsIn U k)
    (h0 : ∀ x ∉ U, HomologousAt c 0 x) :
    ∃ D : locallyFiniteChains X (k + 2),
      c - locallyFiniteBoundary (k + 1) D ∈ locallyFiniteChainsIn U (k + 1) :=
  exists_sub_locallyFiniteBoundary_mem_of_forall hU hc
    (fun K hK hKU z hz hzb => (hX K hK hKU).2 z hzb fun x hx =>
      (h0 x (disjoint_left.1 hKU hx)).homologousRel hx hz)
    fun K hK hKU => (hX K hK hKU).1 (k + 2) (by omega)

/-- Only the chain zero is carried by the empty set. -/
theorem eq_zero_of_mem_locallyFiniteChainsIn_empty {c : locallyFiniteChains X k}
    (hc : c ∈ locallyFiniteChainsIn (∅ : Set X) k) : c = 0 :=
  Subtype.ext (funext fun s => by_contra fun h => hc s h (stdSimplex.vertex 0))

/-- **A locally finite cycle that is trivial at every point is a boundary**, in the dimension: in a
space whose homology relative to the complement of a compact set is detected at the points. -/
theorem exists_locallyFiniteBoundary_eq [T2Space X] [SigmaCompactSpace X]
    [WeaklyLocallyCompactSpace X] (hX : ∀ K : Set X, IsCompact K → IsLocallyDetected (k + 1) K)
    {c : locallyFiniteChains X (k + 1)} (hc : locallyFiniteBoundary k c = 0)
    (h0 : ∀ x, HomologousAt c 0 x) :
    ∃ D : locallyFiniteChains X (k + 2), locallyFiniteBoundary (k + 1) D = c := by
  obtain ⟨D, hD⟩ := exists_sub_locallyFiniteBoundary_mem isOpen_empty (fun K hK _ => hX K hK)
    (hc ▸ zero_mem _) fun x _ => h0 x
  exact ⟨D, (sub_eq_zero.1 (eq_zero_of_mem_locallyFiniteChainsIn_empty hD)).symm⟩

/-- **A locally finite cycle above the dimension is a boundary.** -/
theorem exists_locallyFiniteBoundary_eq_of_lt [T2Space X] [SigmaCompactSpace X]
    [WeaklyLocallyCompactSpace X] {n : ℕ} (hn : n < k + 1)
    (hX : ∀ K : Set X, IsCompact K → IsLocallyDetected n K)
    {c : locallyFiniteChains X (k + 1)} (hc : locallyFiniteBoundary k c = 0) :
    ∃ D : locallyFiniteChains X (k + 2), locallyFiniteBoundary (k + 1) D = c := by
  obtain ⟨D, hD⟩ := exists_sub_locallyFiniteBoundary_mem_of_forall isOpen_empty
    (hc ▸ zero_mem _ : locallyFiniteBoundary k c ∈ locallyFiniteChainsIn ∅ k)
    (fun K hK _ z _ => (hX K hK).1 (k + 1) hn z) fun K hK _ => (hX K hK).1 (k + 2) (by omega)
  exact ⟨D, (sub_eq_zero.1 (eq_zero_of_mem_locallyFiniteChainsIn_empty hD)).symm⟩

end AlgebraicTopology
