/-
Changing the class of a chain with given boundary by a homeomorphism.
-/
import Canon.Lemmas.EulerStructure.Correspondence.EmbeddedBall
import Canon.Lemmas.EulerStructure.Correspondence.Linked
import Canon.Lemmas.EulerStructure.Correspondence.SmallChains

/-!
# Moving chains

Let the boundary of a one-chain `c` on a compact manifold of dimension at least two contain, in
every component, an interior point `p` with the coefficient `1` or `-1`.  When `p` is pushed around
a loop, while the other points of the boundary are fixed, the class of `c` changes by the class of
the loop.  So every one-chain with the same boundary is, up to a boundary, the image of `c` under a
homeomorphism which fixes the points of the boundary.

## Main definitions

* `EulerVect.IsHomologyTrivial`: the homeomorphisms which act trivially on the first homology.

## Main results

* `EulerVect.exists_move`: pushing an interior point.
* `EulerVect.exists_homeomorph_mapChains_sub_mem`: the homeomorphism which changes the class.
-/

universe u

open Set Filter Topology Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace EulerVect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Every point has a neighbourhood `V` in a contractible set `N` such that an interior point in `V`
can be moved to every other one by a homeomorphism which fixes finitely many further points and
changes one-chains by boundaries and chains carried by `N`. -/
theorem exists_local_move (hE : 1 < finrank ℝ E) (x : M) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ V N : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ N ⊆ O ∧ ContractibleSpace N ∧
      ∀ F : Set M, F.Finite → ∀ q ∈ (V ∩ I.interior M) \ F, ∀ q' ∈ (V ∩ I.interior M) \ F,
        ∃ j : M ≃ₜ M, j q = q' ∧ (∀ b ∈ F, j b = b) ∧ ∀ c : (intChains M).X 1,
          mapChains ⟨j, j.continuous⟩ 1 c - c ∈
            LinearMap.range ((intChains M).d 2 1).hom ⊔ carriedChains N 1 := by
  have hM1 : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  obtain ⟨N, hNo, hxN, hNO, hNc⟩ := VectorFieldTrace.exists_isOpen_contractibleSpace (I := I) hO
  obtain ⟨K, hK, hKc, hKN⟩ := exists_mem_nhds_isClosed_subset (hNo.mem_nhds hxN)
  obtain ⟨V, hV, hVK, hVc⟩ := Manifold.exists_nhds_isPreconnected_inter_interior I x
    (interior_mem_nhds.2 hK)
  refine ⟨interior V, N, isOpen_interior, mem_interior_iff_mem_nhds.2 hV,
    interior_subset.trans (hVK.trans (interior_subset.trans hKN)), hNO, hNc,
    fun F hF q hq q' hq' => ?_⟩
  set W := connectedComponentIn (interior K ∩ I.interior M) q with hW
  have hWo : IsOpen W := (isOpen_interior.inter
    (ModelWithCorners.isOpen_interior one_ne_zero)).connectedComponentIn
  have hWs : W ⊆ interior K ∩ I.interior M := connectedComponentIn_subset _ _
  have hVW : V ∩ I.interior M ⊆ W := hVc.subset_connectedComponentIn
    ⟨interior_subset hq.1.1, hq.1.2⟩ (inter_subset_inter_left _ hVK)
  obtain ⟨φ, hφ, hφW, hφF, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_finite (I := I) hE hWo
    isPreconnected_connectedComponentIn (fun z hz => (hWs hz).2) hF
    ⟨hVW ⟨interior_subset hq.1.1, hq.1.2⟩, hq.2⟩ ⟨hVW ⟨interior_subset hq'.1.1, hq'.1.2⟩, hq'.2⟩
  refine ⟨φ.toHomeomorph, hφ, hφF, mapChains_sub_mem hKc hNo hKN (fun z hz => hφW z fun h =>
    hz (interior_subset (hWs h).1)) fun z hz => ?_⟩
  by_contra h
  have h1 : φ z = z := φ.injective (hφW _ fun h' => h (hKN (interior_subset (hWs h').1)))
  exact h (h1.symm ▸ hz)

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- Every neighbourhood of a point contains interior points off a given finite set. -/
theorem exists_mem_interior_notMem [Nontrivial E] (x : M) {O S : Set M} (hO : O ∈ 𝓝 x)
    (hS : S.Finite) : ∃ q ∈ O, q ∈ I.interior M ∧ q ∉ S := by
  have hM1 : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  obtain ⟨W, hW, ⟨y, hy⟩, hWt, hWO⟩ := ModelWithCorners.exists_isOpen_symm_mem_interior I x hO
  have := Module.punctured_nhds_neBot ℝ E y
  obtain ⟨q, ⟨z, hz, rfl⟩, hq⟩ := ((infinite_of_mem_nhds y (hW.mem_nhds hy)).image
    ((extChartAt I x).symm.injOn.mono hWt)).exists_notMem_finite hS
  exact ⟨_, (hWO z hz).1, (hWO z hz).2, hq⟩

/-- The homeomorphism `k` acts trivially on the first homology: it changes one-cycles by
boundaries. -/
def IsHomologyTrivial {M : Type u} [TopologicalSpace M] (k : M ≃ₜ M) : Prop :=
  ∀ c : (intChains M).X 1, ((intChains M).d 1 0).hom c = 0 →
    mapChains ⟨k, k.continuous⟩ 1 c - c ∈ LinearMap.range ((intChains M).d 2 1).hom

namespace IsHomologyTrivial

variable {M : Type u} [TopologicalSpace M] {k j : M ≃ₜ M}

theorem refl : IsHomologyTrivial (Homeomorph.refl M) := fun c _ => by
  rw [show (⟨Homeomorph.refl M, (Homeomorph.refl M).continuous⟩ : C(M, M)) = ContinuousMap.id M
    from rfl, mapChains_id, sub_self]
  exact zero_mem _

theorem trans (hk : IsHomologyTrivial k) (hj : IsHomologyTrivial j) :
    IsHomologyTrivial (k.trans j) := fun c hc => by
  have h1 := hj (mapChains ⟨k, k.continuous⟩ 1 c) (by rw [d_mapChains, hc, map_zero])
  rw [← mapChains_comp] at h1
  have h2 := add_mem h1 (hk c hc)
  rwa [sub_add_sub_cancel] at h2

theorem symm (hk : IsHomologyTrivial k) : IsHomologyTrivial k.symm := fun c hc => by
  have h1 := hk (mapChains ⟨k.symm, k.symm.continuous⟩ 1 c) (by rw [d_mapChains, hc, map_zero])
  rw [← mapChains_comp, show (⟨k, k.continuous⟩ : C(M, M)).comp ⟨k.symm, k.symm.continuous⟩ =
    ContinuousMap.id M from ContinuousMap.ext k.apply_symm_apply, mapChains_id] at h1
  rw [← neg_sub]
  exact neg_mem h1

/-- A homeomorphism which changes one-chains only by boundaries and chains in a contractible set. -/
theorem of_forall {N : Set M} [ContractibleSpace N] (h : ∀ c : (intChains M).X 1,
    mapChains ⟨j, j.continuous⟩ 1 c - c ∈
      LinearMap.range ((intChains M).d 2 1).hom ⊔ carriedChains N 1) : IsHomologyTrivial j :=
  fun c hc => mem_range_of_mem_sup_carriedChains (h c) (by
    rw [map_sub, d_mapChains, hc, map_zero, sub_zero])

end IsHomologyTrivial

/-- An interior point is moved to every other one in the same connected open set by a homeomorphism
which acts trivially on the first homology and fixes finitely many further points. -/
theorem exists_move (hE : 1 < finrank ℝ E) {W : Set M} (hWo : IsOpen W) (hW : IsPreconnected W)
    (hWi : W ⊆ I.interior M) {F : Set M} (hF : F.Finite) {p q : M} (hp : p ∈ W \ F)
    (hq : q ∈ W \ F) : ∃ k : M ≃ₜ M, IsHomologyTrivial k ∧ k p = q ∧ ∀ b ∈ F, k b = b := by
  refine (Manifold.isPreconnected_diff_finite (one_lt_rank_of_one_lt_finrank hE) hWo hW hWi
    hF).induction₂ (fun p q => ∃ k : M ≃ₜ M, IsHomologyTrivial k ∧ k p = q ∧ ∀ b ∈ F, k b = b)
    (fun x hx => ?_) ?_ ?_ hp hq
  · obtain ⟨V, N, hVo, hxV, -, -, hNc, hV⟩ := exists_local_move I hE x univ_mem
    filter_upwards [nhdsWithin_le_nhds (hVo.mem_nhds hxV), self_mem_nhdsWithin] with y hyV hy
    obtain ⟨j, hj, hjF, hjN⟩ := hV F hF x ⟨⟨hxV, hWi hx.1⟩, hx.2⟩ y ⟨⟨hyV, hWi hy.1⟩, hy.2⟩
    exact ⟨j, .of_forall hjN, hj, hjF⟩
  · rintro x y z - - - ⟨k, hk, rfl, hkF⟩ ⟨j, hj, rfl, hjF⟩
    exact ⟨k.trans j, hk.trans hj, rfl, fun b hb => by
      rw [Homeomorph.trans_apply, hkF b hb, hjF b hb]⟩
  · rintro x y - - ⟨k, hk, rfl, hkF⟩
    exact ⟨k.symm, hk.symm, k.symm_apply_apply x, fun b hb => by
      rw [Homeomorph.symm_apply_eq, hkF b hb]⟩

/-- **The class of a chain is changed by a homeomorphism.**  Let the boundary of a one-chain `c` of
a compact manifold of dimension at least two contain, in every component, an interior point with the
coefficient `1` or `-1`.  Then a homeomorphism which fixes the points of the boundary moves `c` to a
chain which differs by a boundary from any given chain with the same boundary. -/
theorem exists_homeomorph_mapChains_sub_mem (hE : 1 < finrank ℝ E) {n : M → ℤ}
    (hn : (Function.support n).Finite) {c c' : (intChains M).X 1}
    (hc : ((intChains M).d 1 0).hom c = ∑ᶠ x, n x • pointChain x)
    (hc' : ((intChains M).d 1 0).hom c' = ((intChains M).d 1 0).hom c)
    (hp : ∀ x : M, ∃ p ∈ connectedComponent x, p ∈ I.interior M ∧ n p * n p = 1) :
    ∃ k : M ≃ₜ M, (∀ x, n x ≠ 0 → k x = x) ∧
      mapChains ⟨k, k.continuous⟩ 1 c - c' ∈ LinearMap.range ((intChains M).d 2 1).hom := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set R := LinearMap.range ((intChains M).d 2 1).hom with hR
  have hRd : ∀ a ∈ R, ((intChains M).d 1 0).hom a = 0 := by
    rintro _ ⟨w, rfl⟩
    exact congrArg (fun f => f.hom w) ((intChains M).d_comp_d 2 1 0)
  -- the boundary of the moved chain
  have hsupp : ∀ g : M → (intChains M).X 0, (Function.support fun x => n x • g x).Finite :=
    fun g => hn.subset fun x hx h => hx (by simp [h])
  have hd : ∀ k : M ≃ₜ M, ((intChains M).d 1 0).hom (mapChains ⟨k, k.continuous⟩ 1 c) =
      ∑ᶠ x, n x • pointChain (k x) := fun k => by
    rw [d_mapChains, hc, map_finsum _ (hsupp _)]
    refine finsum_congr fun x => ?_
    rw [map_zsmul, mapChains_simplexChain]
    rfl
  have hdk₀ : ∀ k : M ≃ₜ M, (∀ x, n x ≠ 0 → k x = x) →
      ((intChains M).d 1 0).hom (mapChains ⟨k, k.continuous⟩ 1 c) =
        ((intChains M).d 1 0).hom c := fun k hk => by
    rw [hd, hc]
    refine finsum_congr fun x => ?_
    by_cases h : n x = 0
    · rw [h, zero_smul, zero_smul]
    · rw [hk x h]
  have hdk : ∀ (k : M ≃ₜ M) (p : M), (∀ x, n x ≠ 0 → x ≠ p → k x = x) →
      ((intChains M).d 1 0).hom (mapChains ⟨k, k.continuous⟩ 1 c) =
        ((intChains M).d 1 0).hom c + n p • (pointChain (k p) - pointChain p) := by
    intro k p hk
    rw [hd, hc, ← sub_eq_iff_eq_add', ← finsum_sub_distrib (hsupp _) (hsupp _),
      finsum_eq_single _ p fun x hx => ?_, zsmul_sub]
    by_cases h : n x = 0
    · rw [h, zero_smul, zero_smul, sub_zero]
    · rw [hk x h hx, sub_self]
  -- the changes of the class by homeomorphisms which fix the boundary
  have hrefl : mapChains ⟨Homeomorph.refl M, (Homeomorph.refl M).continuous⟩ 1 c = c :=
    mapChains_id c
  let G : AddSubgroup ((intChains M).X 1) :=
    { carrier := {h | ∃ k : M ≃ₜ M, IsHomologyTrivial k ∧ (∀ x, n x ≠ 0 → k x = x) ∧
        mapChains ⟨k, k.continuous⟩ 1 c - c - h ∈ R}
      zero_mem' := ⟨Homeomorph.refl M, .refl, fun _ _ => rfl, by
        rw [hrefl, sub_self, sub_zero]
        exact zero_mem R⟩
      add_mem' := by
        rintro a b ⟨k, hk, hkn, hka⟩ ⟨j, hj, hjn, hjb⟩
        refine ⟨k.trans j, hk.trans hj, fun x hx => by
          rw [Homeomorph.trans_apply, hkn x hx, hjn x hx], ?_⟩
        have h1 := hj (mapChains ⟨k, k.continuous⟩ 1 c - c) (by rw [map_sub, hdk₀ k hkn, sub_self])
        have h2 := add_mem (add_mem h1 hka) hjb
        rw [map_sub, ← mapChains_comp] at h2
        refine mem_of_eq_of_mem ?_ h2
        rw [show (⟨k.trans j, (k.trans j).continuous⟩ : C(M, M)) =
          (⟨j, j.continuous⟩ : C(M, M)).comp ⟨k, k.continuous⟩ from rfl]
        abel
      neg_mem' := by
        rintro a ⟨k, hk, hkn, hka⟩
        refine ⟨k.symm, hk.symm, fun x hx => by rw [Homeomorph.symm_apply_eq, hkn x hx], ?_⟩
        have h1 := hk.symm (mapChains ⟨k, k.continuous⟩ 1 c - c) (by
          rw [map_sub, hdk₀ k hkn, sub_self])
        have h2 := neg_mem (add_mem h1 hka)
        rw [map_sub, ← mapChains_comp,
          show (⟨k.symm, k.symm.continuous⟩ : C(M, M)).comp ⟨k, k.continuous⟩ =
            ContinuousMap.id M from ContinuousMap.ext k.symm_apply_apply, mapChains_id] at h2
        refine mem_of_eq_of_mem ?_ h2
        abel }
  have hRG : ∀ a ∈ R, a ∈ G := fun a ha => ⟨Homeomorph.refl M, .refl, fun _ _ => rfl, by
    rw [hrefl, sub_self, zero_sub]
    exact neg_mem ha⟩
  -- a point in every component, moved to the interior points off the boundary of the chain
  choose P hPc hPi hPn using fun a : ConnectedComponents M => show ∃ p : M,
      (p : ConnectedComponents M) = a ∧ p ∈ I.interior M ∧ n p * n p = 1 by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨p, hp1, hp2⟩ := hp x
    exact ⟨p, ConnectedComponents.coe_eq_coe'.2 hp1, hp2⟩
  have hmove : ∀ q : M, ∃ k : M ≃ₜ M, q ∈ I.interior M → n q = 0 → IsHomologyTrivial k ∧
      k (P q) = q ∧ ∀ x, n x ≠ 0 → x ≠ P q → k x = x := fun q => by
    by_cases hq : q ∈ I.interior M ∧ n q = 0
    · have hF : (Function.support n \ {P q}).Finite := hn.subset sdiff_subset
      obtain ⟨k, hk, hkq, hkF⟩ := exists_move I hE (W := connectedComponent q ∩ I.interior M)
        (isOpen_connectedComponent.inter (ModelWithCorners.isOpen_interior one_ne_zero))
        (isPreconnected_inter_interior isOpen_connectedComponent isPreconnected_connectedComponent)
        inter_subset_right hF (p := P q) (q := q)
        ⟨⟨ConnectedComponents.coe_eq_coe'.1 (hPc _), hPi _⟩, fun h => h.2 rfl⟩
        ⟨⟨mem_connectedComponent, hq.1⟩, fun h => h.1 hq.2⟩
      exact ⟨k, fun _ _ => ⟨hk, hkq, fun x hx hx' => hkF x ⟨hx, hx'⟩⟩⟩
    · exact ⟨Homeomorph.refl M, fun h1 h2 => (hq ⟨h1, h2⟩).elim⟩
  choose κ hκ using hmove
  set θ₀ : M → (intChains M).X 1 := fun q =>
    n (P q) • (mapChains ⟨κ q, (κ q).continuous⟩ 1 c - c) with hθ₀
  choose V N hVo hxV hVN _ hNc hV using fun x : M => exists_local_move I hE x univ_mem
  have hcomp : ∀ x, ∀ q ∈ V x, ∀ q' ∈ V x, q ∈ I.interior M → q' ∈ I.interior M → n q = 0 →
      n q' = 0 → ∀ ν ∈ carriedChains (N x) 1,
        ((intChains M).d 1 0).hom ν = pointChain q' - pointChain q →
          θ₀ q' - θ₀ q - ν ∈ G := by
    intro x q hq q' hq' hqi hqi' hqn hqn' ν hν hdν
    have := hNc x
    have hqq' : (q' : ConnectedComponents M) = q := ConnectedComponents.coe_eq_coe'.2
      ((isPathConnected_iff_pathConnectedSpace.2 inferInstance).isConnected.isPreconnected
        |>.subset_connectedComponent (hVN x hq) (hVN x hq'))
    obtain ⟨hk, hkq, hkn⟩ := hκ q hqi hqn
    obtain ⟨hk', hkq', hkn'⟩ := hκ q' hqi' hqn'
    rw [hqq'] at hkq' hkn'
    set p := P q with hp
    obtain ⟨j, hj, hjF, hjN⟩ := hV x (Function.support n \ {p}) (hn.subset sdiff_subset) q
      ⟨⟨hq, hqi⟩, fun h => h.1 hqn⟩ q' ⟨⟨hq', hqi'⟩, fun h => h.1 hqn'⟩
    -- the homeomorphism which goes from `p` to `q`, to `q'` and back fixes the boundary
    set m := mapChains ⟨(κ q).trans j, ((κ q).trans j).continuous⟩ 1 c with hm
    have hdm : ((intChains M).d 1 0).hom m = ((intChains M).d 1 0).hom c +
        n p • (pointChain q' - pointChain p) := by
      have h1 : ((κ q).trans j) p = q' := by rw [Homeomorph.trans_apply, hkq, hj]
      rw [hm, hdk _ p fun y hy hyp => by
        rw [Homeomorph.trans_apply, hkn y hy hyp, hjF y ⟨hy, hyp⟩], h1]
    have hdk' := hdk (κ q') p hkn'
    rw [hkq'] at hdk'
    have haG : m - mapChains ⟨κ q', (κ q').continuous⟩ 1 c ∈ G := by
      refine ⟨((κ q).trans j).trans (κ q').symm, (hk.trans (.of_forall hjN)).trans hk'.symm,
        fun y hy => ?_, ?_⟩
      · rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq, Homeomorph.trans_apply]
        by_cases hyp : y = p
        · rw [hyp, hkq, hj, hkq']
        · rw [hkn y hy hyp, hjF y ⟨hy, hyp⟩, hkn' y hy hyp]
      · have h1 := hk'.symm (m - mapChains ⟨κ q', (κ q').continuous⟩ 1 c) (by
          rw [map_sub, hdm, hdk', sub_self])
        rw [map_sub, ← mapChains_comp, ← mapChains_comp,
          show (⟨(κ q').symm, (κ q').symm.continuous⟩ : C(M, M)).comp ⟨κ q', (κ q').continuous⟩ =
            ContinuousMap.id M from ContinuousMap.ext (κ q').symm_apply_apply, mapChains_id] at h1
        exact h1
    have hb : m - mapChains ⟨κ q, (κ q).continuous⟩ 1 c - n p • ν ∈ R := by
      refine mem_range_of_mem_sup_carriedChains (N := N x) (sub_mem ?_ (Submodule.mem_sup_right
        (zsmul_mem hν _))) ?_
      · have h1 := hjN (mapChains ⟨κ q, (κ q).continuous⟩ 1 c)
        rwa [← mapChains_comp] at h1
      · have h1 := hdk (κ q) p hkn
        rw [hkq] at h1
        rw [map_sub, map_sub, hdm, h1, map_zsmul, hdν]
        simp only [zsmul_sub]
        abel
    have h1 := G.neg_mem (G.zsmul_mem (G.sub_mem haG (hRG _ hb)) (n p))
    have h2 : n p • n p • ν = ν := by rw [smul_smul, hPn, one_smul]
    refine mem_of_eq_of_mem ?_ h1
    simp only [hθ₀, hqq', ← hp, zsmul_sub, h2]
    abel
  -- a chain for every point
  have hpath : ∀ (N : Set M) [ContractibleSpace N], ∀ a ∈ N, ∀ b ∈ N, ∃ η ∈ carriedChains N 1,
      ((intChains M).d 1 0).hom η = pointChain b - pointChain a := fun N _ a ha b hb => by
    obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_simplex_joining N ha hb
    exact ⟨simplexChain γ, simplexChain_mem_carriedChains hγ, by rw [d_simplexChain_one, hγ0, hγ1]⟩
  have hθ : ∀ y : M, ∃ θ : (intChains M).X 1, ∀ O ∈ 𝓝 y, ∃ q ∈ O, q ∈ I.interior M ∧ n q = 0 ∧
      ∃ η ∈ carriedChains O 1, ((intChains M).d 1 0).hom η = pointChain y - pointChain q ∧
        θ - θ₀ q - η ∈ G := by
    intro y
    have := hNc y
    obtain ⟨q₀, hq₀, hqi₀, hqn₀⟩ := exists_mem_interior_notMem I y ((hVo y).mem_nhds (hxV y)) hn
    obtain ⟨η₀, hη₀, hdη₀⟩ := hpath (N y) q₀ (hVN y hq₀) y (hVN y (hxV y))
    refine ⟨θ₀ q₀ + η₀, fun O hO => ?_⟩
    obtain ⟨V', N', hVo', hyV', hVN', hNO', hNc', -⟩ :=
      exists_local_move I hE y (inter_mem hO ((hVo y).mem_nhds (hxV y)))
    obtain ⟨q, hq, hqi, hqn⟩ := exists_mem_interior_notMem I y (hVo'.mem_nhds hyV') hn
    obtain ⟨η, hη, hdη⟩ := hpath N' q (hVN' hq) y (hVN' hyV')
    have hqO := hNO' (hVN' hq)
    refine ⟨q, hqO.1, hqi, Function.notMem_support.1 hqn, η,
      carriedChains_mono (hNO'.trans inter_subset_left) hη, hdη, ?_⟩
    have h1 := hcomp y q₀ hq₀ q hqO.2 hqi₀ hqi (Function.notMem_support.1 hqn₀)
      (Function.notMem_support.1 hqn) (η₀ - η) (sub_mem hη₀ (carriedChains_mono
        (hNO'.trans (inter_subset_right.trans (hVN y))) hη)) (by rw [map_sub, hdη₀, hdη]; abel)
    refine mem_of_eq_of_mem ?_ (G.neg_mem h1)
    abel
  choose θ hθ using hθ
  obtain ⟨Θ, hΘ⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := M) (n := 0)
    fun τ => θ (τ (stdSimplex.vertex 0))
  have key : ∀ a : (intChains M).X 1, Θ (((intChains M).d 1 0).hom a) - a ∈ G := by
    let Q : Submodule ℤ ((intChains M).X 1) :=
      { carrier := {a | Θ (((intChains M).d 1 0).hom a) - a ∈ G}
        zero_mem' := by
          show Θ (((intChains M).d 1 0).hom 0) - 0 ∈ G
          rw [map_zero, map_zero, sub_zero]
          exact G.zero_mem
        add_mem' := fun {a b} ha hb => by
          show Θ (((intChains M).d 1 0).hom (a + b)) - (a + b) ∈ G
          rw [map_add, map_add, add_sub_add_comm]
          exact G.add_mem ha hb
        smul_mem' := fun r a ha => by
          refine mem_of_eq_of_mem (int_smul_eq_zsmul (ModuleCat.isModule _) r a) ?_
          show Θ (((intChains M).d 1 0).hom (r • a)) - r • a ∈ G
          rw [map_zsmul, map_zsmul, ← zsmul_sub]
          exact G.zsmul_mem ha r }
    have hQ : LinearMap.range ((intChains M).d 2 1).hom ⊔ ⨆ x, carriedChains (V x) 1 ≤ Q := by
      refine sup_le (fun a ha => ?_) (iSup_le fun x => carriedChains_le fun σ hσ => ?_)
      · show Θ (((intChains M).d 1 0).hom a) - a ∈ G
        rw [hRd a ha, map_zero, zero_sub]
        exact G.neg_mem (hRG a ha)
      · show Θ (((intChains M).d 1 0).hom (simplexChain σ)) - simplexChain σ ∈ G
        rw [d_simplexChain_one, map_sub, hΘ, hΘ]
        set y := σ (stdSimplex.vertex 0) with hy
        set y' := σ (stdSimplex.vertex 1) with hy'
        obtain ⟨q, hq, hqi, hqn, η, hη, hdη, hqG⟩ := hθ y (V x) ((hVo x).mem_nhds (hσ ⟨_, rfl⟩))
        obtain ⟨q', hq', hqi', hqn', η', hη', hdη', hqG'⟩ :=
          hθ y' (V x) ((hVo x).mem_nhds (hσ ⟨_, rfl⟩))
        have h1 := hcomp x q hq q' hq' hqi hqi' hqn hqn' (η + simplexChain σ - η')
          (carriedChains_mono (hVN x)
            (sub_mem (add_mem hη (simplexChain_mem_carriedChains hσ)) hη'))
          (by rw [map_sub, map_add, hdη, hdη', d_simplexChain_one]; abel)
        refine mem_of_eq_of_mem ?_ (G.sub_mem (G.add_mem h1 hqG') hqG)
        show θ y' - θ y - _ = _
        abel
    exact fun a => hQ (mem_range_sup_iSup_carriedChains (fun x => (hVo x).mem_nhds (hxV x)) a)
  have h1 := key (c' - c)
  rw [map_sub, hc', sub_self, map_zero, zero_sub] at h1
  obtain ⟨k, -, hk, hkc⟩ := G.neg_mem h1
  rw [neg_neg, sub_sub_sub_cancel_right] at hkc
  exact ⟨k, hk, hkc⟩

end EulerVect
