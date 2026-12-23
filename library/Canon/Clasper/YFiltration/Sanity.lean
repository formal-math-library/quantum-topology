/-
Tests for the clasper filtration and for finite type invariants of 3-manifolds in the sense of
Goussarov and Habiro.
-/
import Canon.Clasper.YFiltration
import Canon.Lemmas.Clasper.YFiltration
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.Combinatorics.SubsetSums
import Canon.Clasper.YSurgery.Sanity

/-!
# Tests for `YClass`, `yFiltration` and `IsYInvariantOfDegree`
-/

namespace Clasper.YFiltrationSanity

open scoped Manifold ContDiff

open Clasper.YSurgerySanity

variable {M N N' : BordismB.ClosedOrientedManifold 3}

/-- Property. Two manifolds `Y_1`-equivalent to `M` have the same class exactly when they are
related by an orientation-preserving diffeomorphism. -/
theorem mk_eq_mk_iff {h : YEquivalent 1 M N} {h' : YEquivalent 1 M N'} :
    YClass.mk M N h = YClass.mk M N' h' ↔ N.orientation.Diffeomorphic N'.orientation :=
  YClass.mk_eq_mk_iff

/-- Property. Every class is the class of a manifold `Y_1`-equivalent to `M`. -/
theorem exists_eq_mk (c : YClass M) : ∃ N h, c = YClass.mk M N h :=
  c.exists_eq_mk

/-- Property. The set of the source, which takes connected manifolds: if `M` is connected, then
every manifold `Y_1`-equivalent to `M` is connected, so every class is the class of a connected
manifold. -/
theorem exists_eq_mk_connectedSpace [ConnectedSpace M.carrier] (c : YClass M) :
    ∃ N h, c = YClass.mk M N h ∧ ConnectedSpace N.carrier :=
  c.exists_eq_mk_connectedSpace

/-- Non-example. The disjoint union of two 3-spheres has no class among the manifolds
`Y_1`-equivalent to the 3-sphere: it is not `Y_1`-equivalent to it. -/
theorem not_yEquivalent_unitSphere_sum :
    ¬ YEquivalent 1 (BordismB.unitSphere 3)
      ((BordismB.unitSphere 3).sum (BordismB.unitSphere 3)) := fun h =>
  not_yEquivalent_sum_unitSphere 1 h.symm

/-- Non-example. Connectedness is not enough for a class: some connected manifold homeomorphic to
`S¹ × S²` is not `Y_1`-equivalent to the 3-sphere, so it has no class among the manifolds
`Y_1`-equivalent to the 3-sphere. -/
theorem exists_connected_not_yEquivalent_one_unitSphere :
    ∃ P : BordismB.ClosedOrientedManifold 3,
      Nonempty (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ P.carrier) ∧
        ConnectedSpace P.carrier ∧ ¬ YEquivalent 1 (BordismB.unitSphere 3) P := by
  obtain ⟨P, e, hc, h⟩ := exists_connected_not_yEquivalent_unitSphere
  exact ⟨P, e, hc, (h 1).1⟩

/-- Property. If `M` is an integral homology 3-sphere, then every class is the class of an
integral homology 3-sphere: surgery on claspers keeps the first homology trivial. -/
theorem exists_eq_mk_isIntegralHomologySphere
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (c : YClass M) :
    ∃ N h, c = YClass.mk M N h ∧ Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier := by
  obtain ⟨N, h, rfl⟩ := c.exists_eq_mk
  exact ⟨N, h, rfl, h.isIntegralHomologySphere_iff.1 hM⟩

/-- Example. Among the manifolds `Y_1`-equivalent to the 3-sphere, the 3-sphere and the 3-sphere
with the opposite orientation have the same class. -/
theorem mk_unitSphere_eq_mk_reverse :
    YClass.mk (BordismB.unitSphere 3) (BordismB.unitSphere 3)
        (YEquivalent.refl 1 (BordismB.unitSphere 3)) =
      YClass.mk (BordismB.unitSphere 3) (BordismB.unitSphere 3).reverse
        (yEquivalent_unitSphere_reverse 1) :=
  YClass.mk_eq_mk_iff.2 (Manifold.Orientation.diffeomorphic_neg_sphereOrientation 3)

/-- Example. The alternating sum of the empty family of claspers in a manifold `N` is the class
of `N`. -/
theorem isSchemeBracket_zero_of (h : YEquivalent 1 M N) :
    IsSchemeBracket M 0 (FreeAbelianGroup.of (YClass.mk M N h)) :=
  Clasper.isSchemeBracket_zero_of h

/-- Value. The alternating sums of the families without nodes are the classes of the manifolds and
nothing else: a connected allowable graph clasper has a node, so such a family is empty. -/
theorem isSchemeBracket_zero_iff {x : FreeAbelianGroup (YClass M)} :
    IsSchemeBracket M 0 x ↔ ∃ c, x = FreeAbelianGroup.of c := by
  constructor
  · rintro ⟨N, m, S, U, κ, W, hW, -, hS, -, h0, -, rfl⟩
    obtain rfl : m = 0 := by
      by_contra hne
      have hi := hS ⟨0, Nat.pos_of_ne_zero hne⟩
      exact (hi.2.1.numNodes_pos hi.1.nonempty).ne'
        (Finset.sum_eq_zero_iff.1 h0 _ (Finset.mem_univ _))
    refine ⟨YClass.mk M (W ∅) (hW ∅), ?_⟩
    rw [Fintype.sum_eq_single (∅ : Finset (Fin 0)) fun s hs => absurd (Subsingleton.elim s ∅) hs,
      Finset.card_empty, pow_zero, one_smul]
  · rintro ⟨c, rfl⟩
    obtain ⟨N, h, rfl⟩ := exists_eq_mk c
    exact isSchemeBracket_zero_of h

/-- Value. The alternating sum of the family whose one member is a connected allowable graph
clasper with `k` nodes in `N` is the class of `N` minus the class of the result of the surgery
on it. -/
theorem isSchemeBracket_sub_of_isYSurgery {k : ℕ} (hN : YEquivalent 1 M N)
    (hN' : YEquivalent 1 M N') (h : IsYSurgery k N N') :
    IsSchemeBracket M k
      (FreeAbelianGroup.of (YClass.mk M N hN) - FreeAbelianGroup.of (YClass.mk M N' hN')) :=
  Clasper.isSchemeBracket_sub_of_isYSurgery hN hN' h

/-- Property. The alternating sum of a family of claspers with at least one node in total has
coefficient sum zero: the family is not empty, and the signs of its subfamilies cancel. -/
theorem coefficient_sum_eq_zero_of_isSchemeBracket {k : ℕ} (hk : 0 < k)
    {x : FreeAbelianGroup (YClass M)} (h : IsSchemeBracket M k x) :
    FreeAbelianGroup.lift (fun _ : YClass M => (1 : ℤ)) x = 0 :=
  augmentation_eq_zero_of_isSchemeBracket hk h

/-- Non-example. The class of a manifold is not the alternating sum of a family of claspers with
at least one node in total. -/
theorem not_isSchemeBracket_of {k : ℕ} (hk : 0 < k) (c : YClass M) :
    ¬ IsSchemeBracket M k (FreeAbelianGroup.of c) := fun h => by
  have h1 := augmentation_eq_zero_of_isSchemeBracket hk h
  rw [augmentation_of] at h1
  exact one_ne_zero h1

/-- Example. The subgroup of index `0` of the clasper filtration is the whole group: the class
of a manifold is the alternating sum of the empty family of claspers. -/
theorem yFiltration_zero (M : BordismB.ClosedOrientedManifold 3) : yFiltration M 0 = ⊤ :=
  Clasper.yFiltration_zero M

/-- Property. For `k ≥ 1` every element of the subgroup of index `k` has coefficient sum zero:
it is killed by the homomorphism to the integers that sends every class to `1`. -/
theorem coefficient_sum_eq_zero {k : ℕ} (hk : 0 < k) {x : FreeAbelianGroup (YClass M)}
    (hx : x ∈ yFiltration M k) : FreeAbelianGroup.lift (fun _ : YClass M => (1 : ℤ)) x = 0 :=
  yFiltration_le_ker_augmentation hk hx

/-- Non-example. For `k ≥ 1` the class of a manifold does not lie in the subgroup of index `k`;
so that subgroup is not the whole group. -/
theorem of_notMem_yFiltration {k : ℕ} (hk : 0 < k) (c : YClass M) :
    FreeAbelianGroup.of c ∉ yFiltration M k ∧ yFiltration M k ≠ ⊤ := by
  refine ⟨Clasper.of_notMem_yFiltration hk c, fun h => ?_⟩
  exact Clasper.of_notMem_yFiltration hk c (h ▸ AddSubgroup.mem_top _)

/-- Value. A family with two members: for two connected allowable graph claspers `S 0` and
`S 1` in `N` with disjoint neighbourhoods, the class of `N`, minus the classes of the results
`N₁` and `N₂` of the surgeries on each of them, plus the class of the result `N₁₂` of the
surgery on both, lies in the subgroup whose index is the sum of their numbers of nodes. -/
theorem sub_sub_add_mem_yFiltration {N₁ N₂ N₁₂ : BordismB.ClosedOrientedManifold 3}
    (hN : YEquivalent 1 M N) (hN₁ : YEquivalent 1 M N₁) (hN₂ : YEquivalent 1 M N₂)
    (hN₁₂ : YEquivalent 1 M N₁₂)
    (S : Fin 2 → GraphClasper N.orientation (∅ : Set N.carrier)) (U : Fin 2 → Set N.carrier)
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → N.carrier)
    (hS : ∀ i, IsConnected (S i).carrier ∧ (S i).IsAllowable ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hU : Disjoint (U 0) (U 1))
    (h₁ : IsTubeSurgery N.orientation (κ 0) N₁.orientation)
    (h₂ : IsTubeSurgery N.orientation (κ 1) N₂.orientation)
    (h₁₂ : IsTubeSurgery N.orientation
      (fun p : (Σ i : Fin 2, Fin (S i).numEdges × Bool) => κ p.1 p.2) N₁₂.orientation) :
    FreeAbelianGroup.of (YClass.mk M N hN) - FreeAbelianGroup.of (YClass.mk M N₁ hN₁) -
        FreeAbelianGroup.of (YClass.mk M N₂ hN₂) + FreeAbelianGroup.of (YClass.mk M N₁₂ hN₁₂) ∈
      yFiltration M ((S 0).numNodes + (S 1).numNodes) :=
  AddSubgroup.subset_closure (isSchemeBracket_pair hN hN₁ hN₂ hN₁₂ S U κ hS hU h₁ h₂ h₁₂)

/-- The generators of the source. Let `S` be a family of connected allowable graph claspers in
`M` itself, with pairwise disjoint neighbourhoods, and for every subfamily `s` let `W s` be a
result of the surgery on the members of `s`, a manifold `Y_1`-equivalent to `M`. Then the
alternating sum of the classes of the manifolds `W s` over the subfamilies, the element
`[M, S]` of the source, lies in the subgroup whose index is the total number of nodes of the
family. So the subgroup generated by the families in `M` itself lies in the subgroup of the
same index of the clasper filtration. -/
theorem sum_mem_yFiltration_of_family_in_self {m : ℕ}
    (S : Fin m → GraphClasper M.orientation (∅ : Set M.carrier)) (U : Fin m → Set M.carrier)
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier)
    (W : Finset (Fin m) → BordismB.ClosedOrientedManifold 3) (hW : ∀ s, YEquivalent 1 M (W s))
    (hS : ∀ i, IsConnected (S i).carrier ∧ (S i).IsAllowable ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hsurg : ∀ s : Finset (Fin m), IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation) :
    ∑ s : Finset (Fin m), (-1 : ℤ) ^ s.card • FreeAbelianGroup.of (YClass.mk M (W s) (hW s)) ∈
      yFiltration M (∑ i, (S i).numNodes) :=
  AddSubgroup.subset_closure
    ⟨M, m, S, U, κ, W, hW, YEquivalent.refl 1 M, hS, hU, rfl, hsurg, rfl⟩

/-- The families in `M` itself, index `0`. A family of connected allowable graph claspers in
`M` itself with no node at all is empty, and its alternating sum is the class of `M`. So the
alternating sums of the families in `M` alone with `0` nodes are the class of `M` and nothing
else, and they generate the multiples of that class, where the subgroup of index `0` of the
clasper filtration is the whole group. -/
theorem sum_eq_of_family_in_self_of_numNodes_eq_zero {m : ℕ}
    (S : Fin m → GraphClasper M.orientation (∅ : Set M.carrier)) (U : Fin m → Set M.carrier)
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier)
    (W : Finset (Fin m) → BordismB.ClosedOrientedManifold 3) (hW : ∀ s, YEquivalent 1 M (W s))
    (hS : ∀ i, IsConnected (S i).carrier ∧ (S i).IsAllowable ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hsurg : ∀ s : Finset (Fin m), IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation)
    (h0 : ∑ i, (S i).numNodes = 0) :
    ∑ s : Finset (Fin m), (-1 : ℤ) ^ s.card • FreeAbelianGroup.of (YClass.mk M (W s) (hW s)) =
      FreeAbelianGroup.of (YClass.mk M M (YEquivalent.refl 1 M)) := by
  have hm : m = 0 := by
    by_contra hne
    have hi := (Finset.sum_eq_zero_iff.1 h0) ⟨0, Nat.pos_of_ne_zero hne⟩ (Finset.mem_univ _)
    have hpos := (hS ⟨0, Nat.pos_of_ne_zero hne⟩).2.1.numNodes_pos
      (hS ⟨0, Nat.pos_of_ne_zero hne⟩).1.nonempty
    omega
  subst hm
  have hempty : IsEmpty (Σ i : (∅ : Finset (Fin 0)), Fin (S i).numEdges × Bool) :=
    ⟨fun p => p.1.1.elim0⟩
  have hd : M.orientation.Diffeomorphic (W ∅).orientation :=
    (isTubeSurgery_of_isEmpty_iff _ _ _).1 (hsurg ∅)
  rw [Fintype.sum_eq_single (∅ : Finset (Fin 0))]
  · rw [Finset.card_empty, pow_zero, one_smul]
    exact congrArg _ (YClass.mk_eq_mk_iff.2 hd.symm)
  · intro s hs
    exact absurd (Subsingleton.elim s ∅) hs

/-- Why the families are taken in every manifold of the class. In the flat 3-torus `T` there is
a connected allowable graph clasper with one node such that, for a result `N` of the surgery on
it, the class of `T` minus the class of `N` — the alternating sum of a family with one member
in `T` itself, an element of the subgroup of index `1` — is not a multiple of the class of `T`.
So the multiples of the class of `T`, which are all that the families in `T` itself give at
index `0`, do not contain the subgroup of index `1`: with the families in the given manifold
alone the subgroups would not descend, whereas the subgroup of index `1` of the clasper
filtration lies in that of index `0`. -/
theorem exists_sub_mem_yFiltration_one_torus_notMem_zmultiples :
    ∃ (N : BordismB.ClosedOrientedManifold 3)
      (h : YEquivalent 1 InstantonFloer.TorusAxis.closedManifold N),
      IsYSurgery 1 InstantonFloer.TorusAxis.closedManifold N ∧
        FreeAbelianGroup.of (YClass.mk InstantonFloer.TorusAxis.closedManifold
            InstantonFloer.TorusAxis.closedManifold
            (YEquivalent.refl 1 InstantonFloer.TorusAxis.closedManifold)) -
          FreeAbelianGroup.of (YClass.mk InstantonFloer.TorusAxis.closedManifold N h) ∈
            yFiltration InstantonFloer.TorusAxis.closedManifold 1 ∧
        FreeAbelianGroup.of (YClass.mk InstantonFloer.TorusAxis.closedManifold
            InstantonFloer.TorusAxis.closedManifold
            (YEquivalent.refl 1 InstantonFloer.TorusAxis.closedManifold)) -
          FreeAbelianGroup.of (YClass.mk InstantonFloer.TorusAxis.closedManifold N h) ∉
            AddSubgroup.zmultiples (FreeAbelianGroup.of
              (YClass.mk InstantonFloer.TorusAxis.closedManifold
                InstantonFloer.TorusAxis.closedManifold
                (YEquivalent.refl 1 InstantonFloer.TorusAxis.closedManifold))) := by
  classical
  obtain ⟨N, hN, -, hne⟩ := exists_isYSurgery_one_torus_not_diffeomorphic
  refine ⟨N, YEquivalent.of_isYSurgery hN, hN,
    Clasper.sub_mem_yFiltration_of_isYSurgery _ _ hN, fun hmem => ?_⟩
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
  have hcls : YClass.mk InstantonFloer.TorusAxis.closedManifold
      InstantonFloer.TorusAxis.closedManifold
      (YEquivalent.refl 1 InstantonFloer.TorusAxis.closedManifold) ≠
      YClass.mk InstantonFloer.TorusAxis.closedManifold N (YEquivalent.of_isYSurgery hN) :=
    fun h => hne (YClass.mk_eq_mk_iff.1 h)
  have h1 := congrArg
    (FreeAbelianGroup.lift fun c : YClass InstantonFloer.TorusAxis.closedManifold =>
      if c = YClass.mk InstantonFloer.TorusAxis.closedManifold N (YEquivalent.of_isYSurgery hN)
        then (1 : ℤ) else 0) hn
  rw [map_zsmul, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
    if_neg hcls, if_pos rfl] at h1
  simp at h1

/-- Property. The filtration depends only on the class of the manifold. Let `N` be
`Y_1`-equivalent to `M`. An integer combination of classes of manifolds `Y_1`-equivalent to `N`
lies in the subgroup of index `k` of the filtration of `N` exactly when the same combination
lies in the subgroup of index `k` of the filtration of `M`. So the subgroup of index `k` of `M`
holds the elements `[N, S]` of the source for the manifolds `N` of the class of `M` and the
families `S` in `N` itself, and it is generated by them. -/
theorem sum_mem_yFiltration_iff_of_yEquivalent (h : YEquivalent 1 M N) {k : ℕ} {ι : Type*}
    (s : Finset ι) (a : ι → ℤ) (W : ι → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ j, YEquivalent 1 N (W j)) :
    ∑ j ∈ s, a j • FreeAbelianGroup.of (YClass.mk N (W j) (hW j)) ∈ yFiltration N k ↔
      ∑ j ∈ s, a j • FreeAbelianGroup.of (YClass.mk M (W j) (h.trans (hW j))) ∈
        yFiltration M k :=
  Clasper.sum_mem_yFiltration_iff_of_yEquivalent h s a W hW

/-- Property. The first step of the descent: for `k ≥ 1` the subgroup of index `k` lies in the
subgroup of index `1`, and so in the subgroup of index `0`. -/
theorem yFiltration_le_one {k : ℕ} (hk : 0 < k) :
    yFiltration M k ≤ yFiltration M 1 ∧ yFiltration M 1 ≤ yFiltration M 0 :=
  ⟨Clasper.yFiltration_le_one hk, by rw [Clasper.yFiltration_zero]; exact le_top⟩

/-- Property (surgery in stages). Let `S 0, …, S m` be connected allowable graph claspers in `N`
with pairwise disjoint neighbourhoods, and for every subfamily `s` let `W s` be a result of the
surgery on the members of `s`. The alternating sum of the family is the alternating sum of the
family without its last member, minus the alternating sum of the images of these members in
the manifold obtained from `N` by surgery on the last one. So it lies in the subgroup whose
index is the number of nodes of the family without its last member. -/
theorem sum_mem_yFiltration_castSucc {m : ℕ} (hN : YEquivalent 1 M N)
    (S : Fin (m + 1) → GraphClasper N.orientation (∅ : Set N.carrier))
    (U : Fin (m + 1) → Set N.carrier)
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → N.carrier)
    (W : Finset (Fin (m + 1)) → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ s, YEquivalent 1 M (W s))
    (hS : ∀ i, IsConnected (S i).carrier ∧ (S i).IsAllowable ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hsurg : ∀ s : Finset (Fin (m + 1)), IsTubeSurgery N.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation) :
    ∑ s : Finset (Fin (m + 1)),
        (-1 : ℤ) ^ s.card • FreeAbelianGroup.of (YClass.mk M (W s) (hW s)) ∈
      yFiltration M (∑ i : Fin m, (S i.castSucc).numNodes) := by
  classical
  obtain ⟨j, S', U', κ', hjc, hS', hU', hst⟩ := Clasper.exists_stage_family S
    (fun i => (hS i).2.2) hU {Fin.last m} Fin.castSuccEmb
    (fun i => by simp [Fin.castSucc_ne_last]) (hsurg {Fin.last m})
  rw [Finset.sum_finset_fin_succ]
  have h₁ : IsSchemeBracket M (∑ i : Fin m, (S i.castSucc).numNodes)
      (∑ s : Finset (Fin m), (-1 : ℤ) ^ s.card •
        FreeAbelianGroup.of (YClass.mk M (W (s.map Fin.castSuccEmb)) (hW _))) := by
    refine ⟨N, m, fun i => S i.castSucc, fun i => U i.castSucc, fun i => κ i.castSucc,
      fun s => W (s.map Fin.castSuccEmb), fun s => hW _, hN, fun i => hS i.castSucc,
      fun i i' hii' => hU fun h => hii' (Fin.castSucc_injective _ h), rfl, fun s => ?_, rfl⟩
    exact (Clasper.isTubeSurgery_sigma_map_iff (fun i => κ i) (s.map Fin.castSuccEmb)
      Fin.castSuccEmb s (fun k => by simp)).1 (hsurg _)
  have h₂ : IsSchemeBracket M (∑ i : Fin m, (S i.castSucc).numNodes)
      (∑ s : Finset (Fin m), (-1 : ℤ) ^ s.card • FreeAbelianGroup.of
        (YClass.mk M (W (insert (Fin.last m) (s.map Fin.castSuccEmb))) (hW _))) := by
    have hcon : ∀ i, IsConnected (S' i).carrier := fun i => by
      rw [(hS' i).2.2.2.1]
      exact (hS _).1.image j (hjc.mono fun x hx => Set.mem_iUnion.2
        ⟨i, Clasper.GraphClasper.IsSurgeryTube.carrier_subset (hS _).2.2 hx⟩)
    refine ⟨W {Fin.last m}, m, S', U', κ',
      fun s => W (insert (Fin.last m) (s.map Fin.castSuccEmb)), fun s => hW _, hW _,
      fun i => ⟨hcon i, ?_, (hS' i).2.2.2.2⟩, hU', ?_, fun s => ?_, rfl⟩
    · have h := (GraphClasper.isAllowable_iff_of_isConnected (hS i.castSucc).1).1
        (hS i.castSucc).2.1
      refine (GraphClasper.isAllowable_iff_of_isConnected (hcon i)).2 ⟨?_, ?_⟩
      · rw [(hS' i).2.2.1]; exact h.1
      · rw [(hS' i).1]; exact h.2
    · exact Finset.sum_congr rfl fun i _ => (hS' i).1
    · exact hst s _ (fun k => by simp) (hsurg _)
  have h : (∑ s : Finset (Fin m), (-1 : ℤ) ^ (s.map Fin.castSuccEmb).card •
        FreeAbelianGroup.of (YClass.mk M (W (s.map Fin.castSuccEmb)) (hW _))) +
      ∑ s : Finset (Fin m), (-1 : ℤ) ^ (insert (Fin.last m) (s.map Fin.castSuccEmb)).card •
        FreeAbelianGroup.of
          (YClass.mk M (W (insert (Fin.last m) (s.map Fin.castSuccEmb))) (hW _)) =
      (∑ s : Finset (Fin m), (-1 : ℤ) ^ s.card •
        FreeAbelianGroup.of (YClass.mk M (W (s.map Fin.castSuccEmb)) (hW _))) -
      ∑ s : Finset (Fin m), (-1 : ℤ) ^ s.card • FreeAbelianGroup.of
        (YClass.mk M (W (insert (Fin.last m) (s.map Fin.castSuccEmb))) (hW _)) := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_map]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map,
        pow_succ, mul_neg_one, neg_smul]
  rw [h]
  exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure h₁) (AddSubgroup.subset_closure h₂)

/-- Property (a step of the descent beyond index `1`). A generator of the subgroup of index
`k + 1` one of whose members has exactly one node lies in the subgroup of index `k`: if the
family `S 0, …, S m` has `k + 1` nodes in total and its last member has one node, then its
alternating sum lies in the subgroup of index `k`. -/
theorem sum_mem_yFiltration_of_numNodes_last_eq_one {m k : ℕ} (hN : YEquivalent 1 M N)
    (S : Fin (m + 1) → GraphClasper N.orientation (∅ : Set N.carrier))
    (U : Fin (m + 1) → Set N.carrier)
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → N.carrier)
    (W : Finset (Fin (m + 1)) → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ s, YEquivalent 1 M (W s))
    (hS : ∀ i, IsConnected (S i).carrier ∧ (S i).IsAllowable ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hk : ∑ i, (S i).numNodes = k + 1) (h1 : (S (Fin.last m)).numNodes = 1)
    (hsurg : ∀ s : Finset (Fin (m + 1)), IsTubeSurgery N.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation) :
    ∑ s : Finset (Fin (m + 1)),
        (-1 : ℤ) ^ s.card • FreeAbelianGroup.of (YClass.mk M (W s) (hW s)) ∈
      yFiltration M k := by
  have h := sum_mem_yFiltration_castSucc hN S U κ W hW hS hU hsurg
  rw [Fin.sum_univ_castSucc, h1] at hk
  rwa [Nat.add_right_cancel hk] at h

/-- Property. The difference of the classes of a manifold and of the result of a `Y_k`-surgery
on it lies in the subgroup of index `k`: it is the alternating sum of a family with one
member. -/
theorem sub_mem_yFiltration_of_isYSurgery {k : ℕ} (hN : YEquivalent 1 M N)
    (hN' : YEquivalent 1 M N') (h : IsYSurgery k N N') :
    FreeAbelianGroup.of (YClass.mk M N hN) - FreeAbelianGroup.of (YClass.mk M N' hN') ∈
      yFiltration M k :=
  Clasper.sub_mem_yFiltration_of_isYSurgery hN hN' h

/-- Property. The source's remark on `Y_k`-equivalent manifolds, for chains which stay among the
manifolds `Y_1`-equivalent to `M`: if two such manifolds are joined by a chain of such
manifolds, each related to the next by a `Y_k`-surgery in one of the two directions or by an
orientation-preserving diffeomorphism, then the difference of their classes lies in the subgroup
of index `k`. -/
theorem sub_mem_yFiltration_of_eqvGen {k : ℕ}
    {a b : {N : BordismB.ClosedOrientedManifold 3 // YEquivalent 1 M N}}
    (h : Relation.EqvGen
      (fun a b : {N : BordismB.ClosedOrientedManifold 3 // YEquivalent 1 M N} =>
        IsYSurgery k a.1 b.1 ∨ a.1.orientation.Diffeomorphic b.1.orientation) a b) :
    FreeAbelianGroup.of (YClass.mk M a.1 a.2) - FreeAbelianGroup.of (YClass.mk M b.1 b.2) ∈
      yFiltration M k :=
  Clasper.sub_mem_yFiltration_of_eqvGen h

/-- Value. The subgroup of index `1` consists of the elements with coefficient sum zero: it is
spanned by the differences of two classes, any two manifolds `Y_1`-equivalent to `M` being
joined by `Y_1`-surgeries and orientation-preserving diffeomorphisms. -/
theorem mem_yFiltration_one_iff {x : FreeAbelianGroup (YClass M)} :
    x ∈ yFiltration M 1 ↔ FreeAbelianGroup.lift (fun _ : YClass M => (1 : ℤ)) x = 0 := by
  rw [Clasper.yFiltration_one]
  exact AddMonoidHom.mem_ker

/-- Example. A family with one member: for some result `N` of the surgery on the Y-clasper in
the 3-sphere, the difference of the classes of the 3-sphere and of `N` lies in the subgroup of
index `1` of the clasper filtration of the 3-sphere. -/
theorem exists_sub_mem_yFiltration_one_unitSphere :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (h : YEquivalent 1 (BordismB.unitSphere 3) N),
      IsYSurgery 1 (BordismB.unitSphere 3) N ∧
        FreeAbelianGroup.of (YClass.mk (BordismB.unitSphere 3) (BordismB.unitSphere 3)
            (YEquivalent.refl 1 (BordismB.unitSphere 3))) -
          FreeAbelianGroup.of (YClass.mk (BordismB.unitSphere 3) N h) ∈
            yFiltration (BordismB.unitSphere 3) 1 := by
  obtain ⟨N, hN, h⟩ := exists_isYSurgery_one_unitSphere
  exact ⟨N, h, hN, Clasper.sub_mem_yFiltration_of_isYSurgery _ h hN⟩

section Invariant

variable {A : Type*} [AddCommGroup A]

/-- Example. The zero homomorphism is a finite type invariant of every degree. -/
theorem isYInvariantOfDegree_zero (M : BordismB.ClosedOrientedManifold 3) (d : ℕ) :
    IsYInvariantOfDegree M d (0 : FreeAbelianGroup (YClass M) →+ A) :=
  Clasper.isYInvariantOfDegree_zero M d

/-- Example. The invariant with constant value `1`, that is the homomorphism to the integers
that sends every class to `1`, is a finite type invariant of degree `0`, and of every degree. -/
theorem isYInvariantOfDegree_const_one (M : BordismB.ClosedOrientedManifold 3) (d : ℕ) :
    IsYInvariantOfDegree M d (FreeAbelianGroup.lift fun _ : YClass M => (1 : ℤ)) :=
  isYInvariantOfDegree_augmentation M d

/-- Property. A finite type invariant of degree `0` is constant: it takes the same value on all
manifolds `Y_1`-equivalent to `M`. -/
theorem eq_of_isYInvariantOfDegree_zero {v : FreeAbelianGroup (YClass M) →+ A}
    (hv : IsYInvariantOfDegree M 0 v) (hN : YEquivalent 1 M N) (hN' : YEquivalent 1 M N') :
    v (FreeAbelianGroup.of (YClass.mk M N hN)) = v (FreeAbelianGroup.of (YClass.mk M N' hN')) :=
  hv.eq_of_degree_zero hN hN'

/-- Value. The finite type invariants of degree `0` are the constant ones: the homomorphisms
which take the same value on the classes of all manifolds `Y_1`-equivalent to `M`. -/
theorem isYInvariantOfDegree_zero_iff {v : FreeAbelianGroup (YClass M) →+ A} :
    IsYInvariantOfDegree M 0 v ↔
      ∀ c c' : YClass M, v (FreeAbelianGroup.of c) = v (FreeAbelianGroup.of c') :=
  Clasper.isYInvariantOfDegree_zero_iff

/-- Property. A finite type invariant of degree `d` does not change under a
`Y_(d+1)`-surgery. -/
theorem eq_of_isYSurgery {d : ℕ} {v : FreeAbelianGroup (YClass M) →+ A}
    (hv : IsYInvariantOfDegree M d v) (hN : YEquivalent 1 M N) (hN' : YEquivalent 1 M N')
    (h : IsYSurgery (d + 1) N N') :
    v (FreeAbelianGroup.of (YClass.mk M N hN)) = v (FreeAbelianGroup.of (YClass.mk M N' hN')) :=
  hv.eq_of_isYSurgery hN hN' h

/-- Property. A finite type invariant of degree `d` does not distinguish two manifolds
`Y_1`-equivalent to `M` which are joined by a chain of such manifolds, each related to the next
by a `Y_(d+1)`-surgery in one of the two directions or by an orientation-preserving
diffeomorphism. -/
theorem eq_of_eqvGen {d : ℕ} {v : FreeAbelianGroup (YClass M) →+ A}
    (hv : IsYInvariantOfDegree M d v)
    {a b : {N : BordismB.ClosedOrientedManifold 3 // YEquivalent 1 M N}}
    (h : Relation.EqvGen
      (fun a b : {N : BordismB.ClosedOrientedManifold 3 // YEquivalent 1 M N} =>
        IsYSurgery (d + 1) a.1 b.1 ∨ a.1.orientation.Diffeomorphic b.1.orientation) a b) :
    v (FreeAbelianGroup.of (YClass.mk M a.1 a.2)) =
      v (FreeAbelianGroup.of (YClass.mk M b.1 b.2)) :=
  hv.eq_of_eqvGen h

open Classical in
/-- Non-example. The homomorphism that reads off the coefficient of the class of `M` is not a
finite type invariant of degree `0` as soon as some manifold `Y_1`-equivalent to `M` is not
related to `M` by an orientation-preserving diffeomorphism: it is not constant. -/
theorem not_isYInvariantOfDegree_zero_of_not_diffeomorphic (h : YEquivalent 1 M N)
    (hMN : ¬ M.orientation.Diffeomorphic N.orientation) :
    ¬ IsYInvariantOfDegree M 0 (FreeAbelianGroup.lift fun c : YClass M =>
      if c = YClass.mk M M (YEquivalent.refl 1 M) then (1 : ℤ) else 0) := fun hv => by
  have h1 := hv.eq_of_degree_zero (YEquivalent.refl 1 M) h
  rw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, if_pos rfl, if_neg] at h1
  · exact one_ne_zero h1
  · intro h2
    exact hMN (YClass.mk_eq_mk_iff.1 h2.symm)

open Classical in
/-- Non-example, the flat 3-torus `T`. The homomorphism that reads off the coefficient of the class
of `T` is no finite type invariant of degree `0`: surgery on a clasper with one node in `T` gives a
manifold that is not diffeomorphic to it. -/
theorem not_isYInvariantOfDegree_zero_torus :
    ¬ IsYInvariantOfDegree InstantonFloer.TorusAxis.closedManifold 0
      (FreeAbelianGroup.lift fun c : YClass InstantonFloer.TorusAxis.closedManifold =>
        if c = YClass.mk _ _ (YEquivalent.refl 1 InstantonFloer.TorusAxis.closedManifold)
          then (1 : ℤ) else 0) := by
  obtain ⟨N, hN, -, hne⟩ := exists_isYSurgery_one_torus_not_diffeomorphic
  exact not_isYInvariantOfDegree_zero_of_not_diffeomorphic (YEquivalent.of_isYSurgery hN) hne

/-- Property. A homomorphism is a finite type invariant of degree `d` exactly when it vanishes
on the alternating sum of every family of claspers with `d + 1` nodes in total. -/
theorem isYInvariantOfDegree_iff_forall_isSchemeBracket {d : ℕ}
    {v : FreeAbelianGroup (YClass M) →+ A} :
    IsYInvariantOfDegree M d v ↔ ∀ x, IsSchemeBracket M (d + 1) x → v x = 0 := by
  constructor
  · intro hv x hx
    exact hv x (AddSubgroup.subset_closure hx)
  · intro h x hx
    have hle : yFiltration M (d + 1) ≤ v.ker :=
      (AddSubgroup.closure_le _).2 fun y hy => AddMonoidHom.mem_ker.2 (h y hy)
    exact AddMonoidHom.mem_ker.1 (hle hx)

/-- Property. The finite type invariants of degree `d` with values in a given group form a
subgroup of the homomorphisms: the sum of two of them and the negative of one of them are
finite type invariants of degree `d`. -/
theorem isYInvariantOfDegree_add_neg {d : ℕ} {v w : FreeAbelianGroup (YClass M) →+ A}
    (hv : IsYInvariantOfDegree M d v) (hw : IsYInvariantOfDegree M d w) :
    IsYInvariantOfDegree M d (v + w) ∧ IsYInvariantOfDegree M d (-v) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [AddMonoidHom.add_apply, hv x hx, hw x hx, add_zero]
  · rw [AddMonoidHom.neg_apply, hv x hx, neg_zero]

/-- Property. A homomorphism of the groups of values carries the finite type invariants of
degree `d` to finite type invariants of degree `d`. -/
theorem isYInvariantOfDegree_comp {B : Type*} [AddCommGroup B] {d : ℕ}
    {v : FreeAbelianGroup (YClass M) →+ A} (f : A →+ B) (hv : IsYInvariantOfDegree M d v) :
    IsYInvariantOfDegree M d (f.comp v) := fun x hx => by
  rw [AddMonoidHom.comp_apply, hv x hx, map_zero]

end Invariant

end Clasper.YFiltrationSanity
