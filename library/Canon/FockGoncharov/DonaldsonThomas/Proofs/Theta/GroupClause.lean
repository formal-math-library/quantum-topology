import Canon.FockGoncharov.DonaldsonThomas.Proofs.BirationalRun
import Canon.FockGoncharov.DonaldsonThomas.Proofs.GeometricRun
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Bases
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ProdZPow
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.SeedQuiver
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ThetaAction

/-!
# An element that is a run moves the labels of the theta functions

A relation of framed local systems that is a run returning to the seed, frozen vertices included,
moves the tropical points of the cluster `A`-variety of the whole seed by the inverse of its
tropical run, keeping the frozen coordinates up to their renaming, which moves the positions on
the boundary intervals as the run is tracked; generically a monomial map
moves them linearly.

## Main statements

* `GarsideBaxter.DonaldsonThomas.IsTrackedRun.exists_groupClause`: the run in the whole seed, the
  birational map and the permutation of the labels.
* `GarsideBaxter.DonaldsonThomas.IsTrackedRun.exists_seedClause`: a run between the seeds of two
  triangulations, read in the whole seed of the first.
* `GarsideBaxter.DonaldsonThomas.exists_labelPerm_of_monomial`: the same for a monomial map.
-/

open Cluster FockGoncharov Surface MvPolynomial

namespace GarsideBaxter.DonaldsonThomas

universe u

/-- The values of the terms of a Laurent polynomial restricted to some indices. -/
theorem sum_restrict {I J K : Type} [Fintype I] [Field K] [CharZero K] (ι : I → J) (x : I → K)
    (θ : (J → ℤ) →₀ ℚ) :
    (θ.mapDomain fun a i => a (ι i)).sum (fun a c => (c : K) * ∏ i, x i ^ a i) =
      θ.sum fun a c => (c : K) * ∏ i, x i ^ a (ι i) :=
  Finsupp.sum_mapDomain_index (fun _ => by simp) fun a c c' => by rw [Rat.cast_add, add_mul]

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M] {P : Finset M} {m : ℕ}
  {F E : Type} [Fintype F] {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- **A run moves the labels.** An element given by a run that returns to the seed is, in the
coordinates of that seed, a run at the exchangeable vertices followed by a renaming that keeps
them, moves the positions on the boundary intervals as the run is tracked and returns every
entry with an exchangeable index; the labels are moved by the inverse of its tropical run, which
keeps those supported on the exchangeable vertices. -/
theorem IsTrackedRun.exists_groupClause {Φ : SystemRel m P}
    {r : Set M × ℕ → Set M × ℕ} (h : IsTrackedRun T T r Φ) (hm : 0 < m) :
    ∃ (ks : List (InnerVertex T.side m)) (π : Equiv.Perm (SeedVertex T.side m))
      (πI : Equiv.Perm (InnerVertex T.side m)) (ks' : List (innerSeedVertices T.side m))
      (τ : Equiv.Perm (SeedVertex T.side m → ℤ)),
      ks'.map Subtype.val = ks.map (innerSeedEmbedding T.side m) ∧
      (∀ i, π (innerSeedEmbedding T.side m i) = innerSeedEmbedding T.side m (πI i)) ∧
      (∀ j, π j ∈ innerSeedVertices T.side m ↔ j ∈ innerSeedVertices T.side m) ∧
      IsBoundaryTracked T T r π ∧
      (∀ a b, a ∈ innerSeedVertices T.side m ∨ b ∈ innerSeedVertices T.side m →
        (ks'.map Subtype.val).foldl (matrixMutation id) (seedExchange T m) (π a) (π b) =
          seedExchange T m a b) ∧
      (∀ l j, tropicalARun (seedExchange T m) (ks'.map Subtype.val) (τ l) (π j) = l j) ∧
      (∀ l, (∀ j, j ∉ innerSeedVertices T.side m → τ l j = 0) ↔
        ∀ j, j ∉ innerSeedVertices T.side m → l j = 0) ∧
      GarsideBaxter.IsBirationallyEqual (Obj := fun K _ => FramedLocalSystem K m P)
        (fun _ _ L L' => L.IsIsomorphic L') (fun _ _ L x => HasInnerCoordinates T L x)
        (fun K _ => Φ K)
        fun _ _ x i => xMutationRun (seedExchange T m) (ks'.map Subtype.val)
          (Function.extend Subtype.val x 1) (π i.1) := by
  classical
  obtain ⟨ks, πI, ⟨π, hpos, hπ, hret⟩, hmap⟩ := h
  set ι := innerSeedEmbedding T.side m
  set ks' : List (innerSeedVertices T.side m) :=
    ks.map fun u => ⟨ι u, mem_innerSeedVertices.2 ⟨u, rfl⟩⟩
  have hval : ks'.map Subtype.val = ks.map ι := by simp [ks', Function.comp_def]
  have hex : ∀ j, π j ∈ innerSeedVertices T.side m ↔ j ∈ innerSeedVertices T.side m := fun j => by
    refine ⟨fun hmem => ?_, fun hmem => ?_⟩ <;>
      obtain ⟨u, hu⟩ := mem_innerSeedVertices.1 hmem
    · exact mem_innerSeedVertices.2 ⟨πI.symm u, π.injective ((hπ (πI.symm u)).trans (by
        rw [Equiv.apply_symm_apply]; exact hu))⟩
    · exact mem_innerSeedVertices.2 ⟨πI u, (hπ u).symm.trans (congrArg π hu)⟩
  obtain ⟨τ, hτ⟩ :=
    exists_perm_tropicalARun (ε := seedExchange T m) seedExchange_skew (ks.map ι) π
  have hfix : ∀ (l : SeedVertex T.side m → ℤ) j, j ∉ innerSeedVertices T.side m →
      τ l (π j) = l j := fun l j hj => by
    refine (Eq.symm ?_).trans (hτ l j)
    refine tropicalARun_apply_of_notMem _ _ _ (fun hmem => hj ((hex j).1 ?_))
    obtain ⟨u, -, hu⟩ := List.mem_map.1 hmem
    exact mem_innerSeedVertices.2 ⟨u, hu⟩
  have hrun : ∀ (K : Type) [Field K] (x : InnerVertex T.side m → K) (i : InnerVertex T.side m),
      xMutationRun (seedExchange T m) (ks'.map Subtype.val)
          (Function.extend Subtype.val x 1) (π i.1) =
        xMutationRun (mTriangulationExchange T m) ks x (πI i) := fun K _ x i => by
    rw [hval, show π i.1 = ι (πI i) from hπ i]
    refine (xMutationRun_injective ι.injective ks
      (fun a c => congrFun (congrFun (seedExchange_submatrix T) a) c) _ (πI i)).trans ?_
    congr 1
    funext c
    exact Subtype.val_injective.extend_apply x 1 c
  refine ⟨ks, π, πI, ks', τ, hval, hπ, hex, hpos, fun a b hab => ?_, ?_, fun l => ?_,
    isBirationallyEqual_of_imageAt hm ?_ (hmap.mono fun K _ _ x _ hx => ?_)⟩
  · rw [hval, seedExchange_eq_vertexExchange]
    convert hret a b (hab.imp (fun ha => mem_innerSeedVertices.1 ha)
      fun hb => mem_innerSeedVertices.1 hb) using 2
    rfl
  · intro l j
    rw [hval]
    exact hτ l j
  · refine ⟨fun hl j hj => ?_, fun hl j hj => ?_⟩
    · rw [← hfix l j hj]
      exact hl _ fun h' => hj ((hex j).1 h')
    · have hj' : π.symm j ∉ innerSeedVertices T.side m := fun h' =>
        hj (π.apply_symm_apply j ▸ (hex (π.symm j)).2 h')
      exact (congrArg (τ l) (π.apply_symm_apply j)).symm.trans ((hfix l _ hj').trans (hl _ hj'))
  · convert isBirationalSelfMap_run (mTriangulationExchange T m) ks πI using 1
    funext K _ x i
    exact hrun K x i
  · exact (funext fun i => hrun K x i) ▸ hx

omit [CompactSpace M] [T2Space M] in
/-- **A run between the seeds of two triangulations.** A change of coordinates that is a run is,
in the whole seed of the first triangulation, a run at the exchangeable vertices followed by a
bijection with the vertices of the second, which carries the exchange matrix to the second one at
every pair with an exchangeable index. -/
theorem IsTrackedRun.exists_seedClause {F' E' : Type} [Fintype F']
    {T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F' E'}
    (h : IsTrackedRun T T' id (SystemRel.id m P)) :
    ∃ (ks : List (innerSeedVertices T.side m)) (π : SeedVertex T'.side m ≃ SeedVertex T.side m),
      (∀ j, π j ∈ innerSeedVertices T.side m ↔ j ∈ innerSeedVertices T'.side m) ∧
      IsBoundaryTracked T T' id π ∧
      (∀ a b, a ∈ innerSeedVertices T'.side m ∨ b ∈ innerSeedVertices T'.side m →
        (ks.map Subtype.val).foldl (matrixMutation id) (seedExchange T m) (π a) (π b) =
          seedExchange T' m a b) ∧
      ∃ q : MvPolynomial (InnerVertex T.side m) ℚ, q ≠ 0 ∧
        ∀ (K : Type) [Field K] [CharZero K] (x : InnerVertex T.side m → K), (∀ i, x i ≠ 0) →
          aeval x q ≠ 0 → ∀ L : FramedLocalSystem K m P, HasInnerCoordinates T L x →
            HasInnerCoordinates T' L fun i => xMutationRun (seedExchange T m) (ks.map Subtype.val)
              (Function.extend SeedVertex.ofInner x 1) (π (SeedVertex.ofInner i)) := by
  classical
  obtain ⟨ks, eI, ⟨π, hpos, hπ, hret⟩, q, hq, hmap⟩ := h
  set ι := innerSeedEmbedding T.side m
  set ks' : List (innerSeedVertices T.side m) :=
    ks.map fun u => ⟨ι u, mem_innerSeedVertices.2 ⟨u, rfl⟩⟩
  have hval : ks'.map Subtype.val = ks.map ι := by simp [ks', Function.comp_def]
  refine ⟨ks', π, fun j => ?_, hpos, fun a b hab => ?_, q, hq, fun K _ _ x hx hqx L hL => ?_⟩
  · rw [mem_innerSeedVertices, mem_innerSeedVertices]
    exact IsSeedRunWith.mem_iff hπ j
  · rw [hval, seedExchange_eq_vertexExchange, seedExchange_eq_vertexExchange]
    convert hret a b (hab.imp (fun ha => mem_innerSeedVertices.1 ha)
      fun hb => mem_innerSeedVertices.1 hb) using 2
    rfl
  · refine (congrArg (HasInnerCoordinates T' L) (funext fun i => ?_)).mpr
      ((hmap K x hx hqx L hL).2 L rfl)
    rw [hval]
    refine (congrArg _ (hπ i)).trans ?_
    refine (xMutationRun_injective ι.injective ks
      (fun a c => congrFun (congrFun (seedExchange_submatrix T) a) c) _ (eI i)).trans ?_
    congr 1
    funext c
    exact ι.injective.extend_apply x 1 c

omit [Fintype F] in
/-- **A monomial map moves the labels linearly.** An element that is generically a monomial map
with an invertible matrix `A` moves the monomials by `l ↦ l A`. -/
theorem exists_labelPerm_of_monomial [Fintype (InnerVertex T.side m)] {Φ : SystemRel m P}
    {A B : Matrix (InnerVertex T.side m) (InnerVertex T.side m) ℤ} (hAB : A * B = 1)
    (hm : 0 < m) (hΦ : HoldsGenerically fun K _ _ x =>
      ImageAt T T Φ K x fun i => ∏ j, x j ^ A i j) :
    ∃ (f : ∀ (K : Type) [Field K],
        (InnerVertex T.side m → K) → InnerVertex T.side m → K)
      (τ : Equiv.Perm (InnerVertex T.side m → ℤ)),
      GarsideBaxter.IsBirationallyEqual (Obj := fun K _ => FramedLocalSystem K m P)
        (fun _ _ L L' => L.IsIsomorphic L') (fun _ _ L x => HasInnerCoordinates T L x)
        (fun K _ => Φ K) f ∧
      ∀ (K : Type) [Field K] (x : InnerVertex T.side m → K), (∀ i, x i ≠ 0) →
        ∀ l : InnerVertex T.side m → ℤ, ∏ i, f K x i ^ l i = ∏ i, x i ^ τ l i := by
  have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
  refine ⟨fun _ _ x i => ∏ j, x j ^ A i j,
    ⟨fun l => Matrix.vecMul l A, fun l => Matrix.vecMul l B, fun l => by
      simp [Matrix.vecMul_vecMul, hAB], fun l => by simp [Matrix.vecMul_vecMul, hBA]⟩,
    isBirationallyEqual_of_imageAt hm (isBirationalSelfMap_monomial hAB) hΦ, fun K _ x hx l => ?_⟩
  calc ∏ i, (∏ j, x j ^ A i j) ^ l i = ∏ i, ∏ j, x j ^ (l i * A i j) :=
        Finset.prod_congr rfl fun i _ => by
          rw [← Finset.prod_zpow]
          exact Finset.prod_congr rfl fun j _ => by rw [← zpow_mul, mul_comm]
    _ = ∏ j, ∏ i, x j ^ (l i * A i j) := Finset.prod_comm
    _ = _ := Finset.prod_congr rfl fun j _ => prod_zpow_eq (hx j) _ _

end GarsideBaxter.DonaldsonThomas
