/-
Basic facts on the clasper filtration of the free abelian group on the classes of closed
oriented 3-manifolds.
-/
import Canon.Clasper.YFiltration
import Canon.Lemmas.Clasper.YSurgery

/-!
# The clasper filtration: basic facts

## Main results

* `Clasper.YClass.mk_eq_mk_iff`: two manifolds have the same class exactly when they are related
  by an orientation-preserving diffeomorphism.
* `Clasper.yFiltration_zero`: the subgroup of index `0` is the whole group.
* `Clasper.yFiltration_le_ker_augmentation`: for `k ≥ 1` the subgroup of index `k` lies in the
  kernel of the augmentation, which sends every class to `1`.
* `Clasper.sub_mem_yFiltration_of_isYSurgery`: the difference of the classes of a manifold and
  of the result of a `Y_k`-surgery on it lies in the subgroup of index `k`.
* `Clasper.isSchemeBracket_pair`: the alternating sum of a family with two members.
* `Clasper.sub_mem_yFiltration_of_eqvGen`: so does the difference of the classes of two manifolds
  joined, inside the class of `M`, by a chain of `Y_k`-surgeries and orientation-preserving
  diffeomorphisms.
* `Clasper.yFiltration_one`: the subgroup of index `1` is the kernel of the augmentation.
* `Clasper.sum_mem_yFiltration_iff_of_yEquivalent`: the filtration depends only on the
  `Y_1`-equivalence class of the manifold.
* `Clasper.isYInvariantOfDegree_zero_iff`: the invariants of degree `0` are the homomorphisms
  which take the same value on all classes.
* `Clasper.IsYInvariantOfDegree.eq_of_eqvGen`: an invariant of degree `d` takes the same value on
  two manifolds joined, inside the class of `M`, by a chain of `Y_(d+1)`-surgeries and
  orientation-preserving diffeomorphisms.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {M N N' : BordismB.ClosedOrientedManifold 3}

/-- Two manifolds `Y_1`-equivalent to `M` have the same class exactly when they are related by
an orientation-preserving diffeomorphism. -/
theorem YClass.mk_eq_mk_iff {h : YEquivalent 1 M N} {h' : YEquivalent 1 M N'} :
    YClass.mk M N h = YClass.mk M N' h' ↔ N.orientation.Diffeomorphic N'.orientation := by
  refine ⟨fun heq => ?_, fun hd => Quot.sound hd⟩
  have key : ∀ a b : {N : BordismB.ClosedOrientedManifold 3 // YEquivalent 1 M N},
      Relation.EqvGen (fun N N' : {N : BordismB.ClosedOrientedManifold 3 // YEquivalent 1 M N} =>
        N.1.orientation.Diffeomorphic N'.1.orientation) a b →
      a.1.orientation.Diffeomorphic b.1.orientation := by
    intro a b hab
    induction hab with
    | rel a b h => exact h
    | refl a => exact ⟨Diffeomorph.refl _ _ _, a.1.orientation.preserves_diffeomorph_refl⟩
    | symm a b _ ih =>
      obtain ⟨f, hf⟩ := ih
      exact ⟨f.symm, hf.diffeomorph_symm⟩
    | trans a b c _ _ ih ih' =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨g, hg⟩ := ih'
      exact ⟨f.trans g, hf.diffeomorph_trans hg⟩
  exact key ⟨N, h⟩ ⟨N', h'⟩ (Quot.eqvGen_exact heq)

/-- Every class is the class of a manifold `Y_1`-equivalent to `M`. -/
theorem YClass.exists_eq_mk (c : YClass M) : ∃ N h, c = YClass.mk M N h := by
  induction c using Quot.ind with
  | mk a => exact ⟨a.1, a.2, rfl⟩

/-- The augmentation of the free abelian group on the classes of manifolds `Y_1`-equivalent to
`M`: the homomorphism to the integers that sends every class to `1`. -/
noncomputable def augmentation (M : BordismB.ClosedOrientedManifold 3) :
    FreeAbelianGroup (YClass M) →+ ℤ :=
  FreeAbelianGroup.lift fun _ => 1

/-- The augmentation sends every class to `1`. -/
@[simp] theorem augmentation_of (c : YClass M) : augmentation M (FreeAbelianGroup.of c) = 1 :=
  FreeAbelianGroup.lift_apply_of _ _

/-- The alternating sum of a family of claspers with at least one node in total has
augmentation zero. -/
theorem augmentation_eq_zero_of_isSchemeBracket {k : ℕ} (hk : 0 < k)
    {x : FreeAbelianGroup (YClass M)} (h : IsSchemeBracket M k x) : augmentation M x = 0 := by
  obtain ⟨N, m, S, U, κ, W, hW, -, -, -, hsum, -, rfl⟩ := h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp at hsum
      omega
    · exact h0
  simp only [map_sum, map_zsmul, augmentation_of, smul_eq_mul, mul_one]
  have h1 := Finset.sum_powerset_neg_one_pow_card (α := Fin m) (x := Finset.univ)
  rw [Finset.powerset_univ] at h1
  rw [h1, if_neg]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact Finset.univ_nonempty.ne_empty

/-- For `k ≥ 1` the subgroup of index `k` of the clasper filtration lies in the kernel of the
augmentation. -/
theorem yFiltration_le_ker_augmentation {k : ℕ} (hk : 0 < k) :
    yFiltration M k ≤ (augmentation M).ker := by
  refine (AddSubgroup.closure_le _).2 fun x hx => ?_
  exact augmentation_eq_zero_of_isSchemeBracket hk hx

/-- For `k ≥ 1` the class of a manifold does not lie in the subgroup of index `k`. -/
theorem of_notMem_yFiltration {k : ℕ} (hk : 0 < k) (c : YClass M) :
    FreeAbelianGroup.of c ∉ yFiltration M k := fun h => by
  have h1 := yFiltration_le_ker_augmentation hk h
  rw [AddMonoidHom.mem_ker, augmentation_of] at h1
  exact one_ne_zero h1

/-- The class of every manifold `Y_1`-equivalent to `M` is the alternating sum of the empty
family of claspers. -/
theorem isSchemeBracket_zero_of (h : YEquivalent 1 M N) :
    IsSchemeBracket M 0 (FreeAbelianGroup.of (YClass.mk M N h)) := by
  refine ⟨N, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun _ => N, fun _ => h, h,
    fun i => i.elim0, fun i => i.elim0, by simp, fun s => ?_, ?_⟩
  · have : IsEmpty (Σ i : s, Fin ((fun i : Fin 0 => i.elim0 :
        Fin 0 → GraphClasper N.orientation (∅ : Set N.carrier)) i).numEdges × Bool) :=
      ⟨fun p => p.1.1.elim0⟩
    exact isTubeSurgery_of_isEmpty_self _ _
  · rw [Fintype.sum_eq_single (∅ : Finset (Fin 0))]
    · simp
    · intro s hs
      exact absurd (Subsingleton.elim s ∅) hs

/-- The subgroup of index `0` of the clasper filtration is the whole group. -/
theorem yFiltration_zero (M : BordismB.ClosedOrientedManifold 3) : yFiltration M 0 = ⊤ := by
  have key : ∀ x : FreeAbelianGroup (YClass M), x ∈ yFiltration M 0 := by
    intro x
    induction x using FreeAbelianGroup.induction_on with
    | zero => exact zero_mem _
    | of c =>
      obtain ⟨N, h, rfl⟩ := c.exists_eq_mk
      exact AddSubgroup.subset_closure (isSchemeBracket_zero_of h)
    | neg c hc => exact neg_mem hc
    | add x y hx hy => exact add_mem hx hy
  exact eq_top_iff.2 fun x _ => key x

/-- The class of a manifold does not depend on the proof that it is `Y_1`-equivalent to `M`,
and equal manifolds have equal classes. -/
theorem YClass.mk_congr {h : YEquivalent 1 M N} {h' : YEquivalent 1 M N'} (hNN' : N = N') :
    YClass.mk M N h = YClass.mk M N' h' := by
  subst hNN'
  rfl

/-- The difference of the classes of a manifold and of the result of a `Y_k`-surgery on it is
the alternating sum of a family with one member. -/
theorem isSchemeBracket_sub_of_isYSurgery {k : ℕ} (hN : YEquivalent 1 M N)
    (hN' : YEquivalent 1 M N') (h : IsYSurgery k N N') :
    IsSchemeBracket M k
      (FreeAbelianGroup.of (YClass.mk M N hN) - FreeAbelianGroup.of (YClass.mk M N' hN')) := by
  obtain ⟨S, U, κ, W, h0, h1, hS, hU, hk, hW'⟩ := h.exists_family_one
  have hs : ∀ s : Finset (Fin 1), s = ∅ ∨ s = {0} := by decide
  have hW : ∀ s, YEquivalent 1 M (W s) := by
    intro s
    rcases hs s with rfl | rfl
    · exact h0.symm ▸ hN
    · exact h1.symm ▸ hN'
  refine ⟨N, 1, S, U, κ, W, hW, hN, hS, hU, hk, hW', ?_⟩
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  rw [huniv, Finset.sum_pair (by decide), YClass.mk_congr (h' := hN) h0,
    YClass.mk_congr (h' := hN') h1]
  simp [sub_eq_add_neg]

/-- The alternating sum of a family with two members: for two connected allowable graph
claspers `S 0`, `S 1` in `N` with disjoint neighbourhoods, it is the class of `N`, minus the
classes of the results `N₁`, `N₂` of the surgeries on each of them, plus the class of the result
`N₁₂` of the surgery on both; and the degree is the sum of the numbers of nodes. -/
theorem isSchemeBracket_pair {N₁ N₂ N₁₂ : BordismB.ClosedOrientedManifold 3}
    (hN : YEquivalent 1 M N) (hN₁ : YEquivalent 1 M N₁)
    (hN₂ : YEquivalent 1 M N₂) (hN₁₂ : YEquivalent 1 M N₁₂)
    (S : Fin 2 → GraphClasper N.orientation (∅ : Set N.carrier)) (U : Fin 2 → Set N.carrier)
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → N.carrier)
    (hS : ∀ i, IsConnected (S i).carrier ∧ (S i).IsAllowable ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hU : Disjoint (U 0) (U 1))
    (h₁ : IsTubeSurgery N.orientation (κ 0) N₁.orientation)
    (h₂ : IsTubeSurgery N.orientation (κ 1) N₂.orientation)
    (h₁₂ : IsTubeSurgery N.orientation
      (fun p : (Σ i : Fin 2, Fin (S i).numEdges × Bool) => κ p.1 p.2) N₁₂.orientation) :
    IsSchemeBracket M ((S 0).numNodes + (S 1).numNodes)
      (FreeAbelianGroup.of (YClass.mk M N hN) - FreeAbelianGroup.of (YClass.mk M N₁ hN₁) -
        FreeAbelianGroup.of (YClass.mk M N₂ hN₂) + FreeAbelianGroup.of (YClass.mk M N₁₂ hN₁₂)) := by
  classical
  have hs : ∀ s : Finset (Fin 2), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by decide
  obtain ⟨W, hW0, hW1, hW2, hW12⟩ : ∃ W : Finset (Fin 2) → BordismB.ClosedOrientedManifold 3,
      W ∅ = N ∧ W {0} = N₁ ∧ W {1} = N₂ ∧ W Finset.univ = N₁₂ :=
    ⟨fun s => if s = ∅ then N else if s = {0} then N₁ else if s = {1} then N₂ else N₁₂,
      if_pos rfl, by dsimp only; rw [if_neg (by decide), if_pos rfl],
      by dsimp only; rw [if_neg (by decide), if_neg (by decide), if_pos rfl],
      by dsimp only; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]⟩
  have hW : ∀ s, YEquivalent 1 M (W s) := by
    intro s
    rcases hs s with rfl | rfl | rfl | rfl
    · exact hW0.symm ▸ hN
    · exact hW1.symm ▸ hN₁
    · exact hW2.symm ▸ hN₂
    · exact hW12.symm ▸ hN₁₂
  refine ⟨N, 2, S, U, κ, W, hW, hN, hS, ?_, Fin.sum_univ_two _, fun s => ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hU
    · exact hU.symm
    · exact absurd rfl hij
  · rcases hs s with rfl | rfl | rfl | rfl
    · have : IsEmpty (Σ i : (∅ : Finset (Fin 2)), Fin (S i).numEdges × Bool) :=
        ⟨fun p => absurd p.1.2 (Finset.notMem_empty _)⟩
      exact hW0.symm ▸ isTubeSurgery_of_isEmpty_self _ _
    · let f : Fin (S 0).numEdges × Bool ≃
          (Σ i : ({0} : Finset (Fin 2)), Fin (S i).numEdges × Bool) :=
        { toFun := fun x => ⟨⟨0, Finset.mem_singleton_self 0⟩, x⟩
          invFun := fun p => (Finset.mem_singleton.1 p.1.2) ▸ p.2
          left_inv := fun x => rfl
          right_inv := fun p => by
            obtain ⟨⟨i, hi⟩, x⟩ := p
            obtain rfl := Finset.mem_singleton.1 hi
            rfl }
      have h : IsTubeSurgery N.orientation
          (fun p : (Σ i : ({0} : Finset (Fin 2)), Fin (S i).numEdges × Bool) => κ p.1 p.2)
          N₁.orientation := (isTubeSurgery_reindex_iff f).1 h₁
      exact hW1.symm ▸ h
    · let f : Fin (S 1).numEdges × Bool ≃
          (Σ i : ({1} : Finset (Fin 2)), Fin (S i).numEdges × Bool) :=
        { toFun := fun x => ⟨⟨1, Finset.mem_singleton_self 1⟩, x⟩
          invFun := fun p => (Finset.mem_singleton.1 p.1.2) ▸ p.2
          left_inv := fun x => rfl
          right_inv := fun p => by
            obtain ⟨⟨i, hi⟩, x⟩ := p
            obtain rfl := Finset.mem_singleton.1 hi
            rfl }
      have h : IsTubeSurgery N.orientation
          (fun p : (Σ i : ({1} : Finset (Fin 2)), Fin (S i).numEdges × Bool) => κ p.1 p.2)
          N₂.orientation := (isTubeSurgery_reindex_iff f).1 h₂
      exact hW2.symm ▸ h
    · let f : (Σ i : Fin 2, Fin (S i).numEdges × Bool) ≃
          (Σ i : (Finset.univ : Finset (Fin 2)), Fin (S i).numEdges × Bool) :=
        { toFun := fun p => ⟨⟨p.1, Finset.mem_univ _⟩, p.2⟩
          invFun := fun p => ⟨p.1.1, p.2⟩
          left_inv := fun p => rfl
          right_inv := fun p => rfl }
      have h : IsTubeSurgery N.orientation
          (fun p : (Σ i : (Finset.univ : Finset (Fin 2)), Fin (S i).numEdges × Bool) =>
            κ p.1 p.2) N₁₂.orientation := (isTubeSurgery_reindex_iff f).1 h₁₂
      exact hW12.symm ▸ h
  · have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by
      decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), YClass.mk_congr (h' := hN) hW0,
      YClass.mk_congr (h' := hN₁) hW1, YClass.mk_congr (h' := hN₂) hW2,
      YClass.mk_congr (h' := hN₁₂) hW12]
    simp [sub_eq_add_neg, add_assoc]

/-- The difference of the classes of a manifold and of the result of a `Y_k`-surgery on it lies
in the subgroup of index `k` of the clasper filtration. -/
theorem sub_mem_yFiltration_of_isYSurgery {k : ℕ} (hN : YEquivalent 1 M N)
    (hN' : YEquivalent 1 M N') (h : IsYSurgery k N N') :
    FreeAbelianGroup.of (YClass.mk M N hN) - FreeAbelianGroup.of (YClass.mk M N' hN') ∈
      yFiltration M k :=
  AddSubgroup.subset_closure (isSchemeBracket_sub_of_isYSurgery hN hN' h)

/-- The difference of the classes of two manifolds `Y_1`-equivalent to `M` which are joined by a
chain of manifolds `Y_1`-equivalent to `M`, each related to the next by a `Y_k`-surgery in one of
the two directions or by an orientation-preserving diffeomorphism, lies in the subgroup of index
`k` of the clasper filtration. -/
theorem sub_mem_yFiltration_of_eqvGen {k : ℕ}
    {a b : {N : BordismB.ClosedOrientedManifold 3 // YEquivalent 1 M N}}
    (h : Relation.EqvGen
      (fun a b : {N : BordismB.ClosedOrientedManifold 3 // YEquivalent 1 M N} =>
        IsYSurgery k a.1 b.1 ∨ a.1.orientation.Diffeomorphic b.1.orientation) a b) :
    FreeAbelianGroup.of (YClass.mk M a.1 a.2) - FreeAbelianGroup.of (YClass.mk M b.1 b.2) ∈
      yFiltration M k := by
  induction h with
  | rel a b h =>
    rcases h with h | h
    · exact sub_mem_yFiltration_of_isYSurgery a.2 b.2 h
    · rw [(YClass.mk_eq_mk_iff (h := a.2) (h' := b.2)).2 h, sub_self]
      exact zero_mem _
  | refl a =>
    rw [sub_self]
    exact zero_mem _
  | symm a b _ ih =>
    rw [← neg_sub]
    exact neg_mem ih
  | trans a b c _ _ ih ih' =>
    rw [← sub_add_sub_cancel _ (FreeAbelianGroup.of (YClass.mk M b.1 b.2))]
    exact add_mem ih ih'

/-- The difference of the classes of two manifolds `Y_1`-equivalent to `M` lies in the subgroup
of index `1` of the clasper filtration: a chain of `Y_1`-surgeries and orientation-preserving
diffeomorphisms between them stays among the manifolds `Y_1`-equivalent to `M`. -/
theorem sub_mem_yFiltration_one (hN : YEquivalent 1 M N) (hN' : YEquivalent 1 M N') :
    FreeAbelianGroup.of (YClass.mk M N hN) - FreeAbelianGroup.of (YClass.mk M N' hN') ∈
      yFiltration M 1 := by
  have key : ∀ P Q : BordismB.ClosedOrientedManifold 3, YEquivalent 1 P Q →
      ∀ (hP : YEquivalent 1 M P) (hQ : YEquivalent 1 M Q),
        Relation.EqvGen
          (fun a b : {N : BordismB.ClosedOrientedManifold 3 // YEquivalent 1 M N} =>
            IsYSurgery 1 a.1 b.1 ∨ a.1.orientation.Diffeomorphic b.1.orientation)
          ⟨P, hP⟩ ⟨Q, hQ⟩ := by
    intro P Q hPQ
    induction hPQ with
    | rel P Q h => exact fun hP hQ => Relation.EqvGen.rel _ _ h
    | refl P => exact fun _ _ => Relation.EqvGen.refl _
    | symm P Q _ ih => exact fun hP hQ => (ih hQ hP).symm
    | trans P Q R hPQ _ ih ih' =>
      exact fun hP hR => (ih hP (hP.trans hPQ)).trans _ _ _ (ih' (hP.trans hPQ) hR)
  exact sub_mem_yFiltration_of_eqvGen (key N N' (hN.symm.trans hN') hN hN')

/-- The subgroup of index `1` of the clasper filtration is the kernel of the augmentation: it
consists of the elements with coefficient sum zero. -/
theorem yFiltration_one (M : BordismB.ClosedOrientedManifold 3) :
    yFiltration M 1 = (augmentation M).ker := by
  refine le_antisymm (yFiltration_le_ker_augmentation Nat.one_pos) fun x hx => ?_
  have key : ∀ y : FreeAbelianGroup (YClass M), y - augmentation M y •
      FreeAbelianGroup.of (YClass.mk M M (YEquivalent.refl 1 M)) ∈ yFiltration M 1 := by
    intro y
    induction y using FreeAbelianGroup.induction_on with
    | zero => simp
    | of c =>
      obtain ⟨N, h, rfl⟩ := c.exists_eq_mk
      rw [augmentation_of, one_smul]
      exact sub_mem_yFiltration_one h (YEquivalent.refl 1 M)
    | neg c ih =>
      rw [map_neg, neg_smul, ← neg_sub']
      exact neg_mem ih
    | add y z ihy ihz =>
      rw [map_add, add_smul, add_sub_add_comm]
      exact add_mem ihy ihz
  have h1 := key x
  rwa [AddMonoidHom.mem_ker.1 hx, zero_smul, sub_zero] at h1

/-- For `k ≥ 1` the subgroup of index `k` of the clasper filtration lies in the subgroup of
index `1`. -/
theorem yFiltration_le_one {k : ℕ} (hk : 0 < k) : yFiltration M k ≤ yFiltration M 1 := by
  rw [yFiltration_one]
  exact yFiltration_le_ker_augmentation hk

/-- If `M` is connected, every class is the class of a connected manifold. -/
theorem YClass.exists_eq_mk_connectedSpace [ConnectedSpace M.carrier] (c : YClass M) :
    ∃ N h, c = YClass.mk M N h ∧ ConnectedSpace N.carrier := by
  obtain ⟨N, h, rfl⟩ := c.exists_eq_mk
  exact ⟨N, h, rfl, h.connectedSpace_iff.1 inferInstance⟩

/-- The class among the manifolds `Y_1`-equivalent to `M` of a class among the manifolds
`Y_1`-equivalent to `N`, for a manifold `N` that is `Y_1`-equivalent to `M`: the two
collections of manifolds are the same. -/
def YClass.transport (h : YEquivalent 1 M N) : YClass N → YClass M :=
  Quot.map (fun W => ⟨W.1, h.trans W.2⟩) fun _ _ hd => hd

/-- The transported class of a manifold is its class. -/
theorem YClass.transport_mk (h : YEquivalent 1 M N) (hN' : YEquivalent 1 N N') :
    YClass.transport h (YClass.mk N N' hN') = YClass.mk M N' (h.trans hN') :=
  rfl

/-- An alternating sum of a family of claspers, read among the manifolds `Y_1`-equivalent to
`N`, is one among the manifolds `Y_1`-equivalent to `M`, if `N` is `Y_1`-equivalent to `M`. -/
theorem IsSchemeBracket.map_transport (h : YEquivalent 1 M N) {k : ℕ}
    {x : FreeAbelianGroup (YClass N)} (hx : IsSchemeBracket N k x) :
    IsSchemeBracket M k (FreeAbelianGroup.map (YClass.transport h) x) := by
  obtain ⟨N₀, m, S, U, κ, W, hW, hN₀, hS, hU, hk, hsurg, rfl⟩ := hx
  refine ⟨N₀, m, S, U, κ, W, fun s => h.trans (hW s), h.trans hN₀, hS, hU, hk, hsurg, ?_⟩
  simp only [map_sum, map_zsmul, FreeAbelianGroup.map_of_apply, YClass.transport_mk]

/-- The subgroup of index `k` of the clasper filtration of `N` is carried into that of `M`, if
`N` is `Y_1`-equivalent to `M`. -/
theorem map_transport_mem_yFiltration (h : YEquivalent 1 M N) {k : ℕ}
    {x : FreeAbelianGroup (YClass N)} (hx : x ∈ yFiltration N k) :
    FreeAbelianGroup.map (YClass.transport h) x ∈ yFiltration M k := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact AddSubgroup.subset_closure (IsSchemeBracket.map_transport h hx)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

/-- The clasper filtration depends only on the `Y_1`-equivalence class of the manifold: for `N`
that is `Y_1`-equivalent to `M`, an integer combination of classes of manifolds lies in the
subgroup of index `k` for `N` exactly when it lies in the subgroup of index `k` for `M`. -/
theorem sum_mem_yFiltration_iff_of_yEquivalent (h : YEquivalent 1 M N) {k : ℕ} {ι : Type*}
    (s : Finset ι) (a : ι → ℤ) (W : ι → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ j, YEquivalent 1 N (W j)) :
    ∑ j ∈ s, a j • FreeAbelianGroup.of (YClass.mk N (W j) (hW j)) ∈ yFiltration N k ↔
      ∑ j ∈ s, a j • FreeAbelianGroup.of (YClass.mk M (W j) (h.trans (hW j))) ∈
        yFiltration M k := by
  constructor
  · intro hx
    have := map_transport_mem_yFiltration h hx
    simpa only [map_sum, map_zsmul, FreeAbelianGroup.map_of_apply, YClass.transport_mk] using this
  · intro hx
    have := map_transport_mem_yFiltration h.symm hx
    simpa only [map_sum, map_zsmul, FreeAbelianGroup.map_of_apply, YClass.transport_mk] using this

section Invariant

variable {A : Type*} [AddCommGroup A]

/-- The zero homomorphism is a finite type invariant of every degree. -/
theorem isYInvariantOfDegree_zero (M : BordismB.ClosedOrientedManifold 3) (d : ℕ) :
    IsYInvariantOfDegree M d (0 : FreeAbelianGroup (YClass M) →+ A) := fun _ _ => rfl

/-- The augmentation is a finite type invariant of every degree. -/
theorem isYInvariantOfDegree_augmentation (M : BordismB.ClosedOrientedManifold 3) (d : ℕ) :
    IsYInvariantOfDegree M d (augmentation M) := fun _ hx =>
  yFiltration_le_ker_augmentation (Nat.succ_pos d) hx

/-- A finite type invariant of degree `d` takes the same value on a manifold and on the result
of a `Y_(d+1)`-surgery on it. -/
theorem IsYInvariantOfDegree.eq_of_isYSurgery {d : ℕ} {v : FreeAbelianGroup (YClass M) →+ A}
    (hv : IsYInvariantOfDegree M d v) (hN : YEquivalent 1 M N) (hN' : YEquivalent 1 M N')
    (h : IsYSurgery (d + 1) N N') :
    v (FreeAbelianGroup.of (YClass.mk M N hN)) = v (FreeAbelianGroup.of (YClass.mk M N' hN')) := by
  have h1 := hv _ (sub_mem_yFiltration_of_isYSurgery hN hN' h)
  rwa [map_sub, sub_eq_zero] at h1

/-- A finite type invariant of degree `d` takes the same value on two manifolds
`Y_1`-equivalent to `M` which are joined by a chain of manifolds `Y_1`-equivalent to `M`, each
related to the next by a `Y_(d+1)`-surgery in one of the two directions or by an
orientation-preserving diffeomorphism. -/
theorem IsYInvariantOfDegree.eq_of_eqvGen {d : ℕ} {v : FreeAbelianGroup (YClass M) →+ A}
    (hv : IsYInvariantOfDegree M d v)
    {a b : {N : BordismB.ClosedOrientedManifold 3 // YEquivalent 1 M N}}
    (h : Relation.EqvGen
      (fun a b : {N : BordismB.ClosedOrientedManifold 3 // YEquivalent 1 M N} =>
        IsYSurgery (d + 1) a.1 b.1 ∨ a.1.orientation.Diffeomorphic b.1.orientation) a b) :
    v (FreeAbelianGroup.of (YClass.mk M a.1 a.2)) =
      v (FreeAbelianGroup.of (YClass.mk M b.1 b.2)) := by
  have h1 := hv _ (sub_mem_yFiltration_of_eqvGen h)
  rwa [map_sub, sub_eq_zero] at h1

/-- A finite type invariant of degree `0` takes the same value on all manifolds
`Y_1`-equivalent to `M`. -/
theorem IsYInvariantOfDegree.eq_of_degree_zero {v : FreeAbelianGroup (YClass M) →+ A}
    (hv : IsYInvariantOfDegree M 0 v) (hN : YEquivalent 1 M N) (hN' : YEquivalent 1 M N') :
    v (FreeAbelianGroup.of (YClass.mk M N hN)) = v (FreeAbelianGroup.of (YClass.mk M N' hN')) := by
  have h1 := hv _ (sub_mem_yFiltration_one hN hN')
  rwa [map_sub, sub_eq_zero] at h1

/-- The finite type invariants of degree `0` are the homomorphisms which take the same value on
all classes. -/
theorem isYInvariantOfDegree_zero_iff {v : FreeAbelianGroup (YClass M) →+ A} :
    IsYInvariantOfDegree M 0 v ↔
      ∀ c c' : YClass M, v (FreeAbelianGroup.of c) = v (FreeAbelianGroup.of c') := by
  constructor
  · intro hv c c'
    obtain ⟨N, h, rfl⟩ := c.exists_eq_mk
    obtain ⟨N', h', rfl⟩ := c'.exists_eq_mk
    exact hv.eq_of_degree_zero h h'
  · intro hv x hx
    have key : ∀ y : FreeAbelianGroup (YClass M), v y = augmentation M y •
        v (FreeAbelianGroup.of (YClass.mk M M (YEquivalent.refl 1 M))) := by
      intro y
      induction y using FreeAbelianGroup.induction_on with
      | zero => simp
      | of c => rw [augmentation_of, one_smul, hv c]
      | neg c ih => rw [map_neg, map_neg, neg_smul, ih]
      | add y z ihy ihz => rw [map_add, map_add, add_smul, ihy, ihz]
    rw [key x, AddMonoidHom.mem_ker.1 (yFiltration_le_ker_augmentation (Nat.succ_pos 0) hx),
      zero_smul]

end Invariant

end Clasper
