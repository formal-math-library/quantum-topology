/-
Rational coefficients on the key chain are expanded into chains.
-/
import Canon.Lemmas.Checks.Plumbing.AttachedChain
import Canon.Lemmas.ChernSimons.SeifertStar.KeyChain
import Canon.Lemmas.FurtherTheory.KeyChainDunk
import Canon.Lemmas.Manifold3.SlamDunk.Step

/-!
# Expanding the keys into chains

A surgery on the key chain with rational coefficients on the keys is the surgery with integral
coefficients on the chained link of a star of chains, one chain for each key, whose entries expand
the coefficient of the key as a continued fraction. A key with the coefficient `∞` has no chain.

## Main definitions

* `ChernSimons.SeifertStar.placeGraph`: the places on a star of chains.
* `ChernSimons.SeifertStar.IsPartialStar`: a surgery in which a part of each chain is expanded.

## Main results

* `ChernSimons.SeifertStar.exists_keys`: the keys with the coefficient `∞` are left out.
* `ChernSimons.SeifertStar.isPartialStar_of_keyChain`: the start.
* `ChernSimons.SeifertStar.IsPartialStar.expand`: the expansion.
-/

open Metric Knot Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SeifertStar

variable {n : ℕ}

/-- The second place lies next to the first on a star of chains, further from the centre. The
places are the centre `none` and the places `(i, 0), (i, 1), …` of the chain `i`. -/
def IsNext : Option (Fin n × ℕ) → Option (Fin n × ℕ) → Prop
  | none, some y => y.2 = 0
  | some x, some y => y.1 = x.1 ∧ y.2 = x.2 + 1
  | _, none => False

/-- The places on a star of chains, with an edge between neighbours. -/
def placeGraph (n : ℕ) : SimpleGraph (Option (Fin n × ℕ)) := .fromRel IsNext

/-- A graph of places with one more at the end of a chain is a tree. -/
theorem isTree_comap_snoc {N : ℕ} {f : Fin N ↪ Option (Fin n × ℕ)}
    (hf : ((placeGraph n).comap f).IsTree) {i : Fin n} {k : ℕ} {v : Fin N} (hv : f v = some (i, k))
    (hk : some (i, k + 1) ∉ Set.range f) (hk' : some (i, k + 2) ∉ Set.range f) :
    ((placeGraph n).comap (Fin.Embedding.snoc f hk)).IsTree := by
  let Γ : Plumbing.Graph N := ⟨(placeGraph n).comap f, 0⟩
  have hadj : ∀ x, (placeGraph n).Adj (f x) (some (i, k + 1)) ↔ x = v := fun x => by
    rw [placeGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun ⟨_, h⟩ => f.injective (hv ▸ ?_), fun h => ?_⟩
    · rcases hx : f x with - | ⟨j, l⟩ <;> rw [hx] at h
      · simp [IsNext] at h
      · rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [show i = j from h, Nat.succ_injective h']
        · exact absurd ⟨x, by rw [hx, show j = i from h, show l = k + 2 from h']⟩ hk'
    · rw [h, hv]
      exact ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
  have hlast : ∀ x, x = v ↔ (Γ.attachChain v ![0]).graph.Adj x.castSucc (Fin.last N) := fun x =>
    (and_iff_left rfl).symm.trans (Γ.adj_attachChain_castAdd_natAdd v ![0] x 0).symm
  convert Checks.AttachedChain.isTree_attachChain Γ v ![0] hf using 1
  ext x y
  refine Fin.lastCases ?_ (fun x => ?_) x <;> refine Fin.lastCases ?_ (fun y => ?_) y
  · exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
  · rw [SimpleGraph.adj_comm, SimpleGraph.comap_adj, Fin.Embedding.snoc_castSucc,
      Fin.Embedding.snoc_last, hadj, hlast, SimpleGraph.adj_comm]
  · rw [SimpleGraph.comap_adj, Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last, hadj, hlast]
  · rw [SimpleGraph.comap_adj, Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_castSucc]
    exact (Γ.adj_attachChain_castAdd_castAdd v ![0] x y).symm

/-- The coefficient at a place when the first `m i` places of the chain `i` carry circles: an entry
of the chain, or at the last of these places the continued fraction that begins there. -/
def coefficient (b : ℤ) (a : Fin n → List ℤ) (m : Fin n → ℕ) : Option (Fin n × ℕ) → ℤ × ℤ
  | none => (b, 1)
  | some (i, k) => if k + 1 < m i then ((a i).getD k 0, 1) else Plumbing.chainPair ((a i).drop k)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The manifold is the surgery on the chained link of the first `m i` places of each chain `i` and
of the centre, with these coefficients. -/
def IsPartialStar (b : ℤ) (a : Fin n → List ℤ) (m : Fin n → ℕ)
    (o : Manifold.Orientation (𝓡 3) M) : Prop :=
  ∃ (N : ℕ) (f : Fin N ↪ Option (Fin n × ℕ))
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) N) (T : Tube L),
    none ∈ Set.range f ∧ (∀ i k, some (i, k) ∈ Set.range f ↔ k < m i) ∧
      Plumbing.IsChainedLink ((placeGraph n).comap f) L ∧ T.IsZeroFramed ∧
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
          (fun v => (coefficient b a m (f v)).1) (fun v => (coefficient b a m (f v)).2) o

variable {b : ℤ} {a : Fin n → List ℤ} {m : Fin n → ℕ} {o : Manifold.Orientation (𝓡 3) M}

/-- **One slam dunk.**  The coefficient at the end of a chain becomes an entry of the chain, and the
rest of the continued fraction goes to one more place. -/
theorem IsPartialStar.step (h : IsPartialStar b a m o) {i : Fin n} (h0 : m i ≠ 0)
    (hi : m i < (a i).length) : IsPartialStar b a (Function.update m i (m i + 1)) o := by
  obtain ⟨N, f, L, T, hnone, hf, hL, hT, hM⟩ := h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨v, hv⟩ := (hf i k).2 (by omega)
  have hnew : ∀ l, k < l → some (i, l) ∉ Set.range f := fun l hl h => by
    have := (hf i l).1 h
    omega
  have hdrop : (a i).drop k = (a i).getD k 0 :: (a i).drop (k + 1) := by
    rw [List.getD_eq_getElem _ 0 (by omega), List.drop_eq_getElem_cons]
  have h3 : ∀ _ : Fin N, (0 : ℝ) ≤ 3 := fun _ => by norm_num
  obtain ⟨T', hT', hM'⟩ := hM.exists_of_isZeroFramed_slamDunk hT v (a := (a i).getD k 0)
    (c := (Plumbing.chainPair ((a i).drop (k + 1))).1)
    (d := (Plumbing.chainPair ((a i).drop (k + 1))).2)
    (by simp [hv, coefficient, hk, hdrop, Plumbing.chainPair])
    (by simp [hv, coefficient, hk, hdrop, Plumbing.chainPair])
    (L' := (T.squash (fun _ => 3) h3).withMeridianLink v)
    (fun a t => Tube.withMeridianLink_castSucc _ v a t) fun t => by
      rw [Tube.withMeridianLink_last, Tube.squash_apply, Tube.radialShrink_three_exp]
  refine ⟨N + 1, Fin.Embedding.snoc f (hnew (k + 1) (by omega)), _, T', ?_, fun j l => ?_,
    FurtherTheorems.PlumbedSurgery.isChainedLink_withMeridianLink hL _ v
      (isTree_comap_snoc hL.1 hv _ (hnew _ (by omega))) (fun x y h => ?_) ?_, hT', ?_⟩
  · rw [Fin.Embedding.coe_snoc, Fin.range_snoc]
    exact Or.inr hnone
  · rw [Fin.Embedding.coe_snoc, Fin.range_snoc, Set.mem_insert_iff, hf, Option.some_inj,
      Prod.mk_inj]
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      omega
    · rw [Function.update_of_ne hj, or_iff_right fun h => hj h.1]
  · rwa [SimpleGraph.comap_adj, Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_castSucc]
  · rw [SimpleGraph.comap_adj, Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last, hv,
      placeGraph, SimpleGraph.fromRel_adj]
    exact ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
  · have hold : ∀ x, coefficient b a (Function.update m i (m i + 1)) (f x) =
        if x = v then ((a i).getD k 0, 1) else coefficient b a m (f x) := fun x => by
      split_ifs with hx
      · simp [hx, hv, coefficient, hk]
      · rcases hfx : f x with - | ⟨j, l⟩
        · rfl
        · rcases eq_or_ne j i with rfl | hj
          · have h1 := (hf j l).1 ⟨x, hfx⟩
            have h2 : l ≠ k := fun e => hx (f.injective (by rw [hfx, hv, e]))
            simp [coefficient, show l + 1 < m j by omega, show l < m j by omega]
          · simp [coefficient, Function.update_of_ne hj]
    convert hM' using 1 <;> funext x <;> refine Fin.lastCases ?_ (fun x => ?_) x
    · simp [Fin.Embedding.snoc_last, coefficient, hk]
    · rw [Fin.Embedding.snoc_castSucc, Fin.snoc_castSucc, hold, Function.update_apply]
      split_ifs <;> rfl
    · simp [Fin.Embedding.snoc_last, coefficient, hk]
    · rw [Fin.Embedding.snoc_castSucc, Fin.snoc_castSucc, hold, Function.update_apply]
      split_ifs <;> rfl

/-- **The expansion.**  All places can be reached, if each chain that is not empty has one. -/
theorem IsPartialStar.expand (h : IsPartialStar b a m o) (hm : ∀ i, m i ≤ (a i).length)
    (h0 : ∀ i, m i = 0 → a i = []) : IsPartialStar b a (fun i => (a i).length) o := by
  induction hs : ∑ i, ((a i).length - m i) generalizing m with
  | zero =>
    have e : m = fun i => (a i).length := funext fun i =>
      (hm i).antisymm (Nat.sub_eq_zero_iff_le.1 (Finset.sum_eq_zero_iff.1 hs i (Finset.mem_univ i)))
    rwa [← e]
  | succ s ih =>
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne s.succ_ne_zero)
    have hi0 : m i ≠ 0 := fun e => hi (by simp [h0 i e])
    refine ih (h.step hi0 (by omega)) (fun j => ?_) (fun j hj => ?_) ?_
    · rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hj]
        exact hm j
    · rcases eq_or_ne j i with rfl | hji
      · rw [Function.update_self] at hj
        omega
      · exact h0 j (by rwa [Function.update_of_ne hji] at hj)
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs ⊢
      rw [Function.update_self, Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      omega

/-- A surgery on a key chain, one key for each chain that is not empty, is a partial star. -/
theorem isPartialStar_of_keyChain {k : ℕ} (f : Fin k ↪ Fin n)
    (hf : ∀ i, i ∈ Set.range f ↔ a i ≠ []) {p q : Fin n → ℤ}
    (hpq : ∀ i, (Plumbing.chainPair (a i)).1 = p i ∧ (Plumbing.chainPair (a i)).2 = q i ∨
      (Plumbing.chainPair (a i)).1 = -p i ∧ (Plumbing.chainPair (a i)).2 = -q i)
    {T : Tube (keyChain k).toSphere} (hT : T.IsZeroFramed)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      (Fin.cons b (p ∘ f) : Fin (k + 1) → ℤ) (Fin.cons 1 (q ∘ f) : Fin (k + 1) → ℤ) o) :
    IsPartialStar b a (fun i => min 1 (a i).length) o := by
  let g : Fin (k + 1) → Option (Fin n × ℕ) := Fin.cons none fun j => some (f j, 0)
  have hg : Function.Injective g := fun x y => by
    refine Fin.cases ?_ (fun x => ?_) x <;> refine Fin.cases ?_ (fun y => ?_) y <;>
      simp [g]
  refine ⟨k + 1, ⟨g, hg⟩, _, T, ⟨0, rfl⟩, fun i l => ?_, isChainedLink_keyChain fun x y => ?_, hT,
    hM.neg_coefficients fun x => ?_⟩
  · rw [lt_min_iff, Nat.lt_one_iff]
    constructor
    · rintro ⟨x, hx⟩
      induction x using Fin.cases with
      | zero => exact absurd hx (by simp [g])
      | succ x =>
        obtain ⟨rfl, rfl⟩ : f x = i ∧ 0 = l := by simpa [g] using hx
        exact ⟨rfl, List.length_pos_iff.2 ((hf _).1 ⟨x, rfl⟩)⟩
    · rintro ⟨rfl, h⟩
      obtain ⟨x, rfl⟩ := (hf i).2 (List.length_pos_iff.1 h)
      exact ⟨x.succ, rfl⟩
  · rw [SimpleGraph.comap_adj, placeGraph, SimpleGraph.fromRel_adj]
    refine Fin.cases ?_ (fun x => ?_) x <;> refine Fin.cases ?_ (fun y => ?_) y <;>
      simp [g, IsNext, (Fin.succ_ne_zero _).symm]
  · refine Fin.cases (Or.inl ⟨rfl, rfl⟩) (fun x => ?_) x
    simpa [g, coefficient] using hpq (f x)

open FurtherTheory.KeyChain in
/-- The keys with the coefficient `∞` may be left out of a surgery on the key chain. -/
theorem exists_keys {n : ℕ} {p q : Fin n → ℤ} (hpq : ∀ i, IsCoprime (p i) (q i))
    {M : BordismB.ClosedOrientedManifold 3}
    (h : IsSurgeryOn (keyChain n) (Fin.cons b p : Fin (n + 1) → ℤ)
      (Fin.cons 1 q : Fin (n + 1) → ℤ) M) :
    ∃ (k : ℕ) (f : Fin k ↪ Fin n), (∀ i, i ∈ Set.range f ↔ q i ≠ 0) ∧
      IsSurgeryOn (keyChain k) (Fin.cons b (p ∘ f) : Fin (k + 1) → ℤ)
        (Fin.cons 1 (q ∘ f) : Fin (k + 1) → ℤ) M := by
  induction n with
  | zero => exact ⟨0, .refl _, fun i => i.elim0, h⟩
  | succ n ih =>
    by_cases hq : ∀ i, q i ≠ 0
    · exact ⟨n + 1, .refl _, fun i => iff_of_true ⟨i, rfl⟩ (hq i), h⟩
    push Not at hq
    obtain ⟨i, hi⟩ := hq
    obtain ⟨T, hT, hM⟩ := (isSurgeryOn_keyChain_succAbove_iff hpq i).1 h
    have hu : p i = 1 ∨ p i = -1 := Int.isUnit_iff.1 (isCoprime_zero_right.1 (hi ▸ hpq i))
    obtain ⟨k, f, hf, hk⟩ := ih (fun j => hpq (i.succAbove j)) ⟨T, hT, hM.neg_coefficients
      (Fin.cases (by rcases hu with hu | hu <;> simp [hi, hu]) fun j => Or.inl ⟨rfl, rfl⟩)⟩
    refine ⟨k, f.trans i.succAboveEmb, fun j => ?_, hk⟩
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
    · exact iff_of_false (fun ⟨x, hx⟩ => Fin.succAbove_ne _ _ hx) (not_not.2 hi)
    · rw [← hf l]
      exact exists_congr fun x => i.succAbove_right_injective.eq_iff

end ChernSimons.SeifertStar

end
