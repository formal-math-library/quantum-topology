import Canon.Combinatorics.Associahedron
import Canon.Lemmas.ComplementaryLemmas.LoopAInfinity.Multiplication
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.HSpaces

/-!
# Products of loops over the associahedra

The loops at a point of a space have products along the points of the Stasheff associahedra
(`loopProduct`): a tree with lengths `ℓ` on its inner edges runs through the loops one after the
other, with widths that depend on the lengths. For two loops this is the usual product
(`loopProduct_two`). If an edge has length one, then the loops above it are multiplied first
(`loopProduct_boundary`).
-/

noncomputable section

namespace ComplementaryLemmas

open Associahedron LoopAInfinity

variable {X : Type*} [TopologicalSpace X]

/-- In a simply connected space the paths with given ends form a path connected space. -/
instance [SimplyConnectedSpace X] (x y : X) : PathConnectedSpace (Path x y) where
  nonempty := ⟨PathConnectedSpace.somePath x y⟩
  joined p q := by
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p q
    exact ⟨⟨⟨H.eval, Path.continuous_uncurry_iff.1 H.continuous⟩, H.eval_zero, H.eval_one⟩⟩

variable {x : X} {n : ℕ}

/-- The lengths of the edges of a tree, zero where there is no edge. -/
def treeLengths (ℓ : Diagonal n → unitInterval) : Lengths :=
  ⟨fun i j => if h : j ≤ n ∧ i + 2 ≤ j ∧ ¬(i = 0 ∧ j = n) then
    ℓ ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h.2⟩ else 0, fun i j => by
    dsimp only
    split_ifs
    exacts [(ℓ _).2, ⟨le_rfl, zero_le_one⟩]⟩

/-- The length of an edge. -/
theorem treeLengths_apply (ℓ : Diagonal n → unitInterval) {i j : ℕ}
    (h : j ≤ n ∧ i + 2 ≤ j ∧ ¬(i = 0 ∧ j = n)) :
    (treeLengths ℓ).1 i j = ℓ ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h.2⟩ :=
  dif_pos h

/-- The loops at the leaves of a tree, with constant loops after them. -/
def leafLoops (g : Fin n → Path x x) (p : ℕ) : Path x x :=
  if h : p < n then g ⟨p, h⟩ else .refl x

/-- The loop at a leaf. -/
theorem leafLoops_apply (g : Fin n → Path x x) {p : ℕ} (h : p < n) : leafLoops g p = g ⟨p, h⟩ :=
  dif_pos h

/-- The loops at the leaves of two trees side by side. -/
theorem leafLoops_append {m : ℕ} (u : Fin m → Path x x) (v : Fin n → Path x x) (p : ℕ) :
    leafLoops (Fin.append u v) p = if p < m then leafLoops u p else leafLoops v (p - m) := by
  split_ifs with h
  · rw [leafLoops_apply _ (by omega), leafLoops_apply _ h]
    exact Fin.append_left u v ⟨p, h⟩
  · by_cases hp : p < m + n
    · rw [leafLoops_apply _ hp, leafLoops_apply _ (by omega)]
      exact (congrArg (Fin.append u v) (Fin.ext (by simp; omega))).trans
        (Fin.append_right u v ⟨p - m, by omega⟩)
    · rw [leafLoops, dif_neg hp, leafLoops, dif_neg (by omega)]

/-- The product of the loops `g` along a tree with lengths `ℓ` on its inner edges. -/
def loopProduct (ℓ : Diagonal n → unitInterval) (g : Fin n → Path x x) : Path x x :=
  product n (treeLengths ℓ) (leafLoops g)

/-- The lengths as numbers depend continuously on the tree. -/
theorem continuous_treeLengths :
    Continuous (treeLengths : (Diagonal n → unitInterval) → Lengths) := by
  refine continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun j => ?_)
  by_cases h : j ≤ n ∧ i + 2 ≤ j ∧ ¬(i = 0 ∧ j = n)
  · exact (continuous_subtype_val.comp (continuous_apply (⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h.2⟩ :
      Diagonal n))).congr fun ℓ => (treeLengths_apply ℓ h).symm
  · have (ℓ : Diagonal n → unitInterval) : (treeLengths ℓ).1 i j = 0 := dif_neg h
    exact continuous_const.congr fun ℓ => (this ℓ).symm

/-- The sequence of loops depends continuously on the loops. -/
theorem continuous_leafLoops : Continuous (leafLoops : (Fin n → Path x x) → ℕ → Path x x) := by
  refine continuous_pi fun p => ?_
  by_cases h : p < n
  · exact (continuous_apply (⟨p, h⟩ : Fin n)).congr fun g => (leafLoops_apply g h).symm
  · have (g : Fin n → Path x x) : leafLoops g p = .refl x := dif_neg h
    exact continuous_const.congr fun g => (this g).symm

/-- The product depends continuously on the tree and on the loops. -/
theorem continuous_loopProduct :
    Continuous fun p : (Diagonal n → unitInterval) × (Fin n → Path x x) => loopProduct p.1 p.2 :=
  (continuous_product n).comp (continuous_treeLengths.prodMap continuous_leafLoops)

/-- The product of two loops. -/
theorem loopProduct_two (ℓ : Diagonal 2 → unitInterval) (g : Fin 2 → Path x x) :
    loopProduct ℓ g = (g 0).trans (g 1) :=
  product_two _ _

/-- If the edge below the leaves `a + 1, …, a + s` of a tree `ℓ` has length one, then the product is
that along the part `ℓ₁` below the edge, with the product along the part `ℓ₂` above it as one loop.
-/
theorem loopProduct_boundary {a s c : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ a + c)
    {ℓ : Diagonal (a + s + c) → unitInterval} (hℓ : ∀ d e, d.Crosses e → ℓ d = 0 ∨ ℓ e = 0)
    {ℓ₁ : Diagonal (a + 1 + c) → unitInterval} {ℓ₂ : Diagonal s → unitInterval}
    (h1 : ∀ d, d.1.1.val = a → d.1.2.val = a + s → ℓ d = 1)
    (h₁ : ∀ d e, e.1.1.val = place a s d.1.1 → e.1.2.val = place a s d.1.2 → ℓ₁ d = ℓ e)
    (h₂ : ∀ d e, e.1.1.val = a + d.1.1 → e.1.2.val = a + d.1.2 → ℓ₂ d = ℓ e)
    (u : Fin a → Path x x) (v : Fin s → Path x x) (w : Fin c → Path x x) :
    loopProduct ℓ (Fin.append (Fin.append u v) w) =
      loopProduct ℓ₁ (Fin.append (Fin.append u ![loopProduct ℓ₂ v]) w) := by
  have h := product_eq (k := treeLengths ℓ) (k₁ := treeLengths ℓ₁) (k₂ := treeLengths ℓ₂) (a := a)
    (n := a + s + c) hs (by omega) (by omega) ?_ (fun i j hij hj h0 => ?_) (fun i j h h' h'' => ?_)
    (fun i j h h' h'' => ?_) (leafLoops (Fin.append (Fin.append u v) w))
  · rw [show a + s + c + 1 - s = a + 1 + c by omega] at h
    refine h.trans (concat_congr _ fun q hq => ?_)
    simp only [leafLoops_append]
    rcases lt_trichotomy q a with h | rfl | h
    · rw [if_pos h, if_pos (by omega), if_pos h, if_pos (by omega), if_pos h]
    · rw [if_neg (lt_irrefl q), if_pos rfl, if_pos q.lt_succ_self, if_neg (lt_irrefl q),
        Nat.sub_self]
      refine concat_congr _ fun p hp => ?_
      rw [if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact congrArg _ (by omega)
  · rw [treeLengths_apply _ (by omega), h1 _ rfl rfl]
    rfl
  · by_cases h : i + 2 ≤ j ∧ ¬(i = 0 ∧ j = a + s + c)
    · rw [treeLengths_apply _ ⟨hj, h⟩] at h0
      have := mt (hℓ ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩
        ⟨(⟨a, by omega⟩, ⟨a + s, by omega⟩), by dsimp only; omega⟩)
        (not_or.2 ⟨fun h' => h0 (congrArg Subtype.val h'), fun h' => by
          rw [h1 _ rfl rfl] at h'
          exact one_ne_zero h'⟩)
      simp only [Diagonal.Crosses, Fin.lt_def] at this
      omega
    · omega
  · have h1 : place a s i + 2 ≤ place a s j := by
      unfold place
      split_ifs <;> omega
    have h2 : place a s j ≤ a + s + c := by
      unfold place
      split_ifs <;> omega
    have h3 : ¬(place a s i = 0 ∧ place a s j = a + s + c) := by
      unfold place
      split_ifs <;> omega
    rw [treeLengths_apply _ (by omega), treeLengths_apply _ ⟨h2, h1, h3⟩]
    exact congrArg Subtype.val (h₁ _ _ rfl rfl)
  · rw [treeLengths_apply _ (by omega), treeLengths_apply _ (by omega)]
    exact congrArg Subtype.val (h₂ _ _ rfl rfl)

/-- The product of loops is not associative, already for loops in the line. -/
theorem exists_trans_trans_ne :
    ∃ f : Path (0 : ℝ) 0, (f.trans f).trans f ≠ f.trans (f.trans f) := by
  let f : Path (0 : ℝ) 0 := ⟨⟨fun t => t * (1 - t), by fun_prop⟩, by simp, by simp⟩
  refine ⟨f, fun h => ?_⟩
  have := congrArg (fun γ => γ.extend (1 / 4)) h
  have hf (t : unitInterval) : f t = t * (1 - t) := rfl
  simp only [one_div] at this
  rw [Path.extend_apply _ ⟨by norm_num, by norm_num⟩,
    Path.extend_apply _ ⟨by norm_num, by norm_num⟩] at this
  simp only [Path.trans_apply, hf] at this
  norm_num at this

end ComplementaryLemmas
