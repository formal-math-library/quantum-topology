/-
Half discs beside a told line.
-/
import Canon.Lemmas.FerromagneticPoint.ToldColumn

/-!
# Half discs beside a told line

On the torus the spins on a column of faces are told, up to a sign for the part above a gap and a
sign for the part below it.  What the bonds within a certain distance of the gap tell about the two
parts does not depend on the place of the gap, on the side of the column, or on the size of the
torus.

## Main definitions

* `ComparisonTheorems.RandomBond.Adjacent`: two faces with a common bond.
* `ComparisonTheorems.RandomBond.column`, `ComparisonTheorems.RandomBond.above`: a column and its upper part.
* `ComparisonTheorems.RandomBond.rightDisc`, `ComparisonTheorems.RandomBond.leftDisc`: the bonds near a gap.
* `ComparisonTheorems.RandomBond.lowerDisc`: the same below a row.

## Main results

* `ComparisonTheorems.RandomBond.noiseMean_toldRatio_comp`: windows of the same shape.
* `ComparisonTheorems.RandomBond.noiseMean_rightDisc`, `ComparisonTheorems.RandomBond.noiseMean_leftDisc`: all
  gaps are alike.
-/

open Finset
open scoped Classical
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

variable {L L' : ℕ}

/-- A bond is determined by its two faces. -/
theorem eq_of_edgeFaces (hL : 3 ≤ L) {e e' : ZMod L × ZMod L × Fin 2}
    (h : edgeFaces L e = edgeFaces L e' ∨ edgeFaces L e = (edgeFaces L e').swap) : e = e' := by
  have h1 : (1 : ZMod L) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 1 L).1 (by simpa using h)
    have := Nat.le_of_dvd one_pos this
    omega
  have h2 : (2 : ZMod L) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 L).1 (by simpa using h)
    have := Nat.le_of_dvd two_pos this
    omega
  obtain ⟨x, y, i⟩ := e
  obtain ⟨x', y', i'⟩ := e'
  fin_cases i <;> fin_cases i' <;>
    simp only [edgeFaces, Prod.mk.injEq, Prod.swap_prod_mk] at h ⊢ <;>
    obtain ⟨⟨h3, h4⟩, h5, h6⟩ | ⟨⟨h3, h4⟩, h5, h6⟩ := h <;>
    first
    | exact ⟨h3, h4, trivial⟩
    | exact ⟨h3, h4⟩
    | exact (h1 (by linear_combination h5 - h3)).elim
    | exact (h1 (by linear_combination h3 - h5)).elim
    | exact (h2 (by linear_combination h4 - h6)).elim
    | exact (h2 (by linear_combination h3 - h5)).elim

/-- Two faces with a common bond. -/
def Adjacent (u v : ZMod L × ZMod L) : Prop :=
  ∃ e, edgeFaces L e = (u, v) ∨ edgeFaces L e = (v, u)

/-- **Windows of the same shape.** Let `φ` be a map between the windows `W'` and `W` of two tori,
with the inverse `φ'`, that keeps neighbours. Then the likelihood ratios for parts of the windows
have the same joint law. -/
theorem noiseMean_toldRatio_comp [NeZero L] [NeZero L'] (hL : 3 ≤ L) (hL' : 3 ≤ L') {q : ℝ}
    (hq : 0 < q ∧ q < 1) {φ : ZMod L' × ZMod L' → ZMod L × ZMod L}
    {φ' : ZMod L × ZMod L → ZMod L' × ZMod L'} {W' : Set (ZMod L' × ZMod L')}
    {W : Set (ZMod L × ZMod L)} (hφ : ∀ v ∈ W', φ v ∈ W ∧ φ' (φ v) = v)
    (hφ' : ∀ v ∈ W, φ' v ∈ W' ∧ φ (φ' v) = v)
    (hadj : ∀ u ∈ W', ∀ v ∈ W', Adjacent u v → Adjacent (φ u) (φ v))
    (hadj' : ∀ u ∈ W, ∀ v ∈ W, Adjacent u v → Adjacent (φ' u) (φ' v))
    {K U : Set (ZMod L × ZMod L)} {K' U' : Set (ZMod L' × ZMod L')}
    (hK : ∀ v ∈ W', φ v ∈ K ↔ v ∈ K') (hU : ∀ v ∈ W', φ v ∈ U ↔ v ∈ U')
    {ι : Type*} {D : ι → Set (ZMod L × ZMod L)} {D' : ι → Set (ZMod L' × ZMod L')}
    (hD : ∀ k, D k ⊆ W) (hD' : ∀ k, D' k ⊆ W') (hDD' : ∀ k, ∀ v ∈ W', φ v ∈ D k ↔ v ∈ D' k)
    (Φ : (ι → ℝ) → ℝ) :
    noiseMean (fun _ => q) (fun c => Φ fun k => toldRatio (edgeFaces L)
        (seen (fun _ => q) (inside (edgeFaces L) (D k) \ inside (edgeFaces L) K)) K U c) =
      noiseMean (fun _ => q) fun c => Φ fun k => toldRatio (edgeFaces L')
        (seen (fun _ => q) (inside (edgeFaces L') (D' k) \ inside (edgeFaces L') K')) K' U' c := by
  -- the map of the bonds
  have h1 : ∀ e', ∃ e, e' ∈ inside (edgeFaces L') W' →
      edgeFaces L e = Prod.map φ φ (edgeFaces L' e') ∨
        edgeFaces L e = (Prod.map φ φ (edgeFaces L' e')).swap := fun e' => by
    by_cases he : e' ∈ inside (edgeFaces L') W'
    · obtain ⟨e, h⟩ := hadj _ he.1 _ he.2 ⟨e', .inl rfl⟩
      exact ⟨e, fun _ => h⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose ψ hψ using h1
  have hφi : Set.InjOn φ W' := fun u hu v hv h => by rw [← (hφ u hu).2, h, (hφ v hv).2]
  have hψi : Set.InjOn ψ (inside (edgeFaces L') W') := fun e he e' he' h => by
    refine eq_of_edgeFaces hL' ?_
    have h2 := hψ e he
    have h3 := hψ e' he'
    rw [h] at h2
    have h4 : ∀ u ∈ W', ∀ v ∈ W', φ u = φ v → u = v := fun u hu v hv h => hφi hu hv h
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rw [h2] at h3 <;>
      simp only [Prod.map, Prod.swap, Prod.mk.injEq] at h3
    · exact .inl (Prod.ext (h4 _ he.1 _ he'.1 h3.1) (h4 _ he.2 _ he'.2 h3.2))
    · exact .inr (Prod.ext (h4 _ he.1 _ he'.2 h3.1) (h4 _ he.2 _ he'.1 h3.2))
    · exact .inr (Prod.ext (h4 _ he.1 _ he'.2 h3.2) (h4 _ he.2 _ he'.1 h3.1))
    · exact .inl (Prod.ext (h4 _ he.1 _ he'.1 h3.2) (h4 _ he.2 _ he'.2 h3.1))
  -- a bond of `W'` and its image
  have h2 : ∀ e ∈ inside (edgeFaces L') W', ∀ (A : Set (ZMod L × ZMod L))
      (A' : Set (ZMod L' × ZMod L')), (∀ v ∈ W', φ v ∈ A ↔ v ∈ A') →
        (ψ e ∈ inside (edgeFaces L) A ↔ e ∈ inside (edgeFaces L') A') := fun e he A A' h => by
    rcases hψ e he with h3 | h3 <;> simp only [inside, Set.mem_ofPred_eq, h3, Prod.map_fst,
      Prod.map_snd, Prod.fst_swap, Prod.snd_swap, h _ he.1, h _ he.2, and_comm]
  set S' : ι → Set (ZMod L' × ZMod L' × Fin 2) := fun k =>
    inside (edgeFaces L') (D' k) \ inside (edgeFaces L') K' with hS'
  have h3 : ∀ k, S' k ⊆ inside (edgeFaces L') W' := fun k =>
    Set.sdiff_subset.trans (inside_mono (hD' k))
  have h4 : ∀ k, ψ '' S' k = inside (edgeFaces L) (D k) \ inside (edgeFaces L) K := fun k => by
    refine Set.Subset.antisymm ?_ fun e he => ?_
    · rintro _ ⟨e, he, rfl⟩
      exact ⟨(h2 e (h3 k he) _ _ (hDD' k)).2 he.1, fun h => he.2 ((h2 e (h3 k he) _ _ hK).1 h)⟩
    · have h5 := inside_mono (hD k) he.1
      obtain ⟨e', h6⟩ := hadj' _ h5.1 _ h5.2 ⟨e, .inl rfl⟩
      have h7 : e' ∈ inside (edgeFaces L') W' := by
        rcases h6 with h6 | h6 <;> simp only [inside, Set.mem_ofPred_eq, h6]
        exacts [⟨(hφ' _ h5.1).1, (hφ' _ h5.2).1⟩, ⟨(hφ' _ h5.2).1, (hφ' _ h5.1).1⟩]
      have h8 : ψ e' = e := by
        refine eq_of_edgeFaces hL ?_
        rcases hψ e' h7 with h8 | h8 <;> rcases h6 with h6 | h6 <;>
          simp only [h8, h6, Prod.map, Prod.swap, (hφ' _ h5.1).2, (hφ' _ h5.2).2, Prod.mk.eta,
            true_or, or_true]
      refine ⟨e', ⟨(h2 e' h7 _ _ (hDD' k)).1 (h8 ▸ he.1), fun h => he.2 ?_⟩, h8⟩
      exact h8 ▸ (h2 e' h7 _ _ hK).2 h
  have h5 : ∀ k, touched (edgeFaces L') (S' k) ⊆ W' := fun k v hv => by
    obtain ⟨e, he, rfl | rfl⟩ := hv
    exacts [(h3 k he).1, (h3 k he).2]
  have h6 := noiseMean_comp_of_injOn (p := fun _ => q) (p' := fun _ => q) hψi (fun _ _ => rfl)
    (F := fun c => Φ fun k => toldRatio (edgeFaces L') (seen (fun _ => q) (S' k)) K' U' c)
    fun c c' hc => congrArg Φ (funext fun k => ?_)
  · rw [← h6]
    refine congrArg _ (funext fun c => congrArg Φ (funext fun k => ?_))
    rw [← h4, toldRatio_comp (fun _ => hq) (fun _ => hq) (hψi.mono (h3 k)) (fun _ _ => rfl)
      (fun e he => hψ e (h3 k he)) (hφi.mono (h5 k)) (fun v hv => hK v (h5 k hv))
      fun v hv => hU v (h5 k hv)]
  · have h7 := dependsOn_toldWeight (ends := edgeFaces L') (p := fun _ => q) (S' k) K'
    exact congrArg₂ (· / ·) (h7 fun e he => congrArg (· + _) (hc e (h3 k he)))
      (h7 fun e he => hc e (h3 k he))

/-- Neighbours in terms of coordinates. -/
theorem adjacent_iff [NeZero L] {u v : ZMod L × ZMod L} (hu : u.1.val + 2 ≤ L ∧ u.2.val + 2 ≤ L)
    (hv : v.1.val + 2 ≤ L ∧ v.2.val + 2 ≤ L) : Adjacent u v ↔
      u.1.val = v.1.val ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) ∨
        u.2.val = v.2.val ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) := by
  constructor
  · rintro ⟨e, he⟩
    have h1 : e ∈ inside (edgeFaces L) (box L 0 (L - 2) 0 (L - 2)) := by
      rcases he with he | he <;> simp only [inside, Set.mem_ofPred_eq, he, mem_box] <;> omega
    have h2 := val_of_mem_inside (by omega) (by omega) h1
    rcases he with he | he <;> rw [he] at h2 <;> dsimp only at h2 <;> omega
  · have h1 : ∀ x y : ZMod L, x.val + 2 ≤ L → x.val + 1 = y.val → y - 1 = x := fun x y hx h => by
      rw [← ZMod.natCast_zmod_val y, ← h, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        ZMod.natCast_zmod_val]
    obtain ⟨x, y⟩ := u
    obtain ⟨x', y'⟩ := v
    dsimp only at *
    rintro (⟨h2, h3 | h3⟩ | ⟨h2, h3 | h3⟩) <;> obtain rfl := ZMod.val_injective L h2
    · exact ⟨(x, y', 0), .inr (by rw [← h1 y y' hu.2 h3]; rfl)⟩
    · exact ⟨(x, y, 0), .inl (by rw [← h1 y' y hv.2 h3]; rfl)⟩
    · exact ⟨(x', y, 1), .inr (by rw [← h1 x x' hu.1 h3]; rfl)⟩
    · exact ⟨(x, y, 1), .inl (by rw [← h1 x' x hv.1 h3]; rfl)⟩

/-- A column of faces. -/
def column (L i : ℕ) : Set (ZMod L × ZMod L) :=
  {v | v.1.val = i}

/-- The part of a column above the face at the height `j`. -/
def above (L i j : ℕ) : Set (ZMod L × ZMod L) :=
  {v | v.1.val = i ∧ j < v.2.val}

/-- The bonds to the right of the column `i` at a distance of at most `s` from the gap above the
face at the height `j`. -/
def rightDisc (L i j s : ℕ) : Set (ZMod L × ZMod L × Fin 2) :=
  inside (edgeFaces L) (box L i (i + s) (j + 1 - s) (j + s)) \ inside (edgeFaces L) (column L i)

/-- The bonds to the left of the column `i` at a distance of at most `s` from the gap above the face
at the height `j`. -/
def leftDisc (L i j s : ℕ) : Set (ZMod L × ZMod L × Fin 2) :=
  inside (edgeFaces L) (box L (i - s) i (j + 1 - s) (j + s)) \ inside (edgeFaces L) (column L i)

/-- The bonds below the upper side of a box at a distance of at most `s` from the gap in its
middle. -/
def lowerDisc (L n s : ℕ) : Set (ZMod L × ZMod L × Fin 2) :=
  inside (edgeFaces L) (box L (n + 1 - s) (n + s) (n - s) n) \
    inside (edgeFaces L) (box L 0 (2 * n + 1) n n)

section Gaps

variable {L L' i j n : ℕ} [NeZero L] [NeZero L'] {q : ℝ} {ι : Type*} {s : ι → ℕ}

/-- **All gaps are alike**, to the right of a column. -/
theorem noiseMean_rightDisc (hq : 0 < q ∧ q < 1) (hL' : 2 * n + 3 ≤ L') (hi : i + n + 2 ≤ L)
    (hj : n ≤ j + 1) (hj' : j + n + 3 ≤ L) (hs : ∀ k, s k ≤ n) (Φ : (ι → ℝ) → ℝ) :
    noiseMean (fun _ => q) (fun c => Φ fun k => toldRatio (edgeFaces L)
        (seen (fun _ => q) (rightDisc L i j (s k))) (column L i) (above L i j) c) =
      noiseMean (fun _ => q) fun c => Φ fun k => toldRatio (edgeFaces L')
        (seen (fun _ => q) (lowerDisc L' n (s k))) (box L' 0 (2 * n + 1) n n)
        (box L' 0 n n n) c := by
  -- the map between the windows and its inverse
  obtain ⟨φ, hφ⟩ : ∃ φ : ZMod L' × ZMod L' → ZMod L × ZMod L, ∀ v ∈ box L' 1 (2 * n) 0 n,
      (φ v).1.val = i + (n - v.2.val) ∧ (φ v).2.val = j + 1 + n - v.1.val :=
    ⟨fun v => ((i + (n - v.2.val) : ℕ), (j + 1 + n - v.1.val : ℕ)), fun v hv => by
      rw [mem_box] at hv
      exact ⟨ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)⟩⟩
  obtain ⟨φ', hφ'⟩ : ∃ φ' : ZMod L × ZMod L → ZMod L' × ZMod L',
      ∀ v ∈ box L i (i + n) (j + 1 - n) (j + n),
        (φ' v).1.val = j + 1 + n - v.2.val ∧ (φ' v).2.val = n - (v.1.val - i) :=
    ⟨fun v => ((j + 1 + n - v.2.val : ℕ), (n - (v.1.val - i) : ℕ)), fun v hv => by
      rw [mem_box] at hv
      exact ⟨ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)⟩⟩
  have h1 : ∀ v ∈ box L' 1 (2 * n) 0 n, φ v ∈ box L i (i + n) (j + 1 - n) (j + n) := fun v hv => by
    have := hφ v hv
    rw [mem_box] at *
    omega
  have h2 : ∀ v ∈ box L i (i + n) (j + 1 - n) (j + n), φ' v ∈ box L' 1 (2 * n) 0 n := fun v hv => by
    have := hφ' v hv
    rw [mem_box] at *
    omega
  refine noiseMean_toldRatio_comp (D := fun k => box L i (i + s k) (j + 1 - s k) (j + s k))
    (D' := fun k => box L' (n + 1 - s k) (n + s k) (n - s k) n) (by omega) (by omega) hq
    (fun v hv => ⟨h1 v hv, ?_⟩) (fun v hv => ⟨h2 v hv, ?_⟩) (fun u hu v hv h => ?_)
    (fun u hu v hv h => ?_) (fun v hv => ?_) (fun v hv => ?_) (fun k v hv => ?_) (fun k v hv => ?_)
    (fun k v hv => ?_) Φ
  · have h3 := hφ v hv
    have h4 := hφ' _ (h1 v hv)
    rw [mem_box] at hv
    refine Prod.ext (ZMod.val_injective L' ?_) (ZMod.val_injective L' ?_) <;> omega
  · have h3 := hφ' v hv
    have h4 := hφ _ (h2 v hv)
    rw [mem_box] at hv
    refine Prod.ext (ZMod.val_injective L ?_) (ZMod.val_injective L ?_) <;> omega
  · have h3 := hφ u hu
    have h4 := hφ v hv
    rw [mem_box] at hu hv
    rw [adjacent_iff (by omega) (by omega)] at *
    omega
  · have h3 := hφ' u hu
    have h4 := hφ' v hv
    rw [mem_box] at hu hv
    rw [adjacent_iff (by omega) (by omega)] at *
    omega
  · have h3 := hφ v hv
    simp only [column, Set.mem_ofPred_eq, mem_box] at *
    omega
  · have h3 := hφ v hv
    simp only [above, Set.mem_ofPred_eq, mem_box] at *
    omega
  · have := hs k
    rw [mem_box] at *
    omega
  · have := hs k
    rw [mem_box] at *
    omega
  · have := hs k
    have h3 := hφ v hv
    simp only [mem_box] at *
    omega

/-- **All gaps are alike**, to the left of a column. -/
theorem noiseMean_leftDisc (hq : 0 < q ∧ q < 1) (hL' : 2 * n + 3 ≤ L') (hi : n ≤ i)
    (hi' : i + 2 ≤ L) (hj : n ≤ j + 1) (hj' : j + n + 3 ≤ L) (hs : ∀ k, s k ≤ n) (Φ : (ι → ℝ) → ℝ) :
    noiseMean (fun _ => q) (fun c => Φ fun k => toldRatio (edgeFaces L)
        (seen (fun _ => q) (leftDisc L i j (s k))) (column L i) (above L i j) c) =
      noiseMean (fun _ => q) fun c => Φ fun k => toldRatio (edgeFaces L')
        (seen (fun _ => q) (lowerDisc L' n (s k))) (box L' 0 (2 * n + 1) n n)
        (box L' 0 n n n) c := by
  -- the map between the windows and its inverse
  obtain ⟨φ, hφ⟩ : ∃ φ : ZMod L' × ZMod L' → ZMod L × ZMod L, ∀ v ∈ box L' 1 (2 * n) 0 n,
      (φ v).1.val = i - (n - v.2.val) ∧ (φ v).2.val = j + 1 + n - v.1.val :=
    ⟨fun v => ((i - (n - v.2.val) : ℕ), (j + 1 + n - v.1.val : ℕ)), fun v hv => by
      rw [mem_box] at hv
      exact ⟨ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)⟩⟩
  obtain ⟨φ', hφ'⟩ : ∃ φ' : ZMod L × ZMod L → ZMod L' × ZMod L',
      ∀ v ∈ box L (i - n) i (j + 1 - n) (j + n),
        (φ' v).1.val = j + 1 + n - v.2.val ∧ (φ' v).2.val = n - (i - v.1.val) :=
    ⟨fun v => ((j + 1 + n - v.2.val : ℕ), (n - (i - v.1.val) : ℕ)), fun v hv => by
      rw [mem_box] at hv
      exact ⟨ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)⟩⟩
  have h1 : ∀ v ∈ box L' 1 (2 * n) 0 n, φ v ∈ box L (i - n) i (j + 1 - n) (j + n) := fun v hv => by
    have := hφ v hv
    rw [mem_box] at *
    omega
  have h2 : ∀ v ∈ box L (i - n) i (j + 1 - n) (j + n), φ' v ∈ box L' 1 (2 * n) 0 n := fun v hv => by
    have := hφ' v hv
    rw [mem_box] at *
    omega
  refine noiseMean_toldRatio_comp (D := fun k => box L (i - s k) i (j + 1 - s k) (j + s k))
    (D' := fun k => box L' (n + 1 - s k) (n + s k) (n - s k) n) (by omega) (by omega) hq
    (fun v hv => ⟨h1 v hv, ?_⟩) (fun v hv => ⟨h2 v hv, ?_⟩) (fun u hu v hv h => ?_)
    (fun u hu v hv h => ?_) (fun v hv => ?_) (fun v hv => ?_) (fun k v hv => ?_) (fun k v hv => ?_)
    (fun k v hv => ?_) Φ
  · have h3 := hφ v hv
    have h4 := hφ' _ (h1 v hv)
    rw [mem_box] at hv
    refine Prod.ext (ZMod.val_injective L' ?_) (ZMod.val_injective L' ?_) <;> omega
  · have h3 := hφ' v hv
    have h4 := hφ _ (h2 v hv)
    rw [mem_box] at hv
    refine Prod.ext (ZMod.val_injective L ?_) (ZMod.val_injective L ?_) <;> omega
  · have h3 := hφ u hu
    have h4 := hφ v hv
    rw [mem_box] at hu hv
    rw [adjacent_iff (by omega) (by omega)] at *
    omega
  · have h3 := hφ' u hu
    have h4 := hφ' v hv
    rw [mem_box] at hu hv
    rw [adjacent_iff (by omega) (by omega)] at *
    omega
  · have h3 := hφ v hv
    simp only [column, Set.mem_ofPred_eq, mem_box] at *
    omega
  · have h3 := hφ v hv
    simp only [above, Set.mem_ofPred_eq, mem_box] at *
    omega
  · have := hs k
    rw [mem_box] at *
    omega
  · have := hs k
    rw [mem_box] at *
    omega
  · have := hs k
    have h3 := hφ v hv
    simp only [mem_box] at *
    omega

end Gaps

end ComparisonTheorems.RandomBond
