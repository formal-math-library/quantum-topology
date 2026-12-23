/-
The room lemma.
-/
import Canon.Lemmas.FerromagneticPoint.RoomError
import Canon.Lemmas.FerromagneticPoint.RoomFrames
import Canon.Lemmas.FerromagneticPoint.RoomParity

/-!
# The room lemma

The rim of a square room is told, but for a gap in its left side and one in its upper side.  Near
each gap the bonds are as noisy as in the torus, and elsewhere in the room they are noisier.  At a
record scale the likelihood ratio of the two arcs of the rim, from the bonds of the room, fits the
types of the two gates.

## Main definitions

* `AdditionalLemmas.RandomBond.core`: the hidden spins of a room.
* `AdditionalLemmas.RandomBond.roomBonds`: the bonds of a room.

## Main results

* `AdditionalLemmas.RandomBond.exists_room`: the room lemma.
-/

open Finset Real
open scoped Classical
open ToricCode (edgeFaces)
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

/-- The hidden spins of a square room of width `m` with the upper left corner `(x, y)`. -/
def core (L x y m : ℕ) : Set (ZMod L × ZMod L) :=
  {v | (x < v.1.val ∧ v.1.val < x + m) ∧ v.2.val < y ∧ y < v.2.val + m}

/-- The bonds of the room: those with a hidden spin. -/
def roomBonds (L x y m : ℕ) : Set (ZMod L × ZMod L × Fin 2) :=
  {e | (edgeFaces L e).1 ∈ core L x y m ∨ (edgeFaces L e).2 ∈ core L x y m}

section

variable {L : ℕ} [NeZero L] {x y m i j k : ℕ} {q C : ℝ} {s : ℕ → ℕ} {ψ : ℕ → ℝ}

/-- The bonds of a room have their faces in the room or on its rim. -/
theorem roomBonds_subset (hy : m ≤ y) (hxL : x + m + 2 ≤ L) (hyL : y + 2 ≤ L) :
    roomBonds L x y m ⊆ inside (edgeFaces L) (box L x (x + m) (y - m) y) := by
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
  have h2 : ∀ u : ZMod L, 1 ≤ u.val → (u - 1).val = u.val - 1 := fun u hu => by
    rw [ZMod.val_sub (by rwa [h1]), h1]
  have h3 : ∀ u : ZMod L, (u - 1).val + 2 ≤ L → u.val = (u - 1).val + 1 := fun u hu =>
    (val_sub_one_add_one hu).symm
  have two : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide
  rintro ⟨u, v, l⟩ he
  rcases two l with rfl | rfl
  · have h4 := h2 v
    have h5 := h3 v
    change (_ ∨ _) at he
    simp only [core, edgeFaces, Set.mem_ofPred_eq] at he
    refine ⟨?_, ?_⟩ <;> simp only [edgeFaces, mem_box] <;> omega
  · have h4 := h2 u
    have h5 := h3 u
    change (_ ∨ _) at he
    simp only [core, edgeFaces, Set.mem_ofPred_eq] at he
    refine ⟨?_, ?_⟩ <;> simp only [edgeFaces, mem_box] <;> omega

/-- The bond across a gap is determined by the places of its faces. -/
theorem eq_gapBond (hL : 3 ≤ L) {e : ZMod L × ZMod L × Fin 2}
    {u v : ZMod L × ZMod L} (he : edgeFaces L e = (u, v) ∨ edgeFaces L e = (v, u))
    (hu : u ∈ box L i i (j + 1) (j + 1)) (hv : v ∈ box L i i j j) : e = gapBond L i j := by
  have h1 : ∀ {w : ZMod L × ZMod L} {j : ℕ}, w ∈ box L i i j j → w = ((i : ZMod L), (j : ZMod L)) :=
    fun {w j} hw => by
      rw [mem_box] at hw
      refine Prod.ext ?_ ?_
      · rw [← ZMod.natCast_zmod_val w.1]; congr 1; omega
      · rw [← ZMod.natCast_zmod_val w.2]; congr 1; omega
  refine eq_of_edgeFaces hL ?_
  rw [edgeFaces_gapBond, ← h1 hu, ← h1 hv]
  exact he

/-- **Types** are exchanged when the part of a told column above the gap is turned. -/
theorem isNear_rightRatio_add_cut {σ : ZMod L × ZMod L → ZMod 2} {u a : ZMod 2} (hs : Monotone s)
    (h : ∀ v ∈ box L i i (j + 1 - s k) (j + s k), σ v = if j < v.2.val then u else 0)
    (c : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    IsNear C (typeSign (a + u) • ψ) k (rightRatio L i j q s (c + cut (edgeFaces L) σ)) ↔
      IsNear C (typeSign a • ψ) k (rightRatio L i j q s c) := by
  have h2 : ∀ m ≤ k, ∀ v ∈ column L i, v ∈ touched (edgeFaces L) (rightDisc L i j (s m)) →
      v ∈ box L i i (j + 1 - s k) (j + s k) := fun m hm v hv hv' => by
    have h3 := hs hm
    rw [column, Set.mem_ofPred_eq] at hv
    rcases hv' with ⟨e, he, rfl | rfl⟩
    · have := he.1.1; rw [mem_box] at *; omega
    · have := he.1.2; rw [mem_box] at *; omega
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) u with rfl | rfl
  · rw [add_zero]
    exact isNear_congr fun m hm => toldRatio_add_cut (fun v hv hv' => by
      rw [h v (h2 m hm v hv hv'), ite_self]) c
  · rw [typeSign_add_one, neg_smul, ← isNear_inv]
    refine isNear_congr fun m hm => inv_eq_iff_eq_inv.2
      (toldRatio_add_cut_eq_inv (fun v hv hv' => ?_) c)
    rw [h v (h2 m hm v hv hv')]
    split_ifs with h5
    · rw [Set.indicator_of_mem (show v ∈ above L i j from ⟨hv, h5⟩), Pi.one_apply]
    · rw [Set.indicator_of_notMem fun h6 => h5 h6.2]

omit [NeZero L] in
/-- Neighbours on the rim of a room are told with the same sign, except across the two gaps. -/
theorem mem_arcs {d d' : ℕ} {u v : ZMod L × ZMod L} (hm : 2 ≤ m) (hmy : m ≤ y) (hd : d + 1 ≤ m)
    (hd₀ : 1 ≤ d) (hd' : d' + 1 ≤ m) (hd₀' : 1 ≤ d') (hu : u ∈ box L x (x + m) (y - m) y)
    (hv : v ∈ box L x (x + m) (y - m) y) (huv : v.1.val + 1 = u.1.val ∧ v.2.val = u.2.val ∨
      v.2.val + 1 = u.2.val ∧ v.1.val = u.1.val) (hu' : u ∉ core L x y m) (hv' : v ∉ core L x y m)
    (h₁ : ¬(u ∈ box L x x (y - d) (y - d) ∧ v ∈ box L x x (y - d - 1) (y - d - 1)))
    (h₂ : ¬(u ∈ box L (x + d' + 1) (x + d' + 1) y y ∧ v ∈ box L (x + d') (x + d') y y)) :
    u ∈ cornerArc L x y d d' ∧ v ∈ cornerArc L x y d d' ∨
      u ∈ farArc L x y m d d' ∧ v ∈ farArc L x y m d d' := by
  simp only [cornerArc, farArc, core, Set.mem_union, Set.mem_ofPred_eq, mem_box] at *
  generalize u.1.val = u₁ at *
  generalize u.2.val = u₂ at *
  generalize v.1.val = v₁ at *
  generalize v.2.val = v₂ at *
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h3 : v₂ = y ∨ v₂ = y - m := by omega
    rcases h3 with rfl | rfl
    · omega
    · omega
  · have h3 : v₁ = x ∨ v₁ = x + m := by omega
    rcases h3 with rfl | rfl
    · omega
    · omega

omit [NeZero L] in
/-- A reflected box in a room. -/
theorem flipFace_mem_box_room {a : ZMod L} (ha : a = (x + y : ℕ)) (hmy : m ≤ y)
    (hxL : x + m + 2 ≤ L) (hyL : y + 2 ≤ L) {x₁ x₂ y₁ y₂ : ℕ} (hx₁ : x ≤ x₁ ∧ x₁ ≤ x + m)
    (hx₂ : x₂ ≤ x + m) (hy₁ : y - m ≤ y₁ ∧ y₁ ≤ y) (hy₂ : y₂ ≤ y) {v : ZMod L × ZMod L} :
    flipFace a v ∈ box L x₁ x₂ y₁ y₂ ↔
      v ∈ box L (x + y - y₂) (x + y - y₁) (x + y - x₂) (x + y - x₁) := by
  rw [ha]
  exact flipFace_mem_box (by omega) (by omega) (by omega) (by omega)

/-- Bonds on the rim of a room join spins that are told with the same sign, except across the two
gaps. -/
theorem mem_inside_arcs {a : ZMod L} {d d' : ℕ} (ha : a = (x + y : ℕ)) (hm : 2 ≤ m) (hmy : m ≤ y)
    (hxL : x + m + 2 ≤ L) (hyL : y + 2 ≤ L) (hd : d + 1 ≤ m) (hd₀ : 1 ≤ d) (hd' : d' + 1 ≤ m)
    (hd₀' : 1 ≤ d') {e : ZMod L × ZMod L × Fin 2}
    (he : e ∈ inside (edgeFaces L) (box L x (x + m) (y - m) y)) (he' : e ∉ roomBonds L x y m)
    (h₁ : e ≠ gapBond L x (y - d - 1)) (h₂ : e ≠ flipBond a (gapBond L x (y - d' - 1))) :
    e ∈ inside (edgeFaces L) (cornerArc L x y d d') ∨
      e ∈ inside (edgeFaces L) (farArc L x y m d d') := by
  have h3 := val_of_mem_inside (by omega) (by omega) he
  obtain ⟨⟨u, v⟩, huv⟩ : ∃ uv, edgeFaces L e = uv := ⟨_, rfl⟩
  have h4 : u ∉ core L x y m ∧ v ∉ core L x y m := by
    have h5 := not_or.1 he'
    rwa [huv] at h5
  obtain ⟨h7, h8⟩ := he
  rw [huv] at h3 h7 h8
  have h9 := mem_arcs (u := u) (v := v) hm hmy hd hd₀ hd' hd₀' h7 h8 h3 h4.1 h4.2
    (fun h => h₁ (eq_gapBond (by omega) (.inl huv) (by
      rw [show y - d - 1 + 1 = y - d by omega]; exact h.1) h.2)) fun h => h₂ ?_
  · simpa only [inside, Set.mem_ofPred_eq, huv] using h9
  · have h10 : flipBond a e = gapBond L x (y - d' - 1) := eq_gapBond (by omega)
      (u := flipFace a v) (v := flipFace a u) (.inl (by rw [edgeFaces_flipBond, huv]; rfl))
      ((flipFace_mem_box_room ha hmy hxL hyL (by omega) (by omega) (by omega) (by omega)).2 (by
        have := h.2; rw [mem_box] at *; omega))
      ((flipFace_mem_box_room ha hmy hxL hyL (by omega) (by omega) (by omega) (by omega)).2 (by
        have := h.1; rw [mem_box] at *; omega))
    exact (flipBond_flipBond a e).symm.trans (congrArg _ h10)

omit [NeZero L] in
/-- The bonds near a gap in the left side of a room belong to the room. -/
theorem rightDisc_subset_roomBonds {d s : ℕ} (hmy : m ≤ y) (hd : s < d)
    (hdm : d + s < m) : rightDisc L x (y - d - 1) s ⊆ roomBonds L x y m := fun e he => by
  have h1 := he.2
  obtain ⟨h2, h3⟩ := he.1
  change _ ∨ _
  simp only [core, inside, column, Set.mem_ofPred_eq, mem_box] at *
  omega

omit [NeZero L] in
/-- The reflection of a room. -/
theorem flipBond_mem_roomBonds {a : ZMod L} (ha : a = (x + y : ℕ)) (hm : 2 ≤ m) (hmy : m ≤ y)
    (hxL : x + m + 2 ≤ L) (hyL : y + 2 ≤ L) {e : ZMod L × ZMod L × Fin 2} :
    flipBond a e ∈ roomBonds L x y m ↔ e ∈ roomBonds L x y m := by
  have h1 : core L x y m = box L (x + 1) (x + m - 1) (y - m + 1) (y - 1) := by
    ext v
    simp only [core, Set.mem_ofPred_eq, mem_box]
    omega
  have h2 : ∀ v, flipFace a v ∈ core L x y m ↔ v ∈ core L x y m := fun v => by
    rw [h1, flipFace_mem_box_room ha hmy hxL hyL (by omega) (by omega) (by omega) (by omega),
      mem_box, mem_box]
    omega
  change (_ ∨ _) ↔ (_ ∨ _)
  rw [edgeFaces_flipBond, Prod.fst_swap, Prod.snd_swap, Prod.map_fst, Prod.map_snd, h2, h2, or_comm]

end

/-- **The room lemma.**  A square room has a gap in its left side, at the distance `d` from the
upper left corner, and a gap in its upper side, at the distance `d'`.  At a record scale there is a
parity such that all types of the two gates with this parity are likely together with the likelihood
ratio of the room that fits them. -/
theorem exists_room {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1 / 2)
    (h : ∀ b ≥ 1, ∃ (L : ℕ) (_ : NeZero L), 2 * b + 2 ≤ L ∧ ¬RectTells L p (2 * b) b (1 / 4000))
    {K : ℕ} (hK : 2 ≤ K) {B C : ℝ} (hB : 1 ≤ B) (hBK : B < K ^ 2) (J : ℕ) (hJ : 128 ≤ K ^ J) :
    ∃ c > 0, ∃ C', ∃ k₀, ∀ k ≥ k₀, ∀ (L' N : ℕ) [NeZero L'] (ψ : ℕ → ℝ), K ^ (k + J) ≤ N →
      2 * N + 3 ≤ L' → ∀ n : ℕ → ZMod 2 → ℝ,
      (∀ j a, n j a = nearProb (noise fun _ => p) (lowerRatio L' N p (radii K)) C
        (typeSign a • ψ) j) →
      0 < n (k + J) 0 * n (k + J) 1 →
      (∀ j ≤ k + J, n j 0 * n j 1 ≤ B ^ (k + J - j) * (n (k + J) 0 * n (k + J) 1)) →
      ∀ (L : ℕ) [NeZero L] (x y m d d' : ℕ), N ≤ x → N + m ≤ y → x + m + N + 3 ≤ L →
        y + N + 3 ≤ L → m ≤ 16 * K ^ k → 4 * K ^ k ≤ d → 4 * K ^ k ≤ d' → d + 4 * K ^ k ≤ m →
        d' + 4 * K ^ k ≤ m →
        ∃ s : ZMod 2, ∀ P : ZMod L × ZMod L × Fin 2 → ℝ, (∀ e, 0 < P e ∧ P e < 1) →
          (∀ e ∈ roomBonds L x y m, P e =
            if e ∈ rightDisc L x (y - d - 1) (K ^ k) ∨
              flipBond (L := L) (x + y : ℕ) e ∈ rightDisc L x (y - d' - 1) (K ^ k) then p else q) →
          ∀ a b, a + b = s → c * (n k a * n k b) ≤
            ∑ t with (t ∈ halfGate L x (y - d - 1) p K C (typeSign a • ψ) k id ∧
              t ∈ halfGate L x (y - d' - 1) p K C (typeSign b • ψ) k (flipBond (x + y : ℕ))) ∧
              |log (toldRatio (edgeFaces L) (seen P (roomBonds L x y m)) (core L x y m)ᶜ
                (cornerArc L x y d d') t) - (typeSign a + typeSign b) * ψ k| ≤ C', noise P t := by
  obtain ⟨c₀, hc₀, k₀, h₀⟩ := exists_le_noiseMean_room (C := C) hp hpq hq h hK hB hBK J hJ
  obtain ⟨c, hc, C', hparity⟩ := exists_parity.{0, 0} (C := C) hc₀
  refine ⟨c, hc, C', max k₀ 1, ?_⟩
  intro k hk L' N _ ψ hN hL' n hn hn₀ hrec L _ x y m d d' hx hy hxL hyL hm hd hd' hdm hdm'
  have hk₁ : k ≠ 0 := by omega
  have hs : radii K k = K ^ k := if_neg hk₁
  have hmono : Monotone (radii K) := radii_mono (by omega)
  have hKk : 1 ≤ K ^ k := Nat.one_le_pow _ _ (by omega)
  have hKJ : 128 * K ^ k ≤ K ^ (k + J) := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ hJ
  have hn' : ∀ j, n j 0 = nearProb (noise fun _ => p) (lowerRatio L' N p (radii K)) C ψ j ∧
      n j 1 = nearProb (noise fun _ => p) (lowerRatio L' N p (radii K)) C (-ψ) j := fun j => by
    rw [hn, hn]
    simp [typeSign]
  have hpath := isLikelihoodPath_lowerRatio (L := L') (n := N) (q := p) ⟨hp, by linarith⟩ hmono rfl
  -- the probabilities of the two types
  have hn₁ : 0 < n k 0 ∧ 0 < n k 1 := by
    have h1 := nearProb_le_mul (C := C) (ψ := ψ) (M := B ^ J) hpath (Nat.le_add_right k J)
      (by rw [← (hn' _).1, ← (hn' _).2]; exact hn₀) (by
        have h2 := hrec k (Nat.le_add_right k J)
        rwa [Nat.add_sub_cancel_left, (hn' _).1, (hn' _).2, (hn' _).1, (hn' _).2] at h2)
    rw [(hn' _).1, (hn' _).2]
    exact ⟨h1.1.1.trans_le h1.1.2.1, h1.2.1.trans_le h1.2.2.1⟩
  have hψ : |log (n k 1 / n k 0) - ψ k| ≤ C := by
    have h1 := nearProb_neg_mem hpath C ψ k
    rw [← (hn' _).1, ← (hn' _).2, ← le_div_iff₀ hn₁.1, ← div_le_iff₀ hn₁.1,
      ← le_log_iff_exp_le (div_pos hn₁.2 hn₁.1), ← log_le_iff_le_exp (div_pos hn₁.2 hn₁.1)] at h1
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨a, ha⟩ : ∃ a : ZMod L, a = (x + y : ℕ) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = y - d - 1 := ⟨_, rfl⟩
  obtain ⟨j', hj'⟩ : ∃ j', j' = y - d' - 1 := ⟨_, rfl⟩
  rw [← ha, ← hj, ← hj']
  -- the noise
  set r := n k 0 / (n k 0 + n k 1) with hr
  obtain ⟨Q, hQ⟩ : ∃ Q : ZMod L × ZMod L × Fin 2 → ℝ, ∀ e, Q e =
      if e = gapBond L x j ∨ e = flipBond a (gapBond L x j') then r else
        if e ∈ rightDisc L x j (K ^ k) ∨ flipBond a e ∈ rightDisc L x j' (K ^ k) then p else
          if e ∈ inside (edgeFaces L) (box L x (x + m) (y - m) y) then q else 1 / 2 :=
    ⟨_, fun _ => rfl⟩
  have hr₀ : 0 < r ∧ r < 1 := ⟨div_pos hn₁.1 (add_pos hn₁.1 hn₁.2),
    (div_lt_one (add_pos hn₁.1 hn₁.2)).2 (by linarith)⟩
  have hr₁ : (1 - r) * n k 0 = r * n k 1 := by
    have h1 := (add_pos hn₁.1 hn₁.2).ne'
    rw [hr]
    field_simp
    ring
  -- the reflection
  have hflip : ∀ {x₁ x₂ y₁ y₂ : ℕ}, x ≤ x₁ ∧ x₁ ≤ x + m → x₂ ≤ x + m → y - m ≤ y₁ ∧ y₁ ≤ y →
      y₂ ≤ y → ∀ v, flipFace a v ∈ box L x₁ x₂ y₁ y₂ ↔
        v ∈ box L (x + y - y₂) (x + y - y₁) (x + y - x₂) (x + y - x₁) := fun h1 h2 h3 h4 v => by
    rw [ha]
    exact flipFace_mem_box (by omega) (by omega) (by omega) (by omega)
  have hval : ∀ m, m < L → ((m : ℕ) : ZMod L).val = m := fun m hm => ZMod.val_natCast_of_lt hm
  have hx' := hval x (by omega)
  have hj₁ := hval j (by omega)
  have hj₂ := hval (j + 1) (by omega)
  have hj₁' := hval j' (by omega)
  have hj₂' := hval (j' + 1) (by omega)
  have hg₁ : flipFace a ((x : ZMod L), (j' : ZMod L)) ∈ box L (x + d' + 1) (x + d' + 1) y y := by
    rw [hflip (by omega) (by omega) (by omega) (by omega), mem_box]
    dsimp only
    omega
  have hg₂ : flipFace a ((x : ZMod L), ((j' + 1 : ℕ) : ZMod L)) ∈ box L (x + d') (x + d') y y := by
    rw [hflip (by omega) (by omega) (by omega) (by omega), mem_box]
    dsimp only
    omega
  have hne : gapBond L x j ≠ flipBond a (gapBond L x j') := fun h => absurd (congrArg (·.2.2) h)
    (by simp [gapBond, flipBond])
  -- where the discs are
  have hD : ∀ e ∈ rightDisc L x j (K ^ k), e ∈ inside (edgeFaces L)
      (box L x (x + K ^ k) (j + 1 - K ^ k) (j + K ^ k)) := fun e he => he.1
  have hD' : ∀ e, flipBond a e ∈ rightDisc L x j' (K ^ k) → e ∈ inside (edgeFaces L)
      (box L (x + d' + 1 - K ^ k) (x + d' + K ^ k) (y - K ^ k) y) := fun e he => inside_mono
        (fun v hv => by
          have h1 := (hflip (by omega) (by omega) (by omega) (by omega) v).1 hv
          rw [mem_box] at h1 ⊢
          omega) ((flipBond_mem_inside a).1 he.1)
  have hQgap : Q (gapBond L x j) = r ∧ Q (flipBond a (gapBond L x j')) = r :=
    ⟨(hQ _).trans (if_pos (.inl rfl)), (hQ _).trans (if_pos (.inr rfl))⟩
  have hdisc : (∀ e ∈ rightDisc L x j (K ^ k), e ∈ roomBonds L x y m) ∧
      ∀ e, flipBond a e ∈ rightDisc L x j' (K ^ k) → e ∈ roomBonds L x y m :=
    ⟨fun e he => rightDisc_subset_roomBonds (by omega) (by omega) (by omega) (hj ▸ he), fun e he =>
      (flipBond_mem_roomBonds ha (by omega) (by omega) (by omega) (by omega)).1
        (rightDisc_subset_roomBonds (by omega) (by omega) (by omega) (hj' ▸ he))⟩
  have hgR : gapBond L x j ∉ roomBonds L x y m ∧
      flipBond a (gapBond L x j') ∉ roomBonds L x y m := by
    have h1 : ∀ j, gapBond L x j ∉ roomBonds L x y m := fun j => by
      change ¬(_ ∨ _)
      simp only [edgeFaces_gapBond, core, Set.mem_ofPred_eq]
      omega
    exact ⟨h1 j, fun h => h1 j' ((flipBond_mem_roomBonds ha (by omega) (by omega) (by omega)
      (by omega)).1 h)⟩
  have hQroom : ∀ e ∈ roomBonds L x y m, Q e =
      if e ∈ rightDisc L x j (K ^ k) ∨ flipBond a e ∈ rightDisc L x j' (K ^ k) then p else q :=
    fun e he => by
      rw [hQ, if_neg, if_pos (roomBonds_subset (by omega) (by omega) (by omega) he)]
      rintro (rfl | rfl)
      exacts [hgR.1 he, hgR.2 he]
  have hQout : ∀ e ∉ inside (edgeFaces L) (box L x (x + m) (y - m) y), Q e = 1 / 2 := fun e he => by
    have h1 : gapBond L x j ∈ inside (edgeFaces L) (box L x (x + m) (y - m) y) :=
      gapBond_mem_inside (by omega) (by omega) (by omega) (by omega)
    have h2 : flipBond a (gapBond L x j') ∈ inside (edgeFaces L) (box L x (x + m) (y - m) y) := by
      rw [flipBond_mem_inside]
      refine inside_mono (fun v hv => (hflip (by omega) (by omega) (by omega) (by omega) v).2 ?_)
        (gapBond_mem_inside (x₁ := x) (x₂ := x) (y₁ := j') (y₂ := j' + 1) (by omega) (by omega)
          (by omega) (by omega))
      rw [mem_box] at *
      omega
    rw [hQ, if_neg (by rintro (rfl | rfl); exacts [he h1, he h2]), if_neg, if_neg he]
    rintro (h | h)
    exacts [he (roomBonds_subset (by omega) (by omega) (by omega) (hdisc.1 e h)),
      he (roomBonds_subset (by omega) (by omega) (by omega) (hdisc.2 e h))]
  have key := hparity _ _ (edgeFaces L) Q (cornerArc L x y d d') (farArc L x y m d d')
    (roomBonds L x y m) ![rightDisc L x j (K ^ k), flipBond a '' rightDisc L x j' (K ^ k)]
    ![gapBond L x j, flipBond a (gapBond L x j')]
    ![fun a => halfGate L x j p K C (typeSign a • ψ) k id,
      fun b => halfGate L x j' p K C (typeSign b • ψ) k (flipBond a)] (n k) (ψ k)
    (fun e => ?_) ?_ hne (Fin.forall_fin_two.2 ⟨⟨hgR.1, .inl ?_⟩, hgR.2, .inr ?_⟩)
    (fun e he h₁ h₂ => ?_) ?_ (Fin.forall_fin_two.2 ⟨hdisc.1, ?_⟩)
    (Fin.forall_fin_two.2 ⟨fun a => ?_, fun b => ?_⟩)
    (Fin.forall_fin_two.2 ⟨fun t σ u b hA hS => ?_, fun t σ u b hA hS => ?_⟩)
    (fun a => ?_) (Fin.forall_fin_two.2 ⟨fun a => ?_, fun b => ?_⟩)
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩) hψ ?_
  · obtain ⟨s, hs⟩ := key
    refine ⟨s, fun P hP hPQ a b hab => ?_⟩
    refine (hs P (fun e he => (hPQ e he).trans (hQroom e he).symm) a b hab).trans_eq ?_
    refine congrArg (Finset.sum · _) (filter_congr fun t _ => ?_)
    rw [toldRatio_congr (K' := (core L x y m)ᶜ) hP (fun v hv => ?_) fun _ _ => .rfl]
    · rfl
    · have h1 : v ∈ box L x (x + m) (y - m) y := by
        obtain ⟨e, he, rfl | rfl⟩ := hv
        exacts [(roomBonds_subset (by omega) (by omega) (by omega) he).1,
          (roomBonds_subset (by omega) (by omega) (by omega) he).2]
      simp only [cornerArc, farArc, core, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq,
        mem_box] at h1 ⊢
      omega
  · rw [hQ]
    split_ifs
    exacts [hr₀, ⟨hp, by linarith⟩, ⟨by linarith, by linarith⟩, by norm_num]
  · rw [Set.disjoint_left]
    intro v h1 h2
    simp only [cornerArc, farArc, Set.mem_union, mem_box] at h1 h2
    omega
  · rw [Matrix.cons_val_zero, edgeFaces_gapBond]
    simp only [cornerArc, farArc, Set.mem_union, mem_box]
    omega
  · rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, edgeFaces_flipBond, edgeFaces_gapBond]
    refine ⟨?_, ?_⟩
    · have h1 := hg₁
      simp only [Prod.map_apply, Prod.fst_swap, farArc, Set.mem_union, mem_box] at h1 ⊢
      omega
    · have h1 := hg₂
      simp only [Prod.map_apply, Prod.snd_swap, cornerArc, Set.mem_union, mem_box] at h1 ⊢
      omega
  · by_cases h3 : e ∈ inside (edgeFaces L) (box L x (x + m) (y - m) y)
    · exact .inr (mem_inside_arcs ha (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) h3 he (hj ▸ h₁) (hj' ▸ h₂))
    · exact .inl (hQout e h3)
  · rw [Set.disjoint_left]
    rintro e he ⟨e', he', rfl⟩
    have h1 := hD _ he
    have h2 := hD' (flipBond a e') (by rwa [flipBond_flipBond])
    have h3 := h1.1
    have h4 := h2.1
    rw [mem_box] at h3 h4
    omega
  · rintro _ ⟨e, he, rfl⟩
    exact hdisc.2 _ (by rwa [flipBond_flipBond])
  · have h1 := dependsOn_halfGate (L := L) (x := x) (j := j) (p := p) (C := C)
      (φ := typeSign a • ψ) (l := k) (θ := id) (K := K) (by omega)
    rwa [Set.image_id, hs] at h1
  · have h1 := dependsOn_halfGate (L := L) (x := x) (j := j') (p := p) (C := C)
      (φ := typeSign b • ψ) (l := k) (θ := flipBond a) (K := K) (by omega)
    rwa [hs] at h1
  · refine isNear_rightRatio_add_cut hmono (fun v hv => ?_) t
    rw [hs, mem_box] at hv
    split_ifs with h1
    · refine hA v (.inl ?_)
      rw [mem_box]
      omega
    · refine hS v ?_
      simp only [farArc, Set.mem_union, mem_box]
      omega
  · have h1 : (t + cut (edgeFaces L) σ) ∘ flipBond a =
        t ∘ flipBond a + cut (edgeFaces L) (σ ∘ flipFace a) := by
      rw [← cut_comp_flipBond]
      rfl
    change IsNear _ _ _ (rightRatio _ _ _ _ _ (_ ∘ _)) ↔ _
    rw [h1]
    refine isNear_rightRatio_add_cut hmono (fun v hv => ?_) _
    rw [hs, mem_box] at hv
    split_ifs with h2
    · refine hA _ (.inr ((hflip (by omega) (by omega) (by omega) (by omega) v).2 ?_))
      rw [mem_box]
      omega
    · refine hS _ (.inl (.inl ((hflip (by omega) (by omega) (by omega) (by omega) v).2 ?_)))
      rw [mem_box]
      omega
  · rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
    exacts [hn₁.1, hn₁.2]
  · refine (sum_halfGate (L' := L') (N := N) ⟨hp, by linarith⟩ (by omega) (by rw [hs]; omega) hL'
      (by omega) (by omega) (by omega) (Set.injOn_id _) fun e he => ?_).trans (hn k a).symm
    rw [hs] at he
    rw [id, hQroom e (hdisc.1 e he), if_pos (.inl he)]
  · refine (sum_halfGate (L' := L') (N := N) ⟨hp, by linarith⟩ (by omega) (by rw [hs]; omega) hL'
      (by omega) (by omega) (by omega) (fun e _ e' _ h => ?_) fun e he => ?_).trans (hn k b).symm
    · rw [← flipBond_flipBond a e, h, flipBond_flipBond]
    · rw [hs] at he
      have h1 : flipBond a (flipBond a e) ∈ rightDisc L x j' (K ^ k) := by rwa [flipBond_flipBond]
      rw [hQroom _ (hdisc.2 _ h1), if_pos (.inr h1)]
  · rw [Matrix.cons_val_zero, hQgap.1, hr₁]
  · rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, hQgap.2, hr₁]
  · have h1 := h₀ k (by omega) L' N ψ hN hL' n hn hn₀ hrec L x y m d d' hx hy hxL hyL hm hd hd' hdm
      hdm' r hr₀ hr₁ a ha Q (hj ▸ hQgap.1) (hj' ▸ hQgap.2)
      (fun e he => by
        rw [← hj] at he
        rw [hQroom e (hdisc.1 e he), if_pos (.inl he)])
      (fun e he => by
        rw [← hj'] at he
        rw [hQroom e (hdisc.2 e he), if_pos (.inr he)])
      (fun e he h1 h2 => by
        rw [← hj, gateBonds, Set.mem_insert_iff, not_or] at h1
        rw [← hj', gateBonds, Set.mem_insert_iff, not_or] at h2
        rw [hQ, if_neg (not_or.2 ⟨h1.1, fun h => h2.1 (by rw [h, flipBond_flipBond])⟩),
          if_neg (not_or.2 ⟨h1.2, h2.2⟩), if_pos he]) hQout _ _ rfl rfl
    rw [← hj, ← hj'] at h1
    refine le_of_eq_of_le (congrArg (c₀ * noiseMean Q ·) (funext fun t => ?_)) (h1.trans_eq
      (congrArg (noiseMean Q) (funext fun t => congrArg (· * _) ?_)))
    exacts [(Fin.prod_univ_two _).trans (mul_comm _ _),
      ((Fin.prod_univ_two _).trans (mul_comm _ _)).symm]

end AdditionalLemmas.RandomBond
