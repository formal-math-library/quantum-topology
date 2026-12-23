/-
Twists along a row of tori with local relations satisfy the relations of handle twists.
-/
import Canon.Lyubashenko.Proofs.MappingClass.HandleTwists

/-!
# Twists along a row of tori

A closed surface of genus `g` is a row of `g` tori with two holes, each a copairing of pants
followed by a pairing of pants.  In a group take the twists `d k`, `e k` about the two tubes of the
torus `k`, `b k` about its loop, `a k` about the tube joining it to the next and `z k` about the
neck after it, together with two auxiliary twists at each handle: `crossed k`, which is `e (k + 1)`
with the handle `k` moved behind, and `middle k`, round the handle `k` and its two neighbouring
sides.  The relations asked of them involve at most three neighbouring tori.  The other twists of
`Lyubashenko.MappingClass.HandleData` are words in these and the relations of a closed surface
follow.

## Main definitions

* `BordismPresentation.TorusRow`: the elements.
* `BordismPresentation.TorusRow.half`: the half twist of a torus.
* `BordismPresentation.TorusRow.IsLocal`: the local relations.
* `BordismPresentation.TorusRow.toHandleData`: the twists along the handles.

## Main results

* `BordismPresentation.TorusRow.IsLocal.isClosedHandleTwists`: the relations of handle twists.
-/

open Braid Lyubashenko.MappingClass

namespace BordismPresentation

/-- The generators of the braid group on four strands. -/
private abbrev S (i : Fin 3) : BraidGroup 4 := BraidGroup.σ i

/-- The fourth power of a chain of three through the product there and back of the first two. -/
private theorem braid_four_split :
    (S 0 * S 1 * S 2) ^ 4 =
      S 1 * (S 0 * S 0) * S 1 * (S 0 * S 0) * (S 2 * (S 1 * (S 0 * S 0) * S 1) * S 2) := by
  refine Surface.Wajnryb.braid_eq_of_reducedAction ?_
  decide +kernel

variable {G : Type*} [Group G]

section Chain

variable {v b w Z : G}

/-- The third power of a braiding pair commutes with both. -/
theorem commute_pow_three (h : Braids v b) :
    Commute ((v * b) ^ 3) v ∧ Commute ((v * b) ^ 3) b := by
  refine ⟨?_, ?_⟩
  · rw [pair_pow_three h]
    exact (commute_thereBack h).mul_left ((Commute.refl v).mul_left (Commute.refl v))
  · show (v * b) ^ 3 * b = b * (v * b) ^ 3
    calc (v * b) ^ 3 * b = v * b * v * (b * v * b * b) := by simp only [pow_three]; group
      _ = v * b * v * (v * b * v * b) := by rw [← h]
      _ = v * b * v * (v * (b * v * b)) := by group
      _ = v * b * v * (v * (v * b * v)) := by rw [← h]
      _ = v * b * v * v * (v * b * v) := by group
      _ = b * v * b * v * (b * v * b) := by rw [h]
      _ = b * (v * b) ^ 3 := by simp only [pow_three]; group

/-- If the fourth power of the chain `v, b, w` is `Z`, the product that completes the lantern of
`w` braids with `b`: it is `w` moved by the product there and back of `v` and `b`. -/
theorem braids_flip (hvb : Braids v b) (hwb : Braids w b) (hvw : Commute v w)
    (hZv : Commute Z v) (hZb : Commute Z b) (hchain : (v * b * w) ^ 4 = Z) :
    Braids (w⁻¹ * ((v * b) ^ 6)⁻¹ * (v * v) * Z) b := by
  obtain ⟨-, hQb⟩ := commute_pow_three hvb
  have hsplit : Z = b * (v * v) * b * (v * v) * (w * (b * (v * v) * b) * w) := by
    have h := congrArg (threeHom hvb hwb.symm hvw) braid_four_split
    simp only [map_mul, map_pow, threeHom, S, BraidGroup.lift_σ, Matrix.cons_val] at h
    rw [← hchain]
    exact h
  have hMv : Commute (b * (v * v) * b) (v * v) :=
    (commute_thereBack hvb).mul_right (commute_thereBack hvb)
  have hMZ : Commute (b * (v * v) * b) Z :=
    (hZb.symm.mul_left (hZv.symm.mul_left hZv.symm)).mul_left hZb.symm
  rw [pair_pow_three hvb] at hQb
  rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, pair_pow_three hvb]
  generalize b * (v * v) * b = M at hQb hsplit hMv hMZ ⊢
  have hvw2 : Commute (v * v) w := hvw.mul_left hvw
  -- the product is `w` moved by `M`
  have hwMw : Commute M (w * M * w) := by
    rw [show w * M * w = (M * (v * v))⁻¹ * Z by rw [hsplit]; group]
    exact ((Commute.refl M).mul_right hMv).inv_right.mul_right hMZ
  have hf : w⁻¹ * (M * (v * v) * (M * (v * v)))⁻¹ * (v * v) * Z = M * w * M⁻¹ := by
    calc w⁻¹ * (M * (v * v) * (M * (v * v)))⁻¹ * (v * v) * Z
        = w⁻¹ * ((v * v)⁻¹ * M⁻¹ * ((v * v)⁻¹ * M⁻¹ * (v * v) * M)) * (v * v) *
            (w * M * w) := by rw [hsplit]; group
      _ = w⁻¹ * ((v * v)⁻¹ * M⁻¹) * (v * v) * (w * M * w) := by
          rw [show (v * v)⁻¹ * M⁻¹ * (v * v) * M = 1 by
            rw [mul_assoc _ M⁻¹ (v * v), hMv.inv_left.eq]; group, mul_one]
      _ = w⁻¹ * M⁻¹ * (w * M * w * M) * M⁻¹ := by
          rw [mul_assoc w⁻¹ _ (v * v), mul_assoc _ M⁻¹ (v * v), hMv.inv_left.eq]; group
      _ = M * w * M⁻¹ := by rw [← hwMw.eq]; group
  rw [hf]
  -- `M` moves `b` to a conjugate of `b` by the square of `v`
  have hb : M * b * M⁻¹ = (v * v)⁻¹ * b * (v * v) :=
    calc M * b * M⁻¹ = M * (b * (M * (v * v))⁻¹) * (M * (v * v)) * M⁻¹ := by group
      _ = M * ((M * (v * v))⁻¹ * b) * (M * (v * v)) * M⁻¹ := by rw [hQb.symm.inv_right.eq]
      _ = (v * v)⁻¹ * b * (M * (v * v)) * M⁻¹ := by
          rw [show M * ((M * (v * v))⁻¹ * b) = M * (v * v)⁻¹ * M⁻¹ * b by group,
            hMv.inv_right.eq]
          group
      _ = _ := by rw [hMv.eq]; group
  have h := ((hwb.conj M).conj (v * v))
  rw [hb, show v * v * ((v * v)⁻¹ * b * (v * v)) * (v * v)⁻¹ = b by group,
    conj_eq_self ((hMv.symm.mul_right hvw2).mul_right hMv.symm.inv_right)] at h
  exact h

end Chain

/-- Elements of a group named after twists along a row of tori with two holes. -/
structure TorusRow (G : Type*) where
  /-- The right tube of a torus. -/
  d : ℕ → G
  /-- The loop of a torus. -/
  b : ℕ → G
  /-- The left tube of a torus. -/
  e : ℕ → G
  /-- The tube joining a torus to the next. -/
  a : ℕ → G
  /-- The neck after a torus. -/
  z : ℕ → G
  /-- The left tube of the next torus with the torus moved behind. -/
  crossed : ℕ → G
  /-- The curve round a handle and its neighbouring sides. -/
  middle : ℕ → G

namespace TorusRow

variable (R : TorusRow G)

/-- The half twist of a torus. -/
def half (k : ℕ) : G := R.b k * (R.d k * R.e k) * R.b k * (R.e k * R.d k)

/-- The half twist of a torus whose tubes are the two joining curves. -/
def joinHalf (k : ℕ) : G := R.b k * (R.a (k - 1) * R.a k) * R.b k * (R.a k * R.a (k - 1))

/-- **The local relations.** -/
structure IsLocal (g : ℕ) : Prop where
  /-- On the first torus the tubes are one. -/
  e_one : R.e 1 = R.d 1
  /-- On the last torus the tubes are one. -/
  e_last : R.e g = R.d g
  /-- The first neck bounds a disc. -/
  z_zero : R.z 0 = 1
  /-- The last neck bounds a disc. -/
  z_last : R.z g = 1
  /-- Right tubes commute. -/
  d_d : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → Commute (R.d i) (R.d j)
  /-- Right and left tubes commute. -/
  d_e : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → Commute (R.d i) (R.e j)
  /-- A right tube and a joining tube. -/
  d_a : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j < g → Commute (R.d i) (R.a j)
  /-- A right tube and a neck. -/
  d_z : ∀ {i j}, 1 ≤ i → i ≤ g → j ≤ g → Commute (R.d i) (R.z j)
  /-- Left tubes commute. -/
  e_e : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → Commute (R.e i) (R.e j)
  /-- A left tube and a joining tube. -/
  e_a : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j < g → Commute (R.e i) (R.a j)
  /-- A left tube and a neck. -/
  e_z : ∀ {i j}, 1 ≤ i → i ≤ g → j ≤ g → Commute (R.e i) (R.z j)
  /-- Joining tubes commute. -/
  a_a : ∀ {i j}, 1 ≤ i → i < g → 1 ≤ j → j < g → Commute (R.a i) (R.a j)
  /-- A joining tube and a neck that it does not cross. -/
  a_z : ∀ {i j}, 1 ≤ i → i < g → j ≤ g → i ≠ j → Commute (R.a i) (R.z j)
  /-- Loops of different tori. -/
  b_b : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → i ≠ j → Commute (R.b i) (R.b j)
  /-- A loop and a right tube of another torus. -/
  b_d : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → i ≠ j → Commute (R.b i) (R.d j)
  /-- A loop and a left tube of another torus. -/
  b_e : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → i ≠ j → Commute (R.b i) (R.e j)
  /-- A loop and a joining tube that misses it. -/
  b_a : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j < g → i ≠ j → i ≠ j + 1 → Commute (R.b i) (R.a j)
  /-- A loop and a neck. -/
  b_z : ∀ {i j}, 1 ≤ i → i ≤ g → j ≤ g → Commute (R.b i) (R.z j)
  /-- A right tube crosses the loop. -/
  d_braid : ∀ {k}, 1 ≤ k → k ≤ g → Braids (R.d k) (R.b k)
  /-- A left tube crosses the loop. -/
  e_braid : ∀ {k}, 1 ≤ k → k ≤ g → Braids (R.e k) (R.b k)
  /-- A joining tube crosses the loop before it. -/
  a_braid : ∀ {k}, 1 ≤ k → k < g → Braids (R.a k) (R.b k)
  /-- A joining tube crosses the loop after it. -/
  a_braid' : ∀ {k}, 1 ≤ k → k < g → Braids (R.a k) (R.b (k + 1))
  /-- The half twist squares to the two necks. -/
  half_sq : ∀ {k}, 1 ≤ k → k ≤ g → R.half k * R.half k = R.z (k - 1) * R.z k
  /-- **The lantern** at a neck. -/
  lantern : ∀ {k}, 1 ≤ k → k < g → R.z k * R.a k * (R.half k * R.a k * (R.half k)⁻¹) =
    R.e k * R.d k * (R.d (k + 1) * R.e (k + 1))
  /-- The crossed tube and what it misses. -/
  crossed_commute : ∀ {k}, 1 ≤ k → k < g → Commute (R.crossed k) (R.e k) ∧
    Commute (R.crossed k) (R.a k) ∧ Commute (R.crossed k) (R.b k) ∧
      Commute (R.crossed k) (R.e (k + 1))
  /-- The crossed tube crosses the next loop. -/
  crossed_braid : ∀ {k}, 1 ≤ k → k < g → Braids (R.crossed k) (R.b (k + 1))
  /-- The chain relation of the left tube, the loop and the joining tube. -/
  crossed_chain : ∀ {k}, 1 ≤ k → k < g →
    (R.e k * R.b k * R.a k) ^ 4 = R.crossed k * R.e (k + 1)
  /-- The middle curve and what it misses. -/
  middle_commute : ∀ {k}, 2 ≤ k → k < g → Commute (R.middle k) (R.b k) ∧
    Commute (R.middle k) (R.e (k + 1)) ∧ Commute (R.middle k) (R.e (k - 1)) ∧
      Commute (R.middle k) (R.a (k - 1)) ∧ Commute (R.middle k) (R.a k)
  /-- The middle curve crosses the loop before it. -/
  middle_braid : ∀ {k}, 2 ≤ k → k < g → Braids (R.middle k) (R.b (k - 1))
  /-- The middle curve crosses the loop after it. -/
  middle_braid' : ∀ {k}, 2 ≤ k → k < g → Braids (R.middle k) (R.b (k + 1))
  /-- **The lantern** at a handle. -/
  middle_lantern : ∀ {k}, 2 ≤ k → k < g →
    R.e k * (R.joinHalf k * R.e k * (R.joinHalf k)⁻¹) * R.middle k =
      R.e (k + 1) * R.e (k - 1) * R.a (k - 1) * R.a k

/-- The twists along the handles. -/
def toHandleData : HandleData G where
  d := R.d
  b := R.b
  e := R.e
  a := R.a
  z := R.z
  zL k := (R.d k * R.b k) ^ 6
  s := R.middle
  γ k := R.half k * R.crossed k * (R.half k)⁻¹

namespace IsLocal

variable {R} {g : ℕ} (h : R.IsLocal g)
include h

omit h in
/-- An element commuting with the tubes and the loop commutes with the half twist. -/
theorem half_commute {k : ℕ} {x : G} (hd : Commute (R.d k) x) (hb : Commute (R.b k) x)
    (he : Commute (R.e k) x) : Commute (R.half k) x :=
  ((hb.mul_left (hd.mul_left he)).mul_left hb).mul_left (he.mul_left hd)

/-- The half twist keeps the loop, exchanges the tubes, and squares to the chain. -/
theorem half_spec {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ g) :
    Commute (R.half k) (R.b k) ∧ R.half k * R.e k * (R.half k)⁻¹ = R.d k ∧
      (R.d k * R.b k * R.e k) ^ 4 = R.z (k - 1) * R.z k := by
  obtain ⟨h1, -, h3, h4⟩ :=
    three_swap (h.d_braid hk hk') (h.e_braid hk hk').symm (h.d_e hk hk' hk hk')
  refine ⟨h1, conj_eq_of_mul_eq ?_, h4.symm.trans (h.half_sq hk hk')⟩
  show R.b k * (R.d k * R.e k) * R.b k * (R.e k * R.d k) * R.e k =
    R.d k * (R.b k * (R.d k * R.e k) * R.b k * (R.e k * R.d k))
  rw [mul_assoc _ _ (R.e k), ((Commute.refl (R.e k)).mul_left (h.d_e hk hk' hk hk')).eq,
    ← mul_assoc, h3, mul_assoc]

/-- The half twist carries the joining tube to the other side. -/
theorem half_conj_a {k : ℕ} (hk : 1 ≤ k) (hk' : k < g) :
    R.half k * R.a k * (R.half k)⁻¹ = R.toHandleData.skipSide k := by
  show _ = (R.a k)⁻¹ * (R.z k)⁻¹ * (R.e k * R.d k * (R.d (k + 1) * R.e (k + 1)))
  rw [← h.lantern hk hk']
  group

/-- The chain moved by the half twist. -/
theorem skipSide_chain {k : ℕ} (hk : 1 ≤ k) (hk' : k < g) :
    (R.d k * R.b k * R.toHandleData.skipSide k) ^ 4 =
      R.toHandleData.γ k * R.e (k + 1) := by
  obtain ⟨hb, he, -⟩ := h.half_spec hk hk'.le
  have he' : R.half k * R.e (k + 1) * (R.half k)⁻¹ = R.e (k + 1) :=
    conj_eq_self (half_commute (h.d_e hk hk'.le (by omega) (by omega))
      (h.b_e hk hk'.le (by omega) (by omega) (by omega))
      (h.e_e hk hk'.le (by omega) (by omega)))
  have := congrArg (MulAut.conj (R.half k)) (h.crossed_chain hk hk')
  simp only [map_pow, map_mul, MulAut.conj_apply, he, he', conj_eq_self hb,
    h.half_conj_a hk hk'] at this
  exact this

/-- The crossed tube carried by the half twist, and what it misses. -/
theorem γ_commute {k : ℕ} (hk : 1 ≤ k) (hk' : k < g) :
    Commute (R.toHandleData.γ k) (R.b k) ∧ Commute (R.toHandleData.γ k) (R.d k) ∧
      Commute (R.toHandleData.γ k) (R.toHandleData.zL k) ∧
        Commute (R.toHandleData.γ k) (R.e (k + 1)) := by
  obtain ⟨hb, he, -⟩ := h.half_spec hk hk'.le
  obtain ⟨c1, -, c3, c4⟩ := h.crossed_commute hk hk'
  have hγb : Commute (R.toHandleData.γ k) (R.b k) := by
    have := commute_conj c3 (R.half k)
    rwa [conj_eq_self hb] at this
  have hγd : Commute (R.toHandleData.γ k) (R.d k) := by
    have := commute_conj c1 (R.half k)
    rwa [he] at this
  refine ⟨hγb, hγd, (hγd.mul_right hγb).pow_right 6, ?_⟩
  have hH : Commute (R.half k) (R.e (k + 1)) :=
    half_commute (h.d_e hk hk'.le (by omega) (by omega))
      (h.b_e hk hk'.le (by omega) (by omega) (by omega))
      (h.e_e hk hk'.le (by omega) (by omega))
  exact (hH.mul_left c4).mul_left hH.inv_left

/-- The first boundary of a handle is the first neck. -/
theorem zL_one (hg : 1 ≤ g) : R.toHandleData.zL 1 = R.z 1 := by
  have hH := h.half_sq le_rfl hg
  rw [TorusRow.half, h.e_one, ← pair_pow_three (h.d_braid le_rfl hg), ← pow_add, h.z_zero,
    one_mul] at hH
  exact hH

/-- **The local relations give the relations of handle twists.** -/
theorem isClosedHandleTwists (hg : 1 ≤ g) : R.toHandleData.IsClosedHandleTwists g := by
  have bzL : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g →
      Commute (R.b i) ((R.d j * R.b j) ^ 6) := by
    intro i j hi hi' hj hj'
    rcases eq_or_ne i j with rfl | hij
    · rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add]
      exact (commute_pow_three (h.d_braid hi hi')).2.symm.mul_right
        (commute_pow_three (h.d_braid hi hi')).2.symm
    · exact ((h.b_d hi hi' hj hj' hij).mul_right (h.b_b hi hi' hj hj' hij)).pow_right 6
  refine
  { e_one := h.e_one
    z_zero := h.z_zero
    zL_one := h.zL_one hg
    pow_six := fun {k} _ _ => rfl
    d_d := h.d_d
    d_e := h.d_e
    d_a := h.d_a
    d_z := h.d_z
    d_zL := fun {k} hk hk' => ?_
    e_e := h.e_e
    e_a := h.e_a
    e_z := h.e_z
    e_zL := fun {k} hk hk' => ((h.d_e hk hk'.le (by omega) (by omega)).symm.mul_right
      (h.b_e hk hk'.le (by omega) (by omega) (by omega)).symm).pow_right 6
    a_a := h.a_a
    a_z := h.a_z
    b_b := h.b_b
    b_d := h.b_d
    b_e := h.b_e
    b_a := h.b_a
    b_z := h.b_z
    b_zL := bzL
    s_b := fun {k} hk hk' => (h.middle_commute hk hk').1
    s_planar := fun {k} hk hk' => (h.middle_commute hk hk').2
    γ_commute := fun {k} hk hk' => h.γ_commute hk hk'
    d_braid := h.d_braid
    e_braid := h.e_braid
    a_braid := h.a_braid
    a_braid' := h.a_braid'
    s_braid := h.middle_braid
    s_braid' := h.middle_braid'
    γ_braid := fun {k} hk hk' => ?_
    skipSide_braid := fun {k} hk hk' => ?_
    flipPrefix_braid := fun {k} hk hk' => ?_
    flipSkip_braid := fun {k} hk hk' => ?_
    outerPair_braid := fun {k} hk hk' => ?_
    e_last := h.e_last
    z_last := h.z_last }
  · show Commute (R.d k) ((R.d k * R.b k) ^ 6)
    rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add]
    exact (commute_pow_three (h.d_braid hk hk')).1.symm.mul_right
      (commute_pow_three (h.d_braid hk hk')).1.symm
  · have hH : Commute (R.half k) (R.b (k + 1)) :=
      half_commute (h.b_d (by omega) (by omega) hk hk'.le (by omega)).symm
        (h.b_b hk hk'.le (by omega) (by omega) (by omega))
        (h.b_e (by omega) (by omega) hk hk'.le (by omega)).symm
    have := (h.crossed_braid hk hk').conj (R.half k)
    rwa [conj_eq_self hH] at this
  · obtain ⟨hb, -, -⟩ := h.half_spec hk hk'.le
    have := (h.a_braid hk hk').conj (R.half k)
    rwa [conj_eq_self hb, h.half_conj_a hk hk'] at this
  · obtain ⟨-, -, hch⟩ := h.half_spec hk hk'
    exact braids_flip (h.d_braid hk hk') (h.e_braid hk hk') (h.d_e hk hk' hk hk')
      ((h.d_z hk hk' (by omega)).mul_right (h.d_z hk hk' hk')).symm
      ((h.b_z hk hk' (by omega)).mul_right (h.b_z hk hk' hk')).symm hch
  · obtain ⟨hb, he, -⟩ := h.half_spec hk hk'.le
    obtain ⟨hγb, hγd, -, -⟩ := h.γ_commute hk hk'
    have hR : Braids (R.toHandleData.skipSide k) (R.b k) := by
      have := (h.a_braid hk hk').conj (R.half k)
      rwa [conj_eq_self hb, h.half_conj_a hk hk'] at this
    have hdR : Commute (R.d k) (R.toHandleData.skipSide k) := by
      have := commute_conj (h.e_a hk hk'.le hk hk') (R.half k)
      rwa [he, h.half_conj_a hk hk'] at this
    exact braids_flip (h.d_braid hk hk'.le) hR hdR
      (hγd.mul_left (h.d_e hk hk'.le (by omega) (by omega)).symm)
      (hγb.mul_left (h.b_e hk hk'.le (by omega) (by omega) (by omega)).symm)
      (h.skipSide_chain hk hk')
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨hJb, -, -, -⟩ := three_swap (h.a_braid' (by omega) (by omega))
      (h.a_braid (k := m + 1) (by omega) (by omega)).symm
      (h.a_a (i := m) (j := m + 1) (by omega) (by omega) (by omega) (by omega))
    have hJb : Commute (R.joinHalf (m + 1)) (R.b (m + 1)) := hJb
    have hK : R.toHandleData.outerPair (m + 1) =
        R.joinHalf (m + 1) * R.e (m + 1) * (R.joinHalf (m + 1))⁻¹ := by
      show (R.e (m + 1))⁻¹ * (R.e (m + 1 + 1) * R.e (m + 1 - 1) * R.a (m + 1 - 1) *
        R.a (m + 1)) * (R.middle (m + 1))⁻¹ = _
      rw [← h.middle_lantern hk hk']
      group
    have := (h.e_braid (k := m + 1) (by omega) hk'.le).conj (R.joinHalf (m + 1))
    rwa [conj_eq_self hJb, ← hK] at this

end IsLocal

end TorusRow

end BordismPresentation
