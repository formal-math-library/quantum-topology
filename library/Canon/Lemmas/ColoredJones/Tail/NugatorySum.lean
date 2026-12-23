/-
The vertex sum at a crossing that is a curl of a part of the code.
-/
import Canon.Lemmas.ColoredJones.Tail.KinkSum
import Canon.Lemmas.ColoredJones.Tail.SmoothedSum

/-!
# The vertex sum at a nugatory crossing

Let `v` be a crossing with the over dart `(v, i)`, and let the arcs at `(v, i)` and `(v, i + 1)`
lead into a part that is a multiple of a single arc, or be one arc.  Then `v` is a curl: the vertex
sum is `η ^ (-4 N) A ^ (-N²)` times the sum with `v` replaced by its `A`-smoothing.

## Main results

* `Diagram.PD.sum_vertexWeight_eq_smoothedSum_of_loop`: the case of one arc.
* `Diagram.PD.sum_vertexWeight_eq_smoothedSum`: the case of a part.
-/

open Finset ColoredJones.Tail

namespace Diagram

namespace PD

variable {R : Type*} [CommRing R]

/-- The counts with `Y` at `a` and `N - Y` at `b`. -/
def setPair (D : PD) (N : ℕ) (m : D.Dart → ℤ) (a b : D.Dart) (Y : ℤ) : D.Dart → ℤ :=
  Function.update (Function.update m b ((N : ℤ) - Y)) a Y

/-- The indicator of the conditions of the `A`-smoothing at `v`, with the turns there. -/
noncomputable def smoothedLocal (D : PD) (η : Rˣ) (N : ℕ) (v : D.Crossing) (m : D.Dart → ℤ) : R :=
  if ∀ j : ZMod 4, m (D.smooth (fun _ => false) (v, j)) = N - m (v, j) then
    ((η ^ ∑ j : ZMod 4, D.cornerTurn (fun _ => false) (v, j) * ((N : ℤ) - m (v, j)) : Rˣ) : R)
  else 0

variable {D : PD} {η A : Rˣ} {φ : PowerSeries ℤ →+* R} {N : ℕ}

/-- The smoothed sum as a sum over all complementary counts. -/
theorem smoothedSum_eq (τ : D.Dart → ℤ) (v : D.Crossing) :
    D.smoothedSum η A φ N τ v = ∑ m ∈ D.arcValues N, ((η ^ ∑ d, τ d * m d : Rˣ) : R) *
      (D.smoothedLocal η N v m * ∏ c ∈ univ.erase v, D.localWeight η A φ N m c) := by
  rw [smoothedSum, smoothedValues, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [smoothedLocal]
  split_ifs
  · rw [zpow_add, Units.val_mul]
    ring
  · ring

/-- A crossing weight does not change when the crossing is turned by half a turn. -/
theorem crossingWeight_swap (η A : Rˣ) (φ : PowerSeries ℤ →+* R) (N : ℕ) (m₀ m₁ m₂ m₃ : ℤ) :
    crossingWeight η A φ N m₀ m₁ m₂ m₃ = crossingWeight η A φ N m₂ m₃ m₀ m₁ := by
  rw [crossingWeight, crossingWeight]
  ring_nf

/-- The weight of a crossing read from the dart after an over dart. -/
theorem localWeight_eq_of_isOver {v : D.Crossing} {i : ZMod 4} (hi : D.isOver (v, i) = true)
    (m : D.Dart → ℤ) :
    D.localWeight η A φ N m v = if ∑ j : ZMod 4, m (v, j) = 2 * N then
      crossingWeight η A φ N (m (v, i + 1)) (m (v, i + 2)) (m (v, i + 3)) (m (v, i)) else 0 := by
  rw [localWeight]
  refine if_congr Iff.rfl ?_ rfl
  have hu : D.isOver (v, i + 1) = false := by rw [D.isOver_rot, hi]; rfl
  rcases (D.isOver_underStart v (i + 1)).1 hu with e | e
  · rw [← e, show i + 1 + 1 = i + 2 by ring, show i + 1 + 2 = i + 3 by ring,
      show i + 1 + 3 = i from (by decide : ∀ i : ZMod 4, i + 1 + 3 = i) i]
  · have h₀ : D.underStart v = i + 3 := by
      clear hu hi
      revert e
      generalize D.underStart v = o
      revert i o
      decide
    rw [h₀, show i + 3 + 1 = i from (by decide : ∀ i : ZMod 4, i + 3 + 1 = i) i,
      show i + 3 + 2 = i + 1 from (by decide : ∀ i : ZMod 4, i + 3 + 2 = i + 1) i,
      show i + 3 + 3 = i + 2 from (by decide : ∀ i : ZMod 4, i + 3 + 3 = i + 2) i,
      crossingWeight_swap]

/-- The smoothing and the turns at a crossing, from an over dart. -/
theorem smoothedLocal_eq_of_isOver {v : D.Crossing} {i : ZMod 4} (hi : D.isOver (v, i) = true)
    (m : D.Dart → ℤ) :
    D.smoothedLocal η N v m =
      if m (v, i + 3) = N - m (v, i) ∧ m (v, i + 2) = N - m (v, i + 1) then
        ((η ^ (((N : ℤ) - m (v, i)) - ((N : ℤ) - m (v, i + 1)) + ((N : ℤ) - m (v, i + 2)) -
          ((N : ℤ) - m (v, i + 3))) : Rˣ) : R) else 0 := by
  have h₁ : D.isOver (v, i + 1) = false := by rw [D.isOver_rot, hi]; rfl
  have h₂ : D.isOver (v, i + 2) = true := by
    rw [show i + 2 = i + 1 + 1 by ring, D.isOver_rot, h₁]; rfl
  have h₃ : D.isOver (v, i + 3) = false := by
    rw [show i + 3 = i + 2 + 1 by ring, D.isOver_rot, h₂]; rfl
  have d₀ : i - 1 = i + 3 := (by decide : ∀ i : ZMod 4, i - 1 = i + 3) i
  have d₁ : i + 2 - 1 = i + 1 := by ring
  have d₃ : i + 3 + 1 = i := (by decide : ∀ i : ZMod 4, i + 3 + 1 = i) i
  have s₀ : D.smooth (fun _ => false) (v, i) = (v, i + 3) := by simp [smooth, hi, d₀]
  have s₁ : D.smooth (fun _ => false) (v, i + 1) = (v, i + 2) := by
    simp [smooth, h₁, add_assoc]
    rfl
  have s₂ : D.smooth (fun _ => false) (v, i + 2) = (v, i + 1) := by simp [smooth, h₂, d₁]
  have s₃ : D.smooth (fun _ => false) (v, i + 3) = (v, i) := by simp [smooth, h₃, d₃]
  rw [smoothedLocal]
  refine if_congr ⟨fun h => ?_, fun h j => ?_⟩ ?_ rfl
  · have e₀ := h i
    have e₁ := h (i + 1)
    rw [s₀] at e₀
    rw [s₁] at e₁
    exact ⟨e₀, e₁⟩
  · obtain rfl | rfl | rfl | rfl : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 :=
      (by decide : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3) i j
    · rw [s₀]; exact h.1
    · rw [s₁]; exact h.2
    · rw [s₂, h.2]; ring
    · rw [s₃, h.1]; ring
  · rw [sum_crossing _ i]
    simp [cornerTurn, hi, h₁, h₂, h₃]
    ring_nf

/-- Setting a pair puts the given count on its first dart. -/
theorem setPair_apply_left (m : D.Dart → ℤ) (a b : D.Dart) (Y : ℤ) :
    D.setPair N m a b Y a = Y := by
  rw [setPair, Function.update_self]

/-- Setting a pair puts the complementary count on its second dart. -/
theorem setPair_apply_right (m : D.Dart → ℤ) {a b : D.Dart} (hab : a ≠ b) (Y : ℤ) :
    D.setPair N m a b Y b = N - Y := by
  rw [setPair, Function.update_of_ne hab.symm, Function.update_self]

/-- Setting a pair keeps the counts of all other darts. -/
theorem setPair_apply_of_ne (m : D.Dart → ℤ) {a b y : D.Dart} (ha : y ≠ a) (hb : y ≠ b) (Y : ℤ) :
    D.setPair N m a b Y y = m y := by
  rw [setPair, Function.update_of_ne ha, Function.update_of_ne hb]

/-- Setting a pair twice keeps only the last value. -/
theorem setPair_setPair (m : D.Dart → ℤ) (a b : D.Dart) (Y Y' : ℤ) :
    D.setPair N (D.setPair N m a b Y) a b Y' = D.setPair N m a b Y' := by
  funext y
  simp only [setPair, Function.update_apply]
  split_ifs <;> rfl

/-- Summing over the count of a pair: the curl against the smoothing. -/
theorem sum_pair_localWeight (hη : (η : R) ^ 4 = -(A : R) ^ 2)
    (hq : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R)) {v : D.Crossing} {i : ZMod 4}
    (hi : D.isOver (v, i) = true) (z : D.Dart → ℤ)
    (hz : 0 ≤ z (v, i + 3) ∧ z (v, i + 3) ≤ N) :
    ∑ Y ∈ Icc (0 : ℤ) N, ((η ^ (3 * (2 * Y - N)) : Rˣ) : R) *
        D.localWeight η A φ N (D.setPair N z (v, i) (v, i + 1) Y) v =
      ((η ^ (-4 * (N : ℤ)) * A ^ (-((N : ℤ) ^ 2)) : Rˣ) : R) *
        ∑ Y ∈ Icc (0 : ℤ) N, ((η ^ (3 * (2 * Y - N)) : Rˣ) : R) *
          D.smoothedLocal η N v (D.setPair N z (v, i) (v, i + 1) Y) := by
  have hne : ((v, i) : D.Dart) ≠ (v, i + 1) := fun e =>
    (by decide : ∀ i : ZMod 4, i ≠ i + 1) i (congrArg Prod.snd e)
  have n₂ : ∀ Y, D.setPair N z (v, i) (v, i + 1) Y (v, i + 2) = z (v, i + 2) := fun Y =>
    setPair_apply_of_ne _ (fun e => (by decide : ∀ i : ZMod 4, i + 2 ≠ i) i (congrArg Prod.snd e))
      (fun e => (by decide : ∀ i : ZMod 4, i + 2 ≠ i + 1) i (congrArg Prod.snd e)) Y
  have n₃ : ∀ Y, D.setPair N z (v, i) (v, i + 1) Y (v, i + 3) = z (v, i + 3) := fun Y =>
    setPair_apply_of_ne _ (fun e => (by decide : ∀ i : ZMod 4, i + 3 ≠ i) i (congrArg Prod.snd e))
      (fun e => (by decide : ∀ i : ZMod 4, i + 3 ≠ i + 1) i (congrArg Prod.snd e)) Y
  set X := z (v, i + 3) with hX
  simp only [localWeight_eq_of_isOver hi, smoothedLocal_eq_of_isOver hi,
    sum_crossing _ i, setPair_apply_left, setPair_apply_right _ hne, n₂, n₃]
  by_cases hp : z (v, i + 2) = N - X
  swap
  · rw [sum_eq_zero fun Y _ => ?_, sum_eq_zero fun Y _ => ?_, mul_zero]
    · rw [if_neg fun h => hp (by linarith [h.1, h.2]), mul_zero]
    · rw [if_neg fun h => hp (by linarith), mul_zero]
  have hL : ∀ Y : ℤ, Y + ((N : ℤ) - Y) + ((N : ℤ) - X) + X = 2 * N := fun Y => by ring
  simp only [hp, hL, if_true]
  change kinkSum η A φ N X = _
  rw [kinkSum_eq hη hq hz.1 hz.2, sum_eq_single ((N : ℤ) - X)
    (fun Y _ hY => by rw [if_neg fun h => hY (by linarith [h.1]), mul_zero])
    (fun h => absurd (mem_Icc.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩) h),
    if_pos ⟨by ring, by ring⟩, ← Units.val_mul, ← Units.val_mul,
    mul_right_comm (η ^ (-4 * (N : ℤ))), ← zpow_add, ← zpow_add]
  congr 3
  ring

/-- A family of counts closed under changing a complementary pair. -/
theorem sum_eq_sum_setPair {M : Type*} [AddCommMonoid M] (U : Finset (D.Dart → ℤ))
    {a b : D.Dart} (hab : a ≠ b)
    (hU : ∀ m ∈ U, (0 ≤ m a ∧ m a ≤ N) ∧ m b = N - m a ∧
      ∀ Y ∈ Icc (0 : ℤ) N, D.setPair N m a b Y ∈ U)
    (f : (D.Dart → ℤ) → M) :
    ∑ m ∈ U, f m =
      ∑ z ∈ U.filter (fun m => m a = 0), ∑ Y ∈ Icc (0 : ℤ) N, f (D.setPair N z a b Y) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun p => D.setPair N p.1 a b p.2) (fun m => (D.setPair N m a b 0, m a))
    (fun p hp => ?_) (fun m hm => ?_) (fun p hp => ?_) (fun m hm => ?_) fun _ _ => rfl
  · simp only [mem_product, mem_filter] at hp ⊢
    exact (hU _ hp.1.1).2.2 _ hp.2
  · simp only [mem_product, mem_filter] at hm ⊢
    exact ⟨⟨(hU _ hm).2.2 _ (by simp), setPair_apply_left _ _ _ _⟩, mem_Icc.2 (hU _ hm).1⟩
  · simp only [mem_product, mem_filter] at hp
    obtain ⟨⟨hpU, hpa⟩, -⟩ := hp
    have hb := (hU _ hpU).2.1
    rw [hpa, sub_zero] at hb
    rw [setPair_setPair, setPair_apply_left]
    refine Prod.ext (funext fun y => ?_) rfl
    dsimp only
    by_cases h₁ : y = a
    · subst h₁
      rw [setPair_apply_left, hpa]
    by_cases h₂ : y = b
    · subst h₂
      rw [setPair_apply_right _ hab, hb]
      ring
    rw [setPair_apply_of_ne _ h₁ h₂]
  · rw [setPair_setPair]
    funext y
    by_cases h₁ : y = a
    · subst h₁
      rw [setPair_apply_left]
    by_cases h₂ : y = b
    · subst h₂
      rw [setPair_apply_right _ hab, (hU _ hm).2.1]
    rw [setPair_apply_of_ne _ h₁ h₂]

/-- The comparison on a family of counts with weights that do not see the pair. -/
theorem sum_localWeight_eq_sum_smoothedLocal (hη : (η : R) ^ 4 = -(A : R) ^ 2)
    (hq : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R)) {v : D.Crossing} {i : ZMod 4}
    (hi : D.isOver (v, i) = true) (U : Finset (D.Dart → ℤ))
    (hU : ∀ m ∈ U, (∀ d, 0 ≤ m d ∧ m d ≤ N) ∧ m (v, i + 1) = N - m (v, i) ∧
      ∀ Y ∈ Icc (0 : ℤ) N, D.setPair N m (v, i) (v, i + 1) Y ∈ U)
    (g : (D.Dart → ℤ) → R)
    (hg : ∀ m Y, g (D.setPair N m (v, i) (v, i + 1) Y) = g m) :
    ∑ m ∈ U, g m * (((η ^ (3 * (2 * m (v, i) - N)) : Rˣ) : R) * D.localWeight η A φ N m v) =
      ((η ^ (-4 * (N : ℤ)) * A ^ (-((N : ℤ) ^ 2)) : Rˣ) : R) *
        ∑ m ∈ U, g m * (((η ^ (3 * (2 * m (v, i) - N)) : Rˣ) : R) *
          D.smoothedLocal η N v m) := by
  have hne : ((v, i) : D.Dart) ≠ (v, i + 1) := fun e =>
    (by decide : ∀ i : ZMod 4, i ≠ i + 1) i (congrArg Prod.snd e)
  have hU' : ∀ m ∈ U, (0 ≤ m (v, i) ∧ m (v, i) ≤ N) ∧ m (v, i + 1) = N - m (v, i) ∧
      ∀ Y ∈ Icc (0 : ℤ) N, D.setPair N m (v, i) (v, i + 1) Y ∈ U := fun m hm =>
    ⟨(hU m hm).1 _, (hU m hm).2⟩
  rw [sum_eq_sum_setPair (N := N) U hne hU', sum_eq_sum_setPair (N := N) U hne hU', mul_sum]
  refine sum_congr rfl fun z hz => ?_
  simp only [hg, setPair_apply_left, ← mul_sum]
  rw [sum_pair_localWeight hη hq hi z ((hU z (mem_filter.1 hz).1).1 _)]
  ring

/-- **A curl.** -/
theorem sum_vertexWeight_eq_smoothedSum_of_loop (hη : (η : R) ^ 4 = -(A : R) ^ 2)
    (hq : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R)) {τ : D.Dart → ℤ} {v : D.Crossing}
    {i : ZMod 4} (hi : D.isOver (v, i) = true) (he : D.edge (v, i) = (v, i + 1))
    (h3 : τ (v, i) = 3) (hodd : ∀ d, τ (D.edge d) = -τ d) :
    ∑ m ∈ D.vertexStates N, D.vertexWeight η A φ τ N m =
      ((η ^ (-4 * (N : ℤ)) * A ^ (-((N : ℤ) ^ 2)) : Rˣ) : R) * D.smoothedSum η A φ N τ v := by
  set a : D.Dart := (v, i)
  set b : D.Dart := (v, i + 1)
  have hab : a ≠ b := he ▸ (D.edge_ne a).symm
  have hb : D.edge b = a := by rw [← he, D.edge_edge]
  have hτb : τ b = -3 := by rw [← he, hodd, h3]
  set g : (D.Dart → ℤ) → R := fun m =>
    ((η ^ ∑ d ∈ (univ.erase a).erase b, τ d * m d : Rˣ) : R) *
      ∏ c ∈ univ.erase v, D.localWeight η A φ N m c
  have hU : ∀ m ∈ D.arcValues N, (∀ d, 0 ≤ m d ∧ m d ≤ N) ∧ m b = N - m a ∧
      ∀ Y ∈ Icc (0 : ℤ) N, D.setPair N m a b Y ∈ D.arcValues N := by
    intro m hm
    simp only [arcValues, mem_filter, Fintype.mem_piFinset, mem_Icc] at hm ⊢
    refine ⟨hm.1, he ▸ hm.2 a, fun Y hY => ⟨fun d => ?_, fun d => ?_⟩⟩
    · simp only [setPair, Function.update_apply]
      have := hm.1 d
      split_ifs <;> omega
    · by_cases h₁ : d = a
      · subst h₁
        rw [he, setPair_apply_right _ hab, setPair_apply_left]
      by_cases h₂ : d = b
      · subst h₂
        rw [hb, setPair_apply_right _ hab, setPair_apply_left]
        ring
      rw [setPair_apply_of_ne _ (fun e => h₂ (by rw [← he, ← e, D.edge_edge]))
        (fun e => h₁ (by rw [← hb, ← e, D.edge_edge])), setPair_apply_of_ne _ h₁ h₂]
      exact hm.2 d
  have hg : ∀ m Y, g (D.setPair N m a b Y) = g m := by
    intro m Y
    simp only [g]
    congr 1
    · refine congrArg (fun k : ℤ => ((η ^ k : Rˣ) : R)) (sum_congr rfl fun d hd => ?_)
      simp only [mem_erase] at hd
      rw [setPair_apply_of_ne _ hd.2.1 hd.1]
    · refine prod_congr rfl fun c hc => ?_
      have hcv : c ≠ v := (mem_erase.1 hc).1
      have e : ∀ j, D.setPair N m a b Y (c, j) = m (c, j) := fun j =>
        setPair_apply_of_ne _ (fun q => hcv (congrArg Prod.fst q))
          (fun q => hcv (congrArg Prod.fst q)) Y
      simp only [localWeight, e]
  have hsplit : ∀ m ∈ D.arcValues N, ∀ K : R,
      ((η ^ ∑ d, τ d * m d : Rˣ) : R) * (K * ∏ c ∈ univ.erase v, D.localWeight η A φ N m c) =
        g m * (((η ^ (3 * (2 * m a - N)) : Rˣ) : R) * K) := by
    intro m hm K
    have hsum : ∑ d, τ d * m d =
        (∑ d ∈ (univ.erase a).erase b, τ d * m d) + 3 * (2 * m a - N) := by
      rw [← sum_erase_add _ _ (mem_univ a),
        ← sum_erase_add _ _ (mem_erase.2 ⟨hab.symm, mem_univ b⟩), h3, hτb, (hU m hm).2.1]
      ring
    rw [hsum, zpow_add, Units.val_mul]
    simp only [g]
    ring
  rw [sum_vertexWeight_eq_sum_prod, smoothedSum_eq]
  rw [sum_congr rfl fun m hm => by rw [← mul_prod_erase _ _ (mem_univ v), hsplit m hm],
    sum_congr (s₁ := D.arcValues N) rfl fun m hm => hsplit m hm (D.smoothedLocal η N v m)]
  exact sum_localWeight_eq_sum_smoothedLocal hη hq hi _ hU g hg

/-- **A curl of a part.** -/
theorem sum_vertexWeight_eq_smoothedSum (hη : (η : R) ^ 4 = -(A : R) ^ 2)
    (hq : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R)) {τ : D.Dart → ℤ} {v : D.Crossing}
    {i : ZMod 4} (hi : D.isOver (v, i) = true) {L : Finset D.Crossing} (hvL : v ∉ L)
    {u w : D.Dart} (h : D.IsTwoEnded L u w) (hu : D.edge (v, i + 1) = u) (hw : D.edge (v, i) = w)
    (hodd : ∀ d, τ (D.edge d) = -τ d)
    (hP : (partState h η A φ N (D.partTurn τ u w)).Contractible η A N (Sum.inr false)
      (Sum.inr true) (3 + τ w - τ u)) :
    ∑ m ∈ D.vertexStates N, D.vertexWeight η A φ τ N m =
      ((η ^ (-4 * (N : ℤ)) * A ^ (-((N : ℤ) ^ 2)) : Rˣ) : R) * D.smoothedSum η A φ N τ v := by
  classical
  set a : D.Dart := (v, i)
  set b : D.Dart := (v, i + 1)
  have hab : a ≠ b := fun e =>
    (by decide : ∀ i : ZMod 4, i ≠ i + 1) i (congrArg Prod.snd e)
  have hau : D.edge u = b := by rw [← hu, D.edge_edge]
  have haw : D.edge w = a := by rw [← hw, D.edge_edge]
  have hτb : τ b = -τ u := by rw [← hau, hodd]
  have hτa : τ a = -τ w := by rw [← haw, hodd]
  have heu : (D.edge u).1 ∉ L := by rw [hau]; exact hvL
  have hew : (D.edge w).1 ∉ L := by rw [haw]; exact hvL
  set U : Finset (D.Dart → ℤ) := (Icc (0 : ℤ) N).biUnion fun x => D.outsideValues L N u w x
  set rest : (D.Dart → ℤ) → R := fun m => ∏ c ∈ (univ \ L).erase v, D.localWeight η A φ N m c
  set g : (D.Dart → ℤ) → R := fun m =>
    ((η ^ ∑ d ∈ (((univ : Finset D.Dart).filter fun d => d.1 ∉ L).erase a).erase b,
      τ d * m d : Rˣ) : R) * rest m
  have hout : ∀ x, ∀ m ∈ D.outsideValues L N u w x, m b = x ∧ m a = N - x := by
    intro x m hm
    obtain ⟨-, -, -, h₁, h₂⟩ := mem_filter.1 hm
    exact ⟨hau ▸ h₁ heu, haw ▸ h₂ hew⟩
  have hU : ∀ m ∈ U, (∀ d, 0 ≤ m d ∧ m d ≤ N) ∧ m b = N - m a ∧
      ∀ Y ∈ Icc (0 : ℤ) N, D.setPair N m a b Y ∈ U := by
    intro m hm
    obtain ⟨x, hx, hm⟩ := mem_biUnion.1 hm
    obtain ⟨h₁, h₂⟩ := hout x m hm
    simp only [outsideValues, mem_filter, Fintype.mem_piFinset, mem_Icc] at hm hx
    obtain ⟨hr, hL, hc, -, -⟩ := hm
    refine ⟨hr, by omega, fun Y hY => mem_biUnion.2 ⟨N - Y, ?_, ?_⟩⟩
    · simp only [mem_Icc] at hY ⊢
      omega
    simp only [mem_Icc] at hY
    simp only [outsideValues, mem_filter, Fintype.mem_piFinset, mem_Icc]
    refine ⟨fun d => ?_, fun d hd => ?_, fun d hd he => ?_, fun _ => ?_, fun _ => ?_⟩
    · simp only [setPair, Function.update_apply]
      have := hr d
      split_ifs <;> omega
    · rw [setPair_apply_of_ne _ (fun e : d = a => hvL (by rw [e] at hd; exact hd))
        (fun e : d = b => hvL (by rw [e] at hd; exact hd))]
      exact hL d hd
    · have d₁ : d ≠ a := fun e : d = a => he (by rw [e, hw]; exact h.mem_right)
      have d₂ : d ≠ b := fun e : d = b => he (by rw [e, hu]; exact h.mem_left)
      have d₃ : D.edge d ≠ a := fun e => hd (by
        rw [← D.edge_edge d, e, hw]
        exact h.mem_right)
      have d₄ : D.edge d ≠ b := fun e => hd (by
        rw [← D.edge_edge d, e, hu]
        exact h.mem_left)
      rw [setPair_apply_of_ne _ d₁ d₂, setPair_apply_of_ne _ d₃ d₄]
      exact hc d hd he
    · rw [hau, setPair_apply_right _ hab]
    · rw [haw, setPair_apply_left]
      ring
  have hg : ∀ m Y, g (D.setPair N m a b Y) = g m := by
    intro m Y
    simp only [g]
    congr 1
    · refine congrArg (fun k : ℤ => ((η ^ k : Rˣ) : R)) (sum_congr rfl fun d hd => ?_)
      simp only [mem_erase] at hd
      rw [setPair_apply_of_ne _ hd.2.1 hd.1]
    · refine prod_congr rfl fun c hc => ?_
      have hcv : c ≠ v := (mem_erase.1 hc).1
      have e : ∀ j, D.setPair N m a b Y (c, j) = m (c, j) := fun j =>
        setPair_apply_of_ne _ (fun q => hcv (congrArg Prod.fst q))
          (fun q => hcv (congrArg Prod.fst q)) Y
      simp only [localWeight, e]
  set P₀ : R := partSum h η A φ N (D.partTurn τ u w) 0
  set C₀ : R := ((η ^ ((N : ℤ) * (τ u - τ w) - 3 * N) : Rˣ) : R) * P₀
  -- both sums, glued along the part
  have key : ∀ (K F : (D.Dart → ℤ) → R), (∀ m, F m = K m * rest m) →
      ∑ x ∈ Icc (0 : ℤ) N, ((η ^ (τ u * ((N : ℤ) - x) + τ w * x) : Rˣ) : R) *
          partSum h η A φ N (D.partTurn τ u w) x *
            ∑ m ∈ D.outsideValues L N u w x,
              ((η ^ ∑ d with d.1 ∉ L, τ d * m d : Rˣ) : R) * F m =
        C₀ * ∑ m ∈ U, g m * (((η ^ (3 * (2 * m a - N)) : Rˣ) : R) * K m) := by
    intro K F hF
    rw [mul_sum, sum_biUnion]
    swap
    · intro x _ y _ hxy
      rw [Function.onFun, disjoint_left]
      exact fun m hx hy => hxy ((hout x m hx).1.symm.trans (hout y m hy).1)
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat, by simp at hx; omega⟩
    rw [partSum_eq h φ N _ hη hq hP (by simp at hx; omega), mul_sum]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨h₁, h₂⟩ := hout _ m hm
    have ha : a ∈ (univ : Finset D.Dart).filter fun d => d.1 ∉ L := by simp [a, hvL]
    have hb : b ∈ ((univ : Finset D.Dart).filter fun d => d.1 ∉ L).erase a :=
      mem_erase.2 ⟨hab.symm, by simp [b, hvL]⟩
    rw [← sum_erase_add _ _ ha, ← sum_erase_add _ _ hb, hF, hτa, hτb, h₁, h₂]
    simp only [g, C₀, P₀]
    have e : ∀ s : ℤ, η ^ (τ u * ((N : ℤ) - k) + τ w * k) * η ^ (-2 * (3 + τ w - τ u) * k) *
        η ^ (s + -τ u * k + -τ w * ((N : ℤ) - k)) =
        η ^ ((N : ℤ) * (τ u - τ w) - 3 * N) * η ^ s * η ^ (3 * (2 * ((N : ℤ) - k) - N)) := by
      intro s
      simp only [← zpow_add]
      congr 1
      ring
    have e' := congrArg (fun t : Rˣ => (t : R))
      (e (∑ d ∈ (((univ : Finset D.Dart).filter fun d => d.1 ∉ L).erase a).erase b, τ d * m d))
    simp only [Units.val_mul] at e'
    linear_combination (partSum h η A φ N (D.partTurn τ u w) 0 * K m * rest m) * e'
  have hv : v ∈ univ \ L := mem_sdiff.2 ⟨mem_univ v, hvL⟩
  have e₁ : ∑ m ∈ D.vertexStates N, D.vertexWeight η A φ τ N m =
      C₀ * ∑ m ∈ U, g m * (((η ^ (3 * (2 * m a - N)) : Rˣ) : R) *
        D.localWeight η A φ N m v) := by
    rw [sum_vertexWeight_eq_sum_partSum η A φ h τ N]
    simp only [restSum]
    exact key _ (fun m => ∏ c ∈ univ \ L, D.localWeight η A φ N m c) fun m =>
      (mul_prod_erase _ _ hv).symm
  have e₂ : D.smoothedSum η A φ N τ v =
      C₀ * ∑ m ∈ U, g m * (((η ^ (3 * (2 * m a - N)) : Rˣ) : R) * D.smoothedLocal η N v m) := by
    rw [smoothedSum_eq, ← key _ (fun m => D.smoothedLocal η N v m * rest m) fun m => rfl,
      ← sum_arcValues_eq_sum_partSum η A φ h τ N fun m => D.smoothedLocal η N v m * rest m]
    refine sum_congr rfl fun m _ => ?_
    congr 1
    have hsm : D.smoothedLocal η N v (fun d : D.Dart => if d.1 ∈ L then 0 else m d) =
        (D.smoothedLocal η N v m : R) := by
      have hs : ∀ j, (D.smooth (fun _ => false) (v, j)).1 = v := fun j => by
        rw [smooth]; split_ifs <;> rfl
      simp [smoothedLocal, hvL, hs]
    have hr : rest (fun d => if d.1 ∈ L then 0 else m d) = rest m := by
      refine prod_congr rfl fun c hc => ?_
      simp [localWeight, (mem_sdiff.1 (mem_of_mem_erase hc)).2]
    rw [hsm, hr]
    have hu' : (univ : Finset D.Crossing).erase v = L ∪ (univ \ L).erase v := by
      ext c
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_sdiff, true_and]
      constructor
      · intro hc
        exact (em (c ∈ L)).imp id fun q => ⟨hc, q⟩
      · rintro (hc | ⟨hc, -⟩)
        · exact fun q => hvL (q ▸ hc)
        · exact hc
    rw [hu', prod_union (disjoint_left.2 fun c hc hc' =>
      (mem_sdiff.1 (mem_of_mem_erase hc')).2 hc)]
    ring
  rw [e₁, e₂, sum_localWeight_eq_sum_smoothedLocal hη hq hi U hU g hg]
  ring

end PD

end Diagram
