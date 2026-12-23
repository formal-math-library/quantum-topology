/-
Regions of a planar code for a flat connection on its edges.
-/
import Canon.Other.Proofs.Lemmas.Knot.SmoothingPlanar

/-!
# Regions of planar codes with values in a group

A connection on a code gives every slot an element of a group, inverse elements at the two ends
of an edge, with trivial product round each crossing.  On a planar code every such connection
comes from a function of the regions: the value at a slot is the quotient of the values on its
two sides.  For commutative groups this is the potential of a circulation; in general it is
proved by joining the crossings along edges one by one and then going round the faces.

## Main results

* `Canon.UnorientedDiagram.IsPlanar.exists_region`
-/

namespace Canon.UnorientedDiagram

open Relation

variable (D : UnorientedDiagram)

/-- The slot clockwise before a given one at the same crossing. -/
def prevSlot (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 := (x.1, x.2 - 1)

theorem prevSlot_turn (x : Fin D.numCrossings × Fin 4) : D.prevSlot (D.turn x) = x := by
  simp [prevSlot, turn]

theorem turn_prevSlot (x : Fin D.numCrossings × Fin 4) : D.turn (D.prevSlot x) = x := by
  simp [prevSlot, turn]

/-- Two crossings are joined along a set of edges, each given by one of its slots. -/
def Joined (T : Finset (Fin D.numCrossings × Fin 4)) :
    Fin D.numCrossings → Fin D.numCrossings → Prop :=
  EqvGen fun a b => ∃ x ∈ T, x.1 = a ∧ (D.edge x).1 = b

variable {D} {G : Type*} [Group G]

theorem Joined.mono {T T' : Finset (Fin D.numCrossings × Fin 4)} (hT : T ⊆ T')
    {a b : Fin D.numCrossings} (h : D.Joined T a b) : D.Joined T' a b :=
  EqvGen.mono (fun _ _ ⟨x, hx, h'⟩ => ⟨x, hT hx, h'⟩) _ _ h

/-- A chain of edges inside a set `T` that flows from one crossing to another when these are
joined along `T`. -/
theorem Joined.exists_flow {T : Finset (Fin D.numCrossings × Fin 4)}
    {a b : Fin D.numCrossings} (h : D.Joined T a b) :
    ∃ z : Fin D.numCrossings × Fin 4 → ℝ, (∀ x, z (D.edge x) = -z x) ∧
      (∀ x, z x ≠ 0 → x ∈ T ∨ D.edge x ∈ T) ∧
      ∀ c, ∑ s, z (c, s) = (if c = a then 1 else 0) - (if c = b then 1 else 0) := by
  classical
  induction h with
  | rel a b hab =>
    obtain ⟨x, hx, ha, hb⟩ := hab
    refine ⟨fun y => (if y = x then 1 else 0) - (if y = D.edge x then 1 else 0),
      fun y => ?_, fun y hy => ?_, fun c => ?_⟩
    · have h₁ : D.edge y = x ↔ y = D.edge x :=
        ⟨fun e => by rw [← e, D.edge_edge], fun e => by rw [e, D.edge_edge]⟩
      have h₂ : D.edge y = D.edge x ↔ y = x := D.edge.injective.eq_iff
      simp only [h₁, h₂]
      ring
    · by_cases h₁ : y = x
      · exact .inl (h₁ ▸ hx)
      · by_cases h₂ : y = D.edge x
        · exact .inr (by rw [h₂, D.edge_edge]; exact hx)
        · simp [h₁, h₂] at hy
    · have key : ∀ u : Fin D.numCrossings × Fin 4,
          ∑ s, (if (c, s) = u then (1 : ℝ) else 0) = if c = u.1 then 1 else 0 := by
        rintro ⟨d, t⟩
        by_cases hc : c = d <;> simp [hc, Prod.ext_iff]
      rw [Finset.sum_sub_distrib, key, key, ha, hb]
  | refl a => exact ⟨0, by simp, by simp, by simp⟩
  | symm a b _ ih =>
    obtain ⟨z, h₁, h₂, h₃⟩ := ih
    refine ⟨-z, fun x => by simp [h₁ x], fun x hx => h₂ x (by simpa using hx), fun c => ?_⟩
    have := h₃ c
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    linarith
  | trans a b c _ _ ih ih' =>
    obtain ⟨z, h₁, h₂, h₃⟩ := ih
    obtain ⟨w, k₁, k₂, k₃⟩ := ih'
    refine ⟨z + w, fun x => by simp [h₁ x, k₁ x]; ring, fun x hx => ?_, fun d => ?_⟩
    · by_cases hz : z x = 0
      · exact k₂ x (by simpa [hz] using hx)
      · exact h₂ x hz
    · have := h₃ d
      have := k₃ d
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      linarith

/-- Frames at the crossings can be chosen to fit along a set of edges that joins every two
crossings that are joined at all. -/
theorem exists_frame (h : Fin D.numCrossings × Fin 4 → G)
    (S : Finset (Fin D.numCrossings × Fin 4)) :
    ∃ (T : Finset (Fin D.numCrossings × Fin 4)) (a : Fin D.numCrossings → G),
      (∀ x ∈ T, a (D.edge x).1 = a x.1 * h x) ∧ ∀ x ∈ S, D.Joined T x.1 (D.edge x).1 := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨∅, 1, by simp, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨T, a, hT, hS⟩ := ih
    by_cases hj : D.Joined T x.1 (D.edge x).1
    · refine ⟨T, a, hT, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hj
      · exact hS y hy
    · set m : G := a x.1 * h x * (a (D.edge x).1)⁻¹
      refine ⟨insert x T, fun c => if D.Joined T (D.edge x).1 c then m * a c else a c,
        fun y hy => ?_, fun y hy => ?_⟩
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · have h₁ : ¬ D.Joined T (D.edge y).1 y.1 := fun e => hj (.symm _ _ e)
          have h₂ : D.Joined T (D.edge y).1 (D.edge y).1 := .refl _
          simp only [h₁, h₂, if_true, if_false, m, inv_mul_cancel_right]
        · have e : D.Joined T y.1 (D.edge y).1 := .rel _ _ ⟨y, hy, rfl, rfl⟩
          by_cases h₁ : D.Joined T (D.edge x).1 y.1
          · have h₂ : D.Joined T (D.edge x).1 (D.edge y).1 := .trans _ _ _ h₁ e
            simp only [h₁, h₂, if_true, hT y hy, mul_assoc]
          · have h₂ : ¬ D.Joined T (D.edge x).1 (D.edge y).1 :=
              fun k => h₁ (.trans _ _ _ k (.symm _ _ e))
            simp only [h₁, h₂, if_false, hT y hy]
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · exact .rel _ _ ⟨y, Finset.mem_insert_self _ _, rfl, rfl⟩
        · exact (hS y hy).mono (Finset.subset_insert _ _)

/-- Going once round an orbit of a permutation, a function that changes at one step at most does
not change at all. -/
theorem apply_eq_of_forall_other {α β : Type*} [Finite α] (f : Equiv.Perm α) (Ψ : α → β) (x : α)
    (h : ∀ y, f.SameCycle x y → y ≠ x → Ψ (f y) = Ψ y) : Ψ (f x) = Ψ x := by
  classical
  obtain ⟨n, hn, hfix⟩ : ∃ n, 0 < n ∧ (f ^ n) x = x :=
    ⟨orderOf f, orderOf_pos f, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
  have hex : ∃ n, 0 < n ∧ (f ^ n) x = x := ⟨n, hn, hfix⟩
  obtain ⟨hm, hmx⟩ := Nat.find_spec hex
  have key : ∀ k, k < Nat.find hex → Ψ ((f ^ (k + 1)) x) = Ψ (f x) := by
    intro k
    induction k with
    | zero => intro _; rw [pow_one]
    | succ k ih =>
      intro hk
      have hne : (f ^ (k + 1)) x ≠ x := fun e =>
        Nat.find_min hex hk ⟨k.succ_pos, e⟩
      have hs : f.SameCycle x ((f ^ (k + 1)) x) := ⟨(k + 1 : ℕ), by rw [zpow_natCast]⟩
      rw [pow_succ', Equiv.Perm.mul_apply, h _ hs hne]
      exact ih (k.lt_succ_self.trans hk)
  have h' := key (Nat.find hex - 1) (by omega)
  rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega, hmx] at h'
  exact h'.symm

/-- Following an edge and then turning, as a permutation of the slots. -/
noncomputable def facePerm (D : UnorientedDiagram) :
    Equiv.Perm (Fin D.numCrossings × Fin 4) :=
  D.edge.trans (Equiv.ofBijective D.turn ⟨fun a b h => by
      simpa [prevSlot_turn] using congrArg D.prevSlot h,
    fun a => ⟨D.prevSlot a, D.turn_prevSlot a⟩⟩)

theorem facePerm_apply (D : UnorientedDiagram) (x : Fin D.numCrossings × Fin 4) :
    D.facePerm x = D.turn (D.edge x) := rfl

/-- A function constant along faces is constant on the cycles of `facePerm`. -/
theorem eq_of_sameCycle_facePerm {β : Type*} {ψ : Fin D.numCrossings × Fin 4 → β}
    (hψ : ∀ x, ψ (D.turn (D.edge x)) = ψ x) {x y : Fin D.numCrossings × Fin 4}
    (h : D.facePerm.SameCycle x y) : ψ y = ψ x := by
  obtain ⟨k, -, rfl⟩ := h.exists_pow_eq'
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, facePerm_apply, hψ, ih ⟨k, rfl⟩]

/-- On a planar code no set of edges outside a joining set has an even cycle of faces: a chain of
edges that vanishes on a joining set and sums to zero along every face is zero. -/
theorem IsPlanar.eq_zero_of_faces (hD : D.IsPlanar)
    {T : Finset (Fin D.numCrossings × Fin 4)} (hJ : ∀ x, D.Joined T x.1 (D.edge x).1)
    {w : Fin D.numCrossings × Fin 4 → ℝ} (hw : ∀ x, w (D.edge x) = -w x)
    (hwT : ∀ x ∈ T, w x = 0)
    (hface : ∀ ψ : Fin D.numCrossings × Fin 4 → ℝ, (∀ x, ψ (D.turn (D.edge x)) = ψ x) →
      ∑ x, ψ x * w x = 0) (x : Fin D.numCrossings × Fin 4) : w x = 0 := by
  classical
  obtain ⟨p, hp, hpT, hpc⟩ := Joined.exists_flow (EqvGen.symm _ _ (hJ x))
  set δ : Fin D.numCrossings × Fin 4 → ℝ :=
    fun y => (if y = x then 1 else 0) - (if y = D.edge x then 1 else 0)
  have hδ : ∀ y, δ (D.edge y) = -δ y := fun y => by
    have h₁ : D.edge y = x ↔ y = D.edge x :=
      ⟨fun e => by rw [← e, D.edge_edge], fun e => by rw [e, D.edge_edge]⟩
    have h₂ : D.edge y = D.edge x ↔ y = x := D.edge.injective.eq_iff
    simp only [δ, h₁, h₂]
    ring
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hD.exists_potential (z := δ + p)
    (fun y => by simp [hδ y, hp y]; ring) fun c => by
      have key : ∀ u : Fin D.numCrossings × Fin 4,
          ∑ s, (if (c, s) = u then (1 : ℝ) else 0) = if c = u.1 then 1 else 0 := by
        rintro ⟨d, t⟩
        by_cases hc : c = d <;> simp [hc, Prod.ext_iff]
      simp only [Pi.add_apply, Finset.sum_add_distrib, δ, Finset.sum_sub_distrib, key, hpc c]
      ring
  have hf := hface ψ hψ₁
  have hswap : ∑ y, ψ (D.edge y) * w y = -∑ y, ψ y * w y := by
    rw [← Equiv.sum_comp D.edge, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [D.edge_edge, hw]
    ring
  have h0 : ∑ y, (δ + p) y * w y = 0 := by
    simp only [← hψ₂, sub_mul, Finset.sum_sub_distrib, hswap, hf]
    ring
  have hp0 : ∀ y, p y * w y = 0 := fun y => by
    by_cases hy : p y = 0
    · rw [hy, zero_mul]
    · rcases hpT y hy with h | h
      · rw [hwT y h, mul_zero]
      · have := hwT _ h
        rw [hw, neg_eq_zero] at this
        rw [this, mul_zero]
  simp only [Pi.add_apply, add_mul, hp0, add_zero, δ, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h0
  rw [hw] at h0
  linarith

/-- On a planar code a function of corners that agrees across every edge of a joining set, and
round the crossings follows a connection, agrees across every edge. -/
theorem IsPlanar.agrees_of_joined (hD : D.IsPlanar) {β : Type*}
    (Ψ : Fin D.numCrossings × Fin 4 → β) {T : Finset (Fin D.numCrossings × Fin 4)}
    (hJ : ∀ x, D.Joined T x.1 (D.edge x).1)
    (hsymm : ∀ x, Ψ (D.facePerm x) = Ψ x ↔ Ψ (D.facePerm (D.edge x)) = Ψ (D.edge x))
    (hT : ∀ x ∈ T, Ψ (D.facePerm x) = Ψ x) (x : Fin D.numCrossings × Fin 4) :
    Ψ (D.facePerm x) = Ψ x := by
  classical
  by_contra hx
  set f := D.facePerm
  set N := Finset.univ.filter fun y => Ψ (f y) ≠ Ψ y with hN
  have hNe : ∀ y, D.edge y ∈ N ↔ y ∈ N := fun y => by
    simp [hN, hsymm y]
  let num := Fintype.equivFin (Fin D.numCrossings × Fin 4)
  set M := N.filter fun y => num y < num (D.edge y) with hM
  have hcardN : N.card = 2 * M.card := by
    have h₁ := Finset.card_filter_add_card_filter_not (s := N)
      (fun y => num y < num (D.edge y))
    have h₂ : (N.filter fun y => ¬ num y < num (D.edge y)).card = M.card := by
      refine Finset.card_nbij' D.edge D.edge (fun y hy => ?_) (fun y hy => ?_)
        (fun y _ => D.edge_edge y) (fun y _ => D.edge_edge y)
      · simp only [Finset.coe_filter, Set.mem_ofPred_eq, hM] at hy ⊢
        refine ⟨(hNe y).2 hy.1, ?_⟩
        rw [D.edge_edge]
        exact lt_of_le_of_ne (not_lt.1 hy.2) fun e => D.edge_ne y (num.injective e)
      · simp only [Finset.coe_filter, Set.mem_ofPred_eq, hM] at hy ⊢
        refine ⟨(hNe y).2 hy.1, ?_⟩
        rw [D.edge_edge]
        exact not_lt.2 hy.2.le
    rw [← hM] at h₁
    omega
  let s : Setoid (Fin D.numCrossings × Fin 4) := Equiv.Perm.SameCycle.setoid f
  set Q := N.image (Quotient.mk s) with hQ
  have hQ2 : 2 * Q.card ≤ N.card := by
    rw [Finset.card_eq_sum_card_image (Quotient.mk s) N, ← hQ, mul_comm, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun q hq => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    rw [Nat.succ_le_iff, Finset.one_lt_card]
    refine ⟨y, Finset.mem_filter.2 ⟨hy, rfl⟩, ?_⟩
    by_contra hone
    push Not at hone
    have hyN : Ψ (f y) ≠ Ψ y := (Finset.mem_filter.1 hy).2
    refine hyN (apply_eq_of_forall_other f Ψ y fun z hz hzy => ?_)
    by_contra hzN
    exact hzy (hone z (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hzN⟩,
      (Quotient.sound hz).symm⟩)).symm
  have hxN : x ∈ N := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
  set q₀ : Quotient s := Quotient.mk s x
  have hq₀ : q₀ ∈ Q := Finset.mem_image_of_mem _ hxN
  let ext : (M → ℝ) →ₗ[ℝ] (Fin D.numCrossings × Fin 4 → ℝ) :=
    { toFun := fun v y => (if h : y ∈ M then v ⟨y, h⟩ else 0) -
        (if h : D.edge y ∈ M then v ⟨D.edge y, h⟩ else 0)
      map_add' := fun v v' => by ext y; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a v => by
        ext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  set Q' := Q.erase q₀ with hQ'
  let L : (M → ℝ) →ₗ[ℝ] (Q' → ℝ) :=
    { toFun := fun v q => ∑ y with Quotient.mk s y = q.1, ext v y
      map_add' := fun v v' => by ext q; simp [Finset.sum_add_distrib]
      map_smul' := fun a v => by ext q; simp [Finset.mul_sum] }
  have hLinj : ¬ Function.Injective L := fun hi => by
    have := LinearMap.finrank_le_finrank_of_injective (f := L) hi
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hQ',
      Finset.card_erase_of_mem hq₀] at this
    have : 0 < Q.card := Finset.card_pos.2 ⟨q₀, hq₀⟩
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun e => hLinj (LinearMap.ker_eq_bot.1 e))
  set w := ext v
  have hw : ∀ y, w (D.edge y) = -w y := fun y => by
    simp only [w, ext, LinearMap.coe_mk, AddHom.coe_mk, D.edge_edge]
    ring
  have hwN : ∀ y, y ∉ N → w y = 0 := fun y hy => by
    have h₁ : y ∉ M := fun h => hy (Finset.mem_filter.1 h).1
    have h₂ : D.edge y ∉ M := fun h => hy ((hNe y).1 (Finset.mem_filter.1 h).1)
    simp [w, ext, h₁, h₂]
  have hsum : ∀ q ≠ q₀, ∑ y with Quotient.mk s y = q, w y = 0 := fun q hq => by
    by_cases hqQ : q ∈ Q
    · exact congrFun (LinearMap.mem_ker.1 hv) ⟨q, Finset.mem_erase.2 ⟨hq, hqQ⟩⟩
    · refine Finset.sum_eq_zero fun y hy => hwN y fun hyN => hqQ ?_
      exact (Finset.mem_filter.1 hy).2 ▸ Finset.mem_image_of_mem _ hyN
  have htot : ∑ y, w y = 0 := by
    have h : ∑ y, w (D.edge y) = ∑ y, w y := Equiv.sum_comp D.edge w
    simp only [hw, Finset.sum_neg_distrib] at h
    linarith
  have hsum₀ : ∀ q, ∑ y with Quotient.mk s y = q, w y = 0 := fun q => by
    by_cases hq : q = q₀
    · subst hq
      rw [← Finset.sum_fiberwise Finset.univ (Quotient.mk s) w,
        Finset.sum_eq_single q₀ (fun q _ hq => hsum q hq) (by simp)] at htot
      exact htot
    · exact hsum q hq
  have hz : ∀ y, w y = 0 := hD.eq_zero_of_faces hJ hw
    (fun y hy => hwN y fun h => (Finset.mem_filter.1 h).2 (hT y hy)) fun ψ hψ => by
      rw [← Finset.sum_fiberwise Finset.univ (Quotient.mk s) fun y => ψ y * w y]
      refine Finset.sum_eq_zero fun q _ => ?_
      obtain ⟨y₀, rfl⟩ := Quotient.exists_rep q
      calc ∑ y with Quotient.mk s y = Quotient.mk s y₀, ψ y * w y
          = ∑ y with Quotient.mk s y = Quotient.mk s y₀, ψ y₀ * w y :=
            Finset.sum_congr rfl fun y hy => by
              rw [eq_of_sameCycle_facePerm hψ (Quotient.exact (Finset.mem_filter.1 hy).2).symm]
        _ = 0 := by rw [← Finset.mul_sum, hsum₀, mul_zero]
  refine hv0 (funext fun ⟨y, hy⟩ => ?_)
  have hey : D.edge y ∉ M := fun h => by
    have h₁ := (Finset.mem_filter.1 hy).2
    have h₂ := (Finset.mem_filter.1 h).2
    rw [D.edge_edge] at h₂
    exact lt_asymm h₁ h₂
  simpa [w, ext, hy, hey] using hz y

/-- On a planar code a connection with values in a group, inverse at the two ends of each edge and
with trivial product round each crossing, is the difference of a function of the regions: the
region counterclockwise after a slot is that before it times the value at the slot, and the two
regions beside an edge are seen from both its ends. -/
theorem IsPlanar.exists_region (hD : D.IsPlanar) {g : Fin D.numCrossings × Fin 4 → G}
    (hg : ∀ x, g (D.edge x) = (g x)⁻¹)
    (hg' : ∀ c, g (c, 0) * g (c, 1) * g (c, 2) * g (c, 3) = 1) :
    ∃ R : Fin D.numCrossings × Fin 4 → G,
      (∀ x, R x = R (D.prevSlot x) * g x) ∧ ∀ x, R (D.edge x) = R (D.prevSlot x) := by
  classical
  let P : Fin D.numCrossings × Fin 4 → G := fun x =>
    ![g (x.1, 0), g (x.1, 0) * g (x.1, 1), g (x.1, 0) * g (x.1, 1) * g (x.1, 2), 1] x.2
  have hP : ∀ x, P x = P (D.prevSlot x) * g x := by
    rintro ⟨c, s⟩
    fin_cases s
    · simp [P, prevSlot]
    · simp [P, prevSlot]
    · simp [P, prevSlot]
    · simpa [P, prevSlot] using (hg' c).symm
  let h : Fin D.numCrossings × Fin 4 → G := fun x => P (D.prevSlot x) * (P (D.edge x))⁻¹
  have hh : ∀ x, h (D.edge x) = (h x)⁻¹ := fun x => by
    have h₁ := hP x
    have h₂ := hP (D.edge x)
    rw [hg] at h₂
    simp only [h, D.edge_edge]
    rw [h₁, h₂]
    group
  obtain ⟨T, a, hT, hJ⟩ := exists_frame h Finset.univ
  have hiff : ∀ x, a (D.edge x).1 = a x.1 * h x ↔
      a (D.edge x).1 * P (D.edge x) = a x.1 * P (D.prevSlot x) := fun x => by
    simp only [h]
    rw [← mul_assoc, eq_mul_inv_iff_mul_eq]
  let Ψ : Fin D.numCrossings × Fin 4 → G := fun x => a x.1 * P (D.prevSlot x)
  have hΨ : ∀ x, Ψ (D.facePerm x) = Ψ x ↔
      a (D.edge x).1 * P (D.edge x) = a x.1 * P (D.prevSlot x) := fun x => by
    simp only [Ψ, facePerm_apply, prevSlot_turn]
    rfl
  have hsymm : ∀ x, Ψ (D.facePerm x) = Ψ x → Ψ (D.facePerm (D.edge x)) = Ψ (D.edge x) := by
    intro x hx
    rw [hΨ, ← hiff] at hx ⊢
    rw [D.edge_edge, hh, hx, mul_inv_cancel_right]
  have hall := hD.agrees_of_joined Ψ (fun x => hJ x (Finset.mem_univ x))
    (fun x => ⟨hsymm x, fun e => by simpa [D.edge_edge] using hsymm _ e⟩)
    fun x hx => (hΨ x).2 ((hiff x).1 (hT x hx))
  refine ⟨fun x => a x.1 * P x, fun x => ?_, fun x => ?_⟩
  · show a x.1 * P x = a x.1 * P (D.prevSlot x) * g x
    rw [mul_assoc, ← hP]
  · exact (hΨ x).1 (hall x)

/-- Two functions of the regions of one connection differ on the left by an element that is
constant on each piece. -/
theorem region_left_quotient {g R R' : Fin D.numCrossings × Fin 4 → G}
    (hR : ∀ x, R x = R (D.prevSlot x) * g x) (hRe : ∀ x, R (D.edge x) = R (D.prevSlot x))
    (hR' : ∀ x, R' x = R' (D.prevSlot x) * g x) (hRe' : ∀ x, R' (D.edge x) = R' (D.prevSlot x))
    {x y : Fin D.numCrossings × Fin 4} (h : EqvGen (fun u v => D.edge u = v ∨ D.turn u = v) x y) :
    R' x * (R x)⁻¹ = R' y * (R y)⁻¹ := by
  have hturn : ∀ u, R' (D.prevSlot u) * (R (D.prevSlot u))⁻¹ = R' u * (R u)⁻¹ := fun u => by
    rw [hR u, hR' u]
    group
  induction h with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · rw [hRe, hRe', hturn]
    · simpa [prevSlot_turn] using hturn (D.turn u)
  | refl u => rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih ih' => exact ih.trans ih'

end Canon.UnorientedDiagram
