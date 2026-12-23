/-
Boxes on the torus.
-/
import Canon.Lemmas.FerromagneticPoint.Crossing
import Canon.Lemmas.FerromagneticPoint.Tells
import Canon.ToricCode.RandomBond

/-!
# Boxes on the torus

The faces of the torus with coordinates in two intervals form a box.  Two boxes that overlap in a
box `S` are glued when the bonds in `S` tell its lower side from its upper side, and its left side
from its right side if the second box leaves `S` upwards.

## Main definitions

* `ComparisonTheorems.RandomBond.box`: a box on the torus.

## Main results

* `ComparisonTheorems.RandomBond.exists_of_linked_of_linked`: paths that cross in a box.
-/

open Finset
open scoped Classical Function
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

variable {L : ℕ}

/-- The faces of the torus with coordinates in two intervals. -/
def box (L x₁ x₂ y₁ y₂ : ℕ) : Set (ZMod L × ZMod L) :=
  {v | (x₁ ≤ v.1.val ∧ v.1.val ≤ x₂) ∧ y₁ ≤ v.2.val ∧ v.2.val ≤ y₂}

/-- Membership in a box in terms of coordinates. -/
theorem mem_box {x₁ x₂ y₁ y₂ : ℕ} {v : ZMod L × ZMod L} : v ∈ box L x₁ x₂ y₁ y₂ ↔
    (x₁ ≤ v.1.val ∧ v.1.val ≤ x₂) ∧ y₁ ≤ v.2.val ∧ v.2.val ≤ y₂ :=
  Iff.rfl

/-- The predecessor of a coordinate. -/
theorem val_sub_one_add_one [NeZero L] {x : ZMod L} (h : (x - 1).val + 2 ≤ L) :
    (x - 1).val + 1 = x.val := by
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
  have := ZMod.val_add_of_lt (a := x - 1) (b := 1) (by omega)
  rw [sub_add_cancel] at this
  omega

/-- The two faces at a bond of a box are neighbours. -/
theorem val_of_mem_inside [NeZero L] {x₁ x₂ y₁ y₂ : ℕ} (hx : x₂ + 2 ≤ L) (hy : y₂ + 2 ≤ L)
    {e : ZMod L × ZMod L × Fin 2} (he : e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂)) :
    (edgeFaces L e).2.1.val + 1 = (edgeFaces L e).1.1.val ∧
        (edgeFaces L e).2.2.val = (edgeFaces L e).1.2.val ∨
      (edgeFaces L e).2.2.val + 1 = (edgeFaces L e).1.2.val ∧
        (edgeFaces L e).2.1.val = (edgeFaces L e).1.1.val := by
  obtain ⟨x, y, i⟩ := e
  obtain ⟨-, ⟨-, h1⟩, -, h2⟩ := he
  fin_cases i
  · have h3 : (y - 1).val ≤ y₂ := h2
    exact .inr ⟨val_sub_one_add_one (by omega), rfl⟩
  · have h3 : (x - 1).val ≤ x₂ := h1
    exact .inl ⟨val_sub_one_add_one (by omega), rfl⟩

/-- Paths can be walked backwards. -/
theorem Linked.symm {V E : Type*} {ends : E → V × V} {W : Set V} {P : V → Prop} {u v : V}
    (h : Linked ends W P u v) : Linked ends W P v u := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.1.symm, h.2.imp fun _ he => ⟨he.1, he.2.symm⟩⟩ ih

/-- A path from left to right and a path from the lower to the upper side of a rectangle have a
common vertex. -/
theorem exists_reflTransGen_of_sides {l r d t : ℤ} (hlr : l < r) (hdt : d < t) {a b p q : ℤ × ℤ}
    {R S : ℤ × ℤ → ℤ × ℤ → Prop}
    (hR : ∀ u v, R u v → squareLattice.Adj u v ∧ u ∈ Set.Icc (l, d) (r, t) ∧
      v ∈ Set.Icc (l, d) (r, t))
    (hS : ∀ u v, S u v → squareLattice.Adj u v ∧ u ∈ Set.Icc (l, d) (r, t) ∧
      v ∈ Set.Icc (l, d) (r, t))
    (ha : a.1 = l ∧ d ≤ a.2 ∧ a.2 ≤ t) (hb : b.1 = r ∧ d ≤ b.2 ∧ b.2 ≤ t)
    (hp : p.2 = d ∧ l ≤ p.1 ∧ p.1 ≤ r) (hq : q.2 = t ∧ l ≤ q.1 ∧ q.1 ≤ r)
    (hP : Relation.ReflTransGen R a b) (hQ : Relation.ReflTransGen S p q) :
    ∃ v, (Relation.ReflTransGen R a v ∧ Relation.ReflTransGen R v b) ∧
      Relation.ReflTransGen S p v ∧ Relation.ReflTransGen S v q := by
  rcases eq_or_ne a p with rfl | hap
  · exact ⟨a, ⟨.refl, hP⟩, .refl, hQ⟩
  rcases eq_or_ne a q with rfl | haq
  · exact ⟨a, ⟨.refl, hP⟩, hQ, .refl⟩
  rcases eq_or_ne b p with rfl | hbp
  · exact ⟨b, ⟨hP, .refl⟩, .refl, hQ⟩
  rcases eq_or_ne b q with rfl | hbq
  · exact ⟨b, ⟨hP, .refl⟩, hQ, .refl⟩
  simp only [ne_eq, Prod.ext_iff] at hap haq hbp hbq
  have ia := rimIndex_cases l r d t a
  have ib := rimIndex_cases l r d t b
  have ip := rimIndex_cases l r d t p
  have iq := rimIndex_cases l r d t q
  by_cases hat : a.2 = t
  · obtain ⟨v, h1, h2, h3⟩ := exists_reflTransGen_of_rimIndex hlr hdt (a := p) (b := q) (p := b)
      (q := a) (R := S) (S := Function.swap R) (fun u v h => ⟨(hS u v h).1, (hS u v h).2.2⟩)
      (fun u v h => ⟨(hR v u h).1.symm, (hR v u h).2.1⟩) (by simp [Prod.le_def]; omega)
      (by simp [Prod.le_def]; omega) (by simp; omega) (by omega) (by omega) (by omega) hQ
      (Relation.reflTransGen_swap.2 hP)
    exact ⟨v, ⟨Relation.reflTransGen_swap.1 h3, Relation.reflTransGen_swap.1 h2⟩, h1⟩
  · exact exists_reflTransGen_of_rimIndex hlr hdt (fun u v h => ⟨(hR u v h).1, (hR u v h).2.2⟩)
      (fun u v h => ⟨(hS u v h).1, (hS u v h).2.2⟩) (by simp [Prod.le_def]; omega)
      (by simp [Prod.le_def]; omega) (by simp; omega) (by omega) (by omega) (by omega) hP hQ

/-- The coordinates of a face. -/
def coord (v : ZMod L × ZMod L) : ℤ × ℤ :=
  (v.1.val, v.2.val)

/-- A face is determined by its coordinates. -/
theorem coord_injective [NeZero L] : Function.Injective (coord (L := L)) := fun u v h => by
  simp only [coord, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext (ZMod.val_injective L h.1) (ZMod.val_injective L h.2)

/-- A path from left to right and a path from the lower to the upper side of a box have a common
vertex. -/
theorem exists_of_linked_of_linked [NeZero L] {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hx₂ : x₂ + 2 ≤ L) (hy₂ : y₂ + 2 ≤ L) {P Q : ZMod L × ZMod L → Prop}
    {u v u' v' : ZMod L × ZMod L} (hu : u ∈ box L x₁ x₁ y₁ y₂) (hv : v ∈ box L x₂ x₂ y₁ y₂)
    (hu' : u' ∈ box L x₁ x₂ y₁ y₁) (hv' : v' ∈ box L x₁ x₂ y₂ y₂)
    (h : Linked (edgeFaces L) (box L x₁ x₂ y₁ y₂) P u v)
    (h' : Linked (edgeFaces L) (box L x₁ x₂ y₁ y₂) Q u' v') : ∃ w, P w ∧ Q w := by
  -- the steps of the two paths in coordinates
  set R : (ZMod L × ZMod L → Prop) → ℤ × ℤ → ℤ × ℤ → Prop := fun P z w =>
    ∃ a b, coord a = z ∧ coord b = w ∧ (P a ∧ P b) ∧
      ∃ e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂),
        edgeFaces L e = (a, b) ∨ edgeFaces L e = (b, a) with hR
  have hbox : ∀ a ∈ box L x₁ x₂ y₁ y₂, coord a ∈ Set.Icc ((x₁ : ℤ), (y₁ : ℤ)) (x₂, y₂) :=
    fun a ha => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ha
      simp only [coord, Set.mem_Icc, Prod.mk_le_mk]
      omega
  have hadj : ∀ P z w, R P z w → squareLattice.Adj z w ∧
      z ∈ Set.Icc ((x₁ : ℤ), (y₁ : ℤ)) (x₂, y₂) ∧ w ∈ Set.Icc ((x₁ : ℤ), (y₁ : ℤ)) (x₂, y₂) := by
    rintro P _ _ ⟨a, b, rfl, rfl, -, e, he, hab⟩
    have h1 := val_of_mem_inside hx₂ hy₂ he
    obtain ⟨h2, h3⟩ := he
    rw [squareLattice_adj]
    rcases hab with hab | hab <;> rw [hab] at h1 h2 h3 <;> dsimp only at h1
    · exact ⟨by simp only [coord]; omega, hbox _ h2, hbox _ h3⟩
    · exact ⟨by simp only [coord]; omega, hbox _ h3, hbox _ h2⟩
  have hprop : ∀ P (a b : ZMod L × ZMod L) z, coord a ≠ coord b →
      Relation.ReflTransGen (R P) (coord a) z → Relation.ReflTransGen (R P) z (coord b) →
        ∃ w, coord w = z ∧ P w := by
    intro P a b z hab h1 h2
    rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨c, ⟨w, _, hw, -, hP, -⟩, -⟩
    · rcases Relation.ReflTransGen.cases_tail h1 with h3 | ⟨c, -, _, w, -, hw, hP, -⟩
      exacts [absurd h3.symm hab, ⟨w, hw, hP.2⟩]
    · exact ⟨w, hw, hP.1⟩
  obtain ⟨⟨hu1, hu2⟩, hu3, hu4⟩ := hu
  obtain ⟨⟨hv1, hv2⟩, hv3, hv4⟩ := hv
  obtain ⟨⟨hu1', hu2'⟩, hu3', hu4'⟩ := hu'
  obtain ⟨⟨hv1', hv2'⟩, hv3', hv4'⟩ := hv'
  obtain ⟨z, ⟨h1, h2⟩, h3, h4⟩ := exists_reflTransGen_of_sides (Int.ofNat_lt.2 hx)
    (Int.ofNat_lt.2 hy) (hadj P) (hadj Q) (a := coord u) (b := coord v) (p := coord u')
    (q := coord v') (by simp only [coord]; omega) (by simp only [coord]; omega)
    (by simp only [coord]; omega) (by simp only [coord]; omega)
    (h.lift coord fun a b hab => ⟨a, b, rfl, rfl, hab⟩)
    (h'.lift coord fun a b hab => ⟨a, b, rfl, rfl, hab⟩)
  have hne : ∀ a b : ZMod L × ZMod L, a.1.val ≠ b.1.val ∨ a.2.val ≠ b.2.val →
      coord a ≠ coord b := fun a b hab => by simp only [coord, ne_eq, Prod.mk.injEq]; omega
  obtain ⟨w, rfl, hw⟩ := hprop P u v z (hne _ _ (by omega)) h1 h2
  obtain ⟨w', hw', hw''⟩ := hprop Q u' v' _ (hne _ _ (by omega)) h3 h4
  exact ⟨w, hw, coord_injective hw' ▸ hw''⟩

/-- A thing goes wrong if its consequence does. -/
theorem ite_le_ite_of_imp {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} (h : Q → P) :
    (if P then 0 else 1 : ℝ) ≤ if Q then 0 else 1 := by
  by_cases hQ : Q
  · rw [if_pos hQ, if_pos (h hQ)]
  · rw [if_neg hQ]
    split_ifs <;> norm_num

/-- One of two things goes wrong if their consequence does. -/
theorem ite_le_add {P Q R : Prop} {_ : Decidable P} {_ : Decidable Q} {_ : Decidable R}
    (h : Q → R → P) :
    (if P then 0 else 1 : ℝ) ≤ (if Q then 0 else 1) + if R then 0 else 1 := by
  by_cases hQ : Q <;> by_cases hR : R
  · simp [h hQ hR, hQ, hR]
  all_goals split_ifs <;> norm_num

variable [NeZero L] {q ε ε₁ ε₂ : ℝ} {x₁ x₂ x₃ x₄ y₁ y₂ : ℕ}

/-- **A barrier.** A constant path from the lower to the upper side of a box separates the left side
from the right side. -/
theorem not_linked_of_linked (hx : x₁ < x₂) (hy : y₁ < y₂) (hx₂ : x₂ + 2 ≤ L) (hy₂ : y₂ + 2 ≤ L)
    {τ : ZMod L × ZMod L → ZMod 2} {a : ZMod 2} {u' v' : ZMod L × ZMod L}
    (hu' : u' ∈ box L x₁ x₂ y₁ y₁) (hv' : v' ∈ box L x₁ x₂ y₂ y₂)
    (h : Linked (edgeFaces L) (box L x₁ x₂ y₁ y₂) (fun w => τ w = a) u' v') :
    (∀ u ∈ box L x₁ x₁ y₁ y₂, ∀ v ∈ box L x₂ x₂ y₁ y₂,
      ¬Linked (edgeFaces L) (box L x₁ x₂ y₁ y₂) (fun w => τ w ≠ a) u v) ∧
    ∀ u ∈ box L x₂ x₂ y₁ y₂, ∀ v ∈ box L x₁ x₁ y₁ y₂,
      ¬Linked (edgeFaces L) (box L x₁ x₂ y₁ y₂) (fun w => τ w ≠ a) u v := by
  refine ⟨fun u hu v hv h' => ?_, fun u hu v hv h' => ?_⟩
  · obtain ⟨w, hw, hw'⟩ := exists_of_linked_of_linked hx hy hx₂ hy₂ hu hv hu' hv' h' h
    exact hw hw'
  · obtain ⟨w, hw, hw'⟩ := exists_of_linked_of_linked hx hy hx₂ hy₂ hv hu hu' hv' h'.symm h
    exact hw hw'

/-- **Gluing from left to right.** Two boxes of the same height overlap in a box, in which the lower
side can be told from the upper one. -/
theorem Tells.glue_right (hq : 0 < q ∧ q < 1) (h₁₂ : x₁ ≤ x₂) (h₂₃ : x₂ < x₃) (h₃₄ : x₃ ≤ x₄)
    (hy : y₁ < y₂) (hx₄ : x₄ + 2 ≤ L) (hy₂ : y₂ + 2 ≤ L)
    (h₁ : Tells (edgeFaces L) (fun _ => q) (box L x₁ x₃ y₁ y₂) (box L x₁ x₁ y₁ y₂)
      (box L x₃ x₃ y₁ y₂) ε₁)
    (h₂ : Tells (edgeFaces L) (fun _ => q) (box L x₂ x₄ y₁ y₂) (box L x₂ x₂ y₁ y₂)
      (box L x₄ x₄ y₁ y₂) ε₂)
    (h : Tells (edgeFaces L) (fun _ => q) (box L x₂ x₃ y₁ y₂) (box L x₂ x₃ y₁ y₁)
      (box L x₂ x₃ y₂ y₂) ε) :
    Tells (edgeFaces L) (fun _ => q) (box L x₁ x₄ y₁ y₂) (box L x₁ x₁ y₁ y₂)
      (box L x₄ x₄ y₁ y₂) (ε₁ + ε₂ + 2 * ε) := by
  refine Tells.glue (S := box L x₂ x₃ y₁ y₂) (A₁ := box L x₂ x₂ y₁ y₂) (A₂ := box L x₃ x₃ y₁ y₂)
    (fun _ => hq) h₁ h₂ (fun v hv => ?_) (fun v hv => ?_) (fun e he he' => ?_) (fun e he he' => ?_)
    (fun v hv hv' => ?_) (fun v hv hv' => ?_) ((witnessMean_mono (fun _ => hq) fun _ τ =>
      ite_le_ite_of_imp ?_).trans (h.witnessMean_le (fun _ => hq) (fun v hv => ?_) subset_rfl
        fun e he he' => absurd he he')) (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
  · rw [mem_box] at *; omega
  · rw [mem_box] at *; omega
  · have := val_of_mem_inside (by omega) (by omega) he
    simp only [inside, Set.mem_ofPred_eq, mem_box] at *
    omega
  · have := val_of_mem_inside (by omega) (by omega) he
    simp only [inside, Set.mem_ofPred_eq, mem_box] at *
    omega
  · rw [mem_box] at *; omega
  · rw [mem_box] at *; omega
  · rintro ⟨a, u, hu, v, hv, h⟩
    exact ⟨a, not_linked_of_linked h₂₃ hy (by omega) hy₂ hu hv h⟩
  · rw [mem_box] at *; omega
  · rw [mem_box] at *; omega
  · rw [mem_box] at *; omega
  · rw [mem_box] at *; omega

/-- The torus can be translated. -/
theorem Tells.add {W W' A A' B B' : Set (ZMod L × ZMod L)}
    (h : Tells (edgeFaces L) (fun _ => q) W A B ε) (z : ZMod L × ZMod L)
    (hW : Set.MapsTo (· + z) W W') (hA : Set.MapsTo (· + z) A A') (hB : Set.MapsTo (· + z) B B') :
    Tells (edgeFaces L) (fun _ => q) W' A' B' ε := by
  refine h.map (· + z) ((Equiv.addRight z.1).prodCongr
    ((Equiv.addRight z.2).prodCongr (Equiv.refl _))) (fun ⟨x, y, i⟩ => ?_) (fun _ => rfl) hW hA hB
  left
  fin_cases i
  · exact Prod.ext rfl (Prod.ext rfl (sub_add_eq_add_sub y 1 z.2).symm)
  · exact Prod.ext rfl (Prod.ext (sub_add_eq_add_sub x 1 z.1).symm rfl)

/-- The exchange of the two coordinates of the torus, for bonds. -/
def swapBonds (L : ℕ) : ZMod L × ZMod L × Fin 2 ≃ ZMod L × ZMod L × Fin 2 where
  toFun e := (e.2.1, e.1, e.2.2.rev)
  invFun e := (e.2.1, e.1, e.2.2.rev)
  left_inv e := by simp
  right_inv e := by simp

/-- The two coordinates of the torus can be exchanged. -/
theorem Tells.swap {W W' A A' B B' : Set (ZMod L × ZMod L)}
    (h : Tells (edgeFaces L) (fun _ => q) W A B ε) (hW : Set.MapsTo Prod.swap W W')
    (hA : Set.MapsTo Prod.swap A A') (hB : Set.MapsTo Prod.swap B B') :
    Tells (edgeFaces L) (fun _ => q) W' A' B' ε :=
  h.map Prod.swap (swapBonds L) (fun ⟨x, y, i⟩ => .inl (by fin_cases i <;> rfl)) (fun _ => rfl)
    hW hA hB

/-- The torus can be reflected. -/
theorem Tells.reflect {W W' A A' B B' : Set (ZMod L × ZMod L)}
    (h : Tells (edgeFaces L) (fun _ => q) W A B ε) (c : ZMod L)
    (hW : ∀ v ∈ W, (c - v.1, v.2) ∈ W') (hA : ∀ v ∈ A, (c - v.1, v.2) ∈ A')
    (hB : ∀ v ∈ B, (c - v.1, v.2) ∈ B') : Tells (edgeFaces L) (fun _ => q) W' A' B' ε := by
  have hρ : Function.Involutive fun e : ZMod L × ZMod L × Fin 2 =>
      (if e.2.2 = 0 then c - e.1 else c - e.1 + 1, e.2) := fun e =>
    Prod.ext (by dsimp only; split_ifs <;> ring) rfl
  refine h.map (fun v => (c - v.1, v.2)) hρ.toPerm (fun ⟨x, y, i⟩ => ?_) (fun _ => rfl) hW hA hB
  fin_cases i
  · exact .inl rfl
  · exact .inr (Prod.ext (Prod.ext (sub_add c x 1) rfl) (Prod.ext (add_sub_cancel_right _ _) rfl))

end ComparisonTheorems.RandomBond
