/-
The outer loci of a cap and a distant crossing.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.LocusPoints
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapCrossComposite
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CompositeLocus
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.LocusComponents

/-!
# The outer loci of a cap and a distant crossing

A crossing at `a` below a cap at `b` relates the same outer chains as the crossing at `a'` above
the cap, where `a' = a` if the crossing is left of the cap and `a' = a + 2` if it is right of it.
This relation and its transpose, that of a cup and a distant crossing, are closed, natural and
stable under the torus, so their ideals on charts have homogeneous components.

## Main definitions and results

* `CautisKamnitzer.crossCapRelation`, `CautisKamnitzer.cupCrossRelation`
* `CautisKamnitzer.IsShiftedPlace`: the places of the crossing on the two lengths.
* `CautisKamnitzer.crossCapRelation_iff`: the other order.
* `CautisKamnitzer.isClosedRelation_crossCapRelation`
-/

noncomputable section

open AlgebraicGeometry GradedRingDiagram

open scoped TensorProduct

namespace CautisKamnitzer

open Submodule Chain

variable {N n m a a' b : ℕ}

/-- Relations given by equalities of members and containments under `z` are closed. -/
theorem isClosedRelation_of_containments (I J : Set ℕ) {Rel : ChainRelation N n N m}
    (hRel : ∀ (A : Type) [CommRing A] (M : Chain A N n) (L : Chain A N m),
      Rel A M L ↔ (∀ k ∈ I, M.member k = L.member k) ∧
        ∀ k ∈ J, (L.member (k + 2)).map (shift A N) ≤ M.member k) :
    IsClosedRelation Rel := by
  intro A _ M L s t hM hL
  obtain ⟨I₁, h₁⟩ := exists_ideal_of_le (fun k : I => L.member k)
    (fun k => M.member k) fun k => hM.exists_isFramed_member k
  obtain ⟨I₂, h₂⟩ := exists_ideal_of_le (fun k : I => M.member k)
    (fun k => L.member k) fun k => hL.exists_isFramed_member k
  obtain ⟨I₃, h₃⟩ := exists_ideal_of_le (fun k : J => (L.member ((k : ℕ) + 2)).map (shift A N))
    (fun k => M.member k) fun k => hM.exists_isFramed_member k
  refine ⟨I₁ ⊔ I₂ ⊔ I₃, fun B _ φ => ?_⟩
  have hsup : (∀ x ∈ I₁ ⊔ I₂ ⊔ I₃, φ x = 0) ↔
      (∀ x ∈ I₁, φ x = 0) ∧ (∀ x ∈ I₂, φ x = 0) ∧ ∀ x ∈ I₃, φ x = 0 := by
    show I₁ ⊔ I₂ ⊔ I₃ ≤ RingHom.ker φ ↔
      I₁ ≤ RingHom.ker φ ∧ I₂ ≤ RingHom.ker φ ∧ I₃ ≤ RingHom.ker φ
    rw [sup_le_iff, sup_le_iff, and_assoc]
  rw [hsup, h₁, h₂, h₃, hRel]
  simp only [coordMap_map_shift, ← member_map, Subtype.forall]
  exact ⟨fun ⟨p, q, r⟩ => ⟨fun k hk => le_antisymm (q k hk) (p k hk), r⟩,
    fun ⟨p, r⟩ => ⟨fun k hk => (p k hk).ge, fun k hk => (p k hk).le, r⟩⟩

/-- The pairs of chains related by a crossing at `a` and then a cap at `b`. -/
abbrev crossCapRelation (N n a b : ℕ) : ChainRelation N n N (n + 2) :=
  fun A _ M L => ∃ M' : Chain A N n, CrossRel a M M' ∧ CapRel b M' L

/-- The pairs of chains related by a cup at `b` and then a crossing at `a`. -/
abbrev cupCrossRelation (N n a b : ℕ) : ChainRelation N (n + 2) N n :=
  fun A _ L M => crossCapRelation N n a b A M L

/-- The place `a'` on `n + 2` ends of a crossing at `a` on `n` ends, distant from a cap at `b`. -/
def IsShiftedPlace (a a' b : ℕ) : Prop :=
  a' = a ∧ a + 2 ≤ b ∨ a' = a + 2 ∧ b ≤ a

variable (ha : a + 2 ≤ n) (hb : b ≤ n) (hab : IsShiftedPlace a a' b) (hN : n + 2 ≤ N)

include ha hb hab hN

/-- **The crossing may be moved past the cap.** -/
theorem crossCapRelation_iff {A : Type} [CommRing A] {M : Chain A N n} {L : Chain A N (n + 2)} :
    crossCapRelation N n a b A M L ↔
      ∃ L' : Chain A N (n + 2), CapRel b M L' ∧ CrossRel a' L' L := by
  obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ := hab
  · exact exists_crossRel_capRel_below_iff h hb hN
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    exact exists_crossRel_capRel_above_iff (by omega) hN

/-- The relation is closed. -/
theorem isClosedRelation_crossCapRelation : IsClosedRelation (crossCapRelation N n a b) := by
  obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ := hab
  · exact isClosedRelation_of_containments _ _ fun _ _ _ _ => crossRel_capRel_below_iff_le h hb hN
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    exact isClosedRelation_of_containments _ _ fun _ _ _ _ =>
      crossRel_capRel_above_iff_le (by omega) hN

/-- The transposed relation is closed. -/
theorem isClosedRelation_cupCrossRelation : IsClosedRelation (cupCrossRelation N n a b) :=
  fun A _ L M s t hL hM => isClosedRelation_crossCapRelation ha hb hab hN A M L t s hM hL

omit ha hb hab

/-- The relation commutes with base change. -/
theorem isNatural_crossCapRelation : (crossCapRelation N n a b).IsNatural :=
  fun _ _ _ _ f _ _ ⟨M', h₁, h₂⟩ => ⟨M'.map f, h₁.map f, h₂.map hN f⟩

/-- The ideal of a crossing below a cap has homogeneous components. -/
theorem hasComponents_crossCapIdeal (d : ℤ) (w : Fin 2 → ℤ) (hn : n ≤ N)
    (U : ChartSet n × ChartSet (n + 2)) :
    HasComponents (X := (chartDiagram hn d w).prod (chartDiagram hN d w))
      (locusIdeal hn hN (crossCapRelation N n a b) U) :=
  fun _ hx => component_mem_locusIdeal d w (isNatural_crossCapRelation hN)
    (fun _ _ _ _ hu _ _ ⟨M', h₁, h₂⟩ => ⟨M'.scale hu, h₁.scale hu, h₂.scale hu⟩) hx

/-- The ideal of a cup below a crossing has homogeneous components. -/
theorem hasComponents_cupCrossIdeal (d : ℤ) (w : Fin 2 → ℤ) (hn : n ≤ N)
    (U : ChartSet (n + 2) × ChartSet n) :
    HasComponents (X := (chartDiagram hN d w).prod (chartDiagram hn d w))
      (locusIdeal hN hn (cupCrossRelation N n a b) U) :=
  fun _ hx => component_mem_locusIdeal d w (Rel := cupCrossRelation N n a b)
    (fun _ _ _ _ f _ _ h => isNatural_crossCapRelation hN _ _ f _ _ h)
    (fun _ _ _ _ hu _ _ ⟨M', h₁, h₂⟩ => ⟨M'.scale hu, h₁.scale hu, h₂.scale hu⟩) hx

omit hN

/-- The ideal of a crossing has homogeneous components. -/
theorem hasComponents_crossIdeal (d : ℤ) (w : Fin 2 → ℤ) (hn : n + 2 ≤ N) (i : Fin (n + 1))
    (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    HasComponents (X := (chartDiagram hn d w).prod (chartDiagram hn d w))
      (locusIdeal hn hn (fun _ _ L L' => InCrossingLocus i L L') U) :=
  fun _ hx => component_mem_locusIdeal d w (Rel := fun _ _ L L' => InCrossingLocus i L L')
    (fun _ _ _ _ f _ _ h => CrossRel.map h f) (fun _ _ _ _ hu _ _ h => CrossRel.scale hu h) hx

/-- The relation of a crossing is closed. -/
theorem isClosedRelation_cross (i : Fin (n + 1)) :
    IsClosedRelation (N := N) (n := n + 2) (m := n + 2)
      (fun _ _ L L' => InCrossingLocus i L L') :=
  isClosedRelation_of_containments {k | k ≤ n + 2 ∧ k ≠ (i : ℕ) + 1} ∅
    fun _ _ _ _ => ⟨fun h => ⟨fun k ⟨hk, hne⟩ => h k hk hne, fun _ h => h.elim⟩,
      fun h k hk hne => h.1 k ⟨hk, hne⟩⟩

end CautisKamnitzer

end
