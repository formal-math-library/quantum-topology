/-
Sets of parallels of a knot.
-/
import Canon.Lasagna.CablingDirectedSystem
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Strands
import Mathlib.GroupTheory.Perm.Finite

/-!
# Sets of parallels of a knot

The sets of parallels of a knot are permuted into each other if they have equally many elements.
They are so without change of directions if they have equally many elements of either direction.

## Main definitions and results

* `Lasagna.halves`: the two parts of a set of parallels.
* `Lasagna.exists_mem_parabolicSubgroup_iff`, `Lasagna.exists_mem_top_iff`: the orbits.
-/

noncomputable section

namespace Lasagna

variable {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)}

/-- Finite sets with equally many elements are permuted into each other. -/
theorem exists_perm_map {S : Type*} [Fintype S] {s t : Finset S} (h : s.card = t.card) :
    ∃ σ : Equiv.Perm S, s.map σ.toEmbedding = t := by
  classical
  let τ : {x // x ∈ s} ≃ {x // x ∈ t} := Finset.equivOfCardEq h
  refine ⟨τ.extendSubtype, Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by simp [h])⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
  exact τ.extendSubtype_mem x hx

/-- A set of parallels of a knot consists of one of parallels directed like it and one of parallels
directed against it. -/
def halves : Finset (Strand k) ≃ Finset (Fin (k.1 0)) × Finset (Fin (k.2 0)) :=
  (Equiv.uniqueSigma fun i => Fin (k.1 i) ⊕ Fin (k.2 i)).finsetCongr.trans Finset.sumEquiv.toEquiv

theorem mem_halves_fst {u : Finset (Strand k)} {a : Fin (k.1 0)} :
    a ∈ (halves u).1 ↔ ⟨0, .inl a⟩ ∈ u :=
  Finset.mem_toLeft.trans Finset.mem_map_equiv

theorem mem_halves_snd {u : Finset (Strand k)} {a : Fin (k.2 0)} :
    a ∈ (halves u).2 ↔ ⟨0, .inr a⟩ ∈ u :=
  Finset.mem_toRight.trans Finset.mem_map_equiv

theorem card_halves (u : Finset (Strand k)) : (halves u).1.card + (halves u).2.card = u.card :=
  Finset.card_toLeft_add_card_toRight.trans (Finset.card_map _)

theorem halves_map (u : Finset (Strand k))
    (σ : ∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) :
    halves (u.map (Equiv.sigmaCongrRight fun i => Equiv.sumCongr (σ i).1 (σ i).2).toEmbedding) =
      ((halves u).1.map (σ 0).1.toEmbedding, (halves u).2.map (σ 0).2.toEmbedding) := by
  refine Prod.ext (Finset.ext fun a => ?_) (Finset.ext fun a => ?_)
  · rw [mem_halves_fst, Finset.mem_map_equiv, Finset.mem_map_equiv, mem_halves_fst]
    rfl
  · rw [mem_halves_snd, Finset.mem_map_equiv, Finset.mem_map_equiv, mem_halves_snd]
    rfl

/-- Two sets of parallels of a knot are permuted into each other without change of directions
exactly if they have equally many parallels of either direction. -/
theorem exists_mem_parabolicSubgroup_iff (u u' : Finset (Strand k)) :
    ((halves u).1.card, (halves u).2.card) = ((halves u').1.card, (halves u').2.card) ↔
      ∃ σ ∈ parabolicSubgroup k, u.map (Equiv.sigmaCongrRight σ).toEmbedding = u' := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨σ, hσ⟩ := exists_perm_map h₁
    obtain ⟨τ, hτ⟩ := exists_perm_map h₂
    let ρ : ∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i)) :=
      Fin.cases (σ, τ) fun i => i.elim0
    refine ⟨fun i => Equiv.sumCongr (ρ i).1 (ρ i).2, fun i _ => ⟨ρ i, rfl⟩, halves.injective ?_⟩
    rw [halves_map]
    exact Prod.ext hσ hτ
  · rintro ⟨σ, hσ, rfl⟩
    choose ρ hρ using fun i => hσ i (Set.mem_univ i)
    obtain rfl : σ = fun i => Equiv.sumCongr (ρ i).1 (ρ i).2 := funext fun i => (hρ i).symm
    rw [halves_map, Finset.card_map, Finset.card_map]

/-- Two sets of parallels of a knot are permuted into each other exactly if they have equally many
elements. -/
theorem exists_mem_top_iff (u u' : Finset (Strand k)) : u.card = u'.card ↔
    ∃ σ ∈ (⊤ : Subgroup (∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i)))),
      u.map (Equiv.sigmaCongrRight σ).toEmbedding = u' := by
  constructor
  · intro h
    obtain ⟨τ, hτ⟩ := exists_perm_map h
    let e : Strand k ≃ Fin (k.1 0) ⊕ Fin (k.2 0) := Equiv.uniqueSigma _
    let σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i)) :=
      Fin.cases ((e.symm.trans τ).trans e) fun i => i.elim0
    have hσ : Equiv.sigmaCongrRight σ = τ := Equiv.ext fun ⟨i, a⟩ => by
      obtain rfl := Fin.fin_one_eq_zero i
      exact e.symm_apply_apply _
    exact ⟨σ, trivial, hσ ▸ hτ⟩
  · rintro ⟨σ, -, rfl⟩
    exact (Finset.card_map _).symm

/-- Old parallels keep their directions. -/
theorem card_halves_map_old (i : Fin 1) (u : Finset (Strand k)) :
    ((halves (u.map ⟨Strand.old i, Strand.old_injective⟩)).1.card,
      (halves (u.map ⟨Strand.old i, Strand.old_injective⟩)).2.card) =
      ((halves u).1.card, (halves u).2.card) := by
  have h₁ : (halves (u.map ⟨Strand.old i, Strand.old_injective⟩)).1 =
      (halves u).1.map (Fin.castLEEmb (Strand.le_addPair k i 0).1) := by
    ext a
    rw [mem_halves_fst, Finset.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨⟨j, b | b⟩, hb, e⟩
      · obtain rfl := Fin.fin_one_eq_zero j
        exact ⟨b, mem_halves_fst.2 hb, Sum.inl_injective (eq_of_heq (Sigma.mk.inj e).2)⟩
      · obtain rfl := Fin.fin_one_eq_zero j
        exact (Sum.inr_ne_inl (eq_of_heq (Sigma.mk.inj e).2)).elim
    · rintro ⟨b, hb, rfl⟩
      exact ⟨_, mem_halves_fst.1 hb, rfl⟩
  have h₂ : (halves (u.map ⟨Strand.old i, Strand.old_injective⟩)).2 =
      (halves u).2.map (Fin.castLEEmb (Strand.le_addPair k i 0).2) := by
    ext a
    rw [mem_halves_snd, Finset.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨⟨j, b | b⟩, hb, e⟩
      · obtain rfl := Fin.fin_one_eq_zero j
        exact (Sum.inl_ne_inr (eq_of_heq (Sigma.mk.inj e).2)).elim
      · obtain rfl := Fin.fin_one_eq_zero j
        exact ⟨b, mem_halves_snd.2 hb, Sum.inr_injective (eq_of_heq (Sigma.mk.inj e).2)⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨_, mem_halves_snd.1 hb, rfl⟩
  rw [h₁, h₂, Finset.card_map, Finset.card_map]

end Lasagna

end
