/-
Products and the differential of the elements of single chords.
-/
import Canon.BorderedFloer.MatchedAlgebra
import Canon.Lemmas.BorderedFloer.ChordAlgebra.MovingStrands

/-!
# Single chords in the algebra of a pointed matched circle

The product of the elements of two chords, the first not ending where the second starts, is the
element of their set when the pairs of the middle points differ and no double crossing arises,
and zero otherwise.  The differential of the element of one chord splits it at every point inside.

## Main results

* `BorderedFloer.MatchedAlgebra.chordElement_mul_chordElement`: the product.
* `BorderedFloer.MatchedAlgebra.chordElement_comm`: unrelated chords commute.
* `BorderedFloer.MatchedAlgebra.differential_chordElement`: the differential.
-/

namespace BorderedFloer

open Finset Strand PointedMatchedCircle

namespace MatchedAlgebra

variable {k : ℕ} {Z : PointedMatchedCircle k}

open Classical in
/-- The coefficients of the element of a set of chords. -/
theorem chordElement_coeff (ρ : Finset (Fin (4 * k) × Fin (4 * k))) (h : Strand (4 * k)) :
    (chordElement Z ρ).toStrands h = if Z.IsSection h ∧ h.moving = ρ then 1 else 0 :=
  rfl

/-- A section with one moving strand keeps the middle pairs apart in a product. -/
theorem exists_factor_sections {h : Strand (4 * k)} {σ τ : Fin (4 * k) × Fin (4 * k)}
    (hs : Z.IsSection h) (hm : h.moving = {σ, τ}) (n₁ : σ.1 ≠ τ.1) (hne : σ.2 ≠ τ.1)
    (hM : Z.matching σ.2 ≠ Z.matching τ.1) (hd : ¬ DoubleCrosses σ τ) :
    ∃ f g : Strand (4 * k), (Composable f g ∧ f.comp g = h) ∧
      (Z.IsSection f ∧ f.moving = {σ}) ∧ (Z.IsSection g ∧ g.moving = {τ}) := by
  obtain ⟨f, g, hf, hg, hfg, hc, hfs, hft⟩ := exists_factors hm n₁ hne
  have hsecs : Set.InjOn Z.matching f.target := by
    rw [hft]
    have mτ : τ ∈ h.moving := hm ▸ mem_insert_of_mem (mem_singleton_self τ)
    have mσ : σ ∈ h.moving := hm ▸ mem_insert_self σ {τ}
    have key : ∀ m ∈ h.source.erase σ.1, Z.matching m = Z.matching σ.2 → False := fun m hmem e => by
      obtain ⟨hmσ, hms⟩ := mem_erase.1 hmem
      by_cases hmτ : m = τ.1
      · exact hM (hmτ ▸ e).symm
      · have hmh : h.1 m = some m := apply_eq_self hms fun j hj => by
          rw [hm, mem_insert, mem_singleton] at hj
          rcases hj with e' | e'
          exacts [hmσ (congrArg Prod.fst e'), hmτ (congrArg Prod.fst e')]
        obtain ⟨eσ, nσ⟩ := mem_moving.1 mσ
        have e2 : m = σ.2 := hs.2 (mem_target.2 ⟨m, hmh⟩) (mem_target.2 ⟨_, eσ⟩) e
        exact hmσ (h.inj (e2 ▸ hmh) eσ)
    intro a ha b hb e
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact (key b hb e.symm).elim
    · exact (key a ha e).elim
    · exact hs.1 (mem_of_mem_erase ha) (mem_of_mem_erase hb) e
  refine ⟨f, g, ⟨(composable_iff hf hg hfg hne).2 hd, hc⟩,
    ⟨⟨hfs ▸ hs.1, hsecs⟩, hf⟩, ⟨hfg ▸ hsecs, ?_⟩, hg⟩
  exact (target_comp hfg).1 ▸ hc ▸ hs.2

/-- **The product of two chords** of which the first does not end where the second starts. -/
theorem chordElement_mul_chordElement {σ τ : Fin (4 * k) × Fin (4 * k)} (hne : σ.2 ≠ τ.1) :
    chordElement Z {σ} * chordElement Z {τ} =
      if σ.1 ≠ τ.1 ∧ Z.matching σ.2 ≠ Z.matching τ.1 ∧ ¬ DoubleCrosses σ τ then
        chordElement Z {σ, τ} else 0 := by
  classical
  apply toStrands_injective
  ext h
  change ((chordElement Z {σ}).toStrands * (chordElement Z {τ}).toStrands) h = _
  rw [StrandsAlgebra.mul_apply, ← Fintype.sum_prod_type']
  have hterm : ∀ p : Strand (4 * k) × Strand (4 * k),
      (if Composable p.1 p.2 ∧ p.1.comp p.2 = h then
        (chordElement Z {σ}).toStrands p.1 * (chordElement Z {τ}).toStrands p.2 else 0) =
      if (Composable p.1 p.2 ∧ p.1.comp p.2 = h) ∧ (Z.IsSection p.1 ∧ p.1.moving = {σ}) ∧
        (Z.IsSection p.2 ∧ p.2.moving = {τ}) then 1 else 0 := fun p => by
    rw [chordElement_coeff, chordElement_coeff]
    split_ifs <;> simp_all
  simp only [hterm]
  have huniq : ∀ p q : Strand (4 * k) × Strand (4 * k),
      (Composable p.1 p.2 ∧ p.1.comp p.2 = h) ∧ (Z.IsSection p.1 ∧ p.1.moving = {σ}) ∧
        (Z.IsSection p.2 ∧ p.2.moving = {τ}) →
      (Composable q.1 q.2 ∧ q.1.comp q.2 = h) ∧ (Z.IsSection q.1 ∧ q.1.moving = {σ}) ∧
        (Z.IsSection q.2 ∧ q.2.moving = {τ}) → p = q := by
    rintro ⟨f, g⟩ ⟨f', g'⟩ ⟨⟨hc, e⟩, ⟨-, hf⟩, ⟨-, hg⟩⟩ ⟨⟨hc', e'⟩, ⟨-, hf'⟩, ⟨-, hg'⟩⟩
    obtain rfl : f = f' := ext_of_source_moving
      (by rw [← (target_comp hc.1).2, ← (target_comp hc'.1).2, e, e']) (hf.trans hf'.symm)
    obtain rfl : g = g' := ext_of_source_moving (hc.1.symm.trans hc'.1) (hg.trans hg'.symm)
    rfl
  by_cases hp : ∃ p : Strand (4 * k) × Strand (4 * k),
      (Composable p.1 p.2 ∧ p.1.comp p.2 = h) ∧ (Z.IsSection p.1 ∧ p.1.moving = {σ}) ∧
        (Z.IsSection p.2 ∧ p.2.moving = {τ})
  · obtain ⟨⟨f, g⟩, hp⟩ := hp
    rw [Finset.sum_eq_single (f, g) (fun q _ hq => if_neg fun h => hq (huniq q (f, g) h hp))
      (fun h => absurd (mem_univ _) h), if_pos hp]
    obtain ⟨⟨hc, e⟩, ⟨sf, hf⟩, ⟨sg, hg⟩⟩ := hp
    obtain ⟨hmov, hτs, hτσ, -⟩ := comp_moving hf hg hc.1 hne
    have hM : Z.matching σ.2 ≠ Z.matching τ.1 := fun he => hne
      (sf.2 (snd_mem_target (hf ▸ mem_singleton_self σ))
        (hc.1.symm ▸ fst_mem_source (hg ▸ mem_singleton_self τ)) he)
    rw [if_pos ⟨hτσ.symm, hM, (composable_iff hf hg hc.1 hne).1 hc⟩, chordElement_coeff,
      if_pos ⟨e ▸ ⟨(target_comp hc.1).2.symm ▸ sf.1, (target_comp hc.1).1.symm ▸ sg.2⟩,
        e ▸ hmov⟩]
  · rw [Finset.sum_eq_zero fun p _ => if_neg fun h => hp ⟨p, h⟩]
    split_ifs with hc
    · rw [chordElement_coeff, if_neg]
      rintro ⟨hs, hm⟩
      obtain ⟨f, g, h'⟩ := exists_factor_sections hs hm hc.1 hne hc.2.1 hc.2.2
      exact hp ⟨(f, g), h'⟩
    · rfl

/-- Two chords on four different pairs without crossing commute. -/
theorem chordElement_comm {σ τ : Fin (4 * k) × Fin (4 * k)} (h₁ : σ.1 ≠ τ.1)
    (h₂ : Z.matching σ.2 ≠ Z.matching τ.1) (h₃ : Z.matching τ.2 ≠ Z.matching σ.1)
    (h₄ : ¬ DoubleCrosses σ τ) (h₅ : ¬ DoubleCrosses τ σ) :
    chordElement Z {σ} * chordElement Z {τ} = chordElement Z {τ} * chordElement Z {σ} := by
  rw [chordElement_mul_chordElement (fun e => h₂ (congrArg _ e)),
    chordElement_mul_chordElement (fun e => h₃ (congrArg _ e)), if_pos ⟨h₁, h₂, h₄⟩,
    if_pos ⟨h₁.symm, h₃, h₅⟩, Finset.pair_comm]

/-- Chords whose middle points are different points of one pair, or which cross twice, multiply
to zero. -/
theorem chordElement_mul_eq_zero {σ τ : Fin (4 * k) × Fin (4 * k)} (hne : σ.2 ≠ τ.1)
    (h : Z.matching σ.2 = Z.matching τ.1 ∨ DoubleCrosses σ τ) :
    chordElement Z {σ} * chordElement Z {τ} = 0 := by
  rw [chordElement_mul_chordElement hne, if_neg]
  rintro ⟨-, h₁, h₂⟩
  exact h.elim h₁ h₂

/-- Undoing the crossing of the moving strand with a horizontal one at `p` splits it at `p`. -/
theorem moving_smooth {n : ℕ} {f : Strand n} {σ : Fin n × Fin n} (hf : f.moving = {σ})
    {p : Fin n} (hp : p ∈ between f.source σ) :
    ∃ hi : (σ.1, p) ∈ inversions f.value,
      (f.smooth (σ.1, p) hi).moving = {(σ.1, p), (p, σ.2)} ∧
        (f.smooth (σ.1, p) hi).inv + 1 = f.inv := by
  obtain ⟨hps, hσp, hpσ⟩ : p ∈ f.source ∧ σ.1 < p ∧ p < σ.2 := by
    simpa [between] using hp
  obtain ⟨eσ, nσ⟩ := mem_moving.1 (hf ▸ mem_singleton_self σ)
  have ep : f.1 p = some p := apply_eq_self hps fun j hj => by
    rw [hf, mem_singleton] at hj
    exact hσp.ne' (congrArg Prod.fst hj)
  have hi : (σ.1, p) ∈ inversions f.value :=
    mem_inversions.2 ⟨hσp, by simp [value, ep], by simpa [value, ep, eσ] using hpσ⟩
  have hap : ∀ m, (f.smooth (σ.1, p) hi).1 m = f.1 (Equiv.swap σ.1 p m) := fun _ => rfl
  have hmov : (f.smooth (σ.1, p) hi).moving = {(σ.1, p), (p, σ.2)} := by
    ext ⟨a, b⟩
    rw [mem_moving, hap]
    constructor
    · rintro ⟨h, hab⟩
      by_cases ha : a = σ.1
      · subst ha
        rw [Equiv.swap_apply_left, ep] at h
        obtain rfl : p = b := Option.some.inj h
        simp
      · by_cases hb : a = p
        · subst hb
          rw [Equiv.swap_apply_right, eσ] at h
          obtain rfl : σ.2 = b := Option.some.inj h
          simp
        · rw [Equiv.swap_apply_of_ne_of_ne ha hb] at h
          have hm : (a, b) ∈ f.moving := mem_moving.2 ⟨h, hab⟩
          rw [hf, mem_singleton] at hm
          exact absurd (congrArg Prod.fst hm) ha
    · intro h
      rcases mem_insert.1 h with e | e
      · cases e
        exact ⟨by rw [Equiv.swap_apply_left, ep], hσp.ne⟩
      · cases mem_singleton.1 e
        exact ⟨by rw [Equiv.swap_apply_right, eσ], hpσ.ne⟩
  refine ⟨hi, hmov, ?_⟩
  rw [inv_of_moving_pair (by simp [hσp.ne]) hmov, inv_of_moving_singleton hf,
    (smooth_source_target f hi).1, if_neg (by simp only [IsNested]; omega), add_zero]
  simp only [between]
  rw [← card_union_of_disjoint (disjoint_left.2 fun m h₁ h₂ => by
    simp only [mem_filter] at h₁ h₂; omega),
    ← card_insert_of_notMem (a := p) (by simp)]
  congr 1
  ext m
  simp only [mem_insert, mem_union, mem_filter, mem_erase]
  grind

/-- The inversions of a diagram with one moving strand are its crossings with horizontal ones. -/
theorem exists_between_of_mem_inversions {n : ℕ} {f : Strand n} {σ : Fin n × Fin n}
    (hf : f.moving = {σ}) {q : Fin n × Fin n} (hq : q ∈ inversions f.value) :
    q.1 = σ.1 ∧ q.2 ∈ between f.source σ := by
  obtain ⟨eσ, nσ⟩ := mem_moving.1 (hf ▸ mem_singleton_self σ)
  have hcard := inv_of_moving_singleton hf
  have hsub : (between f.source σ).image (fun h => (σ.1, h)) ⊆ inversions f.value := fun r hr => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
    exact (moving_smooth hf hp).1
  have he := Finset.eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).2, ← hcard, Strand.inv])
  rw [← he, mem_image] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact ⟨rfl, hp⟩

/-- **The differential of one chord** splits it at the points inside. -/
theorem differential_chordElement (σ : Fin (4 * k) × Fin (4 * k)) (hσ : σ.1 < σ.2) :
    differential (chordElement Z {σ}) =
      ∑ p ∈ univ.filter (fun p => σ.1 < p ∧ p < σ.2), chordElement Z {(σ.1, p), (p, σ.2)} := by
  classical
  apply toStrands_injective
  ext h
  let ev : MatchedAlgebra Z →+ ZMod 2 :=
    { toFun := fun a => a.toStrands h, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change StrandsAlgebra.differential (chordElement Z {σ}).toStrands h = ev _
  rw [map_sum, StrandsAlgebra.differential_apply, Finset.sum_sigma']
  change _ = ∑ p ∈ _, (chordElement Z {(σ.1, p), (p, σ.2)}).toStrands h
  simp only [chordElement_coeff, ← ite_and]
  rw [Finset.sum_boole, Finset.sum_boole]
  congr 1
  refine Finset.card_nbij (fun x => x.2.2) ?_ ?_ ?_
  · rintro ⟨f, q⟩ hx
    simp only [mem_coe, mem_filter, mem_sigma, mem_univ, true_and] at hx ⊢
    obtain ⟨hq, ⟨he, hinv⟩, hs, hf⟩ := hx
    obtain ⟨hq1, hq2⟩ := exists_between_of_mem_inversions hf hq
    obtain ⟨hi, hmov, -⟩ := moving_smooth hf hq2
    simp only [between, mem_filter] at hq2
    have hh : f.smooth (σ.1, q.2) hi = h := by
      refine Strand.ext fun m => ?_
      rw [← congrFun he m]
      show f.1 (Equiv.swap σ.1 q.2 m) = f.1 (Equiv.swap q.1 q.2 m)
      rw [hq1]
    obtain ⟨h1, h2⟩ := smooth_source_target f hi
    exact ⟨hq2.2, hh ▸ ⟨h1.symm ▸ hs.1, h2.symm ▸ hs.2⟩, hh ▸ hmov⟩
  · rintro ⟨f, q⟩ hx ⟨f', q'⟩ hx' (e : q.2 = q'.2)
    simp only [mem_coe, mem_filter, mem_sigma, mem_univ, true_and] at hx hx'
    obtain ⟨hq, ⟨he, -⟩, -, hf⟩ := hx
    obtain ⟨hq', ⟨he', -⟩, -, hf'⟩ := hx'
    obtain ⟨hq1, -⟩ := exists_between_of_mem_inversions hf hq
    obtain ⟨hq1', -⟩ := exists_between_of_mem_inversions hf' hq'
    obtain rfl : q = q' := Prod.ext (hq1.trans hq1'.symm) e
    obtain rfl : f = f' := Subtype.ext (funext fun m => by
      have := congrFun (he.trans he'.symm) (Equiv.swap q.1 q.2 m)
      simpa using this)
    rfl
  · intro p hp
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hp
    obtain ⟨⟨h₁, h₂⟩, hs, hm⟩ := hp
    have m₁ : h.1 σ.1 = some p := (mem_moving.1 (hm ▸ mem_insert_self _ _)).1
    have m₂ : h.1 p = some σ.2 :=
      (mem_moving.1 (hm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have hself : ∀ m ∈ h.source, m ≠ σ.1 → m ≠ p → h.1 m = some m := fun m hs h1 h2 =>
      apply_eq_self hs fun j hj => by
        rw [hm, mem_insert, mem_singleton] at hj
        rcases hj with e | e
        exacts [h1 (congrArg Prod.fst e), h2 (congrArg Prod.fst e)]
    have hn : σ.2 ∉ h.source := fun hh => by
      have := hself _ hh hσ.ne' h₂.ne'
      exact h₂.ne (h.inj m₂ this)
    obtain ⟨f1, f2, -⟩ := moveOne_spec hσ (mem_source.2 ⟨_, m₁⟩) hn
    obtain ⟨hi, hmov, hinv⟩ := moving_smooth f2 (p := p) (by
      simp [between, f1, h₁, h₂, mem_source.2 ⟨_, m₂⟩])
    have hh : (moveOne h.source σ hσ hn).smooth (σ.1, p) hi = h :=
      ext_of_source_moving ((smooth_source_target _ hi).1.trans f1) (hmov.trans hm.symm)
    refine ⟨⟨moveOne h.source σ hσ hn, (σ.1, p)⟩, ?_, rfl⟩
    simp only [mem_coe, mem_filter, mem_sigma, mem_univ, true_and]
    refine ⟨hi, ⟨congrArg Subtype.val hh, by rw [hh] at hinv; exact hinv⟩, ?_, f2⟩
    obtain ⟨h1, h2⟩ := smooth_source_target _ hi
    rw [IsSection, ← h1, ← h2, hh]
    exact hs

/-- The differential of a chord between two pairs is the sum of the products of its two halves,
the upper first. -/
theorem differential_chordElement_eq_mul (σ : Fin (4 * k) × Fin (4 * k)) (hσ : σ.1 < σ.2)
    (hM : Z.matching σ.1 ≠ Z.matching σ.2) :
    differential (chordElement Z {σ}) = ∑ p ∈ univ.filter (fun p => σ.1 < p ∧ p < σ.2),
      chordElement Z {(p, σ.2)} * chordElement Z {(σ.1, p)} := by
  rw [differential_chordElement σ hσ]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [mem_filter, mem_univ, true_and] at hp
  rw [chordElement_mul_chordElement (σ := (p, σ.2)) (τ := (σ.1, p)) hσ.ne',
    if_pos ⟨hp.1.ne', hM.symm, fun h => absurd h.1 (not_lt.2 hp.1.le)⟩, Finset.pair_comm]

end MatchedAlgebra

end BorderedFloer
