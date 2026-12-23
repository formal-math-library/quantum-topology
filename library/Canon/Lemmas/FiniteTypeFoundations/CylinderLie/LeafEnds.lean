/-
Twists of legs with ends, below and above the twists of the bands.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LeafMoves
import Canon.Lemmas.Braid.Combing.Generation

/-!
# Twists with ends, below and above

`ℓ` bands and the legs of leaves are read in the order of two braids, in which the first `K`
places are the lower and the upper ends and the legs follow them.  Twists of legs with legs and
with ends have the linking of the conjugate of a braid of these first places put below the bands
and of one put above them.

## Main results

* `FiniteTypeFoundations.PureBraid.sameLinking_conjNormal_pureA`: a twist in another order.
* `FiniteTypeFoundations.PureBraid.exists_sameLinking_ends`: the twists below and above.
* `FiniteTypeFoundations.PureBraid.sameLinking_slide`: slid twists in another order.
-/

open Braid Braid.BraidGroup Braid.PureBraidGroup Braid.Combing

noncomputable section

namespace FiniteTypeFoundations.PureBraid

variable {ℓ N : ℕ}

/-- The commutators are the pure braids of depth one. -/
private theorem mem_pureLCS_one_iff {x : ↥(PureBraidGroup N)} :
    x ∈ pureLCS N 1 ↔ Abelianization.of x = 1 := by
  rw [← MonoidHom.mem_ker, Abelianization.ker_of, pureLCS, Subgroup.top_lowerCentralSeries_one]

/-- **A twist with a leg read in another order**: the twist of the strands in their places. -/
theorem sameLinking_conjNormal_pureA (β : BraidGroup N) {a b : Fin N}
    (h : ℓ ≤ a.val ∨ ℓ ≤ b.val) :
    SameLinking ℓ (MulAut.conjNormal β⁻¹ (pureA (toPerm N β a) (toPerm N β b))) (pureA a b) := by
  obtain ⟨q, hq, e⟩ := exists_conj_A β⁻¹ (toPerm N β a) (toPerm N β b)
  have hz : MulAut.conjNormal β⁻¹ (pureA (toPerm N β a) (toPerm N β b)) =
      ⟨q, hq⟩ * pureA a b * (⟨q, hq⟩ : ↥(PureBraidGroup N))⁻¹ := by
    rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at e
    exact Subtype.ext (by rw [MulAut.conjNormal_apply]; exact e)
  refine ⟨?_, fun r hr => ?_⟩
  · rw [mem_pureLCS_one_iff, hz]
    simp [mul_comm (Abelianization.of (⟨q, hq⟩ : ↥(PureBraidGroup N)))]
  · rw [hz, map_mul, map_mul, map_inv, hr a b (pureA a b) rfl, if_pos h]
    group

/-- **Twists with ends go below and above the twists of the bands.** -/
theorem exists_sameLinking_ends {K K' : ℕ}
    (hN : K' ≤ N) (gB gT : BraidGroup N) (hlB : ∀ b : Fin N, ℓ ≤ b.val →
      K ≤ (toPerm N gB b).val ∧ (toPerm N gB b).val < K')
    (hlT : ∀ b : Fin N, ℓ ≤ b.val → K ≤ (toPerm N gT b).val ∧ (toPerm N gT b).val < K')
    (x₀ : ↥(PureBraidGroup N)) (l : List (Fin N × Fin N × Bool))
    (hl : ∀ z ∈ l, ℓ ≤ z.2.1.val ∧
      ((toPerm N gB z.1).val < K' ∨ (toPerm N gT z.1).val < K')) :
    ∃ xB xT : ↥(PureBraidGroup K'),
      xB ∈ Subgroup.closure {z | ∃ a b : Fin K', K ≤ b.val ∧ z = pureA a b} ∧
      xT ∈ Subgroup.closure {z | ∃ a b : Fin K', K ≤ b.val ∧ z = pureA a b} ∧
      SameLinking ℓ (x₀ * twists l)
        (MulAut.conjNormal gT⁻¹ (PureBraidGroup.inclLE hN xT) * x₀ *
          MulAut.conjNormal gB⁻¹ (PureBraidGroup.inclLE hN xB)) := by
  have aux : ∀ l : List (Fin N × Fin N × Bool), (∀ z ∈ l, ℓ ≤ z.2.1.val ∧
        ((toPerm N gB z.1).val < K' ∨ (toPerm N gT z.1).val < K')) →
      ∃ xB xT : ↥(PureBraidGroup K'),
        xB ∈ Subgroup.closure {z | ∃ a b : Fin K', K ≤ b.val ∧ z = pureA a b} ∧
        xT ∈ Subgroup.closure {z | ∃ a b : Fin K', K ≤ b.val ∧ z = pureA a b} ∧
        Abelianization.of (twists l) =
          Abelianization.of (MulAut.conjNormal gT⁻¹ (PureBraidGroup.inclLE hN xT)) *
            Abelianization.of (MulAut.conjNormal gB⁻¹ (PureBraidGroup.inclLE hN xB)) ∧
        ∀ r : ↥(PureBraidGroup N) →* ↥(PureBraidGroup N),
          (∀ a b : Fin N, ∀ z : ↥(PureBraidGroup N), (z : BraidGroup N) = A a b →
            r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z) →
          r (twists l) = 1 ∧ r (MulAut.conjNormal gT⁻¹ (PureBraidGroup.inclLE hN xT)) = 1 ∧
            r (MulAut.conjNormal gB⁻¹ (PureBraidGroup.inclLE hN xB)) = 1 := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨1, 1, one_mem _, one_mem _, by simp [twists], by simp [twists]⟩
    | cons z l ih =>
      intro hl
      obtain ⟨a, b, σ⟩ := z
      obtain ⟨xB, xT, hxB, hxT, hab, hr⟩ := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
      obtain ⟨hb, ha⟩ := hl (a, b, σ) List.mem_cons_self
      let d : ↥(PureBraidGroup N) := if σ then pureA a b else (pureA a b)⁻¹
      have hd : twists ((a, b, σ) :: l) = d * twists l := by simp [twists, d]
      -- the twist in the order of one of the braids
      have key : ∀ (β : BraidGroup N) (hba : (toPerm N β a).val < K')
          (hbb : (toPerm N β b).val < K') (hbK : K ≤ (toPerm N β b).val),
          ∃ p ∈ Subgroup.closure {z | ∃ a b : Fin K', K ≤ b.val ∧ z = pureA a b},
            Abelianization.of (MulAut.conjNormal β⁻¹ (PureBraidGroup.inclLE hN p)) =
              Abelianization.of d ∧
            ∀ r : ↥(PureBraidGroup N) →* ↥(PureBraidGroup N),
              (∀ a b : Fin N, ∀ z : ↥(PureBraidGroup N), (z : BraidGroup N) = A a b →
                r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z) →
              r d = 1 ∧ r (MulAut.conjNormal β⁻¹ (PureBraidGroup.inclLE hN p)) = 1 := by
        intro β hba hbb hbK
        let p : ↥(PureBraidGroup K') := pureA ⟨_, hba⟩ ⟨_, hbb⟩
        have hp : PureBraidGroup.inclLE hN p = pureA (toPerm N β a) (toPerm N β b) :=
          (inclLE_mk_A hN _ _).trans rfl
        obtain ⟨h₁, h₂⟩ := sameLinking_conjNormal_pureA β (a := a) (Or.inr hb)
        rw [mem_pureLCS_one_iff, map_mul, map_inv, inv_mul_eq_one] at h₁
        have hr₁ : ∀ r : ↥(PureBraidGroup N) →* ↥(PureBraidGroup N),
            (∀ a b : Fin N, ∀ z : ↥(PureBraidGroup N), (z : BraidGroup N) = A a b →
              r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z) → r (pureA a b) = 1 :=
          fun r hr => by rw [hr a b _ rfl, if_pos (Or.inr hb)]
        have hmem : p ∈ Subgroup.closure {z | ∃ a b : Fin K', K ≤ b.val ∧ z = pureA a b} :=
          Subgroup.subset_closure ⟨_, _, hbK, rfl⟩
        have h₂' : ∀ r : ↥(PureBraidGroup N) →* ↥(PureBraidGroup N),
            (∀ a b : Fin N, ∀ z : ↥(PureBraidGroup N), (z : BraidGroup N) = A a b →
              r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z) →
            r (MulAut.conjNormal β⁻¹ (PureBraidGroup.inclLE hN p)) = 1 := fun r hr => by
          rw [hp, h₂ r hr, hr₁ r hr]
        rw [← hp] at h₁
        cases σ
        · refine ⟨p⁻¹, inv_mem hmem, ?_, fun r hr => ⟨?_, ?_⟩⟩
          · simp only [d, Bool.false_eq_true, if_false, map_inv (PureBraidGroup.inclLE hN),
              map_inv (MulAut.conjNormal β⁻¹), map_inv Abelianization.of, h₁]
          · simp [d, hr₁ r hr]
          · rw [map_inv (PureBraidGroup.inclLE hN), map_inv (MulAut.conjNormal β⁻¹), map_inv r,
              h₂' r hr, inv_one]
        · exact ⟨p, hmem, by simp only [d, if_true, h₁], fun r hr =>
            ⟨by simp [d, hr₁ r hr], h₂' r hr⟩⟩
      rcases ha with ha | ha
      · obtain ⟨p, hp, hpab, hpr⟩ := key gB ha (hlB b hb).2 (hlB b hb).1
        refine ⟨p * xB, xT, mul_mem hp hxB, hxT, ?_, fun r hr' => ?_⟩
        · simp only [hd, map_mul, hab, hpab]
          exact mul_left_comm _ _ _
        · obtain ⟨h₁, h₂, h₃⟩ := hr r hr'
          obtain ⟨h₄, h₅⟩ := hpr r hr'
          exact ⟨by rw [hd, map_mul, h₁, h₄, mul_one], h₂,
            by rw [map_mul (PureBraidGroup.inclLE hN), map_mul (MulAut.conjNormal gB⁻¹),
              map_mul r, h₅, h₃, mul_one]⟩
      · obtain ⟨p, hp, hpab, hpr⟩ := key gT ha (hlT b hb).2 (hlT b hb).1
        refine ⟨xB, p * xT, hxB, mul_mem hp hxT, ?_, fun r hr' => ?_⟩
        · simp only [hd, map_mul, hab, hpab]
          exact (mul_assoc _ _ _).symm
        · obtain ⟨h₁, h₂, h₃⟩ := hr r hr'
          obtain ⟨h₄, h₅⟩ := hpr r hr'
          exact ⟨by rw [hd, map_mul, h₁, h₄, mul_one], by rw [map_mul (PureBraidGroup.inclLE hN),
            map_mul (MulAut.conjNormal gT⁻¹), map_mul r, h₅, h₂, mul_one], h₃⟩
  obtain ⟨xB, xT, hxB, hxT, hab, hr⟩ := aux l hl
  refine ⟨xB, xT, hxB, hxT, ?_, fun r hr' => ?_⟩
  · rw [mem_pureLCS_one_iff, map_mul, map_inv, inv_mul_eq_one]
    simp only [map_mul, hab]
    rw [← mul_assoc, mul_comm (Abelianization.of x₀)]
  · obtain ⟨h₁, h₂, h₃⟩ := hr r hr'
    rw [map_mul, map_mul r _ (MulAut.conjNormal gB⁻¹ _), map_mul r _ x₀, h₁, h₂, h₃, one_mul]

/-- **Slid twists read in another order** are linked and forgotten as they were, below and above
any braid. -/
theorem sameLinking_slide (β : BraidGroup N) {u v w : Fin N} (hw : ℓ ≤ w.val) (e : ℤ)
    (x : ↥(PureBraidGroup N)) :
    let d := MulAut.conjNormal β⁻¹
      ((pureA (toPerm N β u) (toPerm N β w) * pureA (toPerm N β v) (toPerm N β w)) ^ e)
    SameLinking ℓ (x * (pureA u w * pureA v w) ^ e) (x * d) ∧
      SameLinking ℓ (x * (pureA u w * pureA v w) ^ e) (d * x) := by
  intro d
  obtain ⟨hu₁, hu₂⟩ := sameLinking_conjNormal_pureA β (a := u) (Or.inr hw)
  obtain ⟨hv₁, hv₂⟩ := sameLinking_conjNormal_pureA β (a := v) (Or.inr hw)
  rw [mem_pureLCS_one_iff, map_mul, map_inv, inv_mul_eq_one] at hu₁ hv₁
  have hab : Abelianization.of d = Abelianization.of ((pureA u w * pureA v w) ^ e) := by
    simp only [d, map_zpow (MulAut.conjNormal β⁻¹), map_mul (MulAut.conjNormal β⁻¹),
      map_zpow Abelianization.of, map_mul Abelianization.of, hu₁, hv₁]
  have hr : ∀ r : ↥(PureBraidGroup N) →* ↥(PureBraidGroup N),
      (∀ a b : Fin N, ∀ z : ↥(PureBraidGroup N), (z : BraidGroup N) = A a b →
        r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z) →
      r ((pureA u w * pureA v w) ^ e) = 1 ∧ r d = 1 := fun r hr => by
    have h : ∀ a, r (pureA a w) = 1 := fun a => by rw [hr a w _ rfl, if_pos (Or.inr hw)]
    refine ⟨by rw [map_zpow, map_mul, h, h, one_mul, one_zpow], ?_⟩
    simp only [d, map_zpow (MulAut.conjNormal β⁻¹), map_mul (MulAut.conjNormal β⁻¹), map_zpow r,
      map_mul r, hu₂ r hr, hv₂ r hr, h, one_mul, one_zpow]
  constructor <;> refine ⟨?_, fun r hr' => ?_⟩
  · rw [mem_pureLCS_one_iff, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, hab]
  · rw [map_mul, map_mul, (hr r hr').1, (hr r hr').2]
  · rw [mem_pureLCS_one_iff, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, hab, mul_comm]
  · rw [map_mul, map_mul, (hr r hr').1, (hr r hr').2, mul_one, one_mul]

end FiniteTypeFoundations.PureBraid

end
