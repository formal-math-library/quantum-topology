import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Alternating bicharacters of finite commutative groups

An alternating bicharacter `b` of a finite commutative group is the phase `c(g, h) / c(h, g)` of a
2-cocycle `c`: write the group as a product of cyclic groups, and let `c` be the part of `b` above
the diagonal.

## Main results

* `ComplementaryLemmas.exists_eq_div_swap`: the 2-cocycle of an alternating bicharacter.
-/

namespace ComplementaryLemmas

variable {G M : Type*} [CommGroup G] [CommGroup M] {b : G →* G →* M}

private theorem mul_swap (hb : ∀ g, b g g = 1) (g h : G) : b g h * b h g = 1 := by
  have := hb (g * h)
  simpa only [map_mul, MonoidHom.mul_apply, hb, one_mul, mul_one, mul_comm] using this

section Pi

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
  (e : G ≃* ((i : ι) → Multiplicative (ZMod (n i))))

/-- The projection of a product of cyclic groups to one of the factors. -/
private def proj (i : ι) : G →* G :=
  e.symm.toMonoidHom.comp ((MonoidHom.mulSingle _ i).comp ((Pi.evalMonoidHom _ i).comp
    e.toMonoidHom))

private theorem prod_proj (g : G) : ∏ i, proj e i g = g := by
  refine e.injective ?_
  rw [map_prod]
  exact (Finset.prod_congr rfl fun i _ => e.apply_symm_apply _).trans
    (Finset.univ_prod_mulSingle (e g))

omit [Fintype ι] in
private theorem proj_proj (hb : ∀ g, b g g = 1) (i : ι) (g h : G) :
    b (proj e i g) (proj e i h) = 1 := by
  have key (g : G) : ∃ k : ℤ, proj e i g = e.symm (Pi.mulSingle i (.ofAdd 1)) ^ k := by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (e g i).toAdd
    refine ⟨k, ?_⟩
    rw [← map_zpow, ← Pi.mulSingle_zpow, ← ofAdd_zsmul, zsmul_one, hk]
    rfl
  obtain ⟨k, hk⟩ := key g
  obtain ⟨l, hl⟩ := key h
  rw [hk, hl, map_zpow, map_zpow, MonoidHom.zpow_apply, hb, one_zpow, one_zpow]

include e in
private theorem exists_bihom (hb : ∀ g, b g g = 1) :
    ∃ c : G →* G →* M, ∀ g h, b g h = c g h / c h g := by
  let s (i : ι) : ℕ := Fintype.equivFin ι i
  have hs : s.Injective := Fin.val_injective.comp (Fintype.equivFin ι).injective
  refine ⟨∏ i, ∏ j, if s i < s j then (b.compl₂ (proj e j)).comp (proj e i) else 1,
    fun g h => eq_div_of_mul_eq' ?_⟩
  have hc (g h : G) : (∏ i, ∏ j, if s i < s j then (b.compl₂ (proj e j)).comp (proj e i) else 1 :
      G →* G →* M) g h = ∏ i, ∏ j, if s i < s j then b (proj e i g) (proj e j h) else 1 := by
    simp only [MonoidHom.finsetProd_apply, apply_ite (fun f : G →* G →* M => f g h)]
    rfl
  have hb' : b g h = ∏ i, ∏ j, b (proj e i g) (proj e j h) := by
    conv_lhs => rw [← prod_proj e g, ← prod_proj e h]
    simp only [map_prod, MonoidHom.finsetProd_apply]
    exact Finset.prod_comm
  rw [hb', hc, hc, Finset.prod_comm (f := fun i j => if s i < s j then _ else _),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy (s i) (s j) with h | h | h
  · rw [if_pos h, if_neg h.not_gt, mul_one]
  · rw [hs h, if_neg (lt_irrefl _), mul_one, proj_proj e hb, if_neg (lt_irrefl _)]
  · rw [if_pos h, if_neg h.not_gt, mul_swap hb]

end Pi

/-- **An alternating bicharacter of a finite commutative group is the phase of a 2-cocycle**, and
this 2-cocycle can be taken multiplicative in both variables. -/
theorem exists_eq_div_swap [Finite G] (hb : ∀ g, b g g = 1) :
    ∃ c : G →* G →* M, (∀ g h l, c (g * h) l * c g h = c h l * c g (h * l)) ∧
      ∀ g h, b g h = c g h / c h g := by
  classical
  obtain ⟨ι, _, n, -, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  obtain ⟨c, hc⟩ := exists_bihom e hb
  refine ⟨c, fun g h l => ?_, hc⟩
  rw [map_mul, map_mul, MonoidHom.mul_apply, mul_comm (c g l), mul_assoc, mul_comm (c g l)]

end ComplementaryLemmas
