/-
Representations of the presented elliptic braid group of the torus from punctured-torus relations.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Generators
import Canon.Topology.EllipticBraid.Presentation

/-!
# The presented braid group of the torus from the relations at the last point

Number the `n + 1` points from the other end, so that `T i` is `c (n - 1 - i)` and `x`, `y` are the
loops of the point `0`. The relations `GenRel c x y` of the punctured torus and the single relation
`x⁻¹ y x y⁻¹ = pointLoop T n` then give a homomorphism out of `EllipticBraid.TorusBraidGroup`
(`GenRel.exists_torusBraidGroup_hom`).
-/

open EllipticBraidRelations

namespace PuncturedTorusBraid

variable {G : Type*} [Group G] {n : ℕ}

namespace GenRel

variable {c : Fin n → G} {x y : G} (h : GenRel c x y)
include h

/-- The braid relation from the last point. -/
theorem braid_fromLast {i : ℕ} (hi : i + 1 < n) :
    fromLast c i * fromLast c (i + 1) * fromLast c i =
      fromLast c (i + 1) * fromLast c i * fromLast c (i + 1) := by
  rw [fromLast_of_lt c (by omega : i < n), fromLast_of_lt c hi]
  exact (h.braid.braid _ _ (show n - 1 - (i + 1) + 1 = n - 1 - i by omega)).symm

/-- The far commutation from the last point. -/
theorem commute_fromLast {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < n) :
    Commute (fromLast c i) (fromLast c j) := by
  rw [fromLast_of_lt c (by omega : i < n), fromLast_of_lt c hj]
  exact (h.braid.comm _ _ (show n - 1 - j + 2 ≤ n - 1 - i by omega) : Commute _ _).symm

/-- A representation of the presented braid group of the closed torus, with the values at all
generators, from the commutation of the product of the second loops with the first. -/
theorem exists_torusBraidGroup_hom_of_commute
    (hY : Commute (loopProd (fromLast c) y (n + 1)) x) :
    ∃ ρ : EllipticBraid.TorusBraidGroup (n + 1) →* G,
      (∀ i : Fin (n + 1 - 1), ρ (PresentedGroup.of (EllipticBraid.Generator.T i)) =
        c ⟨n - 1 - i, by omega⟩) ∧
      ∀ j : Fin (n + 1), ρ (PresentedGroup.of (EllipticBraid.Generator.X j)) =
          loopGen (fromLast c) x j ∧
        ρ (PresentedGroup.of (EllipticBraid.Generator.Y j)) = loopGen (fromLast c) y j := by
  set T := fromLast c
  have hb : ∀ i, i + 1 < n → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1) :=
    fun i hi => h.braid_fromLast hi
  have hc : ∀ i j, i + 2 ≤ j → j < n → Commute (T i) (T j) :=
    fun i j hij hj => h.commute_fromLast hij hj
  have hT : ∀ {i : ℕ}, 1 ≤ i → i < n → ∀ {z : G},
      (∀ l : Fin n, (l : ℕ) + 1 < n → Commute (c l) z) → Commute (T i) z := by
    intro i h1 hi z hz
    rw [show T i = _ from fromLast_of_lt c hi]
    exact hz _ (show n - 1 - i + 1 < n by omega)
  have hx := fun i h1 hi => hT (i := i) h1 hi h.comm_x
  have hy := fun i h1 hi => hT (i := i) h1 hi h.comm_y
  have h0 : ∀ (hn : 0 < n), T 0 = c ⟨n - 1, by omega⟩ := fun hn => by
    rw [show T 0 = _ from fromLast_of_lt c hn]; rfl
  have hx0 : 0 < n → T 0 * x * T 0 * x = x * T 0 * x * T 0 := fun hn => by
    rw [h0 hn]; exact h.refl_x _ (show n - 1 + 1 = n by omega)
  have hy0 : 0 < n → T 0 * y * T 0 * y = y * T 0 * y * T 0 := fun hn => by
    rw [h0 hn]; exact h.refl_y _ (show n - 1 + 1 = n by omega)
  have hxy : 0 < n → T 0 * y * T 0 * x = x * T 0 * y * (T 0)⁻¹ := fun hn => by
    rw [h0 hn]; exact h.cross _ (show n - 1 + 1 = n by omega)
  let f : EllipticBraid.Generator (n + 1) → G :=
    Sum.elim (fun i => loopGen T x i) (Sum.elim (fun i => loopGen T y i) (fun i => T i))
  have hf : ∀ r ∈ EllipticBraid.TorusBraidGroup.relators (n + 1), FreeGroup.lift f r = 1 := by
    intro r hr
    have e : ∀ a b : FreeGroup (EllipticBraid.Generator (n + 1)),
        FreeGroup.lift f a = FreeGroup.lift f b →
          FreeGroup.lift f (EllipticBraid.TorusBraidGroup.rel a b) = 1 := fun a b hab => by
      rw [EllipticBraid.TorusBraidGroup.rel, map_mul, map_inv, hab, mul_inv_cancel]
    rcases hr with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
      ⟨i, j, h1, h2, rfl | rfl⟩ | ⟨i, a, b, ha, hb', rfl | rfl⟩ | ⟨i, a, b, hi, ha, hb', rfl⟩ |
      ⟨i, rfl⟩
    all_goals
      refine e _ _ ?_
      simp only [map_mul, map_pow, map_list_prod, List.map_ofFn, Function.comp_def,
        FreeGroup.lift_apply_of, f, Sum.elim_inl, Sum.elim_inr]
    · exact commute_loopGen_loopGen hb hc hx hx0 (by omega) (by omega)
    · exact commute_loopGen_loopGen hb hc hy hy0 (by omega) (by omega)
    · rw [← hij]; exact hb i (by omega)
    · exact hc i j hij (by omega)
    · rcases Nat.lt_or_gt_of_ne h1 with hlt | hgt
      · exact commute_T_loopGen_of_lt hc hx hlt (by omega)
      · exact commute_T_loopGen_of_add_two_le hb hc hx (by omega) (by omega)
    · rcases Nat.lt_or_gt_of_ne h1 with hlt | hgt
      · exact commute_T_loopGen_of_lt hc hy hlt (by omega)
      · exact commute_T_loopGen_of_add_two_le hb hc hy (by omega) (by omega)
    · rw [ha, hb', loopGen_succ]
    · rw [ha, hb', loopGen_succ]
    · rw [ha, hb', hi]
      exact mul_loopGen_one (hxy (by omega))
    · have hprod : ∀ l, (List.ofFn fun j : Fin l => loopGen T y j).prod = loopProd T y l := by
        intro l
        induction l with
        | zero => simp
        | succ l ih =>
          rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, loopProd_succ]
          simp [ih]
      rw [hprod (n + 1)]
      exact commute_loopProd_loopGen hb hc hy hy0 hY (by omega)
  refine ⟨PresentedGroup.toGroup hf, fun i => ?_, fun j => ⟨?_, ?_⟩⟩
  · rw [PresentedGroup.toGroup.of]
    exact fromLast_of_lt c (by omega)
  · rw [PresentedGroup.toGroup.of]; rfl
  · rw [PresentedGroup.toGroup.of]; rfl

/-- The relation of the closed torus in two forms: the product of the second loops of all points
commutes with the first loop of the last point, or the commutator of the two loops of the last point
is its loop around the others. -/
theorem commute_loopProd_iff :
    Commute (loopProd (fromLast c) y (n + 1)) x ↔
      x⁻¹ * y * x * y⁻¹ = pointLoop (fromLast c) n := by
  have hz : ∀ z : G, (∀ l : Fin n, (l : ℕ) + 1 < n → Commute (c l) z) →
      ∀ i, 1 ≤ i → i < n → Commute (fromLast c i) z := fun z hz i _ hi => by
    rw [fromLast_of_lt c hi]
    exact hz _ (show n - 1 - i + 1 < n by omega)
  refine EllipticBraidRelations.commute_loopProd_iff (T := fromLast c)
    (fun i hi => h.braid_fromLast hi) (fun i j hij hj => h.commute_fromLast hij hj)
    (hz x h.comm_x) (hz y h.comm_y) (fun hn => ?_) fun hn => ?_
  · rw [fromLast_of_lt c hn]
    exact h.refl_y _ (show n - 1 - 0 + 1 = n by omega)
  · rw [fromLast_of_lt c hn]
    exact h.cross _ (show n - 1 - 0 + 1 = n by omega)

/-- A representation of the presented braid group of the closed torus. -/
theorem exists_torusBraidGroup_hom
    (hclosed : x⁻¹ * y * x * y⁻¹ = pointLoop (fromLast c) n) :
    ∃ ρ : EllipticBraid.TorusBraidGroup (n + 1) →* G,
      (∀ i : Fin (n + 1 - 1), ρ (PresentedGroup.of (EllipticBraid.Generator.T i)) =
        c ⟨n - 1 - i, by omega⟩) ∧
      ρ (PresentedGroup.of (EllipticBraid.Generator.X 0)) = x ∧
      ρ (PresentedGroup.of (EllipticBraid.Generator.Y 0)) = y := by
  obtain ⟨ρ, hT, hXY⟩ :=
    h.exists_torusBraidGroup_hom_of_commute (h.commute_loopProd_iff.2 hclosed)
  exact ⟨ρ, hT, (hXY 0).1, (hXY 0).2⟩

end GenRel

end PuncturedTorusBraid
