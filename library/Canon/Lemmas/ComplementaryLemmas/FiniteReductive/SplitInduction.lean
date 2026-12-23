import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.NonsplitInduction
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.StableRadical
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoStableTorus

/-!
# Deligne–Lusztig induction from the split torus of `SL₂` over the field with two elements

The trivial character of the diagonal torus induces the character of the permutation of the three
points of the projective line over the field with two elements, the sum of the trivial character and
the Steinberg character.
-/

noncomputable section

open Matrix ComplementaryLemmas.SLTwoFrobenius

namespace ComplementaryLemmas.DeligneLusztig

variable (k : Type*) [Field k] [CharP k 2]

/-- A matrix over the field with two elements is upper unitriangular if its lower left entry is
zero. -/
theorem fixedEquiv_mem_upperHom_range (g : SpecialLinearGroup (Fin 2) (ZMod 2)) :
    (fixedEquiv k g).1 ∈ upperHom.range ↔ g.1 1 0 = 0 := by
  have hinj : Function.Injective (ZMod.castHom (dvd_refl 2) k) := RingHom.injective _
  constructor
  · rintro ⟨c, hc⟩
    refine hinj ?_
    rw [map_zero]
    exact (congrArg (fun x ↦ x.1 1 0) hc).symm
  · intro h
    have h' : ∀ g : SpecialLinearGroup (Fin 2) (ZMod 2),
        g.1 1 0 = 0 → g.1 0 0 = 1 ∧ g.1 1 1 = 1 := by
      decide
    refine ⟨.ofAdd (ZMod.castHom (dvd_refl 2) k (g.1 0 1)), ?_⟩
    ext i j
    change _ = ZMod.castHom (dvd_refl 2) k (g.1 i j)
    fin_cases i <;> fin_cases j
    · exact ((congrArg _ (h' g h).1).trans (map_one _)).symm
    · rfl
    · exact ((congrArg _ h).trans (map_zero _)).symm
    · exact ((congrArg _ (h' g h).2).trans (map_one _)).symm

/-- A function induced from the trivial group. -/
theorem bimoduleInduction_one_of_subsingleton {G H K : Type*} [Group G] [Group H] {_ : Fintype H}
    [Subsingleton H] [Field K] (μ : G × H → K) (g : G) :
    bimoduleInduction μ (fun _ ↦ 1) g = μ (g, 1) := by
  change (Fintype.card H : K)⁻¹ * ∑ l, μ (g, l⁻¹) * 1 = _
  rw [Fintype.card_eq_one_iff.2 ⟨1, fun _ ↦ Subsingleton.elim _ _⟩, Fintype.sum_subsingleton _ 1,
    inv_one, Nat.cast_one, inv_one, one_mul, mul_one]

/-- The diagonal torus has one point over the field with two elements. -/
theorem subsingleton_split :
    Subsingleton (diagHom.range.subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _))) := by
  refine ⟨fun x y ↦ ?_⟩
  have h (x : diagHom.range.subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _))) : x = 1 := by
    obtain ⟨a, ha⟩ := x.2
    have h1 := congrArg (fun x ↦ x.1 0 0) x.1.2
    have h2 : (a : k) ^ 2 = a := by
      have ha' : x.1.1 = diagHom a := ha.symm
      rw [ha'] at h1
      exact h1
    have h3 : a = 1 := Units.ext (mul_left_cancel₀ a.ne_zero 
      (by rw [Units.val_one, mul_one, ← pow_two, h2]))
    exact Subtype.ext (Subtype.ext (ha.symm.trans (by rw [h3, map_one]; rfl)))
  rw [h x, h y]

variable [IsAlgClosed k] (K : Type*) [Field K] [CharZero K]

/-- The values of the function that is induced from the trivial character of the diagonal torus. -/
theorem deligneLusztigInduction_split (g : SpecialLinearGroup (Fin 2) (ZMod 2)) :
    deligneLusztigInduction (squareEntries k) upperHom.range diagHom.range K (fun _ ↦ 1)
      (fixedEquiv k g) = if g = 1 then 3 else if g * g = 1 then 1 else 0 := by
  let _ := Fintype.ofFinite ((squareEntries k).eqLocus (MonoidHom.id _))
  have h : deligneLusztigInduction (squareEntries k) upperHom.range diagHom.range K =
      harishChandraInduction K (upperHom.range.subgroupOf _) (diagHom.range.subgroupOf _) := by
    refine deligneLusztigInduction_root_eq_harishChandraInduction K one_lt_two
      (CharP.cast_eq_zero k 2) (x := upperHom) ?_ ?_ ?_
    · intro x y h
      exact congrArg (fun x ↦ x.1 0 1) h
    · exact map_upperHom fun x ↦ frobenius_def 2 x
    · rintro _ ⟨a, rfl⟩
      refine ⟨((a : k) ^ 2)⁻¹, inv_ne_zero (pow_ne_zero 2 a.ne_zero), fun b ↦ ?_⟩
      rw [mul_assoc, inv_mul_eq_iff_eq_mul, diagHom_mul_upperHom,
        mul_inv_cancel_left₀ (pow_ne_zero 2 a.ne_zero)]
  have := subsingleton_split k
  rw [h, harishChandraInduction]
  refine (bimoduleInduction_one_of_subsingleton _ _).trans ?_
  have h1 : Nat.card (upperHom.range.subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _))) =
      Nat.card {x : SpecialLinearGroup (Fin 2) (ZMod 2) // x.1 1 0 = 0} :=
    (Nat.card_congr ((fixedEquiv k).toEquiv.subtypeEquiv fun x ↦
      (fixedEquiv_mem_upperHom_range k x).symm)).symm
  have h2 : Nat.card {x : (squareEntries k).eqLocus (MonoidHom.id _) //
      x⁻¹ * fixedEquiv k g * x * ((1 : diagHom.range.subgroupOf ((squareEntries k).eqLocus
        (MonoidHom.id _))) : (squareEntries k).eqLocus (MonoidHom.id _)) ∈
          upperHom.range.subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _))} =
      Nat.card {x : SpecialLinearGroup (Fin 2) (ZMod 2) // (x⁻¹ * g * x).1 1 0 = 0} := by
    refine (Nat.card_congr ((fixedEquiv k).toEquiv.subtypeEquiv fun x ↦ ?_)).symm
    rw [← fixedEquiv_mem_upperHom_range k, OneMemClass.coe_one, mul_one, map_mul, map_mul, map_inv]
    rfl
  rw [harishChandraCharacter, h1, h2]
  have h3 : ∀ g : SpecialLinearGroup (Fin 2) (ZMod 2),
      Fintype.card {x : SpecialLinearGroup (Fin 2) (ZMod 2) // (x⁻¹ * g * x).1 1 0 = 0} =
        if g = 1 then 6 else if g * g = 1 then 2 else 0 := by
    decide
  have h4 : Fintype.card {x : SpecialLinearGroup (Fin 2) (ZMod 2) // x.1 1 0 = 0} = 2 := by decide
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h3, h4]
  split_ifs <;> norm_num

end ComplementaryLemmas.DeligneLusztig
