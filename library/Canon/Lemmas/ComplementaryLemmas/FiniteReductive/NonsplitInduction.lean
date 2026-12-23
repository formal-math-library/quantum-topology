import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.NonsplitTorus
import Mathlib.Algebra.Field.ZMod

/-!
# Deligne–Lusztig induction from the non-split torus of `SL₂` over the field with two elements

The functions on the three points of the non-split torus over the field with two elements are
induced to `SL₂(𝔽₂)`, a group with six elements; their values depend on the order of an element.
-/

noncomputable section

open Matrix

namespace ComplementaryLemmas.DeligneLusztig

variable (k : Type*) [Field k] [CharP k 2]

theorem map_castHom_mem (g : SpecialLinearGroup (Fin 2) (ZMod 2)) :
    SpecialLinearGroup.map (ZMod.castHom dvd_rfl k) g ∈
      (squareEntries k).eqLocus (MonoidHom.id _) := by
  ext i j
  refine (squareEntries_apply _ i j).trans ?_
  change ZMod.castHom dvd_rfl k (g.1 i j) ^ 2 = ZMod.castHom dvd_rfl k (g.1 i j)
  rw [← map_pow]
  congr 1
  generalize g.1 i j = a
  revert a
  decide

/-- The group `SL₂(𝔽₂)` consists of the fixed points of the Frobenius endomorphism. -/
def fixedEquiv : SpecialLinearGroup (Fin 2) (ZMod 2) ≃*
    (squareEntries k).eqLocus (MonoidHom.id _) :=
  MulEquiv.ofBijective
    ((SpecialLinearGroup.map (ZMod.castHom dvd_rfl k)).codRestrict _ (map_castHom_mem k)) <| by
    have hinj : Function.Injective (ZMod.castHom (dvd_refl 2) k) := RingHom.injective _
    constructor
    · intro g h e
      ext i j
      refine hinj ?_
      exact congrArg (fun x ↦ x.1.1 i j) e
    · rintro ⟨x, hx⟩
      have h (i j) : ∃ a : ZMod 2, ZMod.castHom (dvd_refl 2) k a = x.1 i j := by
        have h2 : x.1 i j ^ 2 = x.1 i j := congrArg (fun x ↦ x.1 i j) hx
        obtain h0 | h1 := mul_eq_zero.1 (show x.1 i j * (x.1 i j - 1) = 0 by linear_combination h2)
        · exact ⟨0, by rw [h0, map_zero]⟩
        · exact ⟨1, by rw [map_one, sub_eq_zero.1 h1]⟩
      choose a ha using h
      have hdet := x.det_coe
      refine ⟨⟨of a, hinj ?_⟩, Subtype.ext (Subtype.ext (Matrix.ext ha))⟩
      rw [det_fin_two] at hdet ⊢
      simp only [of_apply, map_sub, map_mul, ha, map_one, hdet]

instance : Finite ((squareEntries k).eqLocus (MonoidHom.id _)) :=
  .of_equiv _ (fixedEquiv k).toEquiv

variable {k} {ω α β : k} (hω : ω ^ 2 + ω + 1 = 0) (hα : α ^ 3 = 1) (hβ : β ^ 3 = 1)

theorem exchange_conj_diagonalPoint :
    exchange * squareEntries k (diagonalPoint hα) * exchange = diagonalPoint hα := by
  ext i j
  change (exchange * squareEntries k (diagonalPoint hα) * exchange).1 i j = (diagonalPoint hα).1 i j
  simp only [coe_mul_apply, squareEntries_apply]
  fin_cases i <;> fin_cases j <;> simp [exchange, diagonalPoint]
  linear_combination α * hα

theorem squareEntries_torusPoint :
    squareEntries k (torusPoint hω hα) = torusPoint hω hα := by
  have h := exchange_conj_diagonalPoint hα
  rw [torusPoint, map_mul, map_mul, map_inv, squareEntries_base]
  nth_rw 2 [← h]
  rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_right exchange_mul_exchange]
  simp only [mul_assoc]

theorem torusPoint_mul (h : (α * β) ^ 3 = 1) :
    torusPoint hω hα * torusPoint hω hβ = torusPoint hω h := by
  have h' : diagonalPoint hα * diagonalPoint hβ = diagonalPoint h := by
    ext i j
    change (diagonalPoint hα * diagonalPoint hβ).1 i j = (diagonalPoint h).1 i j
    rw [coe_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [diagonalPoint, mul_pow]
  rw [torusPoint, torusPoint, torusPoint, ← h']
  simp [mul_assoc]

theorem torusPoint_injective (h : torusPoint hω hα = torusPoint hω hβ) : α = β := by
  rw [torusPoint, torusPoint, mul_left_inj, mul_right_inj] at h
  exact congrArg (fun x ↦ x.1 1 1) h

theorem exists_eq_torusPoint {l : SpecialLinearGroup (Fin 2) k} (hl : l ∈ nonsplitTorus hω)
    (hF : squareEntries k l = l) : ∃ (α : k) (hα : α ^ 3 = 1), l = torusPoint hω hα := by
  obtain ⟨d, ⟨h01, h10⟩, rfl⟩ := hl
  have h : exchange * squareEntries k d * exchange = d := by
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, map_mul, map_inv,
      squareEntries_base, _root_.mul_inv_rev, inv_eq_of_mul_eq_one_right exchange_mul_exchange]
      at hF
    exact mul_right_cancel (b := (base hω)⁻¹) (mul_left_cancel (a := base hω)
      (by simpa only [mul_assoc] using hF))
  have h00 : d.1 1 1 ^ 2 = d.1 0 0 := by
    have := congrArg (fun x ↦ x.1 0 0) h
    simp only [coe_mul_apply, squareEntries_apply] at this
    simpa [exchange] using this
  have hdet := d.det_coe
  rw [det_fin_two, h01, ← h00] at hdet
  have hα : d.1 1 1 ^ 3 = 1 := by linear_combination hdet
  have hd : d = diagonalPoint hα := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00.symm
    · exact h01
    · exact h10
    · rfl
  exact ⟨_, hα, congrArg (base hω * · * (base hω)⁻¹) hd⟩

theorem torusPoint_eq_one (h : α = 1) : torusPoint hω hα = 1 := by
  subst h
  have h : diagonalPoint hα = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalPoint]
  rw [torusPoint, h, mul_one, mul_inv_cancel]

/-- An element of order three of the non-split torus over the field with two elements. -/
def torusGenerator :
    (nonsplitTorus hω).subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _)) :=
  ⟨⟨torusPoint hω (omega_cube hω), squareEntries_torusPoint hω _⟩,
    Subgroup.mem_subgroupOf.2 ⟨diagonalPoint _, ⟨by simp [diagonalPoint], by simp [diagonalPoint]⟩,
      rfl⟩⟩

theorem coe_torusGenerator_inv :
    ((torusGenerator hω)⁻¹.1 : SpecialLinearGroup (Fin 2) k) =
      torusPoint hω (α := ω ^ 2) (by linear_combination (ω ^ 3 + 1) * omega_cube hω) := by
  have h : ω * ω ^ 2 = 1 := by linear_combination omega_cube hω
  exact inv_eq_of_mul_eq_one_right <| (torusPoint_mul hω _ _ (by rw [h, one_pow])).trans
    (torusPoint_eq_one hω _ h)

theorem eq_one_or_eq_generator
    (l : (nonsplitTorus hω).subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _))) :
    l = 1 ∨ l = torusGenerator hω ∨ l = (torusGenerator hω)⁻¹ := by
  obtain ⟨α, hα, h⟩ := exists_eq_torusPoint hω (Subgroup.mem_subgroupOf.1 l.2) l.1.2
  have : (α - 1) * ((α - ω) * (α - ω ^ 2)) = 0 := by
    linear_combination hα + (-α ^ 2 + α * ω - ω + 1) * hω
  obtain h1 | h1 := mul_eq_zero.1 this
  · exact Or.inl (Subtype.ext (Subtype.ext (h.trans (torusPoint_eq_one hω _ (sub_eq_zero.1 h1)))))
  obtain h1 | h1 := mul_eq_zero.1 h1
  · obtain rfl := sub_eq_zero.1 h1
    exact Or.inr (Or.inl (Subtype.ext (Subtype.ext h)))
  · obtain rfl := sub_eq_zero.1 h1
    exact Or.inr (Or.inr (Subtype.ext (Subtype.ext (h.trans (coe_torusGenerator_inv hω).symm))))

include hω in
theorem omega_ne_one : ω ≠ 1 := by
  rintro rfl
  exact one_ne_zero (α := k) (by linear_combination hω - CharTwo.two_eq_zero (R := k))

theorem torusGenerator_ne_one : torusGenerator hω ≠ 1 := fun h ↦
  omega_ne_one hω <| torusPoint_injective hω _ (one_pow 3) <|
    (congrArg (fun l ↦ l.1.1) h).trans (torusPoint_eq_one hω _ rfl).symm

theorem torusGenerator_ne_inv : torusGenerator hω ≠ (torusGenerator hω)⁻¹ := fun h ↦ by
  have h' := torusPoint_injective hω _ _ <|
    (congrArg (fun l ↦ l.1.1) h).trans (coe_torusGenerator_inv hω)
  exact omega_ne_one hω (by linear_combination omega_cube hω + ω * h' + h')

theorem sum_nonsplitTorus {M : Type*} [AddCommMonoid M]
    [Fintype ((nonsplitTorus hω).subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _)))]
    (f : (nonsplitTorus hω).subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _)) → M) :
    ∑ l, f l = f 1 + (f (torusGenerator hω) + f (torusGenerator hω)⁻¹) := by
  classical
  have h : Finset.univ = {1, torusGenerator hω, (torusGenerator hω)⁻¹} := by
    ext l
    simpa using eq_one_or_eq_generator hω l
  rw [h, Finset.sum_insert, Finset.sum_pair (torusGenerator_ne_inv hω)]
  have h1 := torusGenerator_ne_one hω
  simpa [eq_comm (a := (1 : (nonsplitTorus hω).subgroupOf _))] using h1

/-- The non-split torus has three points over the field with two elements. -/
theorem card_nonsplitTorus
    [Fintype ((nonsplitTorus hω).subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _)))] :
    Fintype.card ((nonsplitTorus hω).subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _))) =
      3 := by
  rw [Fintype.card_eq_sum_ones, sum_nonsplitTorus, one_add_one_eq_two, Nat.add_comm]

variable {K : Type*} [Field K]
  (θ : (nonsplitTorus hω).subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _)) → K)

/-- Deligne–Lusztig induction from the non-split torus as a sum of three terms. -/
theorem deligneLusztigInduction_nonsplit_apply (g : (squareEntries k).eqLocus (MonoidHom.id _)) :
    deligneLusztigInduction (squareEntries k) (nonsplitUnipotent hω) (nonsplitTorus hω) K θ g =
      3⁻¹ * (deligneLusztigTrace (squareEntries k) (nonsplitUnipotent hω) g
          (torusPoint hω (one_pow 3)) * θ 1 +
        (deligneLusztigTrace (squareEntries k) (nonsplitUnipotent hω) g
          (torusPoint hω (α := ω ^ 2) (by linear_combination (ω ^ 3 + 1) * omega_cube hω)) *
            θ (torusGenerator hω) +
        deligneLusztigTrace (squareEntries k) (nonsplitUnipotent hω) g
          (torusPoint hω (omega_cube hω)) * θ (torusGenerator hω)⁻¹)) := by
  let _ := Fintype.ofFinite
    ((nonsplitTorus hω).subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _)))
  change (Fintype.card _ : K)⁻¹ * ∑ h, _ * θ h = _
  rw [sum_nonsplitTorus, card_nonsplitTorus, inv_one, inv_inv, torusPoint_eq_one hω _ rfl,
    ← coe_torusGenerator_inv]
  rfl

/-- The conjugacy classes of `SL₂(𝔽₂)`. -/
theorem eq_one_or_conj : ∀ g : SpecialLinearGroup (Fin 2) (ZMod 2),
    g = 1 ∨ (∃ h, g = h * transvection (ZMod 2) * h⁻¹) ∨ ∃ h, g = h * rotation (ZMod 2) * h⁻¹ := by
  decide

variable (k) in
theorem coe_fixedEquiv_transvection :
    (fixedEquiv k (transvection (ZMod 2))).1 = transvection k := by
  ext i j
  change ZMod.castHom dvd_rfl k ((transvection (ZMod 2)).1 i j) = (transvection k).1 i j
  fin_cases i <;> fin_cases j <;> simp [transvection]

variable (k) in
theorem coe_fixedEquiv_rotation : (fixedEquiv k (rotation (ZMod 2))).1 = rotation k := by
  ext i j
  change ZMod.castHom dvd_rfl k ((rotation (ZMod 2)).1 i j) = (rotation k).1 i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

/-- The trace of `g` depends only on its conjugacy class in `SL₂(𝔽₂)`. -/
theorem deligneLusztigTrace_fixedEquiv_conj (U : Subgroup (SpecialLinearGroup (Fin 2) k))
    (h g : SpecialLinearGroup (Fin 2) (ZMod 2)) (l : SpecialLinearGroup (Fin 2) k) :
    deligneLusztigTrace (squareEntries k) U (fixedEquiv k (h * g * h⁻¹)) l =
      deligneLusztigTrace (squareEntries k) U (fixedEquiv k g) l := by
  rw [map_mul, map_mul, map_inv]
  exact deligneLusztigTrace_conj (fixedEquiv k h).2 _ _

/-- The values of the functions induced from the non-split torus, where `c` generates its group of
points over the field with two elements. -/
theorem deligneLusztigInduction_nonsplit [IsAlgClosed k] [CharZero K]
    (g : SpecialLinearGroup (Fin 2) (ZMod 2)) :
    deligneLusztigInduction (squareEntries k) (nonsplitUnipotent hω) (nonsplitTorus hω) K θ
      (fixedEquiv k g) = if g = 1 then -θ 1 else if g * g = 1 then θ 1 else
        θ (torusGenerator hω) + θ (torusGenerator hω)⁻¹ := by
  classical
  have hω1 := omega_ne_one hω
  have hω2 : ω ^ 2 ≠ 1 := fun h ↦ hω1 (by linear_combination omega_cube hω - ω * h)
  rw [deligneLusztigInduction_nonsplit_apply]
  obtain rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ := eq_one_or_conj g
  · rw [if_pos rfl, map_one, OneMemClass.coe_one]
    simp only [deligneLusztigTrace_one, hω1, hω2, if_true, if_false]
    push_cast
    ring
  · have h1 : ∀ h : SpecialLinearGroup (Fin 2) (ZMod 2), h * transvection (ZMod 2) * h⁻¹ ≠ 1 ∧
        h * transvection (ZMod 2) * h⁻¹ * (h * transvection (ZMod 2) * h⁻¹) = 1 := by decide
    rw [if_neg (h1 h).1, if_pos (h1 h).2]
    simp only [deligneLusztigTrace_fixedEquiv_conj, coe_fixedEquiv_transvection,
      deligneLusztigTrace_transvection, hω1, hω2, if_true, if_false]
    push_cast
    ring
  · have h1 : ∀ h : SpecialLinearGroup (Fin 2) (ZMod 2), h * rotation (ZMod 2) * h⁻¹ ≠ 1 ∧
        h * rotation (ZMod 2) * h⁻¹ * (h * rotation (ZMod 2) * h⁻¹) ≠ 1 := by decide
    rw [if_neg (h1 h).1, if_neg (h1 h).2]
    simp only [deligneLusztigTrace_fixedEquiv_conj, coe_fixedEquiv_rotation,
      deligneLusztigTrace_rotation, hω1, hω2, if_true, if_false]
    push_cast
    ring

/-- The sign character of `SL₂(𝔽₂)`, a group with six elements. -/
def signCharacter : SpecialLinearGroup (Fin 2) (ZMod 2) →* ℤˣ where
  toFun g := if g ≠ 1 ∧ g * g = 1 then -1 else 1
  map_one' := by simp
  map_mul' := by decide

end ComplementaryLemmas.DeligneLusztig
