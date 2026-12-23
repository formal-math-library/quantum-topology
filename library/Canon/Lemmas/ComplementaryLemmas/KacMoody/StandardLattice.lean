import Canon.AlgebraicGeometry.Group.KacMoody.Lattice

/-!
# The standard lattice of `SL₂`

The lattice `ℤ²`, on which the Chevalley generators of `sl₂` act by the two nilpotent matrix units,
is an integrable lattice over the root datum of `SL₂`.
-/

open Finsupp

noncomputable section

namespace ComplementaryLemmas.TypeA1

/-- The root datum of `SL₂`: the weights are the integers, with root `2`. -/
def datum : KacMoodyRootDatum Unit ℤ where
  cartan _ _ := 2
  root _ := 2
  coroot _ := LinearMap.id
  coroot_root _ _ := rfl
  cartan_isGeneralizedCartan :=
    ⟨fun _ ↦ rfl, fun i j h ↦ absurd (Subsingleton.elim i j) h, fun _ _ ↦ Iff.rfl⟩

/-- The matrix unit that raises (`s = 1`) or lowers (`s = -1`) the weight. -/
def shift (s : ℤˣ) : (Fin 2 →₀ ℤ) →ₗ[ℤ] Fin 2 →₀ ℤ :=
  if s = 1 then lsingle 0 ∘ₗ lapply 1 else lsingle 1 ∘ₗ lapply 0

theorem shift_one : shift 1 = lsingle 0 ∘ₗ lapply 1 := if_pos rfl

theorem shift_neg_one : shift (-1) = lsingle 1 ∘ₗ lapply 0 := if_neg (by decide)

theorem shift_comp_shift (s : ℤˣ) : shift s ∘ₗ shift s = 0 := by
  obtain rfl | rfl := Int.units_eq_one_or s
  · rw [shift_one]
    ext b : 2
    simp
  · rw [shift_neg_one]
    ext b : 2
    simp

/-- The lattice `ℤ²` on which `SL₂` acts. -/
abbrev standard : IntegrableLattice datum where
  basis := Fin 2
  weight b := if b = 0 then 1 else -1
  degree b := if b = 0 then single () 1 else 0
  divPow s _ n := match n with
    | 0 => LinearMap.id
    | 1 => shift s
    | _ => 0
  divPow_zero _ _ := rfl
  divPow_comp s _ m n := by
    match m, n with
    | 0, n => simp
    | m + 1, 0 => simp
    | 1, 1 => simpa using shift_comp_shift s
    | m + 2, n + 1 =>
      rw [show m + 2 + (n + 1) = m + n + 1 + 2 by omega]
      simp
    | 1, n + 2 => simp
  weight_of_ne_zero s i n b b' h := by
    obtain rfl | rfl := Int.units_eq_one_or s <;> match n with
    | 0 =>
      have : b = b' := by by_contra hb; exact h (by simp [hb])
      simp [this]
    | 1 => fin_cases b <;> fin_cases b' <;> simp_all [shift_one, shift_neg_one, datum]
    | n + 2 => exact absurd rfl h
  degree_of_ne_zero s i n b b' h := by
    obtain rfl | rfl := Int.units_eq_one_or s <;> match n with
    | 0 =>
      have : b = b' := by by_contra hb; exact h (by simp [hb])
      simp [this]
    | 1 => fin_cases b <;> fin_cases b' <;> simp_all [shift_one, shift_neg_one]
    | n + 2 => exact absurd rfl h
  bracket_self i b := by
    fin_cases b <;> simp [shift_one, shift_neg_one, datum]
  bracket_of_ne h := absurd (Subsingleton.elim _ _) h
  serre _ _ _ h := absurd (Subsingleton.elim _ _) h
  exists_divPow_eq_zero s i b := ⟨2, fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rfl⟩

end ComplementaryLemmas.TypeA1
