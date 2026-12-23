import Canon.AlgebraicTopology.SteenrodAlgebra.Basic.Sanity

open SteenrodAlgebra FreeAlgebra TensorProduct
namespace SteenrodAlgebra.Sanity

/-- Hatcher's `Sqⁱ` in the free `𝔽₂`-algebra on the
noncommuting variables `Sq¹, Sq², …` (the variable `n` is `Sq^{n+1}`); `Sq⁰` is read as `1`, as
the `j = 0` terms of Hatcher's Adem sums read it (and as his property (6), `Sq⁰ = 1`).
See more: Beaudry, Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530, Theorem
3.1.7; May, A Concise Course in Algebraic Topology; Rognes, Spectral Sequences.
Catalogue: ht-def-steenrod-algebra-2. -/
noncomputable def hatcherSq : ℕ → FreeAlgebra (ZMod 2) ℕ
  | 0 => 1
  | n + 1 => FreeAlgebra.ι (ZMod 2) n

/-- Hatcher's Adem relations in the variables `Sq¹, Sq², …`
alone: `SqᵃSqᵇ` is related to `Σⱼ C(b-1-j, a-2j) Sq^{a+b-j}Sqʲ` for `0 < a < 2b`. The sum runs
over `j ≤ a/2`, the terms that Hatcher's binomial convention does not make zero.
See more: Beaudry, Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530, Theorem
3.1.7; May, A Concise Course in Algebraic Topology; Rognes, Spectral Sequences.
Catalogue: ht-def-steenrod-algebra-2. -/
def HatcherAdem (x y : FreeAlgebra (ZMod 2) ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a < 2 * b ∧ x = hatcherSq a * hatcherSq b ∧
    y = ∑ j ∈ Finset.range (a / 2 + 1),
      ((b - 1 - j).choose (a - 2 * j) : ZMod 2) • (hatcherSq (a + b - j) * hatcherSq j)

/-- The algebra map from Hatcher's `A₂` to
`RingQuot (AdemRel 2)` with `Sq^{n+1} ↦ power 2 (n + 1)`.
See more: Beaudry, Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530, Theorem
3.1.7; May, A Concise Course in Algebraic Topology; Rognes, Spectral Sequences.
Catalogue: ht-def-steenrod-algebra-2. -/
noncomputable def hatcherToSteenrod : RingQuot HatcherAdem →ₐ[ZMod 2] SteenrodAlgebra 2 :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) fun n => power 2 (n + 1), by
    have hsq : ∀ i, FreeAlgebra.lift (ZMod 2) (fun n => power 2 (n + 1)) (hatcherSq i) =
        power 2 i := by
      intro i
      cases i with
      | zero => simp [hatcherSq, power_two_zero]
      | succ n => simp [hatcherSq]
    have hpow : ∀ i, RingQuot.mkAlgHom (ZMod 2) (AdemRel 2) (ι (ZMod 2) (.power i)) =
        power 2 i := fun _ => rfl
    rintro x y ⟨a, b, ha, hab, rfl, rfl⟩
    have key := RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.adem_two a b rfl ha hab)
    simp only [map_mul, map_sum, map_smul, hpow] at key
    simpa only [map_mul, map_sum, map_smul, hsq] using key⟩

/-- The algebra map from `RingQuot (AdemRel 2)` to
Hatcher's `A₂` with `β ↦ Sq¹` and `Pⁱ ↦ Sqⁱ` (`P⁰ ↦ 1`).
See more: Beaudry, Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530, Theorem
3.1.7; May, A Concise Course in Algebraic Topology; Rognes, Spectral Sequences.
Catalogue: ht-def-steenrod-algebra-2. -/
noncomputable def steenrodToHatcher : SteenrodAlgebra 2 →ₐ[ZMod 2] RingQuot HatcherAdem :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) fun g =>
    RingQuot.mkAlgHom (ZMod 2) HatcherAdem (hatcherSq (Generator.rec 1 id g)), by
    intro x y h
    cases h with
    | power_zero => simp [hatcherSq]
    | bockstein_two _ => simp
    | adem_two a b _ ha hab =>
      have key := RingQuot.mkAlgHom_rel (ZMod 2) (s := HatcherAdem) ⟨a, b, ha, hab, rfl, rfl⟩
      simp only [map_mul, map_sum, map_smul] at key
      simpa only [map_mul, map_sum, map_smul, lift_ι_apply, id_eq] using key
    | bockstein_sq h => exact absurd rfl h
    | adem_odd _ _ h => exact absurd rfl h
    | adem_odd_bockstein _ _ h => exact absurd rfl h⟩

/-- The quotient `RingQuot (AdemRel 2)` of the free algebra on `Generator` (which also
has `P⁰` and `β`) is isomorphic, as an `𝔽₂`-algebra, to Hatcher's `A₂`, the quotient of the free
algebra on the noncommuting variables `Sq¹, Sq², …` alone by the Adem relations, with Hatcher's
`Sq^{i+1}` sent to `power 2 (i + 1)`. The maps are `hatcherToSteenrod` and `steenrodToHatcher`.
See more: Beaudry, Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530, Theorem
3.1.7; May, A Concise Course in Algebraic Topology; Rognes, Spectral Sequences.
Catalogue: ht-def-steenrod-algebra-2. -/
theorem hatcher_presentation : ∃ e : RingQuot HatcherAdem ≃ₐ[ZMod 2] RingQuot (AdemRel 2),
    ∀ i : ℕ, e (RingQuot.mkAlgHom (ZMod 2) HatcherAdem (ι (ZMod 2) i)) = power 2 (i + 1) := by
  have hsq : ∀ i, hatcherToSteenrod (RingQuot.mkAlgHom (ZMod 2) HatcherAdem (hatcherSq i)) =
      power 2 i := by
    intro i
    cases i with
    | zero => simp [hatcherSq, power_two_zero]
    | succ n => simp [hatcherSq, hatcherToSteenrod]
  refine ⟨AlgEquiv.ofAlgHom hatcherToSteenrod steenrodToHatcher ?_ ?_, fun i => ?_⟩
  · refine RingQuot.ringQuot_ext' (ZMod 2) _ _ (FreeAlgebra.hom_ext (funext fun g => ?_))
    cases g with
    | bockstein =>
      simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.id_apply, steenrodToHatcher,
        RingQuot.liftAlgHom_mkAlgHom_apply, lift_ι_apply]
      rw [hsq, power, ← RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.bockstein_two rfl)]
    | power i =>
      simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.id_apply, steenrodToHatcher,
        RingQuot.liftAlgHom_mkAlgHom_apply, lift_ι_apply]
      exact hsq i
  · refine RingQuot.ringQuot_ext' (ZMod 2) _ _ (FreeAlgebra.hom_ext (funext fun n => ?_))
    simp [hatcherToSteenrod, steenrodToHatcher, power, hatcherSq]
  · simp [hatcherToSteenrod]

/-- At `p = 2` the relation `AdemRel 2` holds exactly on `P⁰ ~ 1`,
`β ~ Sq¹` and Hatcher's Adem relations `SqᵃSqᵇ ~ Σⱼ C(b-1-j, a-2j) Sq^{a+b-j}Sqʲ`, `0 < a < 2b`;
the odd-primary clauses never fire. The first two clauses are not in Hatcher's list: they cut
the extra symbols `P⁰`, `β` back to `1`, `Sq¹` (`hatcher_presentation`).
See more: Beaudry, Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530, Theorem
3.1.7; May, A Concise Course in Algebraic Topology; Rognes, Spectral Sequences.
Catalogue: ht-def-steenrod-algebra-2. -/
theorem ademRel_two_iff (x y : FreeAlgebra (ZMod 2) Generator) :
    AdemRel 2 x y ↔ (x = ι _ (.power 0) ∧ y = 1) ∨ (x = ι _ .bockstein ∧ y = ι _ (.power 1)) ∨
      ∃ a b : ℕ, 0 < a ∧ a < 2 * b ∧ x = ι _ (.power a) * ι _ (.power b) ∧
        y = ∑ j ∈ Finset.range (a / 2 + 1), ((b - 1 - j).choose (a - 2 * j) : ZMod 2) •
          (ι _ (.power (a + b - j)) * ι _ (.power j)) := by
  constructor
  · intro h
    cases h with
    | power_zero => exact Or.inl ⟨rfl, rfl⟩
    | bockstein_two _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | adem_two a b _ ha hab => exact Or.inr (Or.inr ⟨a, b, ha, hab, rfl, rfl⟩)
    | bockstein_sq h => exact absurd rfl h
    | adem_odd _ _ h => exact absurd rfl h
    | adem_odd_bockstein _ _ h => exact absurd rfl h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, ha, hab, rfl, rfl⟩)
    · exact .power_zero
    · exact .bockstein_two rfl
    · exact .adem_two a b rfl ha hab

/-- Probe off the usual regime: at `p = 3` (Hatcher's `A₃`) `β ≠ P¹` in
`SteenrodAlgebra 3`: the clause `β ~ Sq¹` of `AdemRel` binds at `p = 2` alone.
See more: Beaudry, Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530, Theorem
3.1.7; May, A Concise Course in Algebraic Topology; Rognes, Spectral Sequences.
Catalogue: ht-def-steenrod-algebra-2. -/
theorem bockstein_three_ne_power_one : bockstein 3 ≠ power 3 1 := by
  intro h
  have h' := congrArg (fun x => TrivSqZeroExt.snd (bq 3 x)) h
  simp [bq_bockstein, bq_power, bqGen_one] at h'

/-- Hatcher's value `Sq¹Sq^{2i} = Sq^{2i+1}` (the case `a = 1` of the Adem relation) holds
for `power 2`; at `i = 0` it reads `Sq¹Sq⁰ = Sq¹` through `power 2 0 = 1`.
See more: Beaudry, Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530, Theorem
3.1.7; May, A Concise Course in Algebraic Topology; Rognes, Spectral Sequences.
Catalogue: ht-def-steenrod-algebra-2. -/
theorem power_two_one_mul_even (i : ℕ) :
    power 2 1 * power 2 (2 * i) = power 2 (2 * i + 1) := by
  rcases i with _ | k
  · simp [power_two_zero]
  · have hpow : ∀ i, RingQuot.mkAlgHom (ZMod 2) (AdemRel 2) (ι (ZMod 2) (.power i)) =
        power 2 i := fun _ => rfl
    have key := RingQuot.mkAlgHom_rel (ZMod 2)
      (AdemRel.adem_two 1 (2 * (k + 1)) rfl one_pos (by omega))
    simp only [map_mul, map_sum, map_smul, hpow] at key
    rw [key]
    have h1 : 1 + 2 * (k + 1) - 0 = 2 * (k + 1) + 1 := by omega
    have h2 : ((2 * (k + 1) - 1 - 0).choose (1 - 2 * 0) : ZMod 2) = 1 := by
      rw [show 2 * (k + 1) - 1 - 0 = 2 * k + 1 by omega, Nat.choose_one_right]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl]
      simp
    simp only [show 1 / 2 + 1 = 1 from rfl, Finset.sum_range_one, h1, h2, one_smul,
      power_two_zero, mul_one]

/-- Hatcher's value `Sq¹Sq^{2i+1} = 0` holds for `power 2`.
See more: Beaudry, Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530, Theorem
3.1.7; May, A Concise Course in Algebraic Topology; Rognes, Spectral Sequences.
Catalogue: ht-def-steenrod-algebra-2. -/
theorem power_two_one_mul_odd (i : ℕ) : power 2 1 * power 2 (2 * i + 1) = 0 := by
  have hpow : ∀ i, RingQuot.mkAlgHom (ZMod 2) (AdemRel 2) (ι (ZMod 2) (.power i)) =
      power 2 i := fun _ => rfl
  have key := RingQuot.mkAlgHom_rel (ZMod 2)
    (AdemRel.adem_two 1 (2 * i + 1) rfl one_pos (by omega))
  simp only [map_mul, map_sum, map_smul, hpow] at key
  rw [key]
  have h2 : ((2 * i + 1 - 1 - 0).choose (1 - 2 * 0) : ZMod 2) = 0 := by
    rw [show 2 * i + 1 - 1 - 0 = 2 * i by omega, Nat.choose_one_right]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl]
    simp
  simp only [show 1 / 2 + 1 = 1 from rfl, Finset.sum_range_one, h2, zero_smul]

end SteenrodAlgebra.Sanity
