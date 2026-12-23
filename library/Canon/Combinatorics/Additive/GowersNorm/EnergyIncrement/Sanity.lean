import Canon.Combinatorics.Additive.GowersNorm.EnergyIncrement

namespace EnergyIncrementSanity

noncomputable section

open Finset MeasureTheory
open scoped BigOperators

variable {H : Type*}

/-- Every atom of the trivial σ-algebra is the whole space. -/
theorem measurableAtom_bot_eq (x : H) : @measurableAtom H ⊥ x = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  simp only [measurableAtom, Set.mem_iInter]
  intro s hxs hs
  rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl
  · exact absurd hxs (Set.notMem_empty x)
  · exact Set.mem_univ y

/-- The Gowers norm of the zero function is `0` in every dimension. -/
theorem gowersNorm_zero_fun [AddCommGroup H] [Fintype H] (d : ℕ) :
    gowersNorm d (0 : H → ℝ) = 0 := by
  have hprod : ∏ _ω : Fin d → Fin 2, (0 : ℝ) = 0 := Finset.prod_eq_zero (Finset.mem_univ 0) rfl
  simp only [gowersNorm, gowersInner, Pi.zero_apply, hprod, Finset.expect_const_zero]
  exact Real.zero_rpow (by positivity)

/-- In dimension `0` the Gowers norm is the mean. -/
theorem gowersNorm_zero_dim [AddCommGroup H] [Fintype H] (F : H → ℝ) :
    gowersNorm 0 F = 𝔼 x, F x := by
  have h : ∀ x : H, 𝔼 (h : Fin 0 → H), ∏ ω : Fin 0 → Fin 2, F (gowersCube x h ω) = F x := by
    intro x
    simp only [Fintype.prod_unique, gowersCube, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero, Fintype.expect_const]
  unfold gowersNorm gowersInner
  simp_rw [h]
  norm_num

/-- Every atom of the trivial σ-algebra `{∅, G}` is `G`, and every real function is
measurable for the power-set σ-algebra. -/
theorem atom_bot_and_measurable_top (x : H) :
    @measurableAtom H ⊥ x = Set.univ ∧ ∀ f : H → ℝ, Measurable[⊤] f :=
  ⟨measurableAtom_bot_eq x, fun _ => measurable_from_top⟩

/-- `B ∨ {∅, G} = B`, and the join of no σ-algebras is `{∅, G}`. -/
theorem sup_bot_and_join_empty (B : MeasurableSpace H) (Bs : Fin 0 → MeasurableSpace H) :
    B ⊔ ⊥ = B ∧ ⨆ j, Bs j = ⊥ :=
  ⟨sup_bot_eq B, iSup_of_empty Bs⟩

/-- Degenerate case: for the power-set σ-algebra, `L^q(⊤)` is every function. -/
theorem measurableSubmodule_top : measurableSubmodule (⊤ : MeasurableSpace H) = ⊤ :=
  eq_top_iff.2 fun f _ => show Measurable[⊤] f from measurable_from_top

/-- Characterisation: for the trivial σ-algebra, `L^q({∅, G})` is exactly the constant functions. -/
theorem mem_measurableSubmodule_bot [Nonempty H] (f : H → ℝ) :
    f ∈ measurableSubmodule (⊥ : MeasurableSpace H) ↔ ∃ c : ℝ, f = fun _ => c := by
  constructor
  · intro hf
    have hf' : Measurable[⊥] f := hf
    obtain ⟨x₀⟩ := ‹Nonempty H›
    refine ⟨f x₀, funext fun y => ?_⟩
    have hx₀ : x₀ ∈ f ⁻¹' {f x₀} := Set.mem_preimage.2 (Set.mem_singleton _)
    rcases MeasurableSpace.measurableSet_bot_iff.1 (hf' (measurableSet_singleton (f x₀))) with
      h | h
    · rw [h] at hx₀
      exact absurd hx₀ (Set.notMem_empty x₀)
    · have hy : y ∈ f ⁻¹' {f x₀} := h ▸ Set.mem_univ y
      exact hy
  · rintro ⟨c, rfl⟩
    exact measurable_const

/-- `E(f|{∅, G})` is the global average `E(f)` at every point. -/
theorem uniformCondExp_bot [Fintype H] (f : H → ℝ) (x : H) :
    uniformCondExp ⊥ f x = 𝔼 y, f y := by
  simp only [uniformCondExp, measurableAtom_bot_eq, Set.mem_univ, Finset.filter_true]

/-- `E(f|B) = f` when `f` is already `B`-measurable. -/
theorem uniformCondExp_of_measurable [Fintype H] (B : MeasurableSpace H) (f : H → ℝ)
    (hf : Measurable[B] f) : uniformCondExp B f = f := by
  funext x
  have key : ∀ y ∈ @measurableAtom H B x, f y = f x := fun y hy =>
    @mem_of_mem_measurableAtom H B x y hy _ (hf (measurableSet_singleton (f x))) rfl
  unfold uniformCondExp
  rw [Finset.expect_congr rfl (g := fun _ => f x) (fun y hy => key y (by simpa using hy))]
  exact Finset.expect_const ⟨x, by simp⟩ (f x)

section Residual

variable [AddCommGroup H] [Fintype H]

omit [AddCommGroup H] in
/-- Characterisation: at Step 0 (`B_0 = {∅, G}`, `Ω_0 = ∅`) the residual is `F_1 = f − E(f)`. -/
theorem energyIncrementResidual_bot_empty (f : H → ℝ) :
    energyIncrementResidual f ⊥ ∅ = fun x => f x - 𝔼 y, f y := by
  funext x
  simp [energyIncrementResidual, uniformCondExp_bot]

omit [AddCommGroup H] in
/-- Characterisation: the residual of a `B`-measurable `f` vanishes, whatever `Ω`. -/
theorem energyIncrementResidual_of_measurable (f : H → ℝ) (B : MeasurableSpace H) (Ω : Set H)
    (hf : Measurable[B] f) : energyIncrementResidual f B Ω = 0 := by
  simp [energyIncrementResidual, uniformCondExp_of_measurable B f hf]

/-- Characterisation: for every generator `B_{ε,η}(·)` there is a run (with `Ω_K = ∅`). -/
theorem exists_isEnergyIncrementRun (k : ℕ) (gen : (H → ℝ) → MeasurableSpace H) (f : H → ℝ) :
    ∃ B, IsEnergyIncrementRun k gen f B (fun _ => ∅) :=
  ⟨fun K => Nat.rec (motive := fun _ => MeasurableSpace H) ⊥
    (fun _ BK => BK ⊔ gen (gowersDualFunction (k - 1) (energyIncrementResidual f BK ∅))) K,
    rfl, rfl, fun _ => ⟨subset_rfl, MeasurableSpace.measurableSet_empty _, rfl⟩⟩

/-- Characterisation: in a run, `B_K ⊆ B_{K+1}` and `Ω_K ⊆ Ω_{K+1}`. -/
theorem IsEnergyIncrementRun.mono {k : ℕ} {gen : (H → ℝ) → MeasurableSpace H} {f : H → ℝ}
    {B : ℕ → MeasurableSpace H} {Ω : ℕ → Set H} (h : IsEnergyIncrementRun k gen f B Ω) (K : ℕ) :
    B K ≤ B (K + 1) ∧ Ω K ⊆ Ω (K + 1) := by
  obtain ⟨-, -, h⟩ := h
  refine ⟨?_, (h K).1⟩
  rw [(h K).2.2]
  exact le_sup_left

/-- Characterisation: in a run, every exceptional set `Ω_K` belongs to the σ-algebra `B_K`. So the
output `(B_K, Ω_K)` of the algorithm is a σ-algebra with one of its own sets. -/
theorem measurableSet_of_isEnergyIncrementRun {k : ℕ} {gen : (H → ℝ) → MeasurableSpace H} {f : H → ℝ}
    {B : ℕ → MeasurableSpace H} {Ω : ℕ → Set H} (h : IsEnergyIncrementRun k gen f B Ω) :
    ∀ K, MeasurableSet[B K] (Ω K)
  | 0 => h.2.1 ▸ (B 0).measurableSet_empty
  | K + 1 => (h.2.2 K).2.1

/-- Characterisation: in a run, `B_1 = B_{ε,η}(DF_1)` with `F_1 = f − E(f)`. -/
theorem IsEnergyIncrementRun.one_eq {k : ℕ} {gen : (H → ℝ) → MeasurableSpace H} {f : H → ℝ}
    {B : ℕ → MeasurableSpace H} {Ω : ℕ → Set H} (h : IsEnergyIncrementRun k gen f B Ω) :
    B 1 = gen (gowersDualFunction (k - 1) (fun x => f x - 𝔼 y, f y)) := by
  obtain ⟨h0, hΩ, hs⟩ := h
  have h1 := (hs 0).2.2
  simp only [zero_add] at h1
  rw [h1, h0, hΩ, bot_sup_eq, energyIncrementResidual_bot_empty]

end Residual

/-- Non-instance: on `ℤ/2ℤ` the constant sequence of power-set σ-algebras is not a run, since
`B_0` must be `{∅, G}`. -/
theorem not_isEnergyIncrementRun_top (k : ℕ) (gen : (Fin 2 → ℝ) → MeasurableSpace (Fin 2))
    (f : Fin 2 → ℝ) (Ω : ℕ → Set (Fin 2)) :
    ¬ IsEnergyIncrementRun k gen f (fun _ => ⊤) Ω := by
  rintro ⟨h0, -, -⟩
  have h1 : MeasurableSet[(⊤ : MeasurableSpace (Fin 2))] ({0} : Set (Fin 2)) :=
    MeasurableSpace.measurableSet_top
  rw [show (⊤ : MeasurableSpace (Fin 2)) = ⊥ from h0] at h1
  rcases MeasurableSpace.measurableSet_bot_iff.1 h1 with h | h
  · exact absurd h (Set.singleton_ne_empty 0)
  · have h2 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Set.mem_univ _
    exact absurd (Set.mem_singleton_iff.1 h2) (by decide)

/-- The function `3 · 1_{0}` on `ℤ/3ℤ`, whose mean is `1`. -/
def fThree : ZMod 3 → ℝ := fun x => if x = 0 then 3 else 0

/-- `fThree` less its mean, with integer values. -/
def fThreeInt : ZMod 3 → ℤ := fun x => if x = 0 then 2 else -1

/-- `fThree` less its mean `1` is `fThreeInt`. -/
theorem fThree_sub_mean : (fun x => fThree x - 𝔼 y, fThree y) = fun x => (fThreeInt x : ℝ) := by
  have hu : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hmean : 𝔼 y, fThree y = 1 := by
    rw [Finset.expect_eq_sum_div_card, hu, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      show ({0, 1, 2} : Finset (ZMod 3)).card = 3 by decide]
    simp [fThree, show (2 : ZMod 3) ≠ 0 by decide]
  funext x
  rw [hmean]
  simp only [fThree, fThreeInt]
  split_ifs <;> norm_num

/-- In dimension `2` the function `fThree − E(fThree)` is its own dual function. -/
theorem gowersDualFunction_fThree :
    gowersDualFunction 2 (fun x => fThree x - 𝔼 y, fThree y) = fun x => (fThreeInt x : ℝ) := by
  have key : ∀ x : ZMod 3, ∑ h : Fin 2 → ZMod 3, ∏ ω ∈ univ.erase (0 : Fin 2 → Fin 2),
      fThreeInt (gowersCube x h ω) = 9 * fThreeInt x := by decide +kernel
  rw [fThree_sub_mean]
  funext x
  have hx := congrArg (Int.cast : ℤ → ℝ) (key x)
  push_cast at hx
  simp only [gowersDualFunction, Finset.expect_eq_sum_div_card]
  rw [hx, show (univ : Finset (Fin 2 → ZMod 3)).card = 9 by decide +kernel]
  push_cast
  ring

/-- The fourth power of the `U²` norm of `fThree − E(fThree)` is `2`. -/
theorem gowersInner_fThreeInt : gowersInner 2 (fun _ x => (fThreeInt x : ℝ)) = 2 := by
  have key : ∑ x : ZMod 3, ∑ h : Fin 2 → ZMod 3, ∏ ω : Fin 2 → Fin 2,
      fThreeInt (gowersCube x h ω) = 54 := by decide +kernel
  have hx := congrArg (Int.cast : ℤ → ℝ) key
  push_cast at hx
  simp only [gowersInner, Finset.expect_eq_sum_div_card]
  rw [← Finset.sum_div, hx, show (univ : Finset (Fin 2 → ZMod 3)).card = 9 by decide +kernel,
    show (univ : Finset (ZMod 3)).card = 3 by decide]
  norm_num

/-- Example: with the σ-algebras of level sets for `B_{ε,η}`, the algorithm for `3 · 1_{0}` on
`ℤ/3ℤ` with `k = 3` and `ε = 1/2` takes one turn and then halts successfully. Its output is the
σ-algebra `B_1` generated by `{0}`, with empty exceptional set. -/
theorem exists_run_haltsAt_one : ∃ B : ℕ → MeasurableSpace (ZMod 3),
    IsEnergyIncrementRun 3 (fun g => MeasurableSpace.comap g ⊤) fThree B (fun _ => ∅) ∧
      EnergyIncrementHaltsAt 3 (1 / 2) fThree B (fun _ => ∅) 1 ∧ MeasurableSet[B 1] {0} := by
  obtain ⟨B, h⟩ := exists_isEnergyIncrementRun 3 (fun g => MeasurableSpace.comap g ⊤) fThree
  have hB : B 1 = MeasurableSpace.comap (fun x => (fThreeInt x : ℝ)) ⊤ := by
    rw [IsEnergyIncrementRun.one_eq h, gowersDualFunction_fThree]
  have h0 : MeasurableSet[B 1] {0} := by
    rw [hB]
    refine ⟨{2}, trivial, ?_⟩
    ext x
    simp only [fThreeInt, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with hx <;> norm_num [hx]
  refine ⟨B, h, ⟨Nat.le_add_left _ _, fun j hj => ?_, ?_⟩, h0⟩
  · obtain rfl : j = 0 := by omega
    rw [h.1, energyIncrementResidual_bot_empty, fThree_sub_mean]
    change _ < gowersNorm 2 _
    rw [gowersNorm, gowersInner_fThreeInt]
    exact (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)).trans
      (Real.one_lt_rpow (by norm_num) (by positivity))
  · have hf : Measurable[B 1] fThree := fun t _ => by
      rw [hB]
      refine ⟨(fun r => r + 1) ⁻¹' t, trivial, ?_⟩
      ext x
      have hx : (fThreeInt x : ℝ) + 1 = fThree x := by
        simp only [fThree, fThreeInt]
        split_ifs <;> norm_num
      simp only [Set.mem_preimage, hx]
    rw [energyIncrementResidual_of_measurable _ _ _ hf, gowersNorm_zero_fun]
    positivity

/-- Non-instance: `{1}` is no exceptional set of the function `3 · 1_{0}` on `ℤ/3ℤ`. The σ-algebra
`B_1` is generated by the level sets of a dual function with the same value at `1` and `2`, so it
has no set that separates these two points. -/
theorem not_isEnergyIncrementRun_of_eq_singleton (gen : (ZMod 3 → ℝ) → MeasurableSpace (ZMod 3))
    (hgen : ∀ g, gen g ≤ MeasurableSpace.comap g ⊤) (B : ℕ → MeasurableSpace (ZMod 3))
    (Ω : ℕ → Set (ZMod 3)) (hΩ : Ω 1 = {1}) : ¬ IsEnergyIncrementRun 3 gen fThree B Ω := by
  intro h
  have hm := measurableSet_of_isEnergyIncrementRun h 1
  rw [hΩ, IsEnergyIncrementRun.one_eq h, gowersDualFunction_fThree] at hm
  obtain ⟨t, -, ht⟩ := hgen _ _ hm
  have h1 : (1 : ZMod 3) ∈ (fun x => (fThreeInt x : ℝ)) ⁻¹' t := by rw [ht]; rfl
  have h2 : (2 : ZMod 3) ∈ ({1} : Set (ZMod 3)) := by
    rw [← ht]
    exact h1
  exact absurd h2 (by decide)

/-- Degenerate case: for a constant `f` and `ε > 0`, the algorithm halts at once (`K = 0`), since
`F_1 = 0` whatever `B_0`, `Ω_0`. -/
theorem energyIncrementHaltsAt_zero_of_const [AddCommGroup H] [Fintype H] (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) (c : ℝ) (B : ℕ → MeasurableSpace H) (Ω : ℕ → Set H) :
    EnergyIncrementHaltsAt k ε (fun _ : H => c) B Ω 0 := by
  refine ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
  rw [energyIncrementResidual_of_measurable _ _ _ measurable_const, gowersNorm_zero_fun]
  exact Real.rpow_nonneg hε.le _

/-- The function `(0, 8)` on `Fin 2`. -/
def fEx : Fin 2 → ℝ := ![0, 8]

/-- Exceptional sets `{0}` up to step `5`, then everything. -/
def ΩEx : ℕ → Set (Fin 2) := fun j => if j < 6 then {0} else Set.univ

/-- Test for `K₀`: with `k = 1`, `ε = 1` (threshold `1`, `K₀ = ⌊4 + 1⌋₊ + 1 = 6`) and
`f = (0, 8)` on `Fin 2`, the test of Step 2 on the sequences `B_j = {∅, G}`, `Ω_j = {0}` for `j < 6`
and `Ω_6 = G` first succeeds at `K = 6`: the residual `(0, 4)` has mean `2 > 1` for `j < 6` and the
residual at `6` is `0`. These sequences are no run, as `Ω_0` is not empty. -/
theorem energyIncrementHaltsAt_six : EnergyIncrementHaltsAt 1 1 fEx (fun _ => ⊥) ΩEx 6 := by
  have hmean : 𝔼 y, fEx y = 4 := by
    simp [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, fEx]
    norm_num
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · norm_num
  · rw [Real.one_rpow, show (1 - 1 : ℕ) = 0 from rfl, gowersNorm_zero_dim]
    have hce : uniformCondExp ⊥ fEx = fun _ => 4 :=
      funext fun x => (uniformCondExp_bot fEx x).trans hmean
    simp only [ΩEx, if_pos hj, energyIncrementResidual, hce]
    have h1 : fEx 1 = 8 := rfl
    norm_num [Set.indicator_apply, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, h1]
  · rw [Real.one_rpow, show (1 - 1 : ℕ) = 0 from rfl]
    simp only [ΩEx, lt_irrefl, if_false, energyIncrementResidual, Set.compl_univ,
      Set.indicator_empty]
    exact (gowersNorm_zero_fun (H := Fin 2) 0).le.trans zero_le_one

end

end EnergyIncrementSanity
