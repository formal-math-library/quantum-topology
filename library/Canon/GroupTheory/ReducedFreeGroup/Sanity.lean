/-
Tests for reduced free groups.
-/
import Canon.GroupTheory.ReducedFreeGroup
import Canon.Lemmas.GroupTheory.ReducedFree.Deletion

/-!
# Tests for reduced free groups

On one generator the reduced free group is infinite cyclic, on two it is not commutative, and on
`n` generators it is nilpotent of class at most `n`.
-/

namespace ReducedFreeGroupSanity

open scoped commutatorElement

variable {α : Type*}

/-- Property. The projection is onto, and each generator commutes with all its conjugates. -/
theorem commute_conjugates (i : α) :
    Function.Surjective (ReducedFreeGroup.mk α) ∧ ∀ a : ReducedFreeGroup α,
      Commute (ReducedFreeGroup.mk α (FreeGroup.of i))
        (a * ReducedFreeGroup.mk α (FreeGroup.of i) * a⁻¹) :=
  ⟨ReducedFreeGroup.exists_mk_eq, ReducedFreeGroup.commute_conj i⟩

/-- Property. It is the largest such group: every family of elements of a group, each commuting
with its conjugates by the subgroup that they generate, extends to it in exactly one way. -/
theorem existsUnique_hom {G : Type*} [Group G] (f : α → G)
    (hf : ∀ i, ∀ h ∈ Subgroup.closure (Set.range f), Commute (f i) (h * f i * h⁻¹)) :
    ∃! φ : ReducedFreeGroup α →* G, ∀ i, φ (ReducedFreeGroup.mk α (FreeGroup.of i)) = f i := by
  have hf' : ∀ i g, Commute (f i) (FreeGroup.lift f g * f i * (FreeGroup.lift f g)⁻¹) :=
    fun i g => hf i _ (FreeGroup.range_lift_eq_closure (f := f) ▸ ⟨g, rfl⟩)
  exact ⟨ReducedFreeGroup.lift f hf', fun i => by rw [ReducedFreeGroup.lift_mk]; exact
    FreeGroup.lift_apply_of, fun ψ hψ => ReducedFreeGroup.hom_ext fun i => by
      rw [hψ, ReducedFreeGroup.lift_mk, FreeGroup.lift_apply_of]⟩

/-- Value. On one generator it is the infinite cyclic group. -/
theorem zpow_bijective :
    Function.Bijective fun k : ℤ =>
      ReducedFreeGroup.mk (Fin 1) (FreeGroup.of 0) ^ k := by
  refine ⟨fun k l h => ?_, fun a => ?_⟩
  · let φ := ReducedFreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ))
      fun _ _ => Commute.all _ _
    have h' := congrArg φ h
    simp only [map_zpow, φ, ReducedFreeGroup.lift_mk, FreeGroup.lift_apply_of] at h'
    simpa [← ofAdd_zsmul] using h'
  · obtain ⟨g, rfl⟩ := ReducedFreeGroup.exists_mk_eq a
    induction g using FreeGroup.induction_on with
    | C1 => exact ⟨0, by simp⟩
    | of i => exact ⟨1, by simp [Fin.fin_one_eq_zero i]⟩
    | inv_of i _ => exact ⟨-1, by simp [Fin.fin_one_eq_zero i]⟩
    | mul x y hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      exact ⟨k + l, by simp only [zpow_add, map_mul]; exact congrArg₂ _ hk hl⟩

/-- Value. On one generator it is infinite, not trivial. -/
theorem infinite_fin_one : Infinite (ReducedFreeGroup (Fin 1)) :=
  Infinite.of_injective _ zpow_bijective.1

/-- Non-example. On two generators it is not commutative. -/
theorem not_commute_two :
    ¬ Commute (ReducedFreeGroup.mk (Fin 2) (FreeGroup.of 0))
      (ReducedFreeGroup.mk (Fin 2) (FreeGroup.of 1)) := fun h => by
  have e := (ReducedFreeGroup.mk_eq_mk_iff.1
    ((map_mul _ _ _).trans (h.eq.trans (map_mul _ _ _).symm))) [0, 1] (by simp)
  simp [FreeGroup.magnusCoeff_of_mul, FreeGroup.magnusCoeff_of] at e

/-- Value. On three generators the commutator of the first two does not commute with the third:
products of length three survive. -/
theorem not_commute_three :
    ¬ Commute (ReducedFreeGroup.mk (Fin 3) ⁅FreeGroup.of (0 : Fin 3), FreeGroup.of (1 : Fin 3)⁆)
      (ReducedFreeGroup.mk (Fin 3) (FreeGroup.of 2)) := fun h => by
  have e := (ReducedFreeGroup.mk_eq_mk_iff.1
    ((map_mul _ _ _).trans (h.eq.trans (map_mul _ _ _).symm))) [0, 1, 2] (by simp)
  have hx : ⁅FreeGroup.of (0 : Fin 3), FreeGroup.of (1 : Fin 3)⁆ * (FreeGroup.of 1 * FreeGroup.of 0) =
      FreeGroup.of 0 * FreeGroup.of 1 := by rw [commutatorElement_def]; group
  have c1 : FreeGroup.magnusSubwordCoeff [0] ⁅FreeGroup.of (0 : Fin 3), FreeGroup.of (1 : Fin 3)⁆ = 0 := by
    have := congrArg (FreeGroup.magnusSubwordCoeff [0]) hx
    simp [FreeGroup.magnusCoeff_mul, Finset.sum_range_succ, FreeGroup.magnusCoeff_of,
      FreeGroup.magnusCoeff_nil] at this
    linarith
  have c2 : FreeGroup.magnusSubwordCoeff [0, 1] ⁅FreeGroup.of (0 : Fin 3), FreeGroup.of (1 : Fin 3)⁆ = 1 := by
    have := congrArg (FreeGroup.magnusSubwordCoeff [0, 1]) hx
    simp [FreeGroup.magnusCoeff_mul, Finset.sum_range_succ, FreeGroup.magnusCoeff_of,
      FreeGroup.magnusCoeff_nil, c1] at this
    linarith
  simp [FreeGroup.magnusCoeff_mul_of, FreeGroup.magnusCoeff_of_mul, c2] at e

/-- Property. On `n` generators the iterated commutators of length `n + 1` die. -/
theorem lowerCentralSeries_le (n : ℕ) :
    ∀ g ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries n,
      ReducedFreeGroup.mk (Fin n) g = 1 := fun g hg =>
  ((ReducedFreeGroup.mk_eq_mk_of_lowerCentralSeries (X := Fin n) (n := n) (g := 1) (h := g)
    (Fintype.card_fin n).le (by rwa [inv_one, one_mul])).symm).trans (map_one _)

/-- Value. The relators are the commutators of a generator with one of its conjugates. -/
theorem mem_reducedRelators (w : FreeGroup α) :
    w ∈ FreeGroup.reducedRelators α ↔ ∃ (i : α) (g : FreeGroup α),
      w = FreeGroup.of i * (g * FreeGroup.of i * g⁻¹) * (FreeGroup.of i)⁻¹ *
        (g * FreeGroup.of i * g⁻¹)⁻¹ := by
  simp [FreeGroup.reducedRelators, commutatorElement_def, eq_comm]

end ReducedFreeGroupSanity
