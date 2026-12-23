import Canon.AlgebraicTopology.Quasicategory.Operad.StepTens

open CategoryTheory Opposite Simplicial

namespace StepTensChecks

open SimplexCategory

/-- `f = (0, 1, 1, 2) : [3] → [2]`, a map of `Δ` with convex image. -/
def f₀ : ⦋3⦌ ⟶ ⦋2⦌ :=
  mkHom ⟨![0, 1, 1, 2], Fin.monotone_iff_le_succ.2 (by decide)⟩

/-- `f = (0, 1, 1, 2)` as an object of `Step`. -/
def stepObj : Step := ⟨op (Arrow.mk f₀), fun (i : Fin 3) => by fin_cases i <;> decide⟩

/-- `Φ(f) = (⟨3⟩, [2], c₋, c₊)` with `c₋ = (f(0), f(1), f(2)) = (0, 1, 1)` and
`c₊ = (f(1), f(2), f(3)) = (1, 1, 2)` (a reading `c₋(i) = f(i)`, `c₊(i) = f(i + 1)` gives
`c₋ = (1, 1, 2)`). Definition 4.4.1.12, p. 560. -/
theorem toTens_obj_values :
    (Step.toTens.obj stepObj).n = 3 ∧ (Step.toTens.obj stepObj).k = 2 ∧
      (∀ i : Fin 3, ((Step.toTens.obj stepObj).lo i : ℕ) = ![0, 1, 1] i) ∧
      (∀ i : Fin 3, ((Step.toTens.obj stepObj).hi i : ℕ) = ![1, 1, 2] i) :=
  ⟨rfl, rfl, fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩

/-- `c₋(1) = 0 ≠ 1 = c₊(1)` in `Φ(f)`: the two maps of the object differ (a reading that puts
`f` in both places fails). -/
theorem toTens_obj_lo_ne_hi :
    (Step.toTens.obj stepObj).lo ≠ (Step.toTens.obj stepObj).hi := fun h => by
  have h₀ := congrArg Fin.val (congrFun h (0 : Fin 3))
  have e₁ := (toTens_obj_values.2.2.1 0)
  have e₂ := (toTens_obj_values.2.2.2 0)
  rw [h₀] at e₁
  rw [e₁] at e₂
  exact absurd e₂ (by decide)

/-- `(0, 2) : [1] → [2]`, a map of `Δ` whose image is not convex. -/
def fJump : ⦋1⦌ ⟶ ⦋2⦌ := mkHom ⟨![0, 2], Fin.monotone_iff_le_succ.2 (by decide)⟩

/-- Non-example: `(0, 2) : [1] → [2]` jumps by two, so it is not an object of `Step`
(`f(1) ≤ f(0) + 1` fails). Definition 4.4.1.12, p. 560. -/
theorem not_isStep_jump : ¬ IsStep (op (Arrow.mk fJump)) := fun h => by
  have h₀ := h (0 : Fin 1)
  exact absurd h₀ (by decide)

/-- `f = (0, 1) : [1] → [1]`. -/
def f₁ : ⦋1⦌ ⟶ ⦋1⦌ := mkHom ⟨![0, 1], Fin.monotone_iff_le_succ.2 (by decide)⟩

/-- `f' = (0, 0, 1) : [2] → [1]`. -/
def f₂ : ⦋2⦌ ⟶ ⦋1⦌ := mkHom ⟨![0, 0, 1], Fin.monotone_iff_le_succ.2 (by decide)⟩

/-- `α₀ = (0, 2) : [1] → [2]`. -/
def a₀ : ⦋1⦌ ⟶ ⦋2⦌ := mkHom ⟨![0, 2], Fin.monotone_iff_le_succ.2 (by decide)⟩

/-- `f = (0, 1)` in `Step`. -/
def stepObj₁ : Step := ⟨op (Arrow.mk f₁), fun (i : Fin 1) => by fin_cases i; decide⟩

/-- `f' = (0, 0, 1)` in `Step`. -/
def stepObj₂ : Step := ⟨op (Arrow.mk f₂), fun (i : Fin 2) => by fin_cases i <;> decide⟩

/-- The square commutes: `α₀ ≫ f' = f ≫ id`. -/
theorem sq_comm : a₀ ≫ f₂ = f₁ ≫ 𝟙 ⦋1⦌ :=
  Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by fin_cases x <;> rfl))

/-- The square `(α₀, id)` from `f = (0, 1)` to `f' = (0, 0, 1)`, a morphism `f' ⟶ f` of `Step`. -/
def stepSq : stepObj₂ ⟶ stepObj₁ :=
  ObjectProperty.homMk (Arrow.homMk' a₀ (𝟙 ⦋1⦌) sq_comm).op

/-- The component `φ(α₀)` of `Φ(α)`: the fibre of `φ(α₀) : ⟨2⟩ → ⟨1⟩` over `1` is `1 ≺ 2` (both
points of
`⟨2⟩°`, in order; `Cut(α₀)(i) = 1` iff `α₀(0) < i ≤ α₀(1)`, i.e. `0 < i ≤ 2`).
Construction 4.1.2.9, p. 463; Definition 4.4.1.12, p. 560. -/
theorem toTens_map_fibre :
    (Ass.Hom.fibre (Step.toTens.map stepSq).toAss (0 : Fin 1)).map Fin.val = [0, 1] :=
  cutFunctor_fibre_map_val a₀ 0

/-- Every point of `⟨2⟩°` goes to the point of `⟨1⟩°` under `φ(α₀)`: `Φ(α)` lies over an active map
of `Fin∗` (a reading with `φ(α₀)` replaced by an inert map fails here). -/
theorem toTens_map_active (i : Fin 2) :
    (Step.toTens.map stepSq).toAss.toFinPointed.hom.toFun (some i) = some (0 : Fin 1) := by
  apply (Ass.Hom.mem_fibre _ _ _).1
  have hi : (i : ℕ) ∈ [0, 1] := by fin_cases i <;> simp
  rw [← toTens_map_fibre] at hi
  exact (List.mem_map_of_injective Fin.val_injective).1 hi

end StepTensChecks
