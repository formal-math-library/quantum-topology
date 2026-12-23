import Canon.InfinityCat.FinPointed

/-!
# Functions on the fibres of pointed maps

Let `c` be a functor to finite pointed sets and `X` a set.  For morphisms `u`, `f` and `v` that can
be composed, the functions to `X` on the fibres of `f` are pulled back along `u` to functions on the
fibres of the composite.  This is the comultiplication of `X`, as a coalgebra for the cartesian
product: two points of a fibre that `u` carries to the same point get the same value.

## Main results

* `ComplementaryLemmas.DiagonalCoalgebra.pull`: the pullback of functions.
* `ComplementaryLemmas.DiagonalCoalgebra.bijective_pull`: it is bijective if `u` has one-point fibres.
-/

open CategoryTheory InfinityCat

namespace ComplementaryLemmas.DiagonalCoalgebra

variable (X : Type) {D : Type 1} [Category.{0} D] (c : D ⥤ FinPtd.{1})

/-- A point that a composite carries to `k` passes through two points. -/
theorem exists_mid {x' x y y' : D} {u : x' ⟶ x} {f : x ⟶ y} {v : y ⟶ y'} {g : x' ⟶ y'}
    (hg : u ≫ f ≫ v = g) {i' : Fin (c.obj x').card} {k : Fin (c.obj y').card}
    (h : c.map g i' = some k) :
    ∃ i j, c.map u i' = some i ∧ c.map f i = some j ∧ c.map v j = some k := by
  rw [← hg, c.map_comp, c.map_comp] at h
  obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨i, j, hi, hj, h⟩

/-- The functions to `X` on the points that `f` carries to a point. -/
abbrev Powers {x y : D} (f : x ⟶ y) (j : Fin (c.obj y).card) : Type :=
  {i : Fin (c.obj x).card // c.map f i = some j} → X

variable {c X}

/-- Functions on the fibres are pulled back. -/
noncomputable def pull {x' x y y' : D} {u : x' ⟶ x} {f : x ⟶ y} {v : y ⟶ y'} {g : x' ⟶ y'}
    (hg : u ≫ f ≫ v = g) (k : Fin (c.obj y').card)
    (φ : ∀ j, c.map v j = some k → Powers X c f j) : Powers X c g k := fun i =>
  φ (exists_mid c hg i.2).choose_spec.choose
    (exists_mid c hg i.2).choose_spec.choose_spec.2.2
    ⟨(exists_mid c hg i.2).choose, (exists_mid c hg i.2).choose_spec.choose_spec.2.1⟩

/-- The value of a function that is pulled back is that at the image under `u`. -/
theorem pull_apply {x' x y y' : D} {u : x' ⟶ x} {f : x ⟶ y} {v : y ⟶ y'} {g : x' ⟶ y'}
    (hg : u ≫ f ≫ v = g) (k : Fin (c.obj y').card)
    (φ : ∀ j, c.map v j = some k → Powers X c f j) {i'} (h : c.map g i' = some k) {i j}
    (hi : c.map u i' = some i) (hj : c.map f i = some j) (hk : c.map v j = some k) :
    pull hg k φ ⟨i', h⟩ = φ j hk ⟨i, hj⟩ := by
  have h₁ : (exists_mid c hg h).choose = i :=
    Option.some.inj ((exists_mid c hg h).choose_spec.choose_spec.1.symm.trans hi)
  have h₂ : (exists_mid c hg h).choose_spec.choose = j :=
    Option.some.inj ((exists_mid c hg h).choose_spec.choose_spec.2.1.symm.trans
      ((congrArg (c.map f) h₁).trans hj))
  have key : ∀ (i₁) (_ : i₁ = i) (j₁) (_ : j₁ = j) (p : c.map v j₁ = some k)
      (q : c.map f i₁ = some j₁), φ j₁ p ⟨i₁, q⟩ = φ j hk ⟨i, hj⟩ := by
    rintro _ rfl _ rfl _ _
    rfl
  exact key _ h₁ _ h₂ _ _

/-- Pulling back is bijective if every point comes from exactly one point. -/
theorem bijective_pull {x' x y y' : D} {u : x' ⟶ x} {f : x ⟶ y} {v : y ⟶ y'} {g : x' ⟶ y'}
    (hg : u ≫ f ≫ v = g) (k : Fin (c.obj y').card)
    (hu : ∀ i, ∃! i', c.map u i' = some i) :
    Function.Bijective (pull (X := X) hg k) := by
  choose s hs hs' using hu
  have hgs : ∀ i j, c.map f i = some j → c.map v j = some k → c.map g (s i) = some k := by
    intro i j hi hj
    rw [← hg, c.map_comp, c.map_comp]
    exact Option.bind_eq_some_iff.2 ⟨i, hs i, Option.bind_eq_some_iff.2 ⟨j, hi, hj⟩⟩
  refine ⟨fun φ ψ h => funext fun j => funext fun hj => funext fun i => ?_, fun χ =>
    ⟨fun j hj i => χ ⟨s i, hgs i j i.2 hj⟩, funext fun i' => ?_⟩⟩
  · have := congrFun h ⟨s i, hgs i j i.2 hj⟩
    rwa [pull_apply hg k φ _ (hs i) i.2 hj, pull_apply hg k ψ _ (hs i) i.2 hj] at this
  · obtain ⟨i, j, hi, hj, hk⟩ := exists_mid c hg i'.2
    rw [pull_apply hg k _ i'.2 hi hj hk]
    exact congrArg χ (Subtype.ext (hs' i _ hi).symm)

end ComplementaryLemmas.DiagonalCoalgebra
